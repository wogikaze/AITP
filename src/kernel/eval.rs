//! A call-by-need evaluator for closed computations.
//!
//! `Decidable.decide` instances are frequently evaluated by kernel reduction
//! (`by decide`). Reducing them through `whnf` substitutes into and interns a
//! fresh term at every step, which dominates the cost of large decisions. This
//! module evaluates such terms with environments and memoised thunks instead.
//!
//! The evaluator only performs reductions that the kernel itself performs:
//! β, ζ, δ (definitions with values), ι for recursors on constructors and
//! literals, structure projections, quotient lifting and native `Nat`
//! operations under the same conditions as `reduce_native`. Universe levels
//! never influence these rules, so they are ignored. Whenever evaluation
//! reaches a term it cannot reduce this way (a free variable, an axiom, an
//! opaque constant, a recursor on a non-constructor, ...), it gives up and the
//! caller falls back to ordinary kernel reduction. A result is therefore
//! always the end of a chain of kernel reductions, so it is definitionally
//! equal to the input.

use super::{Kernel, literal};
use crate::{
    arena::{
        expr::{ExprId, Node},
        name::Name,
    },
    error::{Error, Result},
};
use super::natural::{NatOp, NatResult, arithmetic};
use num_bigint::BigUint;
use num_traits::{One, Zero};
use std::{cell::RefCell, rc::Rc};

const STUCK: &str = "evaluation is stuck";
const EVAL_STEPS_PER_FUEL: u64 = 16;
const BOOL_TRUE: &str = "s4:Bools4:true";
const BOOL_FALSE: &str = "s4:Bools5:false";
const QUOT_MK: &str = "s4:Quots2:mk";
const QUOT_LIFT: &str = "s4:Quots4:lift";
const QUOT_IND: &str = "s4:Quots3:ind";

fn stuck<T>() -> Result<T> {
    Err(Error::new(STUCK.into()))
}

#[derive(Clone)]
struct Thunk(Rc<RefCell<State>>);

enum State {
    Pending(ExprId, Env),
    Forcing,
    Done(Value),
}

impl Thunk {
    fn new(expr: ExprId, env: Env) -> Self {
        Self(Rc::new(RefCell::new(State::Pending(expr, env))))
    }

    fn done(value: Value) -> Self {
        Self(Rc::new(RefCell::new(State::Done(value))))
    }
}

type Env = Option<Rc<Frame>>;

struct Frame {
    value: Thunk,
    next: Env,
}

fn bind(env: Env, value: Thunk) -> Env {
    Some(Rc::new(Frame { value, next: env }))
}

fn same_env(a: &Env, b: &Env) -> bool {
    match (a, b) {
        (Some(x), Some(y)) => Rc::ptr_eq(x, y),
        (None, None) => true,
        _ => false,
    }
}

fn lookup(env: &Env, index: usize) -> Result<Thunk> {
    let mut frame = env.as_ref();
    for _ in 0..index {
        frame = frame.and_then(|frame| frame.next.as_ref());
    }
    frame
        .map(|frame| frame.value.clone())
        .map_or_else(stuck, Ok)
}

#[derive(Clone)]
enum Head {
    Constructor(Name),
    /// An inductive type former: never reduces, compared by its arguments.
    Inductive(Name),
    Recursor(Name),
    Native(NatOp, Name),
    QuotLift,
    QuotInd,
}

struct Spine {
    head: Head,
    args: Vec<Thunk>,
}

#[derive(Clone)]
enum Value {
    Closure(ExprId, Env),
    Spine(Rc<Spine>),
    Nat(Rc<BigUint>),
    String(Rc<str>),
    /// A sort or function type, kept as written for comparisons.
    Type(ExprId, Env),
}

/// How a constant behaves when evaluated.
#[derive(Clone)]
pub(super) enum Kind {
    Head(HeadKind),
    Unfold(ExprId),
    Zero,
    Stuck,
}

#[derive(Clone)]
pub(super) enum HeadKind {
    Constructor,
    Inductive,
    Recursor,
    Native(NatOp),
    QuotLift,
    QuotInd,
}

enum Step {
    Done(Value),
    Eval(ExprId, Env, Vec<Thunk>),
}

impl Kernel {
    /// Evaluate a closed Boolean decision to `Bool.true` or `Bool.false`.
    pub(super) fn evaluate_decision(&mut self, id: ExprId, depth: usize) -> Result<Option<ExprId>> {
        // Like Lean's proofs by reflection, only closed terms: with a free
        // variable the computation is symbolic and may grow without bound.
        if self.arena.highest_bvar(id).is_some() || self.arena.highest_local(id).is_some() {
            return Ok(None);
        }
        let _frame = crate::diag::enter(crate::diag::Phase::Eval, id.raw(), 0);
        if let Some(&result) = self.decisions.get(&id) {
            return Ok(result);
        }
        let result = self.evaluate_decision_uncached(id, depth)?;
        self.decisions.insert(id, result);
        Ok(result)
    }

    fn evaluate_decision_uncached(&mut self, id: ExprId, depth: usize) -> Result<Option<ExprId>> {
        if let Some(yes) = self.fast_eval_bool_expr(id) {
            let name = Name::new(if yes { BOOL_TRUE } else { BOOL_FALSE });
            return Ok(Some(self.intern(Node::Const(
                name,
                crate::arena::level::Levels::empty(),
            ))));
        }
        match self.eval(id, None, Vec::new(), depth + 1) {
            Ok(Value::Spine(spine)) if spine.args.is_empty() => match &spine.head {
                Head::Constructor(name)
                    if matches!(name.as_str(), BOOL_TRUE | BOOL_FALSE)
                        && self.is_canonical_bool() =>
                {
                    Ok(Some(self.intern(Node::Const(
                        *name,
                        crate::arena::level::Levels::empty(),
                    ))))
                }
                _ => Ok(None),
            },
            Ok(_) => Ok(None),
            Err(err) if err.message == STUCK || err.message == "kernel recursion limit exceeded" => Ok(None),
            Err(err) => Err(err),
        }
    }

    /// Compare two closed terms by evaluating them.
    ///
    /// `Some(false)` when, at the same position reached through data fields,
    /// they hold different constructors, literals or strings of an inductive
    /// type that cannot live in `Prop`: proof irrelevance never applies there
    /// and no eta rule relates different constructors, so the kernel would
    /// find them distinct too. `Some(true)` when they evaluate to the same
    /// tree of constructors and literals, parameters included, up to proof
    /// fields (equal by irrelevance) and shared unevaluated parts: every step
    /// is a kernel reduction, so the terms are definitionally equal. `None`
    /// when neither could be established.
    pub(super) fn closed_values_compare(
        &mut self,
        a: ExprId,
        b: ExprId,
        depth: usize,
    ) -> Result<Option<bool>> {
        // Only closed terms: with free variables the evaluator would only do
        // work until it reaches one and gives up, at every comparison.
        if self.arena.highest_bvar(a).is_some()
            || self.arena.highest_bvar(b).is_some()
            || self.arena.highest_local(a).is_some()
            || self.arena.highest_local(b).is_some()
        {
            return Ok(None);
        }
        let _frame = crate::diag::enter(crate::diag::Phase::Eval, a.raw(), b.raw());
        if self.fast_eval_disprove_closed(a, b) {
            return Ok(Some(false));
        }
        // The comparison is a shortcut: keep enough fuel for ordinary
        // reduction if it is inconclusive.
        let budget = self.eval_fuel;
        let limit = budget / 2;
        self.eval_fuel = limit;
        let result = self.compare_values(Thunk::new(a, None), Thunk::new(b, None), depth + 1);
        self.eval_fuel += budget - limit;
        match result {
            Err(err)
                if err.message == STUCK
                    || err.message == "kernel recursion limit exceeded"
                    || err.message == "kernel resource limit exceeded" =>
            {
                Ok(None)
            }
            result => result,
        }
    }

    /// Whether forcing this thunk reaches a head without delta/iota
    /// unfolding: already evaluated, or headed by a constructor/literal.
    /// Used to order constructor-field comparisons cheap-first.
    fn thunk_head_known(&mut self, thunk: &Thunk, depth: usize) -> bool {
        let (expr, env) = match &*thunk.0.borrow() {
            State::Done(_) => return true,
            State::Forcing => return false,
            State::Pending(expr, env) => (*expr, env.clone()),
        };
        let mut head = expr;
        while let Node::App(fun, _) = self.arena.get(head) {
            head = fun;
        }
        match self.arena.get(head) {
            Node::Const(name, _) => self.is_constructor(&name),
            Node::Nat(_) | Node::String(_) | Node::ByteArray(_) => true,
            Node::Bvar(idx) if depth > 0 => match lookup(&env, idx) {
                Ok(inner) => self.thunk_head_known(&inner, depth - 1),
                Err(_) => false,
            },
            _ => false,
        }
    }

    /// Compare two values constructor by constructor, forcing fields in
    /// order. `data` marks positions reached from the root through fields of
    /// non-`Prop` constructors, where a difference is conclusive.
    fn compare_values(&mut self, x: Thunk, y: Thunk, depth: usize) -> Result<Option<bool>> {
        let mut pending = vec![(x, y, true)];
        let mut unknown = false;
        while let Some((x, y, data)) = pending.pop() {
            if Rc::ptr_eq(&x.0, &y.0) {
                continue;
            }
            self.eval_step()?;
            let values: Result<(Value, Value)> =
                (|| Ok((self.force(&x, depth + 1)?, self.force(&y, depth + 1)?)))();
            let (x, y) = match values {
                Ok(values) => values,
                Err(err) if err.message == STUCK => {
                    unknown = true;
                    continue;
                }
                Err(err) => return Err(err),
            };
            if self.is_nat_value(&x) && self.is_nat_value(&y) {
                let values: Result<(Option<Rc<BigUint>>, Option<Rc<BigUint>>)> =
                    (|| Ok((self.nat_value(x, depth + 1)?, self.nat_value(y, depth + 1)?)))();
                match values {
                    Ok((Some(m), Some(n))) if m == n => {}
                    Ok((Some(_), Some(_))) if data => return Ok(Some(false)),
                    Ok(_) => unknown = true,
                    Err(err) if err.message == STUCK => unknown = true,
                    Err(err) => return Err(err),
                }
                continue;
            }
            match (x, y) {
                (Value::String(s), Value::String(t)) => {
                    if s != t {
                        if data {
                            return Ok(Some(false));
                        }
                        unknown = true;
                    }
                }
                (Value::Type(a, env_a), Value::Type(b, env_b)) => {
                    if a != b
                        || self.has_level_params(a)
                        || !(same_env(&env_a, &env_b) || self.arena.highest_bvar(a).is_none())
                    {
                        unknown = true;
                    }
                }
                (Value::Spine(s), Value::Spine(t)) => match (&s.head, &t.head) {
                    (Head::Inductive(c), Head::Inductive(d)) => {
                        if c != d
                            || s.args.len() != t.args.len()
                            || !self.levels_fixed(c, s.args.len())
                        {
                            unknown = true;
                            continue;
                        }
                        for (p, q) in s.args.iter().zip(&t.args).rev() {
                            pending.push((p.clone(), q.clone(), false));
                        }
                    }
                    (Head::Constructor(c), Head::Constructor(d)) => {
                        let (
                            Some((c_params, c_fields, c_data)),
                            Some((d_params, d_fields, d_data)),
                        ) = (self.constructor_info(c), self.constructor_info(d))
                        else {
                            unknown = true;
                            continue;
                        };
                        // Only saturated constructor applications are data.
                        if s.args.len() != c_params + c_fields
                            || t.args.len() != d_params + d_fields
                        {
                            unknown = true;
                            continue;
                        }
                        if c != d {
                            if data && c_data && d_data {
                                return Ok(Some(false));
                            }
                            unknown = true;
                            continue;
                        }
                        if !self.levels_fixed(c, c_params) {
                            // Equal fields would not show equal universe levels.
                            unknown = true;
                        }
                        let proofs = self.ensure_proof_fields(*c).map(|p| p.to_vec()).unwrap_or_default();
                        // Cheap-first field order: a mismatch in any field
                        // refutes the pair (at data positions), so visit
                        // fields whose heads are already known (evaluated
                        // values, constructor/literal-headed terms) before
                        // fields that need delta/iota evaluation. Parameters
                        // come last, as before.
                        let mut cheap: Vec<(Thunk, Thunk)> = Vec::new();
                        let mut costly: Vec<(Thunk, Thunk)> = Vec::new();
                        for (i, (p, q)) in s.args[c_params..].iter().zip(&t.args[c_params..]).enumerate() {
                            // Proofs of one proposition are equal by irrelevance.
                            if proofs.get(i).copied().unwrap_or(false) {
                                continue;
                            }
                            if self.thunk_head_known(p, 4) && self.thunk_head_known(q, 4) {
                                cheap.push((p.clone(), q.clone()));
                            } else {
                                costly.push((p.clone(), q.clone()));
                            }
                        }
                        for (p, q) in costly.iter().rev().chain(cheap.iter().rev()) {
                            pending.push((p.clone(), q.clone(), data && c_data));
                        }
                        for (p, q) in s.args[..c_params].iter().zip(&t.args[..c_params]) {
                            pending.insert(0, (p.clone(), q.clone(), false));
                        }
                    }
                    _ => unknown = true,
                },
                _ => unknown = true,
            }
        }
        Ok((!unknown).then_some(true))
    }

    fn is_nat_value(&self, value: &Value) -> bool {
        match value {
            Value::Nat(_) => true,
            Value::Spine(spine) => matches!(&spine.head, Head::Constructor(name)
                if matches!(name.as_str(), literal::NAT_ZERO | literal::NAT_SUCC)),
            _ => false,
        }
    }

    /// The numbers of parameters and fields of a constructor whose inductive
    /// type has a sort that is never `Prop`; `None` for anything else.
    /// Parameter and field counts of a constructor, and whether its
    /// inductive type's sort is never `Prop`.
    pub(super) fn constructor_info(&mut self, ctor: &Name) -> Option<(usize, usize, bool)> {
        if let Some(info) = self.eval_constructors.get(ctor) {
            return *info;
        }
        let info = self.classify_constructor(ctor);
        self.eval_constructors.insert(*ctor, info);
        info
    }

    pub(super) fn classify_constructor(&self, ctor: &Name) -> Option<(usize, usize, bool)> {
        let mut ty = self.raw_constant(ctor)?.ty;
        while let Node::Pi(_, body) = &self.arena.get(ty) {
            ty = *body;
        }
        let (head, _) = self.arena.application_shape(ty);
        let Node::Const(inductive, _) = &self.arena.get(head) else {
            return None;
        };
        let recursor = self
            .recursors
            .get(&Name::from(format!("{}s3:rec", inductive.as_str())))?;
        let &(_, _, fields) = recursor.rules.iter().find(|(name, _, _)| name == ctor)?;
        let mut sort = self.raw_constant(inductive)?.ty;
        while let Node::Pi(_, body) = &self.arena.get(sort) {
            sort = *body;
        }
        let Node::Sort(level) = self.arena.get(sort) else {
            return None;
        };
        fn never_zero(level: crate::arena::level::Univ) -> bool {
            use crate::arena::level::LevelNode;
            match level.node() {
                LevelNode::Succ(_) => true,
                LevelNode::Max(a, b) => never_zero(a) || never_zero(b),
                LevelNode::Imax(_, b) => never_zero(b),
                LevelNode::Zero | LevelNode::Param(_) => false,
            }
        }
        Some((recursor.constructor_params, fields, never_zero(level)))
    }

    pub(super) fn is_bool_constant(&self, id: ExprId) -> bool {
        matches!(&self.arena.get(id), Node::Const(name, levels)
            if levels.is_empty() && matches!(name.as_str(), BOOL_TRUE | BOOL_FALSE))
    }

    pub(super) fn is_canonical_bool(&self) -> bool {
        self.recursors
            .get(&Name::new("s4:Bools3:rec"))
            .is_some_and(|rec| {
                let mut names = rec
                    .rules
                    .iter()
                    .map(|(name, _, count)| (name.as_str(), *count));
                rec.num_params == 0
                    && rec.num_indices == 0
                    && names.next() == Some((BOOL_FALSE, 0))
                    && names.next() == Some((BOOL_TRUE, 0))
                    && names.next().is_none()
            })
    }

    fn constant_kind(&mut self, name: &Name) -> Kind {
        if let Some(kind) = self.eval_kinds.get(name) {
            return kind.clone();
        }
        let kind = self.classify_constant(name);
        self.eval_kinds.insert(*name, kind.clone());
        kind
    }

    fn classify_constant(&mut self, name: &Name) -> Kind {
        if self.unsafe_constants.contains(name) || self.partial_constants.contains(name) {
            return Kind::Stuck;
        }
        if name.as_str() == literal::NAT_ZERO && self.has_nat() {
            return Kind::Zero;
        }
        if self.recursors.contains_key(name) {
            return Kind::Head(HeadKind::Recursor);
        }
        if self.quotients.contains(name) {
            return match name.as_str() {
                QUOT_MK => Kind::Head(HeadKind::Constructor),
                QUOT_LIFT => Kind::Head(HeadKind::QuotLift),
                QUOT_IND => Kind::Head(HeadKind::QuotInd),
                _ => Kind::Stuck,
            };
        }
        if self.is_constructor(name) {
            return Kind::Head(HeadKind::Constructor);
        }
        if self
            .recursors
            .contains_key(&Name::from(format!("{}s3:rec", name.as_str())))
        {
            return Kind::Head(HeadKind::Inductive);
        }
        if let Some(op) = self.native_operation(name) {
            return Kind::Head(HeadKind::Native(op));
        }
        if let Some(value) = self.raw_constant(name).and_then(|decl| decl.value) {
            return Kind::Unfold(value);
        }
        match self.resolve_theorem_value(name) {
            Ok(Some(value)) => Kind::Unfold(value),
            _ => Kind::Stuck,
        }
    }

    pub(super) fn is_constructor(&mut self, name: &Name) -> bool {
        // Recursors are only ever added, so their count identifies the set.
        if self.eval_constructor_names.0 != self.recursors.len() {
            let names = self
                .recursors
                .values()
                .flat_map(|rec| rec.rules.iter().map(|(ctor, _, _)| *ctor))
                .collect();
            self.eval_constructor_names = (self.recursors.len(), names);
        }
        self.eval_constructor_names.1.contains(name)
    }

    fn force(&mut self, thunk: &Thunk, depth: usize) -> Result<Value> {
        if let State::Done(value) = &*thunk.0.borrow() {
            return Ok(value.clone());
        }
        let state = std::mem::replace(&mut *thunk.0.borrow_mut(), State::Forcing);
        let State::Pending(expr, env) = state else {
            // A thunk demanded while it is being computed never terminates.
            *thunk.0.borrow_mut() = state;
            return stuck();
        };
        match self.eval(expr, env.clone(), Vec::new(), depth + 1) {
            Ok(value) => {
                *thunk.0.borrow_mut() = State::Done(value.clone());
                Ok(value)
            }
            Err(err) => {
                *thunk.0.borrow_mut() = State::Pending(expr, env);
                Err(err)
            }
        }
    }

    /// Evaluate `expr` in `env` applied to `stack` (the next argument last).
    fn eval(
        &mut self,
        mut expr: ExprId,
        mut env: Env,
        mut stack: Vec<Thunk>,
        depth: usize,
    ) -> Result<Value> {
        self.tick(depth)?;
        loop {
            self.eval_step()?;
            let step = match &self.arena.get(expr) {
                &Node::App(fun, arg) => {
                    stack.push(Thunk::new(arg, env.clone()));
                    expr = fun;
                    continue;
                }
                &Node::Lam(_, body) => {
                    let Some(arg) = stack.pop() else {
                        return Ok(Value::Closure(body, env));
                    };
                    env = bind(env, arg);
                    expr = body;
                    continue;
                }
                &Node::Let(_, value, body) => {
                    let value = Thunk::new(value, env.clone());
                    env = bind(env, value);
                    expr = body;
                    continue;
                }
                &Node::Bvar(index) => {
                    let thunk = lookup(&env, index)?;
                    let value = self.force(&thunk, depth)?;
                    self.apply_value(value, stack, depth)?
                }
                &Node::Local(index) => {
                    let Some(value) = self.locals[index].1 else {
                        return stuck();
                    };
                    expr = value;
                    env = None;
                    continue;
                }
                Node::Const(name, _) => {
                    let name = *name;
                    self.enter_constant(name, stack, depth)?
                }
                Node::Proj(structure, index, value) => {
                    let (structure, index, value) = (*structure, *index, *value);
                    let value = self.eval(value, env.clone(), Vec::new(), depth + 1)?;
                    let field = self.project(&structure, index as usize, value, depth + 1)?;
                    let field = self.force(&field, depth)?;
                    self.apply_value(field, stack, depth)?
                }
                Node::Nat(value) => {
                    if !stack.is_empty() {
                        return stuck();
                    }
                    return Ok(Value::Nat(Rc::new(value.to_biguint())));
                }
                Node::String(value) => {
                    if self.format_v32 || !stack.is_empty() {
                        return stuck();
                    }
                    return Ok(Value::String(value.as_str().into()));
                }
                Node::ByteArray(_) => return stuck(),
                Node::Sort(_) | Node::Pi(..) => {
                    if !stack.is_empty() {
                        return stuck();
                    }
                    return Ok(Value::Type(expr, env));
                }
                Node::ErasedProof => return stuck(),
            };
            match step {
                Step::Done(value) => return Ok(value),
                Step::Eval(next, next_env, next_stack) => {
                    expr = next;
                    env = next_env;
                    stack = next_stack;
                }
            }
        }
    }

    fn apply_value(&mut self, value: Value, mut stack: Vec<Thunk>, depth: usize) -> Result<Step> {
        if stack.is_empty() {
            return Ok(Step::Done(value));
        }
        match value {
            Value::Closure(body, env) => {
                let arg = stack.pop().expect("the stack is not empty");
                Ok(Step::Eval(body, bind(env, arg), stack))
            }
            Value::Spine(spine) => {
                let mut args = spine.args.clone();
                args.extend(stack.into_iter().rev());
                self.dispatch(spine.head.clone(), args, depth)
            }
            _ => stuck(),
        }
    }

    fn enter_constant(&mut self, name: Name, mut stack: Vec<Thunk>, depth: usize) -> Result<Step> {
        let head = match self.constant_kind(&name) {
            Kind::Unfold(value) => return Ok(Step::Eval(value, None, stack)),
            Kind::Zero => {
                return self.apply_value(Value::Nat(Rc::new(BigUint::zero())), stack, depth);
            }
            Kind::Stuck => return stuck(),
            Kind::Head(HeadKind::Constructor) => Head::Constructor(name),
            Kind::Head(HeadKind::Recursor) => Head::Recursor(name),
            Kind::Head(HeadKind::Native(op)) => Head::Native(op, name),
            Kind::Head(HeadKind::QuotLift) => Head::QuotLift,
            Kind::Head(HeadKind::QuotInd) => Head::QuotInd,
            Kind::Head(HeadKind::Inductive) => Head::Inductive(name),
        };
        stack.reverse();
        self.dispatch(head, stack, depth)
    }

    /// Reduce a head applied to `args` (in application order) if saturated.
    fn dispatch(&mut self, head: Head, args: Vec<Thunk>, depth: usize) -> Result<Step> {
        let partial = |head, args| Ok(Step::Done(Value::Spine(Rc::new(Spine { head, args }))));
        match head {
            Head::Constructor(_) | Head::Inductive(_) => partial(head, args),
            Head::Recursor(ref name) => {
                let rec = &self.recursors[name];
                let leading = rec.num_params + rec.num_motives + rec.num_minors;
                let major = leading + rec.num_indices;
                if args.len() <= major {
                    return partial(head, args);
                }
                let name = *name;
                self.iota(&name, args, leading, major, depth)
            }
            Head::Native(op, ref name) => {
                if args.len() < 2 {
                    return partial(head, args);
                }
                if args.len() > 2 {
                    return stuck();
                }
                let left = self.force(&args[0], depth + 1)?;
                let left = self.nat_value(left, depth + 1)?;
                let right = self.force(&args[1], depth + 1)?;
                let right = self.nat_value(right, depth + 1)?;
                if let (Some(left), Some(right)) = (left, right) {
                    let value = match arithmetic::compute(op, &left, &right) {
                        Ok(NatResult::Nat(value)) => Value::Nat(Rc::new(value)),
                        Ok(NatResult::Bool(yes)) => Value::Spine(Rc::new(Spine {
                            head: Head::Constructor(Name::new(if yes {
                                BOOL_TRUE
                            } else {
                                BOOL_FALSE
                            })),
                            args: Vec::new(),
                        })),
                        Err(arithmetic::TooLarge(op)) => return Err(literal::too_large(op)),
                    };
                    return Ok(Step::Done(value));
                }
                // As in the kernel, fall back to the definition.
                let Some(value) = self.raw_constant(name).and_then(|decl| decl.value) else {
                    return stuck();
                };
                let mut stack = args;
                stack.reverse();
                Ok(Step::Eval(value, None, stack))
            }
            Head::QuotLift | Head::QuotInd => {
                // Quot.lift {α r β} f h q and Quot.ind {α r motive} h q.
                let (arity, function) = match head {
                    Head::QuotLift => (6, 3),
                    _ => (5, 3),
                };
                if args.len() < arity {
                    return partial(head, args);
                }
                let quotient = self.force(&args[arity - 1], depth + 1)?;
                let Value::Spine(quotient) = quotient else {
                    return stuck();
                };
                let representative = match &quotient.head {
                    Head::Constructor(name)
                        if name.as_str() == QUOT_MK && quotient.args.len() == 3 =>
                    {
                        quotient.args[2].clone()
                    }
                    _ => return stuck(),
                };
                let function = self.force(&args[function], depth + 1)?;
                let mut stack = vec![representative];
                stack.extend(args[arity..].iter().cloned());
                stack.reverse();
                self.apply_value(function, stack, depth)
            }
        }
    }

    fn iota(
        &mut self,
        name: &Name,
        args: Vec<Thunk>,
        leading: usize,
        major: usize,
        depth: usize,
    ) -> Result<Step> {
        if let Some(step) = self.k_iota(name, &args, leading, major, depth)? {
            return Ok(step);
        }
        let value = self.force(&args[major], depth + 1)?;
        let value = match value {
            Value::String(value) => {
                let expanded = self.string_constructor(&value)?;
                self.eval(expanded, None, Vec::new(), depth + 1)?
            }
            value => value,
        };
        let (ctor, fields) = match value {
            Value::Nat(value) if name.as_str() == literal::NAT_REC => {
                if value.is_zero() {
                    (Name::new(literal::NAT_ZERO), Vec::new())
                } else {
                    let pred = Value::Nat(Rc::new(&*value - BigUint::one()));
                    (Name::new(literal::NAT_SUCC), vec![Thunk::done(pred)])
                }
            }
            Value::Spine(spine) => match &spine.head {
                Head::Constructor(ctor) => (*ctor, spine.args.clone()),
                _ => return stuck(),
            },
            _ => return stuck(),
        };
        let rec = &self.recursors[name];
        let Some(&(_, rule, arity)) = rec
            .rules
            .iter()
            .find(|(n, _, arity)| *n == ctor && arity + rec.constructor_params == fields.len())
        else {
            return stuck();
        };
        let mut stack = Vec::with_capacity(leading + arity + args.len() - major - 1);
        stack.extend(args[major + 1..].iter().rev().cloned());
        stack.extend(fields[fields.len() - arity..].iter().rev().cloned());
        stack.extend(args[..leading].iter().rev().cloned());
        Ok(Step::Eval(rule, None, stack))
    }

    /// For a K-like recursor (such as `Eq.rec`), apply the single rule
    /// without evaluating the proof in the major premise, provided the
    /// indices of its type are those of the constructor. The kernel performs
    /// the same reduction after checking that the indices are definitionally
    /// equal; here they must evaluate to equal data.
    fn k_iota(
        &mut self,
        name: &Name,
        args: &[Thunk],
        leading: usize,
        major: usize,
        depth: usize,
    ) -> Result<Option<Step>> {
        let rec = &self.recursors[name];
        let Some(indices) = rec.k_indices.clone() else {
            return Ok(None);
        };
        let [(_, rule, 0)] = rec.rules.as_slice() else {
            return Ok(None);
        };
        let (rule, num_params) = (*rule, rec.num_params);
        // The constructor's indices mention the parameters as bound variables.
        let mut env = None;
        for param in &args[..num_params] {
            env = bind(env, param.clone());
        }
        for (index, actual) in indices.into_iter().zip(&args[leading..major]) {
            let expected = Thunk::new(index, env.clone());
            if !self.values_equal(expected, actual.clone(), depth + 1)? {
                return Ok(None);
            }
        }
        let mut stack: Vec<Thunk> = args[major + 1..].iter().rev().cloned().collect();
        stack.extend(args[..leading].iter().rev().cloned());
        Ok(Some(Step::Eval(rule, None, stack)))
    }

    /// Whether two values are provably equal data: the same literal, or the
    /// same constructor with equal fields. Constructor parameters are not
    /// compared, as values of one type agree on them. `false` when equality
    /// cannot be established.
    fn values_equal(&mut self, x: Thunk, y: Thunk, depth: usize) -> Result<bool> {
        let mut pending = vec![(x, y)];
        while let Some((x, y)) = pending.pop() {
            if Rc::ptr_eq(&x.0, &y.0) || self.same_syntax(&x, &y, &mut 256) {
                continue;
            }
            self.eval_step()?;
            let values: Result<(Value, Value)> =
                (|| Ok((self.force(&x, depth + 1)?, self.force(&y, depth + 1)?)))();
            let (x, y) = match values {
                Ok(values) => values,
                Err(err) if err.message == STUCK => return Ok(false),
                Err(err) => return Err(err),
            };
            if self.is_nat_value(&x) && self.is_nat_value(&y) {
                let values: Result<(Option<Rc<BigUint>>, Option<Rc<BigUint>>)> =
                    (|| Ok((self.nat_value(x, depth + 1)?, self.nat_value(y, depth + 1)?)))();
                match values {
                    Ok((Some(m), Some(n))) if m == n => continue,
                    Ok(_) => return Ok(false),
                    Err(err) if err.message == STUCK => return Ok(false),
                    Err(err) => return Err(err),
                }
            }
            match (x, y) {
                (Value::String(s), Value::String(t)) if s == t => {}
                (Value::Type(a, env_a), Value::Type(b, env_b))
                    if a == b
                        && !self.has_level_params(a)
                        && (self.arena.highest_bvar(a).is_none() || same_env(&env_a, &env_b)) => {}
                (Value::Spine(s), Value::Spine(t)) if matches!((&s.head, &t.head), (Head::Inductive(c), Head::Inductive(d)) if c == d) =>
                {
                    let Head::Inductive(c) = s.head else {
                        unreachable!()
                    };
                    if s.args.len() != t.args.len() || !self.levels_fixed(&c, s.args.len()) {
                        return Ok(false);
                    }
                    for (p, q) in s.args.iter().zip(&t.args).rev() {
                        pending.push((p.clone(), q.clone()));
                    }
                }
                (Value::Spine(s), Value::Spine(t)) => {
                    let (Head::Constructor(c), Head::Constructor(d)) = (&s.head, &t.head) else {
                        return Ok(false);
                    };
                    let Some((params, fields, _)) = self.constructor_info(c) else {
                        return Ok(false);
                    };
                    if c != d
                        || s.args.len() != params + fields
                        || t.args.len() != params + fields
                        || !self.levels_fixed(c, params)
                    {
                        return Ok(false);
                    }
                    let proofs = self.ensure_proof_fields(*c).map(|p| p.to_vec()).unwrap_or_default();
                    for (i, (p, q)) in s.args[params..]
                        .iter()
                        .zip(&t.args[params..])
                        .enumerate()
                        .rev()
                    {
                        // Proofs of one proposition are equal by irrelevance.
                        if !proofs.get(i).copied().unwrap_or(false) {
                            pending.push((p.clone(), q.clone()));
                        }
                    }
                }
                _ => return Ok(false),
            }
        }
        Ok(true)
    }

    /// Whether a term mentions a universe parameter. The evaluator does not
    /// track how definitions' universe parameters are instantiated, so such a
    /// term may stand for different instantiations and is never called equal.
    fn has_level_params(&mut self, id: ExprId) -> bool {
        self.arena.has_univ_param(id)
    }

    /// Whether the universe levels of a constant applied to `args` arguments
    /// are determined by those arguments: every universe parameter occurs in
    /// the types of the first `args` binders. Values compared without their
    /// levels may only be called equal then.
    fn levels_fixed(&mut self, name: &Name, args: usize) -> bool {
        if let Some(&result) = self.fixed_levels.get(&(*name, args)) {
            return result;
        }
        let result = (|| {
            let decl = self.raw_constant(name)?;
            if decl.params.is_empty() {
                return Some(true);
            }
            let params = decl.params.clone();
            let mut ty = decl.ty;
            let mut found = crate::hash::HashSet::default();
            for _ in 0..args {
                let Node::Pi(domain, body) = self.arena.get(ty) else {
                    return Some(false);
                };
                self.collect_level_params(domain, &mut found);
                ty = body;
            }
            Some(params.iter().all(|param| found.contains(param)))
        })()
        .unwrap_or(false);
        self.fixed_levels.insert((*name, args), result);
        result
    }

    fn collect_level_params(&self, id: ExprId, found: &mut crate::hash::HashSet<Name>) {
        fn level(u: crate::arena::level::Univ, found: &mut crate::hash::HashSet<Name>) {
            use crate::arena::level::LevelNode;
            if !u.has_param() {
                return;
            }
            match u.node() {
                LevelNode::Param(name) => {
                    found.insert(name);
                }
                LevelNode::Zero => {}
                LevelNode::Succ(a) => level(a, found),
                LevelNode::Max(a, b) | LevelNode::Imax(a, b) => {
                    level(a, found);
                    level(b, found);
                }
            }
        }
        let mut pending = vec![id];
        let mut seen = crate::hash::HashSet::default();
        while let Some(id) = pending.pop() {
            if !seen.insert(id) {
                continue;
            }
            match self.arena.get(id) {
                Node::Sort(u) => level(u, found),
                Node::Const(_, levels) => levels.iter().copied().for_each(|u| level(u, found)),
                Node::App(a, b) | Node::Lam(a, b) | Node::Pi(a, b) => pending.extend([a, b]),
                Node::Let(a, b, c) => pending.extend([a, b, c]),
                Node::Proj(_, _, value) => pending.push(value),
                _ => {}
            }
        }
    }

    /// Follow thunks that merely name another environment entry.
    fn resolve_alias(&self, mut thunk: Thunk) -> Thunk {
        loop {
            let next = match &*thunk.0.borrow() {
                State::Pending(expr, env) => match &self.arena.get(*expr) {
                    Node::Bvar(index) => lookup(env, *index).ok(),
                    _ => None,
                },
                _ => None,
            };
            match next {
                Some(next) => thunk = next,
                None => return thunk,
            }
        }
    }

    /// Whether two unevaluated thunks are the same expression over the same
    /// environment entries: then they denote the same value.
    fn same_syntax(&mut self, x: &Thunk, y: &Thunk, budget: &mut usize) -> bool {
        let x = self.resolve_alias(x.clone());
        let y = self.resolve_alias(y.clone());
        if Rc::ptr_eq(&x.0, &y.0) {
            return true;
        }
        let pair = match (&*x.0.borrow(), &*y.0.borrow()) {
            (State::Pending(a, env_a), State::Pending(b, env_b)) => {
                Some((*a, env_a.clone(), *b, env_b.clone()))
            }
            _ => None,
        };
        pair.is_some_and(|(a, env_a, b, env_b)| self.same_expr(a, &env_a, b, &env_b, budget))
    }

    fn same_expr(
        &mut self,
        a: ExprId,
        env_a: &Env,
        b: ExprId,
        env_b: &Env,
        budget: &mut usize,
    ) -> bool {
        if *budget == 0 {
            return false;
        }
        *budget -= 1;
        if a == b
            && !self.has_level_params(a)
            && (self.arena.highest_bvar(a).is_none() || same_env(env_a, env_b))
        {
            return true;
        }
        match (self.arena.get(a), self.arena.get(b)) {
            (Node::Bvar(i), _) => lookup(env_a, i).is_ok_and(|x| {
                let y = Thunk::new(b, env_b.clone());
                self.same_syntax(&x, &y, budget)
            }),
            (_, Node::Bvar(j)) => lookup(env_b, j).is_ok_and(|y| {
                let x = Thunk::new(a, env_a.clone());
                self.same_syntax(&x, &y, budget)
            }),
            (Node::App(f, x), Node::App(g, y)) => {
                self.same_expr(f, env_a, g, env_b, budget)
                    && self.same_expr(x, env_a, y, env_b, budget)
            }
            _ => false,
        }
    }

    fn project(
        &mut self,
        structure: &Name,
        index: usize,
        value: Value,
        depth: usize,
    ) -> Result<Thunk> {
        let value = match value {
            Value::String(value) => {
                let expanded = self.string_constructor(&value)?;
                self.eval(expanded, None, Vec::new(), depth + 1)?
            }
            value => value,
        };
        let Some(info) = self.structures.get(structure) else {
            return stuck();
        };
        let Value::Spine(spine) = value else {
            return stuck();
        };
        match &spine.head {
            Head::Constructor(ctor)
                if *ctor == info.ctor
                    && index < info.fields
                    && spine.args.len() == info.num_params + info.fields =>
            {
                Ok(spine.args[info.num_params + index].clone())
            }
            _ => stuck(),
        }
    }

    /// Charge fuel for one evaluator step. Steps neither substitute nor
    /// intern, so they cost a fraction of a kernel reduction step.
    fn eval_step(&mut self) -> Result<()> {
        self.eval_steps = self.eval_steps.wrapping_add(1);
        if self.eval_steps.is_multiple_of(EVAL_STEPS_PER_FUEL) {
            crate::diag::count(crate::diag::Counter::EvalStep);
            if self.eval_fuel == 0 {
                return Err(Error::new("kernel resource limit exceeded".into()));
            }
            self.eval_fuel -= 1;
        }
        Ok(())
    }

    /// Read a natural number from a literal or a chain of constructors.
    fn nat_value(&mut self, value: Value, depth: usize) -> Result<Option<Rc<BigUint>>> {
        let mut offset = 0u64;
        let mut value = value;
        loop {
            match value {
                Value::Nat(n) if offset == 0 => return Ok(Some(n)),
                Value::Nat(n) => return Ok(Some(Rc::new(&*n + offset))),
                Value::Spine(spine) => {
                    let Head::Constructor(ctor) = &spine.head else {
                        return Ok(None);
                    };
                    match (ctor.as_str(), spine.args.as_slice()) {
                        (literal::NAT_ZERO, []) if self.has_nat() => {
                            return Ok(Some(Rc::new(BigUint::from(offset))));
                        }
                        (literal::NAT_SUCC, [pred]) if self.has_nat() => {
                            self.tick(depth)?;
                            offset += 1;
                            value = self.force(pred, depth + 1)?;
                        }
                        _ => return Ok(None),
                    }
                }
                _ => return Ok(None),
            }
        }
    }
}
