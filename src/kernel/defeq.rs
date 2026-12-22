use super::Kernel;
use crate::{
    arena::{
        expr::{ExprId, Node},
        level::Univ,
    },
    error::Result,
};

impl Kernel {
    pub(super) fn defeq(
        &mut self,
        a: ExprId,
        b: ExprId,
        ctx: &mut Vec<ExprId>,
        depth: usize,
        proofs: bool,
    ) -> Result<bool> {
        if a == b {
            return Ok(true);
        }
        let context = if self.arena.highest_bvar(a).is_none() && self.arena.highest_bvar(b).is_none() {
            0
        } else {
            self.context_id(ctx)
        };
        let key = (a, b, context, proofs);
        let persistent = self.session && self.closed(a) && self.closed(b);
        let cached = if persistent {
            self.session_caches.defeq.get(&(a, b, proofs))
        } else {
            self.defeq_cache.get(&key)
        };
        if let Some(&result) = cached {
            crate::diag::count(crate::diag::Counter::DefEqHit);
            return Ok(result);
        }
        crate::diag::count(crate::diag::Counter::DefEqMiss);
        if self.exhausted_defeq.get(&key).is_some_and(|&fuel| self.fuel <= fuel) {
            return Err(crate::error::Error::new("kernel resource limit exceeded".into()));
        }
        let _frame = crate::diag::enter(crate::diag::Phase::DefEq, a.raw(), b.raw());
        self.diag_repeat(crate::diag::Phase::DefEq, a, Some(b));
        let fuel = self.fuel;
        let result = match self.defeq_uncached(a, b, ctx, depth, proofs) {
            Ok(result) => result,
            Err(err) => {
                if self.fuel == 0 && err.message.contains("kernel resource limit") {
                    self.exhausted_defeq.insert(key, fuel);
                }
                return Err(err);
            }
        };
        if persistent {
            self.session_caches.defeq.insert((a, b, proofs), result);
        } else {
            self.defeq_cache.insert(key, result);
        }
        Ok(result)
    }

    /// A completed earlier result of `defeq(a, b, ctx, _, proofs)`, if any.
    fn cached_defeq(
        &mut self,
        a: ExprId,
        b: ExprId,
        ctx: &[ExprId],
        proofs: bool,
    ) -> Option<bool> {
        if a == b {
            return Some(true);
        }
        if self.session && self.closed(a) && self.closed(b) {
            return self.session_caches.defeq.get(&(a, b, proofs)).copied();
        }
        let context = if self.arena.highest_bvar(a).is_none() && self.arena.highest_bvar(b).is_none() {
            0
        } else {
            self.context_id(ctx)
        };
        self.defeq_cache.get(&(a, b, context, proofs)).copied()
    }

    fn defeq_uncached(
        &mut self,
        mut a: ExprId,
        mut b: ExprId,
        ctx: &mut Vec<ExprId>,
        depth: usize,
        proofs: bool,
    ) -> Result<bool> {
        let next = depth + 1;
        self.tick(depth)?;
        if proofs && self.known_proofs_equal(a, b, ctx, next)? {
            return Ok(true);
        }
        let mut evaluated = false;
        loop {
            self.tick(depth)?;
            a = self.core_whnf(a, next)?;
            b = self.core_whnf(b, next)?;
            if a == b {
                return Ok(true);
            }
            if proofs
                && let Some(equal) = self.proof_irrelevance(a, b, ctx, next)?
            {
                return Ok(equal);
            }
            // Closed terms the fast evaluator has already shown to reduce to
            // different data in an earlier comparison: every step of this loop
            // is a reduction, so the original sides differ too.
            if self.known_refuted_closed(a, b) {
                return Ok(false);
            }
            // A closed computation compared with a Boolean constant, as in
            // proofs by reflection (`cert = true` by `rfl`): evaluate it.
            if !evaluated {
                evaluated = true;
                if self.is_bool_constant(b)
                    && !self.is_bool_constant(a)
                    && let Some(value) = self.evaluate_decision(a, next)?
                {
                    return Ok(value == b || &self.arena.get(value) == &self.arena.get(b));
                }
                if self.is_bool_constant(a)
                    && !self.is_bool_constant(b)
                    && let Some(value) = self.evaluate_decision(b, next)?
                {
                    return Ok(value == a || &self.arena.get(value) == &self.arena.get(a));
                }
            }

            if matches!(&self.arena.get(a), Node::Pi(..) | Node::Lam(..))
                && matches!(&self.arena.get(b), Node::Pi(..) | Node::Lam(..))
            {
                return self.compare_heads(a, b, ctx, next, proofs);
            }
            if let (Node::Proj(s, i, x), Node::Proj(t, j, y)) =
                (self.arena.get(a), self.arena.get(b))
                && s == t
                && i == j
                && self.try_congruence((a, b), &[(x, y)], ctx, next, proofs, 2048)?
            {
                return Ok(true);
            }
            let (f, xs) = self.spine(a, next)?;
            let (g, ys) = self.spine(b, next)?;
            if f == g
                && xs.len() == ys.len()
                && !xs.is_empty()
                && matches!(&self.arena.get(f), Node::Local(index) if self.locals[*index].1.is_none())
            {
                return self.compare_heads(a, b, ctx, next, proofs);
            }
            // The same constant with universe levels written differently
            // (`max u v` and `max v u`) is the same head.
            let same_head = f == g || self.same_constant(f, g)?;
            // An inductive type former (`Eq`, `List`, `Array`, ...) never reduces
            // and never inhabits `Prop`, so comparing its arguments directly via
            // `compare_heads` is exact and avoids re-evaluating arguments inside
            // `closed_values_compare` after a mismatch has already been proven.
            if same_head
                && xs.len() == ys.len()
                && !xs.is_empty()
                && let Node::Const(name, _) = self.arena.get(f)
                && self.is_inductive(name)
            {
                return self.compare_heads(a, b, ctx, next, proofs);
            }
            // Constructor injectivity, cheap-first: for a saturated
            // constructor head (same constant, same universe levels), a
            // definitional mismatch in any field refutes the whole
            // application. Try fields whose heads are already known
            // (constructor/literal-headed terms) with exact defeq first, so
            // a cheap refutation (e.g. a Bool field) avoids evaluating
            // expensive sibling fields. The congruence probe below cannot
            // conclude from a mismatch, so without this the fallthrough
            // re-evaluates the expensive fields. `spine` lists arguments
            // last-first, so the fields are the first `c_fields` entries.
            // Proofs (a constructor of a `Prop`) are equal regardless of
            // their fields, so the refutation needs a non-`Prop` type or
            // proof irrelevance off.
            if same_head
                && xs.len() == ys.len()
                && !xs.is_empty()
                && let Node::Const(ctor_name, _) = self.arena.get(f)
                && self.is_constructor(&ctor_name)
                && let Some((c_params, c_fields, never_prop)) = self.constructor_info(&ctor_name)
                && xs.len() == c_params + c_fields
                && (never_prop || !proofs)
            {
                for i in 0..c_fields {
                    let (x, y) = (xs[i], ys[i]);
                    if x == y {
                        continue;
                    }
                    if self.head_known(x) && self.head_known(y) && !self.defeq(x, y, ctx, next, proofs)? {
                        return Ok(false);
                    }
                }
            }
            if xs.len() == ys.len() && !xs.is_empty() && (same_head || xs == ys) {
                let mut pairs = xs
                    .iter()
                    .copied()
                    .zip(ys.iter().copied())
                    .rev()
                    .collect::<Vec<_>>();
                if !same_head && xs == ys {
                    pairs.insert(0, (f, g));
                }
                pairs.retain(|(a, b)| a != b);
                let limit = if same_head && pairs.len() == 1 {
                    CONGRUENCE_FUEL_SINGLE
                } else {
                    CONGRUENCE_FUEL
                };
                if self.try_congruence((a, b), &pairs, ctx, next, proofs, limit)? {
                    return Ok(true);
                }
            }

            let canonical_succ = |head| matches!(&self.arena.get(head), Node::Const(name, levels) if name.as_str() == super::literal::NAT_SUCC && levels.is_empty());
            let (f_succ, g_succ) = (canonical_succ(f), canonical_succ(g));
            if (f_succ || g_succ) && self.has_nat() {
                let (left, tail_a) = self.successor_tail(a, next)?;
                let (right, tail_b) = self.successor_tail(b, next)?;
                if tail_a == tail_b && left + right > 0 {
                    return Ok(left == right);
                }
            }
            if matches!(&self.arena.get(a), Node::Nat(_)) && g_succ && ys.len() == 1 {
                let constructor = self.nat_constructor(a);
                if let Node::App(_, predecessor) = self.arena.get(constructor) {
                    return self.defeq(predecessor, ys[0], ctx, next, proofs);
                }
                return Ok(false);
            }
            if matches!(&self.arena.get(b), Node::Nat(_)) && f_succ && xs.len() == 1 {
                let constructor = self.nat_constructor(b);
                if let Node::App(_, predecessor) = self.arena.get(constructor) {
                    return self.defeq(xs[0], predecessor, ctx, next, proofs);
                }
                return Ok(false);
            }
            if let Some(value) = self.erased_decision(a, next)? {
                a = value;
                continue;
            }
            if let Some(value) = self.erased_decision(b, next)? {
                b = value;
                continue;
            }
            if let Some(value) = self.probe_eliminator(a, f, &xs, next)? {
                a = value;
                continue;
            }
            if let Some(value) = self.probe_eliminator(b, g, &ys, next)? {
                b = value;
                continue;
            }
            if let Some(value) = self.reduce_symbolic_nat(a, next)? {
                a = value;
                continue;
            }
            if let Some(value) = self.reduce_symbolic_nat(b, next)? {
                b = value;
                continue;
            }
            // Prefer revealing a definition on the other side to evaluating a literal operand.
            if self.is_native_application(a)
                && !self.is_native_application(b)
                && let Some(unfolded) = self.unfold_head(b, next)?
            {
                b = unfolded;
                continue;
            }
            if self.is_native_application(b)
                && !self.is_native_application(a)
                && let Some(unfolded) = self.unfold_head(a, next)?
            {
                a = unfolded;
                continue;
            }
            if let Some(value) = self.reduce_native(a, next)? {
                a = value;
                continue;
            }
            if let Some(value) = self.reduce_native(b, next)? {
                b = value;
                continue;
            }
            // Like Lean's `try_unfold_proj_app`: when only one side can be
            // delta-unfolded and the other is a projection application,
            // reduce the projection first instead of unfolding the
            // (possibly expensive) definition.
            let a_delta = self.is_delta_head(f);
            let b_delta = self.is_delta_head(g);
            if b_delta
                && !a_delta
                && let Some(value) = self.unfold_projection_application(a, next)?
            {
                a = value;
                continue;
            }
            if a_delta
                && !b_delta
                && let Some(value) = self.unfold_projection_application(b, next)?
            {
                b = value;
                continue;
            }
            let first = self.unfold_head(a, next)?;
            let second = self.unfold_head(b, next)?;
            match (first, second) {
                (Some(x), Some(y)) => {
                    let height = |head| match &self.arena.get(head) {
                        Node::Const(name, _)
                            if matches!(
                                name.as_str(),
                                "s3:ite"
                                    | "s4:dite"
                                    | "s9:Decidables7:casesOn"
                                    | "s9:Decidables3:rec"
                            ) =>
                        {
                            u32::MAX
                        }
                        Node::Const(name, _) => self.fast_const(*name).map_or(0, |fc| fc.height),
                        _ => 0,
                    };
                    let l = height(f);
                    let r = height(g);
                    if l >= r {
                        a = x;
                    }
                    if l <= r {
                        b = y;
                    }
                    continue;
                }
                (Some(x), None) => {
                    a = x;
                    continue;
                }
                (None, Some(y)) => {
                    b = y;
                    continue;
                }
                (None, None) => (),
            }
            break;
        }
        if proofs && self.known_proofs_equal(a, b, ctx, next)? {
            return Ok(true);
        }
        // `closed_values_compare` evaluates both sides fully; for
        // same-head applications that attempt repeats at every level of a
        // constructor descent (inconclusive at each level, then descending
        // anyway), costing cubic time on e.g. successor towers. Same-head
        // applications are decided exactly by congruence/`compare_heads`
        // below, so only use the evaluator shortcut when heads differ.
        let same_head_app = {
            let (f, xs) = self.spine(a, next)?;
            let (g, ys) = self.spine(b, next)?;
            f == g && xs.len() == ys.len()
        };
        if !same_head_app
            && let Some(equal) = self.closed_values_compare(a, b, next)?
        {
            return Ok(equal);
        }
        let a = self.whnf(a, next)?;
        let b = self.whnf(b, next)?;
        self.compare_heads(a, b, ctx, next, proofs)
    }

    /// Whether two heads are the same constant at equal universe levels.
    fn same_constant(&mut self, f: ExprId, g: ExprId) -> Result<bool> {
        let (Node::Const(x, us), Node::Const(y, vs)) = (self.arena.get(f), self.arena.get(g))
        else {
            return Ok(false);
        };
        if x != y || us.len() != vs.len() {
            return Ok(false);
        }
        for (u, v) in us.iter().zip(vs.iter()) {
            if !self.level_eq(*u, *v)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Whether `e`'s head is already known without unfolding: a
    /// constructor-headed application or a literal. Used to order
    /// constructor-field comparisons cheap-first.
    fn head_known(&mut self, mut e: ExprId) -> bool {
        loop {
            match self.arena.get(e) {
                Node::App(fun, _) => e = fun,
                Node::Const(name, _) => return self.is_constructor(&name),
                Node::Nat(_) | Node::String(_) | Node::ByteArray(_) => return true,
                _ => return false,
            }
        }
    }

    fn try_congruence(
        &mut self,
        (a, b): (ExprId, ExprId),
        pairs: &[(ExprId, ExprId)],
        ctx: &mut Vec<ExprId>,
        depth: usize,
        proofs: bool,
        limit: usize,
    ) -> Result<bool> {
        let context = if self.arena.highest_bvar(a).is_none() && self.arena.highest_bvar(b).is_none() {
            0
        } else {
            self.context_id(ctx)
        };
        let key = (a, b, context, proofs);
        if self.congruence_failures.contains(&key) {
            return Ok(false);
        }
        // Congruence needs every pair equal: one pair already known to
        // differ refutes it without comparing the others, which may be the
        // deep remainders of the same unrolled computation.
        for &(x, y) in pairs {
            if self.cached_defeq(x, y, ctx, proofs) == Some(false) {
                self.congruence_failures.insert(key);
                return Ok(false);
            }
        }
        let result = self.try_congruence_uncached(pairs, ctx, depth, proofs, limit)?;
        if !result {
            self.congruence_failures.insert(key);
        }
        Ok(result)
    }

    fn try_congruence_uncached(
        &mut self,
        pairs: &[(ExprId, ExprId)],
        ctx: &mut Vec<ExprId>,
        depth: usize,
        proofs: bool,
        limit: usize,
    ) -> Result<bool> {
        let budget = self.fuel;
        self.fuel = budget.min(limit);
        let comparison: Result<bool> = self.probe(depth, |kernel| {
            for &(a, b) in pairs {
                if !kernel.defeq(a, b, ctx, depth, proofs)? {
                    return Ok(false);
                }
            }
            Ok(true)
        });
        self.fuel += budget - budget.min(limit);
        match comparison {
            Err(err)
                if err.message.contains("kernel resource limit")
                    || err.message.contains("kernel recursion limit") =>
            {
                Ok(false)
            }
            other => other,
        }
    }

    fn known_proofs_equal(
        &mut self,
        a: ExprId,
        b: ExprId,
        ctx: &mut Vec<ExprId>,
        depth: usize,
    ) -> Result<bool> {
        let (a_context, b_context) = (self.term_context(a, ctx), self.term_context(b, ctx));
        if let (Some(&a_ty), Some(&b_ty)) = (
            self.known_type((a, a_context)).as_ref(),
            self.known_type((b, b_context)).as_ref(),
        ) && a_ty == b_ty
        {
            let sort = self.sort_of_type(a_ty, ctx, depth)?;
            return self.level_eq(sort, Univ::ZERO);
        }
        Ok(false)
    }

    /// Lean's `is_def_eq_proof_irrel`: if `a` is a proof, compare its type
    /// with `b`'s type instead of reducing both proofs.  This stops large
    /// proof terms from being unfolded during conversion checking.
    fn proof_irrelevance(
        &mut self,
        a: ExprId,
        b: ExprId,
        ctx: &mut Vec<ExprId>,
        depth: usize,
    ) -> Result<Option<bool>> {
        let a_context = self.term_context(a, ctx);
        let a_ty = match self.known_type((a, a_context)) {
            Some(ty) => ty,
            None => match self.infer_type(a, ctx, depth) {
                Ok(ty) => ty,
                Err(_) => return Ok(None),
            },
        };
        let sort = self.sort_of_type(a_ty, ctx, depth)?;
        if !self.level_eq(sort, Univ::ZERO)? {
            return Ok(None);
        }
        let b_context = self.term_context(b, ctx);
        let b_ty = match self.known_type((b, b_context)) {
            Some(ty) => ty,
            None => match self.infer_type(b, ctx, depth) {
                Ok(ty) => ty,
                Err(_) => return Ok(None),
            },
        };
        self.defeq(a_ty, b_ty, ctx, depth, true).map(Some)
    }

    fn compare_heads(
        &mut self,
        a: ExprId,
        b: ExprId,
        ctx: &mut Vec<ExprId>,
        next: usize,
        proofs: bool,
    ) -> Result<bool> {
        if a == b {
            return Ok(true);
        }
        match (self.arena.get(a), self.arena.get(b)) {
            (Node::String(x), Node::String(y)) => return Ok(x == y),
            (Node::ByteArray(x), Node::ByteArray(y)) => {
                return Ok(x == y || x.as_bytes() == y.as_bytes());
            }
            (Node::Nat(x), Node::Nat(y)) => return Ok(x == y),
            // A literal against `Nat.succ x`: compare the predecessor with `x`.
            (Node::Nat(n), Node::App(f, x)) | (Node::App(f, x), Node::Nat(n))
                if self.has_nat()
                    && matches!(&self.arena.get(f), Node::Const(name, levels)
                        if name.as_str() == super::literal::NAT_SUCC && levels.is_empty()) =>
            {
                if n.is_zero() {
                    return Ok(false);
                }
                let pred = self.intern(Node::Nat(n.pred()));
                return self.defeq(pred, x, ctx, next, proofs);
            }
            (Node::String(value), _) if !self.format_v32 => {
                let expanded = self.string_constructor(value.as_str())?;
                return self.defeq(expanded, b, ctx, next, proofs);
            }
            (_, Node::String(value)) if !self.format_v32 => {
                let expanded = self.string_constructor(value.as_str())?;
                return self.defeq(a, expanded, ctx, next, proofs);
            }
            _ => (),
        }
        let equal = match (self.arena.get(a), self.arena.get(b)) {
            (Node::Local(x), Node::Local(y)) => x == y,
            (Node::Bvar(x), Node::Bvar(y)) => x == y,
            (Node::Sort(u), Node::Sort(v)) => self.level_eq(u, v)?,
            (Node::Const(n, us), Node::Const(m, vs)) if n == m && us.len() == vs.len() => {
                let mut equal = true;
                for (u, v) in us.iter().zip(vs.iter()) {
                    if !self.level_eq(*u, *v)? {
                        equal = false;
                        break;
                    }
                }
                equal
            }
            (Node::Proj(s, i, x), Node::Proj(t, j, y)) if s == t && i == j => {
                self.defeq(x, y, ctx, next, proofs)?
            }
            (Node::App(f, x), Node::App(g, y)) => {
                // The result is a conjunction: a mismatch of the arguments
                // already established (typically by the congruence probe on
                // the same spines) decides it without first comparing the
                // functions, which for stuck eliminators means descending
                // their whole (possibly deep) branches.
                if self.cached_defeq(x, y, ctx, proofs) == Some(false) {
                    false
                } else {
                    self.defeq(f, g, ctx, next, proofs)? && self.defeq(x, y, ctx, next, proofs)?
                }
            }
            (Node::Pi(d, x), Node::Pi(e, y)) | (Node::Lam(d, x), Node::Lam(e, y)) => {
                if !self.defeq(d, e, ctx, next, proofs)? {
                    return Ok(false);
                }
                let local = self.open_local(d, None);
                let x = self.instantiate(x, local, next)?;
                let y = self.instantiate(y, local, next)?;
                self.defeq(x, y, ctx, next, proofs)?
            }
            (Node::Lam(d, body), _) => self.eta(d, body, b, ctx, next, proofs)?,
            (_, Node::Lam(d, body)) => self.eta(d, body, a, ctx, next, proofs)?,
            _ => false,
        };
        if equal || !proofs {
            return Ok(equal);
        }
        // Sorts and Pi types are never proofs.
        if matches!(&self.arena.get(a), Node::Sort(_) | Node::Pi(..))
            || matches!(&self.arena.get(b), Node::Sort(_) | Node::Pi(..))
        {
            return Ok(false);
        }
        let a_ty = self.infer_type(a, ctx, next)?;
        let eta = self.structure_eta(a, b, a_ty, ctx, next)?;
        if eta {
            return Ok(true);
        }
        let sort = self.sort_of_type(a_ty, ctx, next)?;
        if !self.level_eq(sort, Univ::ZERO)? {
            return Ok(false);
        }
        crate::diag::count(crate::diag::Counter::ProofIrrelevance);
        let b_ty = self.infer_type(b, ctx, next)?;
        // The propositions may themselves contain proofs (`Option.get o h`),
        // so proof irrelevance stays on while comparing them.
        self.defeq(a_ty, b_ty, ctx, next, true)
    }

    fn eta(
        &mut self,
        domain: ExprId,
        body: ExprId,
        other: ExprId,
        ctx: &mut Vec<ExprId>,
        depth: usize,
        proofs: bool,
    ) -> Result<bool> {
        let ty = self.infer_type(other, ctx, depth + 1)?;
        let ty = self.whnf(ty, depth + 1)?;
        let Node::Pi(other_domain, _) = self.arena.get(ty) else {
            return Ok(false);
        };
        if !self.defeq(domain, other_domain, ctx, depth + 1, proofs)? {
            return Ok(false);
        }
        let arg = self.open_local(domain, None);
        let body = self.instantiate(body, arg, depth + 1)?;
        let app = self.intern(Node::App(other, arg));
        crate::diag::count(crate::diag::Counter::Eta);
        self.defeq(body, app, ctx, depth + 1, proofs)
    }
}

/// Fuel for comparing the arguments of two applications of the same head
/// before unfolding it (Lean's `is_def_eq_args` in lazy delta reduction, which
/// has no limit). Too little makes both sides unfold, which can cost far more.
const CONGRUENCE_FUEL: usize = 1 << 18;
/// The same when only one argument differs.
const CONGRUENCE_FUEL_SINGLE: usize = 1 << 22;

/// Names of the constructor-injectivity test environment.
#[cfg(test)]
pub(super) struct ConstructorFixture {
    pub ty: crate::arena::name::Name,
    pub cheap_ctors: [crate::arena::name::Name; 2],
    pub mk: crate::arena::name::Name,
    pub other: crate::arena::name::Name,
    pub chain_end: crate::arena::name::Name,
}

/// An environment where two constructor applications differ in a cheap field
/// and in an expensive one: an opaque `T : Type` with `a b : T`, definitions
/// `d0 := a` and `d{i+1} := d{i}` up to `d{depth}` (so `d{depth}` against `b`
/// costs `depth` unfoldings), an enumeration `E` with constructors `E.x E.y`,
/// and a structure `S (α : Type) : Type` with `S.mk : α → E → S α`: one
/// parameter and two fields, so argument and field positions differ.
#[cfg(test)]
pub(super) fn constructor_fixture(k: &mut Kernel, depth: usize) -> ConstructorFixture {
    use crate::arena::{level::Levels, name::{Name, Params}};
    use std::sync::Arc;
    let constant = |k: &mut Kernel, name: Name| k.intern(Node::Const(name, Levels::empty()));
    let ty = k.intern(Node::Sort(Univ::ONE));
    let ty_name = Name::new("s1:T");
    k.register(ty_name, Params::EMPTY, ty, None, false, false);
    let t = constant(k, ty_name);
    let (a, other) = (Name::new("s1:a"), Name::new("s1:b"));
    k.register(a, Params::EMPTY, t, None, false, false);
    k.register(other, Params::EMPTY, t, None, false, false);
    let mut value = constant(k, a);
    let mut chain_end = a;
    for i in 0..=depth {
        let digits = i.to_string();
        chain_end = Name::new(&format!("s{}:d{digits}", digits.len() + 1));
        k.register(chain_end, Params::EMPTY, t, Some(value), true, false);
        k.set_height(chain_end, i as u64 + 1);
        value = constant(k, chain_end);
    }
    let recursor = |rules: Vec<(Name, ExprId, usize)>, params: usize, structure: Option<Name>| {
        super::recursor::Recursor {
            structure,
            structure_sort: None,
            major_sort_check: false,
            direct_rules: Vec::new(),
            num_minors: rules.len(),
            rules,
            params: Vec::new(),
            num_params: params,
            constructor_params: params,
            num_motives: 1,
            num_indices: 0,
            is_recursive: false,
            k_indices: None,
        }
    };
    // The recursors are never applied: their rules only list constructors.
    let unused_rhs = ty;
    let (e, cheap_ctors) = (Name::new("s1:E"), [Name::new("s1:Es1:x"), Name::new("s1:Es1:y")]);
    k.register(e, Params::EMPTY, ty, None, false, false);
    let e_ty = constant(k, e);
    for ctor in cheap_ctors {
        k.register(ctor, Params::EMPTY, e_ty, None, false, false);
    }
    let rules = cheap_ctors.iter().map(|&c| (c, unused_rhs, 0)).collect();
    Arc::make_mut(&mut k.recursors).insert(Name::new("s1:Es3:rec"), recursor(rules, 0, None));
    let (structure, mk) = (Name::new("s1:S"), Name::new("s1:Ss2:mk"));
    let type_to_type = k.intern(Node::Pi(ty, ty));
    k.register(structure, Params::EMPTY, type_to_type, None, false, false);
    let s = constant(k, structure);
    let (alpha, alpha_up) = (k.intern(Node::Bvar(0)), k.intern(Node::Bvar(2)));
    let s_alpha = k.intern(Node::App(s, alpha_up));
    let mk_ty = k.intern(Node::Pi(e_ty, s_alpha));
    let mk_ty = k.intern(Node::Pi(alpha, mk_ty));
    let mk_ty = k.intern(Node::Pi(ty, mk_ty));
    k.register(mk, Params::EMPTY, mk_ty, None, false, false);
    let rules = vec![(mk, unused_rhs, 2)];
    Arc::make_mut(&mut k.recursors).insert(Name::new("s1:Ss3:rec"), recursor(rules, 1, Some(structure)));
    Arc::make_mut(&mut k.inductives).extend([e, structure]);
    Arc::make_mut(&mut k.structures).insert(
        structure,
        super::projection::Structure { ctor: mk, num_params: 1, fields: 2, eta: true },
    );
    Arc::make_mut(&mut k.ctor_structures).insert(mk, (structure, 1, 2));
    ConstructorFixture { ty: ty_name, cheap_ctors, mk, other, chain_end }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::arena::{level::Levels, name::{Name, Params}};

    /// A kernel with an opaque type `T : Type`, opaque `f g : T → T` and
    /// distinct opaque `a b : T`, returning `(T, f, g, a, b)`.
    fn opaque_kernel(k: &mut Kernel) -> [ExprId; 5] {
        k.refuel();
        let constant = |k: &mut Kernel, name: &str, ty: ExprId| {
            let name = Name::new(name);
            k.register(name, Params::EMPTY, ty, None, false, false);
            k.intern(Node::Const(name, Levels::empty()))
        };
        let sort = k.intern(Node::Sort(Univ::ONE));
        let t = constant(k, "s1:T", sort);
        let arrow = k.intern(Node::Pi(t, t));
        let f = constant(k, "s1:f", arrow);
        let g = constant(k, "s1:g", arrow);
        let a = constant(k, "s1:a", t);
        let b = constant(k, "s1:b", t);
        [t, f, g, a, b]
    }

    #[test]
    fn compare_heads_uses_cached_argument_mismatch() {
        let mut k = Kernel::default();
        let [_, f, g, a, b] = opaque_kernel(&mut k);
        let mut ctx = Vec::new();
        assert!(!k.defeq(a, b, &mut ctx, 0, false).unwrap());
        let (fa, gb) = (k.intern(Node::App(f, a)), k.intern(Node::App(g, b)));
        // Without fuel, comparing the differing functions `f` and `g` would
        // fail with a resource limit: the known argument mismatch decides
        // the comparison before that.
        k.fuel = 0;
        assert!(!k.compare_heads(fa, gb, &mut ctx, 0, false).unwrap());
        // The cached result is for `proofs = false` only: with proof
        // irrelevance on, the functions are compared (and run out of fuel).
        let err = k.compare_heads(fa, gb, &mut ctx, 0, true).unwrap_err();
        assert!(err.message.contains("kernel resource limit"));
    }

    /// `chain` unfolds through `n` aliases `C000 := a`, `C001 := C000`, ...;
    /// returns the aliases, outermost last.
    fn alias_chain(k: &mut Kernel, t: ExprId, a: ExprId, n: u64) -> Vec<ExprId> {
        let mut chain = Vec::new();
        let mut value = a;
        for i in 0..n {
            let name = Name::new(&format!("s4:C{i:03}"));
            k.register(name, Params::EMPTY, t, Some(value), true, false);
            k.set_height(name, i + 2);
            value = k.intern(Node::Const(name, Levels::empty()));
            chain.push(value);
        }
        chain
    }

    #[test]
    fn recorded_refutation_decides_lazy_delta() {
        let mut k = Kernel::default();
        let [t, _, _, a, b] = opaque_kernel(&mut k);
        let chain = alias_chain(&mut k, t, a, 128);
        let top = chain[127];
        let mut ctx = Vec::new();
        // Unfolding all 128 aliases needs more fuel than this.
        const FUEL: usize = 64;
        k.fuel = FUEL;
        let err = k.defeq(top, b, &mut ctx, 0, false).unwrap_err();
        assert!(err.message.contains("kernel resource limit"));
        // A refutation of a pair that lazy delta reaches after a few
        // unfoldings (recorded either way round) decides the comparison.
        k.clear_working_state();
        k.refuted_closed
            .insert(super::super::fast_eval::closed_pair_key(b, chain[124]));
        k.fuel = FUEL;
        assert!(!k.defeq(top, b, &mut ctx, 0, false).unwrap());
        assert!(!k.defeq(b, top, &mut ctx, 0, false).unwrap());
        // It is dropped with the declaration's terms.
        k.discard_temporary(k.arena.checkpoint());
        assert!(k.refuted_closed.is_empty());
        k.fuel = FUEL;
        assert!(k.defeq(top, b, &mut ctx, 0, false).is_err());
    }

    #[test]
    fn congruence_uses_cached_pair_mismatch() {
        let mut k = Kernel::default();
        let [_, f, g, a, b] = opaque_kernel(&mut k);
        let mut ctx = Vec::new();
        assert!(!k.defeq(a, b, &mut ctx, 0, false).unwrap());
        let (fa, gb) = (k.intern(Node::App(f, a)), k.intern(Node::App(g, b)));
        let pairs = [(f, g), (a, b)];
        assert!(!k.try_congruence((fa, gb), &pairs, &mut ctx, 1, false, 1 << 10).unwrap());
        // `(f, g)` was never compared, and the refutation is remembered.
        assert_eq!(k.cached_defeq(f, g, &ctx, false), None);
        assert!(k.congruence_failures.contains(&(fa, gb, 0, false)));
        // Without a cached mismatch, the pairs are compared in order.
        assert!(!k.try_congruence((fa, gb), &pairs, &mut ctx, 1, true, 1 << 10).unwrap());
        assert_eq!(k.cached_defeq(f, g, &ctx, true), Some(false));
    }

    #[test]
    fn constructor_refutes_on_cheap_field_before_expensive_one() {
        let mut k = Kernel::default();
        k.refuel();
        let fx = super::constructor_fixture(&mut k, 4096);
        let c = |k: &mut Kernel, name| k.intern(Node::Const(name, Levels::empty()));
        let (t, mk) = (c(&mut k, fx.ty), c(&mut k, fx.mk));
        let (x, y) = (c(&mut k, fx.cheap_ctors[0]), c(&mut k, fx.cheap_ctors[1]));
        let (expensive, other) = (c(&mut k, fx.chain_end), c(&mut k, fx.other));
        // `S.mk T d4096 E.x` against `S.mk T b E.y`: the cheap field is the
        // last argument, which `spine` lists first.
        let pair = |k: &mut Kernel, value, tag| {
            let f = k.intern(Node::App(mk, t));
            let f = k.intern(Node::App(f, value));
            k.intern(Node::App(f, tag))
        };
        let (lhs, rhs) = (pair(&mut k, expensive, x), pair(&mut k, other, y));
        // Far less fuel than unfolding the definition chain takes: only the
        // `E` field can decide the comparison within it.
        k.fuel = 512;
        let mut ctx = Vec::new();
        assert!(!k.defeq(lhs, rhs, &mut ctx, 0, true).unwrap());
    }

    #[test]
    fn cached_defeq_separates_proof_flag_and_context() {
        let mut k = Kernel::default();
        let [t, f, ..] = opaque_kernel(&mut k);
        let (x0, x1) = (k.intern(Node::Bvar(0)), k.intern(Node::Bvar(1)));
        let (f0, f1) = (k.intern(Node::App(f, x0)), k.intern(Node::App(f, x1)));
        let mut two = vec![t, t];
        assert!(!k.defeq(f0, f1, &mut two, 0, false).unwrap());
        assert_eq!(k.cached_defeq(f0, f1, &two, false), Some(false));
        assert_eq!(k.cached_defeq(f0, f1, &two, true), None);
        // Open terms are cached per context: another context knows nothing.
        let three = vec![t, t, t];
        assert_eq!(k.cached_defeq(f0, f1, &three, false), None);
        assert_eq!(k.cached_defeq(f0, f0, &three, false), Some(true));
    }
}
