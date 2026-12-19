use super::Kernel;
use crate::{
    arena::expr::{ExprId, Node},
    error::{Error, Result},
};

impl Kernel {
    fn normal_forms(
        &self,
        delta: bool,
        core: bool,
        id: ExprId,
    ) -> &crate::hash::HashMap<ExprId, ExprId> {
        if !self.erase_decidable && self.session && self.closed(id) {
            return &self.session_caches.normal_forms[usize::from(delta) + 2 * usize::from(core)];
        }
        if core && !self.erase_decidable {
            return &self.core_whnf_cache;
        }
        match (self.erase_decidable, delta) {
            (true, true) => &self.erased_whnf_cache,
            (true, false) => &self.erased_cheap_cache,
            (false, true) => &self.whnf_cache,
            (false, false) => &self.cheap_whnf_cache,
        }
    }

    fn normal_forms_mut(
        &mut self,
        delta: bool,
        core: bool,
        id: ExprId,
    ) -> &mut crate::hash::HashMap<ExprId, ExprId> {
        if !self.erase_decidable && self.session && self.closed(id) {
            return &mut self.session_caches.normal_forms
                [usize::from(delta) + 2 * usize::from(core)];
        }
        if core && !self.erase_decidable {
            return &mut self.core_whnf_cache;
        }
        match (self.erase_decidable, delta) {
            (true, true) => &mut self.erased_whnf_cache,
            (true, false) => &mut self.erased_cheap_cache,
            (false, true) => &mut self.whnf_cache,
            (false, false) => &mut self.cheap_whnf_cache,
        }
    }

    /// Speculatively normalize a Boolean decision without constructing proof
    /// arguments. Any attempt to scrutinize an erased proof aborts the probe.
    /// Only the closed Boolean constructors are committed to the kernel.
    pub(super) fn erased_decision(&mut self, id: ExprId, depth: usize) -> Result<Option<ExprId>> {
        if self.erase_decidable {
            return Ok(None);
        }
        let (head, arity) = self.arena.application_shape(id);
        if arity != 2
            || !matches!(&self.arena.get(head), Node::Const(name, levels)
            if name.as_str() == "s9:Decidables6:decide" && levels.is_empty())
        {
            return Ok(None);
        }
        if let Some(value) = self.evaluate_decision(id, depth + 1)? {
            return Ok(Some(value));
        }
        self.erase_decidable = true;
        let value = self.whnf(id, depth + 1);
        self.erase_decidable = false;
        match value {
            Ok(value)
                if matches!(&self.arena.get(value), Node::Const(name, levels)
                if levels.is_empty() && matches!(name.as_str(), "s4:Bools4:true" | "s4:Bools5:false")) =>
            {
                Ok(Some(value))
            }
            Ok(_) => Ok(None),
            Err(err) if err.message == "erased proof demanded during reduction" => Ok(None),
            Err(err) => Err(err),
        }
    }

    /// A string literal is definitionally its constructor form; reveal that
    /// form where a projection or recursor needs a constructor.
    pub(super) fn expand_string_literal(
        &mut self,
        term: ExprId,
        delta: bool,
        depth: usize,
    ) -> Result<ExprId> {
        if self.format_v32 {
            return Ok(term);
        }
        let Node::String(value) = self.arena.get(term) else {
            return Ok(term);
        };
        let expanded = self.string_constructor(value.as_str())?;
        if delta {
            self.whnf(expanded, depth + 1)
        } else {
            self.cheap_whnf(expanded, depth + 1)
        }
    }

    fn is_immediate_whnf(&self, id: ExprId) -> bool {
        matches!(
            &self.arena.get(id),
            Node::Bvar(_)
                | Node::Nat(_)
                | Node::String(_)
                | Node::ByteArray(_)
                | Node::Sort(_)
                | Node::Lam(..)
                | Node::Pi(..)
        )
    }

    pub(super) fn whnf(&mut self, id: ExprId, depth: usize) -> Result<ExprId> {
        if self.is_immediate_whnf(id) {
            return Ok(id);
        }
        if let Some(&reduced) = self.normal_forms(true, false, id).get(&id) {
            crate::diag::count(crate::diag::Counter::WhnfHit);
            return Ok(reduced);
        }
        crate::diag::count(crate::diag::Counter::WhnfMiss);
        let _frame = crate::diag::enter(crate::diag::Phase::Whnf, id.raw(), 0);
        self.diag_repeat(crate::diag::Phase::Whnf, id, None);
        let mut path = [None; 8];
        let reduced = self.whnf_uncached(id, depth, true, false, &mut path)?;
        for visited in path.into_iter().flatten() {
            self.normal_forms_mut(true, false, visited).insert(visited, reduced);
        }
        Ok(reduced)
    }

    /// Reduction without unfolding definitions, except that the major
    /// premise of a recursor or quotient is fully reduced, as Lean's
    /// `whnf_core` does between the steps of lazy unfolding.
    pub(super) fn core_whnf(&mut self, id: ExprId, depth: usize) -> Result<ExprId> {
        if self.is_immediate_whnf(id) {
            return Ok(id);
        }
        if let Some(&reduced) = self.normal_forms(false, true, id).get(&id) {
            crate::diag::count(crate::diag::Counter::WhnfHit);
            return Ok(reduced);
        }
        crate::diag::count(crate::diag::Counter::WhnfMiss);
        let _frame = crate::diag::enter(crate::diag::Phase::CoreWhnf, id.raw(), 0);
        self.diag_repeat(crate::diag::Phase::CoreWhnf, id, None);
        let mut path = [None; 8];
        let reduced = self.whnf_uncached(id, depth, false, true, &mut path)?;
        for visited in path.into_iter().flatten() {
            self.normal_forms_mut(false, true, visited).insert(visited, reduced);
        }
        Ok(reduced)
    }

    pub(super) fn cheap_whnf(&mut self, id: ExprId, depth: usize) -> Result<ExprId> {
        if self.is_immediate_whnf(id) {
            return Ok(id);
        }
        if let Some(&reduced) = self.normal_forms(false, false, id).get(&id) {
            crate::diag::count(crate::diag::Counter::WhnfHit);
            return Ok(reduced);
        }
        crate::diag::count(crate::diag::Counter::WhnfMiss);
        let _frame = crate::diag::enter(crate::diag::Phase::CheapWhnf, id.raw(), 0);
        self.diag_repeat(crate::diag::Phase::CheapWhnf, id, None);
        let mut path = [None; 8];
        let reduced = self.whnf_uncached(id, depth, false, false, &mut path)?;
        for visited in path.into_iter().flatten() {
            self.normal_forms_mut(false, false, visited).insert(visited, reduced);
        }
        Ok(reduced)
    }

    fn whnf_uncached(
        &mut self,
        mut id: ExprId,
        depth: usize,
        delta: bool,
        core: bool,
        path: &mut [Option<ExprId>; 8],
    ) -> Result<ExprId> {
        let mut length = 0;
        loop {
            let cached = self.normal_forms(delta, core, id).get(&id);
            if let Some(&reduced) = cached {
                return Ok(reduced);
            }
            if length < path.len() {
                path[length] = Some(id);
                length += 1;
            }
            self.tick(depth)?;
            if let Some(body) = self.peel_redexes(id, depth + 1)? {
                id = body;
                continue;
            }
            match self.arena.get(id) {
                Node::ErasedProof => {
                    return Err(Error::new("erased proof demanded during reduction".into()));
                }
                Node::Local(index) => {
                    if delta && let Some(value) = self.locals[index].1 {
                        id = value;
                    } else {
                        return Ok(id);
                    }
                }
                Node::Let(_, value, body) => {
                    crate::diag::count(crate::diag::Counter::Zeta);
                    id = self.instantiate(body, value, depth + 1)?;
                }
                Node::Const(name, levels) => {
                    if name.as_str() == super::literal::NAT_ZERO
                        && levels.is_empty()
                        && self.has_nat()
                    {
                        return Ok(self.intern(Node::Nat(crate::arena::lit::NatLit::ZERO)));
                    }
                    if !delta {
                        return Ok(id);
                    }
                    // Keep a bare natively implemented operation folded: once
                    // applied, native evaluation handles it (and falls back to
                    // the definition), whereas its unfolded body would compute
                    // by unary recursion.
                    if levels.is_empty() && self.native_operation(&name).is_some() {
                        return Ok(id);
                    }
                    let Some(value) = self.unfold_value(&name) else {
                        return Ok(id);
                    };
                    let params = self.raw_constant(&name).expect("constant not found in environment").params;
                    crate::diag::count(crate::diag::Counter::Delta);
                    id = self.instantiate_levels(value, &params, &levels, depth + 1)?;
                }
                Node::Proj(name, index, value) => {
                    let reduced = if delta {
                        self.whnf(value, depth + 1)?
                    } else {
                        self.cheap_whnf(value, depth + 1)?
                    };
                    let reduced = self.expand_string_literal(reduced, delta, depth + 1)?;
                    if let Some(field) =
                        self.reduce_projection(&name, index as usize, reduced, depth + 1)?
                    {
                        crate::diag::count(crate::diag::Counter::Proj);
                        id = field;
                    } else if reduced == value {
                        return Ok(id);
                    } else {
                        return Ok(self.intern(Node::Proj(name, index, reduced)));
                    }
                }
                Node::App(..) => {
                    if delta && let Some(value) = self.erased_decision(id, depth + 1)? {
                        return Ok(value);
                    }
                    if self.erase_decidable {
                        let (head, arity) = self.arena.application_shape(id);
                        if arity == 2
                            && matches!(&self.arena.get(head), Node::Const(name, _) if matches!(name.as_str(), "s9:Decidables6:isTrue" | "s9:Decidables7:isFalse"))
                        {
                            let erased = self.intern(Node::ErasedProof);
                            return Ok(self.apply(head, [erased, erased]));
                        }
                    }
                    if delta && let Some(value) = self.reduce_native(id, depth + 1)? {
                        id = value;
                        continue;
                    }
                    if let Some(value) = self.reduce_recursor(id, depth + 1, delta, core)? {
                        id = value;
                        continue;
                    }
                    let (head, _) = self.arena.application_shape(id);
                    if let Node::Const(name, levels) = self.arena.get(head) {
                        if !delta {
                            return Ok(id);
                        }
                        let Some(value) = self.unfold_value(&name) else {
                            return Ok(id);
                        };
                        let params = self.raw_constant(&name).expect("constant not found in environment").params;
                        crate::diag::count(crate::diag::Counter::Delta);
                        let fun = self.instantiate_levels(value, &params, &levels, depth + 1)?;
                        let (_, mut args) = self.spine(id, depth + 1)?;
                        args.reverse();
                        id = self.apply_lambdas(fun, &args, depth + 1)?;
                        continue;
                    }
                    let fun = if delta {
                        self.whnf(head, depth + 1)?
                    } else {
                        self.cheap_whnf(head, depth + 1)?
                    };
                    if self.arena.expr_eq(fun, head) && !matches!(&self.arena.get(fun), Node::Lam(..)) {
                        return Ok(id);
                    }
                    let (_, mut args) = self.spine(id, depth + 1)?;
                    args.reverse();
                    id = self.apply_lambdas(fun, &args, depth + 1)?;
                }
                _ => return Ok(id),
            }
        }
    }
    fn peel_redexes(&mut self, mut term: ExprId, depth: usize) -> Result<Option<ExprId>> {
        let mut locals = Vec::new();
        let first = self.locals.len();
        loop {
            let (ty, arg, body) = match self.arena.get(term) {
                Node::App(fun, arg) => match self.arena.get(fun) {
                    Node::Lam(ty, body) => {
                        crate::diag::count(crate::diag::Counter::Beta);
                        (ty, arg, body)
                    }
                    _ => break,
                },
                Node::Let(ty, value, body) => {
                    crate::diag::count(crate::diag::Counter::Zeta);
                    (ty, value, body)
                }
                _ => break,
            };
            self.tick(depth)?;
            let ty = self.materialize_locals(ty, &locals, depth + 1)?;
            let value = self.materialize_locals(arg, &locals, depth + 1)?;
            locals.push(self.open_local(ty, Some(value)));
            term = body;
        }
        if locals.is_empty() {
            return Ok(None);
        }
        let term = self.materialize_locals(term, &locals, depth + 1)?;
        Ok(Some(self.close_reduction_locals(
            term,
            first,
            self.locals.len(),
            depth + 1,
        )?))
    }

    pub(super) fn probe_eliminator(
        &mut self,
        term: ExprId,
        head: ExprId,
        args: &[ExprId],
        depth: usize,
    ) -> Result<Option<ExprId>> {
        if self.failed_probes.contains(&term) {
            return Ok(None);
        }
        let budget = self.fuel;
        self.fuel = budget.min(1024);
        let result = (|| -> Result<Option<ExprId>> {
            match self.arena.get(head) {
                Node::Const(name, _)
                    if self.recursors.contains_key(&name) || self.quotients.contains(&name) =>
                {
                    let arity = if let Some(rec) = self.recursors.get(&name) {
                        rec.num_params + rec.num_indices + rec.num_motives + rec.num_minors + 1
                    } else if name.as_str() == "s4:Quots4:lift" {
                        6
                    } else {
                        5
                    };
                    if args.len() < arity {
                        return Ok(None);
                    }
                    let extra = args.len() - arity;
                    let saturated = self.apply(head, args[extra..].iter().rev().copied());
                    let reduced = self.reduce_recursor(saturated, depth + 1, true, false)?;
                    Ok(reduced.map(|value| self.apply(value, args[..extra].iter().rev().copied())))
                }
                Node::Proj(name, index, value) => {
                    let value = self.whnf(value, depth + 1)?;
                    let value = self.expand_string_literal(value, true, depth + 1)?;
                    let reduced =
                        self.reduce_projection(&name, index as usize, value, depth + 1)?;
                    Ok(reduced.map(|value| self.apply(value, args.iter().rev().copied())))
                }
                _ => Ok(None),
            }
        })();
        self.fuel += budget - budget.min(1024);
        match result {
            Err(err)
                if err.message.contains("kernel resource limit")
                    || err.message.contains("kernel recursion limit") =>
            {
                self.failed_probes.insert(term);
                Ok(None)
            }
            result => result,
        }
    }

    pub(super) fn bounded_whnf(
        &mut self,
        term: ExprId,
        depth: usize,
        limit: usize,
    ) -> Result<Option<ExprId>> {
        if self.failed_probes.contains(&term) {
            return Ok(None);
        }
        let budget = self.fuel;
        self.fuel = budget.min(limit);
        let result = self.probe(depth, |kernel| kernel.whnf(term, depth));
        self.fuel += budget - budget.min(limit);
        match result {
            Ok(value) if !self.arena.expr_eq(value, term) => Ok(Some(value)),
            Ok(_) => Ok(None),
            Err(err)
                if err.message.contains("kernel resource limit")
                    || err.message.contains("kernel recursion limit") =>
            {
                self.failed_probes.insert(term);
                Ok(None)
            }
            Err(err) => Err(err),
        }
    }

    /// The value to unfold for `name`: definitions carry theirs in the
    /// environment, while theorem values are kept separately so that checking
    /// them does not expose them as ordinary definitions.
    pub(super) fn unfold_value(&self, name: &crate::arena::name::Name) -> Option<ExprId> {
        self.raw_constant(name).and_then(|decl| decl.value)
    }

    /// Reduce a recursor's major premise, unfolding theorem values as Lean's
    /// full `whnf` does.  General delta-reduction deliberately keeps theorem
    /// proofs folded; only the major premise of a recursor needs their values
    /// to expose a constructor (e.g. a proof used as the major of `And.rec`).
    pub(super) fn whnf_theorems(&mut self, id: ExprId, depth: usize) -> Result<ExprId> {
        let mut current = self.whnf(id, depth)?;
        loop {
            let (head, _) = self.arena.application_shape(current);
            let Node::Const(name, levels) = self.arena.get(head) else {
                break;
            };
            let Some(value) = self.resolve_theorem_value(&name)? else {
                break;
            };
            let params = self.raw_constant(&name).expect("constant not found in environment").params;
            crate::diag::count(crate::diag::Counter::Delta);
            let fun = self.instantiate_levels(value, &params, &levels, depth + 1)?;
            let (_, mut args) = self.spine(current, depth + 1)?;
            args.reverse();
            current = self.apply_lambdas(fun, &args, depth + 1)?;
            current = self.whnf(current, depth + 1)?;
        }
        Ok(current)
    }

    /// Whether `head` is a constant with a definition to unfold.
    pub(super) fn is_delta_head(&self, head: ExprId) -> bool {
        matches!(&self.arena.get(head), Node::Const(name, _)
            if self.unfold_value(name).is_some())
    }

    /// Lean's `try_unfold_proj_app`: reduce a projection application by
    /// fully reducing the projected structure, then head-normalize
    /// without delta.
    pub(super) fn unfold_projection_application(
        &mut self,
        term: ExprId,
        depth: usize,
    ) -> Result<Option<ExprId>> {
        let (head, arity) = self.arena.application_shape(term);
        let Node::Proj(name, index, value) = self.arena.get(head) else {
            return Ok(None);
        };
        let structure = self.whnf(value, depth + 1)?;
        let Some(field) = self.reduce_projection(&name, index as usize, structure, depth + 1)? else {
            return Ok(None);
        };
        let args = if arity == 0 {
            Vec::new()
        } else {
            self.spine(term, depth + 1)?.1
        };
        let applied = self.apply(field, args.into_iter().rev());
        let reduced = self.core_whnf(applied, depth + 1)?;
        Ok((!self.arena.expr_eq(reduced, term)).then_some(reduced))
    }

    pub(super) fn unfold_head(&mut self, term: ExprId, depth: usize) -> Result<Option<ExprId>> {
        let (head, arity) = self.arena.application_shape(term);
        let expansion = match &self.arena.get(head) {
            Node::Proj(..) => true,
            Node::Const(name, _) => {
                self.unfold_value(name).is_some() || self.recursors.contains_key(name)
            }
            _ => false,
        };
        if !expansion {
            return Ok(None);
        }
        let mut args = if arity == 0 {
            Vec::new()
        } else {
            self.spine(term, depth)?.1
        };
        let unfolded = match self.arena.get(head) {
            Node::Proj(name, index, value) => {
                let Some(value) = self.unfold_head(value, depth + 1)? else {
                    return Ok(None);
                };
                self.intern(Node::Proj(name, index, value))
            }
            Node::Const(name, levels) => {
                if let Some(value) = self.unfold_value(&name) {
                    let params = self.raw_constant(&name).expect("constant not found in environment").params;
                    crate::diag::count(crate::diag::Counter::Delta);
                    self.instantiate_levels(value, &params, &levels, depth + 1)?
                } else if let Some(rec) = self.recursors.get(&name)
                    && args.len()
                        >= rec.num_params + rec.num_indices + rec.num_motives + rec.num_minors + 1
                {
                    let major = args.len()
                        - rec.num_params
                        - rec.num_indices
                        - rec.num_motives
                        - rec.num_minors
                        - 1;
                    let major_term = args[major];
                    let value = if self.is_native_application(major_term) {
                        self.bounded_whnf(major_term, depth + 1, 512)?
                    } else {
                        None
                    };
                    let value = if let Some(value) = value {
                        value
                    } else {
                        let Some(value) = self.unfold_head(major_term, depth + 1)? else {
                            return Ok(None);
                        };
                        value
                    };
                    args[major] = value;
                    head
                } else {
                    return Ok(None);
                }
            }
            _ => return Ok(None),
        };
        Ok(Some(self.apply(unfolded, args.into_iter().rev())))
    }
}
