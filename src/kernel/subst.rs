use super::Kernel;
use crate::{
    arena::{
        expr::{ExprId, Node},
        level::{Levels, Univ},
        name::Name,
    },
    error::{Error, Result},
};

impl Kernel {
    fn rewrite(
        &mut self,
        id: ExprId,
        binders: usize,
        depth: usize,
        var: &impl Fn(&mut Self, usize, usize, usize) -> Result<Node>,
        level: &impl Fn(Univ) -> Univ,
        change_levels: bool,
    ) -> Result<ExprId> {
        let _frame = crate::diag::enter(crate::diag::Phase::Subst, id.raw(), 0);
        // `var` may rewrite another term meanwhile, with a table of its own.
        let mut cache = std::mem::take(&mut self.rewrite_cache);
        let result =
            self.rewrite_cached(id, binders, depth, var, level, change_levels, &mut cache);
        if cache.capacity() <= super::RESET_CAPACITY {
            cache.clear();
            self.rewrite_cache = cache;
        }
        result
    }

    fn rewrite_cached(
        &mut self,
        id: ExprId,
        binders: usize,
        depth: usize,
        var: &impl Fn(&mut Self, usize, usize, usize) -> Result<Node>,
        level: &impl Fn(Univ) -> Univ,
        change_levels: bool,
        cache: &mut crate::hash::HashMap<(ExprId, usize), ExprId>,
    ) -> Result<ExprId> {
        if !change_levels
            && self
                .arena
                .highest_bvar(id)
                .is_none_or(|index| index < binders)
        {
            return Ok(id);
        }
        if let Some(&result) = cache.get(&(id, binders)) {
            return Ok(result);
        }
        self.tick(depth)?;
        crate::diag::count(crate::diag::Counter::Rewrite);
        let original = self.arena.get(id);
        let mut go = |id, binders| {
            self.rewrite_cached(id, binders, depth + 1, var, level, change_levels, cache)
        };
        let result = match original {
            Node::Nat(_) | Node::String(_) | Node::ByteArray(_) | Node::Local(_) | Node::ErasedProof => id,
            Node::Bvar(i) => {
                let next = var(self, i, binders, depth)?;
                if matches!(next, Node::Bvar(j) if j == i) {
                    id
                } else {
                    self.arena.intern(next)
                }
            }
            Node::Sort(u) => {
                if !change_levels || !u.has_param() {
                    id
                } else {
                    let next = level(u);
                    if next == u {
                        id
                    } else {
                        self.arena.intern(Node::Sort(next))
                    }
                }
            }
            Node::Const(n, us) => {
                if !change_levels || !us.has_param() {
                    id
                } else {
                    let next = Levels::from_univs(
                        &us.iter().copied().map(level).collect::<Vec<_>>(),
                    );
                    if next == us {
                        id
                    } else {
                        self.arena.intern(Node::Const(n, next))
                    }
                }
            }
            Node::App(f, x) => {
                let (nf, nx) = (go(f, binders)?, go(x, binders)?);
                if nf == f && nx == x {
                    id
                } else {
                    self.arena.intern(Node::App(nf, nx))
                }
            }
            Node::Lam(a, b) => {
                let (na, nb) = (go(a, binders)?, go(b, binders + 1)?);
                if na == a && nb == b {
                    id
                } else {
                    self.arena.intern(Node::Lam(na, nb))
                }
            }
            Node::Pi(a, b) => {
                let (na, nb) = (go(a, binders)?, go(b, binders + 1)?);
                if na == a && nb == b {
                    id
                } else {
                    self.arena.intern(Node::Pi(na, nb))
                }
            }
            Node::Proj(name, index, expr) => {
                let ne = go(expr, binders)?;
                if ne == expr {
                    id
                } else {
                    self.arena.intern(Node::Proj(name, index, ne))
                }
            }
            Node::Let(a, v, b) => {
                let (na, nv, nb) = (go(a, binders)?, go(v, binders)?, go(b, binders + 1)?);
                if na == a && nv == v && nb == b {
                    id
                } else {
                    self.arena.intern(Node::Let(na, nv, nb))
                }
            }
        };
        cache.insert((id, binders), result);
        Ok(result)
    }

    /// Which loose bound variables `term` may refer to: bit `i` for index `i`,
    /// bit 63 for any index from 63 up. It over-approximates (an index that
    /// drops below 63 under a binder sets every bit it may land on), so the
    /// lowest set bit is a lower bound of the lowest loose index.
    fn loose_mask(&mut self, term: ExprId) -> u64 {
        const HIGH: u64 = 1 << 63;
        if self.arena.highest_bvar(term).is_none() {
            return 0;
        }
        if let Some(&mask) = self.loose_mask_cache.get(&term) {
            return mask;
        }
        let under = |mask: u64| (mask >> 1) | if mask & HIGH != 0 { HIGH | HIGH >> 1 } else { 0 };
        let mask = match self.arena.get(term) {
            Node::Bvar(index) => 1 << index.min(63),
            Node::App(a, b) => self.loose_mask(a) | self.loose_mask(b),
            Node::Lam(a, b) | Node::Pi(a, b) => self.loose_mask(a) | under(self.loose_mask(b)),
            Node::Let(a, b, c) => {
                self.loose_mask(a) | self.loose_mask(b) | under(self.loose_mask(c))
            }
            Node::Proj(_, _, value) => self.loose_mask(value),
            _ => 0,
        };
        self.loose_mask_cache.insert(term, mask);
        mask
    }

    /// What a computation on `term`, which has loose bound variables, under
    /// the `locals` stack depends on: the innermost local it may refer to (each
    /// local is fresh, so it determines every local below it and the stack
    /// height, given the term), or, when it refers only to variables outside
    /// the stack, the stack height and the context `ctx` if given.
    pub(super) fn scope_key(
        &mut self,
        term: ExprId,
        locals: &[ExprId],
        ctx: Option<&[ExprId]>,
    ) -> u64 {
        let lowest = self.loose_mask(term).trailing_zeros() as usize;
        if lowest < locals.len() {
            u64::from(locals[locals.len() - 1 - lowest].raw())
        } else {
            let ctx_id = ctx.map_or(0, |ctx| self.context_id(ctx));
            1 << 63 | u64::from(ctx_id) << 32 | locals.len() as u64
        }
    }

    pub(super) fn materialize_locals(
        &mut self,
        term: ExprId,
        locals: &[ExprId],
        depth: usize,
    ) -> Result<ExprId> {
        if locals.is_empty() || self.arena.highest_bvar(term).is_none() {
            return Ok(term);
        }
        let key = (term, self.scope_key(term, locals, None));
        if let Some(&result) = self.materialize_cache.get(&key) {
            return Ok(result);
        }
        let result = self.rewrite(
            term,
            0,
            depth,
            &|kernel, index, cutoff, _| {
                if index < cutoff {
                    return Ok(Node::Bvar(index));
                }
                let offset = index - cutoff;
                if offset >= locals.len() {
                    return Ok(Node::Bvar(index - locals.len()));
                }
                Ok(kernel.arena.get(locals[locals.len() - 1 - offset]))
            },
            &|u| u,
            false,
        )?;
        self.materialize_cache.insert(key, result);
        Ok(result)
    }

    pub(super) fn close_reduction_locals(
        &mut self,
        term: ExprId,
        first: usize,
        end: usize,
        depth: usize,
    ) -> Result<ExprId> {
        self.close_reduction_at(
            term,
            first..end,
            0,
            depth,
            &mut crate::hash::HashMap::default(),
        )
    }

    fn close_reduction_at(
        &mut self,
        term: ExprId,
        locals: std::ops::Range<usize>,
        binders: usize,
        depth: usize,
        cache: &mut crate::hash::HashMap<(ExprId, usize), ExprId>,
    ) -> Result<ExprId> {
        if self
            .arena
            .highest_local(term)
            .is_none_or(|i| i < locals.start)
        {
            return Ok(term);
        }
        if let Some(&result) = cache.get(&(term, binders)) {
            return Ok(result);
        }
        self.tick(depth)?;
        let node = self.arena.get(term);
        if let Node::Local(i) = node
            && locals.contains(&i)
        {
            let value = self.locals[i].1.expect("a reduction local is assigned");
            let value = self.close_reduction_at(value, locals, 0, depth + 1, cache)?;
            let result = self.lift(value, binders, depth + 1)?;
            cache.insert((term, binders), result);
            return Ok(result);
        }
        let mut go = |term, binders| {
            self.close_reduction_at(term, locals.clone(), binders, depth + 1, cache)
        };
        let result = match node {
            Node::App(a, b) => {
                let (na, nb) = (go(a, binders)?, go(b, binders)?);
                if na == a && nb == b { term } else { self.intern(Node::App(na, nb)) }
            }
            Node::Pi(a, b) => {
                let (na, nb) = (go(a, binders)?, go(b, binders + 1)?);
                if na == a && nb == b { term } else { self.intern(Node::Pi(na, nb)) }
            }
            Node::Lam(a, b) => {
                let (na, nb) = (go(a, binders)?, go(b, binders + 1)?);
                if na == a && nb == b { term } else { self.intern(Node::Lam(na, nb)) }
            }
            Node::Let(a, b, c) => {
                let (na, nb, nc) = (go(a, binders)?, go(b, binders)?, go(c, binders + 1)?);
                if na == a && nb == b && nc == c { term } else { self.intern(Node::Let(na, nb, nc)) }
            }
            Node::Proj(name, index, value) => {
                let nv = go(value, binders)?;
                if nv == value { term } else { self.intern(Node::Proj(name, index, nv)) }
            }
            _ => term,
        };
        cache.insert((term, binders), result);
        Ok(result)
    }

    pub(super) fn close_local(
        &mut self,
        term: ExprId,
        local: ExprId,
        value: Option<ExprId>,
        depth: usize,
    ) -> Result<ExprId> {
        let Node::Local(local) = self.arena.get(local) else {
            unreachable!("only an opened binder can be closed");
        };
        self.close_local_at(
            term,
            local,
            value,
            0,
            depth,
            &mut crate::hash::HashMap::default(),
        )
    }

    fn close_local_at(
        &mut self,
        term: ExprId,
        local: usize,
        value: Option<ExprId>,
        binders: usize,
        depth: usize,
        cache: &mut crate::hash::HashMap<(ExprId, usize), ExprId>,
    ) -> Result<ExprId> {
        if self
            .arena
            .highest_local(term)
            .is_none_or(|highest| highest < local)
        {
            return if value.is_none() {
                self.lift_from(term, 1, binders, depth)
            } else {
                Ok(term)
            };
        }
        if let Some(&result) = cache.get(&(term, binders)) {
            return Ok(result);
        }
        self.tick(depth)?;
        let node = self.arena.get(term);
        let mut go =
            |term, binders| self.close_local_at(term, local, value, binders, depth + 1, cache);
        let result = match node {
            Node::Local(id) if id == local => {
                if let Some(value) = value {
                    return self.lift(value, binders, depth + 1);
                }
                self.intern(Node::Bvar(binders))
            }
            Node::Bvar(index) if value.is_none() && index >= binders => {
                let next = index
                    .checked_add(1)
                    .ok_or_else(|| Error::new("bound variable index overflow".into()))?;
                self.intern(Node::Bvar(next))
            }
            Node::App(a, b) => {
                let (na, nb) = (go(a, binders)?, go(b, binders)?);
                if na == a && nb == b { term } else { self.intern(Node::App(na, nb)) }
            }
            Node::Pi(a, b) => {
                let (na, nb) = (go(a, binders)?, go(b, binders + 1)?);
                if na == a && nb == b { term } else { self.intern(Node::Pi(na, nb)) }
            }
            Node::Lam(a, b) => {
                let (na, nb) = (go(a, binders)?, go(b, binders + 1)?);
                if na == a && nb == b { term } else { self.intern(Node::Lam(na, nb)) }
            }
            Node::Let(a, b, c) => {
                let (na, nb, nc) = (go(a, binders)?, go(b, binders)?, go(c, binders + 1)?);
                if na == a && nb == b && nc == c { term } else { self.intern(Node::Let(na, nb, nc)) }
            }
            Node::Proj(name, index, value) => {
                let nv = go(value, binders)?;
                if nv == value { term } else { self.intern(Node::Proj(name, index, nv)) }
            }
            _ => term,
        };
        cache.insert((term, binders), result);
        Ok(result)
    }

    pub(super) fn uses_binder(&mut self, id: ExprId, depth: usize) -> Result<bool> {
        let mask = self.arena.bvar_mask(id);
        if (mask & 1) == 0 {
            return Ok(false);
        }
        if (mask & crate::arena::interner::BVAR_MASK_OVERFLOW) == 0 {
            return Ok(true);
        }
        let mut pending = vec![(id, 0usize)];
        let mut visited = crate::hash::HashSet::default();
        while let Some((id, target)) = pending.pop() {
            if self
                .arena
                .highest_bvar(id)
                .is_none_or(|index| index < target)
            {
                continue;
            }
            if target < crate::arena::interner::BVAR_MASK_BITS {
                let m = self.arena.bvar_mask(id);
                if (m & (1u64 << target)) == 0 {
                    continue;
                }
                if (m & crate::arena::interner::BVAR_MASK_OVERFLOW) == 0 {
                    return Ok(true);
                }
            }
            if !visited.insert((id, target)) {
                continue;
            }
            self.tick(depth)?;
            match self.arena.get(id) {
                Node::Bvar(i) if i == target => return Ok(true),
                Node::App(a, b) => pending.extend([(a, target), (b, target)]),
                Node::Lam(a, b) | Node::Pi(a, b) => pending.extend([(a, target), (b, target + 1)]),
                Node::Let(a, v, b) => pending.extend([(a, target), (v, target), (b, target + 1)]),
                Node::Proj(_, _, value) => pending.push((value, target)),
                _ => (),
            }
        }
        Ok(false)
    }

    pub(super) fn lift(&mut self, id: ExprId, amount: usize, depth: usize) -> Result<ExprId> {
        self.lift_from(id, amount, 0, depth)
    }

    /// Whether a term mentions a loose bound variable below `bound`.
    pub(super) fn has_loose_below(&mut self, id: ExprId, bound: usize) -> Result<bool> {
        if bound == 0 {
            return Ok(false);
        }
        let mask = self.arena.bvar_mask(id);
        if mask == 0 {
            return Ok(false);
        }
        if bound <= crate::arena::interner::BVAR_MASK_BITS {
            let target_mask = (1u64 << bound) - 1;
            if (mask & target_mask) == 0 {
                return Ok(false);
            }
            if (mask & crate::arena::interner::BVAR_MASK_OVERFLOW) == 0 {
                return Ok(true);
            }
        }
        let mut pending = vec![(id, 0usize)];
        let mut visited = crate::hash::HashSet::default();
        while let Some((id, binders)) = pending.pop() {
            if self
                .arena
                .highest_bvar(id)
                .is_none_or(|index| index < binders)
            {
                continue;
            }
            if !visited.insert((id, binders)) {
                continue;
            }
            self.tick(0)?;
            match self.arena.get(id) {
                Node::Bvar(index) => {
                    if index >= binders && index - binders < bound {
                        return Ok(true);
                    }
                }
                Node::App(a, b) => pending.extend([(a, binders), (b, binders)]),
                Node::Lam(a, b) | Node::Pi(a, b) => {
                    pending.extend([(a, binders), (b, binders + 1)])
                }
                Node::Let(a, v, b) => {
                    pending.extend([(a, binders), (v, binders), (b, binders + 1)]);
                }
                Node::Proj(_, _, value) => pending.push((value, binders)),
                _ => (),
            }
        }
        Ok(false)
    }

    /// Remove the `amount` innermost binders a term does not use: every loose
    /// bound variable decreases by `amount`. The caller ensures that no loose
    /// variable below `amount` occurs.
    pub(super) fn lower_loose(
        &mut self,
        id: ExprId,
        amount: usize,
        depth: usize,
    ) -> Result<ExprId> {
        if amount == 0 {
            return Ok(id);
        }
        self.rewrite(
            id,
            0,
            depth,
            &|_, index, cutoff, _| {
                Ok(Node::Bvar(if index < cutoff {
                    index
                } else {
                    index - amount
                }))
            },
            &|u| u,
            false,
        )
    }

    pub(super) fn lift_from(
        &mut self,
        id: ExprId,
        amount: usize,
        cutoff: usize,
        depth: usize,
    ) -> Result<ExprId> {
        if amount == 0
            || self
                .arena
                .highest_bvar(id)
                .is_none_or(|index| index < cutoff)
        {
            return Ok(id);
        }
        let key = (id, amount, cutoff);
        if let Some(&result) = self.lift_cache.get(&key) {
            return Ok(result);
        }
        let result = self.rewrite(
            id,
            cutoff,
            depth,
            &|_, i, cutoff, _| {
                let index = if i < cutoff {
                    i
                } else {
                    i.checked_add(amount)
                        .ok_or_else(|| Error::new("bound variable index overflow".into()))?
                };
                Ok(Node::Bvar(index))
            },
            &|u| u,
            false,
        )?;
        self.lift_cache.insert(key, result);
        Ok(result)
    }

    pub(super) fn instantiate(
        &mut self,
        body: ExprId,
        arg: ExprId,
        depth: usize,
    ) -> Result<ExprId> {
        if self.arena.highest_bvar(body).is_none() {
            return Ok(body);
        }
        let key = (body, arg);
        if let Some(&result) = self.instantiate_cache.get(&key) {
            crate::diag::count(crate::diag::Counter::InstantiateHit);
            return Ok(result);
        }
        crate::diag::count(crate::diag::Counter::InstantiateMiss);
        let result = self.rewrite(
            body,
            0,
            depth,
            &|kernel, i, cutoff, depth| {
                if i == cutoff {
                    let lifted = kernel.lift(arg, cutoff, depth + 1)?;
                    Ok(kernel.arena.get(lifted))
                } else {
                    Ok(Node::Bvar(if i > cutoff { i - 1 } else { i }))
                }
            },
            &|u| u,
            false,
        )?;
        self.instantiate_cache.insert(key, result);
        Ok(result)
    }

    /// Substitute `args` for the loose bound variables `0..args.len()` of
    /// `body`, the last argument for variable 0 (the body under as many
    /// binders as there are arguments).
    pub(super) fn instantiate_many(
        &mut self,
        body: ExprId,
        args: &[ExprId],
        depth: usize,
    ) -> Result<ExprId> {
        match args.len() {
            0 => Ok(body),
            1 => self.instantiate(body, args[0], depth),
            used => {
                if self.arena.highest_bvar(body).is_none() {
                    return Ok(body);
                }
                self.rewrite(
                    body,
                    0,
                    depth,
                    &|kernel, index, scope, depth| {
                        if index < scope {
                            return Ok(Node::Bvar(index));
                        }
                        let index = index - scope;
                        if index < used {
                            let lifted = kernel.lift(args[used - index - 1], scope, depth + 1)?;
                            Ok(kernel.arena.get(lifted))
                        } else {
                            Ok(Node::Bvar(index + scope - used))
                        }
                    },
                    &|u| u,
                    false,
                )
            }
        }
    }

    pub(super) fn apply_lambdas(
        &mut self,
        mut fun: ExprId,
        args: &[ExprId],
        depth: usize,
    ) -> Result<ExprId> {
        let mut used = 0;
        while used < args.len() {
            let Node::Lam(_, body) = self.arena.get(fun) else {
                break;
            };
            fun = body;
            used += 1;
        }
        if used == 1 {
            fun = self.instantiate(fun, args[0], depth)?;
        } else if used > 1 {
            fun = self.rewrite(
                fun,
                0,
                depth,
                &|kernel, index, scope, depth| {
                    if index < scope {
                        return Ok(Node::Bvar(index));
                    }
                    let index = index - scope;
                    if index < used {
                        let lifted = kernel.lift(args[used - index - 1], scope, depth + 1)?;
                        Ok(kernel.arena.get(lifted))
                    } else {
                        Ok(Node::Bvar(index + scope - used))
                    }
                },
                &|u| u,
                false,
            )?;
        }
        Ok(self.apply(fun, args[used..].iter().copied()))
    }

    pub(super) fn instantiate_levels(
        &mut self,
        id: ExprId,
        params: &[Name],
        levels: &[Univ],
        depth: usize,
    ) -> Result<ExprId> {
        if params.len() != levels.len() {
            return Err(crate::error::Error::kinded(
                crate::error::ErrKind::UniverseArity,
                format!(
                    "universe level count mismatch: expected {}, got {}",
                    params.len(),
                    levels.len()
                ),
            ));
        }
        if params.is_empty() || !self.arena.has_univ_param(id) {
            return Ok(id);
        }
        let level_list = Levels::from_univs(levels);
        let key = (id, level_list, params.to_vec());
        if let Some(&result) = self.level_cache.get(&key) {
            return Ok(result);
        }
        let result = self.rewrite(
            id,
            0,
            depth,
            &|_, i, _, _| Ok(Node::Bvar(i)),
            &|level| {
                level.substitute(&|name| {
                    params
                        .iter()
                        .position(|&p| p == name)
                        .map_or_else(|| Univ::param(name), |i| levels[i])
                })
            },
            true,
        )?;
        self.level_cache.insert(key, result);
        Ok(result)
    }
}
