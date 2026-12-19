use super::Kernel;
use crate::{
    arena::{
        expr::{ExprId, Node},
        level::Univ,
    },
    error::{ErrKind, Error, Result},
};

impl Kernel {
    pub(super) fn sort_of(
        &mut self,
        id: ExprId,
        ctx: &mut Vec<ExprId>,
        depth: usize,
    ) -> Result<Univ> {
        let ty = self.infer(id, ctx, depth + 1)?;
        let ty = self.whnf(ty, depth + 1)?;
        match self.arena.get(ty) {
            Node::Sort(level) => Ok(level),
            _ => Err(Error::new("expected a type".into())),
        }
    }

    pub(super) fn infer(
        &mut self,
        id: ExprId,
        ctx: &mut Vec<ExprId>,
        depth: usize,
    ) -> Result<ExprId> {
        let key = (id, self.term_context(id, ctx));
        if let Some(ty) = self.cached_type(key) {
            crate::diag::count(crate::diag::Counter::InferHit);
            return Ok(ty);
        }
        crate::diag::count(crate::diag::Counter::InferMiss);
        let ty = self.infer_scoped(id, ctx, &mut Vec::new(), depth)?;
        self.cache_type(key, ty);
        Ok(ty)
    }

    /// The type of a term that is already known to be well typed, as Lean's
    /// `infer_type` (`infer_only`): arguments, binder domains and `let`
    /// values are not checked again. Used inside conversion and reduction.
    pub(super) fn infer_type(
        &mut self,
        id: ExprId,
        ctx: &mut Vec<ExprId>,
        depth: usize,
    ) -> Result<ExprId> {
        let saved = std::mem::replace(&mut self.infer_only, true);
        let result = self.infer(id, ctx, depth);
        self.infer_only = saved;
        result
    }

    /// `sort_of` for a term already known to be well typed (`infer_type`).
    pub(super) fn sort_of_type(
        &mut self,
        id: ExprId,
        ctx: &mut Vec<ExprId>,
        depth: usize,
    ) -> Result<Univ> {
        let saved = std::mem::replace(&mut self.infer_only, true);
        let result = self.sort_of(id, ctx, depth);
        self.infer_only = saved;
        result
    }

    /// A cached type: a checked result serves both modes, an unchecked one
    /// only `infer_only`.
    pub(super) fn cached_type(&self, key: (ExprId, u32)) -> Option<ExprId> {
        if self.session && key.1 == 0 && self.closed(key.0) {
            let checked = self.session_caches.checked.get(&(key.0, self.params_id)).copied();
            return if self.infer_only {
                checked.or_else(|| self.session_caches.types.get(&key.0).copied())
            } else {
                checked
            };
        }
        self.infer_cache.get(&key).copied().or_else(|| {
            if self.infer_only {
                self.infer_only_cache.get(&key).copied()
            } else {
                None
            }
        })
    }

    /// A known type of a well-typed term, checked or not.
    pub(super) fn known_type(&self, key: (ExprId, u32)) -> Option<ExprId> {
        if self.session && key.1 == 0 && self.closed(key.0) {
            return self
                .session_caches
                .checked
                .get(&(key.0, self.params_id))
                .or_else(|| self.session_caches.types.get(&key.0))
                .copied();
        }
        self.infer_cache
            .get(&key)
            .or_else(|| self.infer_only_cache.get(&key))
            .copied()
    }

    fn cache_type_checked(&mut self, key: (ExprId, u32), ty: ExprId) {
        let saved = std::mem::replace(&mut self.infer_only, false);
        self.cache_type(key, ty);
        self.infer_only = saved;
    }

    fn cache_type(&mut self, key: (ExprId, u32), ty: ExprId) {
        if self.session && key.1 == 0 && self.closed(key.0) {
            // A checked type depends on the declared universe parameters
            // (levels are validated against them); an unchecked one does not.
            if self.infer_only {
                self.session_caches.types.insert(key.0, ty);
            } else {
                self.session_caches.checked.insert((key.0, self.params_id), ty);
            }
            return;
        }
        if self.infer_only {
            self.infer_only_cache.insert(key, ty);
        } else {
            self.infer_cache.insert(key, ty);
        }
    }

    fn sort_scoped(
        &mut self,
        id: ExprId,
        ctx: &mut Vec<ExprId>,
        locals: &mut Vec<ExprId>,
        depth: usize,
    ) -> Result<Univ> {
        let ty = self.infer_scoped(id, ctx, locals, depth + 1)?;
        let ty = self.whnf(ty, depth + 1)?;
        match self.arena.get(ty) {
            Node::Sort(level) => Ok(level),
            _ => Err(Error::new("expected a type".into())),
        }
    }

    /// Binders are entered by pushing a local onto `locals` instead of
    /// substituting it, which would copy every body (quadratic for deep
    /// binders). A term with loose bound variables is cached by the
    /// innermost local it refers to (`scope_key`), so a subterm shared under
    /// different inner binders is still inferred once.
    fn infer_scoped(
        &mut self,
        id: ExprId,
        ctx: &mut Vec<ExprId>,
        locals: &mut Vec<ExprId>,
        depth: usize,
    ) -> Result<ExprId> {
        if self.arena.highest_bvar(id).is_none() || locals.is_empty() {
            let key = (id, self.term_context(id, ctx));
            if let Some(ty) = self.cached_type(key) {
                return Ok(ty);
            }
            let ty = self.infer_uncached(id, ctx, locals, depth)?;
            self.cache_type(key, ty);
            return Ok(ty);
        }
        let key = (id, self.scope_key(id, locals, Some(ctx)));
        let cached = self.scoped_infer_cache.get(&key).copied().or_else(|| {
            if self.infer_only {
                self.scoped_infer_only_cache.get(&key).copied()
            } else {
                None
            }
        });
        if let Some(ty) = cached {
            return Ok(ty);
        }
        let ty = self.infer_uncached(id, ctx, locals, depth)?;
        if self.infer_only {
            self.scoped_infer_only_cache.insert(key, ty);
        } else {
            self.scoped_infer_cache.insert(key, ty);
        }
        Ok(ty)
    }

    fn infer_uncached(
        &mut self,
        id: ExprId,
        ctx: &mut Vec<ExprId>,
        locals: &mut Vec<ExprId>,
        depth: usize,
    ) -> Result<ExprId> {
        let _frame = crate::diag::enter(crate::diag::Phase::Infer, id.raw(), 0);
        self.diag_repeat(crate::diag::Phase::Infer, id, None);
        self.tick(depth)?;
        let next = depth + 1;
        let node = match self.arena.get(id) {
            Node::ErasedProof => {
                return Err(Error::new("internal erased proof escaped reduction".into()));
            }
            Node::Nat(_) => return self.literal_type(super::literal::NAT),
            Node::String(_) => return self.literal_type(super::literal::STRING),
            Node::ByteArray(_) => return self.literal_type(super::literal::BYTE_ARRAY),
            Node::Local(index) => return Ok(self.locals[index].0),
            Node::Bvar(index) if index < locals.len() => {
                let Node::Local(index) = self.arena.get(locals[locals.len() - 1 - index]) else {
                    unreachable!()
                };
                return Ok(self.locals[index].0);
            }
            Node::Bvar(index) => {
                let index = index - locals.len();
                let Some(&ty) = ctx.iter().rev().nth(index) else {
                    return Err(unbound_variable(index));
                };
                return self.lift(ty, index + 1, next);
            }
            Node::Sort(level) => {
                if !self.infer_only {
                    self.validate_level(level, next)?;
                }
                Node::Sort(Univ::succ(level))
            }
            Node::Const(name, levels) => return self.infer_constant(name, levels, next),
            Node::App(..) if self.infer_only => return self.infer_app_only(id, ctx, locals, next),
            Node::App(fun, arg) => {
                let ty = self.infer_scoped(fun, ctx, locals, next)?;
                let ty = self.whnf(ty, next)?;
                let Node::Pi(domain, body) = self.arena.get(ty) else {
                    return Err(not_a_function());
                };
                let arg_ty = self.infer_scoped(arg, ctx, locals, next)?;
                if !self.defeq(domain, arg_ty, ctx, next, true)? {
                    return Err(self.argument_mismatch(domain, arg_ty));
                }
                if self.arena.highest_bvar(body).is_none() {
                    return Ok(body);
                }
                let arg = self.materialize_locals(arg, locals, next)?;
                let key = (arg, self.term_context(arg, ctx));
                self.cache_type_checked(key, arg_ty);
                return self.instantiate(body, arg, next);
            }
            Node::Lam(domain, body) => {
                if !self.infer_only {
                    self.sort_scoped(domain, ctx, locals, next)?;
                }
                let domain = self.materialize_locals(domain, locals, next)?;
                let local = self.open_local(domain, None);
                locals.push(local);
                let body_ty = self.infer_scoped(body, ctx, locals, next);
                locals.pop();
                Node::Pi(domain, self.close_local(body_ty?, local, None, next)?)
            }
            Node::Pi(domain, body) => {
                let a = self.sort_scoped(domain, ctx, locals, next)?;
                let domain = self.materialize_locals(domain, locals, next)?;
                let local = self.open_local(domain, None);
                locals.push(local);
                let b = self.sort_scoped(body, ctx, locals, next);
                locals.pop();
                Node::Sort(Univ::imax(a, b?))
            }
            Node::Proj(name, index, value) => {
                let value = self.materialize_locals(value, locals, next)?;
                return self.infer_projection(&name, index as usize, value, ctx, next);
            }
            Node::Let(ty, value, body) => return self.infer_let(ty, value, body, ctx, locals, next),
        };
        Ok(self.arena.intern(node))
    }

    // The arms of `infer_uncached` that are not on its deeply recursive
    // paths (applications and binders) live out of line, so their locals do
    // not enlarge every frame of a deep recursion: deeply nested terms touch
    // proportionally less stack.

    #[inline(never)]
    fn infer_constant(
        &mut self,
        name: crate::arena::name::Name,
        levels: crate::arena::level::Levels,
        next: usize,
    ) -> Result<ExprId> {
        if (!self.allow_unsafe && self.unsafe_constants.contains(&name))
            || (!self.allow_partial && self.partial_constants.contains(&name))
        {
            return Err(Error::new(format!(
                "disallowed unsafe or partial reference {}",
                name.as_str()
            )));
        }
        if !self.infer_only {
            for &level in levels.iter() {
                self.validate_level(level, next)?;
            }
        }
        crate::diag::count(crate::diag::Counter::EnvLookup);
        let decl = self
            .visible_constant(&name)
            .ok_or_else(|| Error::new(format!("unknown constant {}", name.as_str())))?;
        if levels.len() != decl.params.len() {
            return Err(Error::kinded(
                ErrKind::UniverseArity,
                format!("incorrect universe arity for {}", name.as_str()),
            ));
        }
        let (ty, params) = (decl.ty, decl.params.clone());
        self.instantiate_levels(ty, &params, &levels, next)
    }

    /// As Lean's `infer_app` with `infer_only`: peel the head's Pi binders
    /// for all arguments, substituting them in one pass where a Pi has to be
    /// exposed by reduction.
    #[inline(never)]
    fn infer_app_only(
        &mut self,
        id: ExprId,
        ctx: &mut Vec<ExprId>,
        locals: &mut Vec<ExprId>,
        next: usize,
    ) -> Result<ExprId> {
        let mut args = Vec::new();
        let mut head = id;
        while let Node::App(fun, arg) = self.arena.get(head) {
            args.push(arg);
            head = fun;
        }
        args.reverse();
        let mut ty = self.infer_scoped(head, ctx, locals, next)?;
        let mut first = 0;
        for index in 0..args.len() {
            if let Node::Pi(_, body) = self.arena.get(ty) {
                ty = body;
                continue;
            }
            let pending = self.materialize_all(&args[first..index], locals, next)?;
            ty = self.instantiate_many(ty, &pending, next)?;
            ty = self.whnf(ty, next)?;
            let Node::Pi(_, body) = self.arena.get(ty) else {
                return Err(not_a_function());
            };
            ty = body;
            first = index;
        }
        let pending = self.materialize_all(&args[first..], locals, next)?;
        self.instantiate_many(ty, &pending, next)
    }

    #[inline(never)]
    fn infer_let(
        &mut self,
        ty: ExprId,
        value: ExprId,
        body: ExprId,
        ctx: &mut Vec<ExprId>,
        locals: &mut Vec<ExprId>,
        next: usize,
    ) -> Result<ExprId> {
        if !self.infer_only {
            self.sort_scoped(ty, ctx, locals, next)?;
            let actual = self.infer_scoped(value, ctx, locals, next)?;
            let materialized = self.materialize_locals(ty, locals, next)?;
            if !self.defeq(materialized, actual, ctx, next, true)? {
                return Err(Error::kinded(ErrKind::TypeMismatch, "let value type mismatch"));
            }
        }
        let ty = self.materialize_locals(ty, locals, next)?;
        let value = self.materialize_locals(value, locals, next)?;
        let local = self.open_local(ty, Some(value));
        locals.push(local);
        let inferred = self.infer_scoped(body, ctx, locals, next);
        locals.pop();
        self.close_local(inferred?, local, Some(value), next)
    }

    #[cold]
    #[inline(never)]
    fn argument_mismatch(&self, domain: ExprId, arg_ty: ExprId) -> Error {
        Error::kinded(
            ErrKind::TypeMismatch,
            format!(
                "argument type mismatch: expected {}, found {}",
                self.render_bounded(domain, 40),
                self.render_bounded(arg_ty, 40)
            ),
        )
    }

    fn materialize_all(
        &mut self,
        args: &[ExprId],
        locals: &[ExprId],
        depth: usize,
    ) -> Result<Vec<ExprId>> {
        args.iter()
            .map(|&arg| self.materialize_locals(arg, locals, depth))
            .collect()
    }
}

#[cold]
#[inline(never)]
fn not_a_function() -> Error {
    Error::new("expected a function".into())
}

#[cold]
#[inline(never)]
fn unbound_variable(index: usize) -> Error {
    Error::new(format!("unbound variable {index}"))
}
