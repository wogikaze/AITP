//! Type inference and checking on values.

use super::*;

impl Kernel {
    pub(super) fn hc_declaration(
        &mut self,
        params: Params,
        mut ty: ExprId,
        value: Option<ExprId>,
        theorem: bool,
    ) -> R<()> {
        // Disjoint declarations share canonical universe parameters, so
        // that they share values.
        let canon = self.h_canonical(params.len());
        let ctx = self.h_root(params, canon);
        if let Some(mut rhs) = value {
            let mut env = ctx;
            let mut used = 0u32;
            while let Some((da, ta)) = self.arena.pi(ty)
                && let Some((db, rb)) = self.arena.lam(rhs)
                && da == db
            {
                let dom = self.h_eval(da, env)?;
                self.h_sort(dom)?;
                let x = if (self.arena.meta_of(ta) & 1) == 0 && (self.arena.meta_of(rb) & 1) == 0 {
                    PLACEHOLDER
                } else {
                    let x = self.h_eigen(dom, used);
                    used = merge(used, self.h_top(x));
                    x
                };
                env = self.h_push(env, x);
                ty = ta;
                rhs = rb;
            }
            let tyv = self.h_eval(ty, env)?;
            let level = self.h_sort(tyv)?;
            if theorem && !self.h_zero(level)? {
                stop!();
            }
            let rhsv = self.h_eval(rhs, env)?;
            self.h_check(rhsv, tyv)?;
            return Ok(());
        }
        let tyv = self.h_eval(ty, ctx)?;
        let level = self.h_sort(tyv)?;
        if theorem && !self.h_zero(level)? {
            stop!();
        }
        Ok(())
    }

    pub(super) fn h_sort(&mut self, t: V) -> R<Univ> {
        let ty = self.h_infer(t)?;
        if let Sort(l) = self.h_node(ty) {
            return Ok(l);
        }
        let w = self.h_whnf(ty)?;
        match self.h_node(w) {
            Sort(l) => Ok(l),
            _ => stop!(),
        }
    }

    /// The type of a value already known to be well typed: for conversion
    /// only, never as evidence that a part of a declaration is well typed.
    #[inline(always)]
    pub(super) fn h_known_type(&mut self, v: V) -> R<V> {
        let ty = self.h_memo_ty(v);
        if ty != 0 {
            hc_count!(Counter::TyHit);
            return Ok(ty & !ABS);
        }
        hc_count!(Counter::TyMiss);
        self.h_known_type_miss(v)
    }

    #[inline(never)]
    fn h_known_type_miss(&mut self, v: V) -> R<V> {
        self.h_start()?;
        let t = match self.h_node(v) {
            Local(_, ty) => ty,
            Sort(l) => self.h_v_sort(Univ::succ(l)),
            Const(n, us) => self.h_const_type(n, us)?,
            App(f, start, n) => self.h_infer_app::<false>(f, start, n)?,
            Pi(d, s) => {
                let b = if s.0 & ABS == 0 && (self.arena.meta_of(expr(s.0)) & 1) == 0 {
                    self.h_inst(s, PLACEHOLDER)?
                } else {
                    let x = self.h_eigen(d, self.h_top(v));
                    self.h_inst(s, x)?
                };
                let u = self.h_known_sort(d)?;
                let w = self.h_known_sort(b)?;
                self.h_v_sort(Univ::imax(u, w))
            }
            Lam(d, s) => {
                let x = self.h_eigen(d, self.h_top(v));
                let b = self.h_inst(s, x)?;
                let ty = self.h_known_type(b)?;
                self.h_abstract_pi(x, ty)
            }
            Let(_, _, b) => self.h_known_type(b)?,
            Proj(n, i, x) => self.h_project_type(n, i, x, true)?,
            Nat(_) => self.h_nat_type()?,
            Str(_) => self.h_string_type()?,
            ByteArray(_) => self.h_byte_array_type()?,
        };
        self.h_finish();
        self.h_set_ty_for_conversion(v, t);
        Ok(t)
    }

    fn h_known_sort(&mut self, v: V) -> R<Univ> {
        let t = self.h_known_type(v)?;
        if let Sort(l) = self.h_node(t) {
            return Ok(l);
        }
        let t = self.h_whnf(t)?;
        let Sort(l) = self.h_node(t) else { stop!() };
        Ok(l)
    }

    /// Whether `t` (a type) is a proposition.
    pub(super) fn h_prop(&mut self, t: V) -> R<bool> {
        match self.h_node(t) {
            Sort(_) => return Ok(false),
            Const(n, _) => {
                if let Some(fc) = self.fast_const(n) {
                    if fc.flags & FLAG_NEVER_PROP != 0 {
                        return Ok(false);
                    }
                    if fc.prop_arity == 1 {
                        return Ok(true);
                    }
                }
            }
            App(f, _, len) => {
                if let Const(n, _) = self.h_node(f)
                    && let Some(fc) = self.fast_const(n)
                {
                    if fc.flags & FLAG_NEVER_PROP != 0 {
                        if (fc.flags & FLAG_INDUCTIVE) != 0
                            || (fc.prop_arity != 0 && len < u32::from(fc.prop_arity))
                        {
                            return Ok(false);
                        }
                    } else if fc.prop_arity != 0 && len + 1 == u32::from(fc.prop_arity) {
                        return Ok(true);
                    }
                }
            }
            _ => {}
        }
        let l = self.h_known_sort(t)?;
        self.h_zero(l)
    }

    #[inline(always)]
    pub(super) fn h_check(&mut self, v: V, t: V) -> R<()> {
        let known = self.h_memo_ty(v);
        if t == known {
            hc_count!(Counter::TyHit);
            return Ok(());
        }
        self.h_check_miss(v, t, known)
    }

    #[inline(never)]
    fn h_check_miss(&mut self, v: V, t: V, known: V) -> R<()> {
        const CHECK_ROLLBACK_CAP: u32 = 3_000_000;
        const CHECK_ROLLBACK_MIN_DELTA: u32 = 786_432;
        const CHECK_ROLLBACK_ARGS_CAP: u32 = 12_000_000;
        const CHECK_ROLLBACK_ARGS_DELTA: u32 = 3_145_728;
        let v1_mark = self.hc.heap.vals1;
        let a1_mark = self.hc.heap.args1_len;
        let r1_mark = self.hc.heap.rows1;
        let res = self.h_check_miss_body(v, t, known);
        let cur_v1 = self.hc.heap.vals1 - heap::TIER1_VAL;
        let cur_a1 = self.hc.heap.args1_len - heap::TIER1_ARGS;
        if cur_v1 >= CHECK_ROLLBACK_CAP || cur_a1 >= CHECK_ROLLBACK_ARGS_CAP {
            let dv1 = self.hc.heap.vals1 - v1_mark;
            let da1 = self.hc.heap.args1_len - a1_mark;
            if (cur_v1 >= CHECK_ROLLBACK_CAP && dv1 >= CHECK_ROLLBACK_MIN_DELTA)
                || (cur_a1 >= CHECK_ROLLBACK_ARGS_CAP && da1 >= CHECK_ROLLBACK_ARGS_DELTA)
            {
                self.hc.rollback_tier1(v1_mark, a1_mark, r1_mark);
                if res.is_ok() && matches!(self.h_node(v), Lam(_, _) | Let(_, _, _)) {
                    self.hc.checked_binders.insert(v, t);
                }
            }
        }
        res
    }

    #[inline(always)]
    fn h_check_miss_body(&mut self, v: V, t: V, known: V) -> R<()> {
        hc_count!(if matches!(known, 1..ABS) { Counter::TyHit } else { Counter::TyMiss });
        let ty = if matches!(known, 1..ABS) {
            known
        } else {
            match self.h_node(v) {
                Local(_, ty) => {
                    if ty == t {
                        return Ok(());
                    }
                    ty
                }
                Lam(d, s) => return self.h_check_lambda(v, t, d, s),
                Let(d, x, b) => {
                    let prev = self.hc.checked_binders.get(v);
                    hc_count!(if prev != 0 {
                        Counter::CheckedBindersHit
                    } else {
                        Counter::CheckedBindersMiss
                    });
                    if prev != 0 && self.h_eq(prev, t)? {
                        return Ok(());
                    }
                    self.h_sort(d)?;
                    self.h_check(x, d)?;
                    self.h_start()?;
                    self.h_check(b, t)?;
                    self.h_finish();
                    self.hc.checked_binders.insert(v, t);
                    return Ok(());
                }
                _ => self.h_infer(v)?,
            }
        };
        if !self.h_eq(ty, t)? {
            stop!();
        }
        Ok(())
    }

    /// Check the lambda `v`, `fun (_ : d) => s`, and those directly below it
    /// against `t`. Lambdas and function types that follow each other in the
    /// source are opened there, without making values of them.
    #[inline(always)]
    fn h_check_lambda(&mut self, v: V, t: V, mut d: V, mut s: Scope) -> R<()> {
        let prev = self.hc.checked_binders.get(v);
        hc_count!(if prev != 0 {
            Counter::CheckedBindersHit
        } else {
            Counter::CheckedBindersMiss
        });
        if prev != 0 && self.h_eq(prev, t)? {
            return Ok(());
        }
        let (e, mut r) = self.h_pi(t)?;
        self.h_check_domain(d, e)?;
        loop {
            // Binders that neither body reads need no local.
            let x = if s.0 & ABS == 0
                && r.0 & ABS == 0
                && (self.arena.meta_of(expr(s.0)) & 1) == 0
                && (self.arena.meta_of(expr(r.0)) & 1) == 0
            {
                PLACEHOLDER
            } else {
                self.h_eigen(d, merge(self.h_scope_top(s), self.h_scope_top(r)))
            };
            if s.0 & ABS == 0 {
                let b = expr(s.0);
                if let Some((d2, b2)) = self.arena.lam(b) {
                    self.h_start()?;
                    let env = self.h_extend(s.1, x, b);
                    d = self.h_eval(d2, env)?;
                    s = Scope(b2.raw(), env);
                    if b2.raw() >= ABS {
                        stop!();
                    }
                    if r.0 & ABS == 0
                        && let c = expr(r.0)
                        && let Some((e2, c2)) = self.arena.pi(c)
                    {
                        let r_env = self.h_extend(r.1, x, c);
                        if !(d2 == e2 && env == r_env) {
                            let e = self.h_eval(e2, r_env)?;
                            self.h_check_domain(d, e)?;
                        }
                        r = Scope(c2.raw(), r_env);
                        if c2.raw() >= ABS {
                            stop!();
                        }
                    } else {
                        let t = self.h_inst(r, x)?;
                        let (e, r2) = self.h_pi(t)?;
                        self.h_check_domain(d, e)?;
                        r = r2;
                    }
                    self.h_finish();
                    continue;
                }
            }
            let body = self.h_inst(s, x)?;
            let ty = self.h_inst(r, x)?;
            self.h_start()?;
            self.h_check(body, ty)?;
            self.h_finish();
            break;
        }
        self.hc.checked_binders.insert(v, t);
        Ok(())
    }

    /// Check that a lambda's domain `d` is a type, equal to the expected
    /// domain `e` (which is one).
    #[inline(always)]
    fn h_check_domain(&mut self, d: V, e: V) -> R<()> {
        if d != e {
            self.h_sort(d)?;
            if !self.h_eq(d, e)? {
                stop!();
            }
        }
        Ok(())
    }

    pub(super) fn h_pi(&mut self, t: V) -> R<(V, Scope)> {
        if let Pi(d, s) = self.h_node(t) {
            return Ok((d, s));
        }
        let ty = self.h_whnf(t)?;
        let Pi(d, s) = self.h_node(ty) else { stop!() };
        Ok((d, s))
    }

    pub(super) fn h_const_type(&mut self, n: Name, us: Levels) -> R<V> {
        let Some(fc) = self.fast_const(n) else { stop!() };
        if ((fc.flags & FLAG_UNSAFE) != 0 && !self.allow_unsafe)
            || ((fc.flags & FLAG_PARTIAL) != 0 && !self.allow_partial)
            || fc.params.len() != us.len()
        {
            stop!();
        }
        let (params, Some(ty)) = (fc.params, fc.ty) else { stop!() };
        let root = self.h_root(params, us);
        self.h_eval(ty, root)
    }

    fn h_nat_type(&mut self) -> R<V> {
        let nat = self.hc_names().nat;
        if !self.has_nat() || self.fast_const(nat).is_none() {
            stop!();
        }
        Ok(self.h_v_const(nat, Levels::EMPTY))
    }

    fn h_string_type(&mut self) -> R<V> {
        let string = self.hc_names().string;
        if !self.has_string() || self.fast_const(string).is_none() {
            stop!();
        }
        Ok(self.h_v_const(string, Levels::EMPTY))
    }

    fn h_byte_array_type(&mut self) -> R<V> {
        let ba = self.hc_names().byte_array;
        if self.fast_const(ba).is_none() {
            stop!();
        }
        Ok(self.h_v_const(ba, Levels::EMPTY))
    }

    /// The type of an application, carrying the function's telescope as
    /// syntax and an environment so that only its result is built.
    fn h_infer_app<const VERIFY: bool>(&mut self, f: V, start: u32, n: u32) -> R<V> {
        let mut i = start as usize;
        let end = i + n as usize;
        let mut ty = if VERIFY {
            self.h_infer(f)?
        } else {
            self.h_known_type(f)?
        };
        while i < end {
            let arg = self.h_arg(i);
            i += 1;
            let (domain, scope) = self.h_pi(ty)?;
            if VERIFY {
                self.h_check(arg, domain)?;
            }
            if scope.0 & ABS != 0 {
                ty = self.h_inst(scope, arg)?;
                continue;
            }
            let mut e = expr(scope.0);
            if !VERIFY {
                let start_i = i - 1;
                while i < end {
                    let Some((_, b)) = self.arena.pi(e) else {
                        break;
                    };
                    e = b;
                    i += 1;
                }
                ty = self.h_eval_with_args_range(scope.1, start_i, i, e)?;
                continue;
            }
            let mut env = self.h_extend(scope.1, arg, e);
            while i < end {
                let Some((d, b)) = self.arena.pi(e) else {
                    break;
                };
                let x = self.h_arg(i);
                i += 1;
                let d = self.h_eval(d, env)?;
                self.h_check(x, d)?;
                e = b;
                env = self.h_extend(env, x, e);
            }
            ty = self.h_eval(e, env)?;
        }
        Ok(ty)
    }

    #[inline(always)]
    pub(super) fn h_infer(&mut self, v: V) -> R<V> {
        let m = self.h_memo_ty(v);
        if m != 0 && m & ABS == 0 {
            hc_count!(Counter::TyHit);
            return Ok(m);
        }
        hc_count!(Counter::TyMiss);
        self.h_infer_here(v)
    }

    #[inline(never)]
    fn h_infer_here(&mut self, v: V) -> R<V> {
        self.h_start()?;
        let ty = match self.h_node(v) {
            Local(_, ty) => ty,
            Sort(l) => self.h_v_sort(Univ::succ(l)),
            Const(n, us) => self.h_const_type(n, us)?,
            App(f, start, n) => self.h_infer_app::<true>(f, start, n)?,
            Pi(domain, s) => self.h_infer_pi(domain, s)?,
            Lam(domain, s) => {
                self.h_sort(domain)?;
                let x = self.h_eigen(domain, self.h_top(v));
                let body = self.h_inst(s, x)?;
                let ty = self.h_infer(body)?;
                self.h_abstract_pi(x, ty)
            }
            Let(t, x, b) => {
                self.h_sort(t)?;
                self.h_check(x, t)?;
                self.h_infer(b)?
            }
            Proj(n, i, x) => self.h_project_type(n, i, x, false)?,
            Nat(_) => self.h_nat_type()?,
            Str(_) => self.h_string_type()?,
            ByteArray(_) => self.h_byte_array_type()?,
        };
        self.h_finish();
        self.h_set_ty(v, ty);
        Ok(ty)
    }

    /// The type of a function type, whose nested function types are opened in
    /// the source, without making values of them.
    fn h_infer_pi(&mut self, mut d: V, mut s: Scope) -> R<V> {
        let (mut levels, mut n) = ([Univ::ZERO; 16], 0);
        let mut last = self.h_sort(d)?;
        let mut sort = loop {
            let x = if s.0 & ABS == 0 && (self.arena.meta_of(expr(s.0)) & 1) == 0 {
                PLACEHOLDER
            } else {
                self.h_eigen(d, self.h_scope_top(s))
            };
            if n < levels.len()
                && s.0 & ABS == 0
                && let b = expr(s.0)
                && let Some((d2, b2)) = self.arena.pi(b)
            {
                let env = self.h_extend(s.1, x, b);
                d = self.h_eval(d2, env)?;
                if b2.raw() >= ABS {
                    stop!();
                }
                s = Scope(b2.raw(), env);
                levels[n] = last;
                n += 1;
                last = self.h_sort(d)?;
                continue;
            }
            let body = self.h_inst(s, x)?;
            break self.h_sort(body)?;
        };
        loop {
            sort = Univ::imax(last, sort);
            if n == 0 {
                return Ok(self.h_v_sort(sort));
            }
            n -= 1;
            last = levels[n];
        }
    }

    fn h_project_type(&mut self, n: Name, idx: u32, x: V, known: bool) -> R<V> {
        let ty = if known {
            self.h_known_type(x)?
        } else {
            self.h_infer(x)?
        };
        let ty = self.h_whnf(ty)?;
        let Const(owner, levels) = self.h_node(self.h_head(ty)) else {
            stop!()
        };
        if owner != n {
            stop!();
        }
        let Some(s) = self.structures.get(&n) else { stop!() };
        let (ctor, params, fields) = (s.ctor, s.num_params, s.fields);
        if idx as usize >= fields {
            stop!();
        }
        let args = self.h_args_of(ty);
        if args.as_slice().len() != params {
            stop!();
        }
        let mut r = self.h_const_type(ctor, levels)?;
        for &p in args.as_slice() {
            let (_, s) = self.h_pi(r)?;
            r = self.h_inst(s, p)?;
        }
        let proof = !self.format_v32 && self.h_prop(ty)?;
        for j in 0..=idx {
            let (field, s) = self.h_pi(r)?;
            if j == idx {
                if proof && !self.h_prop(field)? {
                    stop!();
                }
                return Ok(field);
            }
            let p = self.h_v(Proj(n, j, x));
            let body = self.h_inst(s, p)?;
            if proof && !self.h_prop(field)? {
                // A later field of a proposition may not depend on data.
                let y = self.h_local(field);
                let alternate = self.h_inst(s, y)?;
                if !self.h_same_syntax(body, alternate)? {
                    stop!();
                }
            }
            r = body;
        }
        unreachable!()
    }
}
