//! Weak-head reduction: beta, iota, quotients, delta and literals.

use super::*;
use crate::kernel::recursor::DirectRule;
use crate::kernel::natural::arithmetic::{self, NatOp, NatResult, NatValue};

/// Theorems unfolded in a row to expose a recursor's major premise.
const THEOREM_UNFOLD_LIMIT: u32 = 1 << 12;
/// Definitions unfolded in a row to find the constructor of one field.
const FIELD_UNFOLD_LIMIT: u32 = 64;
/// `let`s passed on the way to it.
const FIELD_LETS: usize = 32;

impl Kernel {
    /// Apply the source body `e` (under `env`) to arguments, passing over
    /// its leading binders without building closures or unused environment rows.
    pub(super) fn h_apply_source(&mut self, mut e: ExprId, env: Env, args: &[V]) -> R<V> {
        let mut i = 0;
        while i < args.len() {
            let Some((_, body)) = self.arena.lam(e) else {
                break;
            };
            hc_count!(Counter::Beta);
            e = body;
            i += 1;
        }
        let body = self.h_eval_with_args(env, &args[..i], e)?;
        Ok(self.h_apps(body, &args[i..]))
    }

    fn h_apply_rule(
        &mut self,
        mut rhs: ExprId,
        root: Env,
        prefix: &[V],
        fields: &[V],
        tail: &[V],
    ) -> R<V> {
        hc_count!(Counter::Iota);
        let need = prefix.len() + fields.len();
        for _ in 0..need {
            let Some((_, body)) = self.arena.lam(rhs) else {
                stop!()
            };
            hc_count!(Counter::Beta);
            rhs = body;
        }
        let mut extra = 0;
        while extra < tail.len() {
            let Some((_, body)) = self.arena.lam(rhs) else {
                break;
            };
            hc_count!(Counter::Beta);
            rhs = body;
            extra += 1;
        }
        let mut all = Args::from_slice(prefix);
        for &a in fields {
            all.push(a);
        }
        for &a in &tail[..extra] {
            all.push(a);
        }
        let body = self.h_eval_with_args(root, all.as_slice(), rhs)?;
        let result = self.h_apps(body, &tail[extra..]);
        self.h_core(result)
    }

    /// The weak-head form without unfolding definitions: equality checks
    /// can then stop at common heads without expanding large terms.
    #[inline]
    pub(super) fn h_core(&mut self, t: V) -> R<V> {
        #[cfg(feature = "attribution")]
        let mark = attr::interval(self.hc.steps);
        let result = self.h_core_inner(t);
        #[cfg(feature = "attribution")]
        if let Some(mark) = mark {
            mark.finish(self.hc.steps, || serde_json::json!({
                "op":"core", "unfold_side":"", "a_head":self.head_label(t),
                "height":self.h_delta_height(t), "budget":self.hc.budget,
                "after_head":result.as_ref().ok().map(|&r| self.head_label(r)),
                "result":match &result { Ok(r) if *r == t => "stuck", Ok(_) => "reduced", Err(_) => "stop" }
            }));
        }
        result
    }

    #[inline]
    fn h_core_inner(&mut self, t: V) -> R<V> {
        let cached = self.h_memo_core(t);
        if cached != 0 {
            observe!(self.decision(t, None, "", "core.hit", "cached"););
            return Ok(cached);
        }
        // An application whose head is an ordinary constant cannot reduce
        // here: delta unfolding is `h_delta`, and only recursors and quotient
        // eliminators have iota/quotient rules.
        if let App(f, ..) = self.h_node(t)
            && let Const(n, _) = self.h_node(f)
            && self.fast_const(n).is_none_or(|fc| {
                fc.flags & (FLAG_RECURSOR | FLAG_QUOTIENT) == 0
            })
        {
            self.h_set_core(t, t);
            return Ok(t);
        }
        self.h_start()?;
        let v = match self.h_node(t) {
            Let(_, _, b) => self.h_core(b)?,
            Proj(n, i, x) => match self.h_read_field(x, i)? {
                Some((e, env)) => {
                    let field = self.h_eval(e, env)?;
                    self.h_core(field)?
                }
                None => self.h_reduce_proj(t, n, i, x)?,
            },
            App(..) => self.h_reduce_app(t)?,
            _ => t,
        };
        self.h_finish();
        self.h_set_core(t, v);
        Ok(v)
    }

    /// Projection `t`, field `i` of `x`, from the weak head normal form of `x`.
    fn h_reduce_proj(&mut self, t: V, n: Name, i: u32, x: V) -> R<V> {
        let a = self.h_whnf(x)?;
        Ok(if self.format_v32 {
            let names = self.hc_names();
            match self.h_node(a) {
                Str(s) => {
                    if n == names.string
                        && i == 0
                        && self.fast_const(names.byte_array).is_some()
                    {
                        hc_count!(Counter::Proj);
                        self.h_v(ByteArray(ByteArrayLit::new(s.as_str().as_bytes())))
                    } else {
                        t
                    }
                }
                ByteArray(ba) => {
                    if n == names.byte_array && i == 0 {
                        hc_count!(Counter::Proj);
                        let data = self.h_byte_array_data(ba)?;
                        self.h_core(data)?
                    } else {
                        t
                    }
                }
                _ => match self.h_node(self.h_head(a)) {
                    Const(k, _) => match self.h_ctor(k) {
                        Some(c) => {
                            let Some(&field) = self.h_slice(a).get((c.params + i) as usize) else {
                                stop!()
                            };
                            hc_count!(Counter::Proj);
                            self.h_core(field)?
                        }
                        None => t,
                    },
                    _ => t,
                },
            }
        } else {
            let a = self.h_expand_literal(a)?;
            match self.h_node(self.h_head(a)) {
                Const(k, _) => match self.h_ctor(k) {
                    Some(c) => {
                        let Some(&field) = self.h_slice(a).get((c.params + i) as usize) else {
                            stop!()
                        };
                        hc_count!(Counter::Proj);
                        self.h_core(field)?
                    }
                    None => t,
                },
                _ => t,
            }
        })
    }

    /// Field `i` of the structure `x` as an expression and its environment,
    /// if `x` unfolds to a constructor application. Neither the other fields
    /// nor the structures that `x` is itself a field of are evaluated, as they
    /// would be for the weak head normal form of `x`.
    fn h_read_field(&mut self, x: V, i: u32) -> R<Option<(ExprId, Env)>> {
        let mut v = x;
        for _ in 0..FIELD_UNFOLD_LIMIT {
            if self.h_memo_wh(v) != 0 {
                break;
            }
            if let Proj(_, j, y) = self.h_node(v)
                && self.h_memo_core(v) == 0
            {
                self.h_start()?;
                let inner = self.h_read_field(y, j)?;
                self.h_finish();
                if let Some((e, env)) = inner {
                    if let Some(field) = self.h_field_of_source(e, env, 0, 0, i)? {
                        return Ok(Some(field));
                    }
                    let w = self.h_eval(e, env)?;
                    let w = self.h_core(w)?;
                    self.h_set_core(v, w);
                    v = w;
                    continue;
                }
            }
            v = self.h_core(v)?;
            let (head, start, n) = match self.h_node(v) {
                App(f, start, n) => (f, start as usize, n as usize),
                _ => (v, 0, 0),
            };
            let Const(k, us) = self.h_node(head) else { break };
            let Some((value, params, _)) = self.h_unfoldable(k) else { break };
            if params.len() != us.len()
                || self.fast_const(k).is_none_or(|fc| fc.native_op.is_some())
            {
                break;
            }
            let mut body = value;
            let mut bound = 0;
            while bound < n
                && let Some((_, b)) = self.arena.lam(body)
            {
                body = b;
                bound += 1;
            }
            if bound == n {
                let root = self.h_root(params, us);
                if let Some(field) = self.h_field_of_source(body, root, start, n, i)? {
                    hc_count!(Counter::Unfold);
                    return Ok(Some(field));
                }
            }
            let next = self.h_delta(v, "whnf")?;
            if next == v {
                break;
            }
            v = next;
        }
        Ok(None)
    }

    /// Field `i` of `body`, if that is a constructor application below any
    /// number of `let`s, with its environment: `base`, the `n` arguments from
    /// `start` on, and the values of the `let`s, as far as the field needs
    /// them.
    fn h_field_of_source(
        &mut self,
        mut body: ExprId,
        base: Env,
        start: usize,
        n: usize,
        i: u32,
    ) -> R<Option<(ExprId, Env)>> {
        use crate::arena::interner::{BVAR_MASK_ALL_BITS, BVAR_MASK_OVERFLOW, UNIV_PARAM_BIT};
        let mut lets = [body; FIELD_LETS];
        let mut depth = 0;
        while depth < FIELD_LETS
            && let Node::Let(_, x, b) = self.arena.get(body)
        {
            lets[depth] = x;
            depth += 1;
            body = b;
        }
        let (mut f, mut len) = (body, 0);
        while let Some((g, _)) = self.arena.app(f) {
            f = g;
            len += 1;
        }
        let Some((c, _)) = crate::arena::packed::as_const(self.arena.word(f)) else {
            return Ok(None);
        };
        let Some(c) = self.h_ctor(c) else { return Ok(None) };
        if len == 0 || len != c.params + c.fields || i >= c.fields {
            return Ok(None);
        }
        let mut f = body;
        for _ in 0..c.fields - 1 - i {
            f = self.arena.app(f).unwrap().0;
        }
        let e = self.arena.app(f).unwrap().1;
        // The variables read, from the innermost binding outwards: all of
        // them, if one is too deep for the mask.
        let reads = |k: &Self, e: ExprId| {
            let mask = k.arena.meta_of(e) & BVAR_MASK_ALL_BITS;
            if mask & BVAR_MASK_OVERFLOW != 0 { u128::MAX } else { u128::from(mask) }
        };
        let mut needs = reads(self, e);
        if needs == 0 && self.arena.meta_of(e) & UNIV_PARAM_BIT == 0 {
            return Ok(Some((e, 0)));
        }
        let mut used = 0u32;
        for (j, &x) in lets[..depth].iter().enumerate().rev() {
            if needs & 1 != 0 {
                used |= 1 << j;
                needs = (needs >> 1) | reads(self, x);
            } else {
                needs >>= 1;
            }
        }
        let mut env = base;
        for j in 0..n {
            let at = n - 1 - j;
            let read = at >= 64 || needs >> at & 1 != 0;
            // Nothing below the outermost variable that is read matters.
            if read || env != base {
                let x = if read { self.h_arg(start + j) } else { PLACEHOLDER };
                env = self.h_push(env, x);
            }
        }
        for (j, &x) in lets[..depth].iter().enumerate() {
            let x = if used >> j & 1 != 0 { self.h_eval(x, env)? } else { PLACEHOLDER };
            env = self.h_push(env, x);
        }
        Ok(Some((e, env)))
    }

    fn h_reduce_app(&mut self, t: V) -> R<V> {
        let head = self.h_head(t);
        match self.h_node(head) {
            Const(n, us) => {
                let Some(fc) = self.fast_const(n) else {
                    return Ok(t);
                };
                if fc.flags & FLAG_RECURSOR != 0 {
                    return self.h_iota(t, n, us);
                }
                if fc.flags & FLAG_QUOTIENT != 0 {
                    return self.h_quotient(t, n);
                }
                Ok(t)
            }
            Lam(..) | Let(..) | Proj(..) => {
                let xs = self.h_args_of(t);
                let xs = xs.as_slice();
                let mut f = head;
                for (i, &x) in xs.iter().enumerate() {
                    f = self.h_core(f)?;
                    match self.h_node(f) {
                        Lam(_, s) if s.0 & ABS == 0 => {
                            let mut body = expr(s.0);
                            hc_count!(Counter::Beta);
                            let mut j = i + 1;
                            while j < xs.len() {
                                let Some((_, next)) = self.arena.lam(body) else {
                                    break;
                                };
                                hc_count!(Counter::Beta);
                                body = next;
                                j += 1;
                            }
                            let v = self.h_eval_with_args(s.1, &xs[i..j], body)?;
                            let y = self.h_apps(v, &xs[j..]);
                            return self.h_core(y);
                        }
                        Lam(_, s) => {
                            hc_count!(Counter::Beta);
                            f = self.h_inst(s, x)?;
                        }
                        _ => {
                            let r = self.h_apps(f, &xs[i..]);
                            if r == t {
                                return Ok(t);
                            }
                            return self.h_core(r);
                        }
                    }
                }
                self.h_core(f)
            }
            _ => Ok(t),
        }
    }

    fn h_quotient(&mut self, t: V, n: Name) -> R<V> {
        let names = self.hc_names();
        let (arity, function) = if n == names.quot_lift {
            (6, 3)
        } else if n == names.quot_ind {
            (5, 3)
        } else {
            return Ok(t);
        };
        let xs = self.h_args_of(t);
        let xs = xs.as_slice();
        if xs.len() < arity {
            return Ok(t);
        }
        let q = self.h_whnf(xs[arity - 1])?;
        if let Const(name, _) = self.h_node(self.h_head(q))
            && name == names.quot_mk
            && self
                .fast_const(name)
                .is_some_and(|fc| fc.flags & FLAG_QUOTIENT != 0)
            && let [_, _, a] = *self.h_slice(q)
        {
            let f = self.h_app(xs[function], a);
            let r = self.h_apps(f, &xs[arity..]);
            return self.h_core(r);
        }
        Ok(t)
    }

    pub(super) fn h_iota(&mut self, t: V, name: Name, us: Levels) -> R<V> {
        let Some(rec) = self.recursors.get(&name) else {
            return Ok(t);
        };
        let before = rec.num_params + rec.num_motives + rec.num_minors;
        let pos = before + rec.num_indices;
        let constructor_params = rec.constructor_params;
        let multi_non_k = rec.rules.len() >= 2 && rec.k_indices.is_none();
        let has_structure = rec.structure.is_some();
        let xs = self.h_args_of(t);
        let xs = xs.as_slice();
        if pos >= xs.len() || rec.rules.is_empty() {
            return Ok(t);
        }
        let Some(fc) = self.fast_const(name) else {
            return Ok(t);
        };
        if fc.params.len() != us.len() {
            stop!();
        }
        let root = self.h_root(fc.params, us);
        let major_arg = xs[pos];

        // 1. K-like reduction runs before reducing the major premise, so a
        // non-normalizing proof as major premise reduces immediately.
        if let Some(k_indices) = self.recursors[&name].k_indices.clone() {
            let rec = &self.recursors[&name];
            if let [(_, rhs, 0)] = rec.rules[..] {
                let (np, ni) = (rec.num_params, rec.num_indices);
                let mut env = root;
                for &p in &xs[..np] {
                    env = self.h_push(env, p);
                }
                let mut all_eq = true;
                for (offset, &index) in k_indices.iter().take(ni).enumerate() {
                    let expected = self.h_eval(index, env)?;
                    let actual = xs[before + offset];
                    if self.h_unless_opaque(|k| k.h_eq(expected, actual))? != Some(true) {
                        all_eq = false;
                        break;
                    }
                }
                if all_eq {
                    return self.h_apply_rule(rhs, root, &xs[..before], &[], &xs[pos + 1..]);
                }
            }
        }

        // 2. For an eta-expandable structure, avoid WHNF on a proof major
        // premise (Lean PR #15371: proofs need not normalize, e.g. Coquand's
        // paradox, so eta-expand before reducing).
        let skip_major_whnf = if has_structure {
            if let Some(r) =
                self.h_iota_ctor(t, name, major_arg, root, xs, before, pos, constructor_params)?
            {
                return Ok(r);
            }
            match self.h_proof_class(major_arg) {
                Some(is_proof) => is_proof,
                None => {
                    let proof = self.h_unless_opaque(|k| {
                        let ty = k.h_known_type(major_arg)?;
                        Ok(!matches!(k.h_node(ty), Sort(_)) && k.h_prop(ty)?)
                    })?;
                    match proof {
                        Some(proof) => proof,
                        None if self.recursors[&name].major_sort_check => return Ok(t),
                        // `structure_sort` below still excludes propositions.
                        None => false,
                    }
                }
            }
        } else {
            false
        };

        let major = if skip_major_whnf {
            major_arg
        } else {
            let m = if multi_non_k && self.has_nat() && self.h_top(major_arg) != 0 {
                let Some(m) = self.h_whnf_major(major_arg)? else {
                    return Ok(t);
                };
                m
            } else {
                self.h_whnf(major_arg)?
            };
            let m = self.h_expand_literal(m)?;
            if let Some(r) = self.h_iota_ctor(t, name, m, root, xs, before, pos, constructor_params)?
            {
                return Ok(r);
            }
            m
        };

        // 3. A major premise that is not a constructor: structure eta or
        // theorem unfolding for non-structure recursors.
        let rec = &self.recursors[&name];
        let Some(structure) = rec.structure else {
            // A proof behind a theorem: Lean's `whnf` unfolds theorems as it
            // does definitions, while hc keeps them folded, so unfold them
            // here, where the major premise needs the proof's constructor
            // (`Acc.rec` over a well-foundedness theorem). K-like recursors
            // were handled above without looking at the major, as Lean's
            // `toCtorWhenK` does; a structure's major is eta-expanded below,
            // or its motive is a proposition and the result irrelevant.
            if let Some(unfolded) = self.h_unfold_theorems(major)?
                && let Some(r) =
                    self.h_iota_ctor(t, name, unfolded, root, xs, before, pos, constructor_params)?
            {
                return Ok(r);
            }
            return Ok(t);
        };
        let (major_sort_check, structure_sort) = (rec.major_sort_check, rec.structure_sort);
        let (_, rhs, arity) = rec.rules[0];
        if major_sort_check {
            let ty = self.h_known_type(major)?;
            let ty = self.h_whnf(ty)?;
            if !matches!(self.h_node(self.h_head(ty)), Const(s, _) if s == structure) {
                return Ok(t);
            }
            if self.h_prop(ty)? {
                return Ok(t);
            }
        }
        if let Some(sort) = structure_sort {
            let sub = self.h_sub(root);
            let u = self.h_univ(sort, sub)?;
            if self.h_zero(u)? {
                return Ok(t);
            }
        }
        let mut fields = Args::new();
        for i in 0..arity {
            fields.push(self.h_v(Proj(structure, i as u32, major)));
        }
        self.h_apply_rule(rhs, root, &xs[..before], fields.as_slice(), &xs[pos + 1..])
    }

    /// Run `f`; `None` when it fails on the opaque type of a parameter of the
    /// rule being derived (`h_compile_derive_rule`). Outside derivations, and
    /// when the steps run out, the failure is passed on.
    fn h_unless_opaque<T>(&mut self, f: impl FnOnce(&mut Self) -> R<T>) -> R<Option<T>> {
        #[cfg(any(feature = "profile", feature = "attribution"))]
        let depth = self.hc.depth;
        match f(self) {
            Ok(r) => Ok(Some(r)),
            Err(_) if self.hc.derive.deriving && self.hc.steps < self.hc.budget => {
                #[cfg(any(feature = "profile", feature = "attribution"))]
                {
                    self.hc.depth = depth;
                }
                Ok(None)
            }
            Err(stop) => Err(stop),
        }
    }

    /// Iota reduction when `major` is a constructor application: the
    /// reduct, `t` itself when the constructor is applied to the wrong
    /// number of arguments, or `None` when `major` is not a constructor.
    #[allow(clippy::too_many_arguments)]
    fn h_iota_ctor(
        &mut self,
        t: V,
        name: Name,
        major: V,
        root: Env,
        xs: &[V],
        before: usize,
        pos: usize,
        constructor_params: usize,
    ) -> R<Option<V>> {
        let Const(k, _) = self.h_node(self.h_head(major)) else {
            return Ok(None);
        };
        let rec = &self.recursors[&name];
        let Some(rule_idx) = rec.rules.iter().position(|(n, _, _)| *n == k) else {
            return Ok(None);
        };
        let (rhs, arity) = {
            let r = &rec.rules[rule_idx];
            (r.1, r.2)
        };
        let direct = rec.direct_rules.get(rule_idx).and_then(|d| d.as_ref()).cloned();
        let fields = self.h_args_of(major);
        let fields = fields.as_slice();
        if fields.len() != arity + constructor_params {
            return Ok(Some(t));
        }
        if let Some(direct) = direct {
            return self
                .h_apply_direct_rule(t, xs, before, pos, &fields[constructor_params..], &direct)
                .map(Some);
        }
        self.h_apply_rule(rhs, root, &xs[..before], &fields[constructor_params..], &xs[pos + 1..])
            .map(Some)
    }

    fn h_apply_direct_rule(
        &mut self,
        t: V,
        xs: &[V],
        before: usize,
        pos: usize,
        fields: &[V],
        rule: &DirectRule,
    ) -> R<V> {
        hc_count!(Counter::Iota);
        let rec_head = self.h_head(t);
        let mut minor_args = Args::new();
        for &f in fields {
            minor_args.push(f);
        }
        for &fi in &rule.rec_fields {
            let field_val = fields[fi as usize];
            let mut ih_args = Args::from_slice(&xs[..before]);
            ih_args.push(field_val);
            let ih = self.h_apps(rec_head, ih_args.as_slice());
            minor_args.push(ih);
        }
        let minor = xs[rule.minor_idx as usize];
        let applied = self.h_apps(minor, minor_args.as_slice());
        let result = self.h_apps(applied, &xs[pos + 1..]);
        self.h_core(result)
    }

    /// Unfold the theorem at the head of a weak head normal form, and the
    /// theorems the result's weak head normal form starts with in turn, or
    /// `None` when `v` does not start with a theorem. Theorem values may be
    /// used before they are checked, so a forged cycle of theorems stops.
    fn h_unfold_theorems(&mut self, mut v: V) -> R<Option<V>> {
        let mut unfolded = 0;
        loop {
            let Const(n, us) = self.h_node(self.h_head(v)) else {
                break;
            };
            let Some(fc) = self.fast_const(n) else {
                break;
            };
            if fc.value.is_some() || fc.flags & (FLAG_UNSAFE | FLAG_PARTIAL) != 0 {
                break;
            }
            let params = fc.params;
            let Some(value) = self.resolve_theorem_value(&n).map_err(|_| Stop)? else {
                break;
            };
            if params.len() != us.len() {
                stop!();
            }
            if unfolded == THEOREM_UNFOLD_LIMIT {
                self.h_note_limit();
                stop!();
            }
            let root = self.h_root(params, us);
            let args = self.h_args_of(v);
            hc_count!(Counter::Unfold);
            let r = self.h_apply_source(value, root, args.as_slice())?;
            let next = self.h_whnf(r)?;
            if next == v {
                stop!();
            }
            v = next;
            unfolded += 1;
        }
        Ok((unfolded > 0).then_some(v))
    }

    pub(super) fn h_delta_height(&self, t: V) -> Option<u32> {
        let Const(n, _) = self.h_node(self.h_head(t)) else {
            return None;
        };
        if self.h_held(t, n) {
            return None;
        }
        self.h_unfoldable(n).map(|(_, _, h)| h)
    }

    /// Whether `t`, an application of `n`, stays folded while a rule is
    /// derived: a rule must keep `Nat.div x y`, as its arguments may be
    /// literals where it fires and the definition's body counts in unary.
    #[inline(always)]
    fn h_held(&self, t: V, n: Name) -> bool {
        self.hc.derive.deriving
            && (t & heap::TIER1_VAL) != 0
            && self.fast_const(n).is_some_and(|fc| fc.native_op.is_some())
    }

    #[inline]
    pub(super) fn h_delta(&mut self, t: V, _side: &'static str) -> R<V> {
        #[cfg(feature = "attribution")]
        let mark = attr::interval(self.hc.steps);
        let result = self.h_delta_inner(t, _side == "whnf");
        #[cfg(feature = "attribution")]
        if let Some(mark) = mark {
            mark.finish(self.hc.steps, || serde_json::json!({
                "op":"delta", "unfold_side":_side, "a_head":self.head_label(t),
                "height":self.h_delta_height(t), "budget":self.hc.budget,
                "after_head":result.as_ref().ok().map(|&r| self.head_label(r)),
                "result":match &result { Ok(r) if *r == t => "stuck", Ok(_) => "reduced", Err(_) => "stop" }
            }));
        }
        result
    }

    #[inline]
    fn h_delta_inner(&mut self, t: V, jump: bool) -> R<V> {
        hc_count!(Counter::Delta);
        let cached = self.h_memo_delta(t);
        if cached != 0 {
            observe!(self.decision(t, None, "", "delta.hit", "cached"););
            return Ok(cached);
        }
        let Const(n, us) = self.h_node(self.h_head(t)) else {
            return Ok(t);
        };
        let Some((value, params, _)) = self.h_unfoldable(n) else {
            return Ok(t);
        };
        if params.len() != us.len() {
            stop!();
        }
        if self.h_held(t, n) {
            return Ok(t);
        }
        let native = self.fast_const(n).is_some_and(|fc| fc.native_op.is_some());
        let root = self.h_root(params, us);
        let args = self.h_args_of(t);
        hc_count!(Counter::Unfold);
        observe!(attr::hist("unfold", || n.as_str()););
        if !native
            && !self.hc.derive.deriving
            && !args.as_slice().is_empty()
            && let Some(r) =
                self.h_try_derived_delta(
                    n,
                    us,
                    value,
                    root,
                    args.as_slice(),
                    jump,
                )?
        {
            // Conversion unfolds by height; a rule that jumps into a recursor
            // skips the heights between, so only `whnf` takes it.
            let to_rec = matches!(self.h_node(self.h_head(r)), Const(m, _) if self.recursors.contains_key(&m));
            if !to_rec {
                self.h_set_delta(t, r);
                return Ok(r);
            }
            if jump {
                return Ok(r);
            }
        }
        let r = self.h_apply_source(value, root, args.as_slice())?;
        self.h_set_delta(t, r);
        Ok(r)
    }

    #[inline]
    pub(super) fn h_whnf(&mut self, t: V) -> R<V> {
        #[cfg(feature = "attribution")]
        let mark = attr::interval(self.hc.steps);
        let result = self.h_whnf_inner(t);
        #[cfg(feature = "attribution")]
        if let Some(mark) = mark {
            mark.finish(self.hc.steps, || serde_json::json!({
                "op":"wh", "unfold_side":"", "a_head":self.head_label(t),
                "height":self.h_delta_height(t), "budget":self.hc.budget,
                "after_head":result.as_ref().ok().map(|&r| self.head_label(r)),
                "result":match &result { Ok(r) if *r == t => "stuck", Ok(_) => "reduced", Err(_) => "stop" }
            }));
        }
        result
    }

    #[inline]
    fn h_whnf_inner(&mut self, t: V) -> R<V> {
        let cached = self.h_memo_wh(t);
        if cached != 0 {
            observe!(self.decision(t, None, "", "wh.hit", "cached"););
            return Ok(cached);
        }
        self.h_start()?;
        let mut v = self.h_core(t)?;
        // A well-typed term can loop under reduction: detect exact cycles
        // (Brent's algorithm on interned values). A repeated head is stuck.
        let mut anchor = v;
        let mut steps = 0u64;
        loop {
            let prev = self.h_memo_wh(v);
            if prev != 0 {
                observe!(self.decision(v, None, "", "wh.hit", "cached"););
                v = prev;
                break;
            }
            if let Some(n) = self.h_reduce_nat(v)? {
                observe!(self.decision(v, None, "", "nat", "reduced"););
                v = n;
                break;
            }
            observe!(self.decision(v, None, "left", "delta", "continue"););
            let next = self.h_delta(v, "whnf")?;
            if next == v {
                break;
            }
            v = self.h_core(next)?;
            if v == anchor {
                break;
            }
            steps += 1;
            if steps.is_power_of_two() {
                anchor = v;
            }
        }
        self.h_finish();
        observe!(self.decision(t, None, "", "whnf", if t == v { "stuck" } else { "reduced" }););
        self.h_set_wh(t, v);
        Ok(v)
    }

    /// Reduce an open major premise for a multi-constructor non-K recursor.
    /// Returns `Ok(None)` without unfolding `Nat.beq` when canonical `Nat.beq`
    /// has an irreducible `Local` argument (it can never reduce to `Bool.true`
    /// or `Bool.false`), avoiding exponential evaluation of the other argument.
    fn h_whnf_major(&mut self, t: V) -> R<Option<V>> {
        let cached = self.h_memo_wh(t);
        if cached != 0 {
            observe!(self.decision(t, None, "", "wh.hit", "cached"););
            return Ok(Some(cached));
        }
        self.h_start()?;
        let mut v = self.h_core(t)?;
        let mut anchor = v;
        let mut steps = 0u64;
        loop {
            let prev = self.h_memo_wh(v);
            if prev != 0 {
                v = prev;
                break;
            }
            if let Some(n) = self.h_reduce_nat(v)? {
                v = n;
                break;
            }
            if let App(f, s, 2) = self.h_node(v)
                && let Const(n, ls) = self.h_node(f)
                && ls.is_empty()
                && n == self.hc_names().nat_beq
                && self
                    .fast_const(n)
                    .is_some_and(|fc| fc.native_op == Some(NatOp::Beq))
            {
                let a = unsafe { *self.hc.args.add(s as usize) };
                let b = unsafe { *self.hc.args.add(s as usize + 1) };
                if matches!(self.h_node(a), Local(..)) || matches!(self.h_node(b), Local(..)) {
                    self.h_finish();
                    return Ok(None);
                }
            }
            let next = self.h_delta(v, "whnf")?;
            if next == v {
                break;
            }
            v = self.h_core(next)?;
            if v == anchor {
                break;
            }
            steps += 1;
            if steps.is_power_of_two() {
                anchor = v;
            }
        }
        self.h_finish();
        self.h_set_wh(t, v);
        Ok(Some(v))
    }

    // -----------------------------------------------------------------------
    // Natural number literals

    pub(super) fn h_number(&mut self, x: V) -> R<Option<NatLit>> {
        if let Nat(k) = self.h_node(x) {
            return Ok(Some(k));
        }
        // A closed number that takes long to reduce: compute it outside the
        // heap, as a decide proof's observation is.
        if self.hc.computations > 0
            && self.h_memo_wh(x) == 0
            && !self.hc.speculating
            && self.h_top(x) == 0
            && matches!(self.h_node(x), App(..) | Const(..) | Let(..) | Proj(..))
        {
            if let Some(k) = self.h_bounded_number(x)? {
                return Ok(Some(k));
            }
            if self.h_memo_wh(x) == 0 {
                self.hc.computations -= 1;
                super::NAT_COMPUTATIONS.fetch_add(1, Relaxed);
                let mark = self.arena.checkpoint();
                let res = match self.h_quote(x) {
                    Ok(Some(e)) => Ok(self.fast_eval_nat_expr(e)),
                    Ok(None) => Ok(None),
                    Err(err) => Err(err),
                };
                self.arena.truncate(mark);
                if let Some(k) = res? {
                    super::NAT_COMPUTED.fetch_add(1, Relaxed);
                    let r = self.h_v(Nat(k));
                    self.h_set_wh(x, r);
                    return Ok(Some(k));
                }
            }
        }
        let n = self.h_whnf(x)?;
        Ok(match self.h_node(n) {
            Nat(k) => Some(k),
            Const(k, _) if k == self.hc_names().zero => Some(NatLit::ZERO),
            _ => None,
        })
    }

    pub(super) fn h_reduce_nat(&mut self, v: V) -> R<Option<V>> {
        hc_count!(Counter::Nat);
        let App(f, _, len) = self.h_node(v) else {
            return Ok(None);
        };
        let Const(n, ls) = self.h_node(f) else {
            return Ok(None);
        };
        if !ls.is_empty() || !self.has_nat() {
            return Ok(None);
        }
        let names = self.hc_names();
        if len == 1 && n == names.byte_array_size && self.has_verified_byte_array_size() {
            let b = self.h_whnf(self.h_slice(v)[0])?;
            if let ByteArray(ba) = self.h_node(b) {
                return Ok(Some(self.h_v(Nat(NatLit::from_u64(ba.as_bytes().len() as u64)))));
            }
            return Ok(None);
        }
        if len == 2
            && n == names.byte_array_get_as_nat
            && self.has_verified_byte_array_get_as_nat()
        {
            let (a, b) = (self.h_slice(v)[0], self.h_slice(v)[1]);
            let a = self.h_whnf(a)?;
            let ByteArray(ba) = self.h_node(a) else {
                return Ok(None);
            };
            let Some(idx) = self.h_number(b)? else {
                return Ok(None);
            };
            let bytes = ba.as_bytes();
            let byte = idx
                .to_u64()
                .and_then(|i| bytes.get(i as usize).copied())
                .unwrap_or(0);
            return Ok(Some(self.h_v(Nat(NatLit::from_u64(u64::from(byte))))));
        }
        if len == 1 && n == names.succ {
            let b = self.h_slice(v)[0];
            let y = match self.h_node(b) {
                Nat(k) => k,
                Const(k, _) if k == names.zero => NatLit::ZERO,
                _ if self.h_top(b) != 0 => return Ok(None),
                _ => match self.h_number(b)? {
                    Some(k) => k,
                    None => return Ok(None),
                },
            };
            let r = match y.to_u64() {
                Some(k) if k < u64::MAX => NatLit::from_u64(k + 1),
                _ => NatLit::from_big(y.to_biguint() + 1u32),
            };
            return Ok(Some(self.h_v(Nat(r))));
        }
        if len != 2 || ((names.nat_op_bloom >> (n.raw() & 63)) & 1) == 0 {
            return Ok(None);
        }
        let Some(op) = self.fast_const(n).and_then(|fc| fc.native_op) else {
            return Ok(None);
        };
        let (a, b) = (self.h_slice(v)[0], self.h_slice(v)[1]);
        if matches!(self.h_node(a), Local(..)) || matches!(self.h_node(b), Local(..)) {
            return Ok(None);
        }
        // Short-circuit in O(1) if either argument already has a cached WHNF
        // that is not a numeral (e.g. a stuck projection on a local variable).
        let is_non_nat = |w: V| -> bool {
            w != 0
                && !matches!(self.h_node(w), Nat(_))
                && !matches!(self.h_node(w), Const(k, _) if k == names.zero)
        };
        if is_non_nat(self.h_memo_wh(a)) || is_non_nat(self.h_memo_wh(b)) {
            return Ok(None);
        }
        // Prefer reducing an open argument before a closed one (it is likely
        // stuck). When both are open or both are closed, for operations that
        // recurse structurally on the second argument (`Nat.add`/`sub`/`mul`/
        // `pow`), check `b` first so unfolding `Nat.mul x 2^32` into
        // `Nat.add (Nat.rec ... (2^32-1)) x` immediately sees `x` is stuck
        // instead of recursing 2^32 levels deep into the left accumulator.
        let b_first = if self.h_top(a) == 0 && self.h_top(b) != 0 {
            true
        } else if self.h_top(a) != 0 && self.h_top(b) == 0 {
            false
        } else {
            !matches!(self.h_node(a), Nat(_))
                && matches!(op, NatOp::Add | NatOp::Sub | NatOp::Mul | NatOp::Pow)
        };
        let (x, y) = if b_first {
            let Some(y) = self.h_number(b)? else {
                return Ok(None);
            };
            let Some(x) = self.h_number(a)? else {
                return Ok(None);
            };
            (x, y)
        } else {
            let Some(x) = self.h_number(a)? else {
                return Ok(None);
            };
            let Some(y) = self.h_number(b)? else {
                return Ok(None);
            };
            (x, y)
        };
        Ok(Some(self.h_nat_op(op, x, y)?))
    }

    fn h_nat_op(&mut self, op: NatOp, x: NatLit, y: NatLit) -> R<V> {
        if let (Some(a), Some(b)) = (x.to_u64(), y.to_u64())
            && let Some(r) = arithmetic::compute_small(op, a, b)
        {
            return Ok(match r {
                NatValue::Small(n) => self.h_v(Nat(NatLit::from_u64(n))),
                NatValue::Big(n) => self.h_v(Nat(NatLit::from_big(n))),
                NatValue::Bool(b) => self.h_boolean(b)?,
            });
        }
        if self.hc.speculating {
            const SPEC_BIG_BITS: u64 = 4096;
            let too_big = (!x.is_inline() && x.bits() > SPEC_BIG_BITS)
                || (!y.is_inline() && y.bits() > SPEC_BIG_BITS)
                || (op == NatOp::Shl
                    && !x.is_zero()
                    && y.to_u64()
                        .is_none_or(|s| x.bits().saturating_add(s) > SPEC_BIG_BITS))
                || (op == NatOp::Pow
                    && x.bits() > 1
                    && y.to_u64()
                        .is_none_or(|e| e.saturating_mul(x.bits() - 1) > SPEC_BIG_BITS));
            if too_big {
                self.hc.steps = self.hc.budget;
                stop!();
            }
        }
        // Lean does not compute numbers over its limit either.
        let Ok(r) = arithmetic::compute(op, &x.to_biguint(), &y.to_biguint()) else {
            stop!()
        };
        Ok(match r {
            NatResult::Nat(n) => {
                if self.hc.speculating && n.bits() > 4096 {
                    self.hc.steps = self.hc.budget;
                    stop!();
                }
                self.h_v(Nat(NatLit::from_big(n)))
            }
            NatResult::Bool(b) => self.h_boolean(b)?,
        })
    }

    pub(super) fn h_boolean(&mut self, b: bool) -> R<V> {
        let names = self.hc_names();
        let n = if b { names.yes } else { names.no };
        if self.fast_const(n).is_none() {
            stop!();
        }
        Ok(self.h_v(Const(n, Levels::EMPTY)))
    }

    /// A literal as a constructor application.
    pub(super) fn h_expand_literal(&mut self, v: V) -> R<V> {
        let Nat(n) = self.h_node(v) else {
            if !self.format_v32 && let Str(s) = self.h_node(v) {
                return self.h_expand_string(s);
            }
            return Ok(v);
        };
        if !self.has_nat() {
            stop!();
        }
        let names = self.hc_names();
        if n.is_zero() {
            return Ok(self.h_v(Const(names.zero, Levels::EMPTY)));
        }
        let pred = self.h_v(Nat(n.pred()));
        let succ = self.h_v(Const(names.succ, Levels::EMPTY));
        Ok(self.h_app(succ, pred))
    }

    /// A string literal as `String.ofList` of its characters.
    fn h_expand_string(&mut self, s: StrLit) -> R<V> {
        let of_list_name = Name::new("s6:Strings6:ofList");
        let ch_name = Name::new("s4:Char");
        let of_nat_name = Name::new("s4:Chars5:ofNat");
        let nil_name = Name::new("s4:Lists3:nil");
        let cons_name = Name::new("s4:Lists4:cons");
        if self.fast_const(of_list_name).is_none()
            || self.fast_const(ch_name).is_none()
            || self.fast_const(of_nat_name).is_none()
            || self.fast_const(nil_name).is_none()
            || self.fast_const(cons_name).is_none()
        {
            stop!();
        }
        let of_list = self.h_v(Const(of_list_name, Levels::EMPTY));
        let ch = self.h_v(Const(ch_name, Levels::EMPTY));
        let of_nat = self.h_v(Const(of_nat_name, Levels::EMPTY));
        let u0 = Levels::from_univs(&[Univ::ZERO]);
        let nil = self.h_v(Const(nil_name, u0));
        let cons = self.h_v(Const(cons_name, u0));
        let mut tail = self.h_app(nil, ch);
        for c in s.as_str().chars().rev() {
            self.h_start()?;
            self.h_finish();
            let code = self.h_v(Nat(NatLit::from_u64(u64::from(u32::from(c)))));
            let value = self.h_app(of_nat, code);
            tail = self.h_apps(cons, &[ch, value, tail]);
        }
        let s = self.h_app(of_list, tail);
        self.h_whnf(s)
    }

    /// `Array.mk.{0} UInt8 [UInt8.ofNat b_0, ...]` for a byte array literal:
    /// the reduct of `proj ByteArray 0 ba`.
    fn h_byte_array_data(&mut self, ba: ByteArrayLit) -> R<V> {
        let uint8_name = Name::new("s5:UInt8");
        let of_nat_name = Name::new("s5:UInt8s5:ofNat");
        let array_mk_name = Name::new("s5:Arrays2:mk");
        let nil_name = Name::new("s4:Lists3:nil");
        let cons_name = Name::new("s4:Lists4:cons");
        if self.fast_const(array_mk_name).is_none()
            || self.fast_const(uint8_name).is_none()
            || self.fast_const(of_nat_name).is_none()
            || self.fast_const(nil_name).is_none()
            || self.fast_const(cons_name).is_none()
        {
            stop!();
        }
        let u0 = Levels::from_univs(&[Univ::ZERO]);
        let uint8 = self.h_v(Const(uint8_name, Levels::EMPTY));
        let of_nat = self.h_v(Const(of_nat_name, Levels::EMPTY));
        let array_mk = self.h_v(Const(array_mk_name, u0));
        let nil = self.h_v(Const(nil_name, u0));
        let cons = self.h_v(Const(cons_name, u0));
        let mut tail = self.h_app(nil, uint8);
        for &b in ba.as_bytes().iter().rev() {
            self.h_start()?;
            self.h_finish();
            let code = self.h_v(Nat(NatLit::from_u64(u64::from(b))));
            let elem = self.h_app(of_nat, code);
            tail = self.h_apps(cons, &[uint8, elem, tail]);
        }
        Ok(self.h_apps(array_mk, &[uint8, tail]))
    }
}
