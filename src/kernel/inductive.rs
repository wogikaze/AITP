use std::sync::Arc;
use super::{Kernel, recursor::Recursor};
use crate::{
    arena::{
        expr::{ExprId, Node},
        level::Level,
        name::Name,
    },
    error::{ErrKind, Error, Result},
};
use std::collections::HashSet;

pub(crate) struct SimpleInductive {
    pub name: Name,
    pub params: Vec<Name>,
    pub ty: ExprId,
    pub num_params: usize,
    pub num_indices: usize,
    pub constructors: Vec<(Name, ExprId, usize)>,
    pub recursors: Vec<SimpleRecursor>,
}

pub(crate) struct SimpleRecursor {
    pub name: Name,
    pub params: Vec<Name>,
    pub ty: ExprId,
    pub k: bool,
    pub rules: Vec<(Name, ExprId, usize)>,
}

struct Constructor {
    name: Name,
    term: ExprId,
    fields: Vec<ExprId>,
    indices: Vec<ExprId>,
    recursive: Vec<RecursiveField>,
}

struct RecursiveField {
    index: usize,
    domains: Vec<ExprId>,
    indices: Vec<ExprId>,
}

fn positive(level: &Level) -> bool {
    match level {
        Level::Succ(_) => true,
        Level::Max(a, b) => positive(a) || positive(b),
        Level::Imax(_, b) => positive(b),
        _ => false,
    }
}

impl Kernel {
    /// Strip `outParam`, `semiOutParam`, `optParam` and `autoParam` wrappers,
    /// like Lean's `Expr.consumeTypeAnnotations`: only the wrapper goes, the
    /// wrapped type is kept as written (its `let`s are not reduced).
    pub(super) fn erase_parameter_annotation(&mut self, mut term: ExprId) -> Result<ExprId> {
        loop {
            let (head, args) = self.spine(term, 0)?;
            let arity = match self.arena.get(head) {
                Node::Const(name, _) => match name.as_str() {
                    "s8:outParam" | "s12:semiOutParam" => 1,
                    "s8:optParam" | "s9:autoParam" => 2,
                    _ => return Ok(term),
                },
                _ => return Ok(term),
            };
            if args.len() != arity {
                return Ok(term);
            }
            // `spine` lists arguments last first.
            term = args[arity - 1];
        }
    }

    pub(super) fn telescope(&self, mut ty: ExprId, count: usize) -> Result<(Vec<ExprId>, ExprId)> {
        let mut domains = Vec::new();
        for _ in 0..count {
            let Node::Pi(domain, body) = *self.arena.get(ty) else {
                return Err(Error::new("invalid inductive telescope".into()));
            };
            domains.push(domain);
            ty = body;
        }
        Ok((domains, ty))
    }

    /// The telescope of an inductive type's type: like Lean, the result
    /// may be reduced to expose more binders (e.g. a definition unfolding
    /// to a function type supplies indices).
    pub(super) fn type_telescope(
        &mut self,
        mut ty: ExprId,
        count: usize,
    ) -> Result<(Vec<ExprId>, ExprId)> {
        let mut domains = Vec::new();
        loop {
            while domains.len() < count
                && let Node::Pi(domain, body) = *self.arena.get(ty)
            {
                domains.push(domain);
                ty = body;
            }
            let reduced = self.whnf(ty, 0)?;
            if reduced == ty {
                break;
            }
            ty = reduced;
        }
        if domains.len() != count {
            return Err(Error::new("invalid inductive telescope".into()));
        }
        Ok((domains, ty))
    }

    pub(super) fn bind(&mut self, domains: &[ExprId], mut body: ExprId, lambda: bool) -> ExprId {
        for &domain in domains.iter().rev() {
            body = self.intern(if lambda {
                Node::Lam(domain, body)
            } else {
                Node::Pi(domain, body)
            });
        }
        body
    }

    pub(super) fn variables(&mut self, depth: usize, start: usize, count: usize) -> Vec<ExprId> {
        (start..start + count)
            .map(|slot| self.intern(Node::Bvar(depth - slot - 1)))
            .collect()
    }

    pub(super) fn apply(
        &mut self,
        mut head: ExprId,
        args: impl IntoIterator<Item = ExprId>,
    ) -> ExprId {
        for arg in args {
            head = self.intern(Node::App(head, arg));
        }
        head
    }

    pub(super) fn mentions(&mut self, root: ExprId, name: &Name) -> Result<bool> {
        let mut pending = vec![root];
        let mut seen = HashSet::new();
        while let Some(id) = pending.pop() {
            if !seen.insert(id) {
                continue;
            }
            self.tick(0)?;
            match self.arena.get(id) {
                Node::Const(n, _) if n == name => return Ok(true),
                Node::Pi(a, b) | Node::Lam(a, b) | Node::App(a, b) => pending.extend([*a, *b]),
                Node::Proj(n, _, expr) => {
                    if n == name {
                        return Ok(true);
                    }
                    pending.push(*expr);
                }
                Node::Let(a, b, c) => pending.extend([*a, *b, *c]),
                _ => (),
            }
        }
        Ok(false)
    }

    fn inductive_indices(
        &mut self,
        ty: ExprId,
        target: ExprId,
        params: usize,
        fields: usize,
        indices: usize,
    ) -> Result<Option<Vec<ExprId>>> {
        let (head, mut args) = self.spine(ty, 0)?;
        if !self.arena.expr_eq(head, target) || args.len() != params + indices {
            return Ok(None);
        }
        args.reverse();
        let expected_vars = self.variables(params + fields, 0, params);
        if !args[..params]
            .iter()
            .zip(expected_vars.iter())
            .all(|(&a, &b)| self.arena.expr_eq(a, b))
        {
            return Ok(None);
        }
        Ok(Some(args.split_off(params)))
    }

    fn recursion_view(
        &mut self,
        field: &RecursiveField,
        added: usize,
        local_fields: usize,
    ) -> Result<(Vec<ExprId>, Vec<ExprId>, ExprId)> {
        let extra = local_fields - field.index;
        let mut domains = Vec::new();
        for (i, &domain) in field.domains.iter().enumerate() {
            let domain = self.lift_from(domain, added, field.index + i, 0)?;
            domains.push(self.lift_from(domain, extra, i, 0)?);
        }
        let binders = domains.len();
        let mut indices = Vec::new();
        for &index in &field.indices {
            let index = self.lift_from(index, added, field.index + binders, 0)?;
            indices.push(self.lift_from(index, extra, binders, 0)?);
        }
        let field = self.intern(Node::Bvar(extra + binders - 1));
        let args = self.variables(binders, 0, binders);
        let value = self.apply(field, args);
        Ok((domains, indices, value))
    }

    pub(crate) fn add_simple_inductive(&mut self, decl: SimpleInductive) -> Result<()> {
        let _frame = crate::diag::enter(crate::diag::Phase::Inductive, decl.ty.raw(), 0);
        let p = decl.num_params;
        let n = decl.num_indices;
        if p > 32 || n > 32 {
            return Err(Error::new("unsupported: inductive telescope limit".into()));
        }
        let rec_name = Name::from(format!("{}s3:rec", decl.name.as_str()));
        if decl.recursors.len() != 1 || decl.recursors[0].name != rec_name {
            return Err(Error::new("invalid inductive recursor name or count".into()));
        }
        self.add_lowered(decl.name, decl.params.clone(), decl.ty, None, false, false)?;
        let (domains, sort) = self.type_telescope(decl.ty, p + n)?;
        let Node::Sort(level) = self.arena.get(sort).clone() else {
            return Err(Error::new("invalid inductive result sort".into()));
        };
        let level = (*level).clone();
        let (parameters, indices) = domains.split_at(p);
        let universes = decl
            .params
            .iter()
            .cloned()
            .map(Level::Param)
            .collect::<Vec<_>>();
        let target = self.intern(Node::Const(
            decl.name,
            crate::arena::level::Levels::from(universes.clone()),
        ));
        let is_prop = self.level_eq(&level, &Level::Zero)?;
        let mut singleton_elimination = decl.constructors.len() <= 1;
        let mut constructors = Vec::new();
        for (name, ty, fields) in decl.constructors {
            let mut proof_fields = Vec::with_capacity(fields);
            let (domains, result) = self.telescope(ty, p + fields)?;
            let mut context = Vec::new();
            for (&actual, &expected) in domains[..p].iter().zip(parameters) {
                if !self.defeq(actual, expected, &mut context, 0, false)? {
                    return Err(Error::new(
                        "invalid inductive constructor parameter telescope".into(),
                    ));
                }
                context.push(expected);
            }
            let result_indices = self
                .inductive_indices(result, target, p, fields, n)?
                .ok_or_else(|| Error::new("invalid inductive constructor result".into()))?;
            for &idx in &result_indices {
                if self.mentions(idx, &decl.name)? {
                    return Err(Error::new(
                        "unsupported: recursive constructor result index".into(),
                    ));
                }
            }
            let mut recursive = Vec::new();
            let mut ctx = parameters.to_vec();
            for (i, &field) in domains[p..].iter().enumerate() {
                let mut reduced = self.whnf(field, 0)?;
                let mut binders = Vec::new();
                while let Node::Pi(domain, body) = *self.arena.get(reduced) {
                    binders.push(domain);
                    reduced = self.whnf(body, 0)?;
                }
                if let Some(args) =
                    self.inductive_indices(reduced, target, p, i + binders.len(), n)?
                {
                    for &arg in binders.iter().chain(&args) {
                        if self.mentions(arg, &decl.name)? {
                            return Err(Error::new(
                                "unsupported: nested recursive field argument".into(),
                            ));
                        }
                    }
                    recursive.push(RecursiveField {
                        index: i,
                        domains: binders,
                        indices: args,
                    });
                } else if self.mentions(reduced, &decl.name)? {
                    let (head, _) = self.spine(reduced, 0)?;
                    if let Node::Const(name, _) = self.arena.get(head)
                        && self.recursors.contains_key(name)
                    {
                        return Err(Error::new(
                            "recursive occurrence under a recursor in a constructor field".into(),
                        ));
                    }
                    return Err(Error::new("unsupported: nested recursive field".into()));
                } else {
                    for &domain in &binders {
                        if self.mentions(domain, &decl.name)? {
                            return Err(Error::kinded(
                                ErrKind::NonPositive,
                                "negative recursive occurrence in constructor field",
                            ));
                        }
                    }
                }
                let field_sort = self.sort_of(field, &mut ctx, 0)?;
                if !is_prop
                    && !self.level_eq(
                        &Level::Max(Box::new(level.clone()), Box::new(field_sort.clone())),
                        &level,
                    )?
                {
                    return Err(Error::new("invalid inductive constructor field universe".into()));
                }
                proof_fields.push(self.level_eq(&field_sort, &Level::Zero)?);
                let field_var = Node::Bvar(fields - i - 1);
                singleton_elimination &= result_indices
                    .iter()
                    .any(|&idx| *self.arena.get(idx) == field_var)
                    || self.level_eq(&field_sort, &Level::Zero)?;
                ctx.push(field);
            }
            self.add_lowered(name, decl.params.clone(), ty, None, false, false)?;
            Arc::make_mut(&mut self.proof_fields).insert(name, proof_fields);
            let term = self.intern(Node::Const(
                name,
                crate::arena::level::Levels::from(universes.clone()),
            ));
            constructors.push(Constructor {
                name,
                term,
                fields: domains[p..]
                    .iter()
                    .map(|&d| self.erase_parameter_annotation(d))
                    .collect::<Result<_>>()?,
                indices: result_indices,
                recursive,
            });
        }

        let rec = decl.recursors.into_iter().next().unwrap();
        let m = constructors.len();
        let motive_level = if rec.params == decl.params {
            Level::Zero
        } else if rec.params.get(1..) == Some(decl.params.as_slice())
            && !decl.params.contains(&rec.params[0])
        {
            if !positive(&level) && !singleton_elimination {
                return Err(Error::new(
                    "large elimination from an inductive that may be in Prop".into(),
                ));
            }
            Level::Param(rec.params[0])
        } else {
            return Err(Error::new("invalid recursor universe parameters".into()));
        };
        let expected_k = is_prop && m == 1 && constructors[0].fields.is_empty();
        if rec.k != expected_k {
            return Err(Error::new("invalid recursor K rule".into()));
        }
        let sort = self.intern(Node::Sort(crate::arena::level::Univ::from(motive_level)));
        let target_args = self.variables(p + n, 0, p + n);
        let major = self.apply(target, target_args);
        let motive = self.intern(Node::Pi(major, sort));
        let motive = self.bind(indices, motive, false);
        let mut prefix = Vec::new();
        for &parameter in parameters {
            prefix.push(self.erase_parameter_annotation(parameter)?);
        }
        prefix.push(motive);
        for ctor in &constructors {
            let added = prefix.len() - p;
            let f = ctor.fields.len();
            let r = ctor.recursive.len();
            let local = p + added + f + r;
            let mut fields = Vec::new();
            for (i, &domain) in ctor.fields.iter().enumerate() {
                fields.push(self.lift_from(domain, added, i, 0)?);
            }
            let mut ctor_args = self.variables(local, 0, p);
            ctor_args.extend(self.variables(local, p + added, f));
            let value = self.apply(ctor.term, ctor_args);
            let fun = self.intern(Node::Bvar(local - p - 1));
            let mut result_indices = Vec::new();
            for &idx in &ctor.indices {
                let idx = self.lift_from(idx, added, f, 0)?;
                result_indices.push(self.lift(idx, r, 0)?);
            }
            let result = self.apply(fun, result_indices.into_iter().chain([value]));
            for (j, field) in ctor.recursive.iter().enumerate() {
                let local = p + added + f + j;
                let (domains, indices, value) = self.recursion_view(field, added, f + j)?;
                let fun = self.intern(Node::Bvar(local + domains.len() - p - 1));
                let hypothesis = self.apply(fun, indices.into_iter().chain([value]));
                fields.push(self.bind(&domains, hypothesis, false));
            }
            let minor = self.bind(&fields, result, false);
            prefix.push(minor);
        }
        let added = m + 1;
        let mut tail = Vec::new();
        for (i, &idx) in indices.iter().enumerate() {
            tail.push(self.lift_from(idx, added, i, 0)?);
        }
        let depth = prefix.len() + n;
        let mut args = self.variables(depth, 0, p);
        args.extend(self.variables(depth, prefix.len(), n));
        tail.push(self.apply(target, args));
        let fun = self.intern(Node::Bvar(depth - p));
        let args = self.variables(depth + 1, prefix.len(), n + 1);
        let result = self.apply(fun, args);
        let result = self.bind(&tail, result, false);
        let ty = self.bind(&prefix, result, false);
        if !self.arena.expr_eq(ty, rec.ty) || rec.rules.len() != m {
            return Err(Error::new(
                "invalid inductive recursor type or rule count".into(),
            ));
        }
        let rec_levels: Vec<_> = rec.params.iter().cloned().map(Level::Param).collect();
        let rec_term = self.intern(Node::Const(
            rec.name,
            crate::arena::level::Levels::from(rec_levels),
        ));
        let mut reductions = Vec::new();
        for (i, (ctor, (name, rhs, fields))) in constructors.iter().zip(rec.rules).enumerate() {
            if name != ctor.name || fields != ctor.fields.len() {
                return Err(Error::new("invalid recursor constructor or field count".into()));
            }
            let depth = prefix.len() + fields;
            let minor = self.intern(Node::Bvar(m + fields - i - 1));
            let args = self.variables(depth, prefix.len(), fields);
            let mut body = self.apply(minor, args);
            let call_args = self.variables(depth, 0, prefix.len());
            let call = self.apply(rec_term, call_args);
            for field in &ctor.recursive {
                let (domains, indices, value) = self.recursion_view(field, added, fields)?;
                let call = self.lift(call, domains.len(), 0)?;
                let hypothesis = self.apply(call, indices.into_iter().chain([value]));
                let hypothesis = self.bind(&domains, hypothesis, true);
                body = self.intern(Node::App(body, hypothesis));
            }
            let mut rule_fields = Vec::new();
            for (i, &field) in ctor.fields.iter().enumerate() {
                rule_fields.push(self.lift_from(field, added, i, 0)?);
            }
            let body = self.bind(&rule_fields, body, true);
            let expected = self.bind(&prefix, body, true);
            if !self.arena.expr_eq(rhs, expected) {
                return Err(Error::new("invalid inductive recursor rule".into()));
            }
            reductions.push((name, rhs, fields));
        }
        self.add_lowered(rec.name, rec.params.clone(), rec.ty, None, false, false)?;
        let mut structure = None;
        let mut structure_sort = None;
        if let [ctor] = constructors.as_slice()
            && n == 0
        {
            let eta = ctor.recursive.is_empty();
            Arc::make_mut(&mut self.structures).insert(
                decl.name,
                super::projection::Structure {
                    ctor: ctor.name,
                    num_params: p,
                    fields: ctor.fields.len(),
                    eta,
                },
            );
        }
        if let [ctor] = constructors.as_slice()
            && n == 0
            && ctor.recursive.is_empty()
        {
            structure = Some(decl.name);
            if !positive(&level) {
                structure_sort = Some(crate::arena::level::Univ::from(level.clone()));
            }
        }
        let is_nat = rec.name.as_str() == super::literal::NAT_REC;
        let rec_name = rec.name;
        let k_indices = rec.k.then(|| constructors[0].indices.clone());
        if let Some(indices) = &k_indices
            && !indices.is_empty()
        {
            self.pinned_nodes = self.pinned_nodes.max(self.arena.checkpoint());
        }
        Arc::make_mut(&mut self.recursors).insert(
            rec_name,
            Recursor {
                rules: reductions,
                structure,
                structure_sort,
                major_sort_check: false,
                params: rec.params,
                num_params: p,
                constructor_params: p,
                num_motives: 1,
                num_minors: m,
                num_indices: n,
                is_recursive: constructors.iter().any(|c| !c.recursive.is_empty()),
                k_indices,
            },
        );
        Arc::make_mut(&mut self.inductives).insert(decl.name);
        self.sync_fast_const(rec_name);
        self.sync_fast_const(decl.name);
        if is_nat {
            self.refresh_nat();
        }
        Ok(())
    }
}
