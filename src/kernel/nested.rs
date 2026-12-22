//! Mutual and nested inductive blocks.
//!
//! As in Lean, a nested occurrence such as `List (Tree α)` in a constructor
//! field is treated as an auxiliary member of the block: a family whose
//! constructors are the container's constructors specialised to the
//! occurrence's parameters. Occurrences found in those constructors add
//! further members, so containers may themselves be nested, mutual or
//! indexed. The recursors of all members are rebuilt from the constructors
//! and must match the exported ones exactly.
use std::sync::Arc;

use crate::hash::HashSet;

use super::{
    Kernel,
    inductive::{InductiveFlags, InductiveInfo, SimpleInductive, SimpleRecursor},
    projection::Structure,
    recursor::Recursor,
};
use crate::{
    arena::{
        expr::{ExprId, Node},
        level::{LevelNode, Levels, Univ},
        name::Name,
    },
    error::{ErrKind, Error, Result},
};

struct Family {
    /// The family's type former applied to its parameters, a term over the
    /// block parameters: `I params` for a type of the block, the container
    /// applied to the occurrence's parameter arguments for a nested family.
    template: ExprId,
    /// Index domains, each over the parameters and the previous indices.
    index_domains: Vec<ExprId>,
    recursor: Name,
    constructor_params: usize,
    constructors: Vec<Constructor>,
}

struct Constructor {
    name: Name,
    /// The constructor applied to the family's parameters, over the block
    /// parameters.
    term: ExprId,
    /// Field domains: field `i` lives over the parameters and fields `< i`.
    fields: Vec<ExprId>,
    /// Result indices, over the parameters and all fields.
    indices: Vec<ExprId>,
    recursive: Vec<RecursiveField>,
}

struct RecursiveField {
    index: usize,
    family: usize,
    /// Binder domains of the field's type, over the parameters, the fields
    /// before it and the earlier binders.
    domains: Vec<ExprId>,
    /// Indices of the occurrence, over the parameters, the fields before it
    /// and all binders.
    indices: Vec<ExprId>,
}

fn positive(level: Univ) -> bool {
    match level.node() {
        LevelNode::Succ(_) => true,
        LevelNode::Max(a, b) => positive(a) || positive(b),
        LevelNode::Imax(_, b) => positive(b),
        _ => false,
    }
}

impl Kernel {
    pub(crate) fn check_inductive_block(
        &mut self,
        types: Vec<(SimpleInductive, usize)>,
        recs: Vec<SimpleRecursor>,
    ) -> Result<()> {
        let temp_idx = self.arena.begin_temp_index();
        #[cfg(feature = "attribution")]
        let span = types.first().and_then(|(d, _)| crate::attribution::begin(
            self.line, d.name.as_str(), "inductive_block", "inductive", self));
        let is_unsafe = types.first().is_some_and(|(decl, _)| decl.is_unsafe);
        let unsafe_names = if is_unsafe {
            let mut names = Vec::new();
            for (decl, _) in &types {
                names.push(decl.name);
                names.extend(decl.constructors.iter().map(|(n, _, _)| *n));
            }
            names.extend(recs.iter().map(|rec| rec.name));
            Some(names)
        } else {
            None
        };
        let res = self.check_inductive_block_inner(types, recs);
        #[cfg(feature = "attribution")]
        if let Some(span) = span {
            span.finish(if res.is_ok() { "ok" } else { "error" }, self.checkpoint(), || self.profile_tables());
        }
        self.arena.end_temp_index(temp_idx);
        if res.is_ok() && let Some(names) = unsafe_names {
            self.mark_unsafe_names(names);
        }
        res
    }

    fn check_inductive_block_inner(
        &mut self,
        types: Vec<(SimpleInductive, usize)>,
        mut recs: Vec<SimpleRecursor>,
    ) -> Result<()> {
        let _frame = crate::diag::enter(crate::diag::Phase::Inductive, 0, 0);
        if types.is_empty() {
            return Err(Error::new("empty inductive block".into()));
        }
        let nested = types[0].1;
        let expected_families = types
            .len()
            .checked_add(nested)
            .ok_or_else(|| Error::new("invalid nested inductive count".into()))?;
        if expected_families != recs.len() {
            return Err(Error::new(
                "incorrect number of recursors in inductive block".into(),
            ));
        }
        let p = types[0].0.num_params;
        let universe_params = types[0].0.params.clone();
        if types.iter().any(|(ty, _)| {
            ty.num_params != p || ty.params != universe_params
        }) {
            return Err(Error::new("invalid inductive block parameters".into()));
        }
        if types.iter().any(|(ty, _)| ty.is_unsafe != types[0].0.is_unsafe) {
            return Err(Error::new(
                "mutually defined inductive types must agree on isUnsafe".into(),
            ));
        }
        let block_flags: Option<InductiveFlags> = types[0].0.flags;
        if let Some(bf) = block_flags {
            for (ty, _) in &types {
                let Some(f) = ty.flags else {
                    return Err(Error::new("missing inductive block flags".into()));
                };
                if f.is_impredicative != bf.is_impredicative {
                    return Err(Error::new(
                        "mutually defined inductive types must agree on isImpredicative".into(),
                    ));
                }
                if f.has_large_elim != bf.has_large_elim {
                    return Err(Error::new(
                        "mutually defined inductive types must agree on hasLargeElim".into(),
                    ));
                }
                if f.is_k {
                    return Err(Error::new(
                        "mutual or nested inductive types cannot be K-like".into(),
                    ));
                }
            }
        }
        let universes = Levels::from_univs(
            &universe_params
                .iter()
                .copied()
                .map(Univ::param)
                .collect::<Vec<_>>(),
        );
        let names = types.iter().map(|(ty, _)| ty.name).collect::<Vec<_>>();
        // Inductive types in a mutual block must be well-typed before any
        // member of the block is declared (inductive-inductive blocks are
        // forbidden).
        self.refuel();
        for (decl, _) in &types {
            if self.mentions_any(decl.ty, &names)? {
                return Err(Error::new(
                    "inductive block type cannot mention block member".into(),
                ));
            }
        }
        for (decl, _) in &types {
            self.add_lowered(decl.name, decl.params.clone(), decl.ty, None, false, false)?;
        }
        for (decl, _) in &types {
            for (name, ty, _) in &decl.constructors {
                self.add_lowered(*name, decl.params.clone(), *ty, None, false, false)?;
            }
        }

        // The block's types: shared parameters, one universe.
        let (first_domains, _) = self.telescope(types[0].0.ty, p)?;
        let mut parameters = Vec::new();
        for &domain in &first_domains {
            parameters.push(self.erase_parameter_annotation(domain)?);
        }
        let params = self.variables(p, 0, p);
        let mut level = None;
        let mut families = Vec::new();
        for (decl, _) in &types {
            let n = decl.num_indices;
            let (domains, sort) = self.type_telescope(decl.ty, p, n)?;
            self.check_parameters(&domains[..p], &parameters)?;
            let Node::Sort(sort) = self.arena.get(sort) else {
                return Err(Error::new("invalid inductive result sort".into()));
            };
            match level {
                None => level = Some(sort),
                Some(level) => {
                    if !self.level_eq(level, sort)? {
                        return Err(Error::new(
                            "mutually inductive types must live in the same universe".into(),
                        ));
                    }
                }
            }
            let head = self.intern(Node::Const(decl.name, universes));
            families.push(Family {
                template: self.apply(head, params.iter().copied()),
                index_domains: domains[p..].to_vec(),
                recursor: Name::from(format!("{}s3:rec", decl.name.as_str())),
                constructor_params: p,
                constructors: Vec::new(),
            });
        }
        let level = level.expect("a non-empty block has a level");
        let is_prop = self.level_eq(level, Univ::ZERO)?;
        if let Some(bf) = block_flags {
            if bf.is_impredicative && !is_prop {
                return Err(Error::new(
                    "inductive block marked as impredicative must live in Prop".into(),
                ));
            }
            if bf.has_large_elim && (bf.is_impredicative || !positive(level)) {
                return Err(Error::new(
                    "large elimination from a mutual/nested block that may be in Prop".into(),
                ));
            }
        }
        let allow_higher_field = match block_flags {
            Some(bf) => bf.is_impredicative,
            None => is_prop,
        };
        for (family, (decl, _)) in types.iter().enumerate() {
            let template = families[family].template;
            let n = decl.num_indices;
            for &(name, ty, fields) in &decl.constructors {
                let (domains, result) = self.telescope(ty, p + fields)?;
                self.check_parameters(&domains[..p], &parameters)?;
                let indices = self
                    .instance_indices(result, template, fields, n)?
                    .ok_or_else(|| Error::new("invalid inductive constructor result".into()))?;
                for &index in &indices {
                    if self.mentions_any(index, &names)? {
                        return Err(Error::new(
                            "unsupported: recursive constructor result index".into(),
                        ));
                    }
                }
                let mut ctx = parameters.clone();
                let mut proof_fields = Vec::with_capacity(fields);
                let mut erased = Vec::with_capacity(fields);
                for &field in &domains[p..] {
                    let field = self.erase_parameter_annotation(field)?;
                    let field_sort = self.sort_of(field, &mut ctx, 0)?;
                    if !allow_higher_field
                        && !self.level_eq(Univ::max(level, field_sort), level)?
                    {
                        return Err(Error::new("invalid inductive constructor field universe".into()));
                    }
                    proof_fields.push(self.level_eq(field_sort, Univ::ZERO)?);
                    ctx.push(field);
                    erased.push(field);
                }
                Arc::make_mut(&mut self.proof_fields).insert(name, proof_fields);
                let constant = self.intern(Node::Const(name, universes));
                let term = self.apply(constant, params.iter().copied());
                families[family].constructors.push(Constructor {
                    name,
                    term,
                    fields: erased,
                    indices,
                    recursive: Vec::new(),
                });
            }
        }

        // Classify the fields of every family, adding nested families as
        // their occurrences are found, in Lean's order.
        let root = types[0].0.name;
        let outer_impredicative = block_flags.is_some_and(|bf| bf.is_impredicative);
        let mut family = 0;
        while family < families.len() {
            for ctor in 0..families[family].constructors.len() {
                for field in 0..families[family].constructors[ctor].fields.len() {
                    let domain = families[family].constructors[ctor].fields[field];
                    let Some(recursive) = self.classify_field(
                        domain,
                        field,
                        &names,
                        &mut families,
                        expected_families,
                        root,
                        level,
                        outer_impredicative,
                    )?
                    else {
                        continue;
                    };
                    families[family].constructors[ctor]
                        .recursive
                        .push(recursive);
                }
            }
            family += 1;
        }
        if expected_families != families.len() {
            return Err(Error::new("invalid nested family count".into()));
        }
        if block_flags.is_some() {
            let block_is_rec = nested > 0
                || families
                    .iter()
                    .any(|fam| fam.constructors.iter().any(|c| !c.recursive.is_empty()));
            for (fam, (decl, _)) in families.iter().zip(&types) {
                let f = decl.flags.expect("checked above");
                if f.has_projections {
                    if fam.constructors.len() != 1
                        || !fam.index_domains.is_empty()
                        || f.is_impredicative
                    {
                        return Err(Error::new(
                            "invalid hasProjections flag on inductive block member".into(),
                        ));
                    }
                    if f.has_eta && block_is_rec {
                        return Err(Error::new(
                            "recursive inductive block member cannot have eta".into(),
                        ));
                    }
                } else if f.has_eta {
                    return Err(Error::new(
                        "inductive block member cannot have eta without projections".into(),
                    ));
                }
            }
        }
        let m = families.len();
        let minors = families
            .iter()
            .map(|fam| fam.constructors.len())
            .sum::<usize>();

        let mut ordered = Vec::new();
        for fam in &families {
            let index = recs
                .iter()
                .position(|rec| rec.name == fam.recursor)
                .ok_or_else(|| Error::new("missing generated recursor name".into()))?;
            ordered.push(recs.remove(index));
        }
        let rec_params = ordered[0].params.clone();
        if ordered.iter().any(|rec| {
            rec.params != rec_params
                || rec.k
                || rec.num_minors.is_some_and(|nm| nm != minors)
        }) {
            return Err(Error::new(
                "invalid mutual/nested recursor universe parameters or K flag".into(),
            ));
        }
        let (motive_level, expect_rules) = if let Some(bf) = block_flags {
            let motive_level = if !bf.has_large_elim {
                if rec_params != universe_params {
                    return Err(Error::new("invalid recursor universe parameters".into()));
                }
                Univ::ZERO
            } else if rec_params.get(1..) == Some(universe_params.as_slice())
                && !universe_params.contains(&rec_params[0])
            {
                Univ::param(rec_params[0])
            } else {
                return Err(Error::new("invalid recursor universe parameters".into()));
            };
            (motive_level, bf.has_large_elim)
        } else {
            let motive_level = if rec_params == universe_params {
                Univ::ZERO
            } else if rec_params.get(1..) == Some(universe_params.as_slice())
                && !universe_params.contains(&rec_params[0])
            {
                // A block of several types eliminates only into `Prop` when it
                // may itself live in `Prop`.
                if !positive(level) {
                    return Err(Error::new(
                        "large elimination from a mutual/nested block that may be in Prop".into(),
                    ));
                }
                Univ::param(rec_params[0])
            } else {
                return Err(Error::new("invalid recursor universe parameters".into()));
            };
            (motive_level, true)
        };
        let sort = self.intern(Node::Sort(motive_level));

        // Parameters, motives and minor premises shared by all recursors.
        let mut prefix = parameters.clone();
        for (j, fam) in families.iter().enumerate() {
            let n = fam.index_domains.len();
            let major = self.instance(fam.template, p, p + n, p)?;
            let body = self.intern(Node::Pi(major, sort));
            let motive = self.bind(&fam.index_domains.clone(), body, false);
            prefix.push(self.lift(motive, j, 0)?);
        }
        let mut global = 0;
        for (j, fam) in families.iter().enumerate() {
            for ctor in &fam.constructors {
                let depth = p + m + global;
                let added = depth - p;
                let f = ctor.fields.len();
                let r = ctor.recursive.len();
                let local = depth + f + r;
                let mut telescope = Vec::new();
                for (i, &domain) in ctor.fields.iter().enumerate() {
                    telescope.push(self.lift_from(domain, added, i, 0)?);
                }
                let term = self.lift(ctor.term, local - p, 0)?;
                let fields = self.variables(local, depth, f);
                let value = self.apply(term, fields);
                let mut result_indices = Vec::new();
                for &index in &ctor.indices {
                    let index = self.lift_from(index, added, f, 0)?;
                    result_indices.push(self.lift(index, r, 0)?);
                }
                let motive = self.intern(Node::Bvar(local - p - j - 1));
                let result = self.apply(motive, result_indices.into_iter().chain([value]));
                for (k, field) in ctor.recursive.iter().enumerate() {
                    let local = depth + f + k;
                    let (domains, indices, value) = self.field_view(field, added, f + k)?;
                    let motive =
                        self.intern(Node::Bvar(local + domains.len() - p - field.family - 1));
                    let hypothesis = self.apply(motive, indices.into_iter().chain([value]));
                    telescope.push(self.bind(&domains, hypothesis, false));
                }
                prefix.push(self.bind(&telescope, result, false));
                global += 1;
            }
        }
        let depth = prefix.len();
        let added = depth - p;

        let rec_levels = Levels::from_univs(
            &rec_params
                .iter()
                .copied()
                .map(Univ::param)
                .collect::<Vec<_>>(),
        );
        let rec_terms = families
            .iter()
            .map(|fam| self.intern(Node::Const(fam.recursor, rec_levels)))
            .collect::<Vec<_>>();
        let mut first_minor = 0;
        let mut checked = Vec::new();
        for (k, (fam, rec)) in families.iter().zip(ordered).enumerate() {
            let n = fam.index_domains.len();
            let mut tail = Vec::new();
            for (i, &domain) in fam.index_domains.iter().enumerate() {
                tail.push(self.lift_from(domain, added, i, 0)?);
            }
            tail.push(self.instance(fam.template, p, depth + n, depth)?);
            let motive = self.intern(Node::Bvar(depth + n - p - k));
            let args = self.variables(depth + n + 1, depth, n + 1);
            let result = self.apply(motive, args);
            let body = self.bind(&tail, result, false);
            let ty = self.bind(&prefix, body, false);
            let expected_rule_count = if expect_rules {
                fam.constructors.len()
            } else {
                0
            };
            if !self.arena.expr_eq(ty, rec.ty) || rec.rules.len() != expected_rule_count {
                return Err(Error::new(
                    "invalid generated mutual/nested recursor type or rules".into(),
                ));
            }
            let mut rules = Vec::new();
            for (c, (ctor, (name, rhs, arity))) in
                fam.constructors.iter().zip(rec.rules).enumerate()
            {
                let f = ctor.fields.len();
                if name != ctor.name || arity != f {
                    return Err(Error::new(
                        "invalid generated mutual/nested rule constructor or arity".into(),
                    ));
                }
                let scope = depth + f;
                let minor = self.intern(Node::Bvar(scope - (p + m + first_minor + c) - 1));
                let args = self.variables(scope, depth, f);
                let mut body = self.apply(minor, args);
                let call_args = self.variables(scope, 0, depth);
                for field in &ctor.recursive {
                    let call = self.apply(rec_terms[field.family], call_args.iter().copied());
                    let (domains, indices, value) = self.field_view(field, added, f)?;
                    let call = self.lift(call, domains.len(), 0)?;
                    let hypothesis = self.apply(call, indices.into_iter().chain([value]));
                    let hypothesis = self.bind(&domains, hypothesis, true);
                    body = self.intern(Node::App(body, hypothesis));
                }
                let mut fields = Vec::new();
                for (i, &domain) in ctor.fields.iter().enumerate() {
                    fields.push(self.lift_from(domain, added, i, 0)?);
                }
                let body = self.bind(&fields, body, true);
                let expected = self.bind(&prefix, body, true);
                if !self.arena.expr_eq(expected, rhs) {
                    return Err(Error::new(
                        "invalid generated mutual/nested recursor reduction".into(),
                    ));
                }
                rules.push((name, rhs, f));
            }
            first_minor += fam.constructors.len();
            self.add_lowered(fam.recursor, rec_params.clone(), rec.ty, None, false, false)?;
            // A nested occurrence in a structure (e.g. `Prod`): its
            // auxiliary recursor eta-expands the major premise like the
            // structure's own recursor.
            let (container, _) = self.arena.application_shape(fam.template);
            let structure = match &self.arena.get(container) {
                Node::Const(name, _)
                    if !names.contains(name)
                        && fam.index_domains.is_empty()
                        && fam.constructors.len() == 1
                        && self.structures.get(name).is_some_and(|s| s.eta) =>
                {
                    Some(*name)
                }
                _ => None,
            };
            checked.push((
                fam.recursor,
                Recursor {
                    structure,
                    structure_sort: None,
                    major_sort_check: structure.is_some() && !self.format_v32,
                    direct_rules: Vec::new(),
                    rules,
                    params: rec_params.clone(),
                    num_params: p,
                    num_indices: n,
                    num_motives: m,
                    num_minors: minors,
                    constructor_params: fam.constructor_params,
                    is_recursive: true,
                    k_indices: None,
                },
            ));
        }
        let rec_names: Vec<Name> = checked.iter().map(|(n, _)| *n).collect();
        Arc::make_mut(&mut self.recursors).extend(checked);
        Arc::make_mut(&mut self.inductives).extend(names.iter().copied());
        for rec_name in rec_names {
            self.sync_fast_const(rec_name);
        }
        for &ind_name in &names {
            self.sync_fast_const(ind_name);
        }
        for (fam, (decl, _)) in families.iter().zip(&types) {
            let name = decl.name;
            Arc::make_mut(&mut self.inductive_infos).insert(
                name,
                InductiveInfo {
                    num_params: p,
                    ctors: fam
                        .constructors
                        .iter()
                        .map(|c| (c.name, c.fields.len()))
                        .collect(),
                    all: names.clone(),
                    flags: decl.flags,
                },
            );
            if let Some(f) = decl.flags {
                if f.has_projections && let [ctor] = fam.constructors.as_slice() {
                    Arc::make_mut(&mut self.structures).insert(
                        name,
                        Structure {
                            ctor: ctor.name,
                            num_params: p,
                            fields: ctor.fields.len(),
                            eta: f.has_eta,
                        },
                    );
                    if f.has_eta {
                        Arc::make_mut(&mut self.ctor_structures)
                            .insert(ctor.name, (name, p, ctor.fields.len()));
                    }
                }
            } else if let [ctor] = fam.constructors.as_slice()
                && fam.index_domains.is_empty()
            {
                let eta = ctor.recursive.is_empty();
                Arc::make_mut(&mut self.structures).insert(
                    name,
                    Structure {
                        ctor: ctor.name,
                        num_params: p,
                        fields: ctor.fields.len(),
                        eta,
                    },
                );
                if eta {
                    Arc::make_mut(&mut self.ctor_structures)
                        .insert(ctor.name, (name, p, ctor.fields.len()));
                }
            }
        }
        Ok(())
    }

    /// The parameter domains of a type or constructor must be the block's.
    fn check_parameters(&mut self, domains: &[ExprId], parameters: &[ExprId]) -> Result<()> {
        let mut context = Vec::new();
        for (&actual, &expected) in domains.iter().zip(parameters) {
            let actual = self.erase_parameter_annotation(actual)?;
            if !self.arena.expr_eq(actual, expected)
                && !self.defeq(actual, expected, &mut context, 0, false)?
            {
                return Err(Error::new("invalid inductive block parameter telescope".into()));
            }
            context.push(expected);
        }
        Ok(())
    }

    /// `template` (a term over the `p` parameters) placed `depth` binders
    /// deep, applied to the `n` index variables starting at binder `at`.
    fn instance(&mut self, template: ExprId, p: usize, depth: usize, at: usize) -> Result<ExprId> {
        let n = depth - at;
        let head = self.lift(template, depth - p, 0)?;
        let indices = self.variables(depth, at, n);
        Ok(self.apply(head, indices))
    }

    /// The indices of `ty` if it is `template` (seen `binders` binders below
    /// the parameters) applied to `indices` more arguments.
    fn instance_indices(
        &mut self,
        ty: ExprId,
        template: ExprId,
        binders: usize,
        indices: usize,
    ) -> Result<Option<Vec<ExprId>>> {
        let (head, args) = self.spine(ty, 0)?;
        if args.len() < indices {
            return Ok(None);
        }
        // `spine` lists arguments last first.
        let mut forward = args;
        forward.reverse();
        let split = forward.len() - indices;
        let prefix = self.apply(head, forward[..split].iter().copied());
        let lifted = self.lift(template, binders, 0)?;
        if !self.arena.expr_eq(prefix, lifted) {
            return Ok(None);
        }
        Ok(Some(forward.split_off(split)))
    }

    /// Whether the raw field expression contains a nested occurrence whose
    /// container head is syntactically `container` and whose parameters
    /// mention the block. Lean's nested-inductive elimination only rewrites
    /// syntactic inductive applications; a container exposed only by
    /// unfolding a definition is not a nested occurrence (it is a
    /// non-positive occurrence for the positivity checker).
    fn has_syntactic_nested(
        &mut self,
        expr: ExprId,
        container: Name,
        names: &[Name],
    ) -> Result<bool> {
        let mut todo = vec![expr];
        let mut seen = HashSet::default();
        while let Some(e) = todo.pop() {
            if !seen.insert(e) {
                continue;
            }
            match self.arena.get(e) {
                Node::App(..) => {
                    let (head, args) = self.spine(e, 0)?;
                    if let Node::Const(n, _) = self.arena.get(head)
                        && n == container
                    {
                        for &arg in &args {
                            if self.mentions_any(arg, names)? {
                                return Ok(true);
                            }
                        }
                    }
                    let mut cur = e;
                    while let Node::App(f, a) = self.arena.get(cur) {
                        todo.push(a);
                        cur = f;
                    }
                    todo.push(cur);
                }
                Node::Lam(a, b) | Node::Pi(a, b) => {
                    todo.push(a);
                    todo.push(b);
                }
                Node::Let(a, b, c) => {
                    todo.push(a);
                    todo.push(b);
                    todo.push(c);
                }
                Node::Proj(_, _, a) => todo.push(a),
                _ => {}
            }
        }
        Ok(false)
    }

    /// Classify field `index` of a constructor: not recursive, an occurrence
    /// of a family of the block, or a new nested occurrence.
    fn classify_field(
        &mut self,
        domain: ExprId,
        index: usize,
        names: &[Name],
        families: &mut Vec<Family>,
        expected_families: usize,
        root: Name,
        level: Univ,
        outer_impredicative: bool,
    ) -> Result<Option<RecursiveField>> {
        let mut reduced = self.whnf(domain, 0)?;
        let mut binders = Vec::new();
        while let Node::Pi(binder, body) = self.arena.get(reduced) {
            binders.push(binder);
            reduced = self.whnf(body, 0)?;
        }
        for &binder in &binders {
            if self.mentions_any(binder, names)? {
                return Err(Error::kinded(
                    ErrKind::NonPositive,
                    "negative recursive occurrence in constructor field",
                ));
            }
        }
        if !self.mentions_any(reduced, names)? {
            return Ok(None);
        }
        let scope = index + binders.len();
        for family in 0..families.len() {
            let template = families[family].template;
            let n = families[family].index_domains.len();
            if let Some(indices) = self.instance_indices(reduced, template, scope, n)? {
                for &arg in &indices {
                    if self.mentions_any(arg, names)? {
                        return Err(Error::new("unsupported: nested recursive field argument".into()));
                    }
                }
                return Ok(Some(RecursiveField {
                    index,
                    family,
                    domains: binders,
                    indices,
                }));
            }
        }
        let (head, args) = self.spine(reduced, 0)?;
        let Node::Const(container, container_levels) = self.arena.get(head) else {
            return Err(Error::new(
                "unsupported: nested recursive field is not a container application".into(),
            ));
        };
        if names.contains(&container) {
            return Err(Error::new(
                "non-uniform parameters in a recursive occurrence".into(),
            ));
        }
        if !self.has_syntactic_nested(domain, container, names)? {
            return Err(Error::new(
                "non valid nested occurrence (container head is hidden by a definition)".into(),
            ));
        }
        let (k, n) = {
            let rec = self
                .recursors
                .get(&Name::from(format!("{}s3:rec", container.as_str())))
                .ok_or_else(|| {
                    Error::new(
                        "invalid recursive occurrence outside a checked inductive container".into(),
                    )
                })?;
            (rec.num_params, rec.num_indices)
        };
        if args.len() != k + n {
            return Err(Error::new("invalid nested occurrence arity".into()));
        }
        let mut forward = args;
        forward.reverse();
        let indices = forward.split_off(k);
        for &arg in &indices {
            if self.mentions_any(arg, names)? {
                return Err(Error::new(
                    "unsupported: nested occurrence in a container index".into(),
                ));
            }
        }
        // The container's parameters may mention only the block parameters.
        let mut lowered_params = Vec::with_capacity(forward.len());
        for &param in &forward {
            if self.has_loose_below(param, scope)? {
                return Err(Error::new(
                    "unsupported: nested occurrence depends on constructor fields".into(),
                ));
            }
            lowered_params.push(self.lower_loose(param, scope, 0)?);
        }
        // Lean adds one auxiliary type for every member `J` of the container's
        // mutual block, in block order.
        let mutual_members = self
            .inductive_infos
            .get(&container)
            .map(|info| info.all.clone())
            .unwrap_or_else(|| vec![container]);
        if families.len() + mutual_members.len() > expected_families {
            return Err(Error::new("inductive block omits a nested family".into()));
        }
        let mut target_family = None;
        for j_name in mutual_members {
            let j_head = self.intern(Node::Const(j_name, container_levels));
            let j_template = self.apply(j_head, lowered_params.iter().copied());
            let rec_suffix = format!("rec_{}", families.len() + 1 - names.len());
            let recursor =
                Name::from(format!("{}s{}:{rec_suffix}", root.as_str(), rec_suffix.len()));
            let fam_idx = families.len();
            families.push(self.specialize_container(
                j_template,
                recursor,
                names,
                level,
                outer_impredicative,
            )?);
            if j_name == container {
                target_family = Some(fam_idx);
            }
        }
        let family = target_family.ok_or_else(|| {
            Error::new("container missing from its own mutual inductive block".into())
        })?;
        Ok(Some(RecursiveField {
            index,
            family,
            domains: binders,
            indices,
        }))
    }

    /// The family of a nested occurrence: the container's constructors with
    /// the container's parameters instantiated to the occurrence's arguments.
    /// It is one more type of the block, so it must live in the block's
    /// universe `level`.
    fn specialize_container(
        &mut self,
        template: ExprId,
        recursor: Name,
        block_names: &[Name],
        level: Univ,
        outer_impredicative: bool,
    ) -> Result<Family> {
        let (head, mut args) = self.spine(template, 0)?;
        let Node::Const(name, levels) = self.arena.get(head) else {
            return Err(Error::new(
                "unsupported: nested recursive field is not a container application".into(),
            ));
        };
        let container = self
            .recursors
            .get(&Name::from(format!("{}s3:rec", name.as_str())))
            .ok_or_else(|| {
                Error::new("invalid recursive occurrence outside a checked inductive container".into())
            })?;
        let n = container.num_indices;
        let layout = if let Some(info) = self.inductive_infos.get(&name) {
            if let Some(jf) = info.flags {
                if jf.is_k {
                    return Err(Error::new(
                        "K-like container cannot be used for nested inductive".into(),
                    ));
                }
                if jf.has_projections && outer_impredicative {
                    return Err(Error::new(
                        "impredicative inductive cannot be nested through container with projections".into(),
                    ));
                }
            }
            info.ctors.clone()
        } else {
            container
                .rules
                .iter()
                .map(|(name, _, fields)| (*name, *fields))
                .collect::<Vec<_>>()
        };
        args.reverse();
        let instantiate = |kernel: &mut Self, constant: Name| -> Result<ExprId> {
            let decl = kernel.raw_constant(&constant).expect("constant not found in environment");
            let (ty, params) = (decl.ty, decl.params.clone());
            let mut ty = kernel.instantiate_levels(ty, &params, &levels, 0)?;
            for &arg in &args {
                let (_, body) = kernel.telescope(ty, 1)?;
                ty = kernel.instantiate(body, arg, 0)?;
            }
            Ok(ty)
        };
        let ty = instantiate(self, name)?;
        let (index_domains, sort) = self.type_telescope(ty, 0, n)?;
        let Node::Sort(sort) = self.arena.get(sort) else {
            return Err(Error::new("invalid nested container result sort".into()));
        };
        if !self.level_eq(level, sort)? {
            return Err(Error::new(
                "mutually inductive types must live in the same universe".into(),
            ));
        }
        for &dom in &index_domains {
            if self.mentions_any(dom, block_names)? {
                return Err(Error::new(
                    "nested container index domain cannot mention inductive block".into(),
                ));
            }
        }
        let mut constructors = Vec::new();
        for (ctor, arity) in layout {
            let ty = instantiate(self, ctor)?;
            let (domains, result) = self.telescope(ty, arity)?;
            let indices = self
                .instance_indices(result, template, arity, n)?
                .ok_or_else(|| Error::new("invalid nested container constructor result".into()))?;
            let mut fields = Vec::new();
            for domain in domains {
                fields.push(self.erase_parameter_annotation(domain)?);
            }
            let constant = self.intern(Node::Const(ctor, levels));
            let term = self.apply(constant, args.iter().copied());
            constructors.push(Constructor {
                name: ctor,
                term,
                fields,
                indices,
                recursive: Vec::new(),
            });
        }
        Ok(Family {
            template,
            index_domains,
            recursor,
            constructor_params: args.len(),
            constructors,
        })
    }

    /// A recursive field seen from `local_fields` fields deep, with `added`
    /// binders inserted after the parameters: its binder domains, the
    /// occurrence's indices and the field applied to its binders.
    fn field_view(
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
        let value = self.intern(Node::Bvar(extra + binders - 1));
        let args = self.variables(binders, 0, binders);
        let value = self.apply(value, args);
        Ok((domains, indices, value))
    }

    fn mentions_any(&mut self, term: ExprId, names: &[Name]) -> Result<bool> {
        for name in names {
            if self.mentions(term, name)? {
                return Ok(true);
            }
        }
        Ok(false)
    }
}
