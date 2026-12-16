use super::Kernel;
use crate::{
    arena::{
        expr::{ExprId, Node},
        name::Name,
    },
    error::Result,
};

/// Fuel for reducing a major premise during core reduction.
const CORE_MAJOR_FUEL: usize = 4096;

#[derive(Clone)]
pub(super) struct Recursor {
    pub structure: Option<Name>,
    /// For a structure whose sort may be `Prop`, that sort; eta expansion of
    /// the major premise applies only where it is not instantiated to `Prop`.
    pub structure_sort: Option<crate::arena::level::Univ>,
    /// For an auxiliary recursor of a nested block whose major premise is
    /// a structure (the container, e.g. `Prod`), whether that structure is
    /// a proposition is decided from the major premise's type, as Lean's
    /// `to_cnstr_when_structure` does.
    pub major_sort_check: bool,
    pub rules: Vec<(Name, ExprId, usize)>,
    pub params: Vec<Name>,
    pub num_params: usize,
    pub constructor_params: usize,
    pub num_motives: usize,
    pub num_minors: usize,
    pub num_indices: usize,
    /// True if any constructor has recursive arguments (e.g. `Nat`, `List`).
    pub is_recursive: bool,
    pub k_indices: Option<Vec<ExprId>>,
}

impl Kernel {
    pub(super) fn spine(
        &mut self,
        mut head: ExprId,
        depth: usize,
    ) -> Result<(ExprId, Vec<ExprId>)> {
        let mut args = Vec::with_capacity(self.arena.application_shape(head).1);
        while let Node::App(fun, arg) = *self.arena.get(head) {
            self.tick(depth)?;
            args.push(arg);
            head = fun;
        }
        Ok((head, args))
    }

    /// Whether a structure recursor may eta-expand its major premise at the
    /// given universe levels: not when the structure lands in `Prop`.
    fn structure_eta_allowed(
        &mut self,
        name: &Name,
        levels: &[crate::arena::level::Univ],
        major: ExprId,
        depth: usize,
    ) -> Result<bool> {
        let rec = &self.recursors[name];
        if rec.major_sort_check {
            let Some(structure) = rec.structure else {
                return Ok(false);
            };
            if self.arena.highest_bvar(major).is_some() {
                return Ok(false);
            }
            let ty = self.infer_type(major, &mut Vec::new(), depth + 1)?;
            let ty = self.whnf(ty, depth + 1)?;
            let (head, _) = self.arena.application_shape(ty);
            if !matches!(self.arena.get(head), Node::Const(name, _) if *name == structure) {
                return Ok(false);
            }
            let sort = self.sort_of_type(ty, &mut Vec::new(), depth + 1)?;
            return Ok(!self.level_eq(sort, crate::arena::level::Univ::ZERO)?);
        }
        let Some(sort) = rec.structure_sort else {
            return Ok(true);
        };
        let params = rec.params.clone();
        let sort = sort.substitute(&|param| {
            params
                .iter()
                .position(|&p| p == param)
                .map_or_else(|| crate::arena::level::Univ::param(param), |i| levels[i])
        });
        Ok(!self.level_eq(sort, crate::arena::level::Univ::ZERO)?)
    }

    pub(super) fn reduce_recursor(
        &mut self,
        id: ExprId,
        depth: usize,
        delta: bool,
        core: bool,
    ) -> Result<Option<ExprId>> {
        let _frame = crate::diag::enter(crate::diag::Phase::Recursor, id.raw(), 0);
        if self.recursors.is_empty() && self.quotients.is_empty() {
            return Ok(None);
        }
        let (head, arity) = self.arena.application_shape(id);
        let Node::Const(name, levels) = self.arena.get(head).clone() else {
            return Ok(None);
        };
        let Some(rec) = self.recursors.get(&name) else {
            if self.quotients.contains(&name)
                && ((name.as_str() == "s4:Quots4:lift" && arity >= 6)
                    || (name.as_str() == "s4:Quots3:ind" && arity >= 5))
            {
                let (_, args) = self.spine(id, depth)?;
                return self.reduce_quotient(&name, &args, depth, delta || core);
            }
            return Ok(None);
        };
        let count = rec.num_motives + rec.num_minors;
        let num_params = rec.num_params;
        let num_indices = rec.num_indices;
        let expected = num_params + num_indices + count + 1;
        if arity < expected || rec.rules.is_empty() {
            return Ok(None);
        }
        let (_, all_args) = self.spine(id, depth)?;
        let (extra, args) = all_args.split_at(arity - expected);
        // In core reduction, as in Lean's `whnf_core`, the major premise is
        // reduced further than the application itself, but only as far as a
        // small budget allows: revealing `n + 1` as `Nat.succ n` is cheap,
        // evaluating a large closed value is not.
        // A structure major premise that is not a constructor application
        // up to core reduction is eta-expanded rather than reduced: its weak
        // head normal form need not exist (a proof built from Coquand's
        // paradox), while the projections are reduced only when needed. See
        // leanprover/lean4#15351.
        let rec = &self.recursors[&name];
        let eta_first = match (rec.structure, &rec.rules[..]) {
            (Some(structure), &[(ctor, rule, arity)]) if delta && rec.k_indices.is_none() => {
                Some((structure, ctor, rule, arity))
            }
            _ => None,
        };
        if let Some((structure, ctor_name, rule, arity)) = eta_first {
            let cheap = self.cheap_whnf(args[0], depth + 1)?;
            let (ctor, _) = self.arena.application_shape(cheap);
            let literal = matches!(self.arena.get(cheap), Node::String(_) | Node::Nat(_));
            let is_ctor = matches!(self.arena.get(ctor), Node::Const(c, _) if *c == ctor_name);
            if !literal && !is_ctor && self.structure_eta_allowed(&name, &levels, cheap, depth)? {
                let fields: Vec<ExprId> = (0..arity)
                    .rev()
                    .map(|index| self.intern(Node::Proj(structure, index as u32, cheap)))
                    .collect();
                return self.apply_recursor_rule(&name, &levels, rule, args, num_indices, &fields, extra, depth);
            }
        }
        let major = if delta {
            self.whnf_theorems(args[0], depth + 1)?
        } else if core {
            match self.bounded_whnf(args[0], depth + 1, CORE_MAJOR_FUEL)? {
                Some(major) => major,
                None => self.cheap_whnf(args[0], depth + 1)?,
            }
        } else {
            self.cheap_whnf(args[0], depth + 1)?
        };
        let major = if name.as_str() == super::literal::NAT_REC {
            self.nat_constructor(major)
        } else {
            self.expand_string_literal(major, delta, depth + 1)?
        };
        let (ctor, fields) = self.spine(major, depth)?;
        let rec = &self.recursors[&name];
        let direct = match self.arena.get(ctor) {
            Node::Const(ctor, _) => rec
                .rules
                .iter()
                .find(|(n, _, arity)| n == ctor && *arity + rec.constructor_params == fields.len())
                .map(|(_, rule, arity)| (*rule, *arity)),
            _ => None,
        };
        let (rule, fields) = if let Some((rule, arity)) = direct {
            (rule, fields.into_iter().take(arity).collect::<Vec<_>>())
        } else if delta
            && !self.erase_decidable
            && let Some(indices) = rec.k_indices.clone()
        {
            let rule = rec.rules[0].1;
            let params = rec.params.clone();
            let arguments = args
                .iter()
                .rev()
                .take(num_params)
                .copied()
                .collect::<Vec<_>>();
            for (index, actual) in indices
                .into_iter()
                .zip(args[1..1 + num_indices].iter().rev())
            {
                let body = self.instantiate_levels(index, &params, &levels, depth + 1)?;
                let zero = self.intern(Node::Sort(crate::arena::level::Univ::ZERO));
                let mut open = body;
                for _ in 0..num_params {
                    open = self.intern(Node::Lam(zero, open));
                }
                let body = self.apply_lambdas(open, &arguments, depth + 1)?;
                // The major premise must have the constructor's type: its
                // indices must be definitionally equal to the expected ones.
                let expected = self.whnf(body, depth + 1)?;
                let actual = self.whnf(*actual, depth + 1)?;
                if !self.arena.expr_eq(expected, actual)
                    && (self.arena.highest_bvar(expected).is_some()
                        || self.arena.highest_bvar(actual).is_some()
                        || !self.defeq(expected, actual, &mut Vec::new(), depth + 1, true)?)
                {
                    return Ok(None);
                }
            }
            (rule, Vec::new())
        } else if delta
            && let Some(structure) = self.recursors[&name].structure
            && self.structure_eta_allowed(&name, &levels, major, depth)?
        {
            let (_, rule, arity) = self.recursors[&name].rules[0];
            let fields = (0..arity)
                .rev()
                .map(|index| self.intern(Node::Proj(structure, index as u32, major)))
                .collect();
            (rule, fields)
        } else {
            return Ok(None);
        };
        self.apply_recursor_rule(&name, &levels, rule, args, num_indices, &fields, extra, depth)
    }

    /// The recursor's rule applied to its parameters, motives and minor
    /// premises, the constructor's fields and the arguments past the major.
    #[allow(clippy::too_many_arguments)]
    fn apply_recursor_rule(
        &mut self,
        name: &Name,
        levels: &crate::arena::level::Levels,
        rule: ExprId,
        args: &[ExprId],
        num_indices: usize,
        fields: &[ExprId],
        extra: &[ExprId],
        depth: usize,
    ) -> Result<Option<ExprId>> {
        let params = self.recursors[name].params.clone();
        let rule = self.instantiate_levels(rule, &params, levels, depth + 1)?;
        let arguments = args[num_indices + 1..]
            .iter()
            .rev()
            .chain(fields.iter().rev())
            .copied()
            .collect::<Vec<_>>();
        let value = self.apply_lambdas(rule, &arguments, depth + 1)?;
        crate::diag::count(crate::diag::Counter::Iota);
        Ok(Some(self.apply(value, extra.iter().rev().copied())))
    }
}
