use std::sync::Arc;
use super::Kernel;
use crate::{
    arena::{
        expr::{ExprId, Node},
        level::{Levels, Univ},
        name::Name,
    },
    error::{Error, Result},
};

const QUOT: &str = "s4:Quot";
const MK: &str = "s4:Quots2:mk";
const LIFT: &str = "s4:Quots4:lift";
const IND: &str = "s4:Quots3:ind";
const EQ: &str = "s2:Eq";
const EQ_REC: &str = "s2:Eqs3:rec";

impl Kernel {
    fn var(&mut self, index: usize) -> ExprId {
        self.intern(Node::Bvar(index))
    }

    fn arrow(&mut self, domain: ExprId, body: ExprId) -> ExprId {
        self.intern(Node::Pi(domain, body))
    }

    fn apply_vars(&mut self, head: ExprId, indices: &[usize]) -> ExprId {
        let args = indices.iter().map(|&i| self.var(i)).collect::<Vec<_>>();
        self.apply(head, args)
    }

    fn check_quotient_equality(&mut self) -> Result<()> {
        let Some(eq) = self.raw_constant(&Name::new(EQ)) else {
            return Err(Error::new("quotient requires the canonical Eq inductive".into()));
        };
        if eq.params.len() != 1 {
            return Err(Error::new("invalid Eq universe parameters for quotient".into()));
        }
        let u = Univ::param(eq.params[0]);
        let eq_ty = eq.ty;
        let Some(rec) = self.recursors.get(&Name::new(EQ_REC)) else {
            return Err(Error::new("quotient requires a checked Eq inductive".into()));
        };
        let [(ctor, _, 0)] = rec.rules.as_slice() else {
            return Err(Error::new("invalid Eq constructor for quotient".into()));
        };
        let ctor_ty = self.raw_constant(ctor).expect("constant not found in environment").ty;
        let sort = self.intern(Node::Sort(u));
        let prop = self.intern(Node::Sort(Univ::ZERO));
        let a0 = self.var(0);
        let a1 = self.var(1);
        let eq_expected = self.bind(&[sort, a0, a1], prop, false);
        let eq_term = self.intern(Node::Const(
            Name::new(EQ),
            Levels::from_univs(&[u]),
        ));
        let refl = self.apply_vars(eq_term, &[1, 0, 0]);
        let ctor_expected = self.bind(&[sort, a0], refl, false);
        if !self.arena.expr_eq(eq_ty, eq_expected) || !self.arena.expr_eq(ctor_ty, ctor_expected) {
            return Err(Error::new("invalid Eq signature for quotient".into()));
        }
        Ok(())
    }

    pub(crate) fn add_quotient(
        &mut self,
        kind: &str,
        name: Name,
        params: impl Into<crate::arena::name::Params>,
        ty: ExprId,
    ) -> Result<()> {
        #[cfg(feature = "attribution")]
        let span = crate::attribution::begin(self.line, name.as_str(), "quotient", "quotient", self);
        let result = self.add_quotient_inner(kind, name, params.into(), ty);
        #[cfg(feature = "attribution")]
        if let Some(span) = span {
            span.finish(if result.is_ok() { "ok" } else { "error" }, self.checkpoint(), || self.profile_tables());
        }
        result
    }

    fn add_quotient_inner(
        &mut self, kind: &str, name: Name, params: crate::arena::name::Params, ty: ExprId,
    ) -> Result<()> {
        let (expected_name, arity) = match kind {
            "type" => (QUOT, 1),
            "ctor" => (MK, 1),
            "lift" => (LIFT, 2),
            "ind" => (IND, 1),
            _ => return Err(Error::new("invalid quotient declaration kind".into())),
        };
        if name.as_str() != expected_name || params.len() != arity {
            return Err(Error::new(
                "invalid quotient declaration name or universe arity".into(),
            ));
        }
        if kind == "type" {
            self.check_quotient_equality()?;
        } else if !self.quotients.contains(&Name::new(QUOT))
            || (kind != "ctor" && !self.quotients.contains(&Name::new(MK)))
        {
            return Err(Error::new("quotient declarations are out of order".into()));
        }
        let u = Univ::param(params[0]);
        let sort = self.intern(Node::Sort(u));
        let prop = self.intern(Node::Sort(Univ::ZERO));
        let alpha0 = self.var(0);
        let alpha1 = self.var(1);
        let relation = self.bind(&[alpha0, alpha1], prop, false);
        let quot = self.intern(Node::Const(
            Name::new(QUOT),
            Levels::from_univs(&[u]),
        ));
        let expected = match kind {
            "type" => {
                let result_sort = if self.format_v32 {
                    self.intern(Node::Sort(Univ::max(Univ::ONE, u)))
                } else {
                    sort
                };
                self.bind(&[sort, relation], result_sort, false)
            }
            "ctor" => {
                let result = self.apply_vars(quot, &[2, 1]);
                self.bind(&[sort, relation, alpha1], result, false)
            }
            "lift" => {
                let v = Univ::param(params[1]);
                let beta = self.intern(Node::Sort(v));
                let alpha2 = self.var(2);
                let function = self.arrow(alpha2, alpha1);
                let alpha3 = self.var(3);
                let alpha4 = self.var(4);
                let relation_ab = self.apply_vars(alpha4, &[1, 0]);
                let f_a = self.apply_vars(alpha3, &[2]);
                let f_b = self.apply_vars(alpha3, &[1]);
                let beta4 = self.var(4);
                let eq = self.intern(Node::Const(
                    Name::new(EQ),
                    Levels::from_univs(&[v]),
                ));
                let equal = self.apply(eq, [beta4, f_a, f_b]);
                let respects = self.bind(&[alpha3, alpha4, relation_ab], equal, false);
                let source = self.apply_vars(quot, &[4, 3]);
                let result = self.var(3);
                self.bind(
                    &[sort, relation, beta, function, respects, source],
                    result,
                    false,
                )
            }
            _ => {
                let source = self.apply_vars(quot, &[1, 0]);
                let motive = self.arrow(source, prop);
                let mk = self.intern(Node::Const(
                    Name::new(MK),
                    Levels::from_univs(&[u]),
                ));
                let representative = self.apply_vars(mk, &[3, 2, 0]);
                let method_result = self.apply(alpha1, [representative]);
                let alpha2 = self.var(2);
                let method = self.arrow(alpha2, method_result);
                let major = self.apply_vars(quot, &[3, 2]);
                let result = self.apply_vars(alpha2, &[0]);
                self.bind(&[sort, relation, motive, method, major], result, false)
            }
        };
        if !self.arena.expr_eq(ty, expected) {
            return Err(Error::new(format!("invalid quotient {kind} signature")));
        }
        self.add_lowered(name, params, ty, None, false, false)?;
        Arc::make_mut(&mut self.quotients).insert(name);
        self.sync_fast_const(name);
        Ok(())
    }

    pub(super) fn reduce_quotient(
        &mut self,
        head: &Name,
        args: &[ExprId],
        depth: usize,
        delta: bool,
    ) -> Result<Option<ExprId>> {
        if !self.quotients.contains(head) {
            return Ok(None);
        }
        // `args` lists the arguments last first; any beyond the eliminator's
        // own are applied to the result.
        let arity = match head.as_str() {
            LIFT => 6,
            IND => 5,
            _ => return Ok(None),
        };
        if args.len() < arity {
            return Ok(None);
        }
        let (extra, own) = args.split_at(args.len() - arity);
        let function = if arity == 6 { own[2] } else { own[1] };
        let major = if delta {
            self.whnf(own[0], depth + 1)?
        } else {
            self.cheap_whnf(own[0], depth + 1)?
        };
        let (ctor, fields) = self.spine(major, depth + 1)?;
        if let Node::Const(name, _) = self.arena.get(ctor)
            && name.as_str() == MK
            && fields.len() == 3
        {
            crate::diag::count(crate::diag::Counter::Quot);
            let value = self.intern(Node::App(function, fields[0]));
            return Ok(Some(self.apply(value, extra.iter().rev().copied())));
        }
        Ok(None)
    }
}
