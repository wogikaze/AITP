use super::Kernel;
use crate::{
    arena::{
        expr::{ExprId, Node},
        level::Univ,
        name::Name,
    },
    error::{Error, Result},
};

#[derive(Clone)]
pub(super) struct Structure {
    pub ctor: Name,
    pub num_params: usize,
    pub fields: usize,
    /// Structure eta applies only to non-recursive structures (Lean's
    /// `is_structure_like`); projections are allowed on recursive ones.
    pub eta: bool,
}

impl Kernel {
    pub(super) fn infer_projection(
        &mut self,
        name: &Name,
        index: usize,
        value: ExprId,
        ctx: &mut Vec<ExprId>,
        depth: usize,
    ) -> Result<ExprId> {
        let structure = self
            .structures
            .get(name)
            .cloned()
            .ok_or_else(|| Error::new("invalid projection structure".into()))?;
        if index >= structure.fields {
            return Err(Error::new("projection field index out of range".into()));
        }
        let ty = self.infer(value, ctx, depth + 1)?;
        let ty = self.whnf(ty, depth + 1)?;
        let (head, args) = self.spine(ty, depth + 1)?;
        let Node::Const(type_name, levels) = self.arena.get(head) else {
            return Err(Error::new("projection source is not a structure".into()));
        };
        if &type_name != name || args.len() != structure.num_params {
            return Err(Error::new("projection source type mismatch".into()));
        }
        let ctor = self.raw_constant(&structure.ctor).expect("constant not found in environment");
        let (ctor_ty, params) = (ctor.ty, ctor.params.clone());
        let mut field_type = self.instantiate_levels(ctor_ty, &params, &levels, depth + 1)?;
        for arg in args.into_iter().rev() {
            field_type = self.instantiate_projection_telescope(field_type, arg, depth + 1)?;
        }
        let is_prop = if self.format_v32 {
            false
        } else {
            let source_sort = self.sort_of(ty, ctx, depth + 1)?;
            self.level_eq(source_sort, Univ::ZERO)?
        };
        for previous in 0..index {
            field_type = self.whnf(field_type, depth + 1)?;
            let Node::Pi(domain, body) = self.arena.get(field_type) else {
                return Err(Error::new("invalid projection field telescope".into()));
            };
            if is_prop && self.uses_binder(body, depth + 1)? {
                let domain_sort = self.sort_of(domain, ctx, depth + 1)?;
                if !self.level_eq(domain_sort, Univ::ZERO)? {
                    return Err(Error::new(
                        "dependent projection through a data field of Prop".into(),
                    ));
                }
            }
            let projection = self.intern(Node::Proj(*name, previous as u32, value));
            field_type = self.instantiate(body, projection, depth + 1)?;
        }
        field_type = self.whnf(field_type, depth + 1)?;
        let Node::Pi(field, _) = self.arena.get(field_type) else {
            return Err(Error::new("invalid projection field telescope".into()));
        };
        if is_prop {
            let field_sort = self.sort_of(field, ctx, depth + 1)?;
            if !self.level_eq(field_sort, Univ::ZERO)? {
                return Err(Error::new("projection from Prop into data".into()));
            }
        }
        Ok(field)
    }

    fn instantiate_projection_telescope(
        &mut self,
        ty: ExprId,
        arg: ExprId,
        depth: usize,
    ) -> Result<ExprId> {
        let Node::Pi(_, body) = self.arena.get(ty) else {
            return Err(Error::new("invalid projection telescope".into()));
        };
        self.instantiate(body, arg, depth + 1)
    }

    pub(super) fn reduce_projection(
        &mut self,
        name: &Name,
        index: usize,
        value: ExprId,
        depth: usize,
    ) -> Result<Option<ExprId>> {
        if self.format_v32 {
            match self.arena.get(value) {
                Node::String(s) => {
                    if name.as_str() == super::literal::STRING
                        && index == 0
                        && self
                            .visible_constant(&Name::new(super::literal::BYTE_ARRAY))
                            .is_some()
                    {
                        let lit = crate::arena::lit::ByteArrayLit::new(s.as_str().as_bytes());
                        return Ok(Some(self.intern(Node::ByteArray(lit))));
                    }
                    return Ok(None);
                }
                Node::ByteArray(ba) => {
                    if name.as_str() == super::literal::BYTE_ARRAY && index == 0 {
                        return Ok(Some(self.byte_array_data(ba.as_bytes())?));
                    }
                    return Ok(None);
                }
                _ => {}
            }
        }
        let (head, args) = self.spine(value, depth + 1)?;
        let Some(structure) = self.structures.get(name) else {
            return Ok(None);
        };
        let Node::Const(ctor, _) = &self.arena.get(head) else {
            return Ok(None);
        };
        if *ctor != structure.ctor
            || index >= structure.fields
            || args.len() != structure.fields + structure.num_params
        {
            return Ok(None);
        }
        Ok(Some(args[structure.fields - 1 - index]))
    }

    pub(super) fn structure_eta(
        &mut self,
        a: ExprId,
        b: ExprId,
        ty: ExprId,
        ctx: &mut Vec<ExprId>,
        depth: usize,
    ) -> Result<bool> {
        let ty = self.whnf(ty, depth + 1)?;
        let (head, _) = self.spine(ty, depth + 1)?;
        let Node::Const(name, _) = self.arena.get(head) else {
            return Ok(false);
        };
        let Some(structure) = self.structures.get(&name).cloned().filter(|s| s.eta) else {
            return Ok(false);
        };
        let sort = self.sort_of_type(ty, ctx, depth + 1)?;
        if self.level_eq(sort, Univ::ZERO)? {
            return Ok(false);
        }
        let b_ty = self.infer_type(b, ctx, depth + 1)?;
        if !self.defeq(ty, b_ty, ctx, depth + 1, true)? {
            return Ok(false);
        }
        if structure.fields == 0 {
            // Unit-like: every value is the constructor.
            return Ok(true);
        }
        // As in Lean, eta applies against a constructor application: compare
        // `a.i` with the constructor's fields. Comparing two neutral values
        // field by field would loop through projection congruence.
        let fields_of = |kernel: &mut Self, term: ExprId| -> Result<Option<Vec<ExprId>>> {
            let (head, args) = kernel.spine(term, depth + 1)?;
            Ok(match &kernel.arena.get(head) {
                Node::Const(ctor, _)
                    if *ctor == structure.ctor
                        && args.len() == structure.num_params + structure.fields =>
                {
                    // `spine` lists arguments last first.
                    Some(args[..structure.fields].iter().rev().copied().collect())
                }
                _ => None,
            })
        };
        let (value, fields) = if let Some(fields) = fields_of(self, b)? {
            (a, fields)
        } else if let Some(fields) = fields_of(self, a)? {
            (b, fields)
        } else {
            return Ok(false);
        };
        for (i, field) in fields.into_iter().enumerate() {
            let projection = self.intern(Node::Proj(name, i as u32, value));
            if !self.defeq(projection, field, ctx, depth + 1, true)? {
                return Ok(false);
            }
        }
        crate::diag::count(crate::diag::Counter::StructEta);
        Ok(true)
    }
}
