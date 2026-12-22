use super::Kernel;
use crate::{
    arena::{
        expr::{ExprId, Node},
        level::{Levels, Univ},
        name::Name,
    },
    error::{Error, Result},
};
use super::natural::{MAX_BITS, NatOp, NatResult, arithmetic};
use num_bigint::BigUint;

pub(super) const NAT: &str = "s3:Nat";
pub(super) const NAT_ZERO: &str = "s3:Nats4:zero";
pub(super) const NAT_SUCC: &str = "s3:Nats4:succ";
pub(super) const NAT_REC: &str = "s3:Nats3:rec";
pub(super) const STRING: &str = "s6:String";
pub(super) const BYTE_ARRAY: &str = "s9:ByteArray";
pub(super) const BYTE_ARRAY_SIZE: &str = "s9:ByteArrays4:size";
pub(super) const BYTE_ARRAY_GET_AS_NAT: &str = "s9:ByteArrays9:getAsNat!";
pub(super) const UINT8_OF_NAT: &str = "s5:UInt8s5:ofNat";

pub(super) const VERIFIED_BYTE_ARRAY_SIZE: u32 = 1u32 << 16;
pub(super) const VERIFIED_BYTE_ARRAY_GET_AS_NAT: u32 = 1u32 << 17;
pub(super) const VERIFIED_UINT8_OF_NAT: u32 = 1u32 << 18;

impl Kernel {
    pub(crate) fn lower_nat_literal(&mut self, decimal: &str) -> Result<ExprId> {
        let bytes = decimal.as_bytes();
        if bytes.is_empty()
            || bytes[0] == b'_'
            || bytes[bytes.len() - 1] == b'_'
            || bytes
                .iter()
                .any(|&b| !(b.is_ascii_digit() || b == b'_'))
            || !bytes.iter().any(u8::is_ascii_digit)
        {
            return Err(Error::new("invalid natural literal".into()));
        }
        let underscore = bytes.contains(&b'_');
        if !underscore && bytes.len() <= 18 {
            let mut value = 0u64;
            for &b in bytes {
                value = value * 10 + u64::from(b - b'0');
            }
            return Ok(self.intern(Node::Nat(crate::arena::lit::NatLit::from_u64(value))));
        }
        let digits: Vec<u8> = bytes.iter().copied().filter(|&b| b != b'_').collect();
        let value = BigUint::parse_bytes(&digits, 10)
            .ok_or_else(|| Error::new("invalid natural literal".into()))?;
        self.nat(value)
    }

    pub(crate) fn nat_lit_from_le_bytes(bytes: &[u8]) -> Result<crate::arena::lit::NatLit> {
        if bytes.len() <= 8 {
            let mut buf = [0u8; 8];
            buf[..bytes.len()].copy_from_slice(bytes);
            let value = u64::from_le_bytes(buf);
            return Ok(crate::arena::lit::NatLit::from_u64(value));
        }
        let value = BigUint::from_bytes_le(bytes);
        if value.bits() > MAX_BITS {
            return Err(Error::new("natural numeral exceeds Lean's size limit".into()));
        }
        Ok(crate::arena::lit::NatLit::from_big(value))
    }

    pub(crate) fn lower_nat_le_bytes(&mut self, bytes: &[u8]) -> Result<ExprId> {
        let lit = Self::nat_lit_from_le_bytes(bytes)?;
        Ok(self.intern(Node::Nat(lit)))
    }

    fn nat(&mut self, value: BigUint) -> Result<ExprId> {
        if value.bits() > MAX_BITS {
            return Err(Error::new("natural numeral exceeds Lean's size limit".into()));
        }
        Ok(self.intern(Node::Nat(crate::arena::lit::NatLit::from_big(value))))
    }

    pub(super) fn has_nat(&self) -> bool {
        self.canonical_nat
    }

    pub(super) fn refresh_nat(&mut self) {
        let was = self.canonical_nat;
        self.canonical_nat = self.check_nat_signature();
        if !was && self.canonical_nat {
            let names: Vec<Name> = self.env.keys().collect();
            for name in names {
                self.sync_fast_const(name);
            }
        }
    }

    fn check_nat_signature(&self) -> bool {
        let Some(inductive) = self.env.get(&Name::new(NAT)) else {
            return false;
        };
        inductive.params.is_empty()
            && matches!(self.arena.get(inductive.ty), Node::Sort(u) if u == Univ::ONE)
            && self.recursors.get(&Name::new(NAT_REC)).is_some_and(|rec| {
                rec.num_params == 0 && rec.num_indices == 0
                    && matches!(rec.rules.as_slice(), [(z, _, 0), (s, _, 1)] if z.as_str() == NAT_ZERO && s.as_str() == NAT_SUCC)
            })
    }

    // A literal introduces an inhabitant even when no constructor is
    // mentioned in the term. Check the representation before assigning its type.
    pub(super) fn has_string(&mut self) -> bool {
        let name = Name::new(STRING);
        let Some(info) = self.structures.get(&name) else {
            return false;
        };
        if info.num_params != 0 || !self.visible_constant(&name).is_some_and(|decl| {
            decl.params.is_empty() && matches!(self.arena.get(decl.ty), Node::Sort(Univ::ONE))
        }) {
            return false;
        }
        let ctor_name = info.ctor;
        ctor_name.as_str() == "s6:Strings11:ofByteArray"
            && info.fields == 2
            && self.ensure_proof_fields(ctor_name) == Some(&[false, true][..])
            && self.visible_constant(&ctor_name).is_some_and(|ctor| {
                matches!(self.arena.get(ctor.ty), Node::Pi(dom, _)
                    if matches!(self.arena.get(dom), Node::Const(n, ls)
                        if n.as_str() == BYTE_ARRAY && ls.is_empty()))
            })
    }

    pub(super) fn literal_type(&mut self, name: &str) -> Result<ExprId> {
        if (name == NAT && (!self.has_nat() || self.visible_constant(&Name::new(NAT)).is_none()))
            || (name == STRING && !self.has_string())
            || (name == BYTE_ARRAY && self.visible_constant(&Name::new(BYTE_ARRAY)).is_none())
        {
            return Err(Error::new(format!("missing canonical literal type {name}")));
        }
        Ok(self.intern(Node::Const(
            Name::new(name),
            crate::arena::level::Levels::empty(),
        )))
    }

    pub(super) fn nat_constructor(&mut self, term: ExprId) -> ExprId {
        let Node::Nat(value) = self.arena.get(term) else {
            return term;
        };
        if value.is_zero() {
            self.intern(Node::Const(
                Name::new(NAT_ZERO),
                crate::arena::level::Levels::empty(),
            ))
        } else {
            let pred = self.intern(Node::Nat(value.pred()));
            let succ = self.intern(Node::Const(
                Name::new(NAT_SUCC),
                crate::arena::level::Levels::empty(),
            ));
            self.intern(Node::App(succ, pred))
        }
    }

    pub(super) fn string_constructor(&mut self, value: &str) -> Result<ExprId> {
        let of_list = self.intern(Node::Const(
            Name::new("s6:Strings6:ofList"),
            crate::arena::level::Levels::empty(),
        ));
        let char_ty = self.intern(Node::Const(
            Name::new("s4:Char"),
            crate::arena::level::Levels::empty(),
        ));
        let of_nat = self.intern(Node::Const(
            Name::new("s4:Chars5:ofNat"),
            crate::arena::level::Levels::empty(),
        ));
        let nil = self.intern(Node::Const(
            Name::new("s4:Lists3:nil"),
            Levels::from_univs(&[Univ::ZERO]),
        ));
        let cons = self.intern(Node::Const(
            Name::new("s4:Lists4:cons"),
            Levels::from_univs(&[Univ::ZERO]),
        ));
        let mut chars = self.apply(nil, [char_ty]);
        for ch in value.chars().rev() {
            let code = self.nat(u32::from(ch).into())?;
            let ch = self.apply(of_nat, [code]);
            chars = self.apply(cons, [char_ty, ch, chars]);
        }
        Ok(self.apply(of_list, [chars]))
    }

    pub(super) fn byte_array_data(&mut self, bytes: &[u8]) -> Result<ExprId> {
        let uint8_ty = self.intern(Node::Const(
            Name::new("s5:UInt8"),
            crate::arena::level::Levels::empty(),
        ));
        let of_nat = self.intern(Node::Const(
            Name::new("s5:UInt8s5:ofNat"),
            crate::arena::level::Levels::empty(),
        ));
        let u0 = Levels::from_univs(&[Univ::ZERO]);
        let array_mk = self.intern(Node::Const(Name::new("s5:Arrays2:mk"), u0));
        let nil = self.intern(Node::Const(Name::new("s4:Lists3:nil"), u0));
        let cons = self.intern(Node::Const(Name::new("s4:Lists4:cons"), u0));
        let mut list = self.apply(nil, [uint8_ty]);
        for &b in bytes.iter().rev() {
            let code = self.intern(Node::Nat(crate::arena::lit::NatLit::from_u64(u64::from(b))));
            let elem = self.apply(of_nat, [code]);
            list = self.apply(cons, [uint8_ty, elem, list]);
        }
        Ok(self.apply(array_mk, [uint8_ty, list]))
    }

    pub(super) fn is_native_application(&self, expr: ExprId) -> bool {
        let Node::App(fun, _) = self.arena.get(expr) else {
            return false;
        };
        let head = match self.arena.get(fun) {
            Node::App(head, _) => head,
            _ => fun,
        };
        matches!(&self.arena.get(head), Node::Const(name, _)
            if name.as_str().strip_prefix("s3:Nat").is_some_and(|field| NatOp::from_field(field).is_some())
                || name.as_str() == BYTE_ARRAY_SIZE
                || name.as_str() == BYTE_ARRAY_GET_AS_NAT)
    }

    // Reduce on an open left operand before evaluating a potentially expensive value.
    // The result is usable only if ordinary kernel reduction exposes the complete offset.
    fn reduce_small_right_operand(
        &mut self,
        head: ExprId,
        left: ExprId,
        right: ExprId,
        depth: usize,
    ) -> Result<Option<ExprId>> {
        let right = self.whnf(right, depth + 1)?;
        if !matches!(&self.arena.get(right), Node::Nat(n) if n.bits() <= 8) {
            return Ok(None);
        }
        let ty = self.literal_type(NAT)?;
        let local = self.open_local(ty, None);
        let mut term = self.apply(head, [local, right]);
        let mut offset = 0;
        let result = loop {
            term = self.whnf(term, depth + 1)?;
            if term == local {
                break left;
            }
            if matches!(&self.arena.get(term), Node::Nat(_)) {
                break term;
            }
            let Node::App(head, pred) = self.arena.get(term) else {
                return Ok(None);
            };
            if !matches!(&self.arena.get(head), Node::Const(name, levels) if name.as_str() == NAT_SUCC && levels.is_empty())
            {
                return Ok(None);
            }
            offset += 1;
            term = pred;
        };
        let succ = self.intern(Node::Const(
            Name::new(NAT_SUCC),
            crate::arena::level::Levels::empty(),
        ));
        let mut term = result;
        for _ in 0..offset {
            term = self.intern(Node::App(succ, term));
        }
        Ok(Some(term))
    }

    /// Whether every local in `term` is bound by `let` to a value whose
    /// locals are, transitively.
    fn locals_let_bound(&mut self, term: ExprId) -> bool {
        if self.arena.highest_local(term).is_none() {
            return true;
        }
        if let Some(&known) = self.let_bound_cache.get(&term) {
            return known;
        }
        let result = match self.arena.get(term) {
            Node::Local(index) => match self.locals[index].1 {
                Some(value) => {
                    self.arena.highest_bvar(value).is_none() && self.locals_let_bound(value)
                }
                None => false,
            },
            Node::App(a, b) | Node::Lam(a, b) | Node::Pi(a, b) => {
                self.locals_let_bound(a) && self.locals_let_bound(b)
            }
            Node::Let(a, b, c) => {
                self.locals_let_bound(a) && self.locals_let_bound(b) && self.locals_let_bound(c)
            }
            Node::Proj(_, _, value) => self.locals_let_bound(value),
            _ => true,
        };
        self.let_bound_cache.insert(term, result);
        result
    }

    fn literal_operand(&mut self, mut term: ExprId, open: bool, depth: usize) -> Result<ExprId> {
        let mut offset = 0usize;
        let original = term;
        if matches!(&self.arena.get(term), Node::Nat(_)) {
            return Ok(term);
        }
        loop {
            self.tick(depth)?;
            if open {
                for _ in 0..32 {
                    term = self.cheap_whnf(term, depth)?;
                    if matches!(&self.arena.get(term), Node::Nat(_)) {
                        break;
                    }
                    let Some(unfolded) = self.unfold_head(term, depth)? else {
                        break;
                    };
                    term = unfolded;
                }
            } else {
                term = self.whnf(term, depth)?;
            }
            if let Node::Nat(n) = self.arena.get(term) {
                return if offset == 0 {
                    Ok(term)
                } else if let Some(v) = n.to_u64()
                    && let Some(sum) = v.checked_add(offset as u64)
                {
                    Ok(self.intern(Node::Nat(crate::arena::lit::NatLit::from_u64(sum))))
                } else {
                    self.nat(n.to_biguint() + offset)
                };
            }
            let Node::App(fun, arg) = self.arena.get(term) else {
                return Ok(original);
            };
            if !matches!(&self.arena.get(fun), Node::Const(name, levels) if name.as_str() == NAT_SUCC && levels.is_empty())
            {
                return Ok(original);
            }
            offset += 1;
            term = arg;
        }
    }

    pub(super) fn successor_tail(
        &mut self,
        mut term: ExprId,
        depth: usize,
    ) -> Result<(usize, ExprId)> {
        let mut offset = 0;
        while let Node::App(fun, arg) = self.arena.get(term)
            && matches!(&self.arena.get(fun), Node::Const(name, levels) if name.as_str() == NAT_SUCC && levels.is_empty())
        {
            self.tick(depth)?;
            offset += 1;
            term = arg;
        }
        Ok((offset, term))
    }

    pub(super) fn reduce_symbolic_nat(
        &mut self,
        term: ExprId,
        depth: usize,
    ) -> Result<Option<ExprId>> {
        let Node::App(fun, right) = self.arena.get(term) else {
            return Ok(None);
        };
        let Node::App(head, left) = self.arena.get(fun) else {
            return Ok(None);
        };
        let Node::Const(name, levels) = &self.arena.get(head) else {
            return Ok(None);
        };
        if !levels.is_empty()
            || !matches!(
                name.as_str(),
                "s3:Nats3:add" | "s3:Nats3:sub" | "s3:Nats3:mul" | "s3:Nats3:pow"
            )
            || !self.raw_constant(name).is_some_and(|decl| decl.value.is_some())
            || matches!(&self.arena.get(left), Node::Nat(_))
        {
            return Ok(None);
        }
        // A closed `0 + i` can have an OfNat wrapper on the left. Try native
        // addition before rebuilding i successors under a fresh local for
        // every index. Keep the probe small so expensive addends still get
        // the symbolic shortcut without forcing their full evaluation.
        if name.as_str() == "s3:Nats3:add" && self.closed(term) {
            let budget = self.fuel;
            self.fuel = budget.min(128);
            let probe = self.probe(depth, |kernel| kernel.reduce_native(term, depth + 1));
            self.fuel += budget - budget.min(128);
            if let Ok(Some(value)) = probe {
                return Ok(Some(value));
            }
        }
        let budget = self.fuel;
        self.fuel = budget.min(3072);
        let result = self.reduce_small_right_operand(head, left, right, depth + 1);
        self.fuel += budget - budget.min(3072);
        match result {
            Err(err)
                if err.message.contains("kernel resource limit")
                    || err.message.contains("kernel recursion limit") =>
            {
                Ok(None)
            }
            other => other,
        }
    }

    pub(super) fn reduce_native(&mut self, term: ExprId, depth: usize) -> Result<Option<ExprId>> {
        if let Some(&result) = self.native_cache.get(&term) {
            return Ok(Some(result));
        }
        let _frame = crate::diag::enter(crate::diag::Phase::Native, term.raw(), 0);
        let result = self.reduce_native_uncached(term, depth)?;
        if let Some(value) = result {
            crate::diag::count(crate::diag::Counter::Native);
            self.native_cache.insert(term, value);
        }
        Ok(result)
    }

    /// The native operation whose name and type signature match `name`,
    /// before checking whether its definition body has been verified.
    pub(super) fn native_signature_ok(&self, name: &Name) -> Option<NatOp> {
        let op = NatOp::from_field(name.as_str().strip_prefix("s3:Nat")?)?;
        let decl = self.visible_constant(name)?;
        if decl.value.is_none()
            || !decl.params.is_empty()
            || !self.has_nat()
            || self.visible_constant(&Name::new(NAT)).is_none()
            || self.unsafe_constants.contains(name)
            || self.partial_constants.contains(name)
        {
            return None;
        }
        let ty = decl.ty;
        let Node::Pi(a, tail) = self.arena.get(ty) else {
            return None;
        };
        let Node::Pi(b, tail) = self.arena.get(tail) else {
            return None;
        };
        let expected = if op.is_predicate() {
            "s4:Bool"
        } else {
            NAT
        };
        let is_const = |id, expected| matches!(&self.arena.get(id), Node::Const(name, levels) if name.as_str() == expected && levels.is_empty());
        if !is_const(a, NAT) || !is_const(b, NAT) || !is_const(tail, expected) {
            return None;
        }
        if expected == "s4:Bool"
            && !self
                .recursors
                .get(&Name::new("s4:Bools3:rec"))
                .is_some_and(|rec| {
                    let mut names = rec
                        .rules
                        .iter()
                        .map(|(name, _, count)| (name.as_str(), *count));
                    rec.num_params == 0
                        && rec.num_indices == 0
                        && names.next() == Some(("s4:Bools5:false", 0))
                        && names.next() == Some(("s4:Bools4:true", 0))
                        && names.next().is_none()
                })
        {
            return None;
        }
        Some(op)
    }

    /// The native operation implemented by a constant, provided the
    /// environment declares it with the canonical signature and its definition
    /// has been verified against Lean's standard structural equations.
    pub(super) fn native_operation(&self, name: &Name) -> Option<NatOp> {
        let op = self.native_signature_ok(name)?;
        ((self.verified_nat_ops & (1u32 << (op as u8))) != 0).then_some(op)
    }

    #[inline(always)]
    pub(super) fn has_verified_byte_array_size(&self) -> bool {
        (self.verified_nat_ops & VERIFIED_BYTE_ARRAY_SIZE) != 0
    }

    #[inline(always)]
    pub(super) fn has_verified_byte_array_get_as_nat(&self) -> bool {
        (self.verified_nat_ops & (VERIFIED_BYTE_ARRAY_GET_AS_NAT | VERIFIED_UINT8_OF_NAT))
            == (VERIFIED_BYTE_ARRAY_GET_AS_NAT | VERIFIED_UINT8_OF_NAT)
    }

    pub(super) fn byte_array_size_signature_ok(&self, name: &Name) -> bool {
        let Some(decl) = self.visible_constant(name) else {
            return false;
        };
        if decl.value.is_none()
            || !decl.params.is_empty()
            || !self.has_nat()
            || self.unsafe_constants.contains(name)
            || self.partial_constants.contains(name)
        {
            return false;
        }
        let Node::Pi(a, tail) = self.arena.get(decl.ty) else {
            return false;
        };
        let is_const = |id, expected| {
            matches!(&self.arena.get(id), Node::Const(n, ls) if n.as_str() == expected && ls.is_empty())
        };
        is_const(a, BYTE_ARRAY) && is_const(tail, NAT)
    }

    pub(super) fn byte_array_get_as_nat_signature_ok(&self, name: &Name) -> bool {
        let Some(decl) = self.visible_constant(name) else {
            return false;
        };
        if decl.value.is_none()
            || !decl.params.is_empty()
            || !self.has_nat()
            || self.unsafe_constants.contains(name)
            || self.partial_constants.contains(name)
        {
            return false;
        }
        let Node::Pi(a, tail) = self.arena.get(decl.ty) else {
            return false;
        };
        let Node::Pi(b, tail) = self.arena.get(tail) else {
            return false;
        };
        let is_const = |id, expected| {
            matches!(&self.arena.get(id), Node::Const(n, ls) if n.as_str() == expected && ls.is_empty())
        };
        is_const(a, BYTE_ARRAY) && is_const(b, NAT) && is_const(tail, NAT)
    }

    pub(super) fn uint8_of_nat_signature_ok(&self, name: &Name) -> bool {
        let Some(decl) = self.visible_constant(name) else {
            return false;
        };
        if decl.value.is_none()
            || !decl.params.is_empty()
            || !self.has_nat()
            || self.unsafe_constants.contains(name)
            || self.partial_constants.contains(name)
        {
            return false;
        }
        let Node::Pi(a, tail) = self.arena.get(decl.ty) else {
            return false;
        };
        let is_const = |id, expected| {
            matches!(&self.arena.get(id), Node::Const(n, ls) if n.as_str() == expected && ls.is_empty())
        };
        is_const(a, NAT) && is_const(tail, "s5:UInt8")
    }

    fn reduce_native_uncached(&mut self, term: ExprId, depth: usize) -> Result<Option<ExprId>> {
        let Node::App(fun, last) = self.arena.get(term) else {
            return Ok(None);
        };
        if let Node::Const(name, levels) = self.arena.get(fun)
            && levels.is_empty()
            && name.as_str() == BYTE_ARRAY_SIZE
            && self.has_nat()
            && self.has_verified_byte_array_size()
        {
            let arg = self.whnf(last, depth + 1)?;
            if let Node::ByteArray(ba) = self.arena.get(arg) {
                return Ok(Some(self.intern(Node::Nat(
                    crate::arena::lit::NatLit::from_u64(ba.as_bytes().len() as u64),
                ))));
            }
            return Ok(None);
        }
        let Node::App(head, first) = self.arena.get(fun) else {
            return Ok(None);
        };
        let Node::Const(name, levels) = &self.arena.get(head) else {
            return Ok(None);
        };
        if !levels.is_empty() {
            return Ok(None);
        }
        if name.as_str() == BYTE_ARRAY_GET_AS_NAT
            && self.has_nat()
            && self.has_verified_byte_array_get_as_nat()
        {
            let arg1 = self.whnf(first, depth + 1)?;
            let Node::ByteArray(ba) = self.arena.get(arg1) else {
                return Ok(None);
            };
            let arg2 = self.literal_operand(last, false, depth + 1)?;
            let Node::Nat(idx) = self.arena.get(arg2) else {
                return Ok(None);
            };
            let bytes = ba.as_bytes();
            let byte = idx
                .to_u64()
                .and_then(|i| bytes.get(i as usize).copied())
                .unwrap_or(0);
            return Ok(Some(self.intern(Node::Nat(
                crate::arena::lit::NatLit::from_u64(u64::from(byte)),
            ))));
        }
        let Some(op) = self.native_operation(&name.clone()) else {
            return Ok(None);
        };
        // Locals bound by `let` to closed values do not make the operation
        // open: like Lean, which reduces such operands to literals.
        let open = self.arena.highest_bvar(term).is_some()
            || (self.arena.highest_local(term).is_some() && !self.locals_let_bound(term));
        let (first, last) = if open {
            let right = self.literal_operand(last, true, depth + 1)?;
            if !matches!(&self.arena.get(right), Node::Nat(_)) {
                return Ok(None);
            }
            (self.literal_operand(first, true, depth + 1)?, right)
        } else {
            // Evaluating closed operands can recurse arbitrarily deep (a unary
            // `x + 1` tower). The outermost native operation then gives up and
            // lets the definition unfold lazily instead.
            if self.failed_probes.contains(&term) {
                return Ok(None);
            }
            let outermost = !self.evaluating_operands;
            self.evaluating_operands = true;
            let operands: Result<(ExprId, ExprId)> = self.probe(depth, |kernel| {
                Ok((
                    kernel.literal_operand(first, false, depth + 1)?,
                    kernel.literal_operand(last, false, depth + 1)?,
                ))
            });
            if outermost {
                self.evaluating_operands = false;
            }
            match operands {
                Ok(operands) => operands,
                Err(err) if outermost && err.message == "kernel recursion limit exceeded" => {
                    self.failed_probes.insert(term);
                    return Ok(None);
                }
                Err(err) => return Err(err),
            }
        };
        let (Node::Nat(a), Node::Nat(b)) = (self.arena.get(first), self.arena.get(last)) else {
            return Ok(None);
        };
        let a_big;
        let b_big;
        let a_ref: &BigUint = if a.is_inline() {
            a_big = a.to_biguint();
            &a_big
        } else {
            a.as_big()
        };
        let b_ref: &BigUint = if b.is_inline() {
            b_big = b.to_biguint();
            &b_big
        } else {
            b.as_big()
        };
        let result = arithmetic::compute(op, a_ref, b_ref);
        self.native_result(result).map(Some)
    }

    /// The term for the result of a native operation.
    pub(super) fn native_result(
        &mut self,
        result: std::result::Result<NatResult, arithmetic::TooLarge>,
    ) -> Result<ExprId> {
        match result {
            Ok(NatResult::Nat(value)) => self.nat(value),
            Ok(NatResult::Bool(yes)) => {
                let name = if yes { "s4:Bools4:true" } else { "s4:Bools5:false" };
                Ok(self.intern(Node::Const(
                    Name::new(name),
                    crate::arena::level::Levels::empty(),
                )))
            }
            Err(arithmetic::TooLarge(op)) => Err(too_large(op)),
        }
    }
}

/// The error for a native operation whose result is beyond Lean's limit.
pub(super) fn too_large(op: NatOp) -> Error {
    let name = match op {
        NatOp::Pow => "pow",
        NatOp::Shl => "shiftLeft",
        _ => "operation",
    };
    Error::new(format!("Nat.{name} exceeds Lean's numeral size limit"))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::arena::name::Params;

    #[test]
    fn wrapped_zero_plus_index_avoids_symbolic_locals() {
        let mut k = Kernel::default();
        k.refuel();
        let sort = k.intern(Node::Sort(Univ::ONE));
        k.register(Name::new(NAT), Params::EMPTY, sort, None, false, false);
        k.canonical_nat = true;
        k.verified_nat_ops |= 1u32 << (NatOp::Add as u8);
        let nat = k.literal_type(NAT).unwrap();
        let unary = k.intern(Node::Pi(nat, nat));
        let binary = k.intern(Node::Pi(nat, unary));
        let var = k.intern(Node::Bvar(0));
        let id = k.intern(Node::Lam(nat, var));
        // Only the zero-left case is exercised; the fallback projects i.
        let body = k.intern(Node::Lam(nat, id));
        let name = Name::new("s3:Nats3:add");
        k.register(name, Params::EMPTY, binary, Some(body), true, false);
        let add = k.intern(Node::Const(name, Levels::empty()));
        let zero = k.lower_nat_literal("0").unwrap();
        let wrapped = k.intern(Node::App(id, zero));
        for i in ["1", "128", "255"] {
            let index = k.lower_nat_literal(i).unwrap();
            let term = k.apply(add, [wrapped, index]);
            assert_eq!(k.reduce_symbolic_nat(term, 0).unwrap(), Some(index));
            assert_eq!(k.native_cache.get(&term), Some(&index));
            assert!(k.locals.iter().all(|(_, value)| value.is_some()));
        }
    }

    #[test]
    fn hostile_builtin_defs_do_not_verify() {
        let mut k = Kernel::default();
        k.refuel();
        let sort = k.intern(Node::Sort(Univ::ONE));
        let nat = k.intern(Node::Const(Name::new(NAT), Levels::empty()));
        let zero = k.intern(Node::Const(Name::new("s3:Nats4:zero"), Levels::empty()));
        let succ_ty = k.intern(Node::Pi(nat, nat));
        k.register(Name::new(NAT), Params::EMPTY, sort, None, false, false);
        k.register(Name::new("s3:Nats4:zero"), Params::EMPTY, nat, None, false, false);
        k.register(Name::new("s3:Nats4:succ"), Params::EMPTY, succ_ty, None, false, false);
        k.canonical_nat = true;

        let lit_999 = k.lower_nat_literal("999").unwrap();
        // Hostile `Nat.add (_ _ : Nat) : Nat := 999`
        let add_ty = k.intern(Node::Pi(nat, succ_ty));
        let lam_nat_999 = k.intern(Node::Lam(nat, lit_999));
        let add_body = k.intern(Node::Lam(nat, lam_nat_999));
        let add_name = Name::new("s3:Nats3:add");
        k.register(add_name, Params::EMPTY, add_ty, Some(add_body), true, false);
        assert!(k.native_operation(&add_name).is_none());

        // Hostile `ByteArray.size (_ : ByteArray) : Nat := 999`
        let ba = k.intern(Node::Const(Name::new(BYTE_ARRAY), Levels::empty()));
        k.register(Name::new(BYTE_ARRAY), Params::EMPTY, sort, None, false, false);
        let size_ty = k.intern(Node::Pi(ba, nat));
        let size_body = k.intern(Node::Lam(ba, lit_999));
        let size_name = Name::new(BYTE_ARRAY_SIZE);
        k.register(size_name, Params::EMPTY, size_ty, Some(size_body), true, false);
        assert!(!k.has_verified_byte_array_size());
        let ba_lit = k.intern(Node::ByteArray(crate::arena::lit::ByteArrayLit::new(b"abc")));
        let size_c = k.intern(Node::Const(size_name, Levels::empty()));
        let size_app = k.intern(Node::App(size_c, ba_lit));
        assert_eq!(k.reduce_native(size_app, 0).unwrap(), None);

        // Hostile `ByteArray.getAsNat! (_ : ByteArray) (_ : Nat) : Nat := 999`
        let get_ty = k.intern(Node::Pi(ba, succ_ty));
        let get_body = k.intern(Node::Lam(ba, lam_nat_999));
        let get_name = Name::new(BYTE_ARRAY_GET_AS_NAT);
        k.register(get_name, Params::EMPTY, get_ty, Some(get_body), true, false);
        assert!(!k.has_verified_byte_array_get_as_nat());
        let get_c = k.intern(Node::Const(get_name, Levels::empty()));
        let get_app = k.apply(get_c, [ba_lit, zero]);
        assert_eq!(k.reduce_native(get_app, 0).unwrap(), None);
    }
}
