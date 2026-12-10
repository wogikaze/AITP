use super::Kernel;
use crate::{
    arena::{
        expr::{ExprId, Node},
        level::Level,
        name::Name,
    },
    error::{Error, Result},
};
use num_bigint::BigUint;
use num_integer::Integer;
use num_traits::{One, ToPrimitive, Zero};

pub(super) const NAT: &str = "s3:Nat";
pub(super) const NAT_ZERO: &str = "s3:Nats4:zero";
pub(super) const NAT_SUCC: &str = "s3:Nats4:succ";
pub(super) const NAT_REC: &str = "s3:Nats3:rec";
pub(super) const STRING: &str = "s6:String";
const MAX_BITS: u64 = 128 * 1024 * 1024 * 8;

impl Kernel {
    pub(crate) fn lower_nat_literal(&mut self, decimal: &str) -> Result<ExprId> {
        let value = BigUint::parse_bytes(decimal.as_bytes(), 10)
            .ok_or_else(|| Error("invalid natural literal".into()))?;
        self.nat(value)
    }

    fn nat(&mut self, value: BigUint) -> Result<ExprId> {
        if value.bits() > MAX_BITS {
            return Err(Error("natural numeral exceeds Lean's size limit".into()));
        }
        Ok(self.intern(Node::Nat(Box::new(value))))
    }

    pub(super) fn has_nat(&self) -> bool {
        self.canonical_nat
    }

    pub(super) fn refresh_nat(&mut self) {
        self.canonical_nat = self.check_nat_signature();
    }

    fn check_nat_signature(&self) -> bool {
        let Some(inductive) = self.env.get(&Name::new(NAT)) else {
            return false;
        };
        inductive.params.is_empty()
            && matches!(self.arena.get(inductive.ty), Node::Sort(u) if matches!(&**u, Level::Succ(level) if **level == Level::Zero))
            && self.recursors.get(&Name::new(NAT_REC)).is_some_and(|rec| {
                rec.num_params == 0 && rec.num_indices == 0
                    && matches!(rec.rules.as_slice(), [(z, _, 0), (s, _, 1)] if z.as_str() == NAT_ZERO && s.as_str() == NAT_SUCC)
            })
    }

    pub(super) fn literal_type(&mut self, name: &str) -> Result<ExprId> {
        if (name == NAT && (!self.has_nat() || self.visible_constant(&Name::new(NAT)).is_none()))
            || (name == STRING && self.visible_constant(&Name::new(STRING)).is_none())
        {
            return Err(Error(format!("missing canonical literal type {name}")));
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
            let pred = &**value - BigUint::one();
            let pred = self.intern(Node::Nat(Box::new(pred)));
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
            crate::arena::level::Levels::from(vec![Level::Zero]),
        ));
        let cons = self.intern(Node::Const(
            Name::new("s4:Lists4:cons"),
            vec![Level::Zero].into(),
        ));
        let mut chars = self.apply(nil, [char_ty]);
        for ch in value.chars().rev() {
            let code = self.nat(u32::from(ch).into())?;
            let ch = self.apply(of_nat, [code]);
            chars = self.apply(cons, [char_ty, ch, chars]);
        }
        Ok(self.apply(of_list, [chars]))
    }

    pub(super) fn is_native_application(&self, expr: ExprId) -> bool {
        let Node::App(fun, _) = *self.arena.get(expr) else {
            return false;
        };
        let head = match *self.arena.get(fun) {
            Node::App(head, _) => head,
            _ => fun,
        };
        matches!(self.arena.get(head), Node::Const(name, _) if matches!(name.as_str(), "s3:Nats3:add" | "s3:Nats3:sub" | "s3:Nats3:mul" | "s3:Nats3:pow" | "s3:Nats3:gcd" | "s3:Nats3:mod" | "s3:Nats3:div" | "s3:Nats3:beq" | "s3:Nats3:ble" | "s3:Nats4:land" | "s3:Nats3:lor" | "s3:Nats3:xor" | "s3:Nats9:shiftLeft" | "s3:Nats10:shiftRight"))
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
        if !matches!(self.arena.get(right), Node::Nat(n) if n.bits() <= 8) {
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
            if matches!(self.arena.get(term), Node::Nat(_)) {
                break term;
            }
            let Node::App(head, pred) = *self.arena.get(term) else {
                return Ok(None);
            };
            if !matches!(self.arena.get(head), Node::Const(name, levels) if name.as_str() == NAT_SUCC && levels.is_empty())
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
        let result = match *self.arena.get(term) {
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
        if matches!(self.arena.get(term), Node::Nat(_)) {
            return Ok(term);
        }
        loop {
            self.tick(depth)?;
            if open {
                for _ in 0..32 {
                    term = self.cheap_whnf(term, depth)?;
                    if matches!(self.arena.get(term), Node::Nat(_)) {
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
                } else {
                    self.nat(&**n + offset)
                };
            }
            let Node::App(fun, arg) = *self.arena.get(term) else {
                return Ok(original);
            };
            if !matches!(self.arena.get(fun), Node::Const(name, levels) if name.as_str() == NAT_SUCC && levels.is_empty())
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
        while let Node::App(fun, arg) = *self.arena.get(term)
            && matches!(self.arena.get(fun), Node::Const(name, levels) if name.as_str() == NAT_SUCC && levels.is_empty())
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
        let Node::App(fun, right) = *self.arena.get(term) else {
            return Ok(None);
        };
        let Node::App(head, left) = *self.arena.get(fun) else {
            return Ok(None);
        };
        let Node::Const(name, levels) = self.arena.get(head) else {
            return Ok(None);
        };
        if !levels.is_empty()
            || !matches!(
                name.as_str(),
                "s3:Nats3:add" | "s3:Nats3:sub" | "s3:Nats3:mul" | "s3:Nats3:pow"
            )
            || !self.env.get(name).is_some_and(|decl| decl.value.is_some())
            || matches!(self.arena.get(left), Node::Nat(_))
        {
            return Ok(None);
        }
        let budget = self.fuel;
        self.fuel = budget.min(3072);
        let result = self.reduce_small_right_operand(head, left, right, depth + 1);
        self.fuel += budget - budget.min(3072);
        match result {
            Err(err)
                if err.0.contains("kernel resource limit")
                    || err.0.contains("kernel recursion limit") =>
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

    /// The native operation implemented by a constant, provided the
    /// environment declares it with the canonical signature.
    pub(super) fn native_operation(&self, name: &Name) -> Option<&'static str> {
        if !name.as_str().starts_with("s3:Nat") {
            return None;
        }
        let op = match &name.as_str()[6..] {
            "s3:add" => "add",
            "s3:sub" => "sub",
            "s3:mul" => "mul",
            "s3:pow" => "pow",
            "s3:gcd" => "gcd",
            "s3:mod" => "mod",
            "s3:div" => "div",
            "s3:beq" => "beq",
            "s3:ble" => "ble",
            "s4:land" => "land",
            "s3:lor" => "lor",
            "s3:xor" => "xor",
            "s9:shiftLeft" => "shiftLeft",
            "s10:shiftRight" => "shiftRight",
            _ => return None,
        };
        let decl = self.env.get(name)?;
        if !self.has_nat()
            || self.unsafe_constants.contains(name)
            || self.partial_constants.contains(name)
        {
            return None;
        }
        let ty = decl.ty;
        let Node::Pi(a, tail) = *self.arena.get(ty) else {
            return None;
        };
        let Node::Pi(b, tail) = *self.arena.get(tail) else {
            return None;
        };
        let expected = if matches!(op, "beq" | "ble") {
            "s4:Bool"
        } else {
            NAT
        };
        let is_const = |id, expected| matches!(self.arena.get(id), Node::Const(name, levels) if name.as_str() == expected && levels.is_empty());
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

    fn reduce_native_uncached(&mut self, term: ExprId, depth: usize) -> Result<Option<ExprId>> {
        let Node::App(fun, last) = *self.arena.get(term) else {
            return Ok(None);
        };
        let Node::App(head, first) = *self.arena.get(fun) else {
            return Ok(None);
        };
        let Node::Const(name, levels) = self.arena.get(head) else {
            return Ok(None);
        };
        if !levels.is_empty() {
            return Ok(None);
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
            if !matches!(self.arena.get(right), Node::Nat(_)) {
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
                Err(err) if outermost && err.0 == "kernel recursion limit exceeded" => {
                    self.failed_probes.insert(term);
                    return Ok(None);
                }
                Err(err) => return Err(err),
            }
        };
        let (Node::Nat(a), Node::Nat(b)) =
            (self.arena.get(first).clone(), self.arena.get(last).clone())
        else {
            return Ok(None);
        };
        self.compute_native(op, *a, *b).map(Some)
    }

    /// Evaluate a native operation on literal operands.
    pub(super) fn compute_native(&mut self, op: &str, a: BigUint, b: BigUint) -> Result<ExprId> {
        let value = match op {
            "add" => a + b,
            "sub" if a < b => BigUint::zero(),
            "sub" => a - b,
            "mul" => a * b,
            "mod" if b.is_zero() => a,
            "mod" => a % b,
            "div" if b.is_zero() => BigUint::zero(),
            "div" => a / b,
            "gcd" => a.gcd(&b),
            "land" => a & b,
            "lor" => a | b,
            "xor" => a ^ b,
            "pow" if b.is_zero() => BigUint::one(),
            "pow" if a <= BigUint::one() => a,
            "pow" => {
                let exponent = b
                    .to_u32()
                    .filter(|exp| u64::from(*exp) <= MAX_BITS / a.bits())
                    .ok_or_else(|| Error("Nat.pow exceeds Lean's numeral size limit".into()))?;
                a.pow(exponent)
            }
            "shiftLeft" if a.is_zero() => a,
            "shiftLeft" => {
                let shift = b
                    .to_u64()
                    .filter(|shift| *shift <= MAX_BITS - a.bits())
                    .ok_or_else(|| {
                        Error("Nat.shiftLeft exceeds Lean's numeral size limit".into())
                    })?;
                a << shift
            }
            "shiftRight" => b
                .to_u64()
                .filter(|shift| *shift < a.bits())
                .map_or_else(BigUint::zero, |shift| a >> shift),
            "beq" | "ble" => {
                let yes = if op == "beq" { a == b } else { a <= b };
                let name = if yes {
                    "s4:Bools4:true"
                } else {
                    "s4:Bools5:false"
                };
                return Ok(self.intern(Node::Const(
                    Name::new(name),
                    crate::arena::level::Levels::empty(),
                )));
            }
            _ => unreachable!(),
        };
        self.nat(value)
    }
}
