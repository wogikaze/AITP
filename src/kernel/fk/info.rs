//! What a constant's declaration tells about its applications, read off the
//! export's rows without any reduction. "Not known" is always a right
//! answer.
//!
//!  - Whether `f a b` is a proof. If the type of `f` ends, after its
//!    binders, in something that is a proposition, every application of `f`
//!    is a proof. If it ends in a sort, or in a type that is in a sort other
//!    than `Prop`, none is, also with more arguments than binders or fewer:
//!    a function type is a proposition just if its codomain is.
//!  - Whether `f a b`, where that is a type, is a proposition.
//!  - Which arguments two applications of `f` may differ in and still be
//!    equal. If `f` unfolds and the function's body does not mention an
//!    argument, that one. And if a binder's type is a proposition, that one,
//!    for any two proofs of the same proposition are equal; provided that it
//!    is the same one: its type must not mention an argument that nobody has
//!    compared.

use super::eval::pair;
use super::*;
use crate::kernel::FastConst;

/// Of a type: a proposition; not one.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Class {
    Unknown,
    Prop,
    Data,
}

const MAX_BINDERS: usize = 64;

/// The rows of the types of the binders around, outermost first.
struct Context {
    n: usize,
    ty: [u32; MAX_BINDERS],
}

/// Is the level zero (`Prop`) or never zero (`Data`)? The parameters `of`
/// stand for the levels with them; any other parameter may be anything.
fn level_class(u: Univ, of: Option<(Params, Levels)>, fuel: u32) -> Class {
    if fuel == 0 {
        return Class::Unknown;
    }
    match u.node() {
        LevelNode::Zero => Class::Prop,
        LevelNode::Succ(_) => Class::Data,
        LevelNode::Max(a, b) => {
            let (x, y) = (level_class(a, of, fuel - 1), level_class(b, of, fuel - 1));
            if x == Class::Data || y == Class::Data {
                Class::Data
            } else if x == Class::Prop && y == Class::Prop {
                Class::Prop
            } else {
                Class::Unknown
            }
        }
        LevelNode::Imax(_, b) => level_class(b, of, fuel - 1),
        LevelNode::Param(n) => {
            let Some((params, levels)) = of else { return Class::Unknown };
            if params.len() != levels.len() {
                return Class::Unknown;
            }
            match params.as_slice().iter().position(|&p| p == n) {
                Some(i) => level_class(levels.as_slice()[i], None, fuel - 1),
                None => Class::Unknown,
            }
        }
    }
}

impl Fk {
    #[inline(always)]
    fn is_pi_row(&self, row: u32) -> bool {
        self.word(row) >> 62 == 2
    }

    /// Something of this type, given `m` arguments: if that is a type,
    /// which?
    fn former_class(&self, mut ty: u32, mut m: u32, of: Option<(Params, Levels)>) -> Class {
        while m != 0 && self.is_pi_row(ty) {
            ty = pair(self.word(ty)).1;
            m -= 1;
        }
        if m != 0 {
            return Class::Unknown;
        }
        match self.node(ty) {
            Node::Sort(u) => level_class(u, of, 16),
            _ => Class::Unknown,
        }
    }

    /// The row of a constant's type, if it is one this checker reads.
    fn type_row_of(&self, n: Name) -> Option<(u32, Params)> {
        let fc = self.k().fast_const(n)?;
        if fc.flags & (FLAG_UNSAFE | FLAG_PARTIAL) != 0 {
            return None;
        }
        let ty = fc.ty?.raw();
        (ty <= self.nrows).then_some((ty, fc.params))
    }

    /// Of a type that stands in this context.
    fn type_class(&self, mut row: u32, ctx: &mut Context) -> Class {
        let n0 = ctx.n;
        while self.is_pi_row(row) {
            if ctx.n == MAX_BINDERS {
                ctx.n = n0;
                return Class::Unknown;
            }
            let (d, b) = pair(self.word(row));
            ctx.ty[ctx.n] = d;
            ctx.n += 1;
            row = b;
        }
        let mut m = 0;
        while self.word(row) >> 62 == 0 {
            row = pair(self.word(row)).0;
            m += 1;
        }
        let r = match self.node(row) {
            Node::Sort(_) if m == 0 => Class::Data,
            Node::Const(n, ls) => match self.type_row_of(n) {
                Some((ty, params)) => self.former_class(ty, m, Some((params, ls))),
                None => Class::Unknown,
            },
            Node::Bvar(i) if i < ctx.n => self.former_class(ctx.ty[ctx.n - 1 - i], m, None),
            Node::Proj(s, idx, _) => self.field_class(s, idx, m),
            _ => Class::Unknown,
        };
        ctx.n = n0;
        r
    }

    /// A field that is a type: its own type in the constructor's.
    fn field_class(&self, s: Name, idx: u32, m: u32) -> Class {
        let Some(info) = self.k().structures.get(&s) else { return Class::Unknown };
        let (ctor, np) = (info.ctor, info.num_params);
        let Some((mut t, _)) = self.type_row_of(ctor) else { return Class::Unknown };
        let mut k = np as u64 + u64::from(idx);
        while k != 0 && self.is_pi_row(t) {
            t = pair(self.word(t)).1;
            k -= 1;
        }
        if k != 0 || !self.is_pi_row(t) {
            return Class::Unknown;
        }
        self.former_class(pair(self.word(t)).0, m, None)
    }

    /// May the row read variable `i`? "Yes" unless it is known not to.
    fn may_read(&mut self, row: u32, i: u32) -> bool {
        let mask = self.reads(row);
        if i < 63 {
            return (mask >> i) & 1 != 0;
        }
        mask >> 63 != 0
    }

    /// The same of a type as the export wrote it: `Q_TRUE` if it is a
    /// proposition, `Q_FALSE` if not, `Q_UNDEF` if that does not show.
    pub(super) fn row_is_prop(&self, row: u32) -> u8 {
        let mut ctx = Context { n: 0, ty: [0; MAX_BINDERS] };
        match self.type_class(row, &mut ctx) {
            Class::Prop => Q_TRUE,
            Class::Data => Q_FALSE,
            Class::Unknown => Q_UNDEF,
        }
    }

    pub(super) fn const_info(&mut self, name: Name, fc: &FastConst) -> u64 {
        let at = spot(u64::from(name.raw()), INFO_BITS);
        let s = self.infos[at];
        if s.used != 0 && s.name == name.raw() {
            return s.info;
        }
        let info = self.read_const_info(fc);
        self.infos[at] = InfoSlot { name: name.raw(), used: 1, info };
        info
    }

    fn read_const_info(&mut self, fc: &FastConst) -> u64 {
        let mut r = CI_KNOWN;
        let Some(ty) = fc.ty.map(ExprId::raw).filter(|&t| t <= self.nrows) else { return r };
        // The arguments that the body of a definition does not mention.
        let mut unread = 0u64;
        let mut arity = 0u32;
        if fc.flags & FLAG_HAS_VALUE != 0
            && let Some(value) = fc.value.map(ExprId::raw).filter(|&v| v <= self.nrows)
        {
            let mut body = value;
            while arity < CI_ARGS && self.word(body) >> 62 == 1 {
                body = pair(self.word(body)).1;
                arity += 1;
            }
            for i in 0..arity {
                if !self.may_read(body, arity - 1 - i) {
                    unread |= 1 << i;
                }
            }
        }
        // Those that are proofs.
        let mut ctx = Context { n: 0, ty: [0; MAX_BINDERS] };
        let mut proofs = 0u64;
        let mut t = ty;
        while self.is_pi_row(t) && ctx.n < MAX_BINDERS {
            let (dom, body) = pair(self.word(t));
            let i = ctx.n as u32;
            if i < CI_ARGS && (unread >> i) & 1 == 0 && self.type_class(dom, &mut ctx) == Class::Prop {
                let mut same = true;
                let mut u = unread & ((1 << i) - 1);
                while u != 0 && same {
                    same = !self.may_read(dom, i - 1 - u.trailing_zeros());
                    u &= u - 1;
                }
                if same {
                    proofs |= 1 << i;
                }
            }
            ctx.ty[ctx.n] = dom;
            ctx.n += 1;
            t = body;
        }
        r |= unread | proofs | u64::from(arity) << CI_ARITY_SHIFT;
        if self.is_pi_row(t) {
            // More binders than there is room for.
            return r;
        }
        if let Node::Sort(u) = self.node(t) {
            r |= CI_DATA;
            // Whatever its parameters are: which ones a constant has is not
            // looked at.
            match level_class(u, None, 16) {
                Class::Prop => r |= CI_PROP,
                Class::Data => r |= CI_TYPE,
                Class::Unknown => {}
            }
        } else {
            match self.type_class(t, &mut ctx) {
                Class::Prop => r |= CI_PROOF,
                Class::Data => r |= CI_DATA,
                Class::Unknown => {}
            }
        }
        r
    }
}
