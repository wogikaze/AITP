use super::{
    level::{Level, Levels, Univ},
    lit::{ByteArrayLit, NatLit, StrLit},
    name::Name,
};
use serde::Deserialize;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ExprId(std::num::NonZeroU32);

impl ExprId {
    pub(super) fn from_index(index: usize) -> Self {
        Self(
            std::num::NonZeroU32::new(u32::try_from(index + 1).expect("arena index limit"))
                .expect("arena IDs start at one"),
        )
    }

    pub(super) fn index(self) -> usize {
        self.0.get() as usize - 1
    }

    /// The raw identifier, for diagnostics.
    pub fn raw(self) -> u32 {
        self.0.get()
    }

    /// The identifier with a given raw value, for diagnostics.
    pub fn from_raw(raw: u32) -> Option<Self> {
        std::num::NonZeroU32::new(raw).map(Self)
    }

    /// Construct from a raw value already guaranteed non-zero by the caller.
    #[inline(always)]
    pub(crate) unsafe fn from_raw_unchecked(raw: u32) -> Self {
        Self(unsafe { std::num::NonZeroU32::new_unchecked(raw) })
    }
}

/// An expression node. Names, levels, and large/string literals are interned
/// so that every node is 16 bytes, `Copy`, and requires no drop glue.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Node {
    Bvar(usize),
    Local(usize),
    ErasedProof,
    Nat(NatLit),
    String(StrLit),
    ByteArray(ByteArrayLit),
    Sort(Univ),
    Const(Name, Levels),
    App(ExprId, ExprId),
    Lam(ExprId, ExprId),
    Pi(ExprId, ExprId),
    Let(ExprId, ExprId, ExprId),
    Proj(Name, u32, ExprId),
}

const _: () = assert!(std::mem::size_of::<Node>() == 16);
const _: () = assert!(!std::mem::needs_drop::<Node>());

#[derive(Deserialize)]
#[serde(tag = "tag", rename_all = "snake_case", deny_unknown_fields)]
pub enum Expr {
    Bvar {
        index: usize,
    },
    Sort {
        level: Level,
    },
    Const {
        name: Name,
        #[serde(default)]
        levels: Vec<Level>,
    },
    App {
        fun: Box<Self>,
        arg: Box<Self>,
    },
    Lam {
        domain: Box<Self>,
        body: Box<Self>,
    },
    Pi {
        domain: Box<Self>,
        body: Box<Self>,
    },
    Let {
        ty: Box<Self>,
        value: Box<Self>,
        body: Box<Self>,
    },
}
