use super::name::Name;
use crate::hash::HashMap;
use serde::Deserialize;
use super::intern::SharedLayer;
use std::{cell::RefCell, sync::Arc};

const PARAM_BIT: u32 = 1u32 << 31;
const INDEX_MASK: u32 = !PARAM_BIT;
const LIST_LEN_SHIFT: u32 = 28;
const LIST_INDEX_MASK: u32 = (1u32 << LIST_LEN_SHIFT) - 1;

/// Deserializable universe level syntax (used only for the custom NDJSON format).
/// All kernel, hash-consed checker, and export hot paths use the 4-byte `Copy` handle [`Univ`].
#[derive(Clone, Debug, PartialEq, Eq, Hash, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Level {
    Zero,
    Succ(Box<Self>),
    Max(Box<Self>, Box<Self>),
    Imax(Box<Self>, Box<Self>),
    Param(Name),
}

impl Level {
    pub fn max(a: Self, b: Self) -> Self {
        if a == b || matches!(b, Self::Zero) {
            a
        } else if matches!(a, Self::Zero) {
            b
        } else {
            Self::Max(Box::new(a), Box::new(b))
        }
    }

    pub fn imax(a: Self, b: Self) -> Self {
        if matches!(b, Self::Zero) {
            Self::Zero
        } else if a == b || matches!(a, Self::Zero) {
            b
        } else {
            Self::Imax(Box::new(a), Box::new(b))
        }
    }

    pub fn to_univ(&self) -> Univ {
        match self {
            Self::Zero => Univ::ZERO,
            Self::Succ(a) => Univ::succ(a.to_univ()),
            Self::Max(a, b) => Univ::max(a.to_univ(), b.to_univ()),
            Self::Imax(a, b) => Univ::imax(a.to_univ(), b.to_univ()),
            Self::Param(name) => Univ::param(*name),
        }
    }
}

/// Compact, `Copy`, `!needs_drop` interned universe level node (12 bytes).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum LevelNode {
    Zero,
    Succ(Univ),
    Max(Univ, Univ),
    Imax(Univ, Univ),
    Param(Name),
}

const _: () = assert!(!std::mem::needs_drop::<LevelNode>());

pub(crate) struct LevelTable {
    base: Option<Arc<LevelTable>>,
    base_len: u32,
    nodes: Vec<LevelNode>,
    ids: HashMap<LevelNode, u32>,
    /// On a frozen table: the entries every thread adds over it.
    layer: Option<Arc<SharedLayer<LevelNode>>>,
    /// On a layer over such a table: where entries go (`ids` caches them).
    shared: Option<Arc<SharedLayer<LevelNode>>>,
}

impl LevelTable {
    fn new() -> Self {
        let mut t = Self {
            base: None,
            base_len: 0,
            nodes: Vec::with_capacity(64),
            ids: HashMap::default(),
            layer: None,
            shared: None,
        };
        // Pre-populate index 0 = Zero, index 1 = Succ(Zero) so Univ::ZERO and
        // Univ::ONE are valid on every thread without any interner lookup.
        t.nodes.push(LevelNode::Zero);
        t.ids.insert(LevelNode::Zero, 0);
        t.nodes.push(LevelNode::Succ(Univ::ZERO));
        t.ids.insert(LevelNode::Succ(Univ::ZERO), 1);
        t
    }

    fn overlay(base: Arc<LevelTable>) -> Self {
        Self {
            base_len: base.len(),
            shared: base.layer.clone(),
            base: Some(base),
            nodes: Vec::new(),
            ids: HashMap::default(),
            layer: None,
        }
    }

    #[inline]
    fn len(&self) -> u32 {
        self.base_len + self.nodes.len() as u32
    }

    /// Whether an operand of `node` belongs to this layer: then `node` is
    /// not in the base either, whose levels are built from its own.
    #[inline]
    fn has_layer_operand(&self, node: &LevelNode) -> bool {
        let here = |u: &Univ| (u.0 & INDEX_MASK) >= self.base_len;
        match node {
            LevelNode::Zero | LevelNode::Param(_) => false,
            LevelNode::Succ(a) => here(a),
            LevelNode::Max(a, b) | LevelNode::Imax(a, b) => here(a) || here(b),
        }
    }

    #[inline]
    fn find(&self, node: &LevelNode) -> Option<u32> {
        if let Some(base) = &self.base
            && !self.has_layer_operand(node)
            && let Some(id) = base.find(node)
        {
            return Some(id);
        }
        self.ids.get(node).copied()
    }

    fn intern(&mut self, node: LevelNode) -> u32 {
        if let Some(id) = self.find(&node) {
            return id;
        }
        if let Some(shared) = &self.shared {
            let (id, new) = shared.intern_new(&node, || node);
            // A level made here is remembered by the caller already; only
            // one asked for again is worth an entry of this thread's own.
            if !new {
                self.ids.insert(node, id);
            }
            return id;
        }
        crate::diag::count(crate::diag::Counter::LevelsCreated);
        let id = self.len();
        debug_assert!(id < PARAM_BIT, "universe level table overflow");
        self.nodes.push(node);
        self.ids.insert(node, id);
        id
    }

    #[inline]
    fn get(&self, id: u32) -> LevelNode {
        match &self.base {
            Some(base) if id < self.base_len => base.get(id),
            _ => match &self.shared {
                Some(shared) => shared.get(id),
                None => self.nodes[(id - self.base_len) as usize],
            },
        }
    }
}

const LEVEL_LIST_SLAB_CAP: usize = 4096;

pub(crate) struct LevelListTable {
    base: Option<Arc<LevelListTable>>,
    base_len: u32,
    lists: Vec<&'static [Univ]>,
    ids: HashMap<&'static [Univ], u32>,
    chunks: Vec<Vec<Univ>>,
    /// As in [`LevelTable`].
    layer: Option<Arc<SharedLayer<&'static [Univ]>>>,
    shared: Option<Arc<SharedLayer<&'static [Univ]>>>,
}

impl LevelListTable {
    fn new() -> Self {
        let mut t = Self {
            base: None,
            base_len: 0,
            lists: Vec::with_capacity(64),
            ids: HashMap::default(),
            chunks: Vec::new(),
            layer: None,
            shared: None,
        };
        let empty: &'static [Univ] = &[];
        t.lists.push(empty);
        t.ids.insert(empty, 0);
        t
    }

    fn overlay(base: Arc<LevelListTable>) -> Self {
        Self {
            base_len: base.len(),
            shared: base.layer.clone(),
            base: Some(base),
            lists: Vec::new(),
            ids: HashMap::default(),
            chunks: Vec::new(),
            layer: None,
        }
    }

    #[inline]
    fn len(&self) -> u32 {
        self.base_len + self.lists.len() as u32
    }

    #[inline]
    fn find(&self, slice: &[Univ]) -> Option<u32> {
        if let Some(base) = &self.base
            && let Some(id) = base.find(slice)
        {
            return Some(id);
        }
        self.ids.get(slice).copied()
    }

    fn alloc_slice(&mut self, slice: &[Univ]) -> &'static [Univ] {
        let need = slice.len();
        let need_new = match self.chunks.last() {
            Some(c) => c.capacity() - c.len() < need,
            None => true,
        };
        if need_new {
            self.chunks.push(Vec::with_capacity(LEVEL_LIST_SLAB_CAP.max(need)));
        }
        let chunk = self.chunks.last_mut().expect("chunk just ensured");
        let start = chunk.len();
        chunk.extend_from_slice(slice);
        // SAFETY: chunks never reallocate (`capacity >= start + need`), and live
        // until this `LevelListTable` (and any overlay holding an Arc to it) drops.
        unsafe { std::slice::from_raw_parts(chunk.as_ptr().add(start), need) }
    }

    fn intern(&mut self, slice: &[Univ]) -> u32 {
        if slice.is_empty() {
            return 0;
        }
        if let Some(id) = self.find(slice) {
            return id;
        }
        if let Some(shared) = &self.shared {
            // Shared entries live as long as the process.
            let id = shared.intern(slice, || &*Box::leak(slice.to_vec().into_boxed_slice()));
            let stored = shared.get(id);
            self.ids.insert(stored, id);
            return id;
        }
        crate::diag::count(crate::diag::Counter::LevelsCreated);
        let id = self.len();
        debug_assert!(id <= LIST_INDEX_MASK, "universe level list table overflow");
        let stored = self.alloc_slice(slice);
        self.lists.push(stored);
        self.ids.insert(stored, id);
        id
    }

    #[inline]
    fn get(&self, id: u32) -> &'static [Univ] {
        if id == 0 {
            return &[];
        }
        match &self.base {
            Some(base) if id < self.base_len => base.get(id),
            _ => match &self.shared {
                Some(shared) => shared.get(id),
                None => self.lists[(id - self.base_len) as usize],
            },
        }
    }
}

thread_local! {
    static LEVEL_NODES: RefCell<LevelTable> = RefCell::new(LevelTable::new());
    static LEVEL_LISTS: RefCell<LevelListTable> = RefCell::new(LevelListTable::new());
    /// Const-initialized fast-path pointers into the immutable frozen base tables
    /// (zero lazy-TLS init check, zero `RefCell::borrow()`, zero `Arc` deref).
    static BASE_LEVEL_NODES: std::cell::Cell<(*const LevelNode, u32)> =
        const { std::cell::Cell::new((std::ptr::null(), 0)) };
    static BASE_LEVEL_LISTS: std::cell::Cell<(*const &'static [Univ], u32)> =
        const { std::cell::Cell::new((std::ptr::null(), 0)) };
}

/// A `succ`, `max` or `imax` made before: the raw operands, `b` zero for
/// `succ` alone, and the result's index, with [`PARAM_BIT`] for `imax`. `a` is
/// zero in an empty entry only.
#[derive(Clone, Copy, PartialEq)]
struct Made {
    a: u32,
    b: u32,
    index: u32,
}

const MADE_BITS: u32 = 11;
const NONE_MADE: Made = Made { a: 0, b: 0, index: 0 };

thread_local! {
    /// The levels this thread made last, by operator and operands, in front
    /// of the tables: a check makes the sorts of the same few binders over
    /// and over. Emptied with the tables, whose numbers the entries hold.
    static MADE: [std::cell::Cell<Made>; 1 << MADE_BITS] =
        const { [const { std::cell::Cell::new(NONE_MADE) }; 1 << MADE_BITS] };
}

thread_local! {
    /// As [`MADE`], the normal forms of `max`: raw operands and result.
    static MADE_MAX: [std::cell::Cell<[u32; 3]>; 1 << MADE_MAX_BITS] =
        const { [const { std::cell::Cell::new([0; 3]) }; 1 << MADE_MAX_BITS] };
}

const MADE_MAX_BITS: u32 = 10;

/// What `normal` gave for the maximum of `a` and `b`, or gives now. Neither is
/// zero.
#[inline]
pub(crate) fn made_max(a: Univ, b: Univ, normal: impl FnOnce() -> Univ) -> Univ {
    let key = u64::from(a.0) << 32 | u64::from(b.0);
    let at = (key.wrapping_mul(0x9e37_79b9_7f4a_7c15) >> (64 - MADE_MAX_BITS)) as usize;
    let [x, y, max] = MADE_MAX.with(|made| made[at].get());
    if (x, y) == (a.0, b.0) {
        return Univ(max);
    }
    let max = normal();
    MADE_MAX.with(|made| made[at].set([a.0, b.0, max.0]));
    max
}

fn forget_made() {
    MADE_MAX.with(|made| {
        for entry in made {
            if entry.get() != [0; 3] {
                entry.set([0; 3]);
            }
        }
    });
    MADE.with(|made| {
        for entry in made {
            // Most threads make no level: leave their pages untouched.
            if entry.get() != NONE_MADE {
                entry.set(NONE_MADE);
            }
        }
    });
}

/// The level `node`: `imax`, or else `max` or `succ`, of levels of raw values
/// `a` and `b` (zero for `succ`, never for the others).
#[inline]
fn make(imax: bool, a: u32, b: u32, node: LevelNode) -> Univ {
    let op = u32::from(imax) << 31;
    let key = (u64::from(a) << 32 | u64::from(b)) ^ u64::from(op);
    let at = (key.wrapping_mul(0x9e37_79b9_7f4a_7c15) >> (64 - MADE_BITS)) as usize;
    debug_assert!(a != 0);
    MADE.with(|made| {
        let entry = made[at].get();
        let param = (a | b) & PARAM_BIT;
        if entry.a == a && entry.b == b && entry.index & PARAM_BIT == op {
            return Univ(entry.index & INDEX_MASK | param);
        }
        let index = LEVEL_NODES.with(|t| t.borrow_mut().intern(node));
        made[at].set(Made { a, b, index: index | op });
        Univ(index | param)
    })
}

/// An interned universe level (4 bytes, `Copy`, `!needs_drop`).
/// Bit 31 is set iff this level contains any `LevelNode::Param`.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Univ(u32);

const _: () = assert!(std::mem::size_of::<Univ>() == 4);
const _: () = assert!(!std::mem::needs_drop::<Univ>());

impl Univ {
    pub const ZERO: Self = Self(0);
    pub const ONE: Self = Self(1);

    #[inline]
    pub fn is_zero(self) -> bool {
        self.0 == 0
    }

    #[inline]
    pub fn has_param(self) -> bool {
        (self.0 & PARAM_BIT) != 0
    }

    #[inline]
    pub(crate) fn raw(self) -> u32 {
        self.0
    }

    /// The value whose [`Self::raw`] is `raw`.
    #[inline(always)]
    pub(crate) const fn from_raw(raw: u32) -> Self {
        Self(raw)
    }

    #[inline(always)]
    pub fn node(self) -> LevelNode {
        if self.0 == 0 {
            return LevelNode::Zero;
        }
        if self.0 == 1 {
            return LevelNode::Succ(Self::ZERO);
        }
        let id = self.0 & INDEX_MASK;
        let (ptr, len) = BASE_LEVEL_NODES.get();
        if id < len {
            return unsafe { *ptr.add(id as usize) };
        }
        Self::node_slow(id)
    }

    #[cold]
    fn node_slow(id: u32) -> LevelNode {
        LEVEL_NODES.with(|t| t.borrow().get(id))
    }

    #[inline]
    pub fn succ(a: Self) -> Self {
        if a == Self::ZERO {
            return Self::ONE;
        }
        make(false, a.0, 0, LevelNode::Succ(a))
    }

    #[inline]
    pub fn param(name: Name) -> Self {
        let id = LEVEL_NODES.with(|t| t.borrow_mut().intern(LevelNode::Param(name)));
        Self(id | PARAM_BIT)
    }

    /// `max a b` with `max 0 x = max x 0 = x` and `max x x = x` folded away.
    #[inline]
    pub fn max(a: Self, b: Self) -> Self {
        if a == b || b.is_zero() {
            a
        } else if a.is_zero() {
            b
        } else {
            make(false, a.0, b.0, LevelNode::Max(a, b))
        }
    }

    /// `imax a b` with `imax a 0 = 0`, `imax 0 b = b` and `imax b b = b` folded away.
    #[inline]
    pub fn imax(a: Self, b: Self) -> Self {
        if b.is_zero() {
            Self::ZERO
        } else if a == b || a.is_zero() {
            b
        } else {
            make(true, a.0, b.0, LevelNode::Imax(a, b))
        }
    }

    /// Substitute universe parameters using `f` without heap allocation.
    #[inline]
    pub fn substitute(self, f: &impl Fn(Name) -> Self) -> Self {
        if !self.has_param() {
            return self;
        }
        self.substitute_inner(f)
    }

    fn substitute_inner(self, f: &impl Fn(Name) -> Self) -> Self {
        if !self.has_param() {
            return self;
        }
        match self.node() {
            LevelNode::Zero => Self::ZERO,
            LevelNode::Param(name) => f(name),
            LevelNode::Succ(a) => {
                let na = a.substitute_inner(f);
                if na == a { self } else { Self::succ(na) }
            }
            LevelNode::Max(a, b) => {
                let na = a.substitute_inner(f);
                let nb = b.substitute_inner(f);
                if na == a && nb == b {
                    self
                } else {
                    Self::max(na, nb)
                }
            }
            LevelNode::Imax(a, b) => {
                let na = a.substitute_inner(f);
                let nb = b.substitute_inner(f);
                if na == a && nb == b {
                    self
                } else {
                    Self::imax(na, nb)
                }
            }
        }
    }
}

impl From<Level> for Univ {
    fn from(level: Level) -> Self {
        level.to_univ()
    }
}

impl std::fmt::Debug for Univ {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self.node() {
            LevelNode::Zero => write!(f, "Zero"),
            LevelNode::Succ(a) => write!(f, "Succ({a:?})"),
            LevelNode::Max(a, b) => write!(f, "Max({a:?}, {b:?})"),
            LevelNode::Imax(a, b) => write!(f, "Imax({a:?}, {b:?})"),
            LevelNode::Param(n) => write!(f, "Param({n:?})"),
        }
    }
}

/// An interned slice of universe levels (`&[Univ]`), 4 bytes, `Copy`, `!needs_drop`.
/// Bit 31 is set iff any element has `has_param()`.
/// Bits 28..31 store `len.min(7)` so `len()` is O(1) without touching TLS or memory.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Levels(u32);

const _: () = assert!(std::mem::size_of::<Levels>() == 4);
const _: () = assert!(!std::mem::needs_drop::<Levels>());

impl Levels {
    pub const EMPTY: Self = Self(0);

    #[inline]
    pub fn empty() -> Self {
        Self::EMPTY
    }

    #[inline(always)]
    pub fn is_empty(self) -> bool {
        self.0 == 0
    }

    #[inline(always)]
    pub fn len(self) -> usize {
        let tag = ((self.0 >> LIST_LEN_SHIFT) & 7) as usize;
        if tag < 7 {
            tag
        } else {
            self.as_slice().len()
        }
    }

    #[inline(always)]
    pub fn has_param(self) -> bool {
        (self.0 & PARAM_BIT) != 0
    }

    #[inline]
    pub(crate) fn raw(self) -> u32 {
        self.0
    }

    /// The value whose [`Self::raw`] is `raw`.
    #[inline(always)]
    pub(crate) const fn from_raw(raw: u32) -> Self {
        Self(raw)
    }

    #[inline(always)]
    pub fn as_slice(self) -> &'static [Univ] {
        if self.0 == 0 {
            return &[];
        }
        let id = self.0 & LIST_INDEX_MASK;
        let (ptr, len) = BASE_LEVEL_LISTS.get();
        if id < len {
            return unsafe { *ptr.add(id as usize) };
        }
        Self::as_slice_slow(id)
    }

    #[cold]
    fn as_slice_slow(id: u32) -> &'static [Univ] {
        LEVEL_LISTS.with(|t| t.borrow().get(id))
    }

    #[inline]
    pub fn from_univs(levels: &[Univ]) -> Self {
        if levels.is_empty() {
            return Self::EMPTY;
        }
        let mut param_bit = 0u32;
        for &u in levels {
            param_bit |= u.0 & PARAM_BIT;
        }
        let id = LEVEL_LISTS.with(|t| t.borrow_mut().intern(levels));
        let len_bits = (levels.len().min(7) as u32) << LIST_LEN_SHIFT;
        Self(id | len_bits | param_bit)
    }
}

impl From<&[Univ]> for Levels {
    #[inline]
    fn from(levels: &[Univ]) -> Self {
        Self::from_univs(levels)
    }
}

impl From<Vec<Univ>> for Levels {
    #[inline]
    fn from(levels: Vec<Univ>) -> Self {
        Self::from_univs(&levels)
    }
}

impl From<Vec<Level>> for Levels {
    fn from(levels: Vec<Level>) -> Self {
        Self::from(levels.as_slice())
    }
}

impl From<&[Level]> for Levels {
    fn from(levels: &[Level]) -> Self {
        if levels.is_empty() {
            return Self::EMPTY;
        }
        let univs: Vec<Univ> = levels.iter().map(Level::to_univ).collect();
        Self::from_univs(&univs)
    }
}

impl std::ops::Deref for Levels {
    type Target = [Univ];

    #[inline]
    fn deref(&self) -> &[Univ] {
        self.as_slice()
    }
}

impl std::fmt::Debug for Levels {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.as_slice().fmt(f)
    }
}

pub(crate) type FrozenLevels = (Arc<LevelTable>, Arc<LevelListTable>);

pub(crate) fn freeze_levels() -> FrozenLevels {
    forget_made();
    BASE_LEVEL_NODES.set((std::ptr::null(), 0));
    BASE_LEVEL_LISTS.set((std::ptr::null(), 0));
    let nodes = LEVEL_NODES.with(|t| {
        let mut table = t.borrow_mut();
        if table.shared.is_some()
            && let Some(base) = table.base.clone()
        {
            // Already a layer every thread shares: freezing again changes
            // nothing.
            if base.base.is_none() {
                BASE_LEVEL_NODES.set((base.nodes.as_ptr(), base.nodes.len() as u32));
            }
            return base;
        }
        let mut frozen = std::mem::replace(&mut *table, LevelTable::new());
        frozen.layer = Some(Arc::new(SharedLayer::new(frozen.len())));
        let frozen = Arc::new(frozen);
        if frozen.base.is_none() {
            BASE_LEVEL_NODES.set((frozen.nodes.as_ptr(), frozen.nodes.len() as u32));
        }
        *table = LevelTable::overlay(frozen.clone());
        frozen
    });
    let lists = LEVEL_LISTS.with(|t| {
        let mut table = t.borrow_mut();
        if table.shared.is_some()
            && let Some(base) = table.base.clone()
        {
            if base.base.is_none() {
                BASE_LEVEL_LISTS.set((base.lists.as_ptr(), base.lists.len() as u32));
            }
            return base;
        }
        let mut frozen = std::mem::replace(&mut *table, LevelListTable::new());
        frozen.layer = Some(Arc::new(SharedLayer::new(frozen.len())));
        let frozen = Arc::new(frozen);
        if frozen.base.is_none() {
            BASE_LEVEL_LISTS.set((frozen.lists.as_ptr(), frozen.lists.len() as u32));
        }
        *table = LevelListTable::overlay(frozen.clone());
        frozen
    });
    (nodes, lists)
}

pub(crate) fn adopt_levels((nodes, lists): FrozenLevels) {
    forget_made();
    BASE_LEVEL_NODES.set((std::ptr::null(), 0));
    BASE_LEVEL_LISTS.set((std::ptr::null(), 0));
    let nodes_flat = if nodes.base.is_none() {
        (nodes.nodes.as_ptr(), nodes.nodes.len() as u32)
    } else {
        (std::ptr::null(), 0)
    };
    let lists_flat = if lists.base.is_none() {
        (lists.lists.as_ptr(), lists.lists.len() as u32)
    } else {
        (std::ptr::null(), 0)
    };
    LEVEL_NODES.with(|t| *t.borrow_mut() = LevelTable::overlay(nodes));
    LEVEL_LISTS.with(|t| *t.borrow_mut() = LevelListTable::overlay(lists));
    BASE_LEVEL_NODES.set(nodes_flat);
    BASE_LEVEL_LISTS.set(lists_flat);
}
