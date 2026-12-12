use super::expr::{Expr, ExprId, Node};

/// A growable array stored in fixed-size chunks: growing never copies, so a
/// table of hundreds of millions of entries needs no transient second copy,
/// and truncating gives whole chunks back.
struct Chunked<T> {
    chunks: Vec<Vec<T>>,
    /// Flat L1-friendly base pointers for every allocated chunk (never reallocate).
    ptrs: Vec<*const T>,
    len: usize,
}

// SAFETY: `ptrs` holds pointers into `chunks` whose buffers never reallocate.
unsafe impl<T: Send> Send for Chunked<T> {}
unsafe impl<T: Sync> Sync for Chunked<T> {}

const CHUNK_BITS: u32 = 16;
const CHUNK: usize = 1 << CHUNK_BITS;

impl<T> Default for Chunked<T> {
    fn default() -> Self {
        Self {
            chunks: Vec::new(),
            ptrs: Vec::new(),
            len: 0,
        }
    }
}

impl<T> Chunked<T> {
    #[inline(always)]
    fn get(&self, index: usize) -> &T {
        debug_assert!(index < self.len);
        unsafe {
            let chunk = *self.ptrs.get_unchecked(index >> CHUNK_BITS);
            &*chunk.add(index & (CHUNK - 1))
        }
    }

    #[cold]
    fn alloc_chunk(&mut self) {
        let chunk = Vec::with_capacity(CHUNK);
        let ptr = chunk.as_ptr();
        self.chunks.push(chunk);
        self.ptrs.push(ptr);
    }

    #[inline(always)]
    fn push(&mut self, value: T) {
        let off = self.len & (CHUNK - 1);
        let chunk_idx = self.len >> CHUNK_BITS;
        if off == 0 && chunk_idx == self.chunks.len() {
            self.alloc_chunk();
        }
        unsafe {
            let chunk = self.chunks.get_unchecked_mut(chunk_idx);
            chunk.as_mut_ptr().add(off).write(value);
            chunk.set_len(off + 1);
        }
        self.len += 1;
    }

    fn pop(&mut self) -> Option<T> {
        let value = self.chunks.get_mut((self.len.checked_sub(1)?) >> CHUNK_BITS)?.pop();
        self.len -= 1;
        value
    }

    /// Truncate to `new_len` in O(1) (only adjusting the last surviving chunk
    /// and dropping trailing chunks).
    fn truncate(&mut self, new_len: usize) {
        if new_len >= self.len {
            return;
        }
        let full_chunks = new_len >> CHUNK_BITS;
        let rem = new_len & (CHUNK - 1);
        let keep_chunks = if rem == 0 {
            full_chunks
        } else {
            full_chunks + 1
        };
        self.chunks.truncate(keep_chunks);
        self.ptrs.truncate(keep_chunks);
        if rem != 0 {
            self.chunks[full_chunks].truncate(rem);
        }
        self.len = new_len;
    }

    /// Give back the chunks past the end.
    fn shrink(&mut self) {
        let keep = self.len.div_ceil(CHUNK);
        self.chunks.truncate(keep);
        self.ptrs.truncate(keep);
    }
}

/// Hash-consed expression nodes with per-node metadata.
pub struct Arena {
    /// A frozen arena shared with other threads, holding the IDs below
    /// `base_len`; this one only holds newer nodes. Interning looks in the
    /// base first, so equal terms still get equal IDs.
    base: Option<std::sync::Arc<Arena>>,
    /// Cached pointer to `base.nodes.ptrs.as_ptr()` for 1-load base lookups.
    base_ptrs: *const *const Entry,
    base_len: usize,
    /// Nodes with their metadata, together so that one cache line has both.
    nodes: Chunked<Entry>,
    /// Open-addressing table (linear probing) of node IDs by hash, each with
    /// 32 bits of its hash so that most mismatches need not load the node
    /// (`slot`; 0 is empty). Nodes are only removed newest first, which
    /// undoes their insertions exactly, so removal just clears the slot.
    slots: Vec<u64>,
    /// The table never shrinks below this (`reserve`).
    reserved: usize,
    /// When true on a base arena, `intern` appends without hash-consing (used
    /// when loading large already-hash-consed exports whose base index would
    /// be dropped before parallel checking anyway).
    unindexed: bool,
    /// Start index in `nodes` for a temporary hash-consing window enabled over
    /// an otherwise unindexed base arena (e.g. during inline nested inductive
    /// checking).
    temp_start: usize,
}

// SAFETY: `base_ptrs` only points into the immutable `Arc<Arena>` stored in `base`.
unsafe impl Send for Arena {}
unsafe impl Sync for Arena {}

impl Default for Arena {
    fn default() -> Self {
        Self {
            base: None,
            base_ptrs: std::ptr::null(),
            base_len: 0,
            nodes: Chunked::default(),
            slots: Vec::new(),
            reserved: 0,
            unindexed: false,
            temp_start: 0,
        }
    }
}

/// Packed per-node metadata in 8 bytes so `Entry` stays 24 bytes:
/// - bits `0..23`: exact loose-bvar bitmask for indices `0..23`
/// - bit `23`: overflow flag (any loose bvar `>= 23`)
/// - bits `24..44`: `min(highest_bvar + 1, BVAR_SAT)` (0 if closed)
/// - bits `44..63`: `min(highest_local + 1, LOCAL_SAT)` (0 if none)
/// - bit `63`: `has_univ_param` (1 if any `Level::Param` occurs)
const BVAR_MASK_ALL: u64 = 0xFF_FFFF;
pub(crate) const BVAR_MASK_OVERFLOW: u32 = 1 << 23;
const BVAR_SHIFT: u32 = 24;
const BVAR_FIELD_MASK: u64 = 0xF_FFFF;
const BVAR_SAT: u64 = BVAR_FIELD_MASK;
const LOCAL_SHIFT: u32 = 44;
const LOCAL_FIELD_MASK: u64 = 0x7_FFFF;
const LOCAL_SAT: u64 = LOCAL_FIELD_MASK;
const UNIV_PARAM_BIT: u64 = 1u64 << 63;

struct Entry {
    node: Node,
    meta: u64,
}

const _: () = assert!(std::mem::size_of::<Entry>() == 24);
const _: () = assert!(!std::mem::needs_drop::<Entry>());

#[inline]
fn slot(id: ExprId, hash: u64) -> u64 {
    (hash << 32) | u64::from(id.raw())
}

#[inline]
fn slot_id(slot: u64) -> Option<ExprId> {
    ExprId::from_raw(slot as u32)
}

impl Arena {
    /// 32 well-mixed bits: linear probing uses the low ones.
    #[inline]
    fn hash(&self, node: &Node) -> u64 {
        const K: u64 = 0x517cc1b727220a95;
        let h = match node {
            Node::App(a, b) => {
                (1u64 ^ ((u64::from(a.raw()) << 32) | u64::from(b.raw()))).wrapping_mul(K)
            }
            Node::Lam(a, b) => {
                (2u64 ^ ((u64::from(a.raw()) << 32) | u64::from(b.raw()))).wrapping_mul(K)
            }
            Node::Pi(a, b) => {
                (3u64 ^ ((u64::from(a.raw()) << 32) | u64::from(b.raw()))).wrapping_mul(K)
            }
            Node::Const(name, levels) => {
                (4u64 ^ ((u64::from(name.raw()) << 32) | u64::from(levels.raw()))).wrapping_mul(K)
            }
            Node::Bvar(i) => (5u64 ^ (*i as u64).wrapping_mul(K)).wrapping_mul(K),
            Node::Sort(u) => (6u64 ^ u64::from(u.raw()).wrapping_mul(K)).wrapping_mul(K),
            Node::Let(a, b, c) => {
                let x = (7u64 ^ ((u64::from(a.raw()) << 32) | u64::from(b.raw()))).wrapping_mul(K);
                (x ^ u64::from(c.raw())).wrapping_mul(K)
            }
            Node::Proj(name, idx, s) => {
                let x = (8u64 ^ ((u64::from(name.raw()) << 32) | u64::from(*idx))).wrapping_mul(K);
                (x ^ u64::from(s.raw())).wrapping_mul(K)
            }
            Node::Local(i) => (9u64 ^ (*i as u64).wrapping_mul(K)).wrapping_mul(K),
            Node::Nat(n) => (10u64 ^ n.raw().wrapping_mul(K)).wrapping_mul(K),
            Node::String(s) => (11u64 ^ u64::from(s.raw()).wrapping_mul(K)).wrapping_mul(K),
            Node::ErasedProof => (12u64).wrapping_mul(K),
        };
        (h ^ (h >> 32)).wrapping_mul(0x9E37_79B9_7F4A_7C15) >> 32
    }

    #[inline]
    fn has_layer_child(&self, node: &Node) -> bool {
        let layer = |id: &ExprId| id.index() >= self.base_len;
        match node {
            Node::App(a, b) | Node::Lam(a, b) | Node::Pi(a, b) => layer(a) || layer(b),
            Node::Let(a, b, c) => layer(a) || layer(b) || layer(c),
            Node::Proj(_, _, a) => layer(a),
            _ => false,
        }
    }

    /// A new arena layered over `base`.
    pub fn overlay(base: std::sync::Arc<Arena>) -> Self {
        debug_assert!(base.base.is_none());
        let base_ptrs = base.nodes.ptrs.as_ptr();
        let base_len = base.checkpoint();
        Self {
            base_ptrs,
            base_len,
            base: Some(base),
            ..Self::default()
        }
    }

    /// Size the index for `nodes` nodes at once: growing it while loading a
    /// large export rewrites the whole table each time it doubles.
    pub fn reserve(&mut self, nodes: usize) {
        if self.unindexed {
            return;
        }
        let capacity = (nodes / 3 * 4 + 1).next_power_of_two();
        self.reserved = self.reserved.max(capacity);
        if capacity > self.slots.len() {
            self.rebuild(capacity);
        }
    }

    /// Disable hash-consing on this base arena (avoids allocating and randomly
    /// probing a multi-GB hash table during large export loading).
    pub fn disable_index(&mut self) {
        self.unindexed = true;
        self.temp_start = 0;
        self.slots = Vec::new();
        self.reserved = 0;
    }

    /// Temporarily enable hash-consing for nodes interned from the current end
    /// onward (used when inline inductive checking runs on an unindexed base
    /// arena so rebuilt terms are deduplicated without indexing the whole base).
    pub(crate) fn begin_temp_index(&mut self) -> bool {
        if self.unindexed && self.base.is_none() {
            self.temp_start = self.nodes.len;
            self.unindexed = false;
            self.slots.clear();
            self.reserved = 0;
            true
        } else {
            false
        }
    }

    /// End a temporary hash-consing window started by [`Self::begin_temp_index`].
    pub(crate) fn end_temp_index(&mut self, active: bool) {
        if active {
            self.unindexed = true;
            self.temp_start = 0;
            self.slots = Vec::new();
            self.reserved = 0;
        }
    }

    /// Drop the index that shares equal nodes, before freezing a large arena:
    /// it costs more memory than the sharing it would still find, and nodes
    /// equal to frozen ones are then built again on top, which is only less
    /// sharing.
    pub fn drop_index(&mut self) {
        self.slots = Vec::new();
    }

    /// The slot holding `node`, or the empty slot where it belongs.
    fn find(&self, node: &Node) -> (usize, Option<ExprId>) {
        self.find_hashed(node, self.hash(node))
    }

    #[inline]
    fn find_hashed(&self, node: &Node, hash: u64) -> (usize, Option<ExprId>) {
        if self.slots.is_empty() {
            return (0, None);
        }
        let mask = self.slots.len() - 1;
        let mut index = hash as usize & mask;
        loop {
            let entry = self.slots[index];
            match slot_id(entry) {
                None => return (index, None),
                Some(id) if entry >> 32 == hash && self.get(id) == node => {
                    return (index, Some(id));
                }
                Some(_) => index = (index + 1) & mask,
            }
        }
    }

    /// Rebuild the table with `capacity` slots, inserting in ID order so that
    /// removing newest first stays exact.
    fn rebuild(&mut self, capacity: usize) {
        // The slots keep each node's hash: collect them in ID order rather
        // than hashing every node again.
        let start = self.temp_start;
        let indexed = self.nodes.len.saturating_sub(start);
        let mut hashes = vec![0u32; indexed];
        let mut known = self.slots.iter().filter(|&&entry| entry != 0).count() == indexed;
        if known {
            for &entry in self.slots.iter().filter(|&&entry| entry != 0) {
                match slot_id(entry) {
                    Some(id) if id.raw() as usize > self.base_len + start => {
                        hashes[id.raw() as usize - 1 - self.base_len - start] =
                            (entry >> 32) as u32;
                    }
                    _ => known = false,
                }
            }
        }
        self.slots = vec![0; capacity];
        let mask = capacity - 1;
        for index in start..self.nodes.len {
            let id = ExprId::from_index(self.base_len + index);
            let hash = if known {
                u64::from(hashes[index - start])
            } else {
                self.hash(&self.nodes.get(index).node)
            };
            let mut at = hash as usize & mask;
            while self.slots[at] != 0 {
                at = (at + 1) & mask;
            }
            self.slots[at] = slot(id, hash);
        }
    }

    pub fn intern(&mut self, node: Node) -> ExprId {
        if self.unindexed && self.base.is_none() {
            crate::diag::count(crate::diag::Counter::InternMiss);
            let id = ExprId::from_index(self.base_len + self.nodes.len);
            let meta = self.compute_meta(&node);
            self.nodes.push(Entry { node, meta });
            return id;
        }
        let hash = self.hash(&node);
        // A node with a child of this layer cannot be in the base.
        if let Some(base) = &self.base
            && !self.has_layer_child(&node)
            && let (_, Some(id)) = base.find_hashed(&node, hash)
        {
            crate::diag::count(crate::diag::Counter::InternHit);
            return id;
        }
        let indexed = self.nodes.len.saturating_sub(self.temp_start);
        if (indexed + 1) * 4 > self.slots.len() * 3 {
            self.rebuild((self.slots.len() * 2).max(1 << 12));
        }
        let (at, found) = self.find_hashed(&node, hash);
        if let Some(id) = found {
            crate::diag::count(crate::diag::Counter::InternHit);
            return id;
        }
        crate::diag::count(crate::diag::Counter::InternMiss);
        let id = ExprId::from_index(self.base_len + self.nodes.len);
        let meta = self.compute_meta(&node);
        self.nodes.push(Entry { node, meta });
        self.slots[at] = slot(id, hash);
        id
    }

    #[inline]
    fn combine_meta(a: u64, b: u64) -> u64 {
        let mask = (a | b) & BVAR_MASK_ALL;
        let bv = ((a >> BVAR_SHIFT) & BVAR_FIELD_MASK).max((b >> BVAR_SHIFT) & BVAR_FIELD_MASK);
        let loc = ((a >> LOCAL_SHIFT) & LOCAL_FIELD_MASK).max((b >> LOCAL_SHIFT) & LOCAL_FIELD_MASK);
        let univ = (a | b) & UNIV_PARAM_BIT;
        mask | (bv << BVAR_SHIFT) | (loc << LOCAL_SHIFT) | univ
    }

    #[inline]
    fn under_binder_meta(m: u64) -> u64 {
        let mask_in = m & BVAR_MASK_ALL;
        let mask = (mask_in >> 1) | (mask_in & u64::from(BVAR_MASK_OVERFLOW));
        let bv_in = (m >> BVAR_SHIFT) & BVAR_FIELD_MASK;
        let bv = if bv_in == BVAR_SAT {
            BVAR_SAT
        } else {
            bv_in.saturating_sub(1)
        };
        mask | (bv << BVAR_SHIFT) | (m & ((LOCAL_FIELD_MASK << LOCAL_SHIFT) | UNIV_PARAM_BIT))
    }

    #[inline]
    fn compute_meta(&self, node: &Node) -> u64 {
        match node {
            Node::Bvar(index) => {
                let idx = *index;
                let mask = if idx < 23 {
                    1u64 << idx
                } else {
                    u64::from(BVAR_MASK_OVERFLOW)
                };
                let bv = ((idx as u64).saturating_add(1)).min(BVAR_SAT);
                mask | (bv << BVAR_SHIFT)
            }
            Node::Local(index) => {
                let loc = ((*index as u64).saturating_add(1)).min(LOCAL_SAT);
                loc << LOCAL_SHIFT
            }
            Node::Sort(u) => {
                if u.has_param() {
                    UNIV_PARAM_BIT
                } else {
                    0
                }
            }
            Node::Const(_, us) => {
                if us.has_param() {
                    UNIV_PARAM_BIT
                } else {
                    0
                }
            }
            Node::App(a, b) => Self::combine_meta(self.entry(*a).meta, self.entry(*b).meta),
            Node::Lam(a, b) | Node::Pi(a, b) => {
                Self::combine_meta(self.entry(*a).meta, Self::under_binder_meta(self.entry(*b).meta))
            }
            Node::Let(a, b, c) => Self::combine_meta(
                Self::combine_meta(self.entry(*a).meta, self.entry(*b).meta),
                Self::under_binder_meta(self.entry(*c).meta),
            ),
            Node::Proj(_, _, a) => self.entry(*a).meta,
            _ => 0,
        }
    }

    #[inline(always)]
    fn entry(&self, id: ExprId) -> &Entry {
        let index = id.index();
        if index < self.base_len {
            // SAFETY: `index < self.base_len` guarantees `base` is `Some` and
            // `base.nodes.ptrs[index >> CHUNK_BITS][index & (CHUNK - 1)]` is initialized.
            unsafe {
                let chunk = *self.base_ptrs.add(index >> CHUNK_BITS);
                &*chunk.add(index & (CHUNK - 1))
            }
        } else {
            self.nodes.get(index - self.base_len)
        }
    }

    pub fn checkpoint(&self) -> usize {
        self.base_len + self.nodes.len
    }

    /// Structural expression equality that works even when hash-consing is
    /// disabled (`disable_index()` / `drop_index()`). Fast-paths `a == b`.
    pub fn expr_eq(&self, a: ExprId, b: ExprId) -> bool {
        if a == b {
            return true;
        }
        let mut stack = vec![(a, b)];
        let mut seen: crate::hash::HashSet<(ExprId, ExprId)> = crate::hash::HashSet::default();
        let mut steps = 0usize;
        while let Some((x, y)) = stack.pop() {
            if x == y {
                continue;
            }
            steps += 1;
            if steps > 16 && !seen.insert((x, y)) {
                continue;
            }
            match (self.get(x), self.get(y)) {
                (Node::Bvar(i), Node::Bvar(j)) => {
                    if i != j {
                        return false;
                    }
                }
                (Node::Local(i), Node::Local(j)) => {
                    if i != j {
                        return false;
                    }
                }
                (Node::Sort(u), Node::Sort(v)) => {
                    if u != v {
                        return false;
                    }
                }
                (Node::Const(n, us), Node::Const(m, vs)) => {
                    if n != m || us != vs {
                        return false;
                    }
                }
                (Node::App(f1, a1), Node::App(f2, a2)) => {
                    stack.push((*a1, *a2));
                    stack.push((*f1, *f2));
                }
                (Node::Lam(d1, b1), Node::Lam(d2, b2))
                | (Node::Pi(d1, b1), Node::Pi(d2, b2)) => {
                    stack.push((*b1, *b2));
                    stack.push((*d1, *d2));
                }
                (Node::Let(t1, v1, b1), Node::Let(t2, v2, b2)) => {
                    stack.push((*b1, *b2));
                    stack.push((*v1, *v2));
                    stack.push((*t1, *t2));
                }
                (Node::Proj(n1, i1, e1), Node::Proj(n2, i2, e2)) => {
                    if n1 != n2 || i1 != i2 {
                        return false;
                    }
                    stack.push((*e1, *e2));
                }
                (Node::Nat(n1), Node::Nat(n2)) => {
                    if n1 != n2 {
                        return false;
                    }
                }
                (Node::String(s1), Node::String(s2)) => {
                    if s1 != s2 {
                        return false;
                    }
                }
                (Node::ErasedProof, Node::ErasedProof) => {}
                _ => return false,
            }
        }
        true
    }

    pub fn truncate(&mut self, size: usize) {
        let size = size.checked_sub(self.base_len).expect("cannot truncate a shared base");
        if self.unindexed || self.slots.is_empty() {
            self.nodes.truncate(size);
            self.temp_start = self.temp_start.min(size);
            return;
        }
        while self.nodes.len > size && self.nodes.len > self.temp_start {
            let newest = ExprId::from_index(self.base_len + self.nodes.len - 1);
            let (at, found) = self.find(self.get(newest));
            debug_assert_eq!(found, Some(newest));
            self.slots[at] = 0;
            self.nodes.pop();
        }
        if self.nodes.len > size {
            self.nodes.truncate(size);
            self.temp_start = size;
        }
        self.nodes.shrink();
        // A declaration that built many temporary nodes leaves the table
        // sized for all of them; shrink it once it is mostly empty.
        let indexed = self.nodes.len.saturating_sub(self.temp_start);
        let wanted = ((indexed + 1) * 2).next_power_of_two().max(1 << 12).max(self.reserved);
        if self.slots.len() > 4 * wanted {
            self.rebuild(wanted);
        }
    }

    #[inline]
    pub fn get(&self, id: ExprId) -> &Node {
        &self.entry(id).node
    }

    /// Issue a hardware prefetch for `id`'s `Entry` cache line (used to hide
    /// DRAM latency during `compute_meta` on multi-GB base arenas).
    #[inline(always)]
    pub(crate) fn prefetch_id(&self, id: ExprId) {
        let index = id.index();
        if self.base.is_none() && index < self.nodes.len {
            #[cfg(target_arch = "x86_64")]
            unsafe {
                let chunk = *self.nodes.ptrs.get_unchecked(index >> CHUNK_BITS);
                let ptr = chunk.add(index & (CHUNK - 1)) as *const i8;
                std::arch::x86_64::_mm_prefetch(ptr, std::arch::x86_64::_MM_HINT_T0);
            }
        }
    }

    /// Return the node and whether it is closed (no loose bound variables) in a
    /// single arena lookup.
    #[inline]
    pub(crate) fn node_and_closed(&self, id: ExprId) -> (&Node, bool) {
        let entry = self.entry(id);
        (&entry.node, (entry.meta & BVAR_MASK_ALL) == 0)
    }

    /// Return the node, whether it is closed, and whether it contains any
    /// universe parameters, in a single arena lookup.
    #[inline]
    pub(crate) fn node_closed_univ(&self, id: ExprId) -> (&Node, bool, bool) {
        let entry = self.entry(id);
        (
            &entry.node,
            (entry.meta & BVAR_MASK_ALL) == 0,
            (entry.meta & UNIV_PARAM_BIT) != 0,
        )
    }

    /// Exact loose-bvar bitmask for indices `0..23`, with `BVAR_MASK_OVERFLOW`
    /// (bit 23) set if any loose bvar `>= 23` may occur.
    #[inline]
    pub(crate) fn bvar_mask(&self, id: ExprId) -> u32 {
        (self.entry(id).meta & BVAR_MASK_ALL) as u32
    }

    /// Whether `id` contains any universe parameter (`Level::Param`).
    #[inline]
    pub(crate) fn has_univ_param(&self, id: ExprId) -> bool {
        (self.entry(id).meta & UNIV_PARAM_BIT) != 0
    }

    /// The head of an application spine and its number of arguments.
    pub(crate) fn application_shape(&self, mut id: ExprId) -> (ExprId, usize) {
        let mut arity = 0;
        while let Node::App(fun, _) = *self.get(id) {
            id = fun;
            arity += 1;
        }
        (id, arity)
    }

    #[inline]
    pub fn highest_bvar(&self, id: ExprId) -> Option<usize> {
        let b = (self.entry(id).meta >> BVAR_SHIFT) & BVAR_FIELD_MASK;
        if b == 0 {
            None
        } else if b == BVAR_SAT {
            Some(usize::MAX)
        } else {
            Some((b - 1) as usize)
        }
    }

    #[inline]
    pub(crate) fn highest_local(&self, id: ExprId) -> Option<usize> {
        let l = (self.entry(id).meta >> LOCAL_SHIFT) & LOCAL_FIELD_MASK;
        if l == 0 {
            None
        } else if l == LOCAL_SAT {
            Some(usize::MAX)
        } else {
            Some((l - 1) as usize)
        }
    }

    pub fn lower(&mut self, expr: Expr) -> ExprId {
        let node = match expr {
            Expr::Bvar { index } => Node::Bvar(index),
            Expr::Sort { level } => Node::Sort(level.into()),
            Expr::Const { name, levels } => Node::Const(name, levels.into()),
            Expr::App { fun, arg } => Node::App(self.lower(*fun), self.lower(*arg)),
            Expr::Lam { domain, body } => Node::Lam(self.lower(*domain), self.lower(*body)),
            Expr::Pi { domain, body } => Node::Pi(self.lower(*domain), self.lower(*body)),
            Expr::Let { ty, value, body } => {
                Node::Let(self.lower(*ty), self.lower(*value), self.lower(*body))
            }
        };
        self.intern(node)
    }
}
