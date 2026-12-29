//! The stores of values: memory, interning, and what a session keeps.

use super::*;

/// Where values are found. A value is mostly looked for soon after the
/// newest of the values that it is made of was made or found. So every 32
/// units of a store have a line of places for the first values whose newest
/// part lies there: it is in the processor's cache when that part is. A full
/// line leads to a block of more lines, one of which the hash tells. Values
/// that are made of no others are in the table of their store.
#[repr(C, align(64))]
pub(super) struct NearLine {
    /// Bits of the hash.
    tag: [u8; 12],
    /// Places in use; above bit 4 the block: log2 of its lines, above bit 9
    /// its first.
    n: u32,
    /// The value, and five more bits of the hash.
    id: [u32; 12],
}

const _: () = assert!(std::mem::size_of::<NearLine>() == 64);

const PLACES: u32 = 12;
const LINE_SHIFT: u32 = 5;
/// Lines in all blocks of a store, at most.
const BLOCK_LINES: u32 = 1 << 21;
/// The largest block has two to the power of this many.
const BLOCK_BITS: u32 = 18;

/// One of the two stores. A slot of the table is an id with five bits of
/// its hash above `ID_BITS`; 0 is free.
pub(super) struct Tier {
    tab: Vec<u32>,
    shift: u32,
    mask: u32,
    base_bits: u32,
    count: u32,
    grow_at: u32,
    blocks: *mut NearLine,
    nblocks: u32,
    /// Units in use: `first..n`; the memory may grow to `end`.
    first: u32,
    n: u32,
    end: u32,
}

impl Tier {
    fn new(first: u32, end: u32, base_bits: u32) -> Self {
        let mut t = Self {
            tab: Vec::new(),
            shift: 0,
            mask: 0,
            base_bits,
            count: 0,
            grow_at: 0,
            blocks: reserve(BLOCK_LINES as usize * 64).cast(),
            nblocks: 0,
            first,
            n: first,
            end,
        };
        t.table(base_bits);
        t
    }

    fn table(&mut self, bits: u32) {
        self.tab = vec![0; 1 << bits];
        self.shift = 32 - bits;
        self.mask = (1 << bits) - 1;
        self.count = 0;
        self.grow_at = ((1u64 << bits) * 5 / 8) as u32;
    }

    #[inline(always)]
    pub(super) fn used(&self) -> u32 {
        self.n - self.first
    }
}

/// A row without loose variables, under a substitution: its value and type.
#[repr(C)]
#[derive(Clone, Copy)]
pub(super) struct Shut {
    pub(super) key: u64,
    pub(super) val: u32,
    pub(super) typ: u32,
}

/// A row and the values that it reads (up to twelve, then zeros; the row;
/// the substitution): its value and its type, each 0 if not known.
#[repr(C, align(64))]
#[derive(Clone, Copy)]
pub(super) struct Loose {
    pub(super) key: [u32; 14],
    pub(super) val: u32,
    pub(super) typ: u32,
}

const _: () = assert!(std::mem::size_of::<Loose>() == 64);

/// What a cache entry is found by.
#[repr(C, align(8))]
#[derive(Clone, Copy)]
pub(super) struct Key(pub(super) [u32; 14]);

impl Key {
    #[inline(always)]
    fn halves(&self) -> [u64; 7] {
        // SAFETY: fourteen words of four bytes, aligned to eight.
        unsafe { std::mem::transmute(self.0) }
    }

    #[inline(always)]
    pub(super) fn place(&self) -> usize {
        let h = self.halves();
        let x = (h[0] ^ 0x9E37_79B9_7F4A_7C15).wrapping_mul(h[1] ^ 0xD6E8_FEB8_6659_FD93);
        let y = (h[2] ^ 0xC2B2_AE3D_27D4_EB4F).wrapping_mul(h[3] ^ 0x1656_67B1_9E37_79F9);
        let z = (h[4] ^ 0x27D4_EB2F_1656_67C5).wrapping_mul(h[5] ^ 0x85EB_CA77_C2B2_AE63);
        let s = x
            .wrapping_add(y.rotate_left(21))
            .wrapping_add(z.rotate_left(42))
            .wrapping_add(h[6].wrapping_mul(0xFF51_AFD7_ED55_8CCD));
        ((s ^ (s >> 29)).wrapping_mul(0x9E37_79B9_7F4A_7C15) >> (64 - LOOSE_BITS)) as usize
    }
}

impl Loose {
    #[inline(always)]
    pub(super) fn is(&self, key: &Key) -> bool {
        // SAFETY: the entry is aligned to 64 bytes and begins with its key.
        let e: &[u64; 7] = unsafe { &*(self.key.as_ptr().cast()) };
        let k = key.halves();
        ((e[0] ^ k[0])
            | (e[1] ^ k[1])
            | (e[2] ^ k[2])
            | (e[3] ^ k[3])
            | (e[4] ^ k[4])
            | (e[5] ^ k[5])
            | (e[6] ^ k[6]))
            == 0
    }

    /// Make the entry this key's own: neither value nor type is known.
    #[inline(always)]
    pub(super) fn take(&mut self, key: &Key) {
        self.key = key.0;
        self.val = 0;
        self.typ = 0;
    }
}

const MEM_BYTES: usize = (1 << ID_BITS) * 8;
const LINE_BYTES: usize = 64 << (ID_BITS - LINE_SHIFT);
const FRAME_CELLS: usize = 1 << 24;

/// Address space, zero when first read; no memory until it is touched.
fn reserve(bytes: usize) -> *mut u8 {
    #[cfg(target_os = "linux")]
    // SAFETY: an anonymous private mapping.
    unsafe {
        let p = libc::mmap(
            std::ptr::null_mut(),
            bytes,
            libc::PROT_READ | libc::PROT_WRITE,
            libc::MAP_PRIVATE | libc::MAP_ANONYMOUS | libc::MAP_NORESERVE,
            -1,
            0,
        );
        assert!(p != libc::MAP_FAILED, "no address space for the checker's values");
        p.cast()
    }
    #[cfg(not(target_os = "linux"))]
    // SAFETY: a non-zero size and a valid alignment.
    unsafe {
        let p = std::alloc::alloc_zeroed(std::alloc::Layout::from_size_align(bytes, 4096).unwrap());
        assert!(!p.is_null());
        p
    }
}

fn release(p: *mut u8, bytes: usize) {
    #[cfg(target_os = "linux")]
    // SAFETY: a mapping made by `reserve`.
    unsafe {
        libc::munmap(p.cast(), bytes);
    }
    #[cfg(not(target_os = "linux"))]
    // SAFETY: allocated by `reserve` with this layout.
    unsafe {
        std::alloc::dealloc(p, std::alloc::Layout::from_size_align(bytes, 4096).unwrap());
    }
}

/// Give the memory of whole pages in the range back; they read as zero.
fn renew(p: *mut u8, bytes: usize) {
    #[cfg(target_os = "linux")]
    // SAFETY: inside a mapping made by `reserve`.
    unsafe {
        let lo = (p as usize).next_multiple_of(4096);
        let hi = (p as usize + bytes) & !4095;
        if hi > lo {
            libc::madvise(lo as *mut libc::c_void, hi - lo, libc::MADV_DONTNEED);
            // What is left at the ends.
            std::ptr::write_bytes(p, 0, lo - p as usize);
            std::ptr::write_bytes(hi as *mut u8, 0, p as usize + bytes - hi);
            return;
        }
        std::ptr::write_bytes(p, 0, bytes);
    }
    #[cfg(not(target_os = "linux"))]
    // SAFETY: inside an allocation made by `reserve`.
    unsafe {
        std::ptr::write_bytes(p, 0, bytes);
    }
}

/// The lowest address this thread's stack may be used down to.
pub(super) fn stack_floor() -> usize {
    thread_local! {
        static FLOOR: usize = {
            let here = 0u8;
            let sp = std::ptr::addr_of!(here) as usize;
            #[cfg(target_os = "linux")]
            // SAFETY: the attributes are initialized by `pthread_getattr_np`
            // before they are read.
            unsafe {
                let mut attr: libc::pthread_attr_t = std::mem::zeroed();
                let mut floor = sp.saturating_sub(1 << 20);
                if libc::pthread_getattr_np(libc::pthread_self(), &mut attr) == 0 {
                    let mut addr = std::ptr::null_mut();
                    let mut size = 0;
                    if libc::pthread_attr_getstack(&attr, &mut addr, &mut size) == 0 {
                        let low = addr as usize;
                        // A quarter of the stack stays for whoever comes next.
                        floor = low + (sp.saturating_sub(low) / 4).max(256 << 10);
                    }
                    libc::pthread_attr_destroy(&mut attr);
                }
                floor
            }
            #[cfg(not(target_os = "linux"))]
            {
                sp.saturating_sub(1 << 20)
            }
        };
    }
    FLOOR.with(|f| *f)
}

#[inline(always)]
fn mum(a: u64, b: u64) -> u64 {
    let p = u128::from(a) * u128::from(b);
    (p as u64) ^ ((p >> 64) as u64)
}

/// The hash of a record with first word `w` and `k` words at `q`: four can
/// be read there, and what is not of the record is zero.
#[inline(always)]
unsafe fn hash_words(w: u32, q: *const u64, k: u32) -> u32 {
    unsafe {
        let a = mum(*q ^ 0x9E37_79B9_7F4A_7C15, *q.add(1) ^ 0xD6E8_FEB8_6659_FD93 ^ u64::from(w));
        let b = mum(*q.add(2) ^ 0xC2B2_AE3D_27D4_EB4F, *q.add(3) ^ 0x1656_67B1_9E37_79F9);
        let mut h = a ^ b.rotate_left(23);
        let mut i = 4;
        while i < k {
            h = mum(h ^ *q.add(i as usize), 0x27D4_EB2F_1656_67C5);
            i += 1;
        }
        (h ^ (h >> 32)) as u32
    }
}

impl Drop for Fk {
    fn drop(&mut self) {
        release(self.mem.cast(), MEM_BYTES);
        release(self.lines.cast(), LINE_BYTES);
        for t in &self.tier {
            release(t.blocks.cast(), BLOCK_LINES as usize * 64);
        }
        release(self.fbase.cast(), FRAME_CELLS * 4);
        release(self.shut.cast(), std::mem::size_of::<Shut>() << SHUT_BITS);
        release(self.loose.cast(), std::mem::size_of::<Loose>() << LOOSE_BITS);
    }
}

impl Fk {
    pub(super) fn new() -> Self {
        let mem: *mut u64 = reserve(MEM_BYTES).cast();
        let fbase: *mut V = reserve(FRAME_CELLS * 4).cast();
        // SAFETY: inside the mapping.
        let fend = unsafe { fbase.add(FRAME_CELLS - 16) };
        let mut fk = Self {
            k: std::ptr::null_mut(),
            words: std::ptr::null(),
            metas: std::ptr::null(),
            nflat: 0,
            nrows: 0,
            mem,
            lines: reserve(LINE_BYTES).cast(),
            // Below the first: "none" and the placeholder.
            tier: [Tier::new(8, OPEN, 16), Tier::new(OPEN, 1 << ID_BITS, 14)],
            fsp: fend,
            fbase,
            fend,
            stack_floor: 0,
            subs: Vec::new(),
            sub_ids: HashMap::default(),
            lvc: vec![LevelSlot::default(); 1 << LEVEL_BITS].into_boxed_slice(),
            llc: vec![LevelSlot::default(); 1 << LIST_BITS].into_boxed_slice(),
            canon: Vec::new(),
            canon_lists: Vec::new(),
            univ_eq: HashMap::default(),
            shut: reserve(std::mem::size_of::<Shut>() << SHUT_BITS).cast(),
            loose: reserve(std::mem::size_of::<Loose>() << LOOSE_BITS).cast(),
            cvc: vec![ConstSlot { key: u64::MAX, val: 0 }; 1 << CONST_BITS].into_boxed_slice(),
            infos: vec![InfoSlot::default(); 1 << INFO_BITS].into_boxed_slice(),
            eq_last: vec![0; 1 << EQUAL_BITS].into_boxed_slice(),
            eq_yes: [HashMap::default(), HashMap::default()],
            eq_no: HashMap::default(),
            eq_out: HashMap::default(),
            unit_like: [HashMap::default(), HashMap::default()],
            open_ty: Vec::new(),
            lcount: HashMap::default(),
            stk: Vec::new(),
            gathered: Box::new([0; 40]),
            wide: vec![eval::WideSlot::default(); 1 << 12],
            wide_n: 0,
            fars: vec![0],
            wide_stk: Vec::new(),
            seen_wide: vec![0; 1 << 12].into_boxed_slice(),
            reps: std::ptr::null(),
            slab: std::ptr::null(),
            ncopy: 0,
            kept: 0,
            copy_stk: Vec::new(),
            field_rows: vec![reduce::FieldRow::default(); reduce::FIELD_ROWS].into_boxed_slice(),
            has_string: None,
            #[cfg(feature = "profile")]
            cnt: [0; C::N as usize],
            left_out: 0,
            shown: 0,
            steps: 0,
            step_limit: std::env::var("AITP_FK_STEPS")
                .ok()
                .and_then(|s| s.parse().ok())
                .unwrap_or(1 << 26),
            step_stop: u64::MAX,
            step_hard: u64::MAX,
            probing: false,
            cut: false,
            probe: ProbeBudget { limit: ProbeBudget::START, lost: 0, inside: 0 },
            closed_limit: 3 << 20,
            open_limit: 3 << 18,
            limit_seen: 0,
            names: None,
            has_nat: false,
            format_v32: false,
            why: "",
        };
        if let Some(s) = std::env::var("AITP_FK_VALUES").ok().and_then(|s| s.parse::<u32>().ok()) {
            fk.closed_limit = s;
            fk.open_limit = (s / 4).max(1);
        }
        fk.reset_session();
        fk
    }

    // -----------------------------------------------------------------------
    // Records.

    #[inline(always)]
    pub(super) fn at(&self, v: V) -> &Val {
        debug_assert!(v == PH || self.is_live(v), "value {v}");
        // SAFETY: a value is where a record begins.
        unsafe { &*self.mem.add(v as usize).cast() }
    }

    #[inline(always)]
    pub(super) fn at_mut(&mut self, v: V) -> &mut Val {
        debug_assert!(v == PH || self.is_live(v), "value {v}");
        // SAFETY: as in `at`.
        unsafe { &mut *self.mem.add(v as usize).cast() }
    }

    fn is_live(&self, v: V) -> bool {
        let t = &self.tier[usize::from(v >= OPEN)];
        v >= t.first && v < t.n
    }

    #[inline(always)]
    pub(super) fn tag(&self, v: V) -> u32 {
        self.at(v).w & 15
    }

    #[inline(always)]
    pub(super) fn is_open(v: V) -> bool {
        v & OPEN != 0
    }

    #[inline(always)]
    pub(super) fn is_const(&self, v: V, name: u32) -> bool {
        let n = self.at(v);
        n.w & 15 == T_CONST && n.a == name
    }

    /// The constant without universe levels.
    #[inline(always)]
    pub(super) fn is_const0(&self, v: V, name: u32) -> bool {
        let n = self.at(v);
        n.w & 15 == T_CONST && n.a == name && n.b == 0
    }

    #[inline(always)]
    pub(super) fn is_pi(&self, v: V) -> bool {
        let t = self.tag(v);
        t == T_PI || t == T_PILAM
    }

    #[inline(always)]
    pub(super) fn head(&self, v: V) -> V {
        let n = self.at(v);
        if n.w & 15 == T_APP { n.a } else { v }
    }

    #[inline(always)]
    pub(super) fn nargs(&self, v: V) -> u32 {
        let n = self.at(v);
        if n.w & 15 == T_APP { n.w >> SUB_SHIFT } else { 0 }
    }

    /// What follows the first word of what a value is made of: an
    /// application's arguments, last first, or what a closure keeps.
    #[inline(always)]
    pub(super) fn rest(&self, v: V) -> *const V {
        // SAFETY: inside the record.
        unsafe { self.mem.add(v as usize).cast::<u32>().add(7) }
    }

    /// Argument `i` of an application, counted from the first.
    #[inline(always)]
    pub(super) fn arg(&self, v: V, i: u32) -> V {
        let n = self.at(v).w >> SUB_SHIFT;
        debug_assert!(self.tag(v) == T_APP && i < n);
        // SAFETY: an application has `n` arguments.
        unsafe { *self.rest(v).add((n - 1 - i) as usize) }
    }

    /// A constant's levels.
    #[inline(always)]
    pub(super) fn lvls(&self, c: V) -> Levels {
        Levels::from_raw(self.at(c).b)
    }

    /// What a constant's declaration tells about its applications.
    #[inline(always)]
    pub(super) fn info(&self, c: V) -> u64 {
        debug_assert!(self.tag(c) == T_CONST);
        // SAFETY: the second word of a constant's record.
        unsafe { *self.mem.add(c as usize + 4) }
    }

    /// The last word of a constant's record: `(c0, c1)`.
    #[inline(always)]
    pub(super) fn kind(&self, c: V) -> (u32, u32) {
        debug_assert!(self.tag(c) == T_CONST);
        // SAFETY: the third word of a constant's record.
        let w = unsafe { *self.mem.add(c as usize + 5) };
        (w as u32, (w >> 32) as u32)
    }

    #[inline(always)]
    pub(super) fn field(&self, v: V) -> u32 {
        self.at(v).w >> SUB_SHIFT
    }

    /// What is known of a closed value must not mention an opened binder:
    /// it would outlive it.
    #[inline(always)]
    pub(super) fn keep(&mut self, of: V, known: V) -> R<V> {
        if known & !of & OPEN != 0 {
            fail!(self, "a closed value led to an open one");
        }
        Ok(known)
    }

    /// How many words of 8 bytes follow the head of a value's record.
    pub(super) fn words(&self, v: V) -> u32 {
        let n = self.at(v);
        match n.w & 15 {
            T_APP => ((n.w >> SUB_SHIFT) + 2) / 2,
            T_CONST => 4,
            T_LAM | T_PI | T_PILAM | T_RUN => (self.captured(n.a) + 2) / 2,
            _ => 1,
        }
    }

    // -----------------------------------------------------------------------
    // Interning.

    #[inline(always)]
    fn is_value(&self, id: V, w: u32, q: *const u64, k: u32) -> bool {
        // SAFETY: `id` is a record, and `q` has `k` words.
        unsafe {
            let r = self.mem.add(id as usize);
            if *r.cast::<u32>() != w {
                return false;
            }
            for i in 0..k as usize {
                if *r.add(3 + i) != *q.add(i) {
                    return false;
                }
            }
            true
        }
    }

    #[inline(always)]
    fn add_value(&mut self, t: usize, w: u32, q: *const u64, k: u32) -> R<V> {
        count!(self, InternNew);
        let tier = &mut self.tier[t];
        if tier.n + 3 + k > tier.end {
            fail!(self, "too many values");
        }
        let id = tier.n;
        tier.n = id + 3 + k;
        // SAFETY: the units from `id` on are free, and `q` has `k` words.
        unsafe {
            let r = self.mem.add(id as usize);
            *r = u64::from(w);
            *r.add(1) = 0;
            *r.add(2) = 0;
            for i in 0..k as usize {
                *r.add(3 + i) = *q.add(i);
            }
        }
        Ok(id)
    }

    /// The tag is made of the hash's bits 5 to 12, the place in a block of
    /// those from bit 13 on, and the lowest five go with the value.
    #[inline(always)]
    fn find_near(&self, line: *const NearLine, h: u32, w: u32, q: *const u64, k: u32) -> V {
        // SAFETY: a line of this store.
        unsafe {
            let l = &*line;
            let used = (1u32 << (l.n & 15)) - 1;
            let mut m = Self::which(line, (h >> 5) as u8) & used;
            while m != 0 {
                let s = l.id[m.trailing_zeros() as usize];
                if (s ^ (h << ID_BITS)) >> ID_BITS == 0 && self.is_value(s & ID_MASK, w, q, k) {
                    return s & ID_MASK;
                }
                m &= m - 1;
            }
        }
        0
    }

    /// Which of a line's twelve tags are `t`.
    #[inline(always)]
    unsafe fn which(line: *const NearLine, t: u8) -> u32 {
        #[cfg(target_arch = "x86_64")]
        unsafe {
            use std::arch::x86_64::{_mm_cmpeq_epi8, _mm_loadu_si128, _mm_movemask_epi8, _mm_set1_epi8};
            let tags = _mm_loadu_si128(line.cast());
            _mm_movemask_epi8(_mm_cmpeq_epi8(tags, _mm_set1_epi8(t as i8))) as u32 & 0xFFF
        }
        #[cfg(not(target_arch = "x86_64"))]
        unsafe {
            let l = &*line;
            let mut m = 0;
            for i in 0..12 {
                m |= u32::from(l.tag[i] == t) << i;
            }
            m
        }
    }

    #[inline(always)]
    unsafe fn put_near(line: *mut NearLine, h: u32, id: V) {
        unsafe {
            let l = &mut *line;
            let n = (l.n & 15) as usize;
            l.tag[n] = (h >> 5) as u8;
            l.id[n] = id | h << ID_BITS;
            l.n += 1;
        }
    }

    #[inline(always)]
    fn block_line(&self, t: usize, n: u32, h: u32) -> *mut NearLine {
        let i = (n >> 9) + ((h >> 13) & ((1 << ((n >> 4) & 31)) - 1));
        // SAFETY: the block lies inside the store's blocks.
        unsafe { self.tier[t].blocks.add(i as usize) }
    }

    /// The value with the first word `w` whose record goes on with the `k`
    /// words at `q`, where four can be read and what is not of the record is
    /// zero. `newest` is the greatest id among the values that it is made of,
    /// or 0.
    #[inline(always)]
    pub(super) fn intern(&mut self, w: u32, q: *const u64, k: u32, newest: V) -> R<V> {
        count!(self, Intern);
        let t = usize::from(newest >= OPEN);
        // SAFETY: the caller's promise about `q`.
        let h = unsafe { hash_words(w, q, k) };
        if newest <= PH {
            return self.intern_far(t, h, w, q, k);
        }
        // SAFETY: every unit of the stores has a line.
        let line = unsafe { self.lines.add((newest >> LINE_SHIFT) as usize) };
        let id = self.find_near(line, h, w, q, k);
        if id != 0 {
            return Ok(id);
        }
        // SAFETY: as above.
        if unsafe { (*line).n } >= PLACES {
            return self.intern_block(t, line, h, w, q, k);
        }
        let id = self.add_value(t, w, q, k)?;
        // SAFETY: the line has a free place.
        unsafe { Self::put_near(line, h, id) };
        Ok(id)
    }

    /// The line is full, and does not have the value.
    #[inline(never)]
    fn intern_block(&mut self, t: usize, line: *mut NearLine, h: u32, w: u32, q: *const u64, k: u32) -> R<V> {
        loop {
            // SAFETY: a line of this store.
            let n = unsafe { (*line).n };
            if n >> 4 != 0 {
                let b = self.block_line(t, n, h);
                let id = self.find_near(b, h, w, q, k);
                if id != 0 {
                    return Ok(id);
                }
                // SAFETY: a line of the block.
                if unsafe { (*b).n } < PLACES {
                    let id = self.add_value(t, w, q, k)?;
                    // SAFETY: the line has a free place.
                    unsafe { Self::put_near(b, h, id) };
                    return Ok(id);
                }
            }
            if !self.larger_block(t, line) {
                return self.intern_far(t, h, w, q, k);
            }
        }
    }

    /// A block for the line, or one of four times as many lines in place of
    /// the one it has: what was in one line goes to four.
    #[inline(never)]
    fn larger_block(&mut self, t: usize, line: *mut NearLine) -> bool {
        // SAFETY: the lines are this store's.
        unsafe {
            let had = (*line).n;
            let bits = ((had >> 4) & 31) + 2;
            let lines = 1u32 << bits;
            if bits > BLOCK_BITS || self.tier[t].nblocks + lines > BLOCK_LINES {
                return false;
            }
            let first = self.tier[t].nblocks;
            let to = self.tier[t].blocks.add(first as usize);
            for i in 0..lines as usize {
                (*to.add(i)).n = 0;
            }
            (*line).n = (had & 15) | bits << 4 | first << 9;
            self.tier[t].nblocks += lines;
            if had >> 4 == 0 {
                return true;
            }
            let from = self.tier[t].blocks.add((had >> 9) as usize);
            let now = (*line).n;
            for i in 0..(lines / 4) as usize {
                let l = &*from.add(i);
                for j in 0..(l.n & 15) as usize {
                    let id = l.id[j] & ID_MASK;
                    let h = self.hash_of(id);
                    let b = self.block_line(t, now, h);
                    if (*b).n >= PLACES {
                        // Cannot be told from a value that is not there:
                        // it goes to the table.
                        self.put_far(t, h, id);
                    } else {
                        Self::put_near(b, h, id);
                    }
                }
            }
            true
        }
    }

    #[inline(never)]
    fn intern_far(&mut self, t: usize, h: u32, w: u32, q: *const u64, k: u32) -> R<V> {
        let hbits = h << ID_BITS;
        let tier = &self.tier[t];
        let mut i = h >> tier.shift;
        loop {
            let s = tier.tab[i as usize];
            if s == 0 {
                break;
            }
            if (s ^ hbits) >> ID_BITS == 0 && self.is_value(s & ID_MASK, w, q, k) {
                return Ok(s & ID_MASK);
            }
            i = (i + 1) & tier.mask;
        }
        let id = self.add_value(t, w, q, k)?;
        self.put_far(t, h, id);
        Ok(id)
    }

    fn put_far(&mut self, t: usize, h: u32, id: V) {
        let tier = &mut self.tier[t];
        let mut i = h >> tier.shift;
        while tier.tab[i as usize] != 0 {
            i = (i + 1) & tier.mask;
        }
        tier.tab[i as usize] = id | h << ID_BITS;
        tier.count += 1;
        if tier.count > tier.grow_at {
            self.grow_tab(t);
        }
    }

    #[inline(never)]
    fn grow_tab(&mut self, t: usize) {
        let bits = 32 - self.tier[t].shift;
        let old = std::mem::take(&mut self.tier[t].tab);
        let count = self.tier[t].count;
        self.tier[t].table(bits + 1);
        self.tier[t].count = count;
        for s in old {
            if s == 0 {
                continue;
            }
            let h = self.hash_of(s & ID_MASK);
            let tier = &mut self.tier[t];
            let mut i = h >> tier.shift;
            while tier.tab[i as usize] != 0 {
                i = (i + 1) & tier.mask;
            }
            tier.tab[i as usize] = s;
        }
    }

    /// A constant is found by its name and levels alone: what else its
    /// record holds follows from them.
    #[inline(always)]
    fn const_hash(first: u64) -> u32 {
        let q = [first, 0, 0, 0];
        // SAFETY: four words.
        unsafe { hash_words(T_CONST, q.as_ptr(), 1) }
    }

    fn hash_of(&self, v: V) -> u32 {
        let n = self.at(v);
        // SAFETY: a record has as many words as `words` says.
        unsafe {
            let r = self.mem.add(v as usize + 3);
            if n.w & 15 == T_CONST {
                return Self::const_hash(*r);
            }
            let k = self.words(v);
            if k >= 4 {
                return hash_words(n.w, r, k);
            }
            let mut q = [0u64; 4];
            for i in 0..k as usize {
                q[i] = *r.add(i);
            }
            hash_words(n.w, q.as_ptr(), k)
        }
    }

    #[inline(always)]
    pub(super) fn intern1(&mut self, w: u32, a: u32, b: u32, newest: V) -> R<V> {
        let q = [u64::from(a) | u64::from(b) << 32, 0, 0, 0];
        self.intern(w, q.as_ptr(), 1, newest)
    }

    // -----------------------------------------------------------------------
    // The kinds of values.

    #[inline(always)]
    pub(super) fn mk_sort(&mut self, u: Univ) -> R<V> {
        self.intern1(T_SORT, u.raw(), 0, 0)
    }

    #[inline(always)]
    pub(super) fn mk_const(&mut self, name: u32, levels: u32) -> R<V> {
        let key = u64::from(name) << 32 | u64::from(levels);
        let s = self.cvc[spot(key, CONST_BITS)];
        if s.key == key {
            return Ok(s.val);
        }
        self.mk_const_miss(name, levels)
    }

    #[inline(never)]
    fn mk_const_miss(&mut self, name: u32, levels: u32) -> R<V> {
        count!(self, ConstMiss);
        let first = u64::from(name) | u64::from(levels) << 32;
        let key = u64::from(name) << 32 | u64::from(levels);
        let h = Self::const_hash(first);
        let hbits = h << ID_BITS;
        let tier = &self.tier[0];
        let mut i = h >> tier.shift;
        loop {
            let s = tier.tab[i as usize];
            if s == 0 {
                break;
            }
            let id = s & ID_MASK;
            // SAFETY: a record's first content word.
            if (s ^ hbits) >> ID_BITS == 0
                && self.tag(id) == T_CONST
                && unsafe { *self.mem.add(id as usize + 3) } == first
            {
                self.cvc[spot(key, CONST_BITS)] = ConstSlot { key, val: id };
                return Ok(id);
            }
            i = (i + 1) & tier.mask;
        }
        // A new one: what its declaration says. Only one that the
        // declaration being checked may see.
        count!(self, ConstNew);
        let n = Name::from_raw(name);
        let ls = Levels::from_raw(levels);
        let Some(fc) = self.k().fast_const(n) else { fail!(self, "unknown constant") };
        let fc = *fc;
        if fc.flags & (FLAG_UNSAFE | FLAG_PARTIAL) != 0 {
            fail!(self, "unsafe constant");
        }
        if fc.params.len() != ls.len() {
            fail!(self, "universe level count mismatch");
        }
        let mut w = T_CONST;
        let (mut c0, mut c1, mut c2, mut c3) = (0u32, 0u32, 0u32, 0u32);
        if let Some(value) = fc.value
            && fc.flags & FLAG_HAS_VALUE != 0
        {
            w |= F_DELTA;
            c0 = fc.height;
            if value.raw() <= self.nrows {
                (c1, c2, c3) = self.field_fn(value.raw());
            }
        } else if fc.flags & (FLAG_RECURSOR | FLAG_QUOTIENT) != 0 {
            w |= F_CORE;
        } else if fc.flags & FLAG_INDUCTIVE != 0 {
            w |= F_FORMER;
        } else if let Some(c) = self.k().h_ctor_uncached(n)
            && c.params < 1 << 15
            && c.fields < 1 << 16
        {
            c0 = c.induct.raw();
            c1 = CK_CTOR | c.params | c.fields << 15;
        }
        if self.has_nat && ls.is_empty() {
            if let Some(op) = fc.native_op
                && w & F_DELTA != 0
            {
                w |= F_NAT | (op as u32 + 1) << SUB_SHIFT;
            } else if c1 & CK_CTOR != 0 && name == self.names().succ {
                w |= F_NAT | reduce::OP_SUCC << SUB_SHIFT;
            }
        }
        let ci = self.const_info(n, &fc);
        let q = [
            first,
            ci,
            u64::from(c0) | u64::from(c1) << 32,
            u64::from(c2) | u64::from(c3) << 32,
        ];
        let v = self.add_value(0, w, q.as_ptr(), 4)?;
        self.put_far(0, h, v);
        self.cvc[spot(key, CONST_BITS)] = ConstSlot { key, val: v };
        Ok(v)
    }

    /// The arguments are last first.
    #[inline(always)]
    pub(super) fn mk_app(&mut self, h: V, args: *const V, n: u32) -> R<V> {
        if n == 0 {
            return Ok(h);
        }
        if self.tag(h) == T_LAM {
            return self.apply(h, args, n);
        }
        self.mk_app_value(h, args, n)
    }

    #[inline(never)]
    fn mk_app_value(&mut self, mut h: V, args: *const V, n: u32) -> R<V> {
        // An application never heads an application: the runs are joined.
        let (mut hn, mut hs) = (0u32, std::ptr::null());
        if self.tag(h) == T_APP {
            hn = self.nargs(h);
            hs = self.rest(h);
            h = self.at(h).a;
        }
        let total = hn + n;
        if total > SUB_MAX {
            fail!(self, "too many arguments");
        }
        let word = T_APP | (self.at(h).w & F_HEAD) | total << SUB_SHIFT;
        let mut small = [0u64; 16];
        let mut big: Vec<u64>;
        let p: *mut u32 = if total <= 24 {
            small.as_mut_ptr().cast()
        } else {
            big = vec![0u64; total as usize / 2 + 5];
            big.as_mut_ptr().cast()
        };
        let mut newest = h;
        // SAFETY: `p` has room for the head and all arguments, `args` has
        // `n` values and `hs` has `hn`.
        unsafe {
            *p = h;
            for i in 0..n as usize {
                let x = *args.add(i);
                *p.add(1 + i) = x;
                newest = newest.max(x);
            }
            for i in 0..hn as usize {
                let x = *hs.add(i);
                *p.add(1 + n as usize + i) = x;
                newest = newest.max(x);
            }
        }
        self.intern(word, p.cast(), (total + 2) / 2, newest)
    }

    pub(super) fn mk_app1(&mut self, h: V, a: V) -> R<V> {
        let args = [a];
        self.mk_app(h, args.as_ptr(), 1)
    }

    /// The same with the arguments first first.
    pub(super) fn mk_app_fwd(&mut self, h: V, args: &[V]) -> R<V> {
        let mut rev = [0u32; 16];
        if args.len() <= 16 {
            for (i, &x) in args.iter().enumerate() {
                rev[args.len() - 1 - i] = x;
            }
            return self.mk_app(h, rev.as_ptr(), args.len() as u32);
        }
        let rev: Vec<V> = args.iter().rev().copied().collect();
        self.mk_app(h, rev.as_ptr(), rev.len() as u32)
    }

    #[inline(always)]
    pub(super) fn mk_proj(&mut self, sname: u32, idx: u32, s: V) -> R<V> {
        if idx > SUB_MAX {
            fail!(self, "projection index too large");
        }
        // Of a constructor's application the field itself. Proofs can wait.
        let n = self.at(s);
        if n.w & (15 | F_HEAD) == T_APP && self.tag(n.a) == T_CONST && self.info(n.a) & CI_DATA != 0 {
            if let Some(r) = self.reduce_proj_core(s, sname, idx) {
                self.left_out += 1;
                return Ok(r);
            }
        }
        self.intern1(T_PROJ | F_CORE | idx << SUB_SHIFT, sname, s, s)
    }

    /// Open in any case.
    pub(super) fn mk_local(&mut self, k: u32, ty: V) -> R<V> {
        let newest = if ty > OPEN { ty } else { self.tier[1].first };
        self.intern1(T_LOCAL, k, ty, newest)
    }

    #[inline(always)]
    pub(super) fn mk_nat(&mut self, n: NatLit) -> R<V> {
        self.intern1(T_NAT, n.raw() as u32, (n.raw() >> 32) as u32, 0)
    }

    #[inline(always)]
    pub(super) fn nat_of(&self, v: V) -> NatLit {
        let n = self.at(v);
        NatLit::from_raw(u64::from(n.a) | u64::from(n.b) << 32)
    }

    // -----------------------------------------------------------------------
    // Sessions.

    fn clear_tier(&mut self, t: usize) {
        let (first, n) = (self.tier[t].first, self.tier[t].n);
        // The lines for values whose newest part is one of the units in use,
        // and at least one: that of `first` is looked at before there is any.
        let lo = (first >> LINE_SHIFT) as usize;
        let hi = ((n.max(first + 1) - 1) >> LINE_SHIFT) as usize + 1;
        // SAFETY: inside the lines' mapping.
        let lines = unsafe { self.lines.add(lo) };
        if (n - first) as usize * 8 > 64 << 20 {
            // One declaration made it large: give the memory back.
            // SAFETY: inside the mappings.
            renew(unsafe { self.mem.add(first as usize) }.cast(), (n - first) as usize * 8);
            renew(lines.cast(), (hi - lo) * 64);
        } else {
            // SAFETY: inside the lines' mapping.
            unsafe { std::ptr::write_bytes(lines, 0, hi - lo) };
        }
        let tier = &mut self.tier[t];
        tier.n = tier.first;
        tier.nblocks = 0;
        if 32 - tier.shift > tier.base_bits + 2 {
            let bits = tier.base_bits;
            tier.table(bits);
        } else {
            tier.tab.fill(0);
            tier.count = 0;
        }
    }

    fn clear_open_caches(&mut self) {
        self.eq_last.fill(0);
        // SAFETY: the cache's whole mapping.
        unsafe { std::ptr::write_bytes(self.loose, 0xFF, 1 << LOOSE_BITS) };
    }

    fn clear_closed_caches(&mut self) {
        // SAFETY: the cache's whole mapping.
        unsafe { std::ptr::write_bytes(self.shut, 0xFF, 1 << SHUT_BITS) };
        self.lvc.fill(LevelSlot::default());
        self.llc.fill(LevelSlot::default());
        self.cvc.fill(ConstSlot { key: u64::MAX, val: 0 });
    }

    /// Drop the values that mention an opened binder, and all that names one.
    pub(super) fn reset_open(&mut self) {
        self.clear_tier(1);
        self.clear_open_caches();
        self.eq_yes[1].clear();
        self.unit_like[1].clear();
        self.eq_no.clear();
        self.eq_out.clear();
        self.open_ty.clear();
        self.lcount.clear();
    }

    pub(super) fn reset_session(&mut self) {
        if stat() {
            SESSIONS.fetch_add(1, Relaxed);
        }
        self.limit_seen = 0;
        self.reset_open();
        self.clear_tier(0);
        self.subs.clear();
        self.sub_ids.clear();
        // The levels are this thread's, and its tables' as they are now.
        self.canon.clear();
        self.canon_lists.clear();
        // No parameters.
        self.subs.push((Params::EMPTY, Levels::EMPTY));
        self.eq_yes[0].clear();
        self.unit_like[0].clear();
        self.univ_eq.clear();
        self.stk.clear();
        self.clear_closed_caches();
        self.clear_wide();
        self.infos.fill(InfoSlot::default());
        self.field_rows.fill(reduce::FieldRow::default());
        self.names = None;
        // SAFETY: the placeholder's record lies below the first store.
        unsafe { *self.mem.add(PH as usize) = u64::from(T_PH) };
    }
}
