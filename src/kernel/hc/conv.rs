//! Interchangeable parts of the conversion check (issue #10), built with the
//! `conv` feature and chosen by `AITP_CONV` (comma separated; default: none
//! of them, i.e. Lean's lazy delta reduction as in `eq.rs`):
//!
//! * `ext` (= `eta,unit`): extensionality before computation, as in Bauer,
//!   Haselwarter and Petković's extensible equality checking (LMCS 2022).
//!   Before unfolding, the type of the two values decides. `unit`: values of
//!   a unit-like type (a structure whose fields are all proofs or
//!   unit-like, or a function type into one) are equal. `eta`: a structure
//!   value is compared field by field with the other side's projections.
//!   This decides more than Lean's kernel (`corner-cases/eta-unit-like-*`
//!   are `outcome: either` in the arena).
//! * `trans`: equalities found are closed transitively (union-find per heap
//!   tier), as the `corner-cases/alg-conv-trans-*` tests ask. Lean's
//!   algorithmic conversion is not transitive, and a closure makes a
//!   verdict depend on what was compared before: experimental only.
//!
//! `AITP_CONV_CHECK=1` checks typed conversion: whenever two values are
//! found equal, their types must be equal too (Γ ⊢ a ≡ b : A needs
//! Γ ⊢ a : A and Γ ⊢ b : A). A violation is reported on stderr and the
//! declaration stops; this is a test of the algorithm's partial
//! correctness, not of the declarations.

use super::*;

/// `ext`: both extensionality rules below.
pub(super) const CONV_EXT: u8 = CONV_ETA | CONV_UNIT;
/// `eta`: a structure constructor against another value, field by field.
pub(super) const CONV_ETA: u8 = 1;
/// `unit`: values of a unit-like type (also under binders) are equal.
pub(super) const CONV_UNIT: u8 = 8;
pub(super) const CONV_TRANS: u8 = 2;
pub(super) const CONV_CHECK: u8 = 4;

/// How often each part decided, for the diagnostics.
pub(crate) static TRANS_HITS: AtomicU64 = AtomicU64::new(0);
pub(crate) static UNIT_HITS: AtomicU64 = AtomicU64::new(0);
pub(crate) static ETA_HITS: AtomicU64 = AtomicU64::new(0);
pub(crate) static TYPED_CHECKS: AtomicU64 = AtomicU64::new(0);

pub(crate) fn statistics() -> String {
    format!(
        ", conv flags {} (transitive hits {}, unit-like {}, field eta {}, typed checks {})",
        conv_flags(),
        TRANS_HITS.load(Relaxed),
        UNIT_HITS.load(Relaxed),
        ETA_HITS.load(Relaxed),
        TYPED_CHECKS.load(Relaxed)
    )
}

fn hit(c: &AtomicU64) {
    c.fetch_add(1, Relaxed);
}

/// The `AITP_CONV` and `AITP_CONV_CHECK` flags.
pub(super) fn conv_flags() -> u8 {
    static FLAGS: std::sync::OnceLock<u8> = std::sync::OnceLock::new();
    *FLAGS.get_or_init(|| {
        let mut flags = 0;
        for part in std::env::var("AITP_CONV").unwrap_or_default().split(',') {
            match part.trim() {
                "" | "lazy" => {}
                "ext" => flags |= CONV_EXT,
                "eta" => flags |= CONV_ETA,
                "unit" => flags |= CONV_UNIT,
                "trans" => flags |= CONV_TRANS,
                other => eprintln!("AITP_CONV: unknown part {other:?} ignored"),
            }
        }
        if std::env::var_os("AITP_CONV_CHECK").is_some_and(|v| v != "0") {
            flags |= CONV_CHECK;
        }
        flags
    })
}

/// Disjoint sets of values found equal, for `AITP_CONV=trans`.
#[derive(Default)]
pub(super) struct UnionFind {
    // The plain map also under `attribution`, which observes hc's own.
    parent: crate::hash::HashMap<V, V>,
}

impl UnionFind {
    fn find(&mut self, mut v: V) -> V {
        while let Some(&p) = self.parent.get(&v) {
            let Some(&g) = self.parent.get(&p) else {
                return p;
            };
            self.parent.insert(v, g);
            v = g;
        }
        v
    }

    pub(super) fn same(&mut self, a: V, b: V) -> bool {
        !self.parent.is_empty() && self.find(a) == self.find(b)
    }

    pub(super) fn union(&mut self, a: V, b: V) {
        let (ra, rb) = (self.find(a), self.find(b));
        if ra != rb {
            // The older value becomes the representative.
            let (lo, hi) = if ra < rb { (ra, rb) } else { (rb, ra) };
            self.parent.insert(hi, lo);
        }
    }

    pub(super) fn clear(&mut self) {
        if self.parent.capacity() > 65536 {
            self.parent = crate::hash::HashMap::default();
        } else {
            self.parent.clear();
        }
    }
}

impl Hc {
    /// Whether `lo` and `hi` are already known equal by transitivity.
    #[inline]
    pub(super) fn trans_same(&mut self, lo: V, hi: V) -> bool {
        if (lo & heap::TIER1_VAL) != (hi & heap::TIER1_VAL) {
            return false;
        }
        let same = if (hi & heap::TIER1_VAL) != 0 {
            self.trans1.same(lo, hi)
        } else {
            self.trans0.same(lo, hi)
        };
        if same {
            hit(&TRANS_HITS);
        }
        same
    }

    /// Record `lo ≡ hi` for transitivity; values of different tiers are
    /// not linked, as Tier 1 is forgotten without Tier 0.
    #[inline]
    pub(super) fn trans_union(&mut self, lo: V, hi: V) {
        if (lo & heap::TIER1_VAL) != (hi & heap::TIER1_VAL) {
            return;
        }
        if (hi & heap::TIER1_VAL) != 0 {
            self.trans1.union(lo, hi);
        } else {
            self.trans0.union(lo, hi);
        }
    }
}

impl Kernel {
    /// `AITP_CONV=ext`: decide `a ≡ b` by the extensionality rule of their
    /// type, before any computation, or `None` to go on with lazy delta.
    pub(super) fn h_ext_first(&mut self, a: V, b: V) -> R<Option<bool>> {
        // A structure built by its constructor against anything else:
        // compare fields with projections instead of unfolding the other
        // side towards a constructor.
        let eta = self.hc.conv & CONV_ETA != 0;
        let ctor_a = eta && self.h_struct_ctor_app(a);
        let ctor_b = eta && self.h_struct_ctor_app(b);
        if ctor_a != ctor_b {
            hc_count!(Counter::StructEtaAttempt);
            let (v, x) = if ctor_a { (a, b) } else { (b, a) };
            if self.h_struct_eta_fields(v, x)? {
                hc_count!(Counter::StructEta);
                hit(&ETA_HITS);
                return Ok(Some(true));
            }
            return Ok(None);
        }
        if self.hc.conv & CONV_UNIT == 0 || matches!(self.h_node(a), Sort(_) | Pi(..) | Nat(_) | Str(_)) {
            return Ok(None);
        }
        // Unit-like types: every two values are equal.
        let ty = self.h_known_type(a)?;
        if self.h_unit_like(ty, 8)? {
            let s = self.h_known_type(b)?;
            let yes = self.h_eq(ty, s)?;
            if yes {
                hit(&UNIT_HITS);
            }
            return Ok(Some(yes));
        }
        Ok(None)
    }

    fn h_struct_ctor_app(&mut self, v: V) -> bool {
        let Const(n, _) = self.h_node(self.h_head(v)) else {
            return false;
        };
        let Some(c) = self.h_ctor(n) else {
            return false;
        };
        c.fields > 0
            && self.h_structure(c.induct).is_some()
            && self.h_slice(v).len() == (c.params + c.fields) as usize
    }

    /// `v` is a full application of a structure's constructor: is it the
    /// structure eta expansion of `x`?
    fn h_struct_eta_fields(&mut self, v: V, x: V) -> R<bool> {
        let Const(n, _) = self.h_node(self.h_head(v)) else {
            return Ok(false);
        };
        let Some(c) = self.h_ctor(n) else {
            return Ok(false);
        };
        let t = self.h_known_type(v)?;
        let s = self.h_known_type(x)?;
        if !self.h_eq(t, s)? {
            return Ok(false);
        }
        let args = self.h_args_of(v);
        for i in 0..c.fields {
            let p = self.h_v(Proj(c.induct, i, x));
            if !self.h_eq(args.as_slice()[(c.params + i) as usize], p)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// A unit-like type: a structure whose fields are all proofs or of
    /// unit-like types (so also one without fields), or a function type
    /// into one. `depth` bounds the types looked into.
    fn h_unit_like(&mut self, ty: V, depth: u32) -> R<bool> {
        if depth == 0 {
            return Ok(false);
        }
        let w = self.h_whnf(ty)?;
        match self.h_node(w) {
            Pi(d, s) => {
                let x = self.h_eigen(d, self.h_scope_top(s));
                let body = self.h_inst(s, x)?;
                self.h_unit_like(body, depth - 1)
            }
            _ => {
                let Const(n, _) = self.h_node(self.h_head(w)) else {
                    return Ok(false);
                };
                let Some((_, fields)) = self.h_structure(n) else {
                    return Ok(false);
                };
                // Field types depend on earlier fields: ask them of a
                // variable of the structure's type.
                let x = self.h_eigen(w, 0);
                for i in 0..fields {
                    let p = self.h_v(Proj(n, i, x));
                    let f = self.h_known_type(p)?;
                    if !self.h_prop(f)? && !self.h_unit_like(f, depth - 1)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
        }
    }

    /// `AITP_CONV_CHECK`: `a ≡ b` was found; their types must agree.
    #[cold]
    #[inline(never)]
    pub(super) fn h_check_typed(&mut self, a: V, b: V) -> R<()> {
        if self.hc.checking || self.hc.speculating {
            return Ok(());
        }
        self.hc.checking = true;
        hit(&TYPED_CHECKS);
        let result = (|| {
            let t = self.h_known_type(a)?;
            let s = self.h_known_type(b)?;
            self.h_eq(t, s)
        })();
        self.hc.checking = false;
        match result {
            Ok(true) => Ok(()),
            Ok(false) => {
                eprintln!(
                    "[aitp conv-check] equal values of unequal types: {} ≡ {}",
                    self.h_show(a, 4),
                    self.h_show(b, 4)
                );
                stop!();
            }
            Err(e) => Err(e),
        }
    }
}
