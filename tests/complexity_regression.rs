//! Complexity regression test suite (32 adversarial input families).
//!
//! Inspired by Ox Content's scaling regression tests (PR #1598): for each
//! linear-time input family, measure N and 4N and assert that
//! `T(4N) / (4 * max(T(N), FLOOR)) <= 2.2` so O(n^2) or exponential regressions
//! fail deterministically.
//!
//! Wall-clock ratios are only meaningful if the measurements are not
//! competing with each other or dominated by scheduler jitter, so
//! `assert_linear` serializes the timed sections with a global mutex,
//! adaptively batches repetitions of tiny workloads up to a few
//! milliseconds per sample, and takes the best (least-contended)
//! samples of each size interleaved.

use aitp::arena::{
    expr::{ExprId, Node},
    interner::Arena,
    level::{Level, Levels, Univ},
    lit::{NatLit, StrLit},
    name::Name,
};
use aitp::scheduler;
use std::io::Cursor;
use std::time::Instant;

const RATIO_LIMIT: f64 = 2.2;
const FLOOR_NS: f64 = 250_000.0; // 250 us floor to absorb OS/timer jitter

fn assert_linear<F: Fn(usize)>(name: &str, base_n: usize, run: F) {
    // Timed sections must not contend with the other 31 timing tests
    // running on sibling harness threads; external load is handled by
    // the best-of sampling and the adaptive repetition below.
    static SERIAL: std::sync::Mutex<()> = std::sync::Mutex::new(());
    let _serial = SERIAL.lock().unwrap_or_else(|e| e.into_inner());

    // Best (least-contended) per-run time at size `n`: each sample runs
    // the workload `reps` times back-to-back and divides by `reps`.
    let best_of = |n: usize, reps: usize, attempts: usize| -> f64 {
        let mut best = f64::INFINITY;
        for _ in 0..attempts {
            let t0 = Instant::now();
            for _ in 0..reps {
                run(n);
            }
            best = best.min(t0.elapsed().as_nanos() as f64 / reps as f64);
        }
        best
    };

    // Warmup, then batch repeated runs of the *same* sizes while one run
    // finishes in under ~4ms: at sub-millisecond scales a single
    // scheduler delay is comparable to T(4N) itself and the ratio trips
    // spuriously. Repetitions (not larger `n`) keep each family's depth
    // and regime unchanged, and the batch cost bounds the extra runtime.
    run(base_n);
    const TARGET_NS: f64 = 4_000_000.0;
    let mut reps = 1usize;
    let mut t1 = best_of(base_n, reps, 3);
    while t1 * (reps as f64) < TARGET_NS && reps < 512 {
        reps *= 4;
        t1 = best_of(base_n, reps, 3);
    }

    // Interleave the two sizes so a transient load phase hits both sides.
    // A super-linear regression trips the ratio on every round, while a
    // load spike only poisons some samples; keep the least-contended
    // sample of each size across all rounds and stop retrying once the
    // ratio fits, so genuine failures fail on the best evidence too.
    let mut t4 = f64::INFINITY;
    for _round in 0..4 {
        for _ in 0..3 {
            t1 = t1.min(best_of(base_n, reps, 1));
            t4 = t4.min(best_of(base_n * 4, reps, 1));
        }
        if t4 / (4.0 * t1.max(FLOOR_NS)) <= RATIO_LIMIT {
            break;
        }
    }
    let ratio = t4 / (4.0 * t1.max(FLOOR_NS));
    eprintln!(
        "MEASURE {name} base={base_n} reps={reps} t1={:.3}ms t4={:.3}ms ratio={ratio:.3}",
        t1 / 1e6,
        t4 / 1e6
    );
    assert!(
        ratio <= RATIO_LIMIT,
        "complexity regression in `{name}`: T({base_n})={:.2}ms, T({})={:.2}ms, ratio={ratio:.2} > {RATIO_LIMIT}",
        t1 / 1e6,
        base_n * 4,
        t4 / 1e6,
    );
}

fn check_ndjson(data: &str) {
    let n = scheduler::check(Cursor::new(data.as_bytes())).expect("expected valid NDJSON");
    assert!(n > 0);
}

fn export_header() -> String {
    "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n".to_string()
}

/// Helper: build a valid lean4export 3.1.0 file with `P : Prop`, `p : P`, and custom body.
fn export_preamble() -> String {
    let mut s = export_header();
    s.push_str("{\"in\":1,\"str\":{\"pre\":0,\"str\":\"P\"}}\n");
    s.push_str("{\"in\":2,\"str\":{\"pre\":0,\"str\":\"p\"}}\n");
    s.push_str("{\"in\":3,\"str\":{\"pre\":0,\"str\":\"T\"}}\n");
    s.push_str("{\"in\":4,\"str\":{\"pre\":0,\"str\":\"u\"}}\n");
    s.push_str("{\"in\":5,\"str\":{\"pre\":0,\"str\":\"x\"}}\n");
    s.push_str("{\"il\":1,\"succ\":0}\n");
    s.push_str("{\"il\":2,\"param\":4}\n");
    s.push_str("{\"ie\":0,\"sort\":0}\n"); // Prop
    s.push_str("{\"ie\":1,\"sort\":1}\n"); // Type 0
    s.push_str("{\"ie\":2,\"const\":{\"name\":1,\"us\":[]}}\n"); // P
    s.push_str("{\"ie\":3,\"const\":{\"name\":2,\"us\":[]}}\n"); // p
    s.push_str("{\"axiom\":{\"name\":1,\"type\":0,\"levelParams\":[]}}\n");
    s.push_str("{\"axiom\":{\"name\":2,\"type\":2,\"levelParams\":[]}}\n");
    s
}

#[test]
fn family_01_deep_lambda_chain() {
    assert_linear("01_deep_lambda_chain", 128, |n| {
        let mut s = export_preamble();
        // Build λx1..λxn : P => p and type P -> ... -> P
        let mut ty = 2usize;
        let mut val = 3usize;
        let mut next_ie = 4usize;
        for _ in 0..n {
            let new_ty = next_ie;
            next_ie += 1;
            s.push_str(&format!(
                "{{\"ie\":{new_ty},\"forallE\":{{\"name\":5,\"type\":2,\"body\":{ty},\"binderInfo\":\"default\"}}}}\n"
            ));
            ty = new_ty;
            let new_val = next_ie;
            next_ie += 1;
            s.push_str(&format!(
                "{{\"ie\":{new_val},\"lam\":{{\"name\":5,\"type\":2,\"body\":{val},\"binderInfo\":\"default\"}}}}\n"
            ));
            val = new_val;
        }
        s.push_str(&format!(
            "{{\"thm\":{{\"name\":3,\"type\":{ty},\"value\":{val},\"levelParams\":[]}}}}\n"
        ));
        check_ndjson(&s);
    });
}

#[test]
fn family_02_deep_pi_chain() {
    assert_linear("02_deep_pi_chain", 128, |n| {
        let mut s = export_preamble();
        let mut ty = 2usize;
        let mut next_ie = 4usize;
        for _ in 0..n {
            let new_ty = next_ie;
            next_ie += 1;
            s.push_str(&format!(
                "{{\"ie\":{new_ty},\"forallE\":{{\"name\":5,\"type\":2,\"body\":{ty},\"binderInfo\":\"default\"}}}}\n"
            ));
            ty = new_ty;
        }
        s.push_str(&format!(
            "{{\"axiom\":{{\"name\":3,\"type\":{ty},\"levelParams\":[]}}}}\n"
        ));
        check_ndjson(&s);
    });
}

#[test]
fn family_03_long_application_spine() {
    assert_linear("03_long_application_spine", 128, |n| {
        let mut s = export_preamble();
        // f : P -> P -> ... -> P (n args)
        let mut fty = 2usize;
        let mut next_ie = 4usize;
        for _ in 0..n {
            let id = next_ie;
            next_ie += 1;
            s.push_str(&format!(
                "{{\"ie\":{id},\"forallE\":{{\"name\":5,\"type\":2,\"body\":{fty},\"binderInfo\":\"default\"}}}}\n"
            ));
            fty = id;
        }
        s.push_str("{\"in\":6,\"str\":{\"pre\":0,\"str\":\"f\"}}\n");
        s.push_str(&format!(
            "{{\"axiom\":{{\"name\":6,\"type\":{fty},\"levelParams\":[]}}}}\n"
        ));
        let mut app = next_ie;
        next_ie += 1;
        s.push_str(&format!(
            "{{\"ie\":{app},\"const\":{{\"name\":6,\"us\":[]}}}}\n"
        ));
        for _ in 0..n {
            let id = next_ie;
            next_ie += 1;
            s.push_str(&format!(
                "{{\"ie\":{id},\"app\":{{\"fn\":{app},\"arg\":3}}}}\n"
            ));
            app = id;
        }
        s.push_str(&format!(
            "{{\"thm\":{{\"name\":3,\"type\":2,\"value\":{app},\"levelParams\":[]}}}}\n"
        ));
        check_ndjson(&s);
    });
}

#[test]
fn family_04_diamond_dag_sharing() {
    assert_linear("04_diamond_dag_sharing", 64, |n| {
        let mut s = export_preamble();
        // g : P -> P -> P
        s.push_str("{\"in\":6,\"str\":{\"pre\":0,\"str\":\"g\"}}\n");
        s.push_str("{\"ie\":4,\"forallE\":{\"name\":5,\"type\":2,\"body\":2,\"binderInfo\":\"default\"}}\n");
        s.push_str("{\"ie\":5,\"forallE\":{\"name\":5,\"type\":2,\"body\":4,\"binderInfo\":\"default\"}}\n");
        s.push_str("{\"axiom\":{\"name\":6,\"type\":5,\"levelParams\":[]}}\n");
        s.push_str("{\"ie\":6,\"const\":{\"name\":6,\"us\":[]}}\n");
        let mut cur = 3usize; // p
        let mut next_ie = 7usize;
        for _ in 0..n {
            let half = next_ie;
            next_ie += 1;
            let full = next_ie;
            next_ie += 1;
            s.push_str(&format!(
                "{{\"ie\":{half},\"app\":{{\"fn\":6,\"arg\":{cur}}}}}\n"
            ));
            s.push_str(&format!(
                "{{\"ie\":{full},\"app\":{{\"fn\":{half},\"arg\":{cur}}}}}\n"
            ));
            cur = full;
        }
        s.push_str(&format!(
            "{{\"thm\":{{\"name\":3,\"type\":2,\"value\":{cur},\"levelParams\":[]}}}}\n"
        ));
        check_ndjson(&s);
    });
}

#[test]
fn family_05_deep_let_chain() {
    assert_linear("05_deep_let_chain", 128, |n| {
        let mut s = export_preamble();
        let mut cur = 3usize;
        let mut next_ie = 4usize;
        for _ in 0..n {
            let id = next_ie;
            next_ie += 1;
            s.push_str(&format!(
                "{{\"ie\":{id},\"letE\":{{\"name\":5,\"type\":2,\"value\":3,\"body\":{cur},\"nondep\":false}}}}\n"
            ));
            cur = id;
        }
        s.push_str(&format!(
            "{{\"thm\":{{\"name\":3,\"type\":2,\"value\":{cur},\"levelParams\":[]}}}}\n"
        ));
        check_ndjson(&s);
    });
}

#[test]
fn family_06_repeated_beta_reduction() {
    assert_linear("06_repeated_beta_reduction", 128, |n| {
        let mut s = export_preamble();
        s.push_str("{\"ie\":4,\"bvar\":0}\n");
        s.push_str("{\"ie\":5,\"lam\":{\"name\":5,\"type\":2,\"body\":4,\"binderInfo\":\"default\"}}\n");
        let mut cur = 3usize;
        let mut next_ie = 6usize;
        for _ in 0..n {
            let id = next_ie;
            next_ie += 1;
            s.push_str(&format!(
                "{{\"ie\":{id},\"app\":{{\"fn\":5,\"arg\":{cur}}}}}\n"
            ));
            cur = id;
        }
        s.push_str(&format!(
            "{{\"thm\":{{\"name\":3,\"type\":2,\"value\":{cur},\"levelParams\":[]}}}}\n"
        ));
        check_ndjson(&s);
    });
}

#[test]
fn family_07_repeated_universe_substitution() {
    assert_linear("07_repeated_universe_substitution", 128, |n| {
        let mut s = export_preamble();
        // id.{u} : (A : Sort u) -> A -> A
        s.push_str("{\"in\":6,\"str\":{\"pre\":0,\"str\":\"id\"}}\n");
        s.push_str("{\"ie\":4,\"sort\":2}\n"); // Sort u
        s.push_str("{\"ie\":5,\"bvar\":0}\n");
        s.push_str("{\"ie\":6,\"bvar\":1}\n");
        s.push_str("{\"ie\":7,\"forallE\":{\"name\":5,\"type\":5,\"body\":6,\"binderInfo\":\"default\"}}\n");
        s.push_str("{\"ie\":8,\"forallE\":{\"name\":5,\"type\":4,\"body\":7,\"binderInfo\":\"default\"}}\n");
        s.push_str("{\"ie\":9,\"lam\":{\"name\":5,\"type\":5,\"body\":5,\"binderInfo\":\"default\"}}\n");
        s.push_str("{\"ie\":10,\"lam\":{\"name\":5,\"type\":4,\"body\":9,\"binderInfo\":\"default\"}}\n");
        s.push_str("{\"def\":{\"name\":6,\"type\":8,\"value\":10,\"hints\":\"abbrev\",\"safety\":\"safe\",\"levelParams\":[4]}}\n");
        s.push_str("{\"ie\":11,\"const\":{\"name\":6,\"us\":[0]}}\n");
        s.push_str("{\"ie\":12,\"app\":{\"fn\":11,\"arg\":2}}\n"); // id.{0} P
        let mut cur = 3usize;
        let mut next_ie = 13usize;
        for _ in 0..n {
            let id = next_ie;
            next_ie += 1;
            s.push_str(&format!(
                "{{\"ie\":{id},\"app\":{{\"fn\":12,\"arg\":{cur}}}}}\n"
            ));
            cur = id;
        }
        s.push_str(&format!(
            "{{\"thm\":{{\"name\":3,\"type\":2,\"value\":{cur},\"levelParams\":[]}}}}\n"
        ));
        check_ndjson(&s);
    });
}

#[test]
fn family_08_max_level_chain() {
    assert_linear("08_max_level_chain", 256, |n| {
        let mut lvl = Level::Zero;
        for i in 0..n {
            let p = Level::Param(Name::new(&format!("u{i}")));
            lvl = Level::max(lvl, p);
        }
        let _u = Univ::from(lvl);
    });
}

#[test]
fn family_09_imax_level_chain() {
    assert_linear("09_imax_level_chain", 256, |n| {
        let mut lvl = Level::Succ(Box::new(Level::Zero));
        for i in 0..n {
            let p = Level::Param(Name::new(&format!("v{i}")));
            lvl = Level::imax(p, lvl);
        }
        let _u = Univ::from(lvl);
    });
}

#[test]
fn family_10_large_nat_literals() {
    assert_linear("10_large_nat_literals", 256, |n| {
        let mut arena = Arena::default();
        for i in 0..n {
            let big = num_bigint::BigUint::from(1u64) << 100 | num_bigint::BigUint::from(i as u64);
            let id = arena.intern(Node::Nat(NatLit::from_big(big)));
            assert!(matches!(arena.get(id), Node::Nat(_)));
        }
    });
}

#[test]
fn family_11_small_nat_literals_inline() {
    assert_linear("11_small_nat_literals_inline", 4096, |n| {
        let mut arena = Arena::default();
        arena.reserve(n);
        for i in 0..n {
            let lit = NatLit::from_u64(i as u64);
            assert!(lit.is_inline());
            arena.intern(Node::Nat(lit));
        }
    });
}

#[test]
fn family_12_large_string_literals() {
    assert_linear("12_large_string_literals", 256, |n| {
        let mut arena = Arena::default();
        let payload = "x".repeat(n);
        let lit = StrLit::new(&payload);
        let id = arena.intern(Node::String(lit));
        assert!(matches!(arena.get(id), Node::String(s) if s.as_str().len() == n));
    });
}

#[test]
fn family_13_dense_name_table() {
    assert_linear("13_dense_name_table", 2048, |n| {
        for i in 0..n {
            let _ = Name::new(&format!("s4:Tests5:n{i}"));
        }
    });
}

#[test]
fn family_14_sparse_id_table_export() {
    assert_linear("14_sparse_id_table_export", 256, |n| {
        let mut s = export_preamble();
        for i in 0..n {
            let ie = 10_000_000 + i * 1000;
            s.push_str(&format!("{{\"ie\":{ie},\"bvar\":0}}\n"));
        }
        check_ndjson(&s);
    });
}

#[test]
fn family_15_arena_indexed_intern_and_truncate() {
    assert_linear("15_arena_indexed_intern_and_truncate", 4096, |n| {
        let mut arena = Arena::default();
        let base = arena.intern(Node::Bvar(0));
        let cp = arena.checkpoint();
        let mut cur = base;
        for _ in 0..n {
            cur = arena.intern(Node::App(cur, base));
        }
        arena.truncate(cp);
        assert_eq!(arena.checkpoint(), cp);
    });
}

#[test]
fn family_16_arena_unindexed_intern_and_o1_truncate() {
    assert_linear("16_arena_unindexed_intern_and_o1_truncate", 8192, |n| {
        let mut arena = Arena::default();
        arena.disable_index();
        let base = arena.intern(Node::Bvar(0));
        let cp = arena.checkpoint();
        let mut cur = base;
        for _ in 0..n {
            cur = arena.intern(Node::App(cur, base));
        }
        arena.truncate(cp);
        assert_eq!(arena.checkpoint(), cp);
    });
}

#[test]
fn family_17_arena_expr_eq_on_diamond_dag() {
    assert_linear("17_arena_expr_eq_on_diamond_dag", 256, |n| {
        let mut arena = Arena::default();
        arena.disable_index();
        let mut a = arena.intern(Node::Bvar(0));
        let mut b = arena.intern(Node::Bvar(0));
        for _ in 0..n {
            a = arena.intern(Node::App(a, a));
            b = arena.intern(Node::App(b, b));
        }
        assert!(arena.expr_eq(a, b));
    });
}

#[test]
fn family_18_bvar_mask_deep_binders_exact() {
    assert_linear("18_bvar_mask_deep_binders_exact", 2048, |n| {
        let mut arena = Arena::default();
        arena.reserve(n + 2);
        let ty = arena.intern(Node::Sort(Univ::from(Level::Zero)));
        let mut cur = arena.intern(Node::Bvar(0));
        for _ in 0..n {
            cur = arena.intern(Node::Lam(ty, cur));
        }
        assert!(arena.highest_bvar(cur).is_none());
    });
}

#[test]
fn family_19_bvar_mask_overflow_binders() {
    assert_linear("19_bvar_mask_overflow_binders", 256, |n| {
        let mut arena = Arena::default();
        let ty = arena.intern(Node::Sort(Univ::from(Level::Zero)));
        let mut cur = arena.intern(Node::Bvar(50));
        for _ in 0..n {
            cur = arena.intern(Node::App(cur, cur));
        }
        let wrapped = arena.intern(Node::Lam(ty, cur));
        assert_eq!(arena.highest_bvar(wrapped), Some(usize::MAX));
    });
}

#[test]
fn family_20_hash_consing_dedup_rate() {
    assert_linear("20_hash_consing_dedup_rate", 4096, |n| {
        let mut arena = Arena::default();
        let a = arena.intern(Node::Bvar(0));
        let b = arena.intern(Node::Bvar(1));
        let mut ids: Vec<ExprId> = Vec::with_capacity(n);
        for i in 0..n {
            let x = arena.intern(Node::Bvar(i % 64));
            ids.push(arena.intern(Node::App(a, x)));
            ids.push(arena.intern(Node::App(b, x)));
        }
        assert!(arena.checkpoint() <= 200);
    });
}

#[test]
fn family_21_repeated_declarations_session_reset() {
    assert_linear("21_repeated_declarations_session_reset", 128, |n| {
        let mut s = export_preamble();
        let mut next_in = 10usize;
        for i in 0..n {
            let name_id = next_in;
            next_in += 1;
            s.push_str(&format!(
                "{{\"in\":{name_id},\"str\":{{\"pre\":0,\"str\":\"t{i}\"}}}}\n"
            ));
            s.push_str(&format!(
                "{{\"thm\":{{\"name\":{name_id},\"type\":2,\"value\":3,\"levelParams\":[]}}}}\n"
            ));
        }
        check_ndjson(&s);
    });
}

#[test]
fn family_22_ndjson_export_app_record_throughput() {
    assert_linear("22_ndjson_export_app_record_throughput", 1024, |n| {
        let mut s = export_preamble();
        let mut next_ie = 4usize;
        for _ in 0..n {
            let id = next_ie;
            next_ie += 1;
            s.push_str(&format!(
                "{{\"ie\":{id},\"app\":{{\"fn\":2,\"arg\":3}}}}\n"
            ));
        }
        check_ndjson(&s);
    });
}

#[test]
fn family_23_ndjson_export_const_levels_throughput() {
    assert_linear("23_ndjson_export_const_levels_throughput", 1024, |n| {
        let mut s = export_preamble();
        let mut next_ie = 4usize;
        for _ in 0..n {
            let id = next_ie;
            next_ie += 1;
            s.push_str(&format!(
                "{{\"ie\":{id},\"const\":{{\"name\":1,\"us\":[0,1]}}}}\n"
            ));
        }
        check_ndjson(&s);
    });
}

#[test]
fn family_24_ndjson_export_lam_forall_throughput() {
    assert_linear("24_ndjson_export_lam_forall_throughput", 1024, |n| {
        let mut s = export_preamble();
        let mut next_ie = 4usize;
        for _ in 0..n {
            let id = next_ie;
            next_ie += 1;
            s.push_str(&format!(
                "{{\"ie\":{id},\"lam\":{{\"name\":5,\"type\":2,\"body\":3,\"binderInfo\":\"default\"}}}}\n"
            ));
        }
        check_ndjson(&s);
    });
}

#[test]
fn family_25_non_dependent_pi_unused_binder_skip() {
    assert_linear("25_non_dependent_pi_unused_binder_skip", 64, |n| {
        let mut s = export_preamble();
        // const_p : P -> P := λ _ => p
        s.push_str("{\"in\":6,\"str\":{\"pre\":0,\"str\":\"const_p\"}}\n");
        s.push_str("{\"ie\":4,\"forallE\":{\"name\":5,\"type\":2,\"body\":2,\"binderInfo\":\"default\"}}\n");
        s.push_str("{\"ie\":5,\"lam\":{\"name\":5,\"type\":2,\"body\":3,\"binderInfo\":\"default\"}}\n");
        s.push_str("{\"def\":{\"name\":6,\"type\":4,\"value\":5,\"hints\":\"abbrev\",\"safety\":\"safe\",\"levelParams\":[]}}\n");
        s.push_str("{\"ie\":6,\"const\":{\"name\":6,\"us\":[]}}\n");
        let mut cur = 3usize;
        let mut next_ie = 7usize;
        for _ in 0..n {
            let id = next_ie;
            next_ie += 1;
            s.push_str(&format!(
                "{{\"ie\":{id},\"app\":{{\"fn\":6,\"arg\":{cur}}}}}\n"
            ));
            cur = id;
        }
        s.push_str(&format!(
            "{{\"thm\":{{\"name\":3,\"type\":2,\"value\":{cur},\"levelParams\":[]}}}}\n"
        ));
        check_ndjson(&s);
    });
}

#[test]
fn family_26_closed_term_reuse_across_decls() {
    assert_linear("26_closed_term_reuse_across_decls", 128, |n| {
        let mut s = export_preamble();
        let mut next_in = 10usize;
        for i in 0..n {
            let id = next_in;
            next_in += 1;
            s.push_str(&format!(
                "{{\"in\":{id},\"str\":{{\"pre\":0,\"str\":\"d{i}\"}}}}\n"
            ));
            s.push_str(&format!(
                "{{\"def\":{{\"name\":{id},\"type\":2,\"value\":3,\"hints\":\"abbrev\",\"safety\":\"safe\",\"levelParams\":[]}}}}\n"
            ));
        }
        check_ndjson(&s);
    });
}

#[test]
fn family_27_open_term_deep_bvar_lookup() {
    assert_linear("27_open_term_deep_bvar_lookup", 64, |n| {
        let mut s = export_preamble();
        // λ x0 .. x_{n-1} : P => x_{n-1} (tests EnvCons skip links)
        let mut next_ie = 4usize;
        let bvar_id = next_ie;
        next_ie += 1;
        s.push_str(&format!("{{\"ie\":{bvar_id},\"bvar\":{}}}\n", n - 1));
        let mut ty = 2usize;
        let mut val = bvar_id;
        for _ in 0..n {
            let nt = next_ie;
            next_ie += 1;
            s.push_str(&format!(
                "{{\"ie\":{nt},\"forallE\":{{\"name\":5,\"type\":2,\"body\":{ty},\"binderInfo\":\"default\"}}}}\n"
            ));
            ty = nt;
            let nv = next_ie;
            next_ie += 1;
            s.push_str(&format!(
                "{{\"ie\":{nv},\"lam\":{{\"name\":5,\"type\":2,\"body\":{val},\"binderInfo\":\"default\"}}}}\n"
            ));
            val = nv;
        }
        s.push_str(&format!(
            "{{\"thm\":{{\"name\":3,\"type\":{ty},\"value\":{val},\"levelParams\":[]}}}}\n"
        ));
        check_ndjson(&s);
    });
}

#[test]
fn family_28_universe_param_validation_scaling() {
    assert_linear("28_universe_param_validation_scaling", 64, |n| {
        let mut s = export_preamble();
        let mut next_in = 10usize;
        let mut next_il = 10usize;
        let mut params = Vec::with_capacity(n);
        let mut cur_lvl = 0usize;
        for i in 0..n {
            let nid = next_in;
            next_in += 1;
            s.push_str(&format!(
                "{{\"in\":{nid},\"str\":{{\"pre\":0,\"str\":\"u{i}\"}}}}\n"
            ));
            params.push(nid);
            let pid = next_il;
            next_il += 1;
            s.push_str(&format!("{{\"il\":{pid},\"param\":{nid}}}\n"));
            let mid = next_il;
            next_il += 1;
            s.push_str(&format!("{{\"il\":{mid},\"max\":[{cur_lvl},{pid}]}}\n"));
            cur_lvl = mid;
        }
        s.push_str(&format!("{{\"ie\":4,\"sort\":{cur_lvl}}}\n"));
        let params_json: Vec<String> = params.iter().map(|p| p.to_string()).collect();
        s.push_str(&format!(
            "{{\"axiom\":{{\"name\":3,\"type\":4,\"levelParams\":[{}]}}}}",
            params_json.join(",")
        ));
        check_ndjson(&s);
    });
}

#[test]
fn family_29_nat_and_str_lit_copy_eq() {
    assert_linear("29_nat_and_str_lit_copy_eq", 4096, |n| {
        let mut count = 0usize;
        for i in 0..n {
            let a = NatLit::from_u64(i as u64);
            let b = NatLit::from_u64(i as u64);
            if a == b && a.bits() <= 63 {
                count += 1;
            }
        }
        assert_eq!(count, n);
    });
}

#[test]
fn family_30_levels_intern_dedup() {
    assert_linear("30_levels_intern_dedup", 2048, |n| {
        let z = Level::Zero;
        let s1 = Level::Succ(Box::new(Level::Zero));
        let mut same = 0usize;
        let first = Levels::from(&[z.clone(), s1.clone()][..]);
        for _ in 0..n {
            let l = Levels::from(&[z.clone(), s1.clone()][..]);
            if l == first {
                same += 1;
            }
        }
        assert_eq!(same, n);
    });
}

#[test]
fn family_31_arena_overlay_lookup_scaling() {
    assert_linear("31_arena_overlay_lookup_scaling", 4096, |n| {
        let mut base = Arena::default();
        let mut ids = Vec::with_capacity(n);
        let b0 = base.intern(Node::Bvar(0));
        let mut cur = b0;
        for _ in 0..n {
            cur = base.intern(Node::App(cur, b0));
            ids.push(cur);
        }
        let overlay = Arena::overlay(std::sync::Arc::new(base));
        let mut hits = 0usize;
        for &id in &ids {
            if matches!(overlay.get(id), Node::App(..)) {
                hits += 1;
            }
        }
        assert_eq!(hits, n);
    });
}

#[test]
fn family_32_multi_decl_namespace_locality() {
    assert_linear("32_multi_decl_namespace_locality", 128, |n| {
        let mut s = export_preamble();
        s.push_str("{\"in\":6,\"str\":{\"pre\":0,\"str\":\"NsA\"}}\n");
        s.push_str("{\"in\":7,\"str\":{\"pre\":0,\"str\":\"NsB\"}}\n");
        let mut next_in = 10usize;
        for i in 0..n {
            let pre = if i % 2 == 0 { 6 } else { 7 };
            let nid = next_in;
            next_in += 1;
            s.push_str(&format!(
                "{{\"in\":{nid},\"str\":{{\"pre\":{pre},\"str\":\"thm{i}\"}}}}\n"
            ));
            s.push_str(&format!(
                "{{\"thm\":{{\"name\":{nid},\"type\":2,\"value\":3,\"levelParams\":[]}}}}\n"
            ));
        }
        check_ndjson(&s);
    });
}
