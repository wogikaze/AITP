//! Wrong verdicts of the past and their relatives.
//!
//! `soundness/accept` must be accepted and `soundness/reject` rejected (not
//! declined); `soundness/*.lean` are the sources of those that are not copies
//! of the arena's tests. Other cases are generated here.

use aitp::scheduler;
use std::{fmt::Write, fs, io::Cursor, path::Path};

/// `None` if accepted, or the error.
fn check(data: Vec<u8>) -> Option<String> {
    scheduler::check(Cursor::new(data)).err().map(|e| e.to_string())
}

fn is_reject(error: &Option<String>) -> bool {
    error.as_ref().is_some_and(|e| {
        !e.contains(": unsupported:")
            && !e.ends_with("kernel resource limit exceeded")
            && !e.ends_with("kernel recursion limit exceeded")
    })
}

fn replay(verdict: &str, right: impl Fn(&Option<String>) -> bool) {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/soundness").join(verdict);
    let mut paths: Vec<_> = fs::read_dir(&dir).unwrap().map(|entry| entry.unwrap().path()).collect();
    paths.sort();
    assert!(!paths.is_empty(), "no fixtures in {}", dir.display());
    let wrong: Vec<_> = paths
        .iter()
        .map(|path| (path.file_name().unwrap().to_string_lossy(), check(fs::read(path).unwrap())))
        .filter(|(_, error)| !right(error))
        .collect();
    assert!(wrong.is_empty(), "expected {verdict} for {wrong:?}");
}

#[test]
fn accepted() {
    replay("accept", Option::is_none);
}

#[test]
fn rejected() {
    replay("reject", is_reject);
}

/// Writes an export; every method returns the number of what it adds.
struct Export {
    text: String,
    names: usize,
    levels: usize,
    exprs: usize,
}

impl Export {
    fn new() -> Self {
        let text = concat!(
            r#"{"meta":{"exporter":{"name":"lean4export","version":"3.2.0"},"#,
            r#""format":{"version":"3.2.0"},"lean":{"githash":"","version":"4.38.0"}}}"#,
            "\n"
        );
        Self { text: text.into(), names: 0, levels: 0, exprs: 0 }
    }

    fn name(&mut self, prefix: usize, part: &str) -> usize {
        self.names += 1;
        writeln!(self.text, r#"{{"in":{},"str":{{"pre":{prefix},"str":"{part}"}}}}"#, self.names).unwrap();
        self.names
    }

    fn level(&mut self, node: &str) -> usize {
        self.levels += 1;
        writeln!(self.text, r#"{{"il":{},{node}}}"#, self.levels).unwrap();
        self.levels
    }

    fn expr(&mut self, node: &str) -> usize {
        writeln!(self.text, r#"{{"ie":{},{node}}}"#, self.exprs).unwrap();
        self.exprs += 1;
        self.exprs - 1
    }

    fn sort(&mut self, level: usize) -> usize {
        self.expr(&format!(r#""sort":{level}"#))
    }

    fn bvar(&mut self, index: usize) -> usize {
        self.expr(&format!(r#""bvar":{index}"#))
    }

    fn constant(&mut self, name: usize, levels: &[usize]) -> usize {
        self.expr(&format!(r#""const":{{"name":{name},"us":{levels:?}}}"#))
    }

    fn app(&mut self, f: usize, args: &[usize]) -> usize {
        args.iter().fold(f, |f, x| self.expr(&format!(r#""app":{{"arg":{x},"fn":{f}}}"#)))
    }

    fn lam(&mut self, ty: usize, body: usize) -> usize {
        self.expr(&format!(r#""lam":{{"binderInfo":"default","body":{body},"name":0,"type":{ty}}}"#))
    }

    fn pi(&mut self, ty: usize, body: usize) -> usize {
        self.expr(&format!(r#""forallE":{{"binderInfo":"default","body":{body},"name":0,"type":{ty}}}"#))
    }

    fn let_(&mut self, ty: usize, value: usize, body: usize) -> usize {
        self.expr(&format!(
            r#""letE":{{"body":{body},"name":0,"nondep":false,"type":{ty},"value":{value}}}"#
        ))
    }

    fn axiom(&mut self, name: &str, params: &[usize], ty: usize) -> usize {
        let name = self.name(0, name);
        writeln!(
            self.text,
            r#"{{"axiom":{{"isUnsafe":false,"levelParams":{params:?},"name":{name},"type":{ty}}}}}"#
        )
        .unwrap();
        name
    }

    fn def(&mut self, name: &str, params: &[usize], ty: usize, value: usize) -> usize {
        let name = self.name(0, name);
        writeln!(
            self.text,
            r#"{{"def":{{"all":[{name}],"hints":"abbrev","levelParams":{params:?},"name":{name},"safety":"safe","type":{ty},"value":{value}}}}}"#
        )
        .unwrap();
        name
    }

    fn thm(&mut self, name: &str, params: &[usize], ty: usize, value: usize) -> usize {
        let name = self.name(0, name);
        writeln!(
            self.text,
            r#"{{"thm":{{"all":[{name}],"levelParams":{params:?},"name":{name},"type":{ty},"value":{value}}}}}"#
        )
        .unwrap();
        name
    }
}

/// Places where a declaration may hold the level `l`.
const PLACES: usize = 17;

/// A declaration with parameters `params` that is well typed if and only if
/// they declare the parameter `l`, which it holds in the given place.
fn holds_level(place: usize, params: &[&str], parameter: &str, wrap: &str) -> Vec<u8> {
    let mut e = Export::new();
    let own: Vec<usize> = params.iter().map(|p| e.name(0, p)).collect();
    let parameter = match params.iter().position(|&p| p == parameter) {
        Some(i) => own[i],
        None => e.name(0, parameter),
    };
    let u = e.name(0, "other");
    let one = e.level(r#""succ":0"#);
    let l = e.level(&format!(r#""param":{parameter}"#));
    let l = match wrap {
        "" => l,
        // Equal to a level without the parameter.
        "imax" => {
            let zero = e.level(&format!(r#""imax":[{l},{one}]"#));
            e.level(&format!(r#""max":[{zero},{one}]"#))
        }
        _ => e.level(&format!(r#""{wrap}":[{one},{l}]"#)),
    };
    let l1 = e.level(&format!(r#""succ":{l}"#));
    let ul = e.level(&format!(r#""param":{u}"#));
    let ul1 = e.level(&format!(r#""succ":{ul}"#));
    let (prop, ty) = (e.sort(0), e.sort(one));
    let (sort, sort1) = (e.sort(l), e.sort(l1));
    let n = e.axiom("N", &[], ty);
    let n = e.constant(n, &[]);
    let z = e.axiom("z", &[], n);
    let z = e.constant(z, &[]);
    let p = e.axiom("P", &[], prop);
    let p = e.constant(p, &[]);
    let h = e.axiom("h", &[], p);
    let h = e.constant(h, &[]);
    // c.{u} : N, k.{u} : Sort (u + 1) → N, q : P → N, s.{u} : Sort (u + 1) → P
    let c = e.axiom("c", &[u], n);
    let c = e.constant(c, &[l]);
    let sort_u1 = e.sort(ul1);
    let k = e.pi(sort_u1, n);
    let k = e.axiom("k", &[u], k);
    let k = e.constant(k, &[l]);
    let q = e.pi(p, n);
    let q = e.axiom("q", &[], q);
    let q = e.constant(q, &[]);
    let s = e.pi(sort_u1, p);
    let s = e.axiom("s", &[u], s);
    let s = e.constant(s, &[l]);
    let b0 = e.bvar(0);
    let n_to_n = e.pi(n, n);
    match place {
        0 => e.axiom("d", &own, sort),
        1 => e.def("d", &own, sort1, sort),
        2 => {
            let id = e.pi(sort, sort);
            let id_value = e.lam(sort, b0);
            e.def("d", &own, id, id_value)
        }
        3 => e.def("d", &own, n, c),
        4 => {
            let v = e.app(k, &[sort]);
            e.def("d", &own, n, v)
        }
        // Dropped by reduction: an argument, a `let`, its type or its body.
        5 => {
            let f = e.lam(sort1, z);
            let v = e.app(f, &[sort]);
            e.def("d", &own, n, v)
        }
        6 => {
            let v = e.let_(sort1, sort, z);
            e.def("d", &own, n, v)
        }
        7 => {
            let v = e.let_(n, c, z);
            e.def("d", &own, n, v)
        }
        8 => {
            let v = e.let_(n, z, c);
            e.def("d", &own, n, v)
        }
        9 => {
            let f = e.lam(n, c);
            e.def("d", &own, n_to_n, f)
        }
        10 => {
            let f = e.lam(n, b0);
            let v = e.app(f, &[c]);
            e.def("d", &own, n, v)
        }
        // In proofs.
        11 => {
            let v = e.app(s, &[sort]);
            e.thm("d", &own, p, v)
        }
        12 => {
            let v = e.let_(n, c, h);
            e.thm("d", &own, p, v)
        }
        13 => {
            let proof = e.app(s, &[sort]);
            let v = e.app(q, &[proof]);
            e.def("d", &own, n, v)
        }
        // In types only.
        14 => {
            let t = e.let_(n, c, n);
            e.def("d", &own, t, z)
        }
        15 => {
            let f = e.lam(n, n);
            let t = e.app(f, &[c]);
            e.axiom("d", &own, t)
        }
        16 => {
            let f = e.lam(n, p);
            let t = e.app(f, &[c]);
            e.thm("d", &own, t, h)
        }
        _ => unreachable!(),
    };
    e.text.into_bytes()
}

#[test]
fn undeclared_universe_parameters() {
    for place in 0..PLACES {
        for wrap in ["", "max", "imax"] {
            for name in ["v", "_hc0"] {
                let declared = check(holds_level(place, &["u", name], name, wrap));
                assert_eq!(declared, None, "place {place}, {wrap} of declared {name}");
                for params in [&[][..], &["u"], &["u", "w"]] {
                    let error = check(holds_level(place, params, name, wrap));
                    assert!(
                        is_reject(&error),
                        "place {place}, {wrap} of {name} undeclared in {params:?}: {error:?}"
                    );
                }
            }
        }
    }
}

/// `inductive W (a : A) : Prop | mk : B → W a` where the sort at the given
/// level is `A` or, if `field`, `B`, and the other one is `Prop`.
fn inductive_with_level(params: &[&str], parameter: &str, field: bool) -> Vec<u8> {
    let mut e = Export::new();
    let own: Vec<usize> = params.iter().map(|p| e.name(0, p)).collect();
    let parameter = match params.iter().position(|&p| p == parameter) {
        Some(i) => own[i],
        None => e.name(0, parameter),
    };
    let levels: Vec<usize> = own.iter().map(|p| e.level(&format!(r#""param":{p}"#))).collect();
    let l = e.level(&format!(r#""param":{parameter}"#));
    let (prop, sort) = (e.sort(0), e.sort(l));
    let (a, b) = if field { (prop, sort) } else { (sort, prop) };
    let w = e.name(0, "W");
    let (mk, rec) = (e.name(w, "mk"), e.name(w, "rec"));
    let (w_const, mk_const) = (e.constant(w, &levels), e.constant(mk, &levels));
    let vars: Vec<usize> = (0..5).map(|i| e.bvar(i)).collect();
    let w_type = e.pi(a, prop);
    let w1 = e.app(w_const, &[vars[1]]);
    let mk_type = e.pi(b, w1);
    let mk_type = e.pi(a, mk_type);
    // (a : A) (motive : W a → Prop) (mk : (b : B) → motive (mk a b)) (t : W a) : motive t
    let w0 = e.app(w_const, &[vars[0]]);
    let motive = e.pi(w0, prop);
    let mk21 = e.app(mk_const, &[vars[2], vars[0]]);
    let minor = e.app(vars[1], &[mk21]);
    let minor = e.pi(b, minor);
    let w2 = e.app(w_const, &[vars[2]]);
    let result = e.app(vars[2], &[vars[0]]);
    let rec_type = [w2, minor, motive, a].iter().fold(result, |body, &ty| e.pi(ty, body));
    writeln!(
        e.text,
        concat!(
            r#"{{"inductive":{{"ctors":[{{"cidx":0,"induct":{w},"isUnsafe":false,"levelParams":{own:?},"#,
            r#""name":{mk},"numFields":1,"numParams":1,"type":{mk_type}}}],"#,
            r#""recs":[{{"all":[{w}],"isUnsafe":false,"k":false,"levelParams":{own:?},"name":{rec},"#,
            r#""numIndices":0,"numMinors":1,"numMotives":1,"numParams":1,"#,
            r#""rules":[],"type":{rec_type}}}],"#,
            r#""types":[{{"all":[{w}],"ctors":[{mk}],"hasEta":false,"hasLargeElim":false,"hasProjections":false,"isImpredicative":true,"isK":false,"isRec":false,"isUnsafe":false,"#,
            r#""levelParams":{own:?},"name":{w},"numIndices":0,"numNested":0,"numParams":1,"type":{w_type}}}]}}}}"#
        ),
        own = own, w = w, mk = mk, rec = rec, rec_type = rec_type, w_type = w_type,
        mk_type = mk_type
    )
    .unwrap();
    e.text.into_bytes()
}

#[test]
fn undeclared_universe_parameters_of_inductives() {
    for field in [true, false] {
        assert_eq!(check(inductive_with_level(&["v"], "v", field)), None, "field: {field}");
        for params in [&[][..], &["u"]] {
            let error = check(inductive_with_level(params, "v", field));
            assert!(is_reject(&error), "undeclared in {params:?}, field: {field}: {error:?}");
        }
    }
}

/// A declaration that uses `w.{u} : Sort (u + 1) → N` at 10000 universe
/// levels, each on `Sort` of the same level, except that one use takes
/// another level's.
fn many_instances(wrong: Option<usize>) -> Vec<u8> {
    const SIDE: usize = 100;
    let mut e = Export::new();
    let params: Vec<usize> = (0..SIDE).map(|i| e.name(0, &format!("u{i}"))).collect();
    let u = e.name(0, "u");
    let one = e.level(r#""succ":0"#);
    let ty = e.sort(one);
    let n = e.axiom("N", &[], ty);
    let n = e.constant(n, &[]);
    let g = e.pi(n, n);
    let g = e.pi(n, g);
    let g = e.axiom("g", &[], g);
    let g = e.constant(g, &[]);
    let ul = e.level(&format!(r#""param":{u}"#));
    let ul1 = e.level(&format!(r#""succ":{ul}"#));
    let sort = e.sort(ul1);
    let w = e.pi(sort, n);
    let w = e.axiom("w", &[u], w);
    let low: Vec<usize> = params.iter().map(|p| e.level(&format!(r#""param":{p}"#))).collect();
    let high: Vec<usize> = low.iter().map(|l| e.level(&format!(r#""succ":{l}"#))).collect();
    let levels: Vec<usize> =
        (0..SIDE * SIDE).map(|i| e.level(&format!(r#""max":[{},{}]"#, low[i % SIDE], high[i / SIDE]))).collect();
    let mut uses: Vec<usize> = (0..levels.len())
        .map(|i| {
            let sort = e.sort(levels[if wrong == Some(i) { i - 1 } else { i }]);
            let w = e.constant(w, &[levels[i]]);
            e.app(w, &[sort])
        })
        .collect();
    while uses.len() > 1 {
        uses = uses.chunks(2).map(|x| if x.len() == 2 { e.app(g, x) } else { x[0] }).collect();
    }
    e.def("d", &params, n, uses[0]);
    e.text.into_bytes()
}

#[test]
fn many_universe_instances() {
    assert_eq!(check(many_instances(None)), None);
    for i in [1, 8191, 8192, 9999] {
        let error = check(many_instances(Some(i)));
        assert!(is_reject(&error), "wrong use {i}: {error:?}");
    }
}
