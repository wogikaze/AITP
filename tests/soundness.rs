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
