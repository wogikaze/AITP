#![cfg(all(feature = "attribution", target_os = "linux", target_arch = "x86_64"))]

use serde_json::Value;
use std::process::Command;

#[test]
fn joined_declarations_and_worker_memory() {
    let root = std::env::temp_dir().join(format!("aitp-attr-{}", std::process::id()));
    std::fs::create_dir(&root).unwrap();
    let input = root.join("input.ndjson");
    std::fs::write(&input, r#"{"meta":{"format":{"version":"3.1.0"}}}
{"in":1,"str":{"pre":0,"str":"P"}}
{"in":2,"str":{"pre":0,"str":"x"}}
{"in":3,"str":{"pre":0,"str":"idP"}}
{"ie":0,"sort":0}
{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}
{"const":{"name":1,"us":[]},"ie":1}
{"forallE":{"binderInfo":"default","body":1,"name":2,"type":1},"ie":2}
{"bvar":0,"ie":3}
{"ie":4,"lam":{"binderInfo":"default","body":3,"name":2,"type":1}}
{"thm":{"all":[3],"levelParams":[],"name":3,"type":2,"value":4}}
"#).unwrap();
    for threads in ["1", "2"] {
        let dir = root.join(threads);
        let status = Command::new(env!("CARGO_BIN_EXE_aitp"))
            .arg(&input)
            .env("AITP_THREADS", threads)
            .env("AITP_ATTR_DIR", &dir)
            .env("AITP_HC_STATS", "1")
            .env("AITP_HC_TRACE_DECL", "11")
            .status().unwrap();
        assert!(status.success());
        let rows = |name: &str| -> Vec<Value> {
            std::fs::read_to_string(dir.join(name)).unwrap().lines()
                .map(|line| serde_json::from_str(line).unwrap()).collect()
        };
        let decls = rows("decls.ndjson");
        assert_eq!(decls.len(), 2);
        let memory = rows("memory.ndjson");
        assert!(memory.iter().any(|m| m["event"] == "rss" && m["VmHWM"].is_number()));
        for d in &decls {
            assert_eq!(d["path"], "hc");
            assert_eq!(d["outcome"], "ok");
            assert!(d["hc"]["counts"].is_object());
            assert_eq!(d["instr"].is_null(), d["unit"] == "ns");
            assert_eq!(d["worker"].is_number(), threads == "2");
            let m = memory.iter().find(|m| m["event"] == "tables" && m["ts_ns"] == d["ts_ns"]
                && m["tid"] == d["tid"]).unwrap();
            assert_eq!(m["tables"]["memo"]["len"], d["memo"]);
            assert!(m["tables"]["ids"]["capacity"].is_number());
        }
        assert!(decls.iter().any(|d| d["line"] == 11 && d["kind"] == "thm"));
        assert!(rows("trace.ndjson").iter().all(|t| t["line"] == 11));
    }
    std::fs::remove_dir_all(root).unwrap();
}
