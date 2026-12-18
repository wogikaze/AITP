# Lean ecosystem: keeping theorem proof terms out of resident memory when checking huge exports

Research date: 2026-12-17. Sources were read mainly from shallow clones of the repositories, with the commit hashes given in the links. The local lean-kernel-arena checkout is at `b990dc5` (2026-12-15). The arena results snapshot is `https://arena.lean-lang.org/results.json`, downloaded 2026-12-14, saved in `AITP/profiling/raw/arena-site-latest.json`. "Documented" means a README, design document or code comment says it. "Inferred" means my own reading.

Context: the 1.56 GB export in the task is the arena's `navier-stokes-euler` test (1,559,685,706 bytes in the arena's `large_tests` list). It is exported from 4 roots plus their dependency closure ([tests/navier-stokes-euler.yaml](https://github.com/leanprover/lean-kernel-arena/blob/b990dc5a18de476941fbd22733678aad961aeb01/tests/navier-stokes-euler.yaml)).

## Q1. lean4export: ordering guarantees, per-declaration behaviour, options

### Takeaway
The exporter deduplicates names, levels and expressions across the whole file and never resets these tables. A theorem's not-yet-seen expressions are written in one contiguous run right before its `thm` line: first the type's, then the value's. All dependency declarations (with their own runs) come before that run. There is no option to leave out proofs, and the file carries no lifetime information. Each "block" (the lines since the previous declaration record) therefore holds the theorem's new nodes, but whether a later line refers back to them is only known at the end of the file.

### Cited Findings
- The standalone lean4export repo is deprecated: "merged into core as of Lean release v4.35.0". The arena uses the bundled `leanexport` for toolchains ≥ v4.35.0 and builds lean4export only for older ones. — [lean4export README](https://github.com/leanprover/lean4export/blob/26cd00e9c7aee06dffe313226ada0edafb58a717/README.md); [lka.py `setup_lean4export` docstring](https://github.com/leanprover/lean-kernel-arena/blob/b990dc5a18de476941fbd22733678aad961aeb01/lka.py#L794-L800)
- Global dedup: `getIdx` looks the item up in `visitedNames` / `visitedLevels` / `visitedExprs` (hash maps keyed by the `Name` / `Level` / `Expr` value). If it is new, the exporter first emits its children (the `rec` argument), then prints the item's line with the next index (`m.size`). The maps live in the exporter's `State` for the whole run (`visitedExprs := HashMap.emptyWithCapacity 10000000`). The only per-constant reset in the main loop is `noMDataExprs := {}` (the mdata-stripping cache). — [core LeanExport/Basic.lean L61-L65, L125-L137, L430-L439](https://github.com/leanprover/lean4/blob/9afc056e21744a3cefba1dc459201b4f3e881c72/src/LeanExport/Basic.lean#L430-L439); same logic in [lean4export Export.lean L36-L40, L80-L93, L425-L437](https://github.com/leanprover/lean4export/blob/26cd00e9c7aee06dffe313226ada0edafb58a717/Export.lean#L80-L93)
- Per-theorem order: `.thmInfo val => dumpDeps val.type; dumpDeps val.value; let cv ← dumpCV …; let value ← dumpExpr val.value; dumpObj (.thm cv value (← dumpNames val.all))`. `dumpDeps` calls `dumpConstant` on every constant in the term (`e.getUsedConstants`), recursively, depth-first. `dumpCV` emits the name, then the level params, then the type expression ("The name, level parameters and type, dumped in this order"). The same shape applies to `def` and `opaque`. — [core Basic.lean L255-L283, L380-L388](https://github.com/leanprover/lean4/blob/9afc056e21744a3cefba1dc459201b4f3e881c72/src/LeanExport/Basic.lean#L255-L283)
- Top-level order: with no explicit list, `constants := env.constants.toList.map Prod.fst` (core). The old repo also applied `.filter (!·.isInternal)`. Each constant is dumped "with its dependencies, so the export is closed under them". — [core Basic.lean L425-L439](https://github.com/leanprover/lean4/blob/9afc056e21744a3cefba1dc459201b4f3e881c72/src/LeanExport/Basic.lean#L425-L439); [lean4export Main.lean](https://github.com/leanprover/lean4export/blob/26cd00e9c7aee06dffe313226ada0edafb58a717/Main.lean)
- Options are only `--export-mdata`, `--export-unsafe` and `--ignore-missing`. There is no proof-less mode. — [core Basic.lean L116-L118](https://github.com/leanprover/lean4/blob/9afc056e21744a3cefba1dc459201b4f3e881c72/src/LeanExport/Basic.lean#L116-L118); [lean4export README "Options"](https://github.com/leanprover/lean4export/blob/26cd00e9c7aee06dffe313226ada0edafb58a717/README.md)
- The format spec (3.1.0) only says the file is "a sequence of primitives … and declarations … where related elements of an inductive … are grouped together". It gives no formal ordering guarantee beyond ids referring backwards. — [format_ndjson.md](https://github.com/leanprover/lean4export/blob/26cd00e9c7aee06dffe313226ada0edafb58a717/format_ndjson.md)
- The current core master writes format/exporter version "3.2.0". Susz describes 3.2 as adding the inductive flags of the kernel renovation (lean4#16595), not as changing the order. — [core Basic.lean L401-L412](https://github.com/leanprover/lean4/blob/9afc056e21744a3cefba1dc459201b4f3e881c72/src/LeanExport/Basic.lean#L398-L415); [Susz README](https://github.com/jasisz/susz/blob/cc361832fa8da16bc82cb0c8c3130ca55adc5d3d/README.md)
- Kefir relies on this layout: "every referrer comes later in the file", and a declaration's "block" is the rows since the previous declaration record. — [kefir prescan.rs L1-L24](https://github.com/dmitrykorolev/kefir/blob/4ed5a3b187795e477946d9327dc31096c65041c3/src/decode/prescan.rs#L1-L24)

### Inferences
- A theorem's own block is: dependency declarations first (each followed by its record), then this theorem's new names/levels, its new type nodes, its new value nodes, and finally the `thm` line. The type nodes come before the value nodes in the block, so "first introduced by the type" and "first introduced by the value" are separated by position. A value node can still reuse a type node, and later declarations can reuse either.
- The top level follows the `env.constants` map order plus depth-first dependencies, not module or source order. Proofs that share large subterms (the 82% − 72% ≈ 10% "proof-only but used by more than one theorem" class) may therefore sit far apart in the file.
- Dedup is structural and global, so a subterm first written inside theorem A's proof is referenced by id from any later declaration, including a later declaration's *type*. This is why "proof-only" cannot be decided online.

### Gaps
- I did not find a written guarantee (spec or docs) that the block structure will stay this way. It is an implementation property of `dumpConstant`. The core repo's `doc/dev/export_format.md`, referenced from Basic.lean, is not in the tree at `9afc056`.
- I did not check which exact Lean toolchain produced the 3.1.0 navier export, or whether its exporter predates the core merge. The task says format 3.1.0, and the arena's Mathlib test pins v4.36.0.

## Q2. Arena competitors: who streams, who keeps everything, who drops proofs

### Takeaway
Three arena checkers keep proofs out of memory for large inputs using **lifetime information computed before checking**:
- **kefir**: a reverse pre-scan pass. Proof rows are renumbered into a separate region backed by a temporary file, written out and `MADV_DONTNEED`-ed after each block.
- **rpylean**: a pre-scan of reference counts (one byte per expression), with a two-slab DAG. Still-referenced scratch nodes are promoted when the scratch slab is reset.
- **gruszka/pestka**: `susz pack` converts the text once into a binary file whose single-theorem proofs sit in their own blocks, and the checker decodes a block only when that theorem is checked.

con-ron-stream does a single text parse into a 16-byte/expression on-disk file and materializes proofs lazily from it. The official kernel, lean4lean and nanoda keep everything. All of these pay either a pre-scan or an extra conversion pass. None does what AITP wants: a single text parse with no lifetime information and no re-read.

### Cited Findings
**Arena RSS (results.json, 2026-12-14; RSS in MiB, instructions in G):**

| checker | mathlib | navier-stokes-euler | cedar | init |
| --- | --- | --- | --- | --- |
| kefir | 1110 / 1490 | 427 / 336 | 272 / 166 | 215 / 61 |
| rpylean | 1387 / 452 | 469 / 106 | 342 / 58 | 169 / 24 |
| gruszka | 1881 / 425 | 627 / 114 | 555 / 57 | 400 / 23 |
| con-ron-stream | 3485 / 3490 | 1030 / 1161 | declined | 440 / 175 |
| con-ron | 4239 / 3440 | 1101 / 1148 | declined | 459 / 172 |
| slean | 4734 / 424 | 1443 / 107 | 988 / 57 | 487 / 22 |
| nano-lean | 5297 / 316 | 2655 / 83 | 2141 / 48 | 1428 / 19 |
| nanoda | 6083 / 5774 | 1609 / 2957 | 1125 / 454 | 528 / 224 |
| lean4lean | 10144 / 14545 | rejected | 1430 / 1177 | 587 / 567 |
| official | 10152 / 12097 | 2551 / 4031 | 1438 / 883 | 603 / 402 |

Source: [arena results.json](https://arena.lean-lang.org/results.json), snapshot of 2026-12-14. leck-kernel is not in this snapshot.

**kefir (Rust, single-threaded; lowest arena RSS on the large inputs):**
- README: "Input streams through. Each declaration is checked as soon as its record is read, and the working storage for checking it is released afterwards. The export's text is never held whole; each decoded expression is kept as one compact 16-byte row for the rest of the run." It also claims the lowest peak memory of any checker on Mathlib, Navier–Stokes, CSLib, Cedar, Std and Init (arena 2026-12-08). — [kefir README L12-L21, L103-L106](https://github.com/dmitrykorolev/kefir/blob/4ed5a3b187795e477946d9327dc31096c65041c3/README.md)
- Pre-scan: "class every export expression row as proof or not, in one reverse pass over a seekable lean4export file". Classification rules:
  - "A theorem's value root confers proof; every other declaration root … confers permanent."
  - "A permanent row makes its children permanent … a proof row makes its children proof."
  - "A proof child below the first row of its parent's block is permanent."
  - The file is read backwards in 8 MiB windows (`pread`). Common line layouts are matched byte-for-byte, and other lines fall back to serde_json.
  - The result is a bit per row. It is "a hint, never an input validation result".

  — [kefir src/decode/prescan.rs L1-L45](https://github.com/dmitrykorolev/kefir/blob/4ed5a3b187795e477946d9327dc31096c65041c3/src/decode/prescan.rs#L1-L45)
- Renumbering:
  - Permanent rows take ids `0..P`. Proof rows take `proof_lo..proof_hi` from a page boundary, and generated rows come after them.
  - Each export reference is translated through "one directory entry per 64 rows: the class bits and the count of proof rows before them".
  - The main pass verifies the hint ("a proof row naming a proof row of an earlier block … contradicts it"). A contradiction restarts the run in streaming mode.

  — [kefir src/syntax/expressions/renumber.rs L1-L20](https://github.com/dmitrykorolev/kefir/blob/4ed5a3b187795e477946d9327dc31096c65041c3/src/syntax/expressions/renumber.rs#L1-L20)
- Release: one `mmap` reservation holds all rows. With release enabled, it is a MAP_PRIVATE mapping of an unnamed `O_TMPFILE`, with the proof range `posix_fallocate`d. "Releasing proof pages writes their bytes to the same offsets of the file with `pwrite`, then drops the private copies (`MADV_DONTNEED`). Linux then serves the next access to those pages from the file". Release happens in `declaration_decoded()` ("proof rows of earlier blocks may leave the process"). — [kefir nodes/region.rs L1-L35](https://github.com/dmitrykorolev/kefir/blob/4ed5a3b187795e477946d9327dc31096c65041c3/src/syntax/expressions/nodes/region.rs#L1-L35); [expressions.rs `declaration_decoded`](https://github.com/dmitrykorolev/kefir/blob/4ed5a3b187795e477946d9327dc31096c65041c3/src/syntax/expressions.rs#L862-L876)
- Activation: "On Linux, a regular file of at least 640 MiB is first pre-scanned and then checked with renumbered expression ids". The CLI opts in to proof-row release. — [kefir src/run.rs L216-L229](https://github.com/dmitrykorolev/kefir/blob/4ed5a3b187795e477946d9327dc31096c65041c3/src/run.rs#L216-L229); [src/main.rs L57-L61](https://github.com/dmitrykorolev/kefir/blob/4ed5a3b187795e477946d9327dc31096c65041c3/src/main.rs#L57-L61)
- Other memory measures: most caches are "fixed-size tables of at most 2¹⁹ slots that overwrite on collision", and up to 20 MiB of evaluator state is carried between declarations. — [kefir README L96-L102](https://github.com/dmitrykorolev/kefir/blob/4ed5a3b187795e477946d9327dc31096c65041c3/README.md)

**rpylean (RPython, arena run `./rpylean-c check "$IN"`, default jobs = 1):**
- "For seekable NDJSON files, a reference-counting pre-pass lets the real pass reclaim proof terms". With jobs > 1 it uses a fused parallel pre-scan plus a MAP_SHARED DAG pre-parse (`fork()` + `pread()`). Otherwise it uses `try_prescan_refcounts`. — [rpylean cli.py L393-L425](https://github.com/Julian/rpylean/blob/0548b56ba682f142dbec2166ec143257757dffed/rpylean/cli.py#L393-L425); [_parser/_parallel.py L1-L50](https://github.com/Julian/rpylean/blob/0548b56ba682f142dbec2166ec143257757dffed/rpylean/_parser/_parallel.py#L1-L50)
- `set_refcount(..., compact_proofs=True)`: the `FlatDAG` uses "a two-slab layout that promotes persistent declaration subgraphs into a permanent live slab and reclaims checked proof terms". It is enabled only when the node count is at least `DAG_COMPACT_MIN_NODES = 32*1024*1024`.
  - Reference counts are one saturating byte per expression (`sat_add_u8`). Each parsed reference decrements the count when `0 < c < 255`.
  - `ref_live_dag_id` promotes the reachable subgraph of declaration roots into the live slab.
  - `reset_scratch` runs when the scratch window exceeds `DAG_SCRATCH_RESET_THRESHOLD = 2097152` nodes. It promotes scratch nodes with `rc != 0` into the live slab, records a forwarding entry in `ie_to_live`, and zeroes or releases the scratch pages.
  - Nodes take 3 × u32 (12 bytes).

  — [rpylean parser.py L197-L290](https://github.com/Julian/rpylean/blob/0548b56ba682f142dbec2166ec143257757dffed/rpylean/parser.py#L197-L290); [_objects/_dag_scratch.py L26-L31, L335-L385](https://github.com/Julian/rpylean/blob/0548b56ba682f142dbec2166ec143257757dffed/rpylean/_objects/_dag_scratch.py#L335-L385)
- The arena's pinned rpylean rev is `18523c7`; I read `0548b56` (2026-12-15). — [checkers/rpylean.yaml](https://github.com/leanprover/lean-kernel-arena/blob/b990dc5a18de476941fbd22733678aad961aeb01/checkers/rpylean.yaml)

**Susz / gruszka / pestka (jasisz):**
- Susz is "about ten times smaller than the ndjson" (Mathlib: 6.18 GB of ndjson vs 637 MB of Susz). "Proofs used by only one theorem sit in their own blocks. A checker can skip them until it needs them". — [Susz README L15-L25](https://github.com/jasisz/susz/blob/cc361832fa8da16bc82cb0c8c3130ca55adc5d3d/README.md)
- Canonical layout: "An expression that only one theorem's value reaches, directly or only through other such expressions, goes into that theorem's block … Every other expression stays in MAIN". A block refers to MAIN through a "frontier" list, a sparse list of MAIN items, using relative indices. — [Susz spec §9, §6](https://github.com/jasisz/susz/blob/cc361832fa8da16bc82cb0c8c3130ca55adc5d3d/docs/spec.md#L609-L614); [spec §6 L352-L376](https://github.com/jasisz/susz/blob/cc361832fa8da16bc82cb0c8c3130ca55adc5d3d/docs/spec.md#L352-L376)
- `pack` "reads the export once … What it does hold is the expressions: a 1-byte kind, two 4-byte columns for the children and a 4-byte owner for each one". Mathlib has 105 M expressions. With 1 thread pack takes 34.0 G instructions, 1652 MB footprint and 2053 MB max RSS (M2 Pro). Owners are merged as lines are read (two different owners → MAIN), then a "walk back" assigns positions. — [Susz README L69-L86](https://github.com/jasisz/susz/blob/cc361832fa8da16bc82cb0c8c3130ca55adc5d3d/README.md); [src/pack/pk.rs L1-L60](https://github.com/jasisz/susz/blob/cc361832fa8da16bc82cb0c8c3130ca55adc5d3d/src/pack/pk.rs#L1-L60); [src/pack/write.rs L1-L10](https://github.com/jasisz/susz/blob/cc361832fa8da16bc82cb0c8c3130ca55adc5d3d/src/pack/write.rs#L1-L10)
- Decoding Susz for Mathlib with "each block at its theorem" costs 13.6 G instructions, 198 MiB footprint. — [Susz README L345-L357](https://github.com/jasisz/susz/blob/cc361832fa8da16bc82cb0c8c3130ca55adc5d3d/README.md)
- The gruszka arena entry runs `susz pack "$in" "$tmp"` and then `gruszka "$tmp"`. Gruszka: "environment expressions remain Susz ids, proof blocks stay as bytes until their theorem is checked". Pestka: "reads a theorem's proof from the Susz file only when the theorem is checked". — [gruszka scripts/arena-run](https://github.com/jasisz/gruszka/blob/32c4ef475076492fb33bf051a75215a197b65c15/scripts/arena-run); [checkers/gruszka.yaml](https://github.com/leanprover/lean-kernel-arena/blob/b990dc5a18de476941fbd22733678aad961aeb01/checkers/gruszka.yaml); [checkers/pestka.yaml](https://github.com/leanprover/lean-kernel-arena/blob/b990dc5a18de476941fbd22733678aad961aeb01/checkers/pestka.yaml)

**con-ron-stream (experimental, unverified driver for con-ron):**
- Three passes:
  1. Stream the NDJSON once. Encode "every `ExprRec` into a fixed 16-byte `DiskExpr` written sequentially to `exprs.bin`". Intern names lazily ("88.5% of name entries are dead binder names").
  2. `mmap` `exprs.bin` read-only (`MADV_RANDOM`) and materialize only persistent roots. Use a sparse `pers_map.bin` (N × u32) mapping export id → persistent id, and lazy placeholders for theorem/opaque values.
  3. Per theorem, materialize the proof from the mmap into a worker scratch tier, check it, and wipe the tier.
- RH/GRH export (61.57 GB, 1.065 G expressions, "90.85% of expressions are proof-only"): 6.72 GiB MaxRSS, against 44.56 GiB for stock con-ron and 82.6 GiB for `leanchecker`.

— [CON-RON-STREAM.md](https://github.com/liaoliaojun/con-ron/blob/92e8450df937bbdbe45a629a2e69dbfb6e7e977c/CON-RON-STREAM.md)

**Others:**
- slean: in the arena NDJSON path, the reader "parses chunks of the NDJSON export in parallel into a contiguous hash-consed term store", 24-byte nodes. Proof streaming exists only for `.olean` closures ("streaming compressed proof blobs into bounded worker overlays"). — [checkers/slean.yaml](https://github.com/leanprover/lean-kernel-arena/blob/b990dc5a18de476941fbd22733678aad961aeb01/checkers/slean.yaml)
- lazylean: "Declarations are checked by worker processes forked after the export has been parsed, so the parse and the interned terms are shared". — [checkers/lazylean.yaml](https://github.com/leanprover/lean-kernel-arena/blob/b990dc5a18de476941fbd22733678aad961aeb01/checkers/lazylean.yaml)
- leck-kernel: "Four workers share one decoded export". — [checkers/leck-kernel.yaml](https://github.com/leanprover/lean-kernel-arena/blob/b990dc5a18de476941fbd22733678aad961aeb01/checkers/leck-kernel.yaml)
- Official `leanchecker --from-export`:
  - `LeanExport.parseStream` builds `names/levels/exprs : Array` and a `constMap : HashMap Name ConstantInfo` for the whole file.
  - `env.toKernelEnv.replay exportEnv.constMap` then runs.
  - Replay adds each `Declaration.thmDecl info` to a `Kernel.Environment` that keeps it.
  - Keep-all; 10.1 GB on Mathlib.

  — [core LeanChecker.lean](https://github.com/leanprover/lean4/blob/9afc056e21744a3cefba1dc459201b4f3e881c72/src/LeanChecker.lean); [LeanExport/Parse.lean L40-L50](https://github.com/leanprover/lean4/blob/9afc056e21744a3cefba1dc459201b4f3e881c72/src/LeanExport/Parse.lean#L40-L50); [Lean/Replay.lean](https://github.com/leanprover/lean4/blob/9afc056e21744a3cefba1dc459201b4f3e881c72/src/Lean/Replay.lean)
- nanoda_lib and lean4lean: their READMEs say nothing about memory reduction. nanoda reads the export from stdin (`use_stdin`). Both have high arena RSS (6.1 GB and 10.1 GB on Mathlib). — [nanoda_lib README](https://github.com/ammkrn/nanoda_lib/blob/7aa17cf6d5aca6a298db935f5a317076db2d1e25/README.md); [lean4lean README](https://github.com/digama0/lean4lean/blob/932afa1419f8c9f21717cb01578cdd4d709df6be/README.md)

### Inferences
- Kefir's "proof" class is the same as Susz's single-theorem block (72% in the task's data). A row that is proof-reachable but used by more than one block is "permanent" in both. Neither tries to reclaim the ~10% of rows shared between proofs.
- Every low-RSS design in the arena gets lifetime information with an extra pass:
  - kefir: a reverse pre-scan of the text, with byte-pattern matching that only extracts child ids.
  - rpylean: a forward refcount pre-scan.
  - Susz: a full conversion pass, after which reading the binary is cheap (13.6 G vs 34 G instructions on Mathlib).
  - con-ron-stream: one text parse into a binary spill file, then two passes over the binary.

  For AITP's "no second text parse" rule, con-ron-stream's shape fits best (parse text once, spill fixed-size records, re-read only binary). Kefir's shape fits only if its pre-scan costs much less than a full parse. I could not find a number for that.
- An idea taken from kefir's region trick: proof rows can be released after their block without knowing they are dead. A MAP_PRIVATE file mapping plus `pwrite` + `MADV_DONTNEED` keeps them addressable, and a later reference just faults the 4 KiB page back in. Without kefir's renumbering, permanent and proof rows are interleaved. Each late reference would then bring back a whole page (256 rows at 16 B), so the saving depends on how clustered late references are. Promoting a row on reference, as rpylean does (copy into a live slab and record a forwarding entry), avoids page-level residency, but needs an id-forwarding structure.
- RSS accounting: GNU time's `%M` comes from `wait4` rusage. ru_maxrss for children is "the resident set size of the largest child, not the maximum resident set size of the process tree". VmRSS includes `RssFile`, so touched pages of a file mapping count toward RSS.
  - A pre-pass or packer that runs as a separate process (gruszka's `susz pack` then `gruszka`) is measured as max(pass, checker), not the sum.
  - Pages of mmap-ed spill files count while resident, which is why kefir drops them with `MADV_DONTNEED`.

  — [getrusage(2)](https://man7.org/linux/man-pages/man2/getrusage.2.html); [proc_pid_status(5)](https://man7.org/linux/man-pages/man5/proc_pid_status.5.html)

### Gaps
- Kefir's pre-scan cost in instructions or wall time is not documented anywhere I found. Its total Mathlib cost (1490 G) is dominated by checking, so the pre-scan's share cannot be read off the arena numbers.
- rpylean's arena run on navier (27.7 M exprs < 32 M threshold) probably does *not* compact. That is inferred from the threshold, not measured. Its 469 MiB there would then be keep-all at 12 B/node plus overhead.
- I did not read the nanoda_lib or lean4lean code in depth. "Keeps everything" for them rests on their RSS and the lack of any documented streaming.

## Q3. Lean 4 itself: .olean, mmap, and whether the kernel ever unfolds theorem values

### Takeaway
The Lean 4 C++ kernel **never delta-unfolds theorems**. `is_delta` uses `has_value()`, which is true only for definitions; the source says theorems "are treated like opaque declarations". Theorem bodies are therefore needed only to check that theorem. Dropping them afterwards is sound and does not change any later verdict, as long as the checker follows the reference kernel on this point. Lean's own tooling avoids loading proofs in two ways. `.olean` files are compacted regions loaded by mmap, so untouched bytes are not resident. Under the module system, theorem bodies are never public: a theorem is exported to importers as an axiom.

### Cited Findings
- `declaration.h`: "type checking. Theorems used to be like that; now they are treated like opaque declarations." `bool has_value(bool allow_opaque = false) const { return is_definition() || (allow_opaque && (is_theorem() || is_opaque())); }` — [lean4 src/kernel/declaration.h L470-L476](https://github.com/leanprover/lean4/blob/9afc056e21744a3cefba1dc459201b4f3e881c72/src/kernel/declaration.h#L470-L476)
- `type_checker::is_delta` returns the constant only `if (info->has_value() && …)`, using the default `allow_opaque = false`. This is the only entry point for `unfold_definition` and for lazy delta reduction in `is_def_eq`. — [lean4 src/kernel/type_checker.cpp L566-L576, L1048-L1095](https://github.com/leanprover/lean4/blob/9afc056e21744a3cefba1dc459201b4f3e881c72/src/kernel/type_checker.cpp#L566-L576)
- Module system:
  - "A theorem exported as an axiom is fully determined by its signature, so do not wait for the proof", where `.thm` exported kind `.axiom` gives `.axiomInfo { sig with isUnsafe := false }`.
  - `OLeanLevel` has `exported`, `server` and `private` levels, written as separate files (`.olean`, `.olean.server`, `.olean.private`).
  - "When using the module system without `import all`, `OLeanLevel.exported` is imported, else `OLeanLevel.private`."

  — [lean4 src/Lean/Environment.lean L1223-L1237, L1900-L1928, L1980-L1990, L2205-L2208](https://github.com/leanprover/lean4/blob/9afc056e21744a3cefba1dc459201b4f3e881c72/src/Lean/Environment.lean#L1223-L1237)
- Reference manual: "`theorem` and `opaque` never expose their body". `by` proofs in the public scope go into the private scope. — [Lean reference 4.25.0, Module System / Visibility](https://lean-lang.org/doc/reference/4.25.0/The-Module-System/Visibility/)
- Compacted regions: "A compacted region holds multiple Lean objects in a contiguous memory region, which can be read/written to/from disk. Objects inside the region do not have reference counters and cannot be freed individually. The contents of `.olean` files are compacted regions." It has an `isMemoryMapped` flag, and "`key` is hashed to derive a deterministic mmap base address". — [lean4 src/Lean/CompactedRegion.lean L11-L80](https://github.com/leanprover/lean4/blob/9afc056e21744a3cefba1dc459201b4f3e881c72/src/Lean/CompactedRegion.lean)
- Kernel replay of an export keeps every `ConstantInfo`, theorem values included, in a `HashMap` and then in the `Kernel.Environment`. No dropping. — [LeanChecker.lean](https://github.com/leanprover/lean4/blob/9afc056e21744a3cefba1dc459201b4f3e881c72/src/LeanChecker.lean); [Replay.lean L59-L101](https://github.com/leanprover/lean4/blob/9afc056e21744a3cefba1dc459201b4f3e881c72/src/Lean/Replay.lean#L59-L101)

### Inferences
- Since the reference kernel never unfolds a theorem, after a `thm` is checked a checker needs only its name, level params and type. Discarding a theorem's value cannot change a later verdict, unless the checker itself deliberately unfolds theorems; kefir and gruszka document no such feature. The Susz spec makes the same point: "Only a checker that unfolds theorem values needs the proof blocks of dependencies" ([spec §7 L441-L458](https://github.com/jasisz/susz/blob/cc361832fa8da16bc82cb0c8c3130ca55adc5d3d/docs/spec.md#L441-L458)).
- What remains is not the theorem *value* but the shared expression *nodes* a value introduced, which later declarations may reference by id. That is an artefact of the exporter's global dedup (Q1), not of kernel semantics.
- Lean's own "lazy proofs" are (a) mmap with demand paging and (b) leaving proofs out of the public olean. There is no Coq-style lazy/opaque proof loading in the kernel environment. I found no API that loads a proof body on demand from disk, apart from the separate `.olean.private` level.

### Gaps
- I did not find the commit or date when Lean 4 started treating theorems as opaque in the kernel. The comment does not say.
- Mathlib-scale `Environment` memory figures (for example RSS of `import Mathlib` with mmap vs without) were not found in this pass. Zulip searches turned up only general memory complaints ([Zulip archive search results, e.g. "Memory consumption of mathlib"](https://leanprover-community.github.io/archive/stream/113489-new-members/topic/Memory.20consumption.20of.20mathlib.html)).

## Q4. Lean Kernel Arena: how RSS and instructions are measured

### Takeaway
The arena wraps each run as `perf stat -e task-clock -e instructions -- time -f … %M -- <cmd>`. RSS is GNU time's max RSS of the child, which is the largest single process in the tree, file-backed resident pages included. Instructions are perf's `instructions` count, which includes child processes. Whether kernel-mode instructions are counted depends on `perf_event_paranoid`; the CI comments say "user-space-only at paranoid=2", but a CI step also tries to set it to -1. The large tests (mathlib, navier-stokes-euler) are `skip-on-ci: true`, so they are measured outside the normal CI matrix.

### Cited Findings
- The command is built as `perf stat -j -o … -e task-clock -e instructions -- time -f "real_seconds=%e\nuser_seconds=%U\nsys_seconds=%S\nmax_rss_kb=%M" -o … -- cmd`. `max_rss = max_rss_kb * 1024`. — [lka.py L487-L590](https://github.com/leanprover/lean-kernel-arena/blob/b990dc5a18de476941fbd22733678aad961aeb01/lka.py#L487-L590)
- CI runner: "Namespace runner: unlike GitHub-hosted runners it exposes a vPMU, so perf instruction counts work (user-space-only at paranoid=2)". The "Check perf support" step runs `sudo sysctl -w kernel.perf_event_paranoid=-1` (`continue-on-error: true`). — [.github/workflows/build-and-deploy.yml L84-L160](https://github.com/leanprover/lean-kernel-arena/blob/b990dc5a18de476941fbd22733678aad961aeb01/.github/workflows/build-and-deploy.yml#L84-L160)
- `tests/mathlib.yaml` and `tests/navier-stokes-euler.yaml` both have `skip-on-ci: true` and `compare-perf: true`. The mathlib timeout is 4120 s and the navier one 1840 s. — [tests/mathlib.yaml](https://github.com/leanprover/lean-kernel-arena/blob/b990dc5a18de476941fbd22733678aad961aeb01/tests/mathlib.yaml); [tests/navier-stokes-euler.yaml](https://github.com/leanprover/lean-kernel-arena/blob/b990dc5a18de476941fbd22733678aad961aeb01/tests/navier-stokes-euler.yaml)
- Per-group summaries use `rss_max = max(r.max_rss for members)`. — [lka.py L2852](https://github.com/leanprover/lean-kernel-arena/blob/b990dc5a18de476941fbd22733678aad961aeb01/lka.py#L2845-L2855)
- ru_maxrss of children is "the resident set size of the largest child, not the maximum resident set size of the process tree". VmRSS is "the sum of RssAnon, RssFile, and RssShmem". — [getrusage(2)](https://man7.org/linux/man-pages/man2/getrusage.2.html); [proc_pid_status(5)](https://man7.org/linux/man-pages/man5/proc_pid_status.5.html)

### Inferences
- File-backed pages of an mmap-ed input or spill file count toward the measured peak while they are mapped and resident. Reading with `pread` into a bounded buffer, or explicitly `MADV_DONTNEED`-ing consumed ranges, avoids this.
- If the large-test machine runs at paranoid=2, kernel-side work (`pread`, page faults on a spill file, `pwrite`) does not add to the instruction score. Only user-space decoding of the re-read data does. This favours "spill compact binary records and re-read them" over "re-parse NDJSON", but it is unverified for the machine that runs the large tests.

### Gaps
- I could not confirm which machine runs the `skip-on-ci` large tests, or its `perf_event_paranoid` setting. That determines whether syscall and page-fault instructions are counted.
- I found no written arena rule or discussion that limits memory tricks (forked helper processes, spill files in TMPDIR). con-ron-stream (temp cache dir) and gruszka (temp `.susz` file in TMPDIR) both use disk and are accepted entries.
