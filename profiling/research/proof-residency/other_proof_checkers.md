# How proof checkers other than Lean check huge proof objects without keeping them all in memory

Scope: HOL Light / OpenTheory / HOL import pipelines, Coq/Rocq, Metamath and Metamath Zero, Dedukti / Kontroli / Lambdapi / hol2dk, Isabelle, LFSC (SMT proofs), DRAT (SAT proofs), and proof-compression work. For each technique the notes give the mechanism, who uses it, whether it needs lifetime information from the producer, whether it needs two passes, its costs, and soundness risks.

AITP framing used for the "Inferences" bullets: lean4export NDJSON, a global hash-consed DAG with integer ids, no lifetime information, one pass only (instruction budget ≤ 0.9× of a competitor that keeps about 10 B/expr), peak RSS ≤ 0.8× of that competitor, no full preload. Re-reading dropped proofs from the file is already excluded.

Primary sources for the source-code claims were downloaded and read directly (Coq 8.15.1 `vernac/library.ml`, `vernac/opaques.ml`, `checker/check.ml`, `checker/mod_checking.ml`; Isabelle `src/HOL/Import/import_rule.ML` and `offline/offline.ml`; Dedukti `api/env.ml`; `mmverify.py`; the hol2dk README; and the PDFs of the MM0, Kontroli, Obua–Skalberg, Hurd and Abrahamsson papers).

---

## Q1. HOL Light / OpenTheory articles, the Candle/CakeML reader, and HOL proof-recording pipelines (Obua–Skalberg, Kaliszyk–Krauss, hol2dk, HOLTrace)

### Takeaway
In the HOL world, bounded memory always comes from **explicit lifetime information placed in the stream**. OpenTheory's `remove` (ref plus delete) and `pop`, and the Isabelle importer's "negative index means last use, delete after this read", are the two main forms. In the import pipelines this information is **not produced by the prover online**. A separate offline whole-trace pass computes it (Kaliszyk–Krauss "offline garbage collection", hol2dk `use`/`purge`), and that pass costs a lot of memory and time. A consumer reading a trace without lifetimes (ProofTrace, HOLTrace, both of which, like lean4export, number objects with global counters) has no comparable mechanism.

### Cited Findings
**OpenTheory article format (Hurd), v6 of 2014-11-20, replacing v5 of 2010-08-09**
- The virtual machine has "a stack containing values of type object" and "a dictionary mapping keys of type int to values of type object". Both start empty. Each command line "is immediately executed" and "after a command has been executed it is discarded". At the end "the stack and dictionary are discarded". — [OpenTheory Article Format](http://www.gilith.com/opentheory/article.html)
- `def` pops a key k, peeks the top object x, and maps k to x (x stays on the stack). `ref` pushes the stored object and "reads the dictionary, but does not change it". `remove` "is exactly the same as the ref command, except that it also deletes the entry from the dictionary". `pop` discards the top of the stack. — [OpenTheory Article Format](http://www.gilith.com/opentheory/article.html)
- The format specification itself says nothing about memory or GC. Lifetimes are implied only by `remove`, `pop` and end-of-article discard. — [OpenTheory Article Format](http://www.gilith.com/opentheory/article.html)
- Scale data point: the whole OpenTheory standard library compiled to a single article has 965,433 commands (211,058 primitive inferences when the library is split into packages). — [Hurd, "The OpenTheory Standard Theory Library" (NFM 2011)](https://www.gilith.com/papers/stdlib.pdf)

**Candle / CakeML verified OpenTheory reader (Abrahamsson)**
- The checker "reads proofs in the OpenTheory article format", is synthesized from HOL4 functions to CakeML, and uses the Candle kernel. — [Abrahamsson, "A verified proof checker for higher-order logic", JLAMP 2020 (Chalmers record)](https://research.chalmers.se/en/publication/517007)
- Its machine state is a record with `stack : object list` and `dict : object num_map` plus a theorem stack. `remove` is implemented as `push obj (delete_dict (Num n) s)`. The dictionary "enables persistent storage of objects that would otherwise be consumed by stack operations". — [Abrahamsson licentiate thesis PDF](https://research.chalmers.se/publication/518306/file/518306_Fulltext.pdf)
- The top-level program `process_lines` reads one line at a time from an input stream (`TextIO.inputLine`) and processes it until the input is exhausted, so the article text is streamed and never held whole. — [same thesis](https://research.chalmers.se/publication/518306/file/518306_Fulltext.pdf)
- The soundness theorem holds "up to failure from running out of memory" (`extend_with_resource_limit`). Running out of memory is a permitted abort, not a soundness hole. — [same thesis](https://research.chalmers.se/publication/518306/file/518306_Fulltext.pdf)

**Obua & Skalberg, "Importing HOL into Isabelle/HOL" (IJCAR 2006)**
- "A proof in main memory is not a tree, but a DAG; unfolding this DAG into a tree when saving can lead to exponential blow-up." When saving, they αβη-normalise terms, simplify REFL-trivial steps, save "each shared proof … into a separate XML file" with parents holding only a link, and "share all the terms and types within that proof, using a DAG representation". — [Obua & Skalberg PDF](https://static.aminer.org/pdf/PDF/000/071/753/importing_hol_into_isabelle_hol.pdf)
- Result: base HOL4 gives 80,000 files and 350 MB (13 MB gzipped), base HOL Light gives 130,000 files and 229 MB. The Jordan Curve theorem produced about 1,000,000 files and "unix commands like ls broke down". They recommend designing a dedicated format instead. — [same](https://static.aminer.org/pdf/PDF/000/071/753/importing_hol_into_isabelle_hol.pdf)
- On import, shared proofs are replayed at most once and the resulting theorem "is stored so that other proofs referencing this proof can access it". No eviction is described. — [same](https://static.aminer.org/pdf/PDF/000/071/753/importing_hol_into_isabelle_hol.pdf)

**Kaliszyk & Krauss, "Scalable LCF-style proof translation" (ITP 2013), as shipped in Isabelle `src/HOL/Import`**
- The pipeline is: collect theorems → export the inference trace from a patched HOL Light kernel → "trimming the inference trace in an offline garbage collection step" → import into Isabelle/HOL. — [Tourret et al. (Loria) 2024, describing K&K](https://members.loria.fr/STourret/papers/isabelle24translation.pdf); bibliographic data from [Krauss publication page](https://www21.in.tum.de/~krauss/publication/2013-scalable-translation)
- The offline tool (`offline.ml`, by Kaliszyk and Krauss) is a "stand-alone OCaml program for post-processing of HOL Light export". Its header says "`./offline # this uses a lot of memory`". It builds per-object reverse-use lists for types, terms and theorems (`thth`, `tmth`, `tmtm`, …). It then rewrites the trace with renumbered ids and emits `-id` on the **last** reference to an object, e.g. `if thth.(i) = [] then (- othnth.(i)) else othnth.(i)`. — [Isabelle `src/HOL/Import/offline/offline.ml`](https://isabelle.in.tum.de/repos/isabelle/raw-file/tip/src/HOL/Import/offline/offline.ml)
- The Isabelle importer keeps `ctyp/cterm/thm Inttab.table`s. On a read with negative i it does `Inttab.delete (Int.abs i) tab`, i.e. the object is freed right after its last use. — [Isabelle `src/HOL/Import/import_rule.ML`](https://isabelle.in.tum.de/repos/isabelle/raw-file/tip/src/HOL/Import/import_rule.ML)
- The abstract says earlier translations were "notoriously sluggy, resource-demanding, and do not scale" and that the new tool imports large HOL Light developments "faster than HOL Light processes them". — [Krauss publication page / search abstract](https://www21.in.tum.de/~krauss/publication/2013-scalable-translation)
- Joe Hurd said the K&K "proof trace format is not too different from OpenTheory article format" and that it is "certainly faster than using OpenTheory as it is now". — [opentheory-users, July 2013](https://www.gilith.com/opentheory/mailing-list/2013-July/000288.html)

**hol2dk (Blanqui; HOL Light → Dedukti/Lambdapi/Rocq)**
- `dump` writes `file.prf` (proof steps). `use` "reads f.nbp, f.thm and f.prf, and generates f.use", where `f.use` is the "array lastuse such that lastuse.(i) = 0 if i is a named theorem, the highest theorem index using i if there is one, and -1 otherwise". `purge` marks useless steps as -1: "in the HOL-Light base library `hol.ml`, 60% of proof steps are useless after simplication". — [hol2dk README](https://github.com/Deducteam/hol2dk)
- Position and index files (`f.pos` with the "positions in b.prf of each theorem index", `n.sti` starting index, `n_part_k.idx`) let each theorem's proof be translated separately, in parallel (`make -j32`). — [hol2dk README](https://github.com/Deducteam/hol2dk)
- "For the checking of generated Rocq files to not fail because of lack of RAM", each theorem gets its own proof file(s) plus a `${thm}_spec` file declaring it as an axiom, and other proofs depend on `_spec`, not on the proof. — [hol2dk README](https://github.com/Deducteam/hol2dk)
- Scale: `Multivariate/make_complex.ml` has 85 M proof steps, 40,728 theorems, a 135 Gb dump, 2h30m to dump and 21h14m to check the `.vo` (32-core machine with 128 Gb RAM). `hol.ml` has 3 M steps and a 3 Gb dump. — [hol2dk README](https://github.com/Deducteam/hol2dk)

**HOLTrace (D. J. Bernstein, 2025), a HOL Light trace format**
- Types, terms, theorems and inferences each get sequential IDs "counting from 0 upwards" from separate counters. Arguments are "encoded relative to" the current counter: `!@#$%^&*()` mean n−1 … n−10, and larger back-references are base-32 negative offsets. The specification has no delete/forget command. — [HOLTrace format.md (20250703)](https://holtrace.cr.yp.to/holtrace-20250703/doc/format.md.html); [format page](https://holtrace.cr.yp.to/format.html)

### Inferences
- OpenTheory `remove` and the Isabelle negative-index scheme are the same idea: **the producer, or an offline rewriter, annotates the last reference**, and the consumer frees on that read. Consumer cost is O(1) per reference and peak memory equals the true live set. In both systems that information either needs the producer's cooperation (OpenTheory writers emit it) or a **separate whole-trace pass with high memory** (K&K's `offline` "uses a lot of memory"; hol2dk's `use` plus `purge`). AITP cannot change the input or make a second pass, so neither applies directly. They are evidence that every HOL-family bounded-memory consumer has lifetime information it did not have to compute alone.
- Soundness: a wrong `remove` or negative index can only cause a lookup failure (the "lookup failed" error in `import_rule.ML`, the `failwith "remove"` path in Candle). It cannot cause a false accept. Eviction driven by lifetime hints is therefore soundness-neutral, and only availability is at risk. The same would hold for any AITP eviction policy: a missed object is an error or a re-load, never a wrong verdict.
- hol2dk's "theorem as axiom (`_spec`)" splitting is the HOL analogue of "drop the proof, keep only the statement". It works there because downstream proofs reference **theorems**, not subterms of other proofs. lean4export breaks that property, since expression ids are shared across declarations.
- HOLTrace's relative encoding shows that the HOL Light reference distribution is strongly skewed to recent IDs (the format was designed around that). If lean4export has a similar locality, it suggests compact delta-varint in-memory encodings as a consumer-only lever. That is inference, not measured.

### Gaps
- I could not get the full K&K ITP 2013 PDF (the TUM page returned 403 and the guessed UIBK URL returned 404), so I have no memory or time figures from it. The claim that a K&K-style trace written as OpenTheory was "roughly 10× bigger" appeared only in a search snippet of a mailing-list message I did not fetch, so it is unverified.
- I found no source on whether the `opentheory` tool itself inserts `remove` optimally (a last-use rewrite) when compiling or compressing articles, and no measured peak RSS for the Candle reader on large articles.

---

## Q2. Coq/Rocq: opaque proofs stored separately and loaded on demand; `-vos`/`-vok`; coqchk

### Takeaway
Coq separates **opaque proof bodies** into their own `.vo` segment ("opaques") so a library can be loaded without them, and fetches the whole per-library table lazily by file offset on first access. This is a consumer-side random-access scheme, but it depends on the producer writing the segment layout, and its granularity is a whole library, not a proof. coqchk does **not** exploit laziness: it marshals each library's full opaque table at load time and keeps it in a global map, so memory is not bounded per proof.

### Cited Findings
- "We now store opaque proof terms apart from the rest of the environment. This way, we can quickly load a first half of a .vo file without these opaque terms, and access them only when a specific command (e.g. Print or Print Assumptions) needs it." — [Coq 8.15.1 `vernac/opaques.ml` (ocaml.org source view)](https://ocaml.org/p/coq/8.15.1/src/coq-core.vernac/opaques.ml.html); raw source [GitHub V8.15.1](https://raw.githubusercontent.com/coq/coq/V8.15.1/vernac/opaques.ml)
- The `.vo` file has named segments `summary`, `library`, `universes`, `tasks` and `opaques`. On `Require`, the opaques segment is recorded only as a `Delayed` handle `{del_file; del_off; del_digest}`. `fetch_delayed` reopens the file, `seek_in`s to the offset, unmarshals the table and checks the digest. The status moves `ToFetch` → `Fetched`, and the fetched table is cached for the rest of the session. — [Coq 8.15.1 `vernac/library.ml`](https://raw.githubusercontent.com/coq/coq/V8.15.1/vernac/library.ml); also visible in [8.14.1 library.ml on ocaml.org](https://ocaml.org/p/coq/8.14.1/src/coq-core.vernac/library.ml.html)
- `-vos` "skips opaque proofs" and writes a `.vos`, which is loaded on `Require`. `-vok` checks a file fully and writes an empty `.vok` on success. — [Coq 8.13 refman, Coq commands](https://coq.inria.fr/doc/v8.13/refman/practical-tools/coq-commands.html)
- coqchk (`checker/check.ml`) reads each library's opaques segment eagerly with `marshal_or_skip ~validate … ~segment:seg_opaque` (validated, so not lazy for libraries being checked) and stores it in a global `opaque_tables` `LibraryMap`. `Mod_checking` then obtains each `OpaqueDef` body through `indirect_accessor`, which indexes that in-memory array, and type-checks it with `infer`/`conv_leq`. Nothing removes a table after its constants are checked. — [Coq 8.15.1 `checker/check.ml`](https://raw.githubusercontent.com/coq/coq/V8.15.1/checker/check.ml); [`checker/mod_checking.ml`](https://raw.githubusercontent.com/coq/coq/V8.15.1/checker/mod_checking.ml)

### Inferences
- The Coq design gives a structural guarantee that lean4export lacks. Opaque bodies are referenced **only through a handle (library, index)**, and no other declaration's term can point into the middle of a proof body. OCaml marshalling preserves sharing only inside one marshalled value (the per-library table), so "drop the proof table" cannot dangle. Coq gets per-library lifetimes for free from its file structure.
- coqchk's per-library granularity means peak memory there is roughly the sum of all loaded libraries' opaque tables (they are never released). This is inferred from the code: I found no measured coqchk RSS figures. It shows that even Coq's independent checker does not attempt per-proof eviction.
- The AITP analogue of Coq's `Delayed` (offset plus digest, load on demand) is "re-read from file", which the brief already excludes. The transferable part is the **digest check on re-fetch**, which protects soundness if the file could change between reads.

### Gaps
- I found no published numbers for coqchk peak memory on large developments (e.g. MathComp), and no discussion of per-proof eviction in coqchk issues. The search did not surface any.

---

## Q3. Metamath (mmverify.py, metamath-knife, checkmm) and Metamath Zero (MM0/mmb)

### Takeaway
Metamath is the cleanest "drop the proof after checking" case. Proofs may reference only **labels of earlier assertions**, never steps of another proof, and the compressed format's `Z` "saved step" heap is **local to one proof**. A verifier can therefore check each `$p` as it streams by and keep only its statement. MM0 goes further: a write-once per-proof **store arena that is cleared after each proof**, all allocations controlled by the proof file, global statements **re-read from the mmap'd binary** instead of being kept as pointer structures, and a memory high-water mark "under 1 megabyte" on set.mm.

### Cited Findings
- mmverify.py on `$p`: `self.verify(f_hyps, e_hyps, conclusion, proof)` and then `self.labels[label] = ('$p', (dvs, f_hyps, e_hyps, conclusion))`. Only the statement is retained and the proof is discarded after verification. — [mmverify.py source](https://raw.githubusercontent.com/david-a-wheeler/mmverify.py/master/mmverify.py)
- In compressed proofs, "statements saved for later reuse (marked with a 'Z')" go into a local `saved_stmts` list created inside `treat_compressed_proof`, i.e. per proof. — [mmverify.py source](https://raw.githubusercontent.com/david-a-wheeler/mmverify.py/master/mmverify.py)
- Mailing-list description: a Z tag stores the statement on top of the stack in a "heap", which "also consists of statements but has random access unlike the stack". There is an open question whether a verifier may skip re-checking a saved subproof. — [metamath Google group, "What does Z mean in compressed proofs?"](https://groups.google.com/g/metamath/c/qIHf2h0fxbA); [mail-archive msg02746](https://go.mail-archive.com/metamath@googlegroups.com/msg02746.html)
- Speed (mailing list, not peer-reviewed): set.mm is verified in a mean 641.1 ms by metamath-knife, about 3.9 s by metamath.exe, 6.1 s by checkmm and 19.7 s by mmverify.py. metamath-knife is the only multithreaded one. — [metamath group "Question about verifier speed"](https://groups.google.com/g/metamath/c/LnEFLKKwZlM). I found no RSS figures.
- **MM0 (Carneiro, "Metamath Zero: The Cartesian Theorem Prover", arXiv 1910.10703):** "During a proof, the verifier state consists of a store (a write-once memory arena that is cleared after each proof) which builds up pointer data structures for constructed expressions, a heap H, and a stack S." — [arXiv 1910.10703](https://arxiv.org/pdf/1910.10703)
- MM0 builds the proof's expression with the proof stream, "then check[s] it against the expression that is in the global space using Unify(f), so that we can safely reread it later". Theorem statements live in the file as "unify streams" that are re-executed on each `Thm T` use. — [arXiv 1910.10703](https://arxiv.org/pdf/1910.10703)
- "All allocations are 'controlled by the user' … they happen only on Term f and Dummy s steps … Because proof streams are processed in one pass … every allocation in the verifier can be identified with a particular opcode in the file." The producer guarantees each term is constructed at most once (deduplicated via `Save`/`Ref`), so equality is pointer equality and O(1). — [arXiv 1910.10703](https://arxiv.org/pdf/1910.10703)
- "The memory highwater is under 1 megabyte even after reading the largest proofs in set.mm … by encoding the heap and stack in the instruction stream, it is possible to perform verification with O(1) writable memory, streaming almost all of the proof." The set.mm translation verifies in 195 ± 5 ms (i7 3.9 GHz, single-threaded). Cost: verification is O(mn) because each `Thm T` re-reads `Unify(T)`. — [arXiv 1910.10703](https://arxiv.org/pdf/1910.10703)
- Each `.mmb` declaration carries "a pointer to the next declaration (for fast scanning and parallelization)". — [arXiv 1910.10703](https://arxiv.org/pdf/1910.10703)

### Inferences
- Metamath and MM0 get bounded memory because the **format makes proof-internal objects unreachable from outside the proof**: the heap and store are per proof, and cross-proof reuse goes only through statements. That is producer-supplied lifetime information encoded structurally (scope = one proof). lean4export lacks this: its hash-consing is global, so a proof-only node can be reused by a later proof.
- MM0's "keep the global statement in its compact serialized form and re-interpret it on each use" is a consumer-implementable pattern if the consumer writes the compact form itself. The consumer could keep long-lived declaration-type expressions as decoded nodes, and hold the proof-reachable remainder in a dense, varint/delta-encoded byte form inside memory (not the file), decoding a subgraph only when a later declaration touches it. This is inference. Its viability depends on how much smaller than about 10 B/expr such an encoding gets on lean4export data, and on how often proof-only nodes are touched again (the brief says 72% are used by exactly one proof, so most would never be decoded twice).
- Soundness note from MM0: re-reading is safe because the first read **checked** the stored statement, which is the "so that we can safely reread it later" clause. Any AITP design that re-materialises an evicted node from a compact copy must guarantee the copy is the one that was validated (immutable buffer or digest).

### Gaps
- I found no measured RSS for metamath-knife or checkmm. I did not verify whether metamath-knife drops proof data after checking (it is designed for incremental, IDE-style use and may retain more).

---

## Q4. Dedukti / Kontroli / Lambdapi: streaming, memory with large exports, "proof erasure after check"

### Takeaway
Dedukti checks command by command. For an **opaque definition (`thm`)** it type-checks the body and then adds **only the type** to the signature (`Signature.Static`), so the proof body becomes garbage right away. This is real "proof erasure after check", and it is safe because Dedukti terms do not share subterms across commands except through named constants. Kontroli (Rust) measured that keeping the **input text** in memory dominated its peak RSS on a 2.5 GB Isabelle/HOL export, whereas Dedukti's parser reads input "as needed and discards the parts that were parsed". Parallel checking raises peak memory in proportion to the size of the commands in flight.

### Cited Findings
- Dedukti `api/env.ml` `_define … (opaque : bool)`: after `T.checking env.sg te ty`, `if opaque then Signature.add_declaration env.sg lc id scope Signature.Static ty`. Otherwise it is `Definable` with a δ-rule whose `rhs = te`. The opaque body `te` is not stored. — [Dedukti source, api/env.ml](https://raw.githubusercontent.com/Deducteam/Dedukti/master/api/env.ml); entry type `Def of loc * ident * Signature.scope * is_opaque * term option * term` in [parsing/entry.mli](https://raw.githubusercontent.com/Deducteam/Dedukti/master/parsing/entry.mli)
- Kontroli (Färber, CPP 2022) splits each command into parse → share → infer → check, and can parse and check in parallel threads. — [Färber, "Safe, Fast, Concurrent Proof Checking for the lambda-Pi Calculus Modulo Rewriting", arXiv 2102.08766](https://arxiv.org/pdf/2102.08766)
- Kontroli on memory: "On the Isabelle/HOL dataset … KO uses significantly more memory than DK … because Kontroli's parser keeps the whole input file in memory until the theory is checked, whereas Dedukti's parser loads the input file as needed and discards the parts that were parsed. If we subtract the size of the Isabelle/HOL dataset (a single theory of 2.5 GB) from KO's memory consumption, we arrive at a memory consumption close to DK." — [arXiv 2102.08766](https://arxiv.org/pdf/2102.08766)
- "With increasing number of checking threads, the memory consumption of KO rises drastically … the Isabelle/HOL dataset features larger commands … The total memory consumption is composed of the memory consumption of all checking threads." On HOL Light, memory was roughly constant across thread counts because commands are small. — [arXiv 2102.08766](https://arxiv.org/pdf/2102.08766)
- On lifetimes in Rust: using `&` (arena) term pointers forces you to "over-approximate its lifetime to be as long as the verification of a command … we have to keep in memory every term that is created. Compared to using reference-counted terms, this significantly increases memory usage", so Kontroli uses `Rc`/`Arc`. — [arXiv 2102.08766](https://arxiv.org/pdf/2102.08766)
- Type checking with 8 threads is up to 6.6× faster than sequential Kontroli on Isabelle/HOL. — [arXiv 2102.08766 abstract](https://arxiv.org/abs/2102.08766)
- hol2dk's Dedukti route "generates a single big Dedukti file `$base.dk`", and "hol.dk can be checked by dkcheck in 4m11s". — [hol2dk README](https://github.com/Deducteam/hol2dk)

### Inferences
- Dedukti's erasure is consumer-only and single-pass, but it **relies on a format property**: no cross-command subterm sharing. Exporters (Isabelle→Dedukti, hol2dk) pay for that by duplicating terms or introducing named abbreviations; hol2dk has explicit `term_abbrevs` files. For AITP the closest equivalent is to "erase" per-proof checker state (caches, inferred types, whnf memo) after each theorem. That is safe and costs nothing, but it does not free shared expression nodes.
- Kontroli's measurement is a direct data point for AITP: holding the raw input or a large decoded structure until the end dominates RSS. Streaming parse with prompt discard of the text is a prerequisite for winning on RSS, and parallel checking multiplies the transient per-proof working set.
- Kontroli's per-command arena finding supports **per-theorem arenas** for transient checker terms (freed wholesale at theorem end) only when the arena does not over-retain intermediates. For long proofs, reference-counted or GC'd intermediates may peak lower.

### Gaps
- I found no published RSS numbers for dkcheck or lambdapi on the Matita or HOL Light exports beyond Kontroli's figure (whose exact values I saw only in the text, not as numbers). I also did not check whether Lambdapi's `opaque` symbols discard their bodies the way Dedukti does.

---

## Q5. Isabelle proof terms (Berghofer–Nipkow compression), Mizar, Twelf/LF, and LFSC incremental checking

### Takeaway
Isabelle's LCF architecture **does not need proof objects at all**, since theorems are an abstract type. When proof terms are recorded, Berghofer–Nipkow reduce their size by **omitting terms and types that can be reconstructed by unification** ("partial proofs"). That trades memory for reconstruction work during checking. In the LF family, Stump's LFSC "incremental checking" **combines parsing and checking in one step so that proof subterms are never built in memory**, which is the most direct published consumer-side technique for streaming proof terms.

### Cited Findings
- Berghofer & Nipkow (TPHOLs 2000) present "unification-based algorithms for the compression and reconstruction of proof terms" and report that "experimental results confirm the effectiveness of the compression scheme". "To shrink the size of proofs we introduce partial proofs", in which some terms are omitted and recovered by solving constraints. — [Nipkow publication page](https://isabelle.in.tum.de/~nipkow/pubs/tphols00.html); [Springer LNCS 1869 pp. 38–52](https://link.springer.com/chapter/10.1007/3-540-44659-1_3)
- Their slides describe the compression: "replace all terms / types by variables and remember the original terms, collect constraints, and then simulate constraint solving". — [TPHOLs 2000 slides](https://www21.in.tum.de/~berghofe/papers/TPHOLs2000_slides.pdf)
- LCF-style provers "represent their theorems using an abstract datatype and thus guarantee their safety without the need to remember their proofs. This approach reduces memory consumption but hinders their ability to share proofs." — quoted via search from [Sharing HOL4 and HOL Light proof knowledge, arXiv 1509.03527](https://arxiv.org/pdf/1509.03527)
- Stump, "Proof Checking Technology for Satisfiability Modulo Theories" (ENTCS 228, 2009, doi 10.1016/j.entcs.2008.12.121): "Incremental checking combines parsing and proof checking in a single step, to avoid building in-memory representations of proof subterms." The abstract reports "very good proof checking times and memory usage" but gives no figures. — [Univ. Iowa record](https://iro.uiowa.edu/esploro/outputs/journalArticle/Proof-Checking-Technology-for-Satisfiability-Modulo/9984259425902771)
- Stump & Dill, "Faster Proof Checking in the Edinburgh Logical Framework" (CADE-18, 2002): their optimizations "allow large proofs to be checked efficiently which cannot feasibly be checked using the standard algorithm for LF". — [researchr](https://researchr.org/publication/StumpD02); [DOI 10.1007/3-540-45620-1_32](https://doi.org/10.1007/3-540-45620-1_32)
- LFSC in practice (Stump, Oe, Reynolds, Hadarean, Tinelli, FMSD 2013): one clsat benchmark (`diamonds.18.10.i.a.u.smt`) produced a proof "bigger than 2GB in size and the proof checker failed on due to a memory overflow". Proof generation plus checking added 31.6% over solving alone. — [StuEtAl FMSD 13 PDF](https://homepage.cs.uiowa.edu/~tinelli/papers/StuEtAl-FMSD-13.pdf)
- cvc5 still ships LFSC output with a "high performance C++ proof checker for LFSC". — [cvc5 docs, LFSC proof format](https://cvc5.github.io/docs/latest/proofs/output_lfsc.html)

### Inferences
- LFSC incremental checking fits Lean only partly. In dependent type theory a proof subterm's *value* is needed only if it flows into a type that must be compared (e.g. via conversion), and Lean proofs of `Prop` are definitionally proof-irrelevant. A checker that infers a proof's type bottom-up while streaming its nodes needs to keep, for each node, its **inferred type** plus enough to answer later references. In lean4export, however, every node has a global id that a later proof may reference, so the "don't build the subterm" saving is cancelled unless the consumer can prove no later reference. That is unknown in one pass (stated in the brief).
- Berghofer–Nipkow-style compression is a producer-side size reduction. Its consumer-side analogue for AITP is a compact, re-derivable representation: store less per node and recompute (e.g. omit cached data such as hash and loose-bvar range for proof-only nodes and recompute on decode). That trades instructions for RSS, against a tight 0.9× instruction budget.
- I found nothing on Mizar or Twelf doing per-proof memory eviction. Mizar has no proof objects (it checks a proof text per article), and Twelf checks declaration by declaration. See Gaps.

### Gaps
- I did not obtain the full text of Stump 2009 (the paywalled ENTCS) to see which terms LFSC incremental checking still builds (e.g. terms appearing in types) or its memory figures.
- No sources were retrieved for Mizar's memory behaviour, Twelf's, or the current Isabelle `Proofterm` (proofs level, `Thm` promises, proof export) memory behaviour. These remain unverified from my own knowledge and are not asserted here.

---

## Q6. Agda/Idris erasure; SAT proof formats (DRAT/LRAT) as the closest lifetime-annotated analogue; proof-DAG compression

### Takeaway
Agda/Idris erasure is about compiled code, not checking memory. I found no source showing either drops proof bodies after type-checking for memory reasons. The best-documented lifetime-annotated proof stream outside ITPs is DRAT, whose **deletion lines** are producer-supplied lifetimes. They are optional and the checker works without them, but they "greatly reduce proof checking time". DRAT-trim's backward checking is a two-pass, mark-what-is-needed strategy. On DAG compression: hash-consing and sharing is what makes proofs fit at all (Obua–Skalberg), and MM0 makes deduplication a producer obligation so the checker never hashes.

### Cited Findings
- DRAT-trim: the format "includes lemma deletion instructions that can greatly reduce proof checking time". "Deletion information is not required to include in proofs", and `-p` ignores it. Backward checking: "Clauses are marked during conflict analysis and only marked clauses need to be checked", with core-first propagation giving "preference to clauses marked as necessary". — [DRAT-trim homepage](https://www.cs.utexas.edu/~marijn/drat-trim/)
- Obua–Skalberg: unfolding the in-memory proof DAG to a tree "can lead to exponential blow-up", hence DAG sharing of terms and types per proof file. They note an alternative higher-order representation (Berghofer–Nipkow) and that "it is not clear which approach is superior". — [Obua & Skalberg PDF](https://static.aminer.org/pdf/PDF/000/071/753/importing_hol_into_isabelle_hol.pdf)
- MM0: "pervasively deduplicating … avoid[s] all the exponential blowups". The verifier "can simply require that every term be constructed at most once", so equality is O(1) without hash-consing in the verifier. — [arXiv 1910.10703](https://arxiv.org/pdf/1910.10703)
- Kontroli: physically-equal (shared) terms are known convertible immediately. Sharing is explicit via `Rc`/`Arc` in Rust. — [arXiv 2102.08766](https://arxiv.org/pdf/2102.08766)

### Inferences
- DRAT shows the general pattern: lifetime hints are an **efficiency aid that a sound checker must not trust for correctness**. A deleted clause used later is an error, not an accept. DRAT-trim's backward mode corresponds to the "two-pass / know-the-future" strategy that AITP's instruction budget forbids.
- No surveyed system recovers lifetimes for a globally shared DAG **in one pass with no producer cooperation**. Every bounded-memory system gets them from (a) explicit producer annotations (OpenTheory `remove`, DRAT `d`, Isabelle Import negative refs, MM0 store reset), (b) format scoping that makes proof-internal objects unreachable from outside (Metamath `Z` heap, MM0 store, Dedukti commands, Coq opaque tables), or (c) an extra whole-input pass (K&K offline GC, hol2dk `use`/`purge`, DRAT-trim backward check).

### Gaps
- I did not search the Agda or Idris docs, so no claims are made about them. I also did not cover Fontaine/Merz/Woltzenlogel Paleo resolution-proof compression (it reduces proof *size* offline and is not a memory-bounded checking technique).

---

## Q7. Catalogue: which techniques could satisfy AITP's constraints (consumer-only, one pass, ≤ 0.9× instructions, ≤ 0.8× RSS)?

### Takeaway
Of the published techniques, only **consumer-side representation choices** carry over directly to lean4export's constraints: streaming parse with input discard, per-proof erasure of checker-side state, and compact or re-derivable storage of nodes that are probably proof-only. Lifetime-based freeing (remove, last-use, store reset) and offline GC need information the input does not contain. Lazy segment loading (Coq) needs random access to an immutable, validated copy, i.e. re-reading, which is excluded.

### Cited Findings (summary table; details and URLs in Q1–Q6)

| Technique | Used by | Lifetime info from producer? | Passes | Memory / instruction cost | Soundness risk |
|---|---|---|---|---|---|
| `remove` (ref + delete) and `pop` in a stack/dictionary stream | OpenTheory articles; Candle/CakeML reader ([spec](http://www.gilith.com/opentheory/article.html), [thesis](https://research.chalmers.se/publication/518306/file/518306_Fulltext.pdf)) | Yes | 1 (consumer) | Peak ≈ live set; O(1) per delete | None for accept (a missing key is an error) |
| Negative index = last use, delete on read | Isabelle HOL/Import from the K&K trace ([import_rule.ML](https://isabelle.in.tum.de/repos/isabelle/raw-file/tip/src/HOL/Import/import_rule.ML)) | Yes, from an offline rewriter | Offline pass + 1 | Offline pass "uses a lot of memory" ([offline.ml](https://isabelle.in.tum.de/repos/isabelle/raw-file/tip/src/HOL/Import/offline/offline.ml)) | Same |
| Last-use array, purge of useless steps, per-theorem split, theorem-as-axiom | hol2dk ([README](https://github.com/Deducteam/hol2dk)) | Computed by the consumer pipeline | ≥2 | 60% of steps purged on hol.ml; per-theorem files to fit RAM | Same |
| Per-proof write-once store cleared after each proof; statements re-read from mmap'd file | MM0 ([arXiv](https://arxiv.org/pdf/1910.10703)) | Yes, structural (scope = proof) and producer dedup | 1 | <1 MB high-water on set.mm; O(mn) re-unify cost | Re-read safe because first read validated |
| Verify `$p`, keep only the statement; per-proof `Z` heap | Metamath verifiers ([mmverify.py](https://raw.githubusercontent.com/david-a-wheeler/mmverify.py/master/mmverify.py)) | Structural (format) | 1 | Proof freed immediately | None |
| Opaque `thm`: check body, keep only type | Dedukti ([env.ml](https://raw.githubusercontent.com/Deducteam/Dedukti/master/api/env.ml)) | Structural (no cross-command sharing) | 1 | Body is GC'd | None |
| Stream the parser and discard parsed input | Dedukti vs Kontroli ([arXiv](https://arxiv.org/pdf/2102.08766)) | No | 1 | Kontroli kept a 2.5 GB file and paid for it in RSS | None |
| Opaque segment per library, lazy fetch by offset + digest | Coq `.vo` ([library.ml](https://raw.githubusercontent.com/coq/coq/V8.15.1/vernac/library.ml)) | Structural (segments) | 1 + random re-reads | Library granularity; coqchk loads eagerly | Digest check on fetch |
| Incremental checking (parse + check fused, no proof-subterm objects) | LFSC ([Stump 2009](https://iro.uiowa.edu/esploro/outputs/journalArticle/Proof-Checking-Technology-for-Satisfiability-Modulo/9984259425902771)) | No | 1 | Avoids building proof subterms | None claimed |
| Partial proofs (omit reconstructible terms) | Isabelle ([B&N 2000](https://isabelle.in.tum.de/~nipkow/pubs/tphols00.html)) | Producer omits | 1 + reconstruction | Smaller storage, more checking work | Reconstruction must be complete or checked |
| Deletion lines; backward checking | DRAT-trim ([page](https://www.cs.utexas.edu/~marijn/drat-trim/)) | Optional | 1 (forward) / 2 (backward) | Deletions cut time | None for accept |
| Relative (delta) ID encoding | HOLTrace ([format](https://holtrace.cr.yp.to/holtrace-20250703/doc/format.md.html)) | No | 1 | Compact refs; no lifetimes | None |

### Inferences
- Since lean4export has a global DAG and no lifetimes, a consumer cannot free the 72% single-use proof nodes at their true death without knowing the future. Every surveyed system that frees at true death got the future from the producer or a pre-pass. Within one pass, the realistic AITP levers suggested by this literature are:
  1. MM0/HOLTrace-style **compact encoding** of nodes not reachable from declaration types/values. Keep them as delta-encoded bytes in an in-memory, append-only buffer (validated once, immutable, so MM0's "safe to reread" argument applies), and decode on the rare later reference. This targets RSS below about 10 B/expr, and decode costs instructions only on re-reference.
  2. Dedukti/Metamath-style **per-theorem erasure of everything except nodes** (inferred-type caches, whnf/defeq memo, temporary instantiations), using per-theorem arenas with Kontroli's caveat about over-retention in long proofs.
  3. Dedukti-style **streaming parse with immediate text discard**, plus Kontroli's lesson that parallel checking multiplies the per-proof working set.
- A speculative consumer-only lifetime heuristic suggested by hol2dk's `lastuse` and K&K's offline GC: hold proof-only nodes in a cheaper tier ("cold" compact bytes) and promote a node when it is referenced again. That is a generational/LRU scheme rather than exact lifetimes. Correctness does not depend on the heuristic (a miss means a decode, not a wrong verdict), which matches the soundness pattern of every lifetime-hint system above. This is inference and has not been evaluated anywhere I found.

### Gaps
- I found no published consumer-only, single-pass technique that recovers last-use information for a globally hash-consed proof DAG. This looks genuinely unaddressed in the literature I surveyed (OpenTheory, the HOL import pipelines, Coq, Metamath/MM0, Dedukti/Kontroli, LFSC, DRAT).
- I found no measured bytes-per-node figures for MM0's `.mmb` or HOLTrace encodings that could be compared with the competitor's 10 B/expr.
