# How SAT/SMT/PB proof checkers bound memory on huge proofs, and what transfers to a Lean export DAG checker

Scope: deletion information (DRUP/DRAT), LRAT/FRAT/frat-rs, lrat-trim, GRAT, cake_lpr, VeriPB, Alethe/Carcara, cvc5/Ethos, and Metamath Zero's MMB format. MMB is included because it is the closest type-theory-like analog. The focus is how each one discards data whose future use is unknown.

AITP's constraints, used in the "Inferences" bullets:
- The input is fixed lean4export NDJSON with a global hash-consed DAG and backward-only id references.
- It has no deletion or lifetime info.
- The file is parsed once.
- Targets: peak RSS ≤ 0.8× and instructions ≤ 0.9× of a competitor at about 10 B/expression.
- Re-reading proofs from the original file is excluded.

---

## Q1. Why DRAT/DRUP deletion information exists, what it buys in memory and time, and how drat-trim checks (backward, forward, core-first)

### Takeaway
Deletion lines were added to clausal proofs only to cut checking cost. Without them, a forward checker's clause database only grows, while the solver aggressively deletes. Deletion is producer-supplied liveness information. drat-trim's default backward check does without it at the price of holding the whole proof in memory, and it can emit "optimized" deletion info, because the first time a backward pass marks a clause is that clause's last forward use.

### Cited Findings
- DRUP ("delete RUP") was proposed in "Trimming while Checking Clausal Proofs" (Heule, Hunt, Wetzler, FMCAD 2013). Reasons given:
  - "The costs of verifying large proofs can be one-to-two orders of magnitude larger than the solving time."
  - "SAT solvers aggressively delete learned clauses during search whereas a RUP checking algorithm can only add lemmas."
  - Hence "we proposed to extend proof logging with clause deletion information."
  - Source: [druptrim.pdf](https://www.cs.utexas.edu/~marijn/publications/druptrim.pdf)
- Size cost of the alternatives (same paper, [druptrim.pdf](https://www.cs.utexas.edu/~marijn/publications/druptrim.pdf)):
  - "DRUP proofs are usually only twice as large as RUP proofs."
  - Extended RUP proofs, which carry antecedents (hints), "can be an order of magnitude larger than RUP proofs."
  - The solver must "store and maintain the antecedents of all lemmas; this requires a lot of memory."
- Storing the full antecedent graph in the producer (Picosat) "increased the memory requirement by a factor 100 for several benchmarks." The DRUP-emitting variant "uses 1% to 10% of the memory of the original approach." — [druptrim.pdf](https://www.cs.utexas.edu/~marijn/publications/druptrim.pdf)
- The DRAT format document gives the same reason: "Clause deletion steps are not checked, because they trivially preserve satisfiability. The main reason to include clause deletion steps in proofs is to reduce the computational costs to validate proofs." — [The DRAT format and DRAT-trim checker (arXiv 1610.06229)](https://arxiv.org/pdf/1610.06229)
- drat-trim deletion semantics ([arXiv 1610.06229](https://arxiv.org/pdf/1610.06229); [drat-trim README](https://github.com/marijnheule/drat-trim)):
  - Deleting a clause that is not present is ignored with a warning.
  - Deleting a duplicate removes "an arbitrary copy."
  - drat-trim "ignores deletion steps of unit clauses by design." The document says this "can turn a valid DRAT proof into an invalid one — and the other way around."
  - `-p` ignores all deletion information.
- Backward checking (DRUP-trim, [druptrim.pdf](https://www.cs.utexas.edu/~marijn/publications/druptrim.pdf)):
  - It "validates lemmas in the reverse order that they were learned," marks the clauses used to show each lemma, and skips unmarked lemmas: "This can significantly reduce the checking costs."
  - The paper notes the downside: "it is harder to trust or verify a backward checking algorithm."
- drat-trim's own description ([DRAT-trim paper, SAT 2014](https://www.cs.utexas.edu/~marijn/publications/drat-trim.pdf)):
  - It uses backward checking: "lemmas are checked in reverse of the order they occur."
  - "The first time a clause is marked … during backward checking is the last time a clause is used during forward checking or optimized proof emission. Therefore, as each clause is marked, optimized deletion information is stored." This is the key liveness insight: a backward scan yields exact last-use points.
  - Claim: "Memory usage is also similar to solving memory consumption."
  - drat-trim avoids a literal-to-clause index because it "potentially doubles the memory usage of the tool." It scans the active formula only when a RUP check fails.
- Core-first unit propagation (prefer already-marked clauses) is drat-trim's default; `-u` disables it ([drat-trim README](https://github.com/marijnheule/drat-trim)). DRUP-trim with core-first BCP "was able to check all proofs within a timeout of 900 seconds," and core-first is "more effective in trimming the formula" ([druptrim.pdf](https://www.cs.utexas.edu/~marijn/publications/druptrim.pdf)).
- Forward mode exists (`-f`; `-S` is SAT/forward checking) ([drat-trim README](https://github.com/marijnheule/drat-trim)).
- The FRAT paper ([arXiv 2109.09665 / LMCS 2022](https://arxiv.org/html/2109.09665v3)) describes the memory cost of the DRAT toolchain:
  - It "loads all clauses in a DRAT file into memory at once during elaboration."
  - drat-trim sometimes fails by "attempting to read in an entire proof file at once and exhausting memory."
  - A backward postprocessor must know which clauses are active at the end, which needs "a preliminary forward pass" that the authors call unnecessary work.

### Inferences
- Deletion information is exactly what AITP lacks: producer-supplied lifetimes. The SAT world's answer when it is missing (drat-trim backward mode) is to keep the whole proof in memory and do a backward pass. That violates AITP's "no full load" and "one parse" constraints.
- drat-trim's "first mark in backward = last forward use" rule is the general way to compute liveness. It needs the reference stream in reverse order, so AITP cannot compute it without a second scan of some representation of the file.
- The deletion cases are all producer-side choices: deletion of absent clauses ignored, unit deletions ignored. They show that in SAT, a wrong deletion can only make a proof fail (or be "repaired" by ignoring the deletion). It can never make a false proof pass, because deleting clauses only weakens the formula. The AITP analog would be: a discarded expression that is referenced later must be restorable, or the checker declines. That would be a wrong verdict on `good/`, not a false accept.

### Gaps
- I found no published per-benchmark peak-RSS numbers for drat-trim forward vs backward on the same proofs, with and without deletion info. The FMCAD 2013 PDF had plots but no RSS tables I could extract.

---

## Q2. LRAT, FRAT/frat-rs, lrat-trim, GRAT, cake_lpr, VeriPB, Alethe/Carcara, cvc5/Ethos, MMB: how each bounds memory

### Takeaway
The best-documented memory win is FRAT. The format adds deletion steps, final (`f`) steps and optional hints, and is designed to be readable backward from disk. frat-rs does a backward pass over the file plus a compact temporary file, so "the entire proof is never in memory at once." Median peak memory was 5.4% of the DRAT toolchain's. Every format that bounds memory relies on the producer emitting deletion/final info. Checkers that trim (backward) still hold the whole proof unless the format supports reverse reading. MMB/mm0-c instead bounds memory by format design: proof-local scratch is reset per statement.

### Cited Findings

**FRAT / frat-rs** (Baek, Carneiro, Heule, "A Flexible Proof Format for SAT Solver-Elaborator Communication", LMCS 18(2) 2022; [arXiv](https://arxiv.org/abs/2109.09665), [HTML](https://arxiv.org/html/2109.09665v3); code [digama0/frat](https://github.com/digama0/frat)):
- Step kinds: `o` (original), `a` (add, optional `l` hints), `d` (delete by ID; literals must match the addition up to permutation), `r` (relocate), `f` (final, listing every active clause at the end; for UNSAT an `f` step for the empty clause must exist), and `c` (comment). The paper recommends finalizing clauses "roughly reverse order of when they were added." — [HTML](https://arxiv.org/html/2109.09665v3)
- Bidirectional parsing: each segment is a tag character, then nonzero numbers, then a terminating 0. In binary, continuation bytes of the 7-bit little-endian varint (the binary DRAT encoding) are always nonzero, so a zero byte marks a boundary and lets a reader jump in and read backward. Binary LRAT lacks this property (a zero could end a segment or an add step). — [HTML](https://arxiv.org/html/2109.09665v3)
- Elaborator, phase 1:
  - It iterates over the FRAT steps in reverse with a map of active clauses.
  - It marks needed clauses, defers deletions until just before their first use in reverse order, and drops unmarked additions.
  - It writes a temporary file (`revcert`): the reversed proof with every addition annotated and no `f` steps.
  - Source: [HTML](https://arxiv.org/html/2109.09665v3)
- Elaborator, phase 2: it reads DIMACS plus the temp file, renumbers FRAT IDs to LRAT IDs with a monotonic counter, and reverses the temp file back into forward order. — [HTML](https://arxiv.org/html/2109.09665v3)
- Memory claims:
  - The passes read and write "directly to disk (so the entire proof is never in memory at once)."
  - Memory is limited to "the size of the active set used by the solver," that is, proportional to the solver's memory at the same proof point.
  - The temp file averaged 28.68% of the FRAT file size.
  - Source: [HTML](https://arxiv.org/html/2109.09665v3)
- Benchmarks (96 SAT Race 2019 UNSAT instances, 32 GB machine; [HTML](https://arxiv.org/html/2109.09665v3)):

  | Measure | FRAT | DRAT toolchain |
  |---|---|---|
  | Median peak memory | 5.4% of DRAT's | 100% |
  | Average peak memory | 318.62 MB | 2659.07 MB |
  | Maximum peak memory | 2.99 GB | 21.5 GB |
  | Total elaboration time | 381.70 s | 1700.47 s |
  | Median elaboration time | 84% lower | baseline |

  One instance was excluded because drat-trim exhausted 32 GB.
- Without hints (FRAT0), elaboration speed was "roughly on par" with DRAT, but the memory savings "remained virtually unchanged." The memory win comes from deletion/final info plus disk-backed reverse processing, not from the hints. — [HTML](https://arxiv.org/html/2109.09665v3)
- README facts ([digama0/frat](https://github.com/digama0/frat)):
  - Binary FRAT by default.
  - `elab` without DIMACS runs only phase 1, producing `FRATFILE.temp`.
  - `-m[NUM]` keeps the intermediate file "in memory instead of on disk," with a size hint defaulting to "5 times the size of the FRATFILE."
  - By default, steps not contributing to the final contradiction are skipped; `--full` checks the entire file. The README notes that skipping means a malformed step may go unnoticed.
- Trust: the elaborator is untrusted. Its LRAT output is checked by `lratchk` or by verified LRAT checkers (cake_lpr for LPR). — [HTML](https://arxiv.org/html/2109.09665v3)

**lrat-trim** (Biere et al.; [arminbiere/lrat-trim](https://github.com/arminbiere/lrat-trim); usage text at the top of [lrat-trim.c](https://raw.githubusercontent.com/arminbiere/lrat-trim/master/lrat-trim.c)):
- "The required input proof in LRAT format is parsed and trimmed and optionally written … Otherwise the proof is trimmed only in memory." With an empty clause present, "proof checking is by default restricted to the trimmed proof."
- `--no-trim` "has the additional benefit to enforce forward on-the-fly checking while parsing the proof. This mode allows to delete clauses eagerly and gives the chance to reduce memory usage substantially." This is the clearest statement of the trade-off: trimming (backward) means the whole proof is in memory, while forward checking with producer deletions means eager freeing.
- Use-after-delete is an error: "It is considered an error if a clause is used in a proof line which was deleted before." `--relax` ignores deletions of clauses never added. Binary output is the default.

**GRAT** (Lammich, "The GRAT Tool Chain", SAT 2017; [paper](https://www21.in.tum.de/~lammich/pub/sat2017.pdf), [gratgen doc](https://www21.in.tum.de/~lammich/grat/gratgen-doc/index.html)):
- The unverified `gratgen` converts DRAT to a GRAT certificate, which the verified `gratchk` checks. gratgen's backward phase "iterates over the certificate in reverse order, undoes the steps," and it is parallel.
- With 8 threads, gratgen ran out of memory at 128 GiB on one of 347 benchmarks.
- These come from search-result summaries; I could not fetch the PDF (HTTP 403).

**cake_lpr** (Tan, Heule, Myreen, TACAS 2021; [Chalmers PDF](https://research.chalmers.se/publication/531575/file/531575_Fulltext.pdf); [repo](https://github.com/tanyongkiam/cake_lpr)):
- Proof files (300 MB to 4 GB in their suite) "are streamed into memory line by line because each proof step depends only on information contained in its corresponding line in the file." The paper uses a verified buffered-I/O library. — [PDF](https://research.chalmers.se/publication/531575/file/531575_Fulltext.pdf)
- The formula is an array of clauses plus a lazily updated list of undeleted indices. "Deleted clauses are no longer referenced by the array and are automatically freed by CakeML's garbage collector." — [PDF](https://research.chalmers.se/publication/531575/file/531575_Fulltext.pdf)
- The heap and stack default to 4096 MiB each (`--CML_HEAP_SIZE`, `--CML_STACK_SIZE`). Running out gives "CakeML heap space exhausted." It reads binary LRAT/LPR natively (2024). — [README](https://github.com/tanyongkiam/cake_lpr)
- It is a single forward pass. Memory is bounded only because the LRAT/LPR producer (or elaborator) supplies hints and deletions.

**VeriPB** (pseudo-Boolean; [overview](https://veripb.github.io/overview.html); [PB26 documentation](https://www.cril.univ-artois.fr/PB26/descr/Documentation_VeriPB_general.pdf); [Certified Symmetry and Dominance Breaking, arXiv 2203.12275](https://arxiv.org/pdf/2203.12275)):
- Constraints live in a core set or a derived set. Deleting from the derived set needs no check. Deleting from the core set needs a "checked deletion," which rederives the deleted constraint from the remaining core by redundance-based strengthening, because core deletions "could potentially introduce spurious better solutions."
- If a checked deletion fails, the documentation says the guarantees are lost and VeriPB falls back to unchecked deletions for the rest of the proof. This is per the search summary of the PB26 doc and was not independently fetched.
- I found no VeriPB-specific memory measurements.

**Alethe / Carcara, cvc5 / Ethos**:
- Carcara is a Rust checker and elaborator for Alethe (TACAS 2023, [Springer](https://link.springer.com/chapter/10.1007/978-3-031-30823-9_19); [repo](https://github.com/ufmg-smite/carcara)). Its README says nothing about memory, term pooling or streaming.
- Ethos (cvc5's Eunoia/CPC checker, C++; [repo](https://github.com/cvc5/ethos), [CPC docs](https://cvc5.github.io/docs/latest/proofs/output_cpc.html)) accepts the proof on stdin. Its only state-clearing feature in the visible manual is a `reset` command that "removes all declarations and definitions and resets the global scope" ([user manual](https://github.com/cvc5/ethos/blob/main/user_manual.md)).

**Metamath Zero MMB / mm0-c** (Carneiro; [mmb.md](https://github.com/digama0/mm0/blob/master/mm0-c/mmb.md); [verifier.c](https://raw.githubusercontent.com/digama0/mm0/master/mm0-c/verifier.c); [paper](https://arxiv.org/abs/1910.10703)):
- Proofs are a binary stream with an explicit `Save`/`Ref i` heap. The backing store "holds the memory for all constructed s-expressions," and equality is "pointer equality, not structural equality," so sharing must be expressed explicitly with Save/Ref. — [mmb.md](https://github.com/digama0/mm0/blob/master/mm0-c/mmb.md)
- In `verifier.c`, every def or theorem statement starts with `g_store_size = 0;` and `load_args`, which does `g_heap_size = 0`. The whole expression store and heap are wiped per statement, and the tool reports "heap highwater" and "store highwater" against fixed `HEAP_SIZE`/`STORE_SIZE`. Global term and theorem signatures are read from the file (`&file[t->p_args]`), which `main.c` maps with `mmap(..., PROT_READ, MAP_PRIVATE, ...)`. — [verifier.c](https://raw.githubusercontent.com/digama0/mm0/master/mm0-c/verifier.c), [main.c](https://raw.githubusercontent.com/digama0/mm0/master/mm0-c/main.c)
- The format is designed so files are "consumed by the verifier in situ," with no complex parsed data structures. — [mm0 repo](https://github.com/digama0/mm0)

### Inferences
- **Every bounded-memory SAT checker relies on producer-side liveness**: DRAT/LRAT `d` lines, FRAT `d`/`f` lines, VeriPB core/derived deletions. The only producer-free techniques are:
  1. The backward pass, which in drat-trim and lrat-trim trimming mode means the whole proof in RAM.
  2. FRAT's backward pass over a file on disk, which needs a reverse-parseable, seekable file and still uses FRAT's `d`/`f` steps to size the active set.
- frat-rs's memory bound is "active set," and that comes from the solver's deletions. A backward read of an AITP-like file with no deletions would get last-use for free: the first sighting in reverse is the last use. But it would require reading the input backward first, which counts as a second parse (forbidden).
- **MMB is the closest type-theory analog, and its memory bound comes from format design, not checker cleverness.** Proof-internal terms are scoped to one statement, so the checker resets its store per statement, and global statements live in the mmapped file. lean4export's global hash-consing breaks this scoping. 72% of expressions are used by one proof, but the reader cannot know which ones until EOF.
- A transferable piece of MMB's design: keep cross-declaration data (types and statements of declarations) as compact, file-like encodings that are not resident objects, and treat proof-term objects as scratch. AITP would have to approximate "proof-local" heuristically, since the file doesn't declare it.
- The FRAT result "memory savings unchanged without hints" suggests that, for AITP, the memory lever is liveness and representation, not extra checking information.

### Gaps
- I did not obtain the LRAT papers' text (Cruz-Filipe et al., CADE 2017; "Faster LRAT checking than solving", SAT 2023). Claims about LRAT's deletion lines are cited here only via lrat-trim, cake_lpr and FRAT.
- I did not read frat-rs source to confirm whether phase 1 reads the FRAT file backward with seek and a buffer, or uses mmap. The paper does not describe the low-level I/O mechanism.
- I found no data on Carcara, Ethos, LFSC or cvc5 memory use on huge proofs, or on whether Alethe checkers free steps after use.

---

## Q3. Computing last-use information when the producer gives none: backward passes, reference counting, reversed temp files, spilling to disk

### Takeaway
The documented techniques are these:
- Backward marking over an in-memory proof (drat-trim, lrat-trim).
- A backward pass over a reverse-parseable on-disk file that writes a compact reversed temp file, then a forward renumbering pass that re-reverses it (frat-rs). Its temp file is about 29% of the input.
- An optional in-memory variant of that temp file (`-m`), which trades RSS for speed.

I found no SAT/SMT checker that computes liveness by online reference counting without a backward pass. Without future knowledge, refcounts can never reach zero safely.

### Cited Findings
- drat-trim: the first mark in a backward pass is the last forward use, so optimized deletion info is a by-product of the backward pass and is emitted in post-processing. — [DRAT-trim paper](https://www.cs.utexas.edu/~marijn/publications/drat-trim.pdf)
- frat-rs:
  - Phase 1 goes backward and writes the `revcert` temp file (reversed and annotated).
  - Phase 2 goes forward and reverses it back.
  - "the entire proof is never in memory at once"
  - The temp file is 28.68% of FRAT size and 47.60% of LRAT size.
  - Sources: [FRAT HTML](https://arxiv.org/html/2109.09665v3), [frat README](https://github.com/digama0/frat)
- frat-rs `-m`: the intermediate file is held in memory instead of on disk, sized by default at 5× the FRAT file. — [frat README](https://github.com/digama0/frat)
- The FRAT format makes backward reading possible: zero-terminated segments plus varints whose continuation bytes are nonzero mean a reader can find boundaries going backward. — [FRAT HTML](https://arxiv.org/html/2109.09665v3)
- lrat-trim: trimming means parsing the whole proof into memory; `--no-trim` gives forward on-the-fly checking with eager deletion. — [lrat-trim.c](https://raw.githubusercontent.com/arminbiere/lrat-trim/master/lrat-trim.c)
- Producer-side alternatives are expensive. Storing antecedent graphs costs 10× to 100× memory in the producer, and hint-annotated proofs are about 10× larger. — [druptrim.pdf](https://www.cs.utexas.edu/~marijn/publications/druptrim.pdf)

### Inferences (labelled; none of this is from a source)
- **Why the SAT tricks don't drop straight into AITP.** Every SAT method gets last-use either from the producer or from a backward pass. AITP forbids both a full in-memory load and a second parse of the NDJSON. So exact liveness is unavailable, and AITP must use speculative discarding with a safe fallback, as below.
- **FRAT-style "compact intermediate written during the single forward parse."** While parsing forward once, AITP could append each expression in a compact binary record to an anonymous or temp file-backed log:
  - Encoding: a tag plus children as varint deltas `self_id - child_id`. Deltas are positive because references point backward, and small because of locality.
  - FRAT/LRAT-style varints give the observed ~2.5–3× compression over text in SAT ([arXiv 1610.06229](https://arxiv.org/pdf/1610.06229)).
  - After a theorem is checked, the full in-RAM node representation of expressions *first created inside that theorem's id range* (the "young generation") is dropped. Only the compact log record survives, plus an id→offset index, which is itself compressible since ids are dense.
  - If a later line references a dropped id (rare if 72% are single-use), the node is rehydrated from the compact log, not from the original NDJSON.
  - This is a single parse. It differs from the excluded "re-read from file" idea because the re-read source is a pre-parsed compact binary, not NDJSON text. Whether that difference is acceptable under the "parse twice" rule is a policy question for the project.
  - Expected memory: (compact log, if resident) + (index) + (live hot set). It is RSS-saving only if the log is on disk or its pages are not resident.
- **Generational heuristic as a substitute for liveness.**
  - Expressions created while reading theorem *T*'s value are likely proof-only (82% reachable only from proofs).
  - Those referenced by *T*'s type, or by later definitions' types or values, are promoted when the reference is seen. The reference is explicit in the input line, so promotion costs no extra parsing.
  - This is analogous to VeriPB's derived set (free to delete) vs core set (deletion must be justified).
- **Soundness reasoning.**
  - In SAT, discarding a clause can only cause rejection, never false acceptance, because deletions weaken the formula ([arXiv 1610.06229](https://arxiv.org/pdf/1610.06229)).
  - In AITP, discarding is sound as long as either (a) a later reference rehydrates structurally identical data, or (b) it is detected and the checker declines.
  - The dangerous variant is discarding *cached verdicts or derived facts* (type-inference caches, defeq caches, "already checked" flags) and then trusting a stale cache keyed by a reused id or address. Ids in lean4export are immutable, so keying caches by export id rather than by recycled memory addresses avoids ABA-style unsoundness.
- **Online reference counting cannot give zero-safe frees without future knowledge.** In-degree from later lines is unknown until EOF, which is the same reason drat-trim needs the backward pass. Refcounts help only for checker-internal derived terms (results of whnf, instantiation and so on). Those are not in the input, and their lifetimes are known to the checker.

### Gaps
- I found no published SAT/SMT checker that speculatively discards data and rehydrates on demand from a checker-written compact log. The closest is frat-rs's temp file, which is written for the second pass, not for random-access rehydration.
- I found no measurements of the RSS effect of file-backed temp storage (on disk vs frat-rs `-m`) beyond the 5× sizing hint.

---

## Q4. Binary vs text proof formats: size, parse cost, memory

### Takeaway
Binary DRAT and LRAT use a varint (7-bit little-endian, continuation bit) literal encoding. They are about 2.5–3× smaller on disk than text. FRAT's binary encoding is additionally reverse-parseable. I found no published parse-time measurements for binary vs ASCII.

### Cited Findings
- Binary DRAT ([arXiv 1610.06229](https://arxiv.org/pdf/1610.06229); [drat-trim README](https://github.com/marijnheule/drat-trim)):
  - Each lemma is a byte `a` (0x61) or `d` (0x64), then literals as unsigned variable-byte integers, then a zero byte.
  - Literals map to 2v or 2v+1.
  - "Emitting proofs in the binary format reduces the size on disk by approximately a factor of three."
  - Example: 26 bytes plain vs 12 bytes binary.
- Heule's clausal proof compression paper: ASCII proofs compress "with a factor of roughly 2.5 by using a binary encoding of literals." Further methods reduced one proof from 13 GB (2 GB after symmetry breaking) to 128 MB. — [CPC.pdf](https://cs.utexas.edu/~marijn/publications/CPC.pdf)
- FRAT ([HTML](https://arxiv.org/html/2109.09665v3)):
  - Signed values use zigzag (n≥0 → 2n, −n → 2n+1).
  - Binary is bidirectionally parseable because continuation bytes are nonzero.
  - Binary LRAT is ambiguous in reverse, and the ASCII code of `a` (0x61) is also a valid encoded ID.
- lrat-trim writes binary output by default ([lrat-trim.c](https://raw.githubusercontent.com/arminbiere/lrat-trim/master/lrat-trim.c)). cake_lpr reads binary LRAT/LPR natively ([README](https://github.com/tanyongkiam/cake_lpr)).
- MMB is a binary format meant for in situ verification without building complex parsed structures ([mm0 repo](https://github.com/digama0/mm0); [mmb.md](https://github.com/digama0/mm0/blob/master/mm0-c/mmb.md)).

### Inferences
- AITP cannot change its input format. The binary lessons apply to any internal spill or log format AITP writes itself:
  - zigzag/varint encoding
  - delta-coding of back-references
  - zero-byte record terminators for reverse scans
- A ~3× ratio, applied to the 82% proof-only portion, is the kind of saving that could move AITP from about 10 B/expr toward the ≤8 B/expr budget. Example: proof-only expressions at about 3–4 B compact, other expressions at full size. This is arithmetic, not a measurement.

### Gaps
- I found no published instruction or parse-time comparison of binary vs ASCII DRAT/LRAT parsing.

---

## Q5. Streaming/online checking with bounded memory, guarantees lost, and transferability

### Takeaway
Pure forward streaming with producer deletions (cake_lpr, lrat-trim `--no-trim`, drat-trim `-f`) bounds memory to the active set and checks every step. Backward or trimming modes (drat-trim default, lrat-trim default, frat-rs default) check only steps that contribute to the final goal, so malformed unused steps go undetected. For a Lean kernel, where every declaration must be checked and the arena's `bad/` tests penalize missed errors, trimming-style skipping is not acceptable. Forward streaming is the only applicable mode, and AITP must supply its own speculative liveness.

### Cited Findings
- frat-rs skips steps that don't contribute by default; `--full` checks everything. The README warns that a malformed step may go unnoticed. — [frat README](https://github.com/digama0/frat)
- lrat-trim restricts checking to the trimmed proof by default when an empty clause exists. `--no-trim` makes it check forward on the fly and free eagerly. — [lrat-trim.c](https://raw.githubusercontent.com/arminbiere/lrat-trim/master/lrat-trim.c)
- drat-trim checks only marked lemmas in backward mode ("unmarked lemma … is skipped"). Its handling of unit-clause deletion can flip validity either way. — [druptrim.pdf](https://www.cs.utexas.edu/~marijn/publications/druptrim.pdf); [arXiv 1610.06229](https://arxiv.org/pdf/1610.06229)
- cake_lpr streams line by line, keeps only the active clause array, and is verified to machine code. — [cake_lpr PDF](https://research.chalmers.se/publication/531575/file/531575_Fulltext.pdf)
- VeriPB keeps the full guarantee only while core deletions are checked. On a failed checked deletion, it degrades to unchecked mode and loses the guarantee. — [PB26 doc](https://www.cril.univ-artois.fr/PB26/descr/Documentation_VeriPB_general.pdf) (via search summary)
- mm0-c checks every statement in one forward pass, with per-statement store and heap reset and fixed-size highwater-bounded buffers. — [verifier.c](https://raw.githubusercontent.com/digama0/mm0/master/mm0-c/verifier.c)

### Per-technique catalogue and transferability (inference unless a cell cites a source)

| Technique | Mechanism | Producer support? | Passes | Memory / instr cost (documented) | Unsound-accept risk | Transfer to AITP (inference) |
|---|---|---|---|---|---|---|
| DRUP/DRAT `d` lines ([druptrim](https://www.cs.utexas.edu/~marijn/publications/druptrim.pdf), [DRAT doc](https://arxiv.org/pdf/1610.06229)) | Producer states when a clause is dead | Yes | 1 (forward) or backward | Proofs about 2× RUP size; large check-time cut | None from deleting; ignoring unit deletions changes verdicts | No: input fixed, no lifetimes |
| drat-trim backward + core-first ([paper](https://www.cs.utexas.edu/~marijn/publications/drat-trim.pdf)) | Load all, mark backward; first mark = last use | No (uses `d` if present) | Load + backward | Whole proof in RAM (21.5 GB max in [FRAT eval](https://arxiv.org/html/2109.09665v3)) | Skips unused steps (not checked) | No: full load; skipping unacceptable for a kernel |
| drat-trim optimized-deletion output ([paper](https://www.cs.utexas.edu/~marijn/publications/drat-trim.pdf)) | Backward pass emits last-use info for a later forward checker | No | 2 | As above | n/a | Only as an offline preprocessing idea; violates one-parse rule |
| FRAT + frat-rs ([HTML](https://arxiv.org/html/2109.09665v3), [repo](https://github.com/digama0/frat)) | Reverse-parseable binary; backward pass from disk writes reversed temp (≈29%); forward renumber | Yes (`d`, `f`, optional `l`) | 2 (over file + temp) | Median peak memory 5.4% of DRAT; avg 319 MB vs 2.66 GB; elaboration median −84% | Untrusted elaborator; output re-checked by LRAT checker; default skips unused steps | Partly: borrow the compact varint and delta temp-log idea and the disk-backed intermediate; the backward pass itself is not allowed |
| lrat-trim `--no-trim` ([src](https://raw.githubusercontent.com/arminbiere/lrat-trim/master/lrat-trim.c)) | Forward on-the-fly check, eager delete | Yes (`d` lines) | 1 | "reduce memory usage substantially" (no numbers) | Use-after-delete is an error | Pattern matches AITP's single pass, but needs speculative deletion plus rehydration |
| cake_lpr ([PDF](https://research.chalmers.se/publication/531575/file/531575_Fulltext.pdf)) | Line-by-line stream; GC frees deleted clauses | Yes (deletions and hints from producer/elaborator) | 1 | Bounded by active set; 4 GiB default heap | Verified to machine code | Same as above |
| VeriPB core/derived ([overview](https://veripb.github.io/overview.html)) | Derived deletions free; core deletions justified | Yes | 1 | Not documented | Unchecked mode loses guarantees | Conceptual: "derived = proof-only" (discard freely if restorable) vs "core = declaration types" (keep) |
| MMB/mm0-c ([mmb.md](https://github.com/digama0/mm0/blob/master/mm0-c/mmb.md), [verifier.c](https://raw.githubusercontent.com/digama0/mm0/master/mm0-c/verifier.c)) | Per-statement scratch store and heap reset; global data in mmapped file | Yes (format scopes sharing per proof) | 1 | Fixed highwater buffers | Verifier is small and trusted | The ideal AITP would emulate: treat each theorem's newly created ids as scratch, demote to compact cold storage after checking, promote on later reference |
| Binary varint encoding ([DRAT doc](https://arxiv.org/pdf/1610.06229), [CPC](https://cs.utexas.edu/~marijn/publications/CPC.pdf)) | 7-bit varint, zigzag, 0 terminators | Producer format | — | 2.5–3× smaller than text | None | Yes, for AITP's internal cold-storage or log representation |

### Inferences
- The SAT literature's memory bounds depend almost entirely on producer liveness data. AITP's problem (no lifetimes, one pass, no full load) has no direct SAT precedent. The closest workable synthesis:
  - lrat-trim/cake_lpr-style forward streaming,
  - plus VeriPB-style "derived vs core" classification, applied heuristically by id range per declaration,
  - plus FRAT/binary-DRAT-style compact varint/delta encoding for demoted data,
  - plus on-reference rehydration from that compact form instead of from the NDJSON.
- Instruction-budget caveat (≤0.9×): the compact encode on demotion costs instructions for 82% of expressions. That cost is comparable in kind to FRAT's temp-file writes, which FRAT reports as net faster overall, but in a different setting. It must be measured. Rehydration is cheap only if mispredictions are rare: about 28% of expressions are used by more than one theorem, though many of those may be in the 18% non-proof set.

### Gaps
- No source quantifies forward-streaming vs backward checking peak RSS on the same LRAT proofs.
- I found no SMT-proof-checker (Carcara, Ethos, LFSC) documentation on discarding steps or terms during checking.
