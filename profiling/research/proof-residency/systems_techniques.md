# Systems techniques for holding or processing a huge append-only hash-consed DAG with low peak RSS (single parse, no full uncompressed materialisation)

Scope: Linux x86-64 peak-RSS accounting facts, spilling to disk, compressing the DAG in memory, deciding last use in one forward pass, and real systems that do similar things. Every claim has a source. Items marked **[measured here]** come from experiments run for these notes on Linux 6.18.33.2 (WSL2, 22 vCPU, 8 GiB swap partition, zswap not enabled). The C program is `/tmp/claude-1000/s/476451778962/scratchpad/rsstest.c`. Kernel source was downloaded from git.kernel.org torvalds/linux master on 2026-12-17.

---

## Q1. Linux peak-RSS accounting: what getrusage ru_maxrss, GNU time %M and cgroup memory.peak count

### Takeaway
`ru_maxrss` (and GNU time `%M`, which the Lean Kernel Arena uses) is the high-water mark of **mapped resident pages only**: anon + file-backed mmap (RssFile) + shmem/tmpfs/memfd mappings (RssShmem). It does **not** count page cache filled by read()/pread()/write(), unmapped memfd/tmpfs contents, swapped-out pages or zswap. MADV_DONTNEED and MADV_PAGEOUT lower RSS right away. MADV_FREE and MADV_COLD do not. Because it is a high-water mark, freeing only helps if it happens **before** the peak. cgroup v2 `memory.peak` is a different and broader counter: it includes page cache, tmpfs/shmem and zswap pool memory.

### Cited findings

**Definition and plumbing of ru_maxrss**
- `ru_maxrss` is "the maximum resident set size used (in KiB)", available since Linux 2.6.32. For RUSAGE_CHILDREN it is "the resident set size of the largest child, not the maximum resident set size of the process tree." Grandchildren count only if each intermediate process waited for its children. — [getrusage(2), man7.org](https://man7.org/linux/man-pages/man2/getrusage.2.html)
- GNU time: "%M Maximum resident set size of the process during its lifetime, in Kilobytes", and "Most information shown by time is derived from the getrusage system call. The numbers are only as good as those returned by getrusage." — [GNU time manual](https://www.gnu.org/software/time/manual/time.html)
- Kernel source, `kernel/sys.c` `getrusage()`: for RUSAGE_CHILDREN `maxrss = sig->cmaxrss`. For SELF it takes the max with `sig->maxrss` and with `setmax_mm_hiwater_rss(&maxrss, mm)` of the live mm. It ends with `r->ru_maxrss = maxrss * (PAGE_SIZE / 1024); /* convert pages to KBs */`. — [kernel/sys.c](https://git.kernel.org/pub/scm/linux/kernel/git/torvalds/linux.git/tree/kernel/sys.c)
- `kernel/exit.c`: when the thread group dies, `setmax_mm_hiwater_rss(&tsk->signal->maxrss, tsk->mm)`. When the parent reaps it, `maxrss = max(sig->maxrss, sig->cmaxrss); if (psig->cmaxrss < maxrss) psig->cmaxrss = maxrss;`. So the parent sees the **max** over descendants, not their sum. — [kernel/exit.c](https://git.kernel.org/pub/scm/linux/kernel/git/torvalds/linux.git/tree/kernel/exit.c)
- `include/linux/mm.h`: `get_mm_rss(mm) = get_mm_counter(mm, MM_FILEPAGES) + get_mm_counter(mm, MM_ANONPAGES) + get_mm_counter(mm, MM_SHMEMPAGES)`. MM_SWAPENTS is **not** included. `get_mm_hiwater_rss(mm) = max(mm->hiwater_rss, get_mm_rss(mm))`. `update_hiwater_rss()` raises `hiwater_rss` to the current RSS. `mm_counter_file()` puts swap-backed (shmem/tmpfs/memfd) folios in MM_SHMEMPAGES and other file folios in MM_FILEPAGES. `get_mm_counter` uses `percpu_counter_read_positive`, an approximate per-CPU counter read. — [include/linux/mm.h](https://git.kernel.org/pub/scm/linux/kernel/git/torvalds/linux.git/tree/include/linux/mm.h)
- `hiwater_rss` is only stored lazily, just before RSS is lowered. `update_hiwater_rss()` is called in `zap_vma_range_batched()` (mm/memory.c, used by MADV_DONTNEED and munmap), `unmap_region()` (mm/vma.c), the MADV_FREE path (mm/madvise.c), and `try_to_unmap_one()` / `try_to_migrate_one()` (mm/rmap.c, reclaim and migration, with the comment "Update high watermark before we lower rss"). So reclaim and swap-out also preserve the peak. — [mm/memory.c](https://git.kernel.org/pub/scm/linux/kernel/git/torvalds/linux.git/tree/mm/memory.c), [mm/vma.c](https://git.kernel.org/pub/scm/linux/kernel/git/torvalds/linux.git/tree/mm/vma.c), [mm/rmap.c](https://git.kernel.org/pub/scm/linux/kernel/git/torvalds/linux.git/tree/mm/rmap.c), [mm/madvise.c](https://git.kernel.org/pub/scm/linux/kernel/git/torvalds/linux.git/tree/mm/madvise.c)
- proc(5): VmHWM is "Peak resident set size ('high water mark')". VmRSS "is the sum of RssAnon, RssFile, and RssShmem". RssFile is "Size of resident file mappings". RssShmem "includes System V shared memory, mappings from tmpfs(5), and shared anonymous mappings". VmSwap is "Swapped-out virtual memory size by anonymous private pages; shmem swap usage is not included". Several of these values are documented as "inaccurate". — [proc_pid_status(5), man7.org](https://man7.org/linux/man-pages/man5/proc_pid_status.5.html)

**How the Lean Kernel Arena measures** (local clone of github.com/leanprover/lean-kernel-arena, commit b990dc5, 2026-12-15)
- `lka.py` runs `perf stat -j -e task-clock -e instructions -- time -f "...max_rss_kb=%M" -- <cmd>` and stores `max_rss = max_rss_kb * 1024`. So the RSS metric is GNU time `%M`, which is wait4/getrusage ru_maxrss of the child. It is not cgroup memory. The instruction metric is the perf `instructions` event over the whole command. — [lka.py in leanprover/lean-kernel-arena](https://github.com/leanprover/lean-kernel-arena/blob/main/lka.py) (lines 495–590 in the local checkout)

**madvise semantics**
- MADV_DONTNEED: "The resident set size (RSS) of the calling process will be immediately reduced however." Anonymous private pages later read back as zero-fill. File/shared mappings are repopulated from the backing object. — [madvise(2)](https://man7.org/linux/man-pages/man2/madvise.2.html)
- MADV_FREE (4.5+): "the freeing could be delayed until memory pressure occurs". Only private anonymous memory. — [madvise(2)](https://man7.org/linux/man-pages/man2/madvise.2.html). Go 1.16 switched its default back to MADV_DONTNEED so that "process-level memory statistics like RSS will more accurately reflect the amount of physical memory being used". — [Go 1.16 release notes](https://go.dev/doc/go1.16)
- MADV_COLD (5.4+): only makes pages "a more probable reclaim target should there be a memory pressure". It is nondestructive. MADV_PAGEOUT (5.4+): "Reclaim a given range of pages": anonymous pages are swapped out, and dirty file pages are written back. MADV_REMOVE frees a range and its backing store (hole punch) for shared writable mappings. — [madvise(2)](https://man7.org/linux/man-pages/man2/madvise.2.html)

**cgroup v2 (a different metric)**
- cgroup memory tracks "Userland memory - page cache and anonymous memory", kernel data structures and TCP buffers. `memory.peak` is "The max memory usage recorded for the cgroup and its descendants". `memory.stat` `file` is "Amount of memory used to cache filesystem data, including tmpfs and shared memory". `shmem` covers "tmpfs, shm segments, shared anonymous mmap()s". `zswap` is "Amount of memory consumed by the zswap compression backend". Swap is reported separately in `memory.swap.current`. — [Documentation/admin-guide/cgroup-v2.rst](https://docs.kernel.org/admin-guide/cgroup-v2.html)
- `obj_cgroup_charge_zswap()` in mm/memcontrol.c calls `obj_cgroup_charge(objcg, ...)`, so the compressed zswap pool is charged to the cgroup's memory counter. — [mm/memcontrol.c](https://git.kernel.org/pub/scm/linux/kernel/git/torvalds/linux.git/tree/mm/memcontrol.c)
- A memory area stays charged to the cgroup that instantiated it until it is released. — [cgroup-v2.rst "Memory Ownership"](https://docs.kernel.org/admin-guide/cgroup-v2.html)

**[measured here] Child ru_maxrss under each memory kind** (512 MiB of data, 32 MiB chunks, baseline ≈ 0.8 MiB)

| Case | child ru_maxrss | Notes from /proc/self/status at end |
|---|---|---|
| read() a 512 MiB file through a 1 MiB buffer | 1.8 MiB | page cache not counted |
| mmap the file, touch all pages | 513 MiB | all of it is RssFile |
| mmap the file, touch per 32 MiB chunk then MADV_DONTNEED it | 32 MiB | RssFile drops at once |
| memfd filled with write(), never mapped | 1.8 MiB | 512 MiB of RAM held in shmem but not counted |
| memfd mmap'd, touched | 513 MiB | RssShmem. munmap drops VmRSS, VmHWM stays |
| memfd mmap'd, chunk + MADV_DONTNEED | 32 MiB | data still lives in the memfd |
| anon: touch 512 MiB, then DONTNEED all | 512 MiB | peak already set |
| anon: chunk + DONTNEED | 32 MiB | |
| anon: chunk + MADV_FREE | 513 MiB | RssAnon not reduced without memory pressure |
| anon: chunk + MADV_PAGEOUT (swap present) | 32 MiB | VmSwap = 512 MiB, not counted |
| anon: chunk + MADV_COLD | 513 MiB | no effect |
| O_TMPFILE: write 512 MiB, then pread it all back | 1.8 MiB | page cache not counted |
| `/usr/bin/time -f %M` around the whole test parent | 525128 KiB | equals the largest child, not the sum |

### Inferences
- Under the arena metric, anything not mapped into the checker's page tables is free: page cache from read()/pread() of the input or of a spill file, memfd/tmpfs contents read with pread, swap and zswap. Only mapped pages (anon, file mmap, shmem mmap) count.
- **Mmap of the input file counts.** If the 1.5–6.3 GB NDJSON is mmap'd and scanned, every touched page enters RssFile. A streaming read() through a small buffer (or MADV_DONTNEED behind the cursor) avoids this cost entirely. This is directly confirmed by the experiment above.
- Since ru_maxrss is a high-water mark, the only thing that matters is the largest simultaneously-mapped set. Releasing memory must use munmap, MADV_DONTNEED or MADV_PAGEOUT (not FREE or COLD), and it must happen before the peak forms.
- Allocator behaviour matters. Freed heap memory still counts until the allocator returns it to the kernel with munmap or MADV_DONTNEED. glibc malloc and jemalloc defaults can keep it, or return it with MADV_FREE, which leaves RSS high. This is an inference from the MADV_FREE facts above; allocator defaults were not verified in these notes.
- **Metric-gaming caveat.** Holding the DAG in an unmapped memfd or tmpfs file and reading it with pread would show near-zero ru_maxrss while still using the same physical RAM. A cgroup metric would count it. Splitting into multiple processes would also understate ru_maxrss, because it reports the max over processes, not the sum. Both exploit the metric rather than reduce memory. They may be judged as cheating, and they would not hold if the arena switched to cgroup accounting. A disk spill file through pread is also uncounted, but its page cache is clean and reclaimable after writeback, so it is a genuine reduction of committed memory, at least in principle.
- GCP VM images usually ship without swap, so MADV_PAGEOUT of anonymous memory would probably do nothing there. This is an inference and was not verified for the arena VMs. MADV_PAGEOUT and MADV_DONTNEED on clean file-backed pages work without swap.

### Gaps
- The configuration of the arena VMs (swap, zswap, perf_event_paranoid, whether `instructions` includes kernel-mode instructions) was not checked. If kernel instructions are counted, the syscall overhead of pread or write spills adds to the instruction metric.
- How inaccurate `percpu_counter_read_positive` is for the hiwater value at the 1–3 GB scale was not quantified. It is likely small (per-CPU batch × nr_cpus pages).

---

## Q2. Spilling to disk during the single parse, reading back with pread, and out-of-core graph systems

### Takeaway
Writing a compact binary record per node to an O_TMPFILE (or an unlinked temp file) during the parse, then reading the needed parts back with pread, keeps the data outside ru_maxrss. Measured here, a pread from hot page cache costs about 0.76 µs per call regardless of size up to 256 B (about 1.6 µs for 4 KiB). So per-node pread is far too expensive at 27.7M nodes (about 21 s). Reads must be batched by proof or by block (for example, one pread per proof region or per 64 KiB block). Classic out-of-core graph systems (GraphChi, X-Stream, time-forward processing) assume a known edge list and iterative or sorted passes, so they fit the "one forward parse" constraint poorly. Their useful ideas are sequential block I/O and priority-queue-driven forwarding.

### Cited findings
- **[measured here]** Random pread from a 512 MiB file already in page cache took 762 ns per call for 16 B, 826 ns for 256 B and 1586 ns for 4096 B (2M calls each, WSL2 on Linux 6.18). Syscall cost on a GCP KVM guest may differ. Program: `/tmp/claude-1000/s/476451778962/scratchpad/preadbench.c`.
- **[measured here]** Writing a 512 MiB O_TMPFILE and reading it all back with pread left child ru_maxrss at 1.8 MiB (see the Q1 table).
- Time-forward processing (Chiang et al., improved by Arge with the buffer tree) evaluates a DAG in topological order. Values flow forward along edges through an external priority queue keyed by the target vertex, giving O(sort(E)) I/Os. It needs the out-edges (consumers) of each vertex to be known when that vertex is processed. — [I/O-efficient DAG/SCC paper, par.nsf.gov](https://par.nsf.gov/servlets/purl/10407974); [Arge, "The buffer tree", Algorithmica 37(1) 2003, via ArgeBeDe05](https://www3.cs.stonybrook.edu/~bender/newpub/ArgeBeDe05-sicomp.pdf); applied example: [Efficient BDD manipulation in external memory (Adiar)](https://arxiv.org/pdf/2104.12101)
- GraphChi (OSDI 2012), Parallel Sliding Windows: vertices are split into intervals and edges are sharded by destination and sorted by source, so a vertex-centric computation runs from disk with mostly sequential I/O. Preprocessing (sharding) is required and can dominate runtime. — [GraphChi paper](https://15799.courses.cs.cmu.edu/fall2013/static/papers/osdi2012-graphchi.pdf); [course notes](https://www.cl.cam.ac.uk/~ey204/teaching/ACS/R212_2014_2015/presentation/S5/Patrick_GRAPHCHI.pdf)
- X-Stream (SOSP 2013): edge-centric scatter-gather that streams unordered edge lists sequentially, with no sort preprocessing. Its trade-off is limited random access to vertices. — [X-Stream paper](https://www.cl.cam.ac.uk/~ey204/teaching/ACS/R244_2017_2018/papers/roy_SOSP_2013.pdf)
- GridGraph notes that GraphChi's shard access can still fragment reads across shards. — [GridGraph ATC'15](https://pacman.cs.tsinghua.edu.cn/~zxw/data/publications/gridgraph_atc15.pdf)

### Inferences
- **Cost estimate for a spill file.** For 27.7M nodes, a compact record of about 3–6 B per App (see Q3) means about 100–170 MB written once. At the measured 0.8 µs/syscall, write() in 1 MiB batches costs a few hundred syscalls, which is negligible. Read-back cost depends on granularity. If proofs are spilled contiguously (each proof's private nodes form a contiguous id range when the exporter emits a proof's subterms just before the declaration, which needs checking), one pread per proof (on the order of 10^5–10^6 proofs, not verified) costs well under 1 s. Per-node pread does not fit.
- **The read-back problem is the unknown future reference.** The spill does not need to be re-parsed: binary records can be decoded with no JSON parsing, which removes the "second parse" cost. What remains is decoding (varint) plus syscalls. In instruction terms, decoding a 3–6 B varint record is perhaps 10–30 instructions per node, against hundreds for JSON parsing. This is an inference; JSON parse cost per line was not measured here.
- **Placement in memory.** Pages read back with pread into a small reusable buffer count only for the buffer. If instead the spill file is mmap'd, the pages read become RssFile, and they must be dropped with MADV_DONTNEED (verified above to work immediately on file mappings).
- Time-forward processing would need "who references node X later", which is exactly what is unknown during the single parse. It does fit a two-phase scheme: parse once, write records plus a reverse reference list, then sort. The sort is an extra pass over the binary records, not over the text.

### Gaps
- No public measurements were found of pread latency on GCP N2/C3 KVM guests. The 0.76 µs figure is from WSL2 (Hyper-V), and syscall cost depends on mitigations.
- Whether the arena counts kernel-mode instructions in `instructions` (this decides whether syscall-heavy spill paths hurt the 0.9× instruction target) was not verified.

---

## Q3. In-memory compression of the DAG: achievable bytes per App node

### Takeaway
Child ids are usually close to the parent's own id, so delta-from-self plus a variable-length byte code shrinks App(f, a) well below the competitor's 10 B/node. Measured on navier-stokes-euler: plain LEB128 of the two deltas averages **4.12 B per App**, and zlib-1 over 64 KiB blocks gets **2.76 B per App**. Far references are about 35% of child references but go to only about 1M distinct targets. The full distribution is in the "[measured here]" block below. Byte-aligned varints (LEB128 or Stream VByte) decode at billions of integers per second with SIMD. LZ-family block compressors (LZ4 at about 5 GB/s decompression, zstd -1 at about 1.6 GB/s) add ratio but need block-granular random access. WebGraph-style bit codes (gap, ζ, referentiation) reach about 3 bits/link on web graphs, but they are bit-granular and slower to decode.

### Cited findings
- WebGraph (Boldi & Vigna, WWW 2004) compresses successor lists with gaps (first successor relative to the source node), intervalisation, referentiation (copying from a similar earlier list) and ζ codes. It reported 3.08 bits/link on WebBase (118M nodes, 1B links) and 2.89 bits/link on its transpose. — [WebGraph I paper](https://archives.iw3c2.org/www2004/proceedings/docs/1p595.pdf); [Vigna's copy](https://vigna.di.unimi.it/algoweb/WebGraph.pdf)
- Zuckerli (2020) reports 20–30% less space than WebGraph on web graphs. — [Zuckerli, arXiv 2009.01353](https://arxiv.org/pdf/2009.01353)
- k2-trees (Brisaboa, Ladra, Navarro) and related compact adjacency structures: [Navarro et al., tweb10](https://users.dcc.uchile.cl/~gnavarro/ps/tweb10.pdf). These target adjacency-matrix queries. For an out-degree-2 DAG keyed by id, delta + varint is simpler (inference).
- Stream VByte (Lemire, Kurz, Rupp 2017) separates control bytes from data. It decodes "more than 4 billion differentially-coded integers per second" (Haswell, 3.4 GHz), up to 2× faster than varint-G8IU. Masked VByte decodes 2–4× faster than scalar VByte. — [Stream VByte, arXiv 1709.08990](https://arxiv.org/abs/1709.08990v2); [Vectorized VByte Decoding, arXiv 1503.07387](https://arxiv.org/pdf/1503.07387)
- LZ4 v1.11.1 on a Core i7-9700K, single thread: ratio 2.113, compression 780 MB/s, decompression 5060 MB/s. zstd 1.5.7 -1: ratio 2.896, 512 MB/s / 1570 MB/s. Snappy: 2.090, 529 / 1370 MB/s. Measured on the Silesia corpus, not on graph data. — [lz4/lz4 README](https://github.com/lz4/lz4)
- Git packfiles store objects zlib-deflated. OFS_DELTA encodes its base as a "negative offset from the type-byte of the header of the ofs-delta entry", using an offset varint (7-bit groups, MSB continuation, plus 2^7+…+2^(7(n−1)) bias so encodings are unique). The .idx maps names to 31-bit offsets, with a separate 8-byte table for packs over 2 GiB. — [gitformat-pack](https://git-scm.com/docs/gitformat-pack)
- Hash-consing (Filliâtre & Conchon, ML Workshop 2006) keeps maximal sharing through a weak hash table, so terms no longer referenced elsewhere can be GC-collected. This is a liveness-by-reachability mechanism. — [hash-consing2.pdf](https://usr.lmf.cnrs.fr/~jcf/ftp/publis/hash-consing2.pdf); [hashcons OCaml package](https://ocaml.org/p/hashcons/1.4.0/doc/README.html)

**[measured here] Child-id delta distribution of App nodes in navier-stokes-euler.ndjson (1.56 GB)**
Script: `/tmp/claude-1000/s/476451778962/scratchpad/appdelta.py`, a streaming pass with Python regex over `lean-kernel-arena/_build/tests/navier-stokes-euler.ndjson`. Deltas are computed as `ie − fn` and `ie − arg`.
- Expression lines: 27,747,197 (max ie 27,747,196). App lines: 24,616,109 (88.7%).
- `fn` delta: ≤127 for 68.5%, 128–16383 for 4.6%, 16K–2M for 6.5%, >2M for 20.4%. Exactly 1 for 47.0%: f is the immediately preceding node.
- `arg` delta: ≤127 for 45.6%, 128–16383 for 10.9%, 16K–2M for 8.2%, >2M for 35.3%. Exactly 1 for 32.3%.
- Most common (LEB128 length f, LEB128 length a) pairs: (1,4) 28.4%, (1,1) 27.8%, (4,1) 12.5%, (1,2) 6.8%, (1,3) 5.6%, (4,4) 3.9%.
- **LEB128(Δf) + LEB128(Δa): 4.12 B per App** (no tag byte). For comparison, two absolute u32 ids are 8 B.
- zlib level 1 per 64 KiB block of the LEB128 stream: **2.76 B per App**. zlib level 1 of fixed u32 delta pairs: 3.30 B per App.
- **Far references go to a small set of targets.** Script: `/tmp/claude-1000/s/476451778962/scratchpad/fartargets.py`. Of 49,232,218 App child references:
  - 17,337,351 (35.2%) point more than 16,383 ids back, but they hit only **1,052,188 distinct targets (3.8% of nodes)**.
  - 13,722,125 (27.9%) point more than 2M back and hit only **581,332 distinct targets (2.1% of nodes)**.
  - 70.0% of the >16,383-back references target an absolute id below 2^21, the first 2.1M nodes (the prelude or library part of the file).
  - These counts include only App children. Children of lam, forallE, letE, proj and mdata nodes were not counted.

### Inferences
- **Mixed coding.** The measured shape (half of references at distance 1, about a third very far but concentrated on about 1M popular targets) suggests coding each child as either "short delta" or "index into a popular-target table". Popular targets would be renumbered densely into a 20-bit space, so each far reference costs about 3 B instead of 4 B. Rough estimate: about 3.5 B per App with byte alignment, and about 2.5 B with an entropy coder. This is an inference that has not been implemented. It ignores tag bytes for non-App nodes and the index.
- **Layout per node.** A per-node variable-length encoding needs an index (id → byte offset) for random access, which itself costs 4–8 B/node unless it is sampled. The usual fix is a sampled index (one absolute offset per block of 64–256 nodes plus a sequential decode within the block), as in Git .idx plus pack, or WebGraph's offsets. With 128 nodes per block and an 8 B offset, the index adds about 0.06 B/node, but random access then costs an average decode of about 64 records. A per-block 1-byte length table (as in Stream VByte's control bytes) allows a skip scan without full decoding.
- **Hash-consing table.** If the checker needs a hash-consing table (structure → id) during parsing, it is an extra per-node cost on top of node storage. With ids given by the exporter, an input already hash-consed by the exporter may not need dedup at load time. This depends on AITP's design and was not verified here.
- **Combination.** Keep an "active" uncompressed working set for the proof being checked, and keep older nodes in compressed blocks (varint + optional LZ4) that are decoded on demand into a small cache. Decoding 4–5 B/node at even 1 GB/s is about 5 ns/node, which is cheap relative to JSON parsing (inference).
- Bit-granular codes (ζ, Elias-γ) would get closer to WebGraph's about 3 bits/link, but they cost more instructions per decode than byte-aligned varints. They are only worth it if the memory target cannot be met otherwise (inference).

### Gaps
- No published bytes-per-node figures were found for compressed hash-consed term DAGs from proof assistants. The measured distribution above is the best available evidence.
- LZ4/zstd ratios on this specific delta stream were not measured (zstd and lz4 are not installed locally). zlib level 1 was used as a proxy.

---

## Q4. Last-use / reference counting in a single forward pass when future references are unknown

### Takeaway
No technique decides "never referenced again" before EOF without extra information. The workable patterns are: (a) speculative eviction. Nodes that have not been touched for a while are demoted to a compact form (compressed in RAM or spilled), and any later reference transparently faults them back in. This is a buffer pool with cheap misses. (b) Age-based or generational demotion that exploits "children are usually recent". (c) Making misses cheap by keeping a compact form rather than the text, so no re-parse is ever needed. Correctness never depends on predicting last use, only cost does.

### Cited findings
- Buffer-pool designs and age-based demotion: in Linux, MADV_COLD and MADV_PAGEOUT expose this policy directly to the application (hint vs. immediate reclaim). Only PAGEOUT and DONTNEED lower RSS immediately. — [madvise(2)](https://man7.org/linux/man-pages/man2/madvise.2.html)
- Weak-table hash-consing lets unreferenced terms be collected, but only by reachability from the live program, not by future references in the input. — [Filliâtre & Conchon](https://usr.lmf.cnrs.fr/~jcf/ftp/publis/hash-consing2.pdf)
- LLVM ThinLTO lazy metadata loading: the bitcode carries an index with the position of each metadata entry, "so that each can be loaded individually". Importing materialises only named metadata and what it transitively references. This reduced ThinLTO link time of `opt` with debug info from 282 s to 224 s (about 20%). The `-disable-ondemand-mds-loading` flag turns it off. — [D28113 (Mehdi Amini)](https://reviews.llvm.org/D28113?id=82490); [MetadataLoader.cpp](https://llvm.org/doxygen/MetadataLoader_8cpp_source.html)
- ThinLTO summaries "can be separately loaded without involving an LLVMContext", so the thin link avoids loading full IR. Full LTO "often requires a large amount of memory (to hold all IR at once)". — [LLVM blog, ThinLTO](https://blog.llvm.org/2016/06/thinlto-scalable-and-incremental-lto.html)
- rustc keeps crate metadata in `rustc_metadata`, loaded into `CStore` wrapped as `CrateMetadata`. The dev guide does not document lazy decoding. — [rustc-dev-guide: Libraries and metadata](https://rustc-dev-guide.rust-lang.org/backend/libs-and-metadata.html)

### Inferences
- **Reference-recency structure.** The measurement in Q3 shows about 65% of App child references land within 16,383 ids of the referencing node. The remaining 35% hit only about 1.05M distinct targets (3.8% of nodes), and 70% of those far references target the first 2.1M ids. So a three-part design fits:
  1. a hot window of recent nodes kept uncompressed;
  2. a pinned "popular/far-referenced" set of about 1M nodes;
  3. a compressed or spilled cold tier for the rest.

  Misses in the cold tier should then be rare. Which nodes become popular is only known after the fact. However, it can be learned online: promote a node to pinned on its first far reference, which costs one fault per popular node, about 1M faults in total. This is an inference.
- **Classifying at definition time.** Nodes reachable from non-theorem declarations (about 18%) can be pinned hot as soon as such a declaration is parsed. Nodes reached only from a proof can be demoted once that proof is checked. If a later proof references them (the 28% of proof-only nodes that are not single-use), it faults them back from the compact tier. The cost of a miss is a block decode (memory tier) or a pread plus decode (disk tier), never a JSON re-parse.
- The "competitor stores every node at 10 B" bound gives a budget of 0.8 × 10 B × 27.7M ≈ 222 MB for nodes on navier-stokes-euler (plus whatever else the competitor holds, which is not modelled here). Storing all nodes in a compact varint form in RAM (about 4–5 B/node per Q3) would already fit without any eviction, before counting index and hash-table overheads. This should be checked against AITP's actual non-node memory.
- **Cache-oblivious layouts** (e.g. van Emde Boas order) need the whole structure known in advance, so they do not apply to an append-only stream (inference; no source found specific to this setting).

### Gaps
- No paper was found on single-pass "unknown future reference" eviction for append-only DAG streams specifically. The closest literature is buffer management (LRU or CLOCK) and external-memory time-forward processing.
- Whether Lean exports emit a proof's private subterms contiguously, just before the declaration that uses them, was not checked. It decides whether proof-granular spill regions are contiguous.

---

## Q5. Real systems that do similar things (summary table)

### Takeaway
Production systems share one pattern: a compact on-disk or in-memory encoding, a position index (offsets) for random access, and on-demand materialisation of only what is referenced. Examples are Git packs (zlib + OFS_DELTA + .idx offsets), LLVM bitcode (metadata index → lazy load) and WebGraph (gap/ζ codes + offsets). None of them re-parse text.

### Cited findings
| System | Mechanism | Memory / speed facts | Source |
|---|---|---|---|
| Git packfile | zlib objects, OFS_DELTA as negative varint offset, .idx fanout + 31-bit or 64-bit offset table | no RSS figures in spec | [gitformat-pack](https://git-scm.com/docs/gitformat-pack) |
| LLVM ThinLTO lazy metadata | per-entry position index in bitcode, materialise transitively referenced metadata only | link time 282 s → 224 s on opt + debug info | [D28113](https://reviews.llvm.org/D28113?id=82490) |
| LLVM ThinLTO summaries | summaries loaded without LLVMContext, full IR not held at once | full LTO holds all IR at once | [LLVM blog](https://blog.llvm.org/2016/06/thinlto-scalable-and-incremental-lto.html) |
| WebGraph | gaps relative to source, ζ codes, referentiation, intervals | 2.89–3.08 bits/link (WebBase 2001) | [WWW 2004 paper](https://archives.iw3c2.org/www2004/proceedings/docs/1p595.pdf) |
| GraphChi / X-Stream | sharded or streamed edges on disk, sequential I/O | preprocessing needed (GraphChi), random vertex access limited (X-Stream) | [GraphChi](https://15799.courses.cs.cmu.edu/fall2013/static/papers/osdi2012-graphchi.pdf), [X-Stream](https://www.cl.cam.ac.uk/~ey204/teaching/ACS/R244_2017_2018/papers/roy_SOSP_2013.pdf) |
| LZ4 / zstd block compression | block-level random access, decode on demand | LZ4 5.06 GB/s decompression, zstd -1 1.57 GB/s (i7-9700K, Silesia) | [lz4 README](https://github.com/lz4/lz4) |
| Go runtime | DONTNEED instead of FREE for RSS-visible release | rationale: RSS accuracy | [Go 1.16 notes](https://go.dev/doc/go1.16) |

### Inferences
- For AITP the closest analogue is "Git pack + idx in RAM": nodes appended as varint records into 64 KiB blocks, a sampled offset table, and an optional LZ4 on cold blocks. Because the arena counts only mapped memory, the cold blocks could alternatively be written to an O_TMPFILE and preaded by block (uncounted). Q1 explains why the spill route is honest while a memfd is not.

### Gaps
- Specific memory numbers for rustc's lazy metadata decoding and GHC's interface-file loading were not found within the research budget.
