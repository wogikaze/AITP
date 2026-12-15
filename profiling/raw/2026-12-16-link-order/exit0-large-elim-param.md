# Unreproduced exit 0 on bad/bugs/large-elim-param (original record)

Recorded 2026-12-16 ~01:23 JST, binary /tmp/aitp-issue1.dtCJLY/aitp/target/x86_64-unknown-linux-musl/release/aitp (b67c144, committed PGO).
The per-run files (tt = GNU time output, pp = perf output) were overwritten each
iteration and removed by the same command; only the console line survives.

Command (zsh loop, run from /tmp/aitp-issue1.dtCJLY):

    env -u AITP_THREADS /usr/bin/time -o tt -f "%M %e %x" \
        perf stat -x';' -o pp -e instructions:u $N $T/$c.ndjson >/dev/null 2>&1
    echo "$c threads=$th $(tail -n1 tt) $(awk -F';' '/instructions/{print $1}' pp)"
    # printed through: awk '{print $1,$2,"rssKiB="$3,"wall="$4,"exit="$5,"instr="$6}'

Wrapper order: GNU time -> perf stat -> aitp. So %x is perf's exit status and
%M is the max RSS over time's children (perf and aitp), not aitp alone.
aitp's stdout/stderr went to /dev/null; aitp's own exit status was not recorded.

Verbatim console lines for this case (threads=default, three iterations):

    bad/bugs/large-elim-param threads=default rssKiB=14500 wall=0.04 exit=1 instr=1075670
    bad/bugs/large-elim-param threads=default rssKiB=14636 wall=0.04 exit=0 instr=1075680
    bad/bugs/large-elim-param threads=default rssKiB=14508 wall=0.04 exit=1 instr=1074429

## Follow-up (2026-12-16 ~01:30 JST)

Direct binary, same input, same build (no wrapper): exit 1, stdout empty,
stderr `line 86: large elimination from an inductive that may be in Prop`
(direct.exit / direct.stdout / direct.stderr in this directory).

What the recorded `exit=0` can mean, by the wrapper semantics measured here
(t1..t3, p3 in this directory):

- GNU time `%x` is the exit status of its child, which was `perf`, not aitp.
  If the child dies from a signal, GNU time prints `Command terminated by signal N`
  on a first line and `%x` = 0; the recording used `tail -n1`, which drops that line.
- `perf stat` exits 0 when its own child (here aitp) is killed by a signal
  (`perf stat -- sh -c 'kill -TERM $$'` -> perf exit 0, time `%x` 0).
- So `exit=0` is either (a) aitp exited 0 (a false accept), or (b) aitp died
  from a signal (or perf itself misreported). The record cannot separate them.

Circumstantial: the anomalous run's instructions:u (1,075,680) lie within the
reject runs' range (1,074,429 .. 1,075,670 in the same loop). The kernel log
(dmesg, uptime ~334,000 s to now) has no entry in that window; WSL logs
SIGSEGV/SIGABRT of other processes earlier in the same log, but would not log
SIGTERM/SIGKILL.

Repeats after the event (earlier session): 405 rejects of this input (direct,
under perf, under time->perf, 300 of them 8-way parallel), 0 accepts.

Status: NOT CONFIRMED as a false accept; kept as unreproduced. Future
measurement wrappers should record the checker's own status (e.g. run the
checker under `sh -c '...; echo $? > status'`, or put GNU time innermost) and
keep stdout/stderr.
