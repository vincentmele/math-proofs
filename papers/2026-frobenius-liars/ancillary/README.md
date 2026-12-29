# Ancillary files of *Odd composites without quadratic Frobenius liars of Jacobi symbol −1*

The script of checks, its output, and the programs and logs behind the numerical work of the paper (version of
26 December 2026, Section 8). Tools: PARI/GP 2.19.1 and Go 1.27.3. Each Go folder is a module of its own and builds
with `go build -o <name> .` inside the folder.

**Run the programs in a scratch copy of this folder, or give them another output prefix.** They write their output
under the names of the files shipped here: `-o c1e9` writes `c1e9-summary.tsv` (and a second table) in the current
folder, and the commands below redirect standard output to the names of the shipped logs. Run inside this folder, they
would overwrite the files that the paper quotes.

```bash
cp -r ancillary /path/to/scratch/ancillary && cd /path/to/scratch/ancillary    # then run the commands below there
```

## Contents

| Path | What it is | Paper |
|---|---|---|
| `checks.gp` | the PARI/GP script of the finite checks: 36 checks and 17 controls that must fail | Section 8.4 |
| `checks.log` | its output: "checks passed: 36; failed: 0; controls: 17, of which held (defects): 0" | Section 8.4 |
| `census/criterion/` | first census program: decides L₂⁻(n) ≠ 0 at every odd composite n ≤ X by the criterion (Lemma 2.3, Theorem 2.4) from a segmented sieve, and evaluates the formula of Theorem 2.1 exactly at every n ≤ 10⁷ and at every n ≡ 1 modulo a stride above; logs and summary tables of the runs to 10⁹ and 5·10¹⁰ | Table 1, rows up to 5·10¹⁰ |
| `census/exact/` | second census program, written without reading the first: evaluates Theorem 2.1 (Fiori and Shallue's Theorem 16) exactly at every odd composite n ≤ X, with 128-bit arithmetic checked against `math/big`; its test of the 128-bit reduction and the must-fail control of that test; logs and summary tables of the runs to 10⁹ and 10¹⁰ | Table 1, rows up to 10¹⁰ |
| `census/agree/` | recounts the numbers of odd composites at which the first program's two methods were compared (4,776,170 and 6,620,927) | Section 8.1 |
| `mech/tallies/` | the program whose figures Section 8.3 quotes (local failure rates, rescue by large primes, large deviations), with its logs to 10⁹ and 10¹⁰ | Section 8.3 |
| `mech/independent/` | independent code, written without reading `mech/tallies/`, with its log to 10⁹ | Section 8.3 |

Rows of Table 1 up to 10⁷ are also recomputed by `checks.gp`; Table 2 and the crossing points of Section 8.2 are
computed by `checks.gp`.

## Commands

```bash
gp -q checks.gp < /dev/null > checks.log                       # about 2 minutes, one thread; compare without the timings:
                                                               # sed -E 's/\([0-9]+ ms\)//' checks.log

cd census/criterion && go build -o census .
./census -X 1000000000  -t 8 -full 10000000 -stride 1009 -o c1e9                     # 16 s; 4,776,170 n compared
./census -X 50000000000 -t 8 -block 1048576 -full 10000000 -stride 10007 -o c5e10    # about 19 min on 8 threads; 6,620,927 n compared

cd ../exact && go build -o census . && go test -run TestSqm1 -v .
./census -X 1000000000  -t 8 -bigcheck 100003  -small 0 -o c1e9      # 37 s
./census -X 10000000000 -t 8 -bigcheck 1000003 -small 0 -o c1e10     # 6 min 23 s

cd ../agree && go build -o agree . && ./agree > agree.log            # 9 s

cd ../../mech/tallies && go build -o mech2 . && ./mech2 -X 1000000000 -t 8 > m1e9.txt     # 49 s, 4 GB
./mech2 -X 10000000000 -t 8 -noA > m1e10noA.txt                                          # 283 s
cd ../independent && go build -o census . && ./census -N 1000000000 > census-1e9.log      # 3 min 24 s, 4.3 GB, one thread
```

The times are those of the recorded runs.

## Notes

- For this release, comments in five source files were edited to remove internal working labels, one printed label
  of `checks.gp` ("as in the first census program") was changed, and three Go modules were renamed (`census/exact`,
  `census/agree`, `mech/independent`: their `go.mod` lines now read `module exact`, `module agree`, `module
  independent`); nothing else in the programs was changed. `checks.log` is the output of the edited script
  (27 December 2026); apart from that label and the timings it is identical to the output of the script as run for
  the paper. `census/exact/sqm1_test.log` is the output of `go test -count=1 -run TestSqm1 -v .` on 27 December 2026
  (its last line names the module). The other logs and tables are the outputs of the recorded runs; `agree.log` was
  reproduced byte for byte by the renamed program.
- Comments in `census/exact/main.go` and `mech/independent/main.go` partly use the statement numbers of an earlier
  working draft, as the files say.
- The programs and scripts here, like the rest of the code in this repository, are under the Apache License 2.0
  (`LICENSE` at the root of the repository).
