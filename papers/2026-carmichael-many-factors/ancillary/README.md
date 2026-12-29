# Ancillary files of *Carmichael numbers with (log x)^ν prime factors: lower bounds under the generalised Riemann hypothesis, and an unconditional upper bound*

The script of checks, its output, and the two counting programs of Section 11 of the paper (version of 26 December
2026), with their logs. Tools: PARI/GP 2.19.1 and Go 1.27.3. Each Go folder is a module of its own and builds with
`go build` inside the folder.

**Run the programs in a scratch copy of this folder.** The commands below redirect standard output to the names of
the shipped logs; run inside this folder, they would overwrite the files that the paper quotes.

```bash
cp -r ancillary /path/to/scratch/ancillary && cd /path/to/scratch/ancillary    # then run the commands below there
```

## Contents

| Path | What it is | Paper |
|---|---|---|
| `checks.gp` | the PARI/GP script: every number of the paper that can be recomputed (the constants of Lemma 3.1 and the 243 test instances of Remark 3.2; the constants of Proposition 4.1 and Lemmas 2.7, 6.3, 6.4; the exponent algebra; the census recount for Y ∈ {2^16, 2^20, 2^24}; the derived columns of Table 1), each group with controls that must fail | Remark 3.2, Section 11 |
| `checks.log` | its output: 61 pass, 0 fail; 24 of 24 controls fail as required | |
| `census-divisors/` | the first counting program of Section 11: it enumerates the divisors d of L_y up to Y and tests d + 1 by deterministic Miller–Rabin below 2^64, re-checking a sample with `math/big`; `-mode brute` recounts N by sieving all primes p ≤ Y, and `-corrupt` is its control; logs `run1.log`, `run2.log`, `brute.log` | Table 1 |
| `census-sieve/` | the second counting program, written independently of the first: a segmented sieve over all n ≤ Y (n divides L_y exactly when its powersmooth part is n), primality of n + 1 by a sieve of Eratosthenes; `-smooth` is its control; logs `small.log`, `mid.log`, `big.log`, `ctl-smooth.log`; `compare.sh` compares the two programs' logs row by row (`compare.log`: 25 rows agree, 0 differ; two rows, 2^24 and 2^28 with B = 3, are in no log of the first program) | Table 1 |

Which program gives which row of Table 1: the rows Y = 2^20 come from both programs (B = 3 from the second only, and
from `brute.log` for N); Y = 2^28 from both (B = 3 from the second only); Y = 2^32 from both; Y = 2^36 from the first
only (`run1.log` for B = 1.5, 2, `run2.log`). `checks.gp` recomputes the rows Y ∈ {2^16, 2^20, 2^24} and the derived
columns of all rows.

## Commands

```bash
gp -q checks.gp < /dev/null > checks.log      # about 80 s, one thread; the output has no timings

cd census-divisors && go build -o census .
./census -threads 8 -bits 16,20,24,28,32,36 -B 1.5,2,2.5,3 > run1.log   # see the header of run1.log
./census -threads 8 -bits 32,36 -B 1.5,2,2.5 > run2.log                  # about 1 min 40 s wall, 8 threads
./census -mode brute -bits 12,16,20,22 -B 1.5,2,2.5,3                    # first part of brute.log
./census -mode brute -bits 16,20 -B 2,3 -corrupt                         # control part of brute.log

cd ../census-sieve && go build -o census2 .
./census2 -bits 12,16,20,22 -B 1.5,2,2.5,3 -threads 8 > small.log       # about 1 s
./census2 -bits 24,28 -B 1.5,2,2.5,3 -threads 8 > mid.log               # about 18 s
./census2 -bits 32 -B 1.5,2,2.5 -threads 8 > big.log                    # about 4 min wall
./census2 -smooth -bits 16,20,28 -B 1.5,2,3 -threads 8 > ctl-smooth.log # control
sh compare.sh > compare.log
```

The times are those of the recorded runs.

## Notes

- For this release, internal working labels were removed from comments (`checks.gp`, the two `main.go`, `compare.sh`)
  and from the labels that `compare.sh` prints, the header lines of `run1.log` and `run2.log` were rewritten (they named
  an internal wrapper and a commit; the rows are unchanged), and the second program's Go module was renamed `sieve`.
  Nothing else in the programs was changed. `checks.log` is the output of the edited script (27 December 2026); apart
  from the timings it is identical to the output of the script as run for the paper. `compare.log` is the output of
  the edited `compare.sh` over the shipped logs. The other logs are the outputs of the recorded runs.
- `run1.log` was made with the first program before its last change, which re-checked every prime above 2^32 with
  `math/big`; the `main.go` shipped here checks a sample, as `run2.log` did.
- Re-run on 27 December 2026 for this release: `small.log` of the second program is reproduced byte for byte, and the
  first part of `brute.log` row for row.
- The programs and scripts here, like the rest of the code in this repository, are under the Apache License 2.0
  (`LICENSE` at the root of the repository).
