# Ancillary files of "Pseudoprimes in residue classes"

The programs and logs of Section 11 ("Numerical checks") of the paper *Pseudoprimes in residue classes: the bases for
which the conjecture of Pomerance and Wagstaff holds, and a form of it for every base* (version of 2 January 2027,
`../paper.pdf`), and its Lean files (`lean/`, with its own README). Programs: Go 1.27.3 and PARI/GP 2.19.1. The logs are
the outputs the paper reports; each folder's commands regenerate them. `SHA256SUMS` lists every file.

No pseudoprime is enumerated: the programs use residue classes, Jacobi symbols, orders of a fixed base modulo integers
and primes below 2·10⁷, named integers, and existing tables.

| Folder | Section 11 item | What it is |
|---|---|---|
| `counterexamples/` | (1), (2) | `propC.gp`: Pomerance and Wagstaff's conditions at the four classes of Theorem 1.3, the check "ℓ_a(p) odd ⇒ (a/p) = 1" on the primes below 10⁶ with its control, the local model and its must-fail control; `tables.gp`: the OEIS lists A130433 and A090082 by class, with a planted-fake control; `fid/`: a separate Go recomputation of the conditions and of (iii⋆) at the formal instances, and Lemma 4.2 on seven named pseudoprimes (1,400 classes) |
| `even/` | (3), (7) | `main.go`: the checks `symbols`, `tau`, `lemma32`, `lemmaR`, `identities`, `census`, `auxprimes` of item (7) and the census of Remark 4.5 (item (3)), each with its must-fail control; `census.gp`: the separate PARI/GP recomputation of the census |
| `base2/` | (4), (5), (6) | `main.go`: the conditions against the closed form for a = 2 and m ≤ 1000, Table 6 of Pomerance and Wagstaff, the 1,801,533 odd base-2 pseudoprimes below 10¹⁵, coverage, and Step 1 of Theorem 8.1 with the Korselt control; `cover2/`: the 99 classes not covered below 10¹⁵, looked up in the list of Feitsma and Galway below 2⁶⁴ |
| `repairs/` | (4), Section 8 | the example 15 mod 36 of Step 1 of Theorem 8.1 with its control, and the 32 even pseudoprimes of Rotkiewicz and Ziemak |
| `stable/first/`, `stable/second/` | (8) | the two programs of Theorem 1.5 (Proposition 5.5's construction, the controls with M = m and without Step 5, the least killing multiples) |
| `bases/first/`, `bases/second/` | (9) | the two programs of Theorem 1.6 and Propositions 6.3, 6.6 and 6.8 (Remark 6.9's least classes); `bases/second/zsig.gp` factors four values of (aᵖ − 1)/(a − 1) |
| `elementary/first/`, `elementary/second/` | (10) | the two programs of Lemmas 7.10 to 7.12 and Remark 7.13 (the second transcribes the Lean definitions of `lean/exist/` literally) |
| `lean/` | Section 1.4 | the Lean files (its `README.md`) |

## Commands

```bash
cd counterexamples && gp -q propC.gp < /dev/null > propC.log            # PARI/GP 2.19.1
cd counterexamples && gp -q tables.gp < /dev/null > tables.log          # needs b130433.txt and b090082.txt (below)
cd counterexamples/fid && go build -o fid266 . && ./fid266 > run.log
cd even && go build -o even . && ./even all > run-all.log 2>&1          # under 1 s
cd even && gp -q census.gp < /dev/null > census-gp.log                  # 5 s
cd base2 && go mod init check266 && go build -o check266 .
./check266 -mmax 300 -table psps.txt > run-mmax300.log
./check266 -mmax 1000 -table psps.txt -unc uncovered.txt > run-mmax1000.log            # 13 s
cd base2/cover2 && go mod init cover2 && go build -o cover2 . && ./cover2 <Feitsma-Galway list> $(cat uncovered.txt) > cover2-feitsma.log
cd repairs && go build -o repairs . && ./repairs > run.log              # under 1 s
cd stable/first && go build -o x270 . && for p in selftest examples cross coarsen table census survey survey2 stress; do ./x270 -part $p > logs/$p.log; done
cd stable/second && go build -o x270 . && ./run.sh
cd bases/first && ./run.sh                                              # a few minutes, about 3 GB
cd bases/second && ./run.sh                                             # about 5 minutes, about 3 GB
cd elementary/first && go build -o rt272 . && ./rt272 > run3.log        # under 1 s (the log's first two lines are the run's header)
cd elementary/second && go mod init coverage && go build -o coverage . && ./coverage > coverage.log
```

Inputs that are not shipped (public tables):
- `psps.txt`: the odd base-2 pseudoprimes below 10¹⁵ of ntheory.org (1,801,533 lines, SHA-256
  `0ffaf6a0cf550ef3374200b038fbace686ce79965ff1a8995d3c46bfd3bf21d1`).
- the list of base-2 pseudoprimes below 2⁶⁴ of Feitsma and Galway, as plain text (118,968,378 lines).
- `b130433.txt` and `b090082.txt`: the OEIS b-files of A130433 (215 terms, SHA-256
  `06c03b3e95d18fb32ec4cbf53bf1992c88fecb6d5cbc049082d1f43facaa67a6`) and A090082 (910 terms, SHA-256
  `89068bb3d64fbcc22a686a452888965280bee53935d9b46aec51dc46e5a776cb`), https://oeis.org/A130433/b130433.txt and
  https://oeis.org/A090082/b090082.txt.

## Notes

- The comments of the programs were edited for the release: internal labels of the development (the names of its
  sessions, notes and reviews) and two machine paths were removed, and the default of the table flag of
  `base2/main.go` is `psps.txt`; line 3 of the two `base2/run-mmax*.log` files names the table as `psps.txt`, as the
  shipped program prints it, and line 2 of `elementary/first/run3.log` no longer names the build folder. Apart from
  that flag default and the run scripts (next item), no code line changed. Comments that remain may name "the working
  note" from which a program was written, or use the numbering of the paper's first version where they say so
  (`repairs/`).
- The run scripts of `stable/second/` and `bases/` write into `logs/` of the folder they are run in; the memory
  wrapper of the runs and the build-cache settings are not shipped (`H=""`).
- Section 11 of the paper describes, for each item, the controls that must fail; each log records them.
