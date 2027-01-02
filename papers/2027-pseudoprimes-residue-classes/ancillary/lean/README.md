# The Lean files of "Pseudoprimes in residue classes"

This folder holds the Lean 4 formalisation of the paper *Pseudoprimes in residue classes: the bases for which the
conjecture of Pomerance and Wagstaff holds, and a form of it for every base* (version of 2 January 2027,
`../../paper.pdf`). Section 1.4 of the paper ("What is proved, and what is not") and Remarks 3.1 and 10.2 say what is
formalised and on which inputs; this file says where each part is and how to build it.

It is a Lake package of its own, with the versions of the repository's `lean/` project: Lean v4.33.1
(`lean-toolchain`) and Mathlib `0df444a` (`lake-manifest.json`), the versions of the Prove2Me platform.

## Build

From this folder:

```bash
lake exe cache get      # Mathlib 0df444a: download its build cache
lake build              # the paper's files, the platform theorems they use, and the checks with `#print axioms`
bash check.sh           # the checks that are not Lake targets (below)
```

`lake build` compiles the modules of the repository's `lean/vendor/` that the paper's files import (the library
`Vendor242` of `lakefile.lean` takes them from `../../../../lean/vendor`, the same files, without a copy; the repository
builds them itself in `lean/`, but this package compiles them again in its own `.lake/`), the vendored closure of the
platform theorem on Frobenius elements (`every-base/vendor-cheb/`), and the paper's files. The build of this folder on 2 January 2027
(`BUILD-SUMMARY.txt`), in a clone of the public repository with this folder added: `lake build` ended with "Build
completed successfully" after compiling 1,206 modules of this package (1,101 of `lean/vendor/`, the 40 of
`every-base/vendor-cheb/`, that is its 41 files less `Def_P2M_Util`, and 65 of the paper's files: the 63 modules of this
folder and the two definition files; Mathlib came from its build cache), and `bash check.sh` printed "ALL LEAN CHECKS
PASSED" (`CHECK.log`). Stock Lean v4.33.1, 6 cores, a memory cap of 12 GB (peak 10 GB); a full build of the paper's
65 modules took 253 s, and after the last edits of comments Lake rebuilt 51 of them in 142 s; `check.sh` took 143 s.

Every theorem of the paper's files that `#print axioms` is run on depends on `propext`, `Classical.choice` and
`Quot.sound` only, or on fewer: `AXIOMS.txt` lists the 145 lines of the build and the 55 of `check.sh`; the one other
line is a control that must show `sorryAx` (`Check5a_control_sorry`, on the statement stub of the platform theorem).

## What is where

| Folder or file | What it formalises | Imports |
|---|---|---|
| `PWStatement.lean`, `PWDisproof.lean` | Theorem 1.3 (the four classes, `PW.propC_*`, `PW.refutes`, `PW.no_*`), Theorem 1.4(a) and Lemma 4.2 (`PW.lemmaN`), and `PW.headline`: the three forms of the conjecture are false. `PWStatement.lean` is the statement file; `PWDisproof.lean` repeats it (its first 167 lines) and proves it | Mathlib only |
| `PWStableStatement.lean`, `PWStable.lean` | Theorem 1.5 (`PW.theoremA`, `PW.theoremA_odd`); the statement file is the first 116 lines of the proof file | Mathlib only |
| `PWBasesStatement.lean`, `PWBases.lean` | Theorem 1.6 (`PW.theorem2`), Theorem 1.1(b) (`PW.printedFails`, `PW.printedFailsBothForms`), Lemma 6.4 (`PW.exists_prime_ell_eq`); the statement file is the first 187 lines of the proof file | Mathlib only |
| `exist/` | the earlier formal files of Section 1.4 (4) and Remark 10.2, built in four stages on the formal theorems of the paper on Larsen's method (`lean/vendor/`): Lemma 7.10 without the last clause of (a), the first sentence of Lemma 7.11 and Lemma 7.12 with F replaced by a bound on its elements (`PW2a.lemmaZPlus`, `PW2a.lemmaC`, `PW2a.lemma79Prime`), Proposition 7.4 for every modulus (`PW.prop74`), Lemma 7.8 (`PW.lemma78`), Proposition 10.1 (`PW3.prop101`), and the existence results for the bases that Lemma 7.12 reaches, among them `PW3.corollary_base2` and `PW4.evenBase2Count` (Corollary 1.9 for the base 2 and its last clause). Each `*Statement.lean` file is repeated byte for byte in its proof file, after the proof file's imports. `PWExist2a.lean`, `PWExist3.lean` and `PWExist4.lean` are assembled from `PWExist2aParts/`, `PWExist3Parts/` and the other files by `tools/PWExist*-assemble.sh` | Mathlib, `lean/vendor/` |
| `build/` | six modules that the chain compiles under the names of committed files, with the definitions that an earlier module of the chain already declares removed: `PWExistR1` made by `exist/tools/PWExist2a-derive-stage1.sh` from `exist/PWExistR1.lean` (the module that the original `exist/PWExist2a.lean` imports beside `PWExistOdd`), and five made by `exist/tools/derive.py` from `exist/PWExist2bProp74.lean`, `exist/PWExist2b78.lean`, `exist/PWExist2a.lean`, `PWBases.lean` and `PWStable.lean` (`check.sh` re-derives them and compares) | as their originals |
| `every-base/` | the existence results for every base (Section 1.4 (4)): the route through the platform theorem on Frobenius elements (`PWChebDegree.lean` to `PWChebMain.lean`: `power_residue_primes`, the weaker form of Lemma 7.9 stated after its proof), Lemma 7.7 and the auxiliary primes of Theorems 8.2 and 9.1 (`PWRes*.lean`, `PWAux*.lean`, `PWOdd.lean`, `PWSign.lean`, `PWC7*.lean`, `PWT7.lean`, `PWT11.lean`, `PWEven*.lean`, `PWAll.lean`, `PWNec.lean`), and the twelve theorems `Head_<name>.lean` that prove twelve of the sixteen statements of `statements/` | Mathlib, `lean/vendor/`, `vendor-cheb/`, the two definition files |
| `every-base/statements/` | the sixteen formal statements of Remark 10.2 (`Theorems/`, with `sorry` in place of the proof; the four others are proved in `PWChebDegree.lean` to `PWChebMain.lean`), their two files of definitions (`Definitions/Def_PomeranceWagstaff.lean`, the definitions of the platform's public mission `PomeranceWagstaff`, and `Definitions/Def_PomeranceWagstaffBases.lean`), and the statements of the two platform theorems that they use (`stubs/`) | Mathlib |
| `every-base/checks/` | `#print axioms` of every headline (`Axioms5cd.lean`), the type check of the platform theorem's statement against its stub (`Check5a.lean`) and of the four theorems of the route against the statements (`Check5b.lean`), the positive controls and the falsity controls (`Control5b.lean`, `Control5cd.lean`, `Control5cd_falsity.lean`), and five must-fail controls (`*MUSTFAIL*.lean`, `MustFail_*.lean`) | as their targets |
| `every-base/vendor-cheb/` | the platform theorem `NumberField.exists_prime_isArithFrobAt_of_isGalois` and the 13 platform theorems and 13 definition modules on which it rests, as accepted by the platform (`Definitions/`, `Proofs/`: byte for byte; `Theorems/`: generated statement modules, see below). They were written by other accounts of the platform; `NOTICE` at the top of the repository names each file, its platform id, its author and its dates | Mathlib |
| `tools/` of `exist/` and `every-base/` | `derive.py` and `PWExist2a-derive-stage1.sh` (the modules of `build/`), the assembly scripts of `exist/`, `gen-heads.py` (the `Head_<name>.lean` files: each is the statement file of `statements/Theorems/` with extra imports and the proof in place of `sorry`), `gen-thm-5a.py` (the generated modules of `vendor-cheb/Theorems/`) | — |

`vendor-cheb/Theorems/` is generated, not copied: each module declares the platform theorem under its platform name,
with the type and the proof term of the accepted solution in `vendor-cheb/Proofs/`. The one module of that
closure that `lean/vendor/` also has, `Definitions.Def_P2M_Util` (the platform's utility file), is taken from
`lean/vendor/`: the two sources differ only in the nine-line attribution header of the `lean/vendor/` copy.

## What `check.sh` checks

1. `PWStable.lean`, `PWBases.lean`, `exist/PWExistR1.lean`, `exist/PWExist2a.lean`, `exist/PWExist2bProp74.lean` and
   `exist/PWExist2b78.lean`, which the build replaces by the derived modules of `build/`, compile on their own (the
   original `exist/PWExist2a.lean` with the derived `PWExistR1`, as in its first compile).
2. The five must-fail controls are rejected by Lean.
3. The sixteen statement files compile (with `sorry`).
4. Each proof file repeats its statement file byte for byte (for `every-base/`, each `Head_<name>.lean` repeats the
   statement of `statements/Theorems/` from its `namespace` on, with the proof in place of `sorry`, and
   `PWChebDegree.lean` to `PWChebMain.lean` repeat the statements of the route).
5. `build/` is what `exist/tools/derive.py` and `exist/tools/PWExist2a-derive-stage1.sh` make from the files of this folder.

## Inputs, and what is not checked here

The formal proofs of `exist/` and `every-base/` rest on formal theorems accepted by the Prove2Me platform and not
refereed: those of the mission of the paper on Larsen's method (`lean/vendor/`, namespace `LarsenShiftedCarmichael`,
and the platform theorems they rest on; `NOTICE`), and, for the auxiliary primes, the vendored platform theorem on
Frobenius elements and its closure (`every-base/vendor-cheb/`). None of them is a form of the Riemann hypothesis. The proofs are checked by Lean's kernel;
they have not been reviewed otherwise (the paper's disclosure describes the reviews of the formal statements).

## Comments

The comments and docstrings cite the paper's statements by their numbers in this version. In places they also cite,
by their subject, the working notes from which the formal files were written, which are not public: "the first notes"
(Theorem 1.3 and the disproof, `PWStatement.lean` and `PWDisproof.lean`), "the notes on the stable form" (their Theorem
A is Theorem 1.5), "the notes on the bases" (their Theorem 2 is Theorem 1.6) and "the notes on existence" (the existence
results; their Lemma Z+, Lemma C and Lemma 7.9' are Lemmas 7.10, 7.11 and 7.12 of the paper). "The review of" such notes
and "the fidelity review" are the reviews of the notes and of the formal statements that the paper's disclosure
describes; "the Prove2Me mission" in `every-base/` is the platform's mission `PomeranceWagstaffBases`, whose statements
are those of `every-base/statements/`; "stage 1" to "stage 5" are the steps of the existence chain (`exist/` holds
stages 1 to 4, `every-base/` stage 5). For the release, the names of the development's sessions, notes and reviews,
references to files of the research repository and to the manuscript were replaced in this way, in comments only: the
files are otherwise as compiled for the paper (`vendor-cheb/` is not edited at all).
