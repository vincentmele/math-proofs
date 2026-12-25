# math-proofs

Papers by Vincent Mele and the Lean formalisations of their results. The formal proofs were checked on
[Prove2Me](https://prove2.me). The results whose proofs do not use the platform's proof of the generalised Riemann
hypothesis are vendored here as ordinary Lean source, together with every Prove2Me theorem and definition they rest
on, and were compiled here with stock Lean.

The papers are preprints (version of 25 December 2026) and have not been peer reviewed; each gives its Zenodo DOI
on its first page. They and their Lean formalisations were written with Anthropic's Claude models, working as research
agents under the author's direction; the author set the questions and is responsible for the content. Each paper's own
disclosure is in `papers/*/AI-DISCLOSURE.md`.

## Index

Status and visibility as read on Prove2Me by GET requests on 2026-12-25. All five missions read **Proved** and
**public**, and every item and helper theorem listed under `prove2me/` reads public. Each Lean name in a paper's
`FORMAL.md` and each row of a `prove2me/<mission>/manifest.json` gives the theorem's id; its page is
`https://prove2.me/theorems/<id>`.

| Paper | Prove2Me mission | Status on Prove2Me | Groups of its theorem items |
|---|---|---|---|
| *On a question of Alford, Granville and Pomerance* ([`papers/2026-abcarmichael/`](papers/2026-abcarmichael/): [PDF](papers/2026-abcarmichael/paper.pdf), [TeX](papers/2026-abcarmichael/tex/manuscript.tex), [statement by statement](papers/2026-abcarmichael/FORMAL.md)) | `30385f4b-8518-4280-974e-7415bbab8a7e` ([`prove2me/abcarmichael/`](prove2me/abcarmichael/)); goal [`ABCarmichael.classification`](https://prove2.me/theorems/a874f61f-34a9-57b0-8e07-b555d572779a) | all 25 items Proved, the five goals included | 25 items: 10 GRH as hypothesis, 9 unconditional, 6 with the platform's GRH proof in their closure |
| *Carmichael numbers in short intervals and in residue classes under the generalised Riemann hypothesis* ([`papers/2026-carmichael-short-intervals/`](papers/2026-carmichael-short-intervals/): [PDF](papers/2026-carmichael-short-intervals/paper.pdf), [TeX](papers/2026-carmichael-short-intervals/tex/manuscript.tex), [statement by statement](papers/2026-carmichael-short-intervals/FORMAL.md)) | `188e5290-fddd-4507-a0bb-7525e73d8c52` ([`prove2me/carmichael-short/`](prove2me/carmichael-short/)); goal [`CarmichaelShort.short_intervals`](https://prove2.me/theorems/f518d8b2-7c68-5361-b5de-5b7366035350) | 19 of 20 items Proved, both goals included; display (4.1) Open and used by nothing | 20 items (2 of them items of the first mission): 6 GRH as hypothesis, 9 unconditional, 4 with the platform's GRH proof in their closure, 1 Open |
| *Carmichael numbers of order three and Agrawal's conjecture at $r=7$, under the generalised Riemann hypothesis and a smoothness hypothesis* ([`papers/2026-order-three/`](papers/2026-order-three/): [PDF](papers/2026-order-three/paper.pdf), [TeX](papers/2026-order-three/tex/manuscript.tex), [statement by statement](papers/2026-order-three/FORMAL.md)) | `53570d0b-622a-49b4-a8ea-d0f88e5e207d` ([`prove2me/higher-carmichael/`](prove2me/higher-carmichael/)); goal [`HigherCarmichael.agrawal_seven_count`](https://prove2.me/theorems/d2afebd1-f260-5b81-a289-77056f12df7d) | all 20 items Proved, the four goals included, through 19 helper theorems | 20 items: 10 GRH as hypothesis, 10 unconditional, none with the platform's GRH proof in its closure |
| *Variants of Williams numbers: order two, rigid Carmichael numbers and Frobenius congruences with Jacobi symbol $-1$* ([`papers/2026-williams-variants/`](papers/2026-williams-variants/): [PDF](papers/2026-williams-variants/paper.pdf), [TeX](papers/2026-williams-variants/tex/manuscript.tex), [statement by statement](papers/2026-williams-variants/FORMAL.md), [`ancillary/`](papers/2026-williams-variants/ancillary/)) | `13d3352c-b187-4882-a406-11cb86e9a00d` ([`prove2me/williams-variants/`](prove2me/williams-variants/)); goal [`WilliamsVariants.order_two_classification`](https://prove2.me/theorems/9d00d467-18c8-5b47-b587-f7a6684420bd) | all 20 items Proved, the four goals included, with all 26 of its helper theorems | 20 items: 13 unconditional, 7 with the platform's GRH proof in their closure; of the 26 helpers, 9 unconditional, 17 with the GRH proof ([`lean/WILLIAMS-VARIANTS-BUILD.md`](lean/WILLIAMS-VARIANTS-BUILD.md)) |
| *$(a,b)$-Carmichael numbers with a prescribed number of prime factors, under the generalised Riemann hypothesis* ([`papers/2026-prescribed-omega/`](papers/2026-prescribed-omega/): [PDF](papers/2026-prescribed-omega/paper.pdf), [TeX](papers/2026-prescribed-omega/tex/manuscript.tex), [statement by statement](papers/2026-prescribed-omega/FORMAL.md)) | `b6c50f1a-86a4-429c-8c5c-cc563437ce8e` ([`prove2me/abcarmichael-omega/`](prove2me/abcarmichael-omega/)); goal [`ABCarmichaelOmega.scale_count`](https://prove2.me/theorems/fded2fad-28aa-5d6d-a255-63b28fcdcb66) | 18 of 20 items Proved, the five goals included, with all 42 of its helper theorems; the two items quoting Alford, Grantham, Hayman and Shallue Open | 20 items: 12 GRH as hypothesis, 3 unconditional, 3 with the platform's GRH proof in their closure (`count_rad`, `conj2b_in_range`, `larsen_wright_theorem_1`), 2 Open; of the 42 helpers, 38 unconditional, 4 GRH as hypothesis ([`lean/ABCARMICHAEL-OMEGA-BUILD.md`](lean/ABCARMICHAEL-OMEGA-BUILD.md)) |

The groups:

- **GRH as hypothesis.** The published statement assumes GRH: `ABCarmichael.GRHStatement`, or the platform's
  equivalent `NearCubicPrimality.DirichletGRH`. No proof in its closure uses the platform's proof of GRH.
- **Unconditional.** The statement assumes no GRH, and no proof in its closure uses the platform's proof of GRH.
- **Platform GRH proof.** The closure of every accepted proof contains
  `OAI.NumberTheory.GRH.generalized_riemann_hypothesis`, the platform's formal proof of GRH. That development has
  about 3.86 million lines and is **not** included here, and it has not been refereed. These items get the Prove2Me
  shortcut only: the accepted files under `prove2me/`, with ids. In the first paper all six pass through
  `ACarmichael.supply_every_alpha`, which uses Hughes's Theorem 3 (`HughesCSP.Paper.thm3_cramer`). In the second,
  Lemma 1.6 (`supply_lichtman`), Theorem 1.1 (`short_intervals`, which uses Lemma 1.6) and Corollary 1.3
  (`least_in_class_lichtman`) pass through the first paper's display (6.2), `ABCarmichael.lichtman_theorem_1_1`,
  whose platform proof also uses Hughes's Theorem 3. No item of the order-three mission is in this group. Of the
  Williams-variants mission, seven items are. Five (`carmichael_qtwo_count`, `rigid_free_pool_assembly`,
  `rigid_consequences` and the goals `rigid_order_two_count` and `frobenius_inert_count`) are, through Shunia's
  public theorems (`ShuniaWilliams.assembly_inputs_in`, then `ShuniaWilliams.prime_in_progression_uniform`); the
  other two (`williams_root_class_23_count` and `williams_not_order_two_count`) are through the helper
  `p211w_root_assembly`, then `p211w_root_inputs` and `p211w_top_head`, whose proof imports
  `ShuniaWilliams.prime_in_progression_uniform`. So are 17 of its 26 helpers: those three, and 14 through the
  definition bundles `ShuniaWilliams_G2b5_*`, which import `ShuniaWilliams.smooth_predecessor_in`: `p211w_case_one`,
  `p211w_case_two`, `p211w_root`, `p211w_top_i1`, `p211w_top_i2` and `p211w_top_j1` to `p211w_top_j9`. These count
  theorems carry no GRH hypothesis because they import public platform theorems that rest on the platform's proof
  of GRH; the paper states its counts as implications from named hypotheses. Of the
  ABCarmichaelOmega mission, three items are: the goal `count_rad` and the milestone `conj2b_in_range`, through the
  first paper's `ABCarmichael.published_supply` (and so `ACarmichael.supply_every_alpha`), and the cited
  `larsen_wright_theorem_1`, whose one accepted proof imports the GRH theorem itself. None of its 42 helpers is.
- **Open.** No accepted proof on Prove2Me.

The first two groups are the **self-standing** set: 19 items of the first paper, 14 of the second, all 20 of the
order-three mission, 22 of the Williams-variants mission (13 items and 9 helper theorems) and 57 of the
ABCarmichaelOmega mission (15 items and 42 helper theorems), **132 in all** (`ABCarmichael.grh_prime_sum` belongs to
the first two missions). The helpers of these two missions are listed as items so that each is compiled and checked
even when no self-standing item imports it (five Williams-variants helpers are imported by no self-standing item,
and two ABCarmichaelOmega helpers, `p217c_upper_exponent` and `p217c_omega_upper`, are imported only by
`conj2b_in_range`, which is not built). Every goal of the order-three
mission assumes GRH (`ABCarmichael.GRHStatement`) and a smoothness hypothesis that nobody can prove, so a goal there
is a proved implication. The groups were computed by two least-fixpoint derivations over every accepted Prove2Me
proof: one with all of them, one with the GRH theorem forbidden (`tools/export_closure.py` and `tools/classify.py`;
results in `tools/results/classification.json`). One theorem of another mission that the first paper cites,
`ACarmichael.count_one_minus_o1`, contains the platform's GRH proof.

## Layout

```
papers/<paper>/        tex/manuscript.tex, paper.pdf (both unedited copies; see SOURCE-COMMIT), AI-DISCLOSURE.md
                       (the paper's own disclosure section, verbatim), FORMAL.md (statement -> Lean name -> path);
                       papers/2026-williams-variants/ancillary/: the PARI/GP script of the paper's numerical checks
lean/                  Lake project: Lean v4.33.1, Mathlib 0df444a, autoImplicit off
  MathProofs/<Ns>/     one module per self-standing item: imports its vendored statement module
  Statements/          Mathlib-only statements of every mission item (definitions inlined, bodies `sorry`)
  Check.lean           imports every self-standing item and runs `#print axioms` on it
  CHECK-OUTPUT.txt     the `#print axioms` output of Check.lean from the last build
  WILLIAMS-VARIANTS-BUILD.md  each item and helper of the Williams-variants mission: built or not, and why
  ABCARMICHAEL-OMEGA-BUILD.md each item and helper of the ABCarmichaelOmega mission: built or not, and why
  vendor/              the generated Prove2Me closure of the self-standing items (see below)
prove2me/<mission>/    submitted/ (accepted solution files, byte for byte), statements/, definitions/,
                       manifest.json (ids, verdicts, dates, authors, group), README.md
tools/                 exporter, generator, checks, classification, layout, copy_paper.sh, verify_prove2me.py
  inputs/              the mission items and the roots of the export
  results/             derivations, classification, structure and licence checks, GET re-reads
```

## The vendored closure (`lean/vendor/`)

The 132 self-standing items rest on **312 Prove2Me theorems and 67 definition bundles**: 692 Lean modules,
118,474 lines (solutions 98,245; definition bundles 13,167; statement modules 7,044). Per mission, the items alone
need: the first paper 142 theorems and 47 bundles (332 modules, 73,995 lines); the second 88 theorems and 54 bundles
(231 modules, 41,205 lines); the order-three mission 69 theorems and 23 bundles (162 modules, 29,186 lines), among
them its 19 helper theorems `HigherCarmichael.p210*`; the Williams-variants mission 25 theorems and 6 bundles
(57 modules, 10,059 lines); the ABCarmichaelOmega mission 158 theorems and 24 bundles
(341 modules, 66,687 lines). Each theorem of the closure takes one accepted proof, chosen by a well-founded
derivation: a theorem's proof may use only theorems derived before it. The derivation is in
`tools/results/derivation_release.json`, and every vendored item's ids and authors are in
`lean/vendor/provenance.json` and `NOTICE`.

For each theorem `X`, `tools/generate_lake.py` writes two modules:

- `vendor/Theorems/Thm_X.lean` is the platform's own module for `X`: the published preamble and `formal_statement`,
  byte for byte, with two import lines added and the single `sorry` replaced by `p2m_close @P2MRelease.sol_X`. The
  tactic `p2m_close` (`vendor/P2MRelease/Close.lean`, meta code) reverts the hypotheses and closes the goal with
  `exact`.
- `vendor/Proofs/Sol_X.lean` is the accepted solution with mechanical edits only: `theorem solution` is renamed
  `P2MRelease.sol_X` (two solutions also declare a helper `theorem solution` inside a namespace of their own; only
  the root one is renamed); every other top-level named declaration (`alias` included) is made `private`; and where a
  solution names `solution` again later, a `#print axioms solution` is pointed at the new name and an
  `export <namespace> (solution)` line is turned into a comment.

Definition bundles are copied verbatim, except for one documented change (the author's decision of 2026-12-23).
Two pairs of vendored modules declared the same public name, and Lean refuses to import two modules that do. In both
pairs the two declarations have the same statement:

1. `Definitions.Def_SWPort_000` inlines its own copy of the platform theorem
   `AnalyticOn.norm_le_of_norm_le_on_sphere`, which `Theorems.Thm_AnalyticOn_norm_le_of_norm_le_on_sphere` also
   declares.
2. `Definitions.Def_TGRZ_TG17b_Zeta3` and `Definitions.Def_V2T8_S1Lemma` both declare
   `TernaryGoldbach.MinorArcs.{zeta_three_halves_eq, zeta_three_halves_nonneg, rpow_three_halves}`. The bundle
   `V2T33_TIIDefs2` imports both, so this pair may already clash on Prove2Me itself.

`tools/generate_lake.py` renames the bundle's copy with a `_vendored_<module>` suffix, together with every reference
to it in a module that sees that bundle. That is 4 names and 11 occurrences, in the bundles `SWPort_000`,
`SWPort_001` and `TGRZ_TG17b_Zeta3`. `lean/vendor/CHANGES-FROM-PROVE2ME.md` lists every change. No published
statement and no accepted solution is touched by these renames.

## What "verified by Prove2Me" means here

Prove2Me compiles each submitted solution against the published statement, with the theorems it imports given as
statements. A theorem reads **Proved** once it has an accepted proof whose imported theorems are all Proved. The
platform runs Lean v4.33.1 with Mathlib `0df444a`. This repository takes those verdicts as its evidence; the local
build below repeats the compile of the self-standing part with stock Lean.

- `tools/verify_prove2me.py` re-reads the verdicts by GET requests. On 2026-12-25 all 251 items and helpers listed in
  the five `manifest.json` files read as recorded, every one public
  (`tools/results/verify_prove2me_2026-12-25.json`). On 2026-12-23 the 100 files in the `submitted/` directories of
  the first two missions were also compared with the accepted solutions on the platform, and all were
  byte-identical (`tools/results/verify_prove2me_2026-12-23.json`).
- All 245 files in the five `submitted/` directories are byte-identical to the solution texts of the export by GET
  from which `lean/vendor/` was generated (`tools/check_release.py`).

## What is built

**Everything under `lean/` was compiled** on 2026-12-25 from an empty build directory, with stock Lean v4.33.1
(`leanprover/lean4:v4.33.1`, Release build, commit `819816b2`), Mathlib `0df444a` and `autoImplicit` off, as on
Prove2Me. Mathlib came prebuilt from a workspace pinned to the same commit; nothing in it was rebuilt.

| Command | Modules compiled | Result | Wall time | Peak memory |
|---|---|---|---|---|
| `lake build Check Statements` | 692 vendored, 132 item modules, `Check`, the five `Statements/*.lean` files | 0 errors | 23 min 38 s (held to 6 cores with `taskset`) | 21.1 GB `memory.peak` of the build's cgroup, page cache included |

- **Axioms.** `Check.lean` runs `#print axioms` on each of the 132 self-standing items. Every one depends on `propext`, `Classical.choice` and `Quot.sound` only: no `sorryAx` and no other axiom (19 of the first paper, 14 of the second, 20 of the order-three mission, 22 of the Williams-variants mission, 57 of the ABCarmichaelOmega mission). The output is in
  `lean/CHECK-OUTPUT.txt`, with the count per mission.
- **Warnings.** The build gives linter warnings (unused variables and tactics, deprecations) and the 156
  "declaration uses `sorry`" warnings of the five `lean/Statements/*.lean` files (25, 20, 20, 29 and 62), which state the
  mission items and prove nothing. No vendored module uses `sorry`.
- **Slowest modules.** The definition bundles `V2T5b_SmallFsq` (819 s) and `V2T5b2_SmallFsq` (775 s), then `Proofs.Sol_ABCarmichaelOmega_p212e_final` and `Proofs.Sol_ABCarmichaelOmega_p217a_final` (299 s each).
- No vendored proof needed a change to compile. Some accepted proofs raise `maxHeartbeats`, as published.

Four generator fixes were needed, each a mechanical edit described above:
- the renames of the two duplicate-name pairs;
- `private` on the `alias` declarations of solutions (three aliases were each declared by two or three solutions);
- the `solution` references after the renamed theorem;
- only the root `theorem solution` renamed when a solution also declares a namespaced one.

The structural checks (`tools/results/structure_check.json`, `tools/results/release_check.json`) also pass:

| Check | Result |
|---|---|
| every import resolves (to a vendored module, Lean core, or a package pinned by Mathlib `0df444a`) | pass: 0 unresolved |
| import graph acyclic | pass |
| each `Thm_X` module equals the published preamble + statement byte for byte (after undoing the two documented edits) | pass: 312 of 312 |
| no `sorry`, `admit`, `native_decide`, `axiom`, `implemented_by` or `extern` outside comments | pass: 0 hits |
| no public name (`alias` included) declared by two modules | pass: 0 |

The compile checks what the structural checks could not:
- each solution's type matches the published statement (the `exact` in `p2m_close`);
- the global `@[simp]` attributes, instances and syntax commands that a solution passes on to the modules importing
  it break nothing (they are counted per module in `provenance.json`, under `edits`);
- there are no clashes between unnamed instances.

## Building

Lean is installed with [elan](https://github.com/leanprover/elan); `lean/lean-toolchain` selects v4.33.1.

```bash
cd lean
lake exe cache get              # Mathlib 0df444a: download its build cache
lake build Check Statements     # every self-standing item with `#print axioms`, and the statements (about 24 minutes on 6 cores)
```

This is the command of the build above. One item and its vendored closure can be built alone, e.g.
`lake build MathProofs.ABCarmichael.forced_conditions`; the statements alone with `lake build Statements`.

## Licences and attribution

- The Lean code is under the Apache License 2.0 (`LICENSE`).
- The papers (`papers/*/tex/`, `papers/*/paper.pdf`) are under CC BY 4.0 (`LICENSES/CC-BY-4.0.txt`).
- The vendored Prove2Me content is attributed in `NOTICE`, which lists every vendored item with its name, its
  Prove2Me id, its author's username and a link.
- Prove2Me's terms put public contributions under Apache-2.0 from 2026-09-24 15:55 UTC. The platform records no
  "made public" date, so an item is flagged when its statement, its chosen proof or its bundle is dated before that
  time. In the vendored closure that is **69 items: 42 theorems and 27 definition bundles**, marked
  `[pre-2026-09-24]` in `NOTICE` (list: `tools/results/licence_flags.json`).
  - They are published here with attribution. **Their licence status is not confirmed**, and their authors may ask
    for them to be removed or relicensed.
  - In every flagged theorem the statement itself predates the cut-off, so another choice of proof cannot remove
    the flag.
  - The closures of 85 of the 132 self-standing items hold no flagged item: 39 of the ABCarmichaelOmega mission
    (`binomial_mode`, `mean_of_product` and its helpers other than `p212d_main_term`, `p212e_engine`,
    `p217b_exists`, `p217d_carmichael_family` and `p217e_far`); the 22 of the Williams-variants mission; of the first paper `forced_conditions`,
    `factor_necessary`, `equidistribution`, `divisor_bound`, `phi_reciprocal_mean` and `h_weight_lemma`; of the
    second `korselt_lemma`, `carmichael_iff_one_one`, `supplyOne_to_supply`, `borel_caratheodory_deriv`,
    `weight_lemma`, `local_limit`, `exact_moment` and `tuples_prescribed_product`; of the order-three mission its 10
    unconditional items (each of the 10 that assume GRH has in its closure the same 26 flagged items as
    `ABCarmichael.grh_prime_sum`).

## Regenerating

The export reads Prove2Me by GET requests only (`tools/p2m_get.py`; token from `PROVE2ME_TOKEN` or the file named
by `PROVE2ME_CREDENTIALS`, never printed or refreshed). `P2M_WORKSPACE` (required) names a Lake workspace pinned to
Mathlib `0df444a` with its packages resolved; the structural checks look up external modules there and the layout
copies its `lake-manifest.json`. `EXPORT` and `VENDOR` are scratch directories.

```bash
cd tools
python3 -I export_closure.py inputs/roots_release.json EXPORT --forbid OAI.NumberTheory.GRH.generalized_riemann_hypothesis \
    --drop-ungrounded-roots --licence-cut 2026-09-24T15:55:00 --derivation-name derivation_release.json
python3 -I export_closure.py inputs/roots_release.json EXPORT --derivation-name derivation_full.json
python3 -I classify.py EXPORT inputs/roots_by_paper.json classification.json
python3 -I generate_lake.py EXPORT VENDOR --derivation derivation_release.json --vendor-only
python3 -I check_structure.py EXPORT VENDOR --derivation derivation_release.json
python3 -I licence_check.py EXPORT VENDOR --derivation derivation_release.json
python3 -I release_layout.py EXPORT VENDOR classification.json inputs/mission_items.json ..
    # a mission entry with "layout": "lean-only" (the order-three, Williams-variants and ABCarmichaelOmega missions) gets its Lean
    # files only; its prove2me/<slug>/ and papers/<dir>/ are left as they are; its "helpers" are laid out as items
    # a mission entry with "formal_table" (the second paper) gets its FORMAL.md in the order of the paper's own table
python3 -I check_release.py .. VENDOR/structure_check.json EXPORT VENDOR/licence_flags.json
python3 -I verify_prove2me.py [--solutions] [--credentials FILE] [--out FILE]
./copy_paper.sh <slug> <source-repo> <paper-dir> <package-commit>   # re-copy a paper, checking its hashes
```

The platform changes over time, so a later export may choose other proofs.
