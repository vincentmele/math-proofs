# The mission on Larsen's method in the local build

Prove2Me mission `b288e535-cea8-409d-83de-eaedfe5dfb53` (private when read), namespace `LarsenShiftedCarmichael`, of
the paper *Larsen's method for $(\pm1,b)$-Carmichael numbers, Carmichael numbers in every compatible progression, and
the exponent $1/108$*. Its first statements are the paper's first-version forms (version of 26 December 2026), whose
numbering the released version keeps. On 2026-12-30 two extensions added the statements for every odd $b$ and every
integer $b$ (square multipliers, Lemma 9.5 for $p+1$) and for Lucas–Carmichael numbers in every LC compatible
progression; on 2026-12-31 a third added the $(a,b)$-analogues for $a=\pm1$ and every odd $b$, with further statements
for $p+1$ (Remark 9.14, Erdős's construction, the $\liminf\varphi(n)/n$ corollary). It now has 5 goals
(`thm_ab_compat`, `thm_every_odd_b`, `cor_every_b`, `thm_1_7`, `thm_1_8`) and 84 milestones (89 theorem items;
`thm_1_3`, `thm_1_5`, `thm_1_6` and `thm_lc_compat`, goals before the extensions, are milestones now), 269 helper
theorems and the bundles `LarsenShiftedCarmichael`, `LarsenShiftedCarmichaelV3`, `LarsenShiftedCarmichaelSq`,
`LarsenShiftedCarmichaelLC` and `LarsenShiftedCarmichaelAB`. They were read by GET on 2026-12-31, when the mission was
Proved (84 of 84 milestones).

**Built: 358 of 358**, every theorem of the mission: 89 items, the five goals among them, and 269 helpers. All 358 are
unconditional as statements (none assumes GRH or RH); some are implications, such as the deductions from Proposition
4.1 (`SeedProperty`) and the statements that assume Hypothesis 5.3 (`HypothesisLS`). One child of the mission,
`p246x_ncsmall`, is a retired, Open statement that no accepted proof imports; it is not included.

- **How the groups were found.** `tools/export_closure.py` ran three times on the release roots with the mission
  added:
  - `derivation_release.json`: pinned to every choice of the previous release derivation (its 665 pins and its 249
    other choices), to the 7 choices of the closure checks of the first extensions and to the 30 other choices of the
    derivation before this one (`tools/inputs/pins_release_242ext2.tsv`, 951 pins, no conflict),
    with the platform's proofs of GRH and ERH, the RH- and GRH-type theorems, every theorem whose name ends in
    `seven_eighths_lt_re` and `TaoFivePrimes.mawia_reciprocal_sum_bound` forbidden;
  - `derivation_full.json`: every accepted proof allowed;
  - the classification of `tools/classify.py`, with the boundary derivation `derivation_noGRHERH.json` unchanged.

  The mission's closure is the same 638 theorems (358 of the mission, 280 outside), with the same accepted proofs, in
  all three derivations: every theorem in it has one accepted proof except `CfAnalytic`. It holds no proof of RH, GRH
  or ERH, no proof that ζ(s) or Dirichlet and Hecke L-functions do not vanish for Re s > 7/8, and not
  `TaoFivePrimes.mawia_reciprocal_sum_bound`.
- **Closure.** The vendored closure now has 970 theorems and 336 bundles. The third extension added the 32 theorems of the
  mission and the bundle `LarsenShiftedCarmichaelAB`, and no other platform theorem (the outside theorems they import
  were vendored already). Every earlier choice is unchanged (938 of 938), and every earlier file is byte-identical. The
  638 theorems and 319 bundles of the mission's closure still match the platform (`tools/verify_vendored.py`,
  2026-12-31). The extension added no flagged item (87, as before); 122 of the 358 have a flagged item in their
  closure, all five goals among them (`tools/results/licence_flags.json`, `NOTICE`).
- **Renames.** Two ports of parts of the PrimeNumberTheoremAnd project meet in this closure. The bundle
  `TPB_PrimeNumberTheoremAnd_ZetaBounds` and `HughesCSP_LeanLabBV_PNTPort_StrongPNT_ZetaBounds` both declare the lemma
  `Finset.Ioc_eq_Ico` (Lean accepts the two lemmas, but not their auxiliary matchers; they meet in the closure of
  `prop_5_5`), and four `TPB_PrimeNumberTheoremAnd_*` bundles and four `Zeta23_FromPNTPlus_*` bundles define the same
  ten constants (`B1`, `RectangleBorder`, `HIntegral`, `HolomorphicOn`, `RectangleBorderIntegrable`,
  `RectangleIntegral`, `RectangleIntegral'`, `VIntegral`, `riemannZeta0`, `ζ₀'`; they meet in `Check.lean`). The TPB
  copies are renamed with the suffix `_vendored_<module>`: 11 names, 191 occurrences, in 7 TPB bundles only
  (`lean/vendor/CHANGES-FROM-PROVE2ME.md`). No statement and no accepted solution changes. The extensions needed no
  further rename.
- **Checks.**
  - `check_structure`: 2,277 modules, every import resolved, no cycle, every statement byte-identical (970 of 970), no
    `sorry`, `native_decide` or `axiom`, every file with its attribution header. It still lists 26 duplicate public
    names in 5 pairs of modules (the same as before the extensions); none breaks the build (theorems of the same type,
    which Lean accepts, and copies inside a namespace that its textual reading takes for root names).
  - `check_release`: 445 of 445 submitted files are byte-identical.
- **Build.** Stock Lean v4.33.1, Mathlib `0df444a`, `lake build Check Statements`, incremental on the build of the
  620 earlier items, 2026-12-31: 97 new modules, then `Statements.LarsenShiftedCarmichael` and `Check`: 99 compiled in one run, 0 errors, under `tools/heavy` with a 6 GB cap; the build's cgroup
  peaked at 6.4 GB, which is its 6 GiB cap (no kill). Each of the 358 depends on `propext`, `Classical.choice` and `Quot.sound` only (`CHECK-OUTPUT.txt`, from
  `Check.lean`: 652 lines, all on the three standard axioms). Control: the same `#print axioms` on the statement-only
  versions in `Statements/LarsenShiftedCarmichael.lean` shows `sorryAx` (for `thm_ab_compat`, `residue_sq_four`,
  `ab_reduction` and `p246b_ab1_cls_plus`). `Statements/LarsenShiftedCarmichael.lean` states 357 of the 358 with Mathlib
  only; `p246g_l2_dim_one` is not stated there, because its published statement imports another theorem's module.
- The build of the first 289, before the extensions (2026-12-30): 1,318 modules in 36 min 30 s, stopped by the
  duplicate names above in 1 module; after the renames, 27 and then 30 modules and `Check`: 0 errors. The first
  extensions' 37 theorems (2026-12-30): 113 new modules, `Statements.LarsenShiftedCarmichael` and `Check` in two runs
  (30 modules in 2 min 17 s, then 81 in 4 min 4 s, on 2 cores): 0 errors.

Labels are the mission's; "pointwise step", "from Proposition 4.1", "from Theorem 1.x", "for square multipliers",
"for p + 1" and "Lucas–Carmichael analogue" name the milestones that share a number. "Release closure" is the number of
theorems in the item's closure under the release derivation; "Used by" counts the items and helpers of the mission
whose closure contains it.

| Lean name | Kind | Label | Status on Prove2Me | Group | Built here | Axioms (`CHECK-OUTPUT.txt`) | Release closure | Used by (items of the mission) |
|---|---|---|---|---|---|---|---|---|
| `LarsenShiftedCarmichael.thm_1_3` | milestone | Theorem 1.3 | Proved | unconditional | built | standard three | 397 | 1 |
| `LarsenShiftedCarmichael.thm_1_5` | milestone | Theorem 1.5 | Proved | unconditional | built | standard three | 394 | 2 |
| `LarsenShiftedCarmichael.thm_1_6` | milestone | Theorem 1.6 | Proved | unconditional | built | standard three | 398 | 0 |
| `LarsenShiftedCarmichael.cor_1_4` | milestone | Corollary 1.4 | Proved | unconditional | built | standard three | 488 | 0 |
| `LarsenShiftedCarmichael.larsen_lemma_2` | milestone | Fact F1 (Larsen's Lemma 2) | Proved | unconditional | built | standard three | 69 | 39 |
| `LarsenShiftedCarmichael.larsen_lemma_3` | milestone | Fact F2 (Larsen's Lemma 3) | Proved | unconditional | built | standard three | 30 | 47 |
| `LarsenShiftedCarmichael.larsen_lemma_4` | milestone | Fact F3 (Larsen's Lemma 4) | Proved | unconditional | built | standard three | 9 | 37 |
| `LarsenShiftedCarmichael.larsen_lemma_5` | milestone | Fact F3 (Larsen's Lemma 5) | Proved | unconditional | built | standard three | 17 | 36 |
| `LarsenShiftedCarmichael.larsen_lemma_6` | milestone | Fact F3 (Larsen's Lemma 6) | Proved | unconditional | built | standard three | 36 | 32 |
| `LarsenShiftedCarmichael.lemma_3_1_targets` | milestone | Lemma 3.1 | Proved | unconditional | built | standard three | 1 | 36 |
| `LarsenShiftedCarmichael.lemma_3_2_moduli` | milestone | Lemma 3.2 | Proved | unconditional | built | standard three | 104 | 35 |
| `LarsenShiftedCarmichael.prop_4_1_seeds` | milestone | Proposition 4.1 | Proved | unconditional | built | standard three | 392 | 9 |
| `LarsenShiftedCarmichael.lemma_5_1_residue` | milestone | Lemma 5.1 | Proved | unconditional | built | standard three | 1 | 4 |
| `LarsenShiftedCarmichael.seed_to_carmichael` | milestone | Theorem 1.3, pointwise step | Proved | unconditional | built | standard three | 1 | 4 |
| `LarsenShiftedCarmichael.thm_1_3_from_prop_4_1` | milestone | Theorem 1.3 from Proposition 4.1 | Proved | unconditional | built | standard three | 4 | 3 |
| `LarsenShiftedCarmichael.prop_5_2_table` | milestone | Proposition 5.2, Table 1 | Proved | unconditional | built | standard three | 1 | 1 |
| `LarsenShiftedCarmichael.prop_5_2_no_single_prime` | milestone | Proposition 5.2, no single prime for (1,-1) | Proved | unconditional | built | standard three | 1 | 0 |
| `LarsenShiftedCarmichael.lemma_5_4_large_sieve` | milestone | Lemma 5.4 | Proved | unconditional | built | standard three | 3 | 2 |
| `LarsenShiftedCarmichael.prop_5_5_core` | milestone | Proposition 5.5, deduction from Hypothesis 5.3 | Proved | unconditional | built | standard three | 10 | 1 |
| `LarsenShiftedCarmichael.prop_5_5_sieve_counts` | milestone | Proposition 5.5, sieve counts | Proved | unconditional | built | standard three | 133 | 1 |
| `LarsenShiftedCarmichael.prop_5_5` | milestone | Proposition 5.5 | Proved | unconditional | built | standard three | 437 | 0 |
| `LarsenShiftedCarmichael.carmichael_class_step` | milestone | Theorem 1.6 (a), pointwise step | Proved | unconditional | built | standard three | 1 | 2 |
| `LarsenShiftedCarmichael.lucas_carmichael_class_step` | milestone | Theorem 1.6 (b), pointwise step | Proved | unconditional | built | standard three | 1 | 2 |
| `LarsenShiftedCarmichael.thm_1_6_a_from_prop_4_1` | milestone | Theorem 1.6 (a) from Proposition 4.1 | Proved | unconditional | built | standard three | 3 | 1 |
| `LarsenShiftedCarmichael.thm_1_6_b_from_prop_4_1` | milestone | Theorem 1.6 (b) from Proposition 4.1 | Proved | unconditional | built | standard three | 3 | 1 |
| `LarsenShiftedCarmichael.lemma_7_1_ksubset` | milestone | Lemma 7.1 | Proved | unconditional | built | standard three | 1 | 38 |
| `LarsenShiftedCarmichael.lemma_7_2_jordan` | milestone | Lemma 7.2 | Proved | unconditional | built | standard three | 1 | 34 |
| `LarsenShiftedCarmichael.lemma_7_3_dyadic` | milestone | Lemma 7.3 | Proved | unconditional | built | standard three | 1 | 37 |
| `LarsenShiftedCarmichael.lemma_7_5_janson` | milestone | Lemma 7.5 | Proved | unconditional | built | standard three | 1 | 36 |
| `LarsenShiftedCarmichael.thm_1_5_from_prop_4_1` | milestone | Theorem 1.5 from Proposition 4.1 | Proved | unconditional | built | standard three | 1 | 3 |
| `LarsenShiftedCarmichael.thm_1_7` | goal | Theorem 1.7 | Proved | unconditional | built | standard three | 392 | 3 |
| `LarsenShiftedCarmichael.thm_1_8` | goal | Theorem 1.8 | Proved | unconditional | built | standard three | 421 | 1 |
| `LarsenShiftedCarmichael.lemma_4_2_minus` | milestone | Lemma 4.2 | Proved | unconditional | built | standard three | 69 | 35 |
| `LarsenShiftedCarmichael.lemma_4_3_minus` | milestone | Lemma 4.3 | Proved | unconditional | built | standard three | 30 | 46 |
| `LarsenShiftedCarmichael.lemma_4_8_davenport` | milestone | Lemma 4.8 | Proved | unconditional | built | standard three | 3 | 35 |
| `LarsenShiftedCarmichael.lemma_4_9_count` | milestone | Lemma 4.9 | Proved | unconditional | built | standard three | 1 | 33 |
| `LarsenShiftedCarmichael.lemma_4_10_double` | milestone | Lemma 4.10 | Proved | unconditional | built | standard three | 1 | 33 |
| `LarsenShiftedCarmichael.lemma_4_11_scales` | milestone | Lemma 4.11 | Proved | unconditional | built | standard three | 1 | 30 |
| `LarsenShiftedCarmichael.lemma_9_1_square_char` | milestone | Lemma 9.1 | Proved | unconditional | built | standard three | 1 | 0 |
| `LarsenShiftedCarmichael.prop_9_2_even_target` | milestone | Proposition 9.2 | Proved | unconditional | built | standard three | 3 | 0 |
| `LarsenShiftedCarmichael.lemma_9_4_residues` | milestone | Lemma 9.4 | Proved | unconditional | built | standard three | 1 | 9 |
| `LarsenShiftedCarmichael.lemma_9_5_split` | milestone | Lemma 9.5 | Proved | unconditional | built | standard three | 70 | 15 |
| `LarsenShiftedCarmichael.lemma_9_6_square_multiplier` | milestone | Lemma 9.6 | Proved | unconditional | built | standard three | 77 | 2 |
| `LarsenShiftedCarmichael.larsen_lemma_16_17` | milestone | Larsen's Lemmas 16 and 17 | Proved | unconditional | built | standard three | 1 | 3 |
| `LarsenShiftedCarmichael.lemma_9_7_third` | milestone | Lemma 9.7 | Proved | unconditional | built | standard three | 1 | 3 |
| `LarsenShiftedCarmichael.thm_1_8_from_route` | milestone | Theorem 1.8 from Theorem 1.7 and Lemma 9.6 | Proved | unconditional | built | standard three | 6 | 2 |
| `LarsenShiftedCarmichael.erdos_coprime_products` | milestone | Erdős's theorem (input to Corollary 1.9 (b)) | Proved | unconditional | built | standard three | 124 | 1 |
| `LarsenShiftedCarmichael.cor_1_9_from_thm_1_8` | milestone | Corollary 1.9 from Theorem 1.8 | Proved | unconditional | built | standard three | 1 | 1 |
| `LarsenShiftedCarmichael.cor_1_9` | milestone | Corollary 1.9 | Proved | unconditional | built | standard three | 429 | 0 |
| `LarsenShiftedCarmichael.lemma_9_9_from_prop1` | milestone | Lemma 9.9 from Theorems 1.5 and 1.7 | Proved | unconditional | built | standard three | 1 | 6 |
| `LarsenShiftedCarmichael.lemma_9_9_witness` | milestone | Lemma 9.9 | Proved | unconditional | built | standard three | 397 | 0 |
| `LarsenShiftedCarmichael.cor_1_10_from_prop1` | milestone | Corollary 1.10 from Theorem 1.5 | Proved | unconditional | built | standard three | 2 | 1 |
| `LarsenShiftedCarmichael.cor_1_10` | milestone | Corollary 1.10 | Proved | unconditional | built | standard three | 397 | 0 |
| `LarsenShiftedCarmichael.thm_every_odd_b` | goal | Theorem 1.3 for every odd b | Proved | unconditional | built | standard three | 425 | 1 |
| `LarsenShiftedCarmichael.cor_every_b` | goal | Corollary 1.4 for every integer b | Proved | unconditional | built | standard three | 515 | 0 |
| `LarsenShiftedCarmichael.thm_lc_compat` | milestone | Lucas–Carmichael numbers in every LC compatible progression | Proved | unconditional | built | standard three | 421 | 3 |
| `LarsenShiftedCarmichael.residue_sq` | milestone | Lemma 5.1 for square multipliers | Proved | unconditional | built | standard three | 1 | 3 |
| `LarsenShiftedCarmichael.seed_to_carmichael_sq` | milestone | Theorem 1.3, last step, for square multipliers | Proved | unconditional | built | standard three | 1 | 3 |
| `LarsenShiftedCarmichael.thm_1_3_sq` | milestone | Theorem 1.3 for square multipliers | Proved | unconditional | built | standard three | 395 | 2 |
| `LarsenShiftedCarmichael.lemma_9_5_split_minus` | milestone | Lemma 9.5 for p + 1 | Proved | unconditional | built | standard three | 70 | 16 |
| `LarsenShiftedCarmichael.square_multiplier_E` | milestone | Square multipliers for every b in E (in place of Proposition 5.5) | Proved | unconditional | built | standard three | 85 | 2 |
| `LarsenShiftedCarmichael.lc_necessity` | milestone | Lucas–Carmichael compatibility is necessary | Proved | unconditional | built | standard three | 1 | 1 |
| `LarsenShiftedCarmichael.lc_witness` | milestone | Lemma 9.9, Lucas–Carmichael analogue | Proved | unconditional | built | standard three | 392 | 5 |
| `LarsenShiftedCarmichael.lc_witness_odd_from_seeds` | milestone | Lemma 9.9, Lucas–Carmichael analogue, odd-order case, from Proposition 4.1 | Proved | unconditional | built | standard three | 1 | 2 |
| `LarsenShiftedCarmichael.cor_lc_one_from_seeds` | milestone | Corollary 1.10, Lucas–Carmichael analogue, from Proposition 4.1 | Proved | unconditional | built | standard three | 2 | 1 |
| `LarsenShiftedCarmichael.cor_lc_one` | milestone | Corollary 1.10, Lucas–Carmichael analogue | Proved | unconditional | built | standard three | 395 | 0 |
| `LarsenShiftedCarmichael.lemma_lc_residues` | milestone | Lemma 9.4, Lucas–Carmichael analogue | Proved | unconditional | built | standard three | 1 | 11 |
| `LarsenShiftedCarmichael.lemma_lc_square_multiplier` | milestone | Lemma 9.6, Lucas–Carmichael analogue | Proved | unconditional | built | standard three | 76 | 4 |
| `LarsenShiftedCarmichael.lc_reduction` | milestone | Lemma 9.7, Lucas–Carmichael analogue | Proved | unconditional | built | standard three | 6 | 5 |
| `LarsenShiftedCarmichael.thm_lc_from_route` | milestone | Theorem 1.8, Lucas–Carmichael analogue, from its route | Proved | unconditional | built | standard three | 399 | 4 |
| `LarsenShiftedCarmichael.thm_lc_iff` | milestone | Larsen's compatibility criterion, Lucas–Carmichael analogue | Proved | unconditional | built | standard three | 423 | 0 |
| `LarsenShiftedCarmichael.cor_lc_divisor` | milestone | Corollary 1.9 (a), Lucas–Carmichael analogue | Proved | unconditional | built | standard three | 422 | 1 |
| `LarsenShiftedCarmichael.thm_ab_compat` | goal | (a, b)-Carmichael numbers in every (a, b)-compatible progression | Proved | unconditional | built | standard three | 435 | 3 |
| `LarsenShiftedCarmichael.residue_sq_four` | milestone | Remark 9.14 (4 divides l_0 for square multipliers) | Proved | unconditional | built | standard three | 1 | 0 |
| `LarsenShiftedCarmichael.erdos_coprime_products_plus` | milestone | Erdős's theorem for p + 1 (input to Corollary 1.9 (b), Lucas–Carmichael analogue) | Proved | unconditional | built | standard three | 124 | 1 |
| `LarsenShiftedCarmichael.cor_lc_liminf` | milestone | Corollary 1.9 (b), Lucas–Carmichael analogue | Proved | unconditional | built | standard three | 429 | 0 |
| `LarsenShiftedCarmichael.ab_necessity` | milestone | (a, b)-compatibility is necessary | Proved | unconditional | built | standard three | 1 | 3 |
| `LarsenShiftedCarmichael.ab_witness` | milestone | Lemma 9.9, (a, b)-analogue | Proved | unconditional | built | standard three | 392 | 5 |
| `LarsenShiftedCarmichael.ab_witness_odd_from_seeds` | milestone | Lemma 9.9, (a, b)-analogue, odd-order case, from Proposition 4.1 | Proved | unconditional | built | standard three | 1 | 1 |
| `LarsenShiftedCarmichael.cor_ab_one` | milestone | Corollary 1.10, (a, b)-analogue | Proved | unconditional | built | standard three | 394 | 0 |
| `LarsenShiftedCarmichael.ab_reduction` | milestone | Lemma 9.7, (a, b)-analogue | Proved | unconditional | built | standard three | 8 | 5 |
| `LarsenShiftedCarmichael.ab_square_multiplier` | milestone | Lemma 9.6, (a, b)-analogue | Proved | unconditional | built | standard three | 89 | 4 |
| `LarsenShiftedCarmichael.thm_ab_from_route` | milestone | Theorem 1.8, (a, b)-analogue, from its route | Proved | unconditional | built | standard three | 401 | 4 |
| `LarsenShiftedCarmichael.thm_ab_iff` | milestone | Larsen's compatibility criterion, (a, b)-analogue | Proved | unconditional | built | standard three | 437 | 2 |
| `LarsenShiftedCarmichael.cor_ab_divisor` | milestone | Corollary 1.9 (a), (a, b)-analogue | Proved | unconditional | built | standard three | 438 | 0 |
| `LarsenShiftedCarmichael.cor_ab_reduced` | milestone | Theorem 1.6, (a, b)-analogue | Proved | unconditional | built | standard three | 438 | 0 |
| `LarsenShiftedCarmichael.ab_compat_one_one` | milestone | (a, b)-compatibility at (1, 1) | Proved | unconditional | built | standard three | 1 | 0 |
| `LarsenShiftedCarmichael.ab_compat_minus_minus` | milestone | (a, b)-compatibility at (-1, -1) | Proved | unconditional | built | standard three | 1 | 0 |
| `LarsenShiftedCarmichael.ab_count_specialise` | milestone | (a, b) count specialisations (Theorems 1.3 and 1.8) | Proved | unconditional | built | standard three | 1 | 0 |
| `LarsenShiftedCarmichael.p246b_transfer` | helper | - | Proved | unconditional | built | standard three | 1 | 10 |
| `LarsenShiftedCarmichael.p246c_card_chars` | helper | - | Proved | unconditional | built | standard three | 1 | 3 |
| `LarsenShiftedCarmichael.p246c_modulus` | helper | - | Proved | unconditional | built | standard three | 1 | 5 |
| `LarsenShiftedCarmichael.p246c_pair_basic` | helper | - | Proved | unconditional | built | standard three | 5 | 2 |
| `LarsenShiftedCarmichael.p246c_pair_coprime` | helper | - | Proved | unconditional | built | standard three | 4 | 4 |
| `LarsenShiftedCarmichael.p246c_pair_data` | helper | - | Proved | unconditional | built | standard three | 2 | 5 |
| `LarsenShiftedCarmichael.p246c_pair_order` | helper | - | Proved | unconditional | built | standard three | 5 | 2 |
| `LarsenShiftedCarmichael.p246c_shift_data` | helper | - | Proved | unconditional | built | standard three | 1 | 7 |
| `LarsenShiftedCarmichael.p246c_sum_chars` | helper | - | Proved | unconditional | built | standard three | 1 | 2 |
| `LarsenShiftedCarmichael.p246d_choice` | helper | - | Proved | unconditional | built | standard three | 2 | 35 |
| `LarsenShiftedCarmichael.p246d_hoeff` | helper | - | Proved | unconditional | built | standard three | 1 | 38 |
| `LarsenShiftedCarmichael.p246d_pieces` | helper | - | Proved | unconditional | built | standard three | 5 | 35 |
| `LarsenShiftedCarmichael.p246d_pool` | helper | - | Proved | unconditional | built | standard three | 8 | 34 |
| `LarsenShiftedCarmichael.p246d_products` | helper | - | Proved | unconditional | built | standard three | 3 | 36 |
| `LarsenShiftedCarmichael.p246e_agp_count` | helper | - | Proved | unconditional | built | standard three | 1 | 41 |
| `LarsenShiftedCarmichael.p246f_abscount` | helper | - | Proved | unconditional | built | standard three | 9 | 32 |
| `LarsenShiftedCarmichael.p246f_assemble` | helper | - | Proved | unconditional | built | standard three | 1 | 31 |
| `LarsenShiftedCarmichael.p246f_at_scale` | helper | - | Proved | unconditional | built | standard three | 386 | 30 |
| `LarsenShiftedCarmichael.p246f_badsets` | helper | - | Proved | unconditional | built | standard three | 95 | 33 |
| `LarsenShiftedCarmichael.p246f_config` | helper | - | Proved | unconditional | built | standard three | 371 | 31 |
| `LarsenShiftedCarmichael.p246f_count` | helper | - | Proved | unconditional | built | standard three | 389 | 29 |
| `LarsenShiftedCarmichael.p246f_dense` | helper | - | Proved | unconditional | built | standard three | 1 | 30 |
| `LarsenShiftedCarmichael.p246f_divcount` | helper | - | Proved | unconditional | built | standard three | 1 | 33 |
| `LarsenShiftedCarmichael.p246f_expchoice` | helper | - | Proved | unconditional | built | standard three | 1 | 29 |
| `LarsenShiftedCarmichael.p246f_general` | helper | - | Proved | unconditional | built | standard three | 391 | 28 |
| `LarsenShiftedCarmichael.p246f_lam` | helper | - | Proved | unconditional | built | standard three | 1 | 33 |
| `LarsenShiftedCarmichael.p246f_ncgap` | helper | - | Proved | unconditional | built | standard three | 1 | 33 |
| `LarsenShiftedCarmichael.p246f_ncsmall` | helper | - | Proved | unconditional | built | standard three | 81 | 34 |
| `LarsenShiftedCarmichael.p246f_numfinal` | helper | - | Proved | unconditional | built | standard three | 1 | 31 |
| `LarsenShiftedCarmichael.p246f_numpool` | helper | - | Proved | unconditional | built | standard three | 1 | 31 |
| `LarsenShiftedCarmichael.p246f_numscale` | helper | - | Proved | unconditional | built | standard three | 1 | 31 |
| `LarsenShiftedCarmichael.p246f_pair` | helper | - | Proved | unconditional | built | standard three | 1 | 33 |
| `LarsenShiftedCarmichael.p246f_piece` | helper | - | Proved | unconditional | built | standard three | 9 | 33 |
| `LarsenShiftedCarmichael.p246f_poolcount` | helper | - | Proved | unconditional | built | standard three | 14 | 31 |
| `LarsenShiftedCarmichael.p246f_poolprops` | helper | - | Proved | unconditional | built | standard three | 1 | 33 |
| `LarsenShiftedCarmichael.p246f_sizes_cfg` | helper | - | Proved | unconditional | built | standard three | 4 | 33 |
| `LarsenShiftedCarmichael.p246f_sizes_j` | helper | - | Proved | unconditional | built | standard three | 1 | 34 |
| `LarsenShiftedCarmichael.p246f_sizes_lam` | helper | - | Proved | unconditional | built | standard three | 1 | 34 |
| `LarsenShiftedCarmichael.p246f_sizes_x` | helper | - | Proved | unconditional | built | standard three | 1 | 33 |
| `LarsenShiftedCarmichael.p246f_sizes_y` | helper | - | Proved | unconditional | built | standard three | 1 | 34 |
| `LarsenShiftedCarmichael.p246f_square` | helper | - | Proved | unconditional | built | standard three | 1 | 33 |
| `LarsenShiftedCarmichael.p246f_stage2` | helper | - | Proved | unconditional | built | standard three | 120 | 32 |
| `LarsenShiftedCarmichael.p246f_zerosum` | helper | - | Proved | unconditional | built | standard three | 5 | 33 |
| `LarsenShiftedCarmichael.p246g_l2_ap_sieve` | helper | - | Proved | unconditional | built | standard three | 3 | 40 |
| `LarsenShiftedCarmichael.p246g_l2_class_exists` | helper | - | Proved | unconditional | built | standard three | 1 | 41 |
| `LarsenShiftedCarmichael.p246g_l2_dim_one` | helper | - | Proved | unconditional | built | standard three | 2 | 47 |
| `LarsenShiftedCarmichael.p246g_l2_jr_formula` | helper | - | Proved | unconditional | built | standard three | 1 | 47 |
| `LarsenShiftedCarmichael.p246g_l2_phi_facts` | helper | - | Proved | unconditional | built | standard three | 1 | 73 |
| `LarsenShiftedCarmichael.p246g_l2_rosser_cert` | helper | - | Proved | unconditional | built | standard three | 1 | 47 |
| `LarsenShiftedCarmichael.p246g_l2_sieve_lower` | helper | - | Proved | unconditional | built | standard three | 1 | 63 |
| `LarsenShiftedCarmichael.p246h_rosser_cert_half` | helper | - | Proved | unconditional | built | standard three | 1 | 28 |
| `LarsenShiftedCarmichael.p246h_sieve_lower_half` | helper | - | Proved | unconditional | built | standard three | 3 | 27 |
| `LarsenShiftedCarmichael.p246i_abel` | helper | - | Proved | unconditional | built | standard three | 1 | 39 |
| `LarsenShiftedCarmichael.p246i_contin` | helper | - | Proved | unconditional | built | standard three | 2 | 41 |
| `LarsenShiftedCarmichael.p246i_gdecay` | helper | - | Proved | unconditional | built | standard three | 5 | 42 |
| `LarsenShiftedCarmichael.p246i_gint` | helper | - | Proved | unconditional | built | standard three | 3 | 42 |
| `LarsenShiftedCarmichael.p246i_growth` | helper | - | Proved | unconditional | built | standard three | 7 | 40 |
| `LarsenShiftedCarmichael.p246i_gsmallmu` | helper | - | Proved | unconditional | built | standard three | 17 | 42 |
| `LarsenShiftedCarmichael.p246i_gsmallnu` | helper | - | Proved | unconditional | built | standard three | 17 | 42 |
| `LarsenShiftedCarmichael.p246i_kbound` | helper | - | Proved | unconditional | built | standard three | 37 | 40 |
| `LarsenShiftedCarmichael.p246i_kernel` | helper | - | Proved | unconditional | built | standard three | 44 | 39 |
| `LarsenShiftedCarmichael.p246i_kmu` | helper | - | Proved | unconditional | built | standard three | 7 | 41 |
| `LarsenShiftedCarmichael.p246i_knu` | helper | - | Proved | unconditional | built | standard three | 8 | 41 |
| `LarsenShiftedCarmichael.p246i_koscmu` | helper | - | Proved | unconditional | built | standard three | 22 | 41 |
| `LarsenShiftedCarmichael.p246i_koscnu` | helper | - | Proved | unconditional | built | standard three | 22 | 41 |
| `LarsenShiftedCarmichael.p246i_landau` | helper | - | Proved | unconditional | built | standard three | 49 | 37 |
| `LarsenShiftedCarmichael.p246i_nubound` | helper | - | Proved | unconditional | built | standard three | 1 | 42 |
| `LarsenShiftedCarmichael.p246i_nudecay` | helper | - | Proved | unconditional | built | standard three | 5 | 43 |
| `LarsenShiftedCarmichael.p246i_nushift` | helper | - | Proved | unconditional | built | standard three | 6 | 42 |
| `LarsenShiftedCarmichael.p246i_perron` | helper | - | Proved | unconditional | built | standard three | 1 | 40 |
| `LarsenShiftedCarmichael.p246i_sandwich` | helper | - | Proved | unconditional | built | standard three | 1 | 37 |
| `LarsenShiftedCarmichael.p246i_shift` | helper | - | Proved | unconditional | built | standard three | 1 | 40 |
| `LarsenShiftedCarmichael.p246i_stirmu` | helper | - | Proved | unconditional | built | standard three | 19 | 42 |
| `LarsenShiftedCarmichael.p246i_stirnu` | helper | - | Proved | unconditional | built | standard three | 19 | 42 |
| `LarsenShiftedCarmichael.p246i_upper` | helper | - | Proved | unconditional | built | standard three | 48 | 38 |
| `LarsenShiftedCarmichael.p246i_vdc` | helper | - | Proved | unconditional | built | standard three | 1 | 43 |
| `LarsenShiftedCarmichael.p246k_ap_sieve_minus` | helper | - | Proved | unconditional | built | standard three | 3 | 36 |
| `LarsenShiftedCarmichael.p246k_class_minus` | helper | - | Proved | unconditional | built | standard three | 1 | 37 |
| `LarsenShiftedCarmichael.p246l_l6region` | helper | - | Proved | unconditional | built | standard three | 9 | 33 |
| `LarsenShiftedCarmichael.p246l_l6unique` | helper | - | Proved | unconditional | built | standard three | 22 | 33 |
| `LarsenShiftedCarmichael.p246m_bvap` | helper | - | Proved | unconditional | built | standard three | 25 | 37 |
| `LarsenShiftedCarmichael.p246m_cong` | helper | - | Proved | unconditional | built | standard three | 1 | 36 |
| `LarsenShiftedCarmichael.p246m_dyadic` | helper | - | Proved | unconditional | built | standard three | 25 | 37 |
| `LarsenShiftedCarmichael.p246m_exc` | helper | - | Proved | unconditional | built | standard three | 1 | 36 |
| `LarsenShiftedCarmichael.p246m_fiber` | helper | - | Proved | unconditional | built | standard three | 1 | 36 |
| `LarsenShiftedCarmichael.p246m_goodp` | helper | - | Proved | unconditional | built | standard three | 29 | 36 |
| `LarsenShiftedCarmichael.p246m_invphi` | helper | - | Proved | unconditional | built | standard three | 1 | 43 |
| `LarsenShiftedCarmichael.p246m_member` | helper | - | Proved | unconditional | built | standard three | 1 | 36 |
| `LarsenShiftedCarmichael.p246m_mult` | helper | - | Proved | unconditional | built | standard three | 1 | 37 |
| `LarsenShiftedCarmichael.p246m_pnt` | helper | - | Proved | unconditional | built | standard three | 24 | 38 |
| `LarsenShiftedCarmichael.p246n_amplify` | helper | - | Proved | unconditional | built | standard three | 1 | 35 |
| `LarsenShiftedCarmichael.p246n_data_count` | helper | - | Proved | unconditional | built | standard three | 2 | 35 |
| `LarsenShiftedCarmichael.p246n_deg_one` | helper | - | Proved | unconditional | built | standard three | 1 | 36 |
| `LarsenShiftedCarmichael.p246n_discr` | helper | - | Proved | unconditional | built | standard three | 1 | 36 |
| `LarsenShiftedCarmichael.p246n_eu_genfun` | helper | - | Proved | unconditional | built | standard three | 1 | 37 |
| `LarsenShiftedCarmichael.p246n_eu_local` | helper | - | Proved | unconditional | built | standard three | 1 | 37 |
| `LarsenShiftedCarmichael.p246n_eu_product` | helper | - | Proved | unconditional | built | standard three | 1 | 37 |
| `LarsenShiftedCarmichael.p246n_eu_sums` | helper | - | Proved | unconditional | built | standard three | 1 | 37 |
| `LarsenShiftedCarmichael.p246n_euler` | helper | - | Proved | unconditional | built | standard three | 5 | 36 |
| `LarsenShiftedCarmichael.p246n_euler_tau` | helper | - | Proved | unconditional | built | standard three | 1 | 36 |
| `LarsenShiftedCarmichael.p246n_hsl` | helper | - | Proved | unconditional | built | standard three | 51 | 36 |
| `LarsenShiftedCarmichael.p246n_hyp_est` | helper | - | Proved | unconditional | built | standard three | 2 | 36 |
| `LarsenShiftedCarmichael.p246n_hyperbola` | helper | - | Proved | unconditional | built | standard three | 1 | 37 |
| `LarsenShiftedCarmichael.p246n_ideal_local` | helper | - | Proved | unconditional | built | standard three | 1 | 36 |
| `LarsenShiftedCarmichael.p246n_ideal_mult` | helper | - | Proved | unconditional | built | standard three | 1 | 36 |
| `LarsenShiftedCarmichael.p246n_local_sum` | helper | - | Proved | unconditional | built | standard three | 1 | 37 |
| `LarsenShiftedCarmichael.p246n_localize` | helper | - | Proved | unconditional | built | standard three | 1 | 35 |
| `LarsenShiftedCarmichael.p246n_mvm` | helper | - | Proved | unconditional | built | standard three | 1 | 36 |
| `LarsenShiftedCarmichael.p246n_offdiag` | helper | - | Proved | unconditional | built | standard three | 73 | 35 |
| `LarsenShiftedCarmichael.p246n_sieve` | helper | - | Proved | unconditional | built | standard three | 2 | 35 |
| `LarsenShiftedCarmichael.p246n_tau_sum` | helper | - | Proved | unconditional | built | standard three | 1 | 35 |
| `LarsenShiftedCarmichael.p246n_window` | helper | - | Proved | unconditional | built | standard three | 1 | 35 |
| `LarsenShiftedCarmichael.p246o_mobius_bound` | helper | - | Proved | unconditional | built | standard three | 8 | 36 |
| `LarsenShiftedCarmichael.p246o_perron` | helper | - | Proved | unconditional | built | standard three | 1 | 38 |
| `LarsenShiftedCarmichael.p246o_rect` | helper | - | Proved | unconditional | built | standard three | 1 | 38 |
| `LarsenShiftedCarmichael.p246o_riesz_bound` | helper | - | Proved | unconditional | built | standard three | 7 | 37 |
| `LarsenShiftedCarmichael.p246o_zeta_inv` | helper | - | Proved | unconditional | built | standard three | 4 | 38 |
| `LarsenShiftedCarmichael.p246p_bad` | helper | - | Proved | unconditional | built | standard three | 42 | 3 |
| `LarsenShiftedCarmichael.p246p_bvsum` | helper | - | Proved | unconditional | built | standard three | 24 | 4 |
| `LarsenShiftedCarmichael.p246p_heart` | helper | - | Proved | unconditional | built | standard three | 132 | 2 |
| `LarsenShiftedCarmichael.p246p_locprod` | helper | - | Proved | unconditional | built | standard three | 2 | 4 |
| `LarsenShiftedCarmichael.p246p_lower` | helper | - | Proved | unconditional | built | standard three | 90 | 3 |
| `LarsenShiftedCarmichael.p246p_pairrem` | helper | - | Proved | unconditional | built | standard three | 1 | 5 |
| `LarsenShiftedCarmichael.p246p_pairsieve` | helper | - | Proved | unconditional | built | standard three | 20 | 4 |
| `LarsenShiftedCarmichael.p246p_recipap` | helper | - | Proved | unconditional | built | standard three | 19 | 4 |
| `LarsenShiftedCarmichael.p246p_rosser` | helper | - | Proved | unconditional | built | standard three | 61 | 4 |
| `LarsenShiftedCarmichael.p246p_wprod` | helper | - | Proved | unconditional | built | standard three | 2 | 4 |
| `LarsenShiftedCarmichael.p246q_hsum` | helper | - | Proved | unconditional | built | standard three | 1 | 8 |
| `LarsenShiftedCarmichael.p246q_key` | helper | - | Proved | unconditional | built | standard three | 123 | 2 |
| `LarsenShiftedCarmichael.p246q_kills` | helper | - | Proved | unconditional | built | standard three | 32 | 3 |
| `LarsenShiftedCarmichael.p246q_sieve` | helper | - | Proved | unconditional | built | standard three | 2 | 4 |
| `LarsenShiftedCarmichael.p246q_survivors` | helper | - | Proved | unconditional | built | standard three | 91 | 3 |
| `LarsenShiftedCarmichael.p246r_asymp` | helper | - | Proved | unconditional | built | standard three | 3 | 34 |
| `LarsenShiftedCarmichael.p246r_atypical` | helper | - | Proved | unconditional | built | standard three | 3 | 36 |
| `LarsenShiftedCarmichael.p246r_atysum` | helper | - | Proved | unconditional | built | standard three | 4 | 35 |
| `LarsenShiftedCarmichael.p246r_base` | helper | - | Proved | unconditional | built | standard three | 105 | 34 |
| `LarsenShiftedCarmichael.p246r_count` | helper | - | Proved | unconditional | built | standard three | 1 | 38 |
| `LarsenShiftedCarmichael.p246r_dm` | helper | - | Proved | unconditional | built | standard three | 4 | 35 |
| `LarsenShiftedCarmichael.p246r_famb` | helper | - | Proved | unconditional | built | standard three | 5 | 35 |
| `LarsenShiftedCarmichael.p246r_far` | helper | - | Proved | unconditional | built | standard three | 4 | 36 |
| `LarsenShiftedCarmichael.p246r_group` | helper | - | Proved | unconditional | built | standard three | 2 | 36 |
| `LarsenShiftedCarmichael.p246r_harmonic` | helper | - | Proved | unconditional | built | standard three | 1 | 37 |
| `LarsenShiftedCarmichael.p246r_janson` | helper | - | Proved | unconditional | built | standard three | 2 | 38 |
| `LarsenShiftedCarmichael.p246r_jstruct` | helper | - | Proved | unconditional | built | standard three | 3 | 37 |
| `LarsenShiftedCarmichael.p246r_lemma_11` | helper | - | Proved | unconditional | built | standard three | 1 | 33 |
| `LarsenShiftedCarmichael.p246r_lemma_7_4` | helper | - | Proved | unconditional | built | standard three | 2 | 37 |
| `LarsenShiftedCarmichael.p246r_lemma_7_7` | helper | - | Proved | unconditional | built | standard three | 2 | 33 |
| `LarsenShiftedCarmichael.p246r_moduli` | helper | - | Proved | unconditional | built | standard three | 136 | 32 |
| `LarsenShiftedCarmichael.p246r_moment` | helper | - | Proved | unconditional | built | standard three | 2 | 37 |
| `LarsenShiftedCarmichael.p246r_pm_basic` | helper | - | Proved | unconditional | built | standard three | 1 | 40 |
| `LarsenShiftedCarmichael.p246r_prop8` | helper | - | Proved | unconditional | built | standard three | 1 | 34 |
| `LarsenShiftedCarmichael.p246r_prop_7_6` | helper | - | Proved | unconditional | built | standard three | 132 | 33 |
| `LarsenShiftedCarmichael.p246r_qfinish` | helper | - | Proved | unconditional | built | standard three | 7 | 35 |
| `LarsenShiftedCarmichael.p246r_qnum` | helper | - | Proved | unconditional | built | standard three | 1 | 35 |
| `LarsenShiftedCarmichael.p246r_qrand` | helper | - | Proved | unconditional | built | standard three | 21 | 34 |
| `LarsenShiftedCarmichael.p246r_qsplit` | helper | - | Proved | unconditional | built | standard three | 5 | 34 |
| `LarsenShiftedCarmichael.p246r_split` | helper | - | Proved | unconditional | built | standard three | 2 | 35 |
| `LarsenShiftedCarmichael.p246r_stage` | helper | - | Proved | unconditional | built | standard three | 5 | 36 |
| `LarsenShiftedCarmichael.p246r_step4` | helper | - | Proved | unconditional | built | standard three | 1 | 35 |
| `LarsenShiftedCarmichael.p246s_abel` | helper | - | Proved | unconditional | built | standard three | 1 | 32 |
| `LarsenShiftedCarmichael.p246s_chi_count` | helper | - | Proved | unconditional | built | standard three | 26 | 32 |
| `LarsenShiftedCarmichael.p246s_class_count` | helper | - | Proved | unconditional | built | standard three | 24 | 33 |
| `LarsenShiftedCarmichael.p246s_euler_split` | helper | - | Proved | unconditional | built | standard three | 30 | 27 |
| `LarsenShiftedCarmichael.p246s_inert_omega` | helper | - | Proved | unconditional | built | standard three | 29 | 27 |
| `LarsenShiftedCarmichael.p246s_jacobi_sum` | helper | - | Proved | unconditional | built | standard three | 1 | 33 |
| `LarsenShiftedCarmichael.p246s_parity` | helper | - | Proved | unconditional | built | standard three | 1 | 16 |
| `LarsenShiftedCarmichael.p246s_sieve` | helper | - | Proved | unconditional | built | standard three | 2 | 17 |
| `LarsenShiftedCarmichael.p246s_sifted_lower` | helper | - | Proved | unconditional | built | standard three | 35 | 16 |
| `LarsenShiftedCarmichael.p246s_split_recip` | helper | - | Proved | unconditional | built | standard three | 29 | 28 |
| `LarsenShiftedCarmichael.p246s_square_count` | helper | - | Proved | unconditional | built | standard three | 1 | 16 |
| `LarsenShiftedCarmichael.p246s_two_inert` | helper | - | Proved | unconditional | built | standard three | 60 | 16 |
| `LarsenShiftedCarmichael.p246t_gamlow` | helper | - | Proved | unconditional | built | standard three | 14 | 48 |
| `LarsenShiftedCarmichael.p246t_kmod` | helper | - | Proved | unconditional | built | standard three | 15 | 47 |
| `LarsenShiftedCarmichael.p246t_kphase` | helper | - | Proved | unconditional | built | standard three | 14 | 45 |
| `LarsenShiftedCarmichael.p246t_lineder` | helper | - | Proved | unconditional | built | standard three | 2 | 45 |
| `LarsenShiftedCarmichael.p246t_refl` | helper | - | Proved | unconditional | built | standard three | 1 | 48 |
| `LarsenShiftedCarmichael.p246u_avgp` | helper | - | Proved | unconditional | built | standard three | 1 | 35 |
| `LarsenShiftedCarmichael.p246u_badr` | helper | - | Proved | unconditional | built | standard three | 51 | 34 |
| `LarsenShiftedCarmichael.p246u_bt_recip` | helper | - | Proved | unconditional | built | standard three | 19 | 35 |
| `LarsenShiftedCarmichael.p246u_classes` | helper | - | Proved | unconditional | built | standard three | 1 | 35 |
| `LarsenShiftedCarmichael.p246u_cofactors` | helper | - | Proved | unconditional | built | standard three | 141 | 32 |
| `LarsenShiftedCarmichael.p246u_cs` | helper | - | Proved | unconditional | built | standard three | 1 | 34 |
| `LarsenShiftedCarmichael.p246u_divisors` | helper | - | Proved | unconditional | built | standard three | 1 | 33 |
| `LarsenShiftedCarmichael.p246u_fiber` | helper | - | Proved | unconditional | built | standard three | 1 | 35 |
| `LarsenShiftedCarmichael.p246u_index` | helper | - | Proved | unconditional | built | standard three | 1 | 34 |
| `LarsenShiftedCarmichael.p246u_kernel` | helper | - | Proved | unconditional | built | standard three | 1 | 33 |
| `LarsenShiftedCarmichael.p246u_kstar` | helper | - | Proved | unconditional | built | standard three | 3 | 33 |
| `LarsenShiftedCarmichael.p246u_levels` | helper | - | Proved | unconditional | built | standard three | 1 | 35 |
| `LarsenShiftedCarmichael.p246u_lower` | helper | - | Proved | unconditional | built | standard three | 77 | 34 |
| `LarsenShiftedCarmichael.p246u_reduce` | helper | - | Proved | unconditional | built | standard three | 1 | 34 |
| `LarsenShiftedCarmichael.p246u_rint` | helper | - | Proved | unconditional | built | standard three | 2 | 34 |
| `LarsenShiftedCarmichael.p246u_rough_upper` | helper | - | Proved | unconditional | built | standard three | 29 | 34 |
| `LarsenShiftedCarmichael.p246u_s5` | helper | - | Proved | unconditional | built | standard three | 134 | 33 |
| `LarsenShiftedCarmichael.p246u_scale` | helper | - | Proved | unconditional | built | standard three | 1 | 33 |
| `LarsenShiftedCarmichael.p246u_sing` | helper | - | Proved | unconditional | built | standard three | 2 | 35 |
| `LarsenShiftedCarmichael.p246u_twoval` | helper | - | Proved | unconditional | built | standard three | 31 | 34 |
| `LarsenShiftedCarmichael.p246u_window` | helper | - | Proved | unconditional | built | standard three | 2 | 35 |
| `LarsenShiftedCarmichael.p246v_apchar` | helper | - | Proved | unconditional | built | standard three | 1 | 37 |
| `LarsenShiftedCarmichael.p246v_badcount` | helper | - | Proved | unconditional | built | standard three | 2 | 36 |
| `LarsenShiftedCarmichael.p246v_core` | helper | - | Proved | unconditional | built | standard three | 38 | 33 |
| `LarsenShiftedCarmichael.p246v_divdensity` | helper | - | Proved | unconditional | built | standard three | 1 | 37 |
| `LarsenShiftedCarmichael.p246v_dyadic` | helper | - | Proved | unconditional | built | standard three | 10 | 36 |
| `LarsenShiftedCarmichael.p246v_perd` | helper | - | Proved | unconditional | built | standard three | 36 | 35 |
| `LarsenShiftedCarmichael.p246v_prop_6_1` | helper | - | Proved | unconditional | built | standard three | 39 | 32 |
| `LarsenShiftedCarmichael.p246v_reduction` | helper | - | Proved | unconditional | built | standard three | 5 | 36 |
| `LarsenShiftedCarmichael.p246v_regroup` | helper | - | Proved | unconditional | built | standard three | 1 | 37 |
| `LarsenShiftedCarmichael.p246v_split` | helper | - | Proved | unconditional | built | standard three | 1 | 36 |
| `LarsenShiftedCarmichael.p246v_sumbound` | helper | - | Proved | unconditional | built | standard three | 37 | 34 |
| `LarsenShiftedCarmichael.p246w_class` | helper | - | Proved | unconditional | built | standard three | 1 | 3 |
| `LarsenShiftedCarmichael.p246w_witness` | helper | - | Proved | unconditional | built | standard three | 1 | 3 |
| `LarsenShiftedCarmichael.p246x_arc` | helper | - | Proved | unconditional | built | standard three | 1 | 35 |
| `LarsenShiftedCarmichael.p246x_cover` | helper | - | Proved | unconditional | built | standard three | 2 | 34 |
| `LarsenShiftedCarmichael.p246x_cover_units` | helper | - | Proved | unconditional | built | standard three | 1 | 32 |
| `LarsenShiftedCarmichael.p246x_f12a` | helper | - | Proved | unconditional | built | standard three | 5 | 33 |
| `LarsenShiftedCarmichael.p246x_lemma14` | helper | - | Proved | unconditional | built | standard three | 1 | 35 |
| `LarsenShiftedCarmichael.p246x_noncon` | helper | - | Proved | unconditional | built | standard three | 3 | 34 |
| `LarsenShiftedCarmichael.p246x_root` | helper | - | Proved | unconditional | built | standard three | 1 | 35 |
| `LarsenShiftedCarmichael.p246x_tail` | helper | - | Proved | unconditional | built | standard three | 1 | 34 |
| `LarsenShiftedCarmichael.p246y_class` | helper | - | Proved | unconditional | built | standard three | 1 | 3 |
| `LarsenShiftedCarmichael.p246y_lastprime` | helper | - | Proved | unconditional | built | standard three | 71 | 14 |
| `LarsenShiftedCarmichael.p246y_primes` | helper | - | Proved | unconditional | built | standard three | 1 | 9 |
| `LarsenShiftedCarmichael.p246y_sqmod` | helper | - | Proved | unconditional | built | standard three | 1 | 22 |
| `LarsenShiftedCarmichael.p246y_verify` | helper | - | Proved | unconditional | built | standard three | 2 | 3 |
| `LarsenShiftedCarmichael.p246z_dichotomy` | helper | - | Proved | unconditional | built | standard three | 2 | 36 |
| `LarsenShiftedCarmichael.p246z_eff_size` | helper | - | Proved | unconditional | built | standard three | 1 | 35 |
| `LarsenShiftedCarmichael.p246z_greedy` | helper | - | Proved | unconditional | built | standard three | 1 | 36 |
| `LarsenShiftedCarmichael.p246z_jacobi_sum` | helper | - | Proved | unconditional | built | standard three | 1 | 38 |
| `LarsenShiftedCarmichael.p246z_lemma_4_6` | helper | - | Proved | unconditional | built | standard three | 11 | 34 |
| `LarsenShiftedCarmichael.p246z_per_modulus` | helper | - | Proved | unconditional | built | standard three | 5 | 35 |
| `LarsenShiftedCarmichael.p246z_quad_amplify` | helper | - | Proved | unconditional | built | standard three | 3 | 36 |
| `LarsenShiftedCarmichael.p246z_quad_char` | helper | - | Proved | unconditional | built | standard three | 1 | 36 |
| `LarsenShiftedCarmichael.p246z_quad_mean` | helper | - | Proved | unconditional | built | standard three | 2 | 37 |
| `LarsenShiftedCarmichael.p246z_sieve` | helper | - | Proved | unconditional | built | standard three | 4 | 35 |
| `LarsenShiftedCarmichael.p246z_two_dual` | helper | - | Proved | unconditional | built | standard three | 1 | 37 |
| `LarsenShiftedCarmichael.p246z_two_part` | helper | - | Proved | unconditional | built | standard three | 1 | 33 |
| `LarsenShiftedCarmichael.p246z_zero_sum_piece` | helper | - | Proved | unconditional | built | standard three | 1 | 34 |
| `LarsenShiftedCarmichael.p246a_lc_class` | helper | - | Proved | unconditional | built | standard three | 1 | 7 |
| `LarsenShiftedCarmichael.p246a_lc_cls` | helper | - | Proved | unconditional | built | standard three | 1 | 5 |
| `LarsenShiftedCarmichael.p246a_lc_dirichlet` | helper | - | Proved | unconditional | built | standard three | 1 | 6 |
| `LarsenShiftedCarmichael.p246a_lc_extend` | helper | - | Proved | unconditional | built | standard three | 1 | 6 |
| `LarsenShiftedCarmichael.p246a_lc_final` | helper | - | Proved | unconditional | built | standard three | 2 | 6 |
| `LarsenShiftedCarmichael.p246a_lc_prime` | helper | - | Proved | unconditional | built | standard three | 1 | 11 |
| `LarsenShiftedCarmichael.p246a_lc_resid` | helper | - | Proved | unconditional | built | standard three | 1 | 6 |
| `LarsenShiftedCarmichael.p246j_lastprime_minus` | helper | - | Proved | unconditional | built | standard three | 71 | 15 |
| `LarsenShiftedCarmichael.p246j_parity` | helper | - | Proved | unconditional | built | standard three | 1 | 17 |
| `LarsenShiftedCarmichael.p246j_sieve` | helper | - | Proved | unconditional | built | standard three | 2 | 18 |
| `LarsenShiftedCarmichael.p246j_sifted_lower` | helper | - | Proved | unconditional | built | standard three | 35 | 17 |
| `LarsenShiftedCarmichael.p246j_sqmult_a` | helper | - | Proved | unconditional | built | standard three | 1 | 3 |
| `LarsenShiftedCarmichael.p246j_sqmult_b` | helper | - | Proved | unconditional | built | standard three | 73 | 3 |
| `LarsenShiftedCarmichael.p246j_sqmult_c` | helper | - | Proved | unconditional | built | standard three | 73 | 3 |
| `LarsenShiftedCarmichael.p246j_sqmult_d` | helper | - | Proved | unconditional | built | standard three | 73 | 3 |
| `LarsenShiftedCarmichael.p246j_sqmult_no_prime` | helper | - | Proved | unconditional | built | standard three | 1 | 0 |
| `LarsenShiftedCarmichael.p246j_square_count` | helper | - | Proved | unconditional | built | standard three | 1 | 17 |
| `LarsenShiftedCarmichael.p246j_two_inert` | helper | - | Proved | unconditional | built | standard three | 60 | 17 |
| `LarsenShiftedCarmichael.p246b_ab1_class` | helper | - | Proved | unconditional | built | standard three | 1 | 9 |
| `LarsenShiftedCarmichael.p246b_ab1_cls_minus` | helper | - | Proved | unconditional | built | standard three | 1 | 6 |
| `LarsenShiftedCarmichael.p246b_ab1_cls_plus` | helper | - | Proved | unconditional | built | standard three | 1 | 6 |
| `LarsenShiftedCarmichael.p246b_ab1_dir` | helper | - | Proved | unconditional | built | standard three | 1 | 8 |
| `LarsenShiftedCarmichael.p246b_ab1_extend` | helper | - | Proved | unconditional | built | standard three | 1 | 8 |
| `LarsenShiftedCarmichael.p246b_ab1_final` | helper | - | Proved | unconditional | built | standard three | 2 | 8 |
| `LarsenShiftedCarmichael.p246b_ab1_mult_minus` | helper | - | Proved | unconditional | built | standard three | 76 | 5 |
| `LarsenShiftedCarmichael.p246b_ab1_mult_plus` | helper | - | Proved | unconditional | built | standard three | 76 | 5 |
| `LarsenShiftedCarmichael.p246b_ab1_red_minus` | helper | - | Proved | unconditional | built | standard three | 6 | 6 |
| `LarsenShiftedCarmichael.p246b_ab1_red_plus` | helper | - | Proved | unconditional | built | standard three | 6 | 6 |
| `LarsenShiftedCarmichael.p246b_ab1_resid` | helper | - | Proved | unconditional | built | standard three | 1 | 8 |
| `LarsenShiftedCarmichael.p246q_plus_key` | helper | - | Proved | unconditional | built | standard three | 123 | 2 |
| `LarsenShiftedCarmichael.p246q_plus_kills` | helper | - | Proved | unconditional | built | standard three | 32 | 3 |
| `LarsenShiftedCarmichael.p246q_plus_sieve` | helper | - | Proved | unconditional | built | standard three | 2 | 4 |
| `LarsenShiftedCarmichael.p246q_plus_survivors` | helper | - | Proved | unconditional | built | standard three | 91 | 3 |

Counts: helpers built: 269; items built: 89.
