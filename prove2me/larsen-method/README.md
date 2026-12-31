# Prove2Me mission `b288e535-cea8-409d-83de-eaedfe5dfb53`

**Larsen's method for $(\pm1,b)$-Carmichael numbers, Carmichael numbers in every compatible progression, and the exponent $1/108$**

The formal statements and accepted proofs of the paper *Larsen's method for (±1, b)-Carmichael numbers, Carmichael numbers in every compatible progression, and the exponent 1/108* (`papers/2026-larsen-method/`, version of 31 December 2026), on the
Prove2Me platform: https://prove2.me/missions/b288e535-cea8-409d-83de-eaedfe5dfb53. Exported on 2026-12-31, from GET records read 14:04-14:14 UTC, by GET requests
only. Mission status at export: **Proved**; visibility at export: private (the mission is
made public after the paper's release). 358 of the 358 theorems of the namespace
`LarsenShiftedCarmichael` exported here read Proved: 5 of the 5 goals, 84 of the 84
milestones and 269 of the 269 helper theorems (proof steps and parts of longer
proofs). One further helper of the namespace, `LarsenShiftedCarmichael.p246x_ncsmall`, a statement retired during the work, is Open, is
imported by no accepted proof, and is not exported.

The mission was launched with the statements of the paper's first version (definition bundle `LarsenShiftedCarmichael`) and extended
with the bundles `LarsenShiftedCarmichaelV3`, `LarsenShiftedCarmichaelSq`, `LarsenShiftedCarmichaelLC` and `LarsenShiftedCarmichaelAB` and the statements of the later versions; this version
keeps the numbering of the earlier ones. The theorem records and the explanations of the accepted proofs were
written while the mission grew, and some of them cite the version of the paper current at the time. Four earlier goals
(Theorems 1.3, 1.5 and 1.6, and (ii)⇒(iii) of Theorem 1.14) are milestones now: the platform allows five goals, and
the extensions' goals took their places. The titles of the theorem records, which cannot be edited, and of the
milestones were written as the mission grew: those of the extensions name the result they extend or describe the
statement in words (for example `thm_every_odd_b`, "Theorem 1.3 for every odd $b$", is Theorem 1.11 of this version,
and `residue_sq`, "Lemma 5.1 for square multipliers", is Lemma 9.13). `papers/2026-larsen-method/FORMAL.md` matches each
numbered statement of the paper to its Lean name. Built with stock Lean in `lean/` of this repository (`lean/LARSEN-METHOD-BUILD.md`): all 358 theorems of the mission (89 items, the five goals among them, and 269 helper theorems), with every platform theorem and definition bundle they rest on; each depends on `propext`, `Classical.choice` and `Quot.sound` only (`lean/CHECK-OUTPUT.txt`).

- `definitions/`: the five definition bundles, as published.
- `statements/`: each theorem's published module (preamble, blank line, `formal_statement`).
- `submitted/`: the accepted solution files, byte for byte as Prove2Me returns them.
- `records/theorems/`: each theorem's GET record, without the platform's checking-model texts (`audits`, `readback`).
- `records/submissions/`: each accepted submission's GET record with its explanation, without the account id and the
  internal storage path.
- `manifest.json`: ids, roles, statuses, the accepted submission of each theorem (with the SHA-256 of its file), and the
  platform theorems each accepted file imports.

Every accepted file was submitted by the account `vincentmele`. Some import public platform theorems from outside the
mission; those are listed at the end and are not copied here (their Lean, with the accepted proofs chosen, is vendored
in `lean/vendor/`). Their proofs are the platform's; they have not been refereed.

## Goals and milestones

| Item | Lean name | Status | Theorem id | Submission used | Platform theorems it imports |
|---|---|---|---|---|---|
| Goal: Corollary 1.4 for every integer $b$ | `LarsenShiftedCarmichael.cor_every_b` | Proved | `1d95a077` | `111bb74e-c692-4ca0-855a-8603b83bfdb9` | `LarsenShiftedCarmichael.thm_every_odd_b`, `ABCarmichael.classification` |
| Goal: Theorem 1.7 | `LarsenShiftedCarmichael.thm_1_7` | Proved | `e403ee1b` | `963e68d7-086c-4d22-aec8-ea3ab6e5cbf3` | `LarsenShiftedCarmichael.p246f_general` |
| Goal: Theorem 1.8 | `LarsenShiftedCarmichael.thm_1_8` | Proved | `b30a6259` | `491685d7-8521-40b1-94c7-671cd175d98a` | `LarsenShiftedCarmichael.thm_1_7`, `LarsenShiftedCarmichael.thm_1_8_from_route`, `LarsenShiftedCarmichael.lemma_9_6_square_multiplier` |
| Goal: $(a,b)$-Carmichael numbers in every $(a,b)$-compatible progression | `LarsenShiftedCarmichael.thm_ab_compat` | Proved | `f26945f0` | `15bb8f81-e3b9-4d0e-a322-2d32da3a117d` | `LarsenShiftedCarmichael.thm_ab_from_route`, `LarsenShiftedCarmichael.ab_square_multiplier` |
| Goal: Theorem 1.3 for every odd $b$ | `LarsenShiftedCarmichael.thm_every_odd_b` | Proved | `cc1db2f1` | `a3ed1b9a-7cbe-41a8-a123-0b26497dc7a8` | `LarsenShiftedCarmichael.square_multiplier_E`, `LarsenShiftedCarmichael.thm_1_3_sq` |
| Corollary 1.4 (every odd $b\notin E$, every $b\in E$ with $\|b\|\le1000$, and the parity criterion) | `LarsenShiftedCarmichael.cor_1_4` | Proved | `987af389` | `dc91c7eb-05be-4d94-82cf-fd739587a426` | `LarsenShiftedCarmichael.thm_1_3`, `LarsenShiftedCarmichael.prop_5_2_table`, `ABCarmichael.classification` |
| Fact F1 (Larsen's Lemma 2, lower bound for shifted primes $dk+1$ with $P^-(k)\ge x^{\varepsilon}$) | `LarsenShiftedCarmichael.larsen_lemma_2` | Proved | `909267c3` | `65e183a9-e2c2-456a-96e3-511868fb516c` | `MathlibNt.SieveTheory.exists_actual_lowerRosser_jr_powerBudget`, `LarsenShiftedCarmichael.p246g_l2_sieve_lower`, `LarsenShiftedCarmichael.p246g_l2_rosser_cert`, `LarsenShiftedCarmichael.p246g_l2_jr_formula`, `LarsenShiftedCarmichael.p246g_l2_dim_one`, `LarsenShiftedCarmichael.p246g_l2_phi_facts`, `LarsenShiftedCarmichael.p246g_l2_ap_sieve` |
| Fact F2 (Larsen's Lemma 3, the Selberg upper bound for shifted primes $dk+1$) | `LarsenShiftedCarmichael.larsen_lemma_3` | Proved | `6e6f1f77` | `87824277-c9fd-4ad6-aaf8-3d1da6d3dcb0` | `HughesCSP.Paper.pollack_brun_upper_corrected`, `MertensTheorems.mertens_second` |
| Fact F3 (Larsen's Lemma 4, Vaughan's mean value bound) | `LarsenShiftedCarmichael.larsen_lemma_4` | Proved | `be2a7778` | `7e349ec2-6581-40ec-93fe-68ea1e9252cf` | `BombieriVinogradov.VaughanMeanValue.vaughanMean_le_sourceScale_nat` |
| Fact F3 (Larsen's Lemma 5, Siegel–Walfisz for primitive characters) | `LarsenShiftedCarmichael.larsen_lemma_5` | Proved | `8311ef80` | `2c23d23c-f25b-4e54-996f-639226d89aad` | `ArtinPrimitiveRoots.psi_small_conductor_bound`, `ArtinPrimitiveRoots.psi_prime_number_theorem` |
| Fact F3 (Larsen's Lemma 6, the exceptional modulus $s(x)$) | `LarsenShiftedCarmichael.larsen_lemma_6` | Proved | `be4f5b08` | `664f25d6-52e6-4b64-b6c1-d04e44599a26` | `LarsenShiftedCarmichael.p246l_l6region`, `LarsenShiftedCarmichael.p246l_l6unique`, `SWPort.Davenport.siegel_zero` |
| Lemma 3.1 (which targets Larsen's moduli carry) | `LarsenShiftedCarmichael.lemma_3_1_targets` | Proved | `bb6032b7` | `19e51f94-cad9-4ce4-bff1-125315baf70e` | — |
| Lemma 3.2 (Larsen's moduli in the class $c\bmod4K$) | `LarsenShiftedCarmichael.lemma_3_2_moduli` | Proved | `1519f1ab` | `b4acc55b-1180-4ed6-89ad-d9c67e11eef4` | `LarsenShiftedCarmichael.larsen_lemma_2`, `LarsenShiftedCarmichael.lemma_3_1_targets`, `LarsenShiftedCarmichael.p246m_goodp`, `LarsenShiftedCarmichael.p246m_exc`, `LarsenShiftedCarmichael.p246m_cong`, `LarsenShiftedCarmichael.p246m_fiber`, `LarsenShiftedCarmichael.p246m_member` |
| Proposition 4.1 (seeds for $a=\pm1$ and a target $b/m$, exponent $1/108$) | `LarsenShiftedCarmichael.prop_4_1_seeds` | Proved | `17a8dc51` | `72f5eb7c-39a3-4e5e-8622-6b49ac348ff0` | `LarsenShiftedCarmichael.p246f_general` |
| Lemma 5.1 (the residue $a_0$ and $\ell_0\equiv2\pmod4$) | `LarsenShiftedCarmichael.lemma_5_1_residue` | Proved | `83913df0` | `cccd1c4f-5275-4bc8-9df7-63f91b448ee8` | — |
| Theorem 1.3 (the pointwise step of its proof: a seed $N\ne1$ gives the $(a,b)$-Carmichael number $PN$) | `LarsenShiftedCarmichael.seed_to_carmichael` | Proved | `292ed3ca` | `7363626b-0ec1-4af8-8be4-7b46556719f1` | — |
| Theorem 1.3 from Proposition 4.1 (the deduction through the multiplier $P$) | `LarsenShiftedCarmichael.thm_1_3_from_prop_4_1` | Proved | `3e207d72` | `c05756db-a63b-437e-8f4e-4651b86ef8d8` | `LarsenShiftedCarmichael.lemma_5_1_residue`, `LarsenShiftedCarmichael.seed_to_carmichael`, `LarsenShiftedCarmichael.p246b_transfer` |
| Proposition 5.2 (Table 1: the 50 explicit multipliers) | `LarsenShiftedCarmichael.prop_5_2_table` | Proved | `f19f9960` | `7e301543-ae7f-4315-8920-b0ba1461ec6e` | — |
| Proposition 5.2 (no single prime is a multiplier for $(1,-1)$) | `LarsenShiftedCarmichael.prop_5_2_no_single_prime` | Proved | `01a797b0` | `6bad5a7f-6ad1-4580-84c4-92c8d4d6ef4c` | — |
| Lemma 5.4 (the large sieve inequality under Hypothesis 5.3) | `LarsenShiftedCarmichael.lemma_5_4_large_sieve` | Proved | `b2e25225` | `a8ff2257-9082-4269-858e-0c2fa191a9d4` | `LarsenShiftedCarmichael.p246c_card_chars`, `LarsenShiftedCarmichael.p246c_shift_data` |
| Proposition 5.5 (the deduction from Hypothesis 5.3 and the sieve counts) | `LarsenShiftedCarmichael.prop_5_5_core` | Proved | `7c8c65c2` | `31841e12-cca5-43a6-8e6c-50c6d6c3f7a9` | `LarsenShiftedCarmichael.lemma_5_4_large_sieve`, `LarsenShiftedCarmichael.p246c_card_chars`, `LarsenShiftedCarmichael.p246c_sum_chars`, `LarsenShiftedCarmichael.p246c_shift_data`, `LarsenShiftedCarmichael.p246c_pair_data`, `LarsenShiftedCarmichael.p246c_pair_basic`, `LarsenShiftedCarmichael.p246c_pair_order` |
| Proposition 5.5 (the sieve counts of its proof) | `LarsenShiftedCarmichael.prop_5_5_sieve_counts` | Proved | `e52f5e12` | `e64b7de9-83b9-425e-98df-47a4709cbddf` | `LarsenShiftedCarmichael.p246p_heart` |
| Proposition 5.5 (conditional: Hypothesis 5.3 gives a multiplier for every $b\in E$) | `LarsenShiftedCarmichael.prop_5_5` | Proved | `5a9fc453` | `b933a9a8-316d-433e-9efa-eec16c0076b8` | `LarsenShiftedCarmichael.prop_5_5_core`, `LarsenShiftedCarmichael.prop_5_5_sieve_counts`, `LarsenShiftedCarmichael.thm_1_3_from_prop_4_1`, `LarsenShiftedCarmichael.prop_4_1_seeds` |
| Theorem 1.6 (the pointwise step of (a): $p_0N$ is a Carmichael number $\equiv r\pmod m$) | `LarsenShiftedCarmichael.carmichael_class_step` | Proved | `4aceb4f8` | `22375acf-5f63-4770-942c-6f3dfe42bf6d` | — |
| Theorem 1.6 (the pointwise step of (b): $p_0N$ is a Lucas–Carmichael number $\equiv r\pmod m$) | `LarsenShiftedCarmichael.lucas_carmichael_class_step` | Proved | `cc6b57f3` | `00071239-3e6b-4c58-9d2f-e79c35b8598a` | — |
| Theorem 1.6 (a) from Proposition 4.1 (Carmichael numbers in every reduced class) | `LarsenShiftedCarmichael.thm_1_6_a_from_prop_4_1` | Proved | `bacde737` | `4f9d4440-9d97-442e-b7ee-5652766cbf62` | `LarsenShiftedCarmichael.carmichael_class_step`, `LarsenShiftedCarmichael.p246b_transfer` |
| Theorem 1.6 (b) from Proposition 4.1 (Lucas–Carmichael numbers in every reduced class) | `LarsenShiftedCarmichael.thm_1_6_b_from_prop_4_1` | Proved | `82cd01a7` | `7dcfaf89-a46c-436c-b4d9-49909c6efba2` | `LarsenShiftedCarmichael.lucas_carmichael_class_step`, `LarsenShiftedCarmichael.p246b_transfer` |
| Lemma 7.1 (the phase over a random $k$-subset) | `LarsenShiftedCarmichael.lemma_7_1_ksubset` | Proved | `0f988f63` | `26847b02-1173-4219-be76-1ad70ac067ef` | — |
| Lemma 7.2 (Jordan's inequality for a two-point average) | `LarsenShiftedCarmichael.lemma_7_2_jordan` | Proved | `271e4d32` | `f3e9dc46-4696-442a-b7dc-e3e717468b61` | — |
| Lemma 7.3 (dyadic pigeonhole for a mean square) | `LarsenShiftedCarmichael.lemma_7_3_dyadic` | Proved | `9b99b788` | `6592d5ca-e1fe-4e80-b1e0-608b2ac812bc` | — |
| Lemma 7.5 (a Janson-type lower tail) | `LarsenShiftedCarmichael.lemma_7_5_janson` | Proved | `d8fe9107` | `0e5d38c5-7da0-4735-930a-83d31f3545ec` | — |
| Theorem 1.5 from Proposition 4.1 (the case $(a,b,m)=(1,1,m_0)$) | `LarsenShiftedCarmichael.thm_1_5_from_prop_4_1` | Proved | `b86a988c` | `5d4fae39-6d02-4e84-8773-ad86eb9bba18` | — |
| Lemma 4.2 (Larsen's Lemma 2 for $dk-1$) | `LarsenShiftedCarmichael.lemma_4_2_minus` | Proved | `fa581554` | `5af497a0-3085-410e-a415-0bfd25b4d335` | `MathlibNt.SieveTheory.exists_actual_lowerRosser_jr_powerBudget`, `LarsenShiftedCarmichael.p246g_l2_sieve_lower`, `LarsenShiftedCarmichael.p246g_l2_rosser_cert`, `LarsenShiftedCarmichael.p246g_l2_jr_formula`, `LarsenShiftedCarmichael.p246g_l2_dim_one`, `LarsenShiftedCarmichael.p246g_l2_phi_facts`, `LarsenShiftedCarmichael.p246k_ap_sieve_minus` |
| Lemma 4.3 (Larsen's Lemma 3 for $dk-1$) | `LarsenShiftedCarmichael.lemma_4_3_minus` | Proved | `5fc463cf` | `e6a3e8e3-0af8-4062-a9d1-50ee7d6cf29c` | `HughesCSP.Paper.pollack_brun_upper_corrected`, `MertensTheorems.mertens_second` |
| Lemma 4.8 (a Davenport bound) | `LarsenShiftedCarmichael.lemma_4_8_davenport` | Proved | `da468cc0` | `3a735a5c-b523-4401-bbfe-645b224fce7b` | `HigherCarmichael.davenport_bound`, `LarsenShiftedCarmichael.p246e_agp_count` |
| Lemma 4.9 (Lemma 15 as a count) | `LarsenShiftedCarmichael.lemma_4_9_count` | Proved | `d9621c19` | `0026a156-80e9-4e46-948a-2cea77182b67` | — |
| Lemma 4.10 (the double count) | `LarsenShiftedCarmichael.lemma_4_10_double` | Proved | `a3b26330` | `7ab7e928-fe11-48c4-8f56-337d3c6459e5` | — |
| Lemma 4.11 (the scales step) | `LarsenShiftedCarmichael.lemma_4_11_scales` | Proved | `10842019` | `2baa2a0c-6201-4d5c-b736-123a93936966` | — |
| Lemma 9.1 (characters of $2$-power order at least $4$ on the target component) | `LarsenShiftedCarmichael.lemma_9_1_square_char` | Proved | `087c3079` | `d6d29164-ebfb-4efa-a7a8-75ccf2ed7e8e` | — |
| Proposition 9.2 (Larsen's Proposition 4 at an even target) | `LarsenShiftedCarmichael.prop_9_2_even_target` | Proved | `af980b77` | `ae02dc2c-bf9d-44aa-a3eb-792564b1f663` | `HigherCarmichael.davenport_bound`, `LarsenShiftedCarmichael.p246e_agp_count` |
| Lemma 9.4 (the residues of the multiplier) | `LarsenShiftedCarmichael.lemma_9_4_residues` | Proved | `880aa8d2` | `044c727e-7aa4-4e65-9977-8b490dd7acc4` | — |
| Lemma 9.5 (split primes in shifted primes) | `LarsenShiftedCarmichael.lemma_9_5_split` | Proved | `4e07d3e1` | `4532574b-7e95-4580-9448-717cc06bb090` | `LarsenShiftedCarmichael.p246s_sifted_lower`, `LarsenShiftedCarmichael.p246s_parity`, `LarsenShiftedCarmichael.p246s_square_count`, `LarsenShiftedCarmichael.p246s_two_inert` |
| Lemma 9.6 (Lemma 18 with a square target) | `LarsenShiftedCarmichael.lemma_9_6_square_multiplier` | Proved | `b69bca40` | `149ddbed-985e-4736-a642-75be927af429` | `LarsenShiftedCarmichael.lemma_9_4_residues`, `LarsenShiftedCarmichael.p246y_primes`, `LarsenShiftedCarmichael.p246y_class`, `LarsenShiftedCarmichael.p246y_lastprime`, `LarsenShiftedCarmichael.p246y_verify` |
| Larsen's Lemmas 16 and 17 (each condition of (9.8) on its own) | `LarsenShiftedCarmichael.larsen_lemma_16_17` | Proved | `df0f11a8` | `eefbcde6-0dab-4d05-ad84-afca909fb11c` | — |
| Lemma 9.7 (a third reduction) | `LarsenShiftedCarmichael.lemma_9_7_third` | Proved | `131d9c2c` | `7d840512-f603-451a-90c9-65df8d8eb052` | — |
| Theorem 1.8 from Theorem 1.7 and Lemma 9.6 | `LarsenShiftedCarmichael.thm_1_8_from_route` | Proved | `b400c9f2` | `044cfc63-f8f4-4d43-877a-ded74dddde50` | `LarsenShiftedCarmichael.larsen_lemma_16_17`, `LarsenShiftedCarmichael.lemma_9_7_third`, `LarsenShiftedCarmichael.lemma_9_9_from_prop1`, `LarsenShiftedCarmichael.p246w_class`, `LarsenShiftedCarmichael.p246w_witness` |
| Erdős's theorem (input to Corollary 1.9(b)) | `LarsenShiftedCarmichael.erdos_coprime_products` | Proved | `2d2d9758` | `9f3cc073-17d6-4b26-a68c-82b382d876f2` | `LarsenShiftedCarmichael.p246q_key` |
| Corollary 1.9 from Theorem 1.8 and Erdős's theorem | `LarsenShiftedCarmichael.cor_1_9_from_thm_1_8` | Proved | `e88ae758` | `796dc903-98ed-469c-8e11-4bc3cff4b434` | — |
| Corollary 1.9 (Larsen's abstract claim and his Theorem 2, exponent $1/108$) | `LarsenShiftedCarmichael.cor_1_9` | Proved | `0cb57657` | `d21885d4-843d-463e-9c63-4dd1ece067b7` | `LarsenShiftedCarmichael.thm_1_8`, `LarsenShiftedCarmichael.erdos_coprime_products`, `LarsenShiftedCarmichael.cor_1_9_from_thm_1_8` |
| Lemma 9.9 from Theorems 1.5 and 1.7 | `LarsenShiftedCarmichael.lemma_9_9_from_prop1` | Proved | `03bd68cd` | `c4ff33dc-24f1-4f20-8189-1a9dc30b5ff5` | — |
| Lemma 9.9 (the witness lemma) | `LarsenShiftedCarmichael.lemma_9_9_witness` | Proved | `b9b2cbc4` | `b7fed4f1-14ac-49bb-9553-464e62822738` | `LarsenShiftedCarmichael.thm_1_5`, `LarsenShiftedCarmichael.thm_1_7`, `LarsenShiftedCarmichael.lemma_9_9_from_prop1` |
| Corollary 1.10 from Theorem 1.5 | `LarsenShiftedCarmichael.cor_1_10_from_prop1` | Proved | `4813a395` | `2053c7ed-76d5-4b21-9c4a-352f36bf37df` | `LarsenShiftedCarmichael.lemma_9_9_from_prop1` |
| Corollary 1.10 (one Carmichael number in a progression gives many) | `LarsenShiftedCarmichael.cor_1_10` | Proved | `2705a8da` | `656c5f13-c0da-46d0-b84c-a11fd3849500` | `LarsenShiftedCarmichael.thm_1_5`, `LarsenShiftedCarmichael.cor_1_10_from_prop1` |
| Lemma 5.1 for square multipliers (the residue $a_0$) | `LarsenShiftedCarmichael.residue_sq` | Proved | `cb39bdb7` | `3e2592ca-d33d-476d-a0d8-c1cff4f1fa4d` | — |
| Theorem 1.3, last step, for square multipliers (seeds give $(a,b)$-Carmichael numbers) | `LarsenShiftedCarmichael.seed_to_carmichael_sq` | Proved | `27048dc6` | `b169b9bf-01fa-44ee-be75-5dd2f462f259` | — |
| Theorem 1.3 for square multipliers | `LarsenShiftedCarmichael.thm_1_3_sq` | Proved | `ce8f2ad8` | `3f2e4f7c-a3cd-4ca9-a242-41a414a35d66` | `LarsenShiftedCarmichael.residue_sq`, `LarsenShiftedCarmichael.seed_to_carmichael_sq`, `LarsenShiftedCarmichael.p246b_transfer`, `LarsenShiftedCarmichael.p246f_general` |
| Lemma 9.5 for $p+1$ (split primes in $(p+1)/2$) | `LarsenShiftedCarmichael.lemma_9_5_split_minus` | Proved | `fdcbbda4` | `7d21703e-b118-44d5-9f90-7bc70e0e41ab` | `LarsenShiftedCarmichael.p246j_sifted_lower`, `LarsenShiftedCarmichael.p246j_parity`, `LarsenShiftedCarmichael.p246j_square_count`, `LarsenShiftedCarmichael.p246j_two_inert` |
| A square multiplier for every $b\in E$, without Hypothesis 5.3 (in place of Proposition 5.5) | `LarsenShiftedCarmichael.square_multiplier_E` | Proved | `5873dcc0` | `99d177ef-c5ab-4e72-9156-979f624189b5` | `LarsenShiftedCarmichael.p246j_sqmult_a`, `LarsenShiftedCarmichael.p246j_sqmult_b`, `LarsenShiftedCarmichael.p246j_sqmult_c`, `LarsenShiftedCarmichael.p246j_sqmult_d` |
| Theorem 1.3 (the count for odd $b$ with an admissible multiplier) | `LarsenShiftedCarmichael.thm_1_3` | Proved | `b5bf93b3` | `39774a14-2fb8-4306-94b0-6cd0fd881ebc` | `LarsenShiftedCarmichael.thm_1_3_from_prop_4_1`, `LarsenShiftedCarmichael.prop_4_1_seeds` |
| Theorem 1.5 (Larsen's Proposition 1 with the exponent $1/108$, for $4\nmid\ell_0$) | `LarsenShiftedCarmichael.thm_1_5` | Proved | `80c468ea` | `81dcb74c-d920-4c0e-ab29-d414fc86828e` | `LarsenShiftedCarmichael.thm_1_5_from_prop_4_1`, `LarsenShiftedCarmichael.prop_4_1_seeds` |
| Lucas–Carmichael compatibility is necessary (the analogue of Larsen's incompatible progressions) | `LarsenShiftedCarmichael.lc_necessity` | Proved | `2d9e1506` | `2453d4a3-5091-4cdf-8b25-2a08910c1c57` | — |
| Lucas–Carmichael analogue of Lemma 9.9 (the witness lemma) | `LarsenShiftedCarmichael.lc_witness` | Proved | `d2771023` | `aeb2e647-dbb7-480c-a47b-fb39f147d6b0` | `LarsenShiftedCarmichael.p246f_general` |
| Lucas–Carmichael analogue of Lemma 9.9, odd-order case, from Proposition 4.1 | `LarsenShiftedCarmichael.lc_witness_odd_from_seeds` | Proved | `61440cb6` | `e7fc6ad4-6441-4d59-b07f-daddf75e9663` | — |
| Lucas–Carmichael analogue of Corollary 1.10, from Proposition 4.1 | `LarsenShiftedCarmichael.cor_lc_one_from_seeds` | Proved | `adb99a18` | `1890903d-32ae-4eb0-b897-be8055203b6d` | `LarsenShiftedCarmichael.lc_witness_odd_from_seeds` |
| Lucas–Carmichael analogue of Corollary 1.10 (one in a progression gives many; divisors) | `LarsenShiftedCarmichael.cor_lc_one` | Proved | `78205dd0` | `9ecda205-a354-47fc-9910-3eb33e825d99` | `LarsenShiftedCarmichael.cor_lc_one_from_seeds`, `LarsenShiftedCarmichael.prop_4_1_seeds` |
| Lucas–Carmichael analogue of Lemma 9.4 (the residues of the multiplier) | `LarsenShiftedCarmichael.lemma_lc_residues` | Proved | `f8cd6538` | `e63b3bc1-9938-4d64-bcf2-eb69365d29a1` | — |
| Lucas–Carmichael analogue of Lemma 9.6 (a multiplier with a square target) | `LarsenShiftedCarmichael.lemma_lc_square_multiplier` | Proved | `8b061875` | `0a77b153-5784-47d7-a8f1-0faa814d605c` | `LarsenShiftedCarmichael.lemma_lc_residues`, `LarsenShiftedCarmichael.p246a_lc_prime`, `LarsenShiftedCarmichael.p246a_lc_cls`, `LarsenShiftedCarmichael.p246j_lastprime_minus`, `LarsenShiftedCarmichael.p246y_sqmod` |
| Lucas–Carmichael analogue of Lemma 9.7 (a reduction to a class with $t\equiv1\pmod{12}$) | `LarsenShiftedCarmichael.lc_reduction` | Proved | `6df5dd31` | `23a2fa87-6bdb-4db5-98ea-b5293888f3bd` | `LarsenShiftedCarmichael.p246a_lc_resid`, `LarsenShiftedCarmichael.p246a_lc_extend`, `LarsenShiftedCarmichael.p246a_lc_dirichlet`, `LarsenShiftedCarmichael.p246a_lc_final` |
| Lucas–Carmichael analogue of Theorem 1.8, from its route | `LarsenShiftedCarmichael.thm_lc_from_route` | Proved | `9b3b67aa` | `896d7caa-f777-437c-ab74-db35671e07c6` | `LarsenShiftedCarmichael.lc_witness`, `LarsenShiftedCarmichael.lc_reduction` |
| Lucas–Carmichael analogue of Larsen's compatibility criterion: a progression contains a Lucas–Carmichael number if and only if it is LC compatible | `LarsenShiftedCarmichael.thm_lc_iff` | Proved | `02e89bda` | `3c5f633f-7034-482c-a891-8afdd7c6c541` | `LarsenShiftedCarmichael.lc_necessity`, `LarsenShiftedCarmichael.thm_lc_compat` |
| Lucas–Carmichael analogue of Corollary 1.9 (a) (divisible by $d$ when $d$ is squarefree with $(d,2\lambda_+(d))=1$) | `LarsenShiftedCarmichael.cor_lc_divisor` | Proved | `0ab3e862` | `0b3bfcd9-294e-4818-a794-318d361231ab` | `LarsenShiftedCarmichael.thm_lc_compat` |
| Theorem 1.6 (Carmichael and Lucas–Carmichael numbers in every reduced class) | `LarsenShiftedCarmichael.thm_1_6` | Proved | `8fff4ce1` | `cf66fa74-8a81-4ef8-82b3-1562ecf57558` | `LarsenShiftedCarmichael.thm_1_6_a_from_prop_4_1`, `LarsenShiftedCarmichael.thm_1_6_b_from_prop_4_1`, `LarsenShiftedCarmichael.prop_4_1_seeds` |
| Remark 9.14 ($4\mid\ell_0$ when $bP^{-1}$ is a square modulo $M_P$ without odd order) | `LarsenShiftedCarmichael.residue_sq_four` | Proved | `3e862f75` | `47f3e4c1-640d-4d8b-a80e-796aea59cbd0` | — |
| Erdős's construction for $p+1$ (odd squarefree $Q$ prime to $\prod_{p\mid Q}(p+1)$, $\varphi(Q)/Q$ arbitrarily small) | `LarsenShiftedCarmichael.erdos_coprime_products_plus` | Proved | `36787dc1` | `b3089dc5-7459-4bdc-82a0-251b00c795a2` | `LarsenShiftedCarmichael.p246q_plus_key` |
| Lucas–Carmichael analogue of Corollary 1.9 (b) ($\liminf\varphi(n)/n=0$) | `LarsenShiftedCarmichael.cor_lc_liminf` | Proved | `cf598fe4` | `f8da160e-bbd0-4ec7-92d1-26342af924b0` | `LarsenShiftedCarmichael.cor_lc_divisor`, `LarsenShiftedCarmichael.erdos_coprime_products_plus` |
| $(a,b)$-compatibility is necessary (the analogue of Larsen's incompatible progressions) | `LarsenShiftedCarmichael.ab_necessity` | Proved | `e0cd4ae1` | `9204b557-89e6-4958-aede-e9266c413bce` | — |
| $(a,b)$-analogue of Lemma 9.9 (the witness lemma) | `LarsenShiftedCarmichael.ab_witness` | Proved | `86fb8a9e` | `793536ee-e82f-4584-b98d-cee7529c635d` | `LarsenShiftedCarmichael.p246f_general` |
| $(a,b)$-analogue of Lemma 9.9, odd-order case, from Proposition 4.1 | `LarsenShiftedCarmichael.ab_witness_odd_from_seeds` | Proved | `9cd379f8` | `6271ec8d-c029-4497-aadb-335367bb6252` | — |
| $(a,b)$-analogue of Corollary 1.10 (one in a progression gives many; divisors) | `LarsenShiftedCarmichael.cor_ab_one` | Proved | `74df3359` | `7fe0cdf2-f2e1-4290-ab49-6158cde53e13` | `LarsenShiftedCarmichael.ab_witness_odd_from_seeds`, `LarsenShiftedCarmichael.prop_4_1_seeds` |
| $(a,b)$-analogue of Lemma 9.7 (a reduction to a class satisfying (★)) | `LarsenShiftedCarmichael.ab_reduction` | Proved | `a09ce5ba` | `7e86ec81-bd0d-451c-8e7c-92c39cdc9873` | `LarsenShiftedCarmichael.p246b_ab1_red_minus`, `LarsenShiftedCarmichael.p246b_ab1_red_plus` |
| $(a,b)$-analogue of Lemma 9.6 (a multiplier with a square target) | `LarsenShiftedCarmichael.ab_square_multiplier` | Proved | `8b796d0b` | `c926c609-1fa0-4cce-8244-4d43aa749e58` | `LarsenShiftedCarmichael.p246b_ab1_mult_plus`, `LarsenShiftedCarmichael.p246b_ab1_mult_minus` |
| $(a,b)$-analogue of Theorem 1.8, from its route | `LarsenShiftedCarmichael.thm_ab_from_route` | Proved | `bf06e643` | `1e325abf-2dea-4f79-8b76-5652a2f3cc6a` | `LarsenShiftedCarmichael.ab_witness`, `LarsenShiftedCarmichael.ab_reduction` |
| $(a,b)$-analogue of Larsen's compatibility criterion (one, compatible, many) | `LarsenShiftedCarmichael.thm_ab_iff` | Proved | `45719194` | `3714b1d3-7627-4c12-8a50-5996d07a928a` | `LarsenShiftedCarmichael.ab_necessity`, `LarsenShiftedCarmichael.thm_ab_compat` |
| $(a,b)$-analogue of Corollary 1.9 (a) (divisible by $d$, as an equivalence) | `LarsenShiftedCarmichael.cor_ab_divisor` | Proved | `0b2296a9` | `0c1b55d7-8275-4944-b83b-05bdf5c815b4` | `LarsenShiftedCarmichael.thm_ab_iff`, `LarsenShiftedCarmichael.thm_ab_compat` |
| $(a,b)$-analogue of Theorem 1.6 (every reduced class, exactly when $a=1$, $b\equiv\pm1$ or $a=-1$, $b\equiv-1\pmod{12}$) | `LarsenShiftedCarmichael.cor_ab_reduced` | Proved | `ed7cee5c` | `0aac4ac4-7d1c-4dcb-aa4c-257d7567eef5` | `LarsenShiftedCarmichael.thm_ab_iff`, `LarsenShiftedCarmichael.thm_ab_compat` |
| $(a,b)$-compatibility at $(1,1)$ is Larsen's compatibility | `LarsenShiftedCarmichael.ab_compat_one_one` | Proved | `1970e3f9` | `e90c7a6b-48c8-45af-bd31-1304c38cbe0d` | — |
| $(a,b)$-compatibility at $(-1,-1)$ is LC compatibility | `LarsenShiftedCarmichael.ab_compat_minus_minus` | Proved | `c59f5c4c` | `72262d3a-d9a3-4933-b7da-77132d510435` | — |
| $(a,b)$ count specialisations (Theorems 1.3 and 1.8, Lucas–Carmichael) | `LarsenShiftedCarmichael.ab_count_specialise` | Proved | `42b0f8b4` | `8e38b7e2-8331-4741-be50-b7f8bdf18636` | — |
| Lucas–Carmichael analogue of Theorem 1.8 (every LC compatible progression) | `LarsenShiftedCarmichael.thm_lc_compat` | Proved | `cacad798` | `dad768a6-ef0a-4ee2-af57-33afc573a3a2` | `LarsenShiftedCarmichael.thm_lc_from_route`, `LarsenShiftedCarmichael.lemma_lc_square_multiplier` |

## Helper theorems (proof steps and parts of longer proofs)

| Item | Lean name | Status | Theorem id | Submission used | Platform theorems it imports |
|---|---|---|---|---|---|
| helper | `LarsenShiftedCarmichael.p246a_lc_class` | Proved | `5e17165e` | `434799c8-14f4-4071-a9f6-6227d4565116` | — |
| helper | `LarsenShiftedCarmichael.p246a_lc_cls` | Proved | `68c8d924` | `93cb76d5-6434-474b-bbd3-db7e01833914` | — |
| helper | `LarsenShiftedCarmichael.p246a_lc_dirichlet` | Proved | `d206612d` | `f84ac112-2859-4a11-8273-54c40702246c` | — |
| helper | `LarsenShiftedCarmichael.p246a_lc_extend` | Proved | `4029ed86` | `97271ea3-0968-43ca-ae85-1d46e60ed1ce` | — |
| helper | `LarsenShiftedCarmichael.p246a_lc_final` | Proved | `bcc1b727` | `755000b3-a6c7-40e3-970a-e36658d2aae3` | `LarsenShiftedCarmichael.p246a_lc_class` |
| helper | `LarsenShiftedCarmichael.p246a_lc_prime` | Proved | `4c3f41eb` | `1ac55b49-52ab-48b5-bf44-3c8a20401728` | — |
| helper | `LarsenShiftedCarmichael.p246a_lc_resid` | Proved | `f7388733` | `861655b9-37e2-42a8-90ce-77ed3b0ff5c8` | — |
| helper | `LarsenShiftedCarmichael.p246b_ab1_class` | Proved | `e20faef3` | `a05b25f7-fa47-44c0-9b86-80ec0f00e321` | — |
| helper | `LarsenShiftedCarmichael.p246b_ab1_cls_minus` | Proved | `d22dc617` | `de58cf8e-8527-4282-8151-fb13262aa5e5` | — |
| helper | `LarsenShiftedCarmichael.p246b_ab1_cls_plus` | Proved | `8120be28` | `aba32429-c552-45a9-9769-1194f54ccd9a` | — |
| helper | `LarsenShiftedCarmichael.p246b_ab1_dir` | Proved | `31177d60` | `f3da1794-6bb2-4f56-a189-79fa9d37f1a9` | — |
| helper | `LarsenShiftedCarmichael.p246b_ab1_extend` | Proved | `e3573f09` | `ad17acc2-aefb-410a-99f0-3adb0fefadc3` | — |
| helper | `LarsenShiftedCarmichael.p246b_ab1_final` | Proved | `e22c1a7c` | `89aa5c7d-cba0-41aa-a455-3dce0493d084` | `LarsenShiftedCarmichael.p246b_ab1_class` |
| helper | `LarsenShiftedCarmichael.p246b_ab1_mult_minus` | Proved | `7e25c9be` | `ca796900-1f23-4d40-8762-c83664127f64` | `LarsenShiftedCarmichael.lemma_lc_residues`, `LarsenShiftedCarmichael.p246a_lc_prime`, `LarsenShiftedCarmichael.p246b_ab1_cls_minus`, `LarsenShiftedCarmichael.p246j_lastprime_minus`, `LarsenShiftedCarmichael.p246y_sqmod` |
| helper | `LarsenShiftedCarmichael.p246b_ab1_mult_plus` | Proved | `a83709dd` | `80138dfa-7e39-4f33-80f6-6a3481b0e6cf` | `LarsenShiftedCarmichael.lemma_9_4_residues`, `LarsenShiftedCarmichael.p246y_primes`, `LarsenShiftedCarmichael.p246b_ab1_cls_plus`, `LarsenShiftedCarmichael.p246y_lastprime`, `LarsenShiftedCarmichael.p246y_sqmod` |
| helper | `LarsenShiftedCarmichael.p246b_ab1_red_minus` | Proved | `4f595d32` | `44a9ce41-faec-41bf-a6ff-977d5205137d` | `LarsenShiftedCarmichael.p246b_ab1_resid`, `LarsenShiftedCarmichael.p246b_ab1_extend`, `LarsenShiftedCarmichael.p246b_ab1_dir`, `LarsenShiftedCarmichael.p246b_ab1_final` |
| helper | `LarsenShiftedCarmichael.p246b_ab1_red_plus` | Proved | `a19f8c73` | `42d773e0-585f-4ec3-83d6-aab82e873ac0` | `LarsenShiftedCarmichael.p246b_ab1_resid`, `LarsenShiftedCarmichael.p246b_ab1_extend`, `LarsenShiftedCarmichael.p246b_ab1_dir`, `LarsenShiftedCarmichael.p246b_ab1_final` |
| helper | `LarsenShiftedCarmichael.p246b_ab1_resid` | Proved | `c6ac83bf` | `0eed3524-6b91-489d-81bd-84dc30a54a78` | — |
| helper | `LarsenShiftedCarmichael.p246b_transfer` | Proved | `e6ef4c1f` | `4932ba75-0ff6-4425-86ad-f1670d5c3fa6` | — |
| helper | `LarsenShiftedCarmichael.p246c_card_chars` | Proved | `91fa1698` | `6a72927d-56b0-44d1-92ff-e3b555db09b9` | — |
| helper | `LarsenShiftedCarmichael.p246c_modulus` | Proved | `5a2a7a93` | `353098b4-abd5-472a-9790-78b42855538c` | — |
| helper | `LarsenShiftedCarmichael.p246c_pair_basic` | Proved | `d1e7bad7` | `2c2524a6-e007-48e9-a113-9d406ad0dc6e` | `LarsenShiftedCarmichael.p246c_pair_data`, `LarsenShiftedCarmichael.p246c_pair_coprime` |
| helper | `LarsenShiftedCarmichael.p246c_pair_coprime` | Proved | `07214552` | `48a63663-fc45-48f0-bc89-9c154fe2e1e9` | `LarsenShiftedCarmichael.p246c_modulus`, `LarsenShiftedCarmichael.p246c_pair_data` |
| helper | `LarsenShiftedCarmichael.p246c_pair_data` | Proved | `3377e8b2` | `ed51e525-d4dd-4da4-91ac-6316ed7660e1` | `LarsenShiftedCarmichael.p246c_shift_data` |
| helper | `LarsenShiftedCarmichael.p246c_pair_order` | Proved | `877b7f7f` | `8c2691e9-3523-402f-9ea3-1e50843a62c8` | `LarsenShiftedCarmichael.p246c_modulus`, `LarsenShiftedCarmichael.p246c_pair_data`, `LarsenShiftedCarmichael.p246c_pair_coprime` |
| helper | `LarsenShiftedCarmichael.p246c_shift_data` | Proved | `b8edbaa6` | `701cf370-2245-48be-8faf-fe141037b100` | — |
| helper | `LarsenShiftedCarmichael.p246c_sum_chars` | Proved | `958d508f` | `3ab2fb1e-f825-4213-bab1-8a8d3c1493db` | — |
| helper | `LarsenShiftedCarmichael.p246d_choice` | Proved | `acd4b078` | `60875538-ea3d-4fea-9043-71db2f264727` | `LinearSetReconciliation327.Main.lemma_4_1` |
| helper | `LarsenShiftedCarmichael.p246d_hoeff` | Proved | `2944e65f` | `6b3f86f0-e40c-4efd-ba6f-982af71cbb15` | — |
| helper | `LarsenShiftedCarmichael.p246d_pieces` | Proved | `ab1b029f` | `2252cb7c-3381-4236-baa9-95efe2e5849c` | `LarsenShiftedCarmichael.p246d_hoeff`, `LarsenShiftedCarmichael.p246d_products` |
| helper | `LarsenShiftedCarmichael.p246d_pool` | Proved | `68e49019` | `ebde5cd6-bb96-44fb-af3e-a1954c1dd287` | `LarsenShiftedCarmichael.p246d_choice`, `LarsenShiftedCarmichael.p246d_pieces` |
| helper | `LarsenShiftedCarmichael.p246d_products` | Proved | `95b69511` | `26364cf7-c42e-46e0-8b1c-e5a732526810` | `HigherCarmichael.davenport_bound`, `LarsenShiftedCarmichael.p246e_agp_count` |
| helper | `LarsenShiftedCarmichael.p246e_agp_count` | Proved | `7de9d008` | `708880ae-cfd2-435f-ba79-e04b1d18e9d0` | — |
| helper | `LarsenShiftedCarmichael.p246f_abscount` | Proved | `242c841e` | `7a89f39a-bda8-4d22-982b-2cfe51fcbcdc` | `LarsenShiftedCarmichael.p246x_f12a`, `LarsenShiftedCarmichael.lemma_4_9_count`, `LarsenShiftedCarmichael.lemma_4_10_double`, `LarsenShiftedCarmichael.p246d_hoeff` |
| helper | `LarsenShiftedCarmichael.p246f_assemble` | Proved | `8924baf0` | `79bf2870-5de0-4fbc-85a7-0968146ea311` | — |
| helper | `LarsenShiftedCarmichael.p246f_at_scale` | Proved | `8188572a` | `5f432c4d-6cf9-4e5d-9c38-9dc358ac4352` | `LarsenShiftedCarmichael.p246f_config`, `LarsenShiftedCarmichael.p246f_numpool`, `LarsenShiftedCarmichael.p246f_numfinal`, `LarsenShiftedCarmichael.p246f_numscale`, `LarsenShiftedCarmichael.p246f_poolcount`, `LarsenShiftedCarmichael.p246f_assemble` |
| helper | `LarsenShiftedCarmichael.p246f_badsets` | Proved | `b61e196f` | `d7408ac1-800d-4206-bec8-46ff53c68a69` | `LarsenShiftedCarmichael.p246f_ncsmall`, `LarsenShiftedCarmichael.p246x_cover`, `LarsenShiftedCarmichael.p246z_lemma_4_6` |
| helper | `LarsenShiftedCarmichael.p246f_config` | Proved | `f9dcd105` | `bbeaa2ee-a4b9-4ec8-af67-3c4704085798` | `LarsenShiftedCarmichael.p246f_stage2`, `LarsenShiftedCarmichael.p246r_moduli`, `LarsenShiftedCarmichael.p246u_cofactors`, `LarsenShiftedCarmichael.lemma_3_1_targets`, `LarsenShiftedCarmichael.larsen_lemma_6`, `LarsenShiftedCarmichael.p246v_prop_6_1`, `LarsenShiftedCarmichael.p246f_lam`, `LarsenShiftedCarmichael.p246f_sizes_y` |
| helper | `LarsenShiftedCarmichael.p246f_count` | Proved | `81e4e724` | `9b5de2aa-8359-41b0-ad9e-766e1780795d` | `LarsenShiftedCarmichael.p246f_at_scale`, `LarsenShiftedCarmichael.p246f_dense`, `LarsenShiftedCarmichael.lemma_4_11_scales` |
| helper | `LarsenShiftedCarmichael.p246f_dense` | Proved | `f7e753a7` | `c30b7546-4365-445e-9216-f4295bd833de` | — |
| helper | `LarsenShiftedCarmichael.p246f_divcount` | Proved | `7c8ffc61` | `e57cdb91-71df-4dd8-ad2d-20d9a7635550` | — |
| helper | `LarsenShiftedCarmichael.p246f_expchoice` | Proved | `6285107a` | `3634121b-8cfb-490d-9780-ae8392d03572` | — |
| helper | `LarsenShiftedCarmichael.p246f_general` | Proved | `6c2f7205` | `b2d15b81-1074-4c36-94e0-c31cd3ffffa9` | `LarsenShiftedCarmichael.p246f_count`, `LarsenShiftedCarmichael.p246f_expchoice` |
| helper | `LarsenShiftedCarmichael.p246f_lam` | Proved | `3a7ca00d` | `3fadaf80-c8ec-4965-9e5e-51c76b5bab3d` | — |
| helper | `LarsenShiftedCarmichael.p246f_ncgap` | Proved | `851a6b7b` | `c5f33c25-2605-4a04-b20d-528c9b2ce629` | — |
| helper | `LarsenShiftedCarmichael.p246f_ncsmall` | Proved | `82c8776c` | `c812c513-3401-40a2-9f46-81aa39a065ac` | `LarsenShiftedCarmichael.p246n_localize`, `LarsenShiftedCarmichael.p246n_data_count`, `LarsenShiftedCarmichael.p246n_amplify`, `LarsenShiftedCarmichael.p246n_sieve`, `LarsenShiftedCarmichael.p246n_tau_sum`, `LarsenShiftedCarmichael.p246n_offdiag`, `LarsenShiftedCarmichael.p246n_window` |
| helper | `LarsenShiftedCarmichael.p246f_numfinal` | Proved | `50070f04` | `2770d229-f1b9-498e-8440-16cfbdef2016` | — |
| helper | `LarsenShiftedCarmichael.p246f_numpool` | Proved | `2157fc34` | `81cab853-7ecb-4b11-95b7-56d545d92605` | — |
| helper | `LarsenShiftedCarmichael.p246f_numscale` | Proved | `c02efbe7` | `05191d65-cf1a-4db2-9d33-1f3588c2d2aa` | — |
| helper | `LarsenShiftedCarmichael.p246f_pair` | Proved | `aa481e79` | `1c515105-8029-41aa-a51d-c46195ed7fbe` | — |
| helper | `LarsenShiftedCarmichael.p246f_piece` | Proved | `347c5c35` | `38cb5de6-7eb0-4701-8f0d-48dc593a2400` | `LarsenShiftedCarmichael.p246d_pool` |
| helper | `LarsenShiftedCarmichael.p246f_poolcount` | Proved | `11412847` | `fbc3c4a2-70de-4fc5-b479-d3e732e63372` | `LarsenShiftedCarmichael.p246f_abscount`, `LarsenShiftedCarmichael.lemma_4_8_davenport`, `LarsenShiftedCarmichael.p246x_cover_units` |
| helper | `LarsenShiftedCarmichael.p246f_poolprops` | Proved | `385cfe47` | `5c10b4ab-abb9-441a-b51c-3b944f820a4f` | — |
| helper | `LarsenShiftedCarmichael.p246f_sizes_cfg` | Proved | `746c6c93` | `e80013c0-663f-415b-8bb5-19ee1b895ea2` | `LarsenShiftedCarmichael.p246f_sizes_y`, `LarsenShiftedCarmichael.p246f_sizes_lam`, `LarsenShiftedCarmichael.p246f_sizes_j` |
| helper | `LarsenShiftedCarmichael.p246f_sizes_j` | Proved | `9f48f606` | `4a76d1e7-ad1f-42de-97f6-94646af02c2e` | — |
| helper | `LarsenShiftedCarmichael.p246f_sizes_lam` | Proved | `939ea51e` | `6287bea2-3c56-486f-9712-51d8512a302d` | — |
| helper | `LarsenShiftedCarmichael.p246f_sizes_x` | Proved | `61468963` | `5feb2c37-6c32-4b4d-bd6b-274ad5a23ebf` | — |
| helper | `LarsenShiftedCarmichael.p246f_sizes_y` | Proved | `d650bb76` | `ef4d3fbf-fde6-4f76-bd28-c228cad1da64` | — |
| helper | `LarsenShiftedCarmichael.p246f_square` | Proved | `c68fd0d5` | `96bdc600-850d-4979-aeb8-58025cb90568` | — |
| helper | `LarsenShiftedCarmichael.p246f_stage2` | Proved | `7d324dee` | `7c915b2c-17d8-4750-92f8-2c12f778ac87` | `LarsenShiftedCarmichael.p246f_piece`, `LarsenShiftedCarmichael.p246f_badsets`, `LarsenShiftedCarmichael.p246f_pair`, `LarsenShiftedCarmichael.p246f_square`, `LarsenShiftedCarmichael.p246f_lam`, `LarsenShiftedCarmichael.p246f_ncgap`, `LarsenShiftedCarmichael.p246f_zerosum`, `LarsenShiftedCarmichael.p246f_poolprops`, `LarsenShiftedCarmichael.p246f_divcount`, `LarsenShiftedCarmichael.p246f_sizes_cfg`, `LarsenShiftedCarmichael.p246f_sizes_x`, `LarsenShiftedCarmichael.p246z_two_part` |
| helper | `LarsenShiftedCarmichael.p246f_zerosum` | Proved | `f778e736` | `152bad85-89ef-4267-a869-c1eefbcaf948` | `LarsenShiftedCarmichael.p246z_zero_sum_piece`, `LarsenShiftedCarmichael.lemma_4_8_davenport` |
| helper | `LarsenShiftedCarmichael.p246g_l2_ap_sieve` | Proved | `e07fd86e` | `e6bb6c21-0a69-4f9d-bdc6-d4a11b3bfda3` | `LarsenShiftedCarmichael.p246g_l2_class_exists`, `LarsenShiftedCarmichael.p246g_l2_phi_facts` |
| helper | `LarsenShiftedCarmichael.p246g_l2_class_exists` | Proved | `84011384` | `2e5d272b-864c-42f6-bd25-f4753a11e6ad` | — |
| helper | `LarsenShiftedCarmichael.p246g_l2_dim_one` | Proved | `24b9c6ad` | `8f1ddd84-0ad5-42cf-8f64-94c78c6187ba` | `MertensTheorems.mertens_second` |
| helper | `LarsenShiftedCarmichael.p246g_l2_jr_formula` | Proved | `983acd17` | `46d489b8-940e-4731-bd28-b995c33ce906` | — |
| helper | `LarsenShiftedCarmichael.p246g_l2_phi_facts` | Proved | `ae234f99` | `5a22530d-6e88-4572-8f29-049b6215d73a` | — |
| helper | `LarsenShiftedCarmichael.p246g_l2_rosser_cert` | Proved | `71c2e225` | `b4ad2495-162b-4872-a71e-c0c04c01508b` | — |
| helper | `LarsenShiftedCarmichael.p246g_l2_sieve_lower` | Proved | `58459528` | `a41e7529-c68f-4f62-96cb-61d55cb8e9c1` | — |
| helper | `LarsenShiftedCarmichael.p246h_rosser_cert_half` | Proved | `cb903757` | `eb69a218-5bf0-4776-8284-37b5841fb04c` | — |
| helper | `LarsenShiftedCarmichael.p246h_sieve_lower_half` | Proved | `9f966d3b` | `d0b1851c-3a64-42ac-9516-f0129d54a4dc` | `LarsenShiftedCarmichael.p246g_l2_sieve_lower`, `LarsenShiftedCarmichael.p246h_rosser_cert_half` |
| helper | `LarsenShiftedCarmichael.p246i_abel` | Proved | `cfd276b4` | `806c8b64-95af-4463-9d9e-05f266880856` | — |
| helper | `LarsenShiftedCarmichael.p246i_contin` | Proved | `c5aba2f6` | `d3e913d9-2e66-43ab-8757-c9bc9564752e` | `NumberField.exists_completedDedekindZeta_package` |
| helper | `LarsenShiftedCarmichael.p246i_gdecay` | Proved | `924690fa` | `9abd067b-1f9e-4a5f-930d-128a4f7b2e65` | `Complex.gamma_ratio_fixed_shift_vertical_bound`, `Complex.exists_forall_norm_Gamma_le_mul_exp_and_exp_le_mul_norm_Gamma_of_re_mem_Icc_of_one_le_abs_im`, `PhragmenLindelof.exists_norm_le_mul_one_add_abs_im_rpow_of_vertical_strip` |
| helper | `LarsenShiftedCarmichael.p246i_gint` | Proved | `07e77c91` | `a0bef891-c533-4814-8b22-a6abc05400ba` | `Complex.gamma_ratio_fixed_shift_vertical_bound` |
| helper | `LarsenShiftedCarmichael.p246i_growth` | Proved | `93015652` | `882969b1-37f7-4d20-8737-68e1f393324b` | `NumberField.exists_norm_sub_one_mul_dedekindZeta_continuation_le_mul_exp_mul_im_sq`, `PhragmenLindelof.exists_norm_le_mul_one_add_abs_im_rpow_of_vertical_strip`, `Complex.gamma_ratio_fixed_shift_vertical_bound`, `LarsenShiftedCarmichael.p246i_contin` |
| helper | `LarsenShiftedCarmichael.p246i_gsmallmu` | Proved | `48cf4693` | `05a3b953-33be-47ae-b4ec-7cf30210dfb4` | `LarsenShiftedCarmichael.p246t_refl`, `LarsenShiftedCarmichael.p246t_kmod` |
| helper | `LarsenShiftedCarmichael.p246i_gsmallnu` | Proved | `dac682db` | `08a11dc0-243c-4905-8492-820f957b8c21` | `LarsenShiftedCarmichael.p246t_refl`, `LarsenShiftedCarmichael.p246t_kmod` |
| helper | `LarsenShiftedCarmichael.p246i_kbound` | Proved | `5334df60` | `5191d1c3-5419-4d80-a135-393376dcdba1` | `LarsenShiftedCarmichael.p246i_koscmu`, `LarsenShiftedCarmichael.p246i_koscnu`, `LarsenShiftedCarmichael.p246i_kmu`, `LarsenShiftedCarmichael.p246i_knu` |
| helper | `LarsenShiftedCarmichael.p246i_kernel` | Proved | `599a4ec0` | `5b6e0350-e012-4753-9c41-7d61ad3773e9` | `LarsenShiftedCarmichael.p246i_contin`, `LarsenShiftedCarmichael.p246i_perron`, `LarsenShiftedCarmichael.p246i_shift`, `LarsenShiftedCarmichael.p246i_growth`, `LarsenShiftedCarmichael.p246i_gint`, `LarsenShiftedCarmichael.p246i_kbound` |
| helper | `LarsenShiftedCarmichael.p246i_kmu` | Proved | `625b98f4` | `5c67a300-958c-4d6d-91ba-41d121dc16b5` | `LarsenShiftedCarmichael.p246i_gdecay`, `LarsenShiftedCarmichael.p246i_gint` |
| helper | `LarsenShiftedCarmichael.p246i_knu` | Proved | `6761da16` | `bab21a13-add1-49da-91e7-250a12381246` | `LarsenShiftedCarmichael.p246i_nushift`, `LarsenShiftedCarmichael.p246i_nubound` |
| helper | `LarsenShiftedCarmichael.p246i_koscmu` | Proved | `04cf810d` | `011883e2-1143-42b6-9e4a-95b814403381` | `LarsenShiftedCarmichael.p246i_vdc`, `LarsenShiftedCarmichael.p246i_stirmu`, `LarsenShiftedCarmichael.p246i_gsmallmu` |
| helper | `LarsenShiftedCarmichael.p246i_koscnu` | Proved | `a9b11739` | `1a851c87-21bf-4516-ae2a-d365ff246c49` | `LarsenShiftedCarmichael.p246i_vdc`, `LarsenShiftedCarmichael.p246i_stirnu`, `LarsenShiftedCarmichael.p246i_gsmallnu` |
| helper | `LarsenShiftedCarmichael.p246i_landau` | Proved | `7e1a23cd` | `8c404698-44ea-41d6-afc3-17166e30ce29` | `LarsenShiftedCarmichael.p246i_kernel`, `LarsenShiftedCarmichael.p246i_upper`, `LarsenShiftedCarmichael.p246i_abel` |
| helper | `LarsenShiftedCarmichael.p246i_nubound` | Proved | `8f55d354` | `c5f5ec82-8aa0-4eee-90d2-46671357f122` | — |
| helper | `LarsenShiftedCarmichael.p246i_nudecay` | Proved | `e450a76e` | `bd0b8536-6726-44c4-801b-c4a6927f6505` | `Complex.gamma_ratio_fixed_shift_vertical_bound`, `Complex.exists_forall_norm_Gamma_le_mul_exp_and_exp_le_mul_norm_Gamma_of_re_mem_Icc_of_one_le_abs_im`, `PhragmenLindelof.exists_norm_le_mul_one_add_abs_im_rpow_of_vertical_strip` |
| helper | `LarsenShiftedCarmichael.p246i_nushift` | Proved | `327e535d` | `04e10993-98dd-4b7e-b5da-500f47a21bcc` | `LarsenShiftedCarmichael.p246i_nudecay` |
| helper | `LarsenShiftedCarmichael.p246i_perron` | Proved | `5e80b9e8` | `6bb021c1-b631-457f-b3f7-202cccca2a28` | — |
| helper | `LarsenShiftedCarmichael.p246i_sandwich` | Proved | `ec4773dd` | `e7690e98-8d93-4659-8ed0-5a2bf81b848a` | — |
| helper | `LarsenShiftedCarmichael.p246i_shift` | Proved | `0d59f7a4` | `db3e1bb2-0098-44a1-afe8-f691ec7a1387` | — |
| helper | `LarsenShiftedCarmichael.p246i_stirmu` | Proved | `c6739057` | `9d5f09f4-fb46-491d-b97e-7b62656a98aa` | `LarsenShiftedCarmichael.p246t_refl`, `LarsenShiftedCarmichael.p246t_lineder`, `LarsenShiftedCarmichael.p246t_kmod`, `LarsenShiftedCarmichael.p246t_kphase` |
| helper | `LarsenShiftedCarmichael.p246i_stirnu` | Proved | `3247840d` | `b9e826c2-a83a-48d7-91c1-c968ea822348` | `LarsenShiftedCarmichael.p246t_refl`, `LarsenShiftedCarmichael.p246t_lineder`, `LarsenShiftedCarmichael.p246t_kmod`, `LarsenShiftedCarmichael.p246t_kphase` |
| helper | `LarsenShiftedCarmichael.p246i_upper` | Proved | `9dd5e9c5` | `1a3d3805-c61c-4d64-9644-9f74dab3789e` | `LarsenShiftedCarmichael.p246i_kernel`, `LarsenShiftedCarmichael.p246i_abel`, `KStar.IdealCounting.card_ideals_le_tuples`, `KStar.IdealCounting.card_tuples_le` |
| helper | `LarsenShiftedCarmichael.p246i_vdc` | Proved | `0cafc22d` | `a2645445-f51b-495e-9dab-ed4f9c1eeba7` | — |
| helper | `LarsenShiftedCarmichael.p246j_lastprime_minus` | Proved | `a6fbbe2b` | `abb81cfc-857d-4dc5-a112-91d11bf83ac6` | `LarsenShiftedCarmichael.lemma_9_5_split_minus` |
| helper | `LarsenShiftedCarmichael.p246j_parity` | Proved | `27fa818a` | `814d3235-01b1-4bd2-b54c-59907e266eea` | — |
| helper | `LarsenShiftedCarmichael.p246j_sieve` | Proved | `cd2121bc` | `b746cfeb-aec2-440e-871a-3a3ad65cc46a` | `LarsenShiftedCarmichael.p246g_l2_phi_facts` |
| helper | `LarsenShiftedCarmichael.p246j_sifted_lower` | Proved | `4546de97` | `f4d5e8b0-62bc-48f3-abf6-36d6e2ffb3f3` | `ABCarmichael.bombieri_vinogradov`, `LarsenShiftedCarmichael.p246h_sieve_lower_half`, `LarsenShiftedCarmichael.p246j_sieve`, `LarsenShiftedCarmichael.p246s_inert_omega` |
| helper | `LarsenShiftedCarmichael.p246j_sqmult_a` | Proved | `4b9a7b0b` | `38e314c7-d9c2-4b9c-8ed8-96253bb29777` | — |
| helper | `LarsenShiftedCarmichael.p246j_sqmult_b` | Proved | `b23297f2` | `1edb857e-2fbd-4916-9f6b-fb2e38c1eb09` | `LarsenShiftedCarmichael.p246y_lastprime`, `LarsenShiftedCarmichael.p246y_sqmod` |
| helper | `LarsenShiftedCarmichael.p246j_sqmult_c` | Proved | `d024d21b` | `26cbe4cc-0a6d-4c32-a7ee-0235391e5724` | `LarsenShiftedCarmichael.p246y_sqmod`, `LarsenShiftedCarmichael.p246j_lastprime_minus` |
| helper | `LarsenShiftedCarmichael.p246j_sqmult_d` | Proved | `15b28d0e` | `f3c88519-5728-4f1d-b858-65ff0d204fc3` | `LarsenShiftedCarmichael.p246y_lastprime`, `LarsenShiftedCarmichael.p246y_sqmod` |
| helper | `LarsenShiftedCarmichael.p246j_sqmult_no_prime` | Proved | `e44e7ff7` | `5138661b-8619-4dfd-9f37-0cc5f776d70a` | — |
| helper | `LarsenShiftedCarmichael.p246j_square_count` | Proved | `770790ba` | `19613a8f-6cf2-4d37-a1df-429831aba279` | — |
| helper | `LarsenShiftedCarmichael.p246j_two_inert` | Proved | `fd28fa48` | `639a0d37-1290-45d1-84c7-ce579dbd16cc` | `MertensTheorems.mertens_second`, `LarsenShiftedCarmichael.lemma_4_3_minus`, `LarsenShiftedCarmichael.p246s_euler_split` |
| helper | `LarsenShiftedCarmichael.p246k_ap_sieve_minus` | Proved | `c58e93d8` | `7e9e28f2-03f5-44f7-9c2c-9c9f657d8bc4` | `LarsenShiftedCarmichael.p246k_class_minus`, `LarsenShiftedCarmichael.p246g_l2_phi_facts` |
| helper | `LarsenShiftedCarmichael.p246k_class_minus` | Proved | `722d66dc` | `c71103c5-d03d-4b86-8a24-1f773eeb8d93` | — |
| helper | `LarsenShiftedCarmichael.p246l_l6region` | Proved | `af265366` | `25ae7c6d-5023-49d8-b972-f583ce1899ca` | `SWPort.Davenport.zero_free_region`, `SWPort.Davenport.psi_char_of_region` |
| helper | `LarsenShiftedCarmichael.p246l_l6unique` | Proved | `2c0235df` | `d02b0a87-6430-4e40-9bce-8655392fbffb` | `HughesCSP.LeanLabBV.PNTPort.DirichletZF.one_exceptional` |
| helper | `LarsenShiftedCarmichael.p246m_bvap` | Proved | `4a2cd53f` | `477588a6-52e4-49d1-8bea-05a7d3305181` | `ABCarmichael.bombieri_vinogradov`, `LarsenShiftedCarmichael.p246m_invphi` |
| helper | `LarsenShiftedCarmichael.p246m_cong` | Proved | `3f70182e` | `495e0fef-98ec-48a5-b7d6-25b81e58fdec` | — |
| helper | `LarsenShiftedCarmichael.p246m_dyadic` | Proved | `6edd2dd7` | `34bab1eb-a37d-468c-8212-ca4915322a8b` | `LarsenShiftedCarmichael.p246m_pnt` |
| helper | `LarsenShiftedCarmichael.p246m_exc` | Proved | `1d1d7aca` | `07a31e5a-494a-4c8d-a945-fd5ec0f1aaf1` | — |
| helper | `LarsenShiftedCarmichael.p246m_fiber` | Proved | `2b0bec1b` | `39325e4c-28e9-4187-99af-624e683682cd` | — |
| helper | `LarsenShiftedCarmichael.p246m_goodp` | Proved | `17ca91ed` | `a7d627de-3832-454d-a32f-16ecf8092e06` | `LarsenShiftedCarmichael.p246m_bvap`, `LarsenShiftedCarmichael.p246m_dyadic`, `LarsenShiftedCarmichael.p246m_mult` |
| helper | `LarsenShiftedCarmichael.p246m_invphi` | Proved | `26599099` | `f7a26ea4-8222-4181-8fc4-117dcae92927` | — |
| helper | `LarsenShiftedCarmichael.p246m_member` | Proved | `631e5019` | `f77e83b5-1a4e-4054-add7-eb0fbb338226` | — |
| helper | `LarsenShiftedCarmichael.p246m_mult` | Proved | `c08aef5e` | `4c200904-c135-4709-a4d3-7c9a55e5b0c6` | — |
| helper | `LarsenShiftedCarmichael.p246m_pnt` | Proved | `25eea60d` | `ef674dae-5160-46fa-98b1-6f8b430ff86f` | `ABCarmichael.bombieri_vinogradov` |
| helper | `LarsenShiftedCarmichael.p246n_amplify` | Proved | `c77ca09e` | `0e62b871-5d29-433f-a594-f0f31b519813` | — |
| helper | `LarsenShiftedCarmichael.p246n_data_count` | Proved | `187c09fa` | `de401c09-f5f2-4eed-ae23-bb3250bd275f` | `LarsenShiftedCarmichael.p246n_local_sum` |
| helper | `LarsenShiftedCarmichael.p246n_deg_one` | Proved | `82e67172` | `ee0a900a-495e-458c-a0b7-602a9c5aad4e` | — |
| helper | `LarsenShiftedCarmichael.p246n_discr` | Proved | `73d87988` | `e1d729e1-df2c-48f6-90b5-e49c4825344a` | — |
| helper | `LarsenShiftedCarmichael.p246n_eu_genfun` | Proved | `3b15dd37` | `a0799a56-b5ea-4975-8390-850e61c2ed9d` | — |
| helper | `LarsenShiftedCarmichael.p246n_eu_local` | Proved | `704a3239` | `3f72cdd8-3e3e-40dc-8b91-a43cf962c26f` | — |
| helper | `LarsenShiftedCarmichael.p246n_eu_product` | Proved | `4c9db894` | `d20ce9fa-d140-4292-ad1b-6e0b1222ee01` | — |
| helper | `LarsenShiftedCarmichael.p246n_eu_sums` | Proved | `d6daec33` | `23b5b1a1-1a58-408c-85ea-69372ad619c3` | — |
| helper | `LarsenShiftedCarmichael.p246n_euler` | Proved | `a326e2bb` | `b2ec36cb-29a5-4523-a19c-b4e48c07cfa6` | `LarsenShiftedCarmichael.p246n_eu_genfun`, `LarsenShiftedCarmichael.p246n_eu_product`, `LarsenShiftedCarmichael.p246n_eu_local`, `LarsenShiftedCarmichael.p246n_eu_sums` |
| helper | `LarsenShiftedCarmichael.p246n_euler_tau` | Proved | `3878362b` | `b580ea7e-3923-499c-abcf-c2692552e740` | — |
| helper | `LarsenShiftedCarmichael.p246n_hsl` | Proved | `3c822cb0` | `1fe7f3f7-5b6b-4794-997a-7632f10aebd3` | `LarsenShiftedCarmichael.p246i_sandwich`, `LarsenShiftedCarmichael.p246i_landau`, `KStar.IdealCounting.card_ideals_le_tuples`, `KStar.IdealCounting.card_tuples_le` |
| helper | `LarsenShiftedCarmichael.p246n_hyp_est` | Proved | `5df28c61` | `4631e247-d748-4b98-b807-026c5d350ab8` | `LarsenShiftedCarmichael.p246n_hyperbola` |
| helper | `LarsenShiftedCarmichael.p246n_hyperbola` | Proved | `a75ed7a0` | `e1207982-518b-4cf1-ab88-0d4b1c174795` | — |
| helper | `LarsenShiftedCarmichael.p246n_ideal_local` | Proved | `90a4ab5a` | `288675ea-6457-4cb0-954c-480b9def9633` | — |
| helper | `LarsenShiftedCarmichael.p246n_ideal_mult` | Proved | `9f122b42` | `f9ae8f9f-6d43-4ad6-9e77-1f1324b83323` | — |
| helper | `LarsenShiftedCarmichael.p246n_local_sum` | Proved | `826f8d59` | `95ef7e00-697a-4874-80b0-8ca97ca8adef` | — |
| helper | `LarsenShiftedCarmichael.p246n_localize` | Proved | `ec80fae4` | `9b73f691-3c7d-414c-b417-a22a738a95a8` | — |
| helper | `LarsenShiftedCarmichael.p246n_mvm` | Proved | `00199f64` | `b6716e8b-1aa2-47fa-aa0a-5f68ee5cb759` | — |
| helper | `LarsenShiftedCarmichael.p246n_offdiag` | Proved | `ff2aef0b` | `4a843034-4ae2-41e3-8428-662f89654097` | `LarsenShiftedCarmichael.p246n_hsl`, `LarsenShiftedCarmichael.p246o_mobius_bound`, `LarsenShiftedCarmichael.p246n_mvm`, `LarsenShiftedCarmichael.p246n_hyp_est`, `LarsenShiftedCarmichael.p246n_euler`, `LarsenShiftedCarmichael.p246n_euler_tau`, `LarsenShiftedCarmichael.p246n_ideal_mult`, `LarsenShiftedCarmichael.p246n_ideal_local`, `LarsenShiftedCarmichael.p246n_deg_one`, `LarsenShiftedCarmichael.p246n_discr` |
| helper | `LarsenShiftedCarmichael.p246n_sieve` | Proved | `8f44d7d8` | `a92b522c-d4d1-4b87-8348-668ac2ccbe9f` | `LarsenShiftedCarmichael.p246n_local_sum` |
| helper | `LarsenShiftedCarmichael.p246n_tau_sum` | Proved | `33ce6dc9` | `eff65df1-271e-4570-9c3b-f4152dcedae3` | — |
| helper | `LarsenShiftedCarmichael.p246n_window` | Proved | `37afc006` | `6d4557d2-3010-4147-b96a-56eb01fb0112` | — |
| helper | `LarsenShiftedCarmichael.p246o_mobius_bound` | Proved | `342ddd0b` | `0e3718e9-f602-4d4c-a492-da731433d236` | `LarsenShiftedCarmichael.p246o_riesz_bound` |
| helper | `LarsenShiftedCarmichael.p246o_perron` | Proved | `87c1e4c1` | `06dfcb6f-d751-461e-94dc-ab51e7768318` | — |
| helper | `LarsenShiftedCarmichael.p246o_rect` | Proved | `83e4be26` | `7f3d2e53-19fc-4123-af4f-24331c874658` | — |
| helper | `LarsenShiftedCarmichael.p246o_riesz_bound` | Proved | `07a337cc` | `f880e213-1521-402e-a437-dc904d1a26c9` | `LarsenShiftedCarmichael.p246o_zeta_inv`, `LarsenShiftedCarmichael.p246o_perron`, `LarsenShiftedCarmichael.p246o_rect` |
| helper | `LarsenShiftedCarmichael.p246o_zeta_inv` | Proved | `f3b0b1ff` | `cb8df900-8ccf-450e-99de-60e71a8bbcdb` | `SWPort.Davenport.zeta_zero_free_region`, `SWPort.Davenport.logDeriv_LFunction_region_bound` |
| helper | `LarsenShiftedCarmichael.p246p_bad` | Proved | `23961317` | `af8f612b-0a68-40b7-92f8-5c0efa15444a` | `LarsenShiftedCarmichael.p246p_pairsieve`, `LarsenShiftedCarmichael.p246p_wprod`, `LarsenShiftedCarmichael.p246p_recipap` |
| helper | `LarsenShiftedCarmichael.p246p_bvsum` | Proved | `06086c49` | `bff6b027-aed7-4a09-b52c-c0774beef8a0` | `ABCarmichael.bombieri_vinogradov` |
| helper | `LarsenShiftedCarmichael.p246p_heart` | Proved | `9480a400` | `08424107-26ce-4ad4-88d8-d7c6e1a23584` | `LarsenShiftedCarmichael.p246p_lower`, `LarsenShiftedCarmichael.p246p_bad` |
| helper | `LarsenShiftedCarmichael.p246p_locprod` | Proved | `a77d9fc7` | `528c48b8-9ecd-4544-8ea0-3d13523e6618` | `MertensTheorems.mertens_second` |
| helper | `LarsenShiftedCarmichael.p246p_lower` | Proved | `86bbce40` | `fbb679ba-c73c-4585-b684-bfb322bf151f` | `LarsenShiftedCarmichael.p246p_rosser`, `LarsenShiftedCarmichael.p246p_locprod`, `LarsenShiftedCarmichael.p246p_bvsum`, `GapTwo.Chen.at_five` |
| helper | `LarsenShiftedCarmichael.p246p_pairrem` | Proved | `6229b30e` | `a9c9dd91-c4fc-4f3c-9322-37e97f24fc98` | — |
| helper | `LarsenShiftedCarmichael.p246p_pairsieve` | Proved | `bf5a002d` | `5343f239-6914-45c8-a3eb-a97dd090e471` | `L2MinusVanishing.p245e_fl_upper`, `LarsenShiftedCarmichael.p246p_pairrem` |
| helper | `LarsenShiftedCarmichael.p246p_recipap` | Proved | `f02f7ab0` | `09c0a6ca-29a8-46c5-a049-00ed8c57cf55` | `ABCarmichael.brun_titchmarsh_mv` |
| helper | `LarsenShiftedCarmichael.p246p_rosser` | Proved | `daabeb1b` | `2a0b8ddd-1bfe-4a0c-88d0-2538131ab924` | `MathlibNt.SieveTheory.exists_actual_lowerRosser_jr_powerBudget` |
| helper | `LarsenShiftedCarmichael.p246p_wprod` | Proved | `1fbb4109` | `54d0f0f8-312e-4c8c-adad-e01c01937ac8` | `MertensTheorems.mertens_second` |
| helper | `LarsenShiftedCarmichael.p246q_hsum` | Proved | `0c044bd0` | `c8daf9cf-fd19-4e6c-95db-54ff49d4c2b1` | — |
| helper | `LarsenShiftedCarmichael.p246q_key` | Proved | `4c5307ec` | `da833a1f-8c49-42b8-a0ce-a502e1c49c6e` | `LarsenShiftedCarmichael.p246q_survivors`, `LarsenShiftedCarmichael.p246q_kills` |
| helper | `LarsenShiftedCarmichael.p246q_kills` | Proved | `b2b29511` | `30f52cc1-0da7-4a2d-a7d8-4861fec5b4a3` | `LarsenShiftedCarmichael.larsen_lemma_3`, `LarsenShiftedCarmichael.p246q_hsum` |
| helper | `LarsenShiftedCarmichael.p246q_plus_key` | Proved | `7d180800` | `478c0e8c-9256-44dd-a0f8-ab3325e2a286` | `LarsenShiftedCarmichael.p246q_plus_survivors`, `LarsenShiftedCarmichael.p246q_plus_kills` |
| helper | `LarsenShiftedCarmichael.p246q_plus_kills` | Proved | `e90baf7d` | `bfb32bb9-191e-43e1-b643-ba5c9ab810a3` | `LarsenShiftedCarmichael.lemma_4_3_minus`, `LarsenShiftedCarmichael.p246q_hsum` |
| helper | `LarsenShiftedCarmichael.p246q_plus_sieve` | Proved | `39d7fd5d` | `307493e7-5c1c-4d9a-8b69-e6b3ccad3463` | `LarsenShiftedCarmichael.p246g_l2_phi_facts` |
| helper | `LarsenShiftedCarmichael.p246q_plus_survivors` | Proved | `57887930` | `ef49aa74-a811-4185-a259-2ee385101b47` | `ABCarmichael.bombieri_vinogradov`, `MathlibNt.SieveTheory.exists_actual_lowerRosser_jr_powerBudget`, `LarsenShiftedCarmichael.p246g_l2_sieve_lower`, `LarsenShiftedCarmichael.p246g_l2_rosser_cert`, `LarsenShiftedCarmichael.p246g_l2_jr_formula`, `LarsenShiftedCarmichael.p246g_l2_dim_one`, `LarsenShiftedCarmichael.p246q_plus_sieve` |
| helper | `LarsenShiftedCarmichael.p246q_sieve` | Proved | `152c6cd4` | `474d6bee-b2fc-404c-8fba-e4ebac705cbb` | `LarsenShiftedCarmichael.p246g_l2_phi_facts` |
| helper | `LarsenShiftedCarmichael.p246q_survivors` | Proved | `a56df4bc` | `b6fe557a-9712-4d9a-9c85-ebb57a6683b8` | `ABCarmichael.bombieri_vinogradov`, `MathlibNt.SieveTheory.exists_actual_lowerRosser_jr_powerBudget`, `LarsenShiftedCarmichael.p246g_l2_sieve_lower`, `LarsenShiftedCarmichael.p246g_l2_rosser_cert`, `LarsenShiftedCarmichael.p246g_l2_jr_formula`, `LarsenShiftedCarmichael.p246g_l2_dim_one`, `LarsenShiftedCarmichael.p246q_sieve` |
| helper | `LarsenShiftedCarmichael.p246r_asymp` | Proved | `5072452a` | `dec82f95-b58b-4b19-876a-8d8f577be7c3` | `ArtinPrimitiveRoots.mertens_prime_reciprocals` |
| helper | `LarsenShiftedCarmichael.p246r_atypical` | Proved | `bdc0c967` | `fa272b7c-466e-4028-b2a0-cb0b77cdb449` | `ArtinPrimitiveRoots.multiplicative_large_sieve` |
| helper | `LarsenShiftedCarmichael.p246r_atysum` | Proved | `6524b549` | `6d19b7fc-589f-41e4-94d5-f583c9e07145` | `LarsenShiftedCarmichael.p246r_atypical` |
| helper | `LarsenShiftedCarmichael.p246r_base` | Proved | `a1f1df83` | `39bae5f3-762e-46f8-ac53-cf8c80a36ecd` | `LarsenShiftedCarmichael.lemma_3_2_moduli` |
| helper | `LarsenShiftedCarmichael.p246r_count` | Proved | `eee06e2a` | `5aa6cdde-796d-4ada-9017-dc0dacfbb3ae` | — |
| helper | `LarsenShiftedCarmichael.p246r_dm` | Proved | `9c6c8c46` | `8112f716-7bad-4e79-bd71-4440d135834e` | `LarsenShiftedCarmichael.p246r_group`, `LarsenShiftedCarmichael.p246r_count` |
| helper | `LarsenShiftedCarmichael.p246r_famb` | Proved | `d2209a52` | `a43c57f0-6d08-4687-a2ec-64814e7606d8` | `LarsenShiftedCarmichael.p246r_far` |
| helper | `LarsenShiftedCarmichael.p246r_far` | Proved | `ee6e6ca6` | `919c3ccb-63c3-4658-a49b-bb898fdf9535` | `LarsenShiftedCarmichael.lemma_7_3_dyadic`, `LarsenShiftedCarmichael.p246r_lemma_7_4` |
| helper | `LarsenShiftedCarmichael.p246r_group` | Proved | `f3ac694e` | `d7c2e894-450c-4dc8-a1dd-bbc9118ca70c` | `LarsenShiftedCarmichael.p246r_harmonic` |
| helper | `LarsenShiftedCarmichael.p246r_harmonic` | Proved | `6e7b603b` | `d829e579-e755-46ff-b561-282fd1f3877d` | — |
| helper | `LarsenShiftedCarmichael.p246r_janson` | Proved | `a5dd8851` | `851883da-1841-4d36-8d8b-37598b2188b1` | `LarsenShiftedCarmichael.p246r_pm_basic` |
| helper | `LarsenShiftedCarmichael.p246r_jstruct` | Proved | `09500d56` | `165608bb-478e-4a90-99f9-fee7d56f4f48` | `LarsenShiftedCarmichael.p246r_janson` |
| helper | `LarsenShiftedCarmichael.p246r_lemma_11` | Proved | `6052ce2e` | `08f31b01-351b-47f0-8fc6-32795d7d6ea5` | — |
| helper | `LarsenShiftedCarmichael.p246r_lemma_7_4` | Proved | `553ec41d` | `9ed03ce8-c195-4278-b371-4e6592e6559c` | `LarsenShiftedCarmichael.lemma_7_1_ksubset` |
| helper | `LarsenShiftedCarmichael.p246r_lemma_7_7` | Proved | `d7d45f2b` | `eca6063b-6e09-471c-8d1a-aa279bd4b1e0` | `LarsenShiftedCarmichael.lemma_7_2_jordan` |
| helper | `LarsenShiftedCarmichael.p246r_moduli` | Proved | `58516efe` | `b60f5870-499a-4577-8287-0714e9833cf2` | `LarsenShiftedCarmichael.p246r_prop_7_6`, `LarsenShiftedCarmichael.p246r_lemma_7_7`, `LarsenShiftedCarmichael.p246r_lemma_11` |
| helper | `LarsenShiftedCarmichael.p246r_moment` | Proved | `f3548fea` | `5b3ad8b4-09d1-4836-9259-b6eeb37eff28` | `LarsenShiftedCarmichael.p246r_pm_basic` |
| helper | `LarsenShiftedCarmichael.p246r_pm_basic` | Proved | `6bccb479` | `68b30ca7-f51f-4d5b-9cdb-0ed7888cac75` | — |
| helper | `LarsenShiftedCarmichael.p246r_prop8` | Proved | `a7f1501a` | `a9312fb8-fa81-4035-a9ae-9a9890ce82b4` | — |
| helper | `LarsenShiftedCarmichael.p246r_prop_7_6` | Proved | `ca6250fb` | `f7357b2d-5277-43fe-a935-7eb9669ab035` | `LarsenShiftedCarmichael.lemma_3_2_moduli`, `LarsenShiftedCarmichael.p246r_base`, `LarsenShiftedCarmichael.p246r_prop8`, `LarsenShiftedCarmichael.p246r_asymp`, `LarsenShiftedCarmichael.p246r_qrand`, `LarsenShiftedCarmichael.p246r_qsplit` |
| helper | `LarsenShiftedCarmichael.p246r_qfinish` | Proved | `c89aa310` | `781acee2-f275-460b-948b-e8ebb2928b0b` | `LarsenShiftedCarmichael.p246r_stage`, `LarsenShiftedCarmichael.p246r_count` |
| helper | `LarsenShiftedCarmichael.p246r_qnum` | Proved | `6396f3db` | `b56f81bd-6370-43ea-ba33-e4799f254232` | — |
| helper | `LarsenShiftedCarmichael.p246r_qrand` | Proved | `fc5caa7c` | `25fc8650-2f01-4cea-85c4-478175e0b49a` | `LarsenShiftedCarmichael.p246r_qnum`, `LarsenShiftedCarmichael.p246r_dm`, `LarsenShiftedCarmichael.p246r_atysum`, `LarsenShiftedCarmichael.p246r_famb`, `LarsenShiftedCarmichael.p246r_qfinish` |
| helper | `LarsenShiftedCarmichael.p246r_qsplit` | Proved | `a152de43` | `ef31f058-e000-429b-a710-e737e8be3c41` | `LarsenShiftedCarmichael.p246r_split`, `LarsenShiftedCarmichael.p246r_step4`, `LarsenShiftedCarmichael.p246r_count` |
| helper | `LarsenShiftedCarmichael.p246r_split` | Proved | `349e0d35` | `a890cad8-0d95-4816-8cdb-81066db4f863` | `LarsenShiftedCarmichael.lemma_7_5_janson` |
| helper | `LarsenShiftedCarmichael.p246r_stage` | Proved | `1afae4ba` | `e7d90139-85c3-4b35-9acc-e21ed5f4f727` | `LarsenShiftedCarmichael.p246r_pm_basic`, `LarsenShiftedCarmichael.p246r_moment`, `LarsenShiftedCarmichael.p246r_jstruct` |
| helper | `LarsenShiftedCarmichael.p246r_step4` | Proved | `3148ae6c` | `c68f576c-f853-4468-8297-0d4db87a0c8c` | — |
| helper | `LarsenShiftedCarmichael.p246s_abel` | Proved | `b5ff6a62` | `71c732ca-3e64-41b1-9b14-1f10c187be76` | — |
| helper | `LarsenShiftedCarmichael.p246s_chi_count` | Proved | `0c036d9f` | `dee13681-950e-4351-be41-6b6d61fbfcef` | `LarsenShiftedCarmichael.p246s_jacobi_sum`, `LarsenShiftedCarmichael.p246s_class_count` |
| helper | `LarsenShiftedCarmichael.p246s_class_count` | Proved | `326e213c` | `df7c8085-59de-47ed-825b-44636d0af5ea` | `ABCarmichael.bombieri_vinogradov` |
| helper | `LarsenShiftedCarmichael.p246s_euler_split` | Proved | `1418f906` | `240f5f24-053a-4140-af4a-120af6a7d3f8` | `LarsenShiftedCarmichael.p246s_split_recip` |
| helper | `LarsenShiftedCarmichael.p246s_inert_omega` | Proved | `c99d9769` | `2a64d7ce-89e8-4382-bd3c-3c2a3f214684` | `MertensTheorems.mertens_second`, `LarsenShiftedCarmichael.p246s_chi_count`, `LarsenShiftedCarmichael.p246s_abel` |
| helper | `LarsenShiftedCarmichael.p246s_jacobi_sum` | Proved | `2219dcdd` | `5b38aba7-2fb8-4b78-b79e-ed3d1913824c` | — |
| helper | `LarsenShiftedCarmichael.p246s_parity` | Proved | `8646dead` | `fac6f40f-0ca1-4b69-85f1-1e5d03458303` | — |
| helper | `LarsenShiftedCarmichael.p246s_sieve` | Proved | `c1603faf` | `7c980e0e-37a8-4be5-be69-b78231fb6e8c` | `LarsenShiftedCarmichael.p246g_l2_phi_facts` |
| helper | `LarsenShiftedCarmichael.p246s_sifted_lower` | Proved | `ebe99bba` | `ad2c7128-f7bf-4146-88f8-c4aa9e9e5527` | `ABCarmichael.bombieri_vinogradov`, `LarsenShiftedCarmichael.p246h_sieve_lower_half`, `LarsenShiftedCarmichael.p246s_sieve`, `LarsenShiftedCarmichael.p246s_inert_omega` |
| helper | `LarsenShiftedCarmichael.p246s_split_recip` | Proved | `c7369ab0` | `63151bae-0b6d-4231-a230-fb8e50160fd9` | `MertensTheorems.mertens_second`, `LarsenShiftedCarmichael.p246s_chi_count`, `LarsenShiftedCarmichael.p246s_abel` |
| helper | `LarsenShiftedCarmichael.p246s_square_count` | Proved | `ac64dc8a` | `a8430e5b-3e2b-4050-9534-94fa088075f5` | — |
| helper | `LarsenShiftedCarmichael.p246s_two_inert` | Proved | `13762bf0` | `e86b1fd9-5ea9-4df4-92fc-22daba2b7543` | `MertensTheorems.mertens_second`, `LarsenShiftedCarmichael.larsen_lemma_3`, `LarsenShiftedCarmichael.p246s_euler_split` |
| helper | `LarsenShiftedCarmichael.p246t_gamlow` | Proved | `ade22803` | `b4380705-26f2-4499-9456-334119f9240a` | `Zeta23.StirlingVert.digamma_stirling` |
| helper | `LarsenShiftedCarmichael.p246t_kmod` | Proved | `9c92f3bc` | `5b3985eb-fe1e-46ac-8f01-de660ff00ea2` | `LarsenShiftedCarmichael.p246t_gamlow` |
| helper | `LarsenShiftedCarmichael.p246t_kphase` | Proved | `6974597f` | `c97c4b0c-48a4-49a0-9781-364ee742c7c3` | `Zeta23.StirlingVert.digamma_stirling` |
| helper | `LarsenShiftedCarmichael.p246t_lineder` | Proved | `88259c82` | `58c9a04c-426b-4d0b-a00f-2952224433c2` | `LarsenShiftedCarmichael.p246t_refl` |
| helper | `LarsenShiftedCarmichael.p246t_refl` | Proved | `9d8a45cb` | `965f1e66-ac8c-4dcd-8ba9-91aeb160d2c6` | — |
| helper | `LarsenShiftedCarmichael.p246u_avgp` | Proved | `94d1286c` | `9de73f51-0e01-4493-baec-1b01f11465c4` | — |
| helper | `LarsenShiftedCarmichael.p246u_badr` | Proved | `c56d8c81` | `b19cf063-9eb3-47ad-ac16-33dbc457126b` | `LarsenShiftedCarmichael.larsen_lemma_3`, `LarsenShiftedCarmichael.lemma_4_3_minus`, `LarsenShiftedCarmichael.p246u_bt_recip` |
| helper | `LarsenShiftedCarmichael.p246u_bt_recip` | Proved | `2fcb7e6d` | `a5cc3618-824a-4ea8-8d46-803acde7413a` | `ABCarmichael.brun_titchmarsh_mv` |
| helper | `LarsenShiftedCarmichael.p246u_classes` | Proved | `8261a969` | `98c981fb-9df6-40fe-b2d2-553bd254f941` | — |
| helper | `LarsenShiftedCarmichael.p246u_cofactors` | Proved | `4d439c5f` | `02f1629b-d7c2-4a45-a2b6-f3a18dd0f549` | `LarsenShiftedCarmichael.p246u_s5`, `LarsenShiftedCarmichael.p246u_kstar`, `LarsenShiftedCarmichael.p246u_divisors`, `LarsenShiftedCarmichael.p246u_scale`, `LarsenShiftedCarmichael.p246u_kernel` |
| helper | `LarsenShiftedCarmichael.p246u_cs` | Proved | `b48ce0c2` | `db9b2df5-263f-456f-bf1f-2863bd6eed31` | — |
| helper | `LarsenShiftedCarmichael.p246u_divisors` | Proved | `cceada12` | `612758a0-6c6a-4531-b292-a86eb73b7a3b` | — |
| helper | `LarsenShiftedCarmichael.p246u_fiber` | Proved | `33857058` | `4093122c-b47f-40df-9c99-06175f3b89c8` | — |
| helper | `LarsenShiftedCarmichael.p246u_index` | Proved | `921bf0af` | `341883f2-c284-41a7-8492-06b3084fedcd` | — |
| helper | `LarsenShiftedCarmichael.p246u_kernel` | Proved | `235f1f2b` | `b27638cb-2a54-49a7-b2e1-5431ab0c506e` | — |
| helper | `LarsenShiftedCarmichael.p246u_kstar` | Proved | `676debfb` | `4284346f-c2b8-477a-b343-9224c4902aa4` | `LarsenShiftedCarmichael.p246u_index`, `LarsenShiftedCarmichael.p246u_reduce` |
| helper | `LarsenShiftedCarmichael.p246u_levels` | Proved | `13b7a1e8` | `7a6bb1d6-6a16-4d47-b468-dcf79534a7a1` | — |
| helper | `LarsenShiftedCarmichael.p246u_lower` | Proved | `e06d67ff` | `5f440760-dd87-4b40-8a65-f1cb44bfacfe` | `LarsenShiftedCarmichael.larsen_lemma_2`, `LarsenShiftedCarmichael.lemma_4_2_minus`, `LarsenShiftedCarmichael.p246u_window`, `LarsenShiftedCarmichael.p246u_avgp`, `LarsenShiftedCarmichael.p246u_fiber`, `LarsenShiftedCarmichael.p246u_levels` |
| helper | `LarsenShiftedCarmichael.p246u_reduce` | Proved | `fdd00e25` | `07a2dfff-222d-4255-89f2-98665ca6f477` | — |
| helper | `LarsenShiftedCarmichael.p246u_rint` | Proved | `9ffb913f` | `f64953b2-479f-4d15-bdd1-d26335c0e527` | `MertensTheorems.mertens_second` |
| helper | `LarsenShiftedCarmichael.p246u_rough_upper` | Proved | `66d78b2f` | `af1b321a-45c5-457a-96ae-94391ba0d950` | `HughesCSP.Paper.pollack_brun_upper_corrected` |
| helper | `LarsenShiftedCarmichael.p246u_s5` | Proved | `0cd83a8c` | `90050233-314f-4c0f-a387-faba434795f3` | `LarsenShiftedCarmichael.p246u_lower`, `LarsenShiftedCarmichael.p246u_badr`, `LarsenShiftedCarmichael.p246u_twoval`, `LarsenShiftedCarmichael.p246u_rough_upper`, `LarsenShiftedCarmichael.p246u_rint`, `LarsenShiftedCarmichael.p246u_cs` |
| helper | `LarsenShiftedCarmichael.p246u_scale` | Proved | `d264856e` | `d2417e7e-5989-4f92-b80e-dd3d0dd5d331` | — |
| helper | `LarsenShiftedCarmichael.p246u_sing` | Proved | `fdc5ed3f` | `6f2a69e6-a055-4b61-bc6b-169f5abe7c9e` | `ArtinPrimitiveRoots.mertens_product` |
| helper | `LarsenShiftedCarmichael.p246u_twoval` | Proved | `5038a035` | `e524b892-d827-4130-b9d2-160252ee50ae` | `HughesCSP.Paper.pollack_brun_upper_corrected`, `ArtinPrimitiveRoots.mertens_product`, `LarsenShiftedCarmichael.p246u_sing`, `LarsenShiftedCarmichael.p246u_classes` |
| helper | `LarsenShiftedCarmichael.p246u_window` | Proved | `3f12cbbd` | `c3699599-1e4a-42e7-8dca-ed52cef49d1f` | `MertensTheorems.mertens_second` |
| helper | `LarsenShiftedCarmichael.p246v_apchar` | Proved | `5efdd669` | `686d8167-6ecd-4f94-812d-cadea9827cbe` | — |
| helper | `LarsenShiftedCarmichael.p246v_badcount` | Proved | `f1c06194` | `6cd56660-3834-42ee-a17a-dbf081c156ae` | `LarsenShiftedCarmichael.p246v_divdensity` |
| helper | `LarsenShiftedCarmichael.p246v_core` | Proved | `3bbfee51` | `9908cf12-b50a-46c1-b09d-ef88ac48dac9` | `LarsenShiftedCarmichael.p246v_sumbound` |
| helper | `LarsenShiftedCarmichael.p246v_divdensity` | Proved | `a0d532ed` | `422e1505-158a-4c33-9db8-d74a8a2f9227` | — |
| helper | `LarsenShiftedCarmichael.p246v_dyadic` | Proved | `95104d51` | `c0819459-c994-4ed4-813a-f3521520eb16` | `LarsenShiftedCarmichael.larsen_lemma_4` |
| helper | `LarsenShiftedCarmichael.p246v_perd` | Proved | `a68af6b3` | `5fa5d4f7-62e5-4be4-9eb7-2e56610d36d3` | `LarsenShiftedCarmichael.larsen_lemma_4`, `LarsenShiftedCarmichael.larsen_lemma_5`, `LarsenShiftedCarmichael.p246v_reduction`, `LarsenShiftedCarmichael.p246v_split`, `LarsenShiftedCarmichael.p246v_badcount`, `LarsenShiftedCarmichael.p246v_dyadic` |
| helper | `LarsenShiftedCarmichael.p246v_prop_6_1` | Proved | `bcd320bb` | `2366cc05-37f3-4945-8a43-f1538fea9b54` | `LarsenShiftedCarmichael.p246v_core` |
| helper | `LarsenShiftedCarmichael.p246v_reduction` | Proved | `bed58c2e` | `af6014b8-85bb-4364-8e70-00b6a408e95b` | `LarsenShiftedCarmichael.p246v_apchar`, `LarsenShiftedCarmichael.p246v_regroup`, `LarsenShiftedCarmichael.p246m_invphi`, `LarsenShiftedCarmichael.p246g_l2_phi_facts` |
| helper | `LarsenShiftedCarmichael.p246v_regroup` | Proved | `e5a1653c` | `11819e29-8e1d-41ba-9346-4a7e02a36fd4` | — |
| helper | `LarsenShiftedCarmichael.p246v_split` | Proved | `e0cb7ed2` | `d953c224-f237-492f-956f-2dd0f5b53ed1` | — |
| helper | `LarsenShiftedCarmichael.p246v_sumbound` | Proved | `30eecfad` | `94a0b2e8-5b39-4904-aa29-54b9ee631e99` | `LarsenShiftedCarmichael.larsen_lemma_4`, `LarsenShiftedCarmichael.larsen_lemma_5`, `LarsenShiftedCarmichael.p246v_perd`, `LarsenShiftedCarmichael.p246v_badcount`, `LarsenShiftedCarmichael.p246v_dyadic` |
| helper | `LarsenShiftedCarmichael.p246w_class` | Proved | `61be5c7f` | `d2dc4774-52cc-42d2-8030-f6df7e831148` | — |
| helper | `LarsenShiftedCarmichael.p246w_witness` | Proved | `3b540119` | `d40ef12d-2aee-467e-a698-6e09dc735e6c` | — |
| helper | `LarsenShiftedCarmichael.p246x_arc` | Proved | `ded67b7e` | `dab9f7c3-1027-4087-93b3-9da6a82aadcf` | — |
| helper | `LarsenShiftedCarmichael.p246x_cover` | Proved | `41b730dd` | `a339737e-6df9-4e91-b6cc-4cf7020bc612` | `LarsenShiftedCarmichael.p246x_lemma14` |
| helper | `LarsenShiftedCarmichael.p246x_cover_units` | Proved | `9b29bb36` | `411bceeb-8db3-4ef4-bd30-8c373e925e05` | — |
| helper | `LarsenShiftedCarmichael.p246x_f12a` | Proved | `6ee713cc` | `f897a514-6801-492a-9efe-7a6223cdea7e` | `LarsenShiftedCarmichael.p246x_noncon`, `LarsenShiftedCarmichael.p246x_tail` |
| helper | `LarsenShiftedCarmichael.p246x_lemma14` | Proved | `9e5ce060` | `135d574b-c455-41e3-8389-08f89481c883` | — |
| helper | `LarsenShiftedCarmichael.p246x_noncon` | Proved | `e2230af4` | `70c486c2-1ce9-4f25-8d42-0495b1e85930` | `LarsenShiftedCarmichael.p246x_root`, `LarsenShiftedCarmichael.p246x_arc` |
| helper | `LarsenShiftedCarmichael.p246x_root` | Proved | `fea4eeca` | `d4578901-3446-4348-8f44-9fbac3237f32` | — |
| helper | `LarsenShiftedCarmichael.p246x_tail` | Proved | `f523b9f6` | `68cc71fd-af48-4549-b910-5edc686389b6` | — |
| helper | `LarsenShiftedCarmichael.p246y_class` | Proved | `ecdd5a84` | `a25ef0ec-7678-4ac5-9d81-f75447cfb720` | — |
| helper | `LarsenShiftedCarmichael.p246y_lastprime` | Proved | `9f26b33e` | `085adca1-e338-4976-83dc-c22231d3c657` | `LarsenShiftedCarmichael.lemma_9_5_split` |
| helper | `LarsenShiftedCarmichael.p246y_primes` | Proved | `2722f752` | `07f549d3-13d0-4113-a724-b5167652aeb0` | — |
| helper | `LarsenShiftedCarmichael.p246y_sqmod` | Proved | `26894f41` | `ca69f6ab-76ec-4ca5-b602-ef248c16edd8` | — |
| helper | `LarsenShiftedCarmichael.p246y_verify` | Proved | `41c98fc5` | `0ba7333e-8685-41d7-83d3-ea47d3b33b2c` | `LarsenShiftedCarmichael.p246y_sqmod` |
| helper | `LarsenShiftedCarmichael.p246z_dichotomy` | Proved | `a1fbeb5b` | `be1145d3-72f0-433c-b0a3-6540e469417b` | `LarsenShiftedCarmichael.p246z_two_dual` |
| helper | `LarsenShiftedCarmichael.p246z_eff_size` | Proved | `25e02aaf` | `b499a646-2b66-49a0-a05c-adcb682cf058` | — |
| helper | `LarsenShiftedCarmichael.p246z_greedy` | Proved | `453d71ac` | `d3ab9cb2-5736-4790-8ed2-54f6d1c8c08b` | — |
| helper | `LarsenShiftedCarmichael.p246z_jacobi_sum` | Proved | `ce1eb4f0` | `6880de1c-ce8c-43df-a617-929da5376b46` | — |
| helper | `LarsenShiftedCarmichael.p246z_lemma_4_6` | Proved | `521d2668` | `acb8e911-bdc2-415c-ac49-27827ddf8131` | `LarsenShiftedCarmichael.p246z_sieve`, `LarsenShiftedCarmichael.p246z_eff_size`, `LarsenShiftedCarmichael.p246z_per_modulus` |
| helper | `LarsenShiftedCarmichael.p246z_per_modulus` | Proved | `643b8b5a` | `ad79a444-e790-4325-b3a3-531eede2ce85` | `LarsenShiftedCarmichael.p246z_dichotomy`, `LarsenShiftedCarmichael.p246z_quad_char`, `LarsenShiftedCarmichael.p246z_greedy` |
| helper | `LarsenShiftedCarmichael.p246z_quad_amplify` | Proved | `6114c7b4` | `fd8af6cd-7080-490a-b3c7-2dd6cd7f9aa2` | `LarsenShiftedCarmichael.p246z_quad_mean` |
| helper | `LarsenShiftedCarmichael.p246z_quad_char` | Proved | `01c2a06f` | `d85136c1-14df-4dbc-ae9c-ccb51883291c` | — |
| helper | `LarsenShiftedCarmichael.p246z_quad_mean` | Proved | `4c08ceb0` | `745f8136-469a-410d-8675-4fe320df2bf0` | `LarsenShiftedCarmichael.p246z_jacobi_sum` |
| helper | `LarsenShiftedCarmichael.p246z_sieve` | Proved | `b77a2762` | `ae76bd85-66c1-417d-8288-9681b38d1d38` | `LarsenShiftedCarmichael.p246z_quad_amplify` |
| helper | `LarsenShiftedCarmichael.p246z_two_dual` | Proved | `30929e3b` | `4cbd3bb0-0941-42fa-bff3-9faadd228ec7` | — |
| helper | `LarsenShiftedCarmichael.p246z_two_part` | Proved | `62388fbe` | `a5002e03-a419-4794-8196-e7c0ecf0b2e4` | — |
| helper | `LarsenShiftedCarmichael.p246z_zero_sum_piece` | Proved | `a4165def` | `91b67acc-9a30-4e10-8c61-0cf63a760da4` | — |

## Platform theorems outside the mission

| Lean name | Theorem id | Status | Role | Accepted proof by | Imported by |
|---|---|---|---|---|---|
| `ABCarmichael.bombieri_vinogradov` | `32c69cbe-d8b2-53e2-a695-00a1308241f7` | Proved | imported platform theorem | (see the platform) | `LarsenShiftedCarmichael.p246j_sifted_lower`, `LarsenShiftedCarmichael.p246m_bvap`, `LarsenShiftedCarmichael.p246m_pnt`, `LarsenShiftedCarmichael.p246p_bvsum`, `LarsenShiftedCarmichael.p246q_plus_survivors`, `LarsenShiftedCarmichael.p246q_survivors`, `LarsenShiftedCarmichael.p246s_class_count`, `LarsenShiftedCarmichael.p246s_sifted_lower` |
| `ABCarmichael.brun_titchmarsh_mv` | `8197add1-dd59-520d-8bc6-47720bf69a35` | Proved | imported platform theorem | (see the platform) | `LarsenShiftedCarmichael.p246p_recipap`, `LarsenShiftedCarmichael.p246u_bt_recip` |
| `ABCarmichael.classification` | `a874f61f-34a9-57b0-8e07-b555d572779a` | Proved | imported platform theorem | (see the platform) | `LarsenShiftedCarmichael.cor_1_4`, `LarsenShiftedCarmichael.cor_every_b` |
| `ArtinPrimitiveRoots.mertens_prime_reciprocals` | `4d30bcc4-4fed-4f27-8016-77311a1cb137` | Proved | imported platform theorem | (see the platform) | `LarsenShiftedCarmichael.p246r_asymp` |
| `ArtinPrimitiveRoots.mertens_product` | `fe3358fb-cb55-41dd-b18d-946e48527d97` | Proved | imported platform theorem | (see the platform) | `LarsenShiftedCarmichael.p246u_sing`, `LarsenShiftedCarmichael.p246u_twoval` |
| `ArtinPrimitiveRoots.multiplicative_large_sieve` | `bca6f0b1-35e1-4320-ac57-776fa37ee430` | Proved | imported platform theorem | (see the platform) | `LarsenShiftedCarmichael.p246r_atypical` |
| `ArtinPrimitiveRoots.psi_prime_number_theorem` | `602312bc-4b5d-419c-bc5f-dcb64e83f854` | Proved | imported platform theorem | (see the platform) | `LarsenShiftedCarmichael.larsen_lemma_5` |
| `ArtinPrimitiveRoots.psi_small_conductor_bound` | `f3731b95-55e2-4baa-bcb1-af3bf06be634` | Proved | imported platform theorem | (see the platform) | `LarsenShiftedCarmichael.larsen_lemma_5` |
| `BombieriVinogradov.VaughanMeanValue.vaughanMean_le_sourceScale_nat` | `378aada3-f440-5101-9c28-fa780d1cb6ed` | Proved | imported platform theorem | (see the platform) | `LarsenShiftedCarmichael.larsen_lemma_4` |
| `Complex.exists_forall_norm_Gamma_le_mul_exp_and_exp_le_mul_norm_Gamma_of_re_mem_Icc_of_one_le_abs_im` | `e820e6f6-16ac-5143-abd3-035156eea834` | Proved | imported platform theorem | (see the platform) | `LarsenShiftedCarmichael.p246i_gdecay`, `LarsenShiftedCarmichael.p246i_nudecay` |
| `Complex.gamma_ratio_fixed_shift_vertical_bound` | `20e39f57-31ae-4b78-a16b-0300ee00fb9a` | Proved | imported platform theorem | (see the platform) | `LarsenShiftedCarmichael.p246i_gdecay`, `LarsenShiftedCarmichael.p246i_gint`, `LarsenShiftedCarmichael.p246i_growth`, `LarsenShiftedCarmichael.p246i_nudecay` |
| `GapTwo.Chen.at_five` | `e53931aa-aa21-568b-8c85-fa5ff7185801` | Proved | imported platform theorem | (see the platform) | `LarsenShiftedCarmichael.p246p_lower` |
| `HigherCarmichael.davenport_bound` | `614ac437-6d53-57e7-8f34-e0651771fa57` | Proved | imported platform theorem | (see the platform) | `LarsenShiftedCarmichael.lemma_4_8_davenport`, `LarsenShiftedCarmichael.p246d_products`, `LarsenShiftedCarmichael.prop_9_2_even_target` |
| `HughesCSP.LeanLabBV.PNTPort.DirichletZF.one_exceptional` | `bac35582-3aba-5aa7-80d6-9a278cb316b2` | Proved | imported platform theorem | (see the platform) | `LarsenShiftedCarmichael.p246l_l6unique` |
| `HughesCSP.Paper.pollack_brun_upper_corrected` | `bb79a02d-9587-5afd-b1d1-a5fe1d321222` | Proved | imported platform theorem | (see the platform) | `LarsenShiftedCarmichael.larsen_lemma_3`, `LarsenShiftedCarmichael.lemma_4_3_minus`, `LarsenShiftedCarmichael.p246u_rough_upper`, `LarsenShiftedCarmichael.p246u_twoval` |
| `KStar.IdealCounting.card_ideals_le_tuples` | `30e1db02-e86a-45ab-90f9-b02b17ee5c54` | Proved | imported platform theorem | (see the platform) | `LarsenShiftedCarmichael.p246i_upper`, `LarsenShiftedCarmichael.p246n_hsl` |
| `KStar.IdealCounting.card_tuples_le` | `2cfa0b0f-bab5-4b79-b109-37dc9cb68a38` | Proved | imported platform theorem | (see the platform) | `LarsenShiftedCarmichael.p246i_upper`, `LarsenShiftedCarmichael.p246n_hsl` |
| `L2MinusVanishing.p245e_fl_upper` | `452beff1-7e5f-51d5-92eb-bc5ad5b535e7` | Proved | imported platform theorem | (see the platform) | `LarsenShiftedCarmichael.p246p_pairsieve` |
| `LinearSetReconciliation327.Main.lemma_4_1` | `64616e85-2370-4fb9-b86c-79425af7645d` | Proved | imported platform theorem | (see the platform) | `LarsenShiftedCarmichael.p246d_choice` |
| `MathlibNt.SieveTheory.exists_actual_lowerRosser_jr_powerBudget` | `f8f7f93e-3964-5727-abb8-c6b5c1d6bb5a` | Proved | imported platform theorem | (see the platform) | `LarsenShiftedCarmichael.larsen_lemma_2`, `LarsenShiftedCarmichael.lemma_4_2_minus`, `LarsenShiftedCarmichael.p246p_rosser`, `LarsenShiftedCarmichael.p246q_plus_survivors`, `LarsenShiftedCarmichael.p246q_survivors` |
| `MertensTheorems.mertens_second` | `1e9b6ab8-670b-4ffa-88f9-7a1dd65658fe` | Proved | imported platform theorem | (see the platform) | `LarsenShiftedCarmichael.larsen_lemma_3`, `LarsenShiftedCarmichael.lemma_4_3_minus`, `LarsenShiftedCarmichael.p246g_l2_dim_one`, `LarsenShiftedCarmichael.p246j_two_inert`, `LarsenShiftedCarmichael.p246p_locprod`, `LarsenShiftedCarmichael.p246p_wprod`, `LarsenShiftedCarmichael.p246s_inert_omega`, `LarsenShiftedCarmichael.p246s_split_recip`, `LarsenShiftedCarmichael.p246s_two_inert`, `LarsenShiftedCarmichael.p246u_rint`, `LarsenShiftedCarmichael.p246u_window` |
| `NumberField.exists_completedDedekindZeta_package` | `7f1aa5b8-5c71-5ea9-9805-e278dd59f14d` | Proved | imported platform theorem | (see the platform) | `LarsenShiftedCarmichael.p246i_contin` |
| `NumberField.exists_norm_sub_one_mul_dedekindZeta_continuation_le_mul_exp_mul_im_sq` | `616197a5-15ab-5fe8-8e05-7ca67902c97c` | Proved | imported platform theorem | (see the platform) | `LarsenShiftedCarmichael.p246i_growth` |
| `PhragmenLindelof.exists_norm_le_mul_one_add_abs_im_rpow_of_vertical_strip` | `40726dc6-1347-574d-9c62-e0dd6538fc48` | Proved | imported platform theorem | (see the platform) | `LarsenShiftedCarmichael.p246i_gdecay`, `LarsenShiftedCarmichael.p246i_growth`, `LarsenShiftedCarmichael.p246i_nudecay` |
| `SWPort.Davenport.logDeriv_LFunction_region_bound` | `884918dd-54a9-4609-8b7d-ed4b88d38526` | Proved | imported platform theorem | (see the platform) | `LarsenShiftedCarmichael.p246o_zeta_inv` |
| `SWPort.Davenport.psi_char_of_region` | `5b54cbc4-e957-46aa-a69d-ba8d97fef7f7` | Proved | imported platform theorem | (see the platform) | `LarsenShiftedCarmichael.p246l_l6region` |
| `SWPort.Davenport.siegel_zero` | `703d9f34-e4b4-4bcb-9450-6a3b28aa0d64` | Proved | imported platform theorem | (see the platform) | `LarsenShiftedCarmichael.larsen_lemma_6` |
| `SWPort.Davenport.zero_free_region` | `cf5fec90-27e4-4617-a6fe-2dd0eef76a4d` | Proved | imported platform theorem | (see the platform) | `LarsenShiftedCarmichael.p246l_l6region` |
| `SWPort.Davenport.zeta_zero_free_region` | `f054cd95-77a2-429b-8dc8-31b38c607856` | Proved | imported platform theorem | (see the platform) | `LarsenShiftedCarmichael.p246o_zeta_inv` |
| `Zeta23.StirlingVert.digamma_stirling` | `0d2e50fb-fdc7-47be-ad04-d41bc947a65c` | Proved | imported platform theorem | (see the platform) | `LarsenShiftedCarmichael.p246t_gamlow`, `LarsenShiftedCarmichael.p246t_kphase` |
