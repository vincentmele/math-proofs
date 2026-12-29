# Prove2Me mission `7562bf64-bbd4-403d-9c96-ddb5e8cb0536`

**How often $L_2^-(n)$ vanishes: odd composites without quadratic Frobenius liars of Jacobi symbol $-1$**

The formal statements and accepted proofs of the paper *Odd composites without quadratic Frobenius liars of Jacobi
symbol −1* (`papers/2026-frobenius-liars/`, version of 26 December 2026), on the Prove2Me platform:
https://prove2.me/missions/7562bf64-bbd4-403d-9c96-ddb5e8cb0536. Exported on 2026-12-27, from GET records read 10:20-10:50 UTC, by GET requests only. Mission status at
export: **Proved**; visibility at export: private (the mission is made public after the
paper's release). 108 of the 110 theorems of the namespace `L2MinusVanishing` read
Proved: 2 of the 2 goals, 33 of the 33 milestones of the paper's statements, 8 of the
10 milestones of its first version, and 65 of the 65 helper theorems. The two Open theorems are statements of the first version that this version does
not use (a case of Theorem 1 of Granville and Koukoulopoulos, and a count derived from it).

The mission was launched with the statements of the paper's first version (definition bundle `L2MinusVanishing`) and
extended with a second bundle, `L2MinusVanishingV2`, and the statements of this version. The statement numbers in the
milestone titles are those of the paper; the theorem names, titles and source fields of the first version's statements
keep that version's numbers (for example `lemma_4_5_kappa_limit` is Lemma 4.6 of the paper). `papers/2026-frobenius-liars/FORMAL.md`
matches each numbered statement of the paper to its Lean name.

- `definitions/`: the two definition bundles, as published.
- `statements/`: each theorem's published module (preamble, blank line, `formal_statement`).
- `submitted/`: the accepted solution files, byte for byte as Prove2Me returns them.
- `records/theorems/`: each theorem's GET record, without the platform's checking-model texts (`audits`, `readback`).
- `records/submissions/`: each accepted submission's GET record with its explanation, without the account id and the
  internal storage path.
- `manifest.json`: ids, roles, statuses, the accepted submission of each theorem (with the SHA-256 of its file), and the
  platform theorems each accepted file imports.
- `closure/`: which platform theorems the accepted proofs rest on, through a chosen tree of accepted proofs (tree B), and what every choice has in common (its README).

Every accepted file was submitted by the account `vincentmele`. Some import public platform theorems from outside the
mission; those are listed at the end and are not copied here. Their proofs are the platform's; they have not been
refereed. Built with stock Lean in `lean/` of this repository (`lean/FROBENIUS-LIARS-BUILD.md`): 77 of the mission's 108 Proved theorems (24 items, 21 of them statements of the paper with Goal 1 among them, and 53 helper theorems), with every platform theorem and definition bundle they rest on, `ArtinPrimitiveRoots.mertens_product` among them. The other 31 (19 items: the other 14 statements of the paper, Goal 2 among them, and five milestones of its first version; and 12 helper theorems) rest on `TaoFivePrimes.mawia_reciprocal_sum_bound` and, through it, on the platform's formal proofs, by other contributors, that ζ(s) and certain Dirichlet and Hecke L-functions do not vanish for Re s > 7/8. All 108 are built with stock Lean in a separate repository, https://github.com/vincentmele/math-proofs-vendored-closure, which holds the whole closure of their accepted proofs, those proofs included (commit `6f1bdf9`, its `BUILD.md`; `lean/closure-manifest/MANIFEST.tsv` lists its files with their SHA-256). There 4,018 of the 4,021 vendored statements are byte-identical to the platform's text; the other three (`TaoFivePrimes.rosser_schoenfeld_theta_lower_finite_large_{low,mid,high}`) differ only in line endings (the platform text has CR LF). No Proved theorem of the mission is left to Prove2Me alone; the two milestones of the first version that are Open have no accepted proof.

## Goals and milestones of the paper

| Item | Lean name | Status | Theorem id | Submission used | Platform theorems it imports |
|---|---|---|---|---|---|
| Goal: Theorem 1.2 | `L2MinusVanishing.thm_1_2_mod12` | Proved | `3be1f904` | `dfeb250f-a228-4434-9d69-8b52ce1be90b` | `L2MinusVanishing.cor_2_5` |
| Goal: Theorem 1.3(ii) | `L2MinusVanishing.thm_1_3_ii_asymptotic` | Proved | `e17b8619` | `3c1a1357-dba7-4ddb-b549-37aa24894c39` | `L2MinusVanishing.cor_5_4_lower_half`, `L2MinusVanishing.thm_1_3_ii_upper_half`, `L2MinusVanishing.kappa0_bounds` |
| Fiori–Shallue, Proposition 8 | `L2MinusVanishing.fs_prop_8` | Proved | `6b50a53c` | `bb934d87-d621-42ab-8ee1-247e694c456d` | — |
| Fiori–Shallue, Lemma 14 | `L2MinusVanishing.fs_lemma_14` | Proved | `88558f87` | `1f5ba041-4ed6-43c9-985a-187d93b6328d` | `L2MinusVanishing.p245a_local_iff`, `L2MinusVanishing.p245a_unit_iff`, `L2MinusVanishing.p245a_range_card`, `L2MinusVanishing.p245a_split_count` |
| Fiori–Shallue, Lemma 15 | `L2MinusVanishing.fs_lemma_15` | Proved | `1f58a4fd` | `73584f84-d692-4499-86fe-9543611634da` | `L2MinusVanishing.p245a_local_iff`, `L2MinusVanishing.p245a_unit_iff`, `L2MinusVanishing.p245a_range_card`, `L2MinusVanishing.p245a_inert_count` |
| Fiori–Shallue, Theorem 16 | `L2MinusVanishing.fs_theorem_16` | Proved | `ab479a83` | `f509c428-854e-485e-8ee2-2f091ceedeef` | `L2MinusVanishing.fs_prop_8`, `L2MinusVanishing.p245a_local_iff`, `L2MinusVanishing.p245a_crt_sum`, `L2MinusVanishing.p245a_jacobi_factor` |
| Theorem 2.1 | `L2MinusVanishing.thm_2_1_product_formula` | Proved | `5805378b` | `f78c1245-48dc-43a4-bf8a-515009649d16` | `L2MinusVanishing.fs_lemma_14`, `L2MinusVanishing.fs_lemma_15`, `L2MinusVanishing.fs_theorem_16` |
| Lemma 2.2 | `L2MinusVanishing.lemma_2_2_expansion` | Proved | `63b2622a` | `500fad14-abfe-4ce6-a406-2f26a62090b3` | `L2MinusVanishing.thm_2_1_product_formula`, `L2MinusVanishing.p245b_uv_basic` |
| Lemma 2.3 | `L2MinusVanishing.lemma_2_3_local_factors` | Proved | `6f4210fc` | `27e4af36-587d-4fec-888c-ba1c342fbffc` | `L2MinusVanishing.p245b_uv_basic` |
| Theorem 2.4 | `L2MinusVanishing.thm_2_4_criterion` | Proved | `cf8547a5` | `aa0c50c4-d86a-4f05-b27a-a2f6a00c5537` | `L2MinusVanishing.lemma_2_2_expansion` |
| Corollary 2.5 | `L2MinusVanishing.cor_2_5` | Proved | `70fecee6` | `d57cddf4-17bd-4524-8469-05a9f7aa55bf` | `L2MinusVanishing.lemma_2_2_expansion`, `L2MinusVanishing.lemma_2_3_local_factors`, `L2MinusVanishing.thm_2_4_criterion` |
| Proposition 3.1 | `L2MinusVanishing.prop_3_1_density` | Proved | `effaa358` | `4a2ebaa2-6e72-49d0-8efd-0e791b8b5704` | `L2MinusVanishing.thm_1_2_mod12` |
| Corollary 1.4 | `L2MinusVanishing.cor_1_4_asymptotic` | Proved | `06895663` | `9b390ad4-3249-4a86-986a-560b98f59868` | `L2MinusVanishing.prop_3_1_density`, `L2MinusVanishing.thm_1_3_ii_asymptotic`, `L2MinusVanishing.lemma_4_4_brun_titchmarsh`, `L2MinusVanishing.kappa0_bounds` |
| Halberstam–Richert (3.2) | `L2MinusVanishing.hr_eq_3_2` | Proved | `f23a2a7e` | `f26ba787-ec41-4ba8-b3d8-f4cc1c988910` | `L2MinusVanishing.p245d_hr_finite`, `L2MinusVanishing.p245d_hr_asymptotic` |
| Lemma 4.1 | `L2MinusVanishing.lemma_4_1_brun_progression` | Proved | `fe419c54` | `f87d696e-0ebb-458d-9b0d-8dce7e7b67f4` | `ArtinPrimitiveRoots.mertens_product`, `L2MinusVanishing.p245m_prog_sift`, `L2MinusVanishing.p245e_rankin` |
| Lemma 4.2 | `L2MinusVanishing.lemma_4_2_fundamental_lemma` | Proved | `b930f034` | `168f24d3-3591-4dec-9368-d9fad05282fa` | `L2MinusVanishing.p245e_fl_upper`, `L2MinusVanishing.p245e_fl_core` |
| Lemma 4.3 | `L2MinusVanishing.lemma_4_3_bombieri_instance` | Proved | `e6a868cd` | `96a79acc-6153-4cdb-8666-3e6f53b96a85` | `ArtinPrimitiveRoots.mertens_product`, `ABCarmichael.bombieri_vinogradov` |
| Lemma 4.4 | `L2MinusVanishing.lemma_4_4_brun_titchmarsh` | Proved | `fe24d97a` | `43cc8b11-f3b0-4fda-941e-211dbe5c934b` | `ABCarmichael.brun_titchmarsh_mv` |
| Lemma 4.5 | `L2MinusVanishing.lemma_4_5_siegel_walfisz_pi` | Proved | `f2cb597b` | `284c5dfd-0a9e-4b3d-8722-e4db1cb03b73` | `ArtinPrimitiveRoots.siegel_walfisz` |
| Lemma 4.6 | `L2MinusVanishing.lemma_4_5_kappa_limit` | Proved | `f9e4fade` | `2c3ba70f-56f7-46f8-a11a-7882471369ec` | `ArtinPrimitiveRoots.mertens_product`, `L2MinusVanishing.p245d_kappa_multipliable` |
| Lemma 4.6 (numerical value) | `L2MinusVanishing.kappa0_bounds` | Proved | `a596f99c` | `cf29aa34-8807-4737-b5cb-38433ef6bc2c` | `L2MinusVanishing.p245d_kappa_multipliable`, `L2MinusVanishing.p245d_kappa_prod_lo`, `L2MinusVanishing.p245d_kappa_prod_hi`, `L2MinusVanishing.p245d_euler_gamma` |
| Lemma 4.7 | `L2MinusVanishing.lemma_4_6_bt_sum` | Proved | `b47c383e` | `bb6e09f1-24d0-472f-81fa-4664e7f3ee93` | `ABCarmichael.brun_titchmarsh_mv` |
| Lemma 4.8 | `L2MinusVanishing.lemma_4_8_rankin_lower` | Proved | `536ac87f` | `59623e58-d6c1-4004-ab7c-d11ca808eead` | `L2MinusVanishing.hr_eq_3_2`, `L2MinusVanishing.p245h_rankin_split`, `L2MinusVanishing.p245h_rankin_ratio` |
| Lemma 4.9 | `L2MinusVanishing.lemma_4_9_rankin_upper` | Proved | `3b7798e6` | `4e88387d-57ac-4de3-87bb-16cae4e9922f` | `L2MinusVanishing.hr_eq_3_2`, `L2MinusVanishing.p245h_rankin_split`, `L2MinusVanishing.p245h_rankin_ratio`, `ArtinPrimitiveRoots.mertens_product` |
| Lemma 4.10 | `L2MinusVanishing.lemma_4_10_chernoff` | Proved | `60aee207` | `942b20a0-3fb9-43f7-a0a3-17e8030bfff3` | `L2MinusVanishing.p245h_chernoff_markov`, `L2MinusVanishing.p245h_chernoff_prod` |
| Halberstam–Richert (3.52) | `L2MinusVanishing.hr_eq_3_52_instance` | Proved | `cf027112` | `7f03ec8a-a665-4b64-be18-d85077124cf6` | — |
| Lemma 4.11 | `L2MinusVanishing.lemma_4_11_shifted_sieve_subsets` | Proved | `38482502` | `c0781210-e12f-41a6-9d84-bf0ffb941295` | `L2MinusVanishing.lemma_4_2_fundamental_lemma`, `L2MinusVanishing.p245e_li_facts`, `L2MinusVanishing.p245e_shifted_omega2`, `L2MinusVanishing.p245e_shifted_r0`, `L2MinusVanishing.p245e_shifted_r1` |
| Lemma 5.1 | `L2MinusVanishing.lemma_5_1_family_qmP` | Proved | `0bdd5080` | `4be2ea1b-48d5-478f-b951-908f0dc1d0a4` | `L2MinusVanishing.lemma_2_2_expansion`, `L2MinusVanishing.lemma_2_3_local_factors`, `L2MinusVanishing.thm_2_4_criterion`, `L2MinusVanishing.p245j_ap_window` |
| Lemma 5.2 | `L2MinusVanishing.lemma_5_2_bad_primes` | Proved | `b1f35b2b` | `c1507a24-3c54-4f72-837f-5c25154a3de0` | `L2MinusVanishing.lemma_4_11_shifted_sieve_subsets`, `L2MinusVanishing.p245j_li_bounds`, `L2MinusVanishing.p245j_bracket`, `L2MinusVanishing.p245j_abel_upper`, `TaoFivePrimes.mawia_reciprocal_sum_bound` |
| Proposition 5.3 | `L2MinusVanishing.prop_5_3_lower` | Proved | `ccbb515a` | `55b07a91-52ef-4c25-ac72-b53dd0eb928e` | `L2MinusVanishing.lemma_5_2_bad_primes`, `L2MinusVanishing.p245j_mertens_p`, `L2MinusVanishing.p245j_s1_lower`, `L2MinusVanishing.p245j_v1_lower`, `L2MinusVanishing.p245j_qw_bounds`, `L2MinusVanishing.p245j_ap_window` |
| Corollary 5.4 | `L2MinusVanishing.cor_5_4_lower_half` | Proved | `271592c8` | `7a3829ce-71ad-4182-91da-0629fd66a8db` | `L2MinusVanishing.prop_5_3_lower`, `L2MinusVanishing.lemma_4_5_kappa_limit` |
| Lemma 6.1 | `L2MinusVanishing.lemma_6_1_key_step` | Proved | `9713b39a` | `e871cb80-2647-4257-a5de-71cae129a781` | `L2MinusVanishing.lemma_2_2_expansion`, `L2MinusVanishing.lemma_2_3_local_factors`, `L2MinusVanishing.thm_2_4_criterion` |
| Theorem 1.3(ii), Section 6, Step 1 | `L2MinusVanishing.sec6_step1_exceptional` | Proved | `56916d5f` | `5dde3a7d-a905-4bdf-923d-891a3e0986d6` | `L2MinusVanishing.lemma_4_9_rankin_upper` |
| Theorem 1.3(ii), Section 6, Step 4 | `L2MinusVanishing.sec6_step4_sifting_density` | Proved | `889b005d` | `c02b79ac-e695-4ea9-b4af-42e85ac38b5d` | `L2MinusVanishing.lemma_4_11_shifted_sieve_subsets`, `L2MinusVanishing.p245f_abel` |
| Theorem 1.3(ii), upper half (Section 6, Steps 1–5) | `L2MinusVanishing.thm_1_3_ii_upper_half` | Proved | `c7c69140` | `1edc0d70-0351-48a2-b949-6fb52f9a2fbf` | `L2MinusVanishing.p245k_decomp`, `L2MinusVanishing.sec6_step4_sifting_density`, `L2MinusVanishing.p245k_rsum`, `L2MinusVanishing.lemma_4_5_kappa_limit`, `L2MinusVanishing.kappa0_bounds` |

## Milestones of the first version (not used by the paper)

| Item | Lean name | Status | Theorem id | Submission used | Platform theorems it imports |
|---|---|---|---|---|---|
| Lemma 4.1 of version 1 | `L2MinusVanishing.lemma_4_1_brun_instance` | Proved | `4d94dbd4` | `06ce86b1-4dd9-476d-b3af-9b427e48ff71` | `ArtinPrimitiveRoots.mertens_product`, `L2MinusVanishing.p245e_sift_bound`, `L2MinusVanishing.p245e_rankin` |
| Lemma 4.7 of version 1 | `L2MinusVanishing.lemma_4_7_shifted_sieve` | Proved | `598acf19` | `83c2e02a-cda4-444f-ad59-ac9db40c1338` | `L2MinusVanishing.lemma_4_2_fundamental_lemma`, `L2MinusVanishing.p245e_li_facts`, `L2MinusVanishing.p245e_shifted_omega2`, `L2MinusVanishing.p245e_shifted_setup`, `L2MinusVanishing.p245e_shifted_r0`, `L2MinusVanishing.p245e_shifted_r1` |
| Lemma 4.8 of version 1 | `L2MinusVanishing.lemma_4_8_key_step` | Proved | `de1a978f` | `aa3dfe0a-b811-474e-9368-cf7a8f78d031` | `L2MinusVanishing.lemma_2_2_expansion`, `L2MinusVanishing.lemma_2_3_local_factors`, `L2MinusVanishing.thm_2_4_criterion` |
| Lemma 5.1 of version 1 | `L2MinusVanishing.lemma_5_1_siegel_walfisz` | Proved | `8c28f1ed` | `8aaeb62e-05d1-41f9-9073-53252d9a2b76` | `ArtinPrimitiveRoots.psi_small_conductor_bound`, `ArtinPrimitiveRoots.psi_prime_number_theorem` |
| Lemma 5.2 of version 1 | `L2MinusVanishing.lemma_5_2_gk_instance` | Open | `e7a6e36c` | — (no proof) | — |
| Lemma 5.3 of version 1 | `L2MinusVanishing.lemma_5_3_family` | Proved | `395de0d3` | `39e77049-9ebb-460e-8b93-6c77d51e2e12` | `L2MinusVanishing.lemma_2_2_expansion`, `L2MinusVanishing.lemma_2_3_local_factors`, `L2MinusVanishing.thm_2_4_criterion` |
| Proposition 5.4 of version 1 | `L2MinusVanishing.prop_5_4_count` | Open | `5cbd707a` | — (no proof) | — |
| Corollary 1.4 of version 1 | `L2MinusVanishing.cor_1_4` | Proved | `9b8ee9f0` | `54afb041-6746-48b5-b3ab-5d7ea0c767e5` | `L2MinusVanishing.prop_3_1_density`, `L2MinusVanishing.thm_1_3_ii_upper`, `L2MinusVanishing.thm_1_3_iii_lower` |
| Theorem 1.3(ii) of version 1 | `L2MinusVanishing.thm_1_3_ii_upper` | Proved | `88d3e365` | `4741c803-48f7-404d-b494-45fd15564019` | `L2MinusVanishing.kappa0_bounds`, `L2MinusVanishing.lemma_4_1_brun_instance`, `L2MinusVanishing.lemma_4_8_key_step`, `L2MinusVanishing.p245f_n2_cover`, `L2MinusVanishing.p245f_n2_sums`, `L2MinusVanishing.p245f_sum_lower` |
| Theorem 1.3(iii) of version 1 | `L2MinusVanishing.thm_1_3_iii_lower` | Proved | `432f7e29` | `fe30dc22-c459-47a6-ad1b-d4902856606c` | `L2MinusVanishing.cor_5_4_lower_half` |

## Helper theorems (parts of longer proofs)

| Item | Lean name | Status | Theorem id | Submission used | Platform theorems it imports |
|---|---|---|---|---|---|
| helper | `L2MinusVanishing.p245a_crt_sum` | Proved | `08b6cf22` | `702ae0ca-2c2a-45b2-abe6-f1a96fc59671` | — |
| helper | `L2MinusVanishing.p245a_field_count` | Proved | `8e8ef222` | `bff444cb-a702-4086-83b7-7fb75307bc79` | — |
| helper | `L2MinusVanishing.p245a_inert_count` | Proved | `44c0210d` | `4849fb71-b418-47d6-a0c8-000914ec9ff5` | `L2MinusVanishing.p245a_unit_iff`, `L2MinusVanishing.p245a_sqrt_lift`, `L2MinusVanishing.p245a_inert_omega` |
| helper | `L2MinusVanishing.p245a_inert_omega` | Proved | `76ff3141` | `bafd0d5b-a7d9-4b24-819b-a9b3c2995edd` | `L2MinusVanishing.p245a_unit_iff`, `L2MinusVanishing.p245a_torsion_bij`, `L2MinusVanishing.p245a_field_count`, `L2MinusVanishing.p245a_sqrt_lift` |
| helper | `L2MinusVanishing.p245a_jacobi_factor` | Proved | `bc7f4566` | `68843831-dd9c-4da9-8fc7-c5ff99aa7948` | — |
| helper | `L2MinusVanishing.p245a_local_iff` | Proved | `e2d2fae9` | `e7c1d32a-8dd1-43c1-bd0d-51fca5ac7160` | — |
| helper | `L2MinusVanishing.p245a_range_card` | Proved | `b0c84210` | `5fccff48-bf55-40a0-8336-53a71c503297` | — |
| helper | `L2MinusVanishing.p245a_split_count` | Proved | `98e5d729` | `06212e61-bfbf-4b4c-b7bc-351f1a38a941` | `L2MinusVanishing.p245a_unit_iff`, `L2MinusVanishing.p245a_torsion_bij`, `L2MinusVanishing.p245a_field_count`, `L2MinusVanishing.p245a_sqrt_lift` |
| helper | `L2MinusVanishing.p245a_sqrt_lift` | Proved | `1973f957` | `9f0998b5-0d01-4718-a004-8a8bdfcfbf72` | — |
| helper | `L2MinusVanishing.p245a_torsion_bij` | Proved | `1739220e` | `51d3deba-712d-4a64-81dd-15c289d0e564` | — |
| helper | `L2MinusVanishing.p245a_unit_iff` | Proved | `3499c62d` | `d6af2249-8216-4272-ab23-a3337a6abd28` | — |
| helper | `L2MinusVanishing.p245b_uv_basic` | Proved | `b7980244` | `580712c5-15d3-4764-9e7d-b0445f801570` | — |
| helper | `L2MinusVanishing.p245d_euler_gamma` | Proved | `23712509` | `3fb7a97c-9b7b-4ceb-b7b5-71973c9755a8` | — |
| helper | `L2MinusVanishing.p245d_hr_asymptotic` | Proved | `c9d8a633` | `44c636fe-78e4-499a-b1a4-fea1b48bdd15` | `TaoFivePrimes.mawia_reciprocal_sum_bound` |
| helper | `L2MinusVanishing.p245d_hr_finite` | Proved | `3fa9c2bf` | `0e99b431-9b62-4dfb-b253-1e0ae1cbf8fc` | — |
| helper | `L2MinusVanishing.p245d_kappa_multipliable` | Proved | `c582f877` | `7f9c29fa-ed58-42df-8599-9fe38e961930` | — |
| helper | `L2MinusVanishing.p245d_kappa_prod_hi` | Proved | `83570922` | `d866ca53-7c56-4b39-b76e-784928600746` | — |
| helper | `L2MinusVanishing.p245d_kappa_prod_lo` | Proved | `3bb77d2c` | `7fc6c604-7d20-4082-900b-6b0aa41197dd` | — |
| helper | `L2MinusVanishing.p245e_fl_blocks` | Proved | `efe6035b` | `1296a104-ba48-4eb4-8ac6-4202d02fdaba` | — |
| helper | `L2MinusVanishing.p245e_fl_bonf` | Proved | `06606e80` | `d344f2a8-935e-4d80-bb52-a2d0eae0cdb1` | — |
| helper | `L2MinusVanishing.p245e_fl_comb` | Proved | `91df7f57` | `ef6aa087-2136-4742-9696-8b9211c0330c` | `L2MinusVanishing.p245e_fl_bonf` |
| helper | `L2MinusVanishing.p245e_fl_core` | Proved | `691cccfb` | `b312a871-e992-4a2d-b697-5bada479740d` | `L2MinusVanishing.p245e_fl_w`, `L2MinusVanishing.p245e_fl_comb`, `L2MinusVanishing.p245e_fl_main`, `L2MinusVanishing.p245e_fl_blocks`, `L2MinusVanishing.p245e_fl_param` |
| helper | `L2MinusVanishing.p245e_fl_main` | Proved | `1918fba7` | `e581e4a6-acce-4d32-9b56-89c3ce9f8abb` | `L2MinusVanishing.p245e_fl_bonf` |
| helper | `L2MinusVanishing.p245e_fl_param` | Proved | `0b8a03c5` | `369d2590-7c76-41eb-8664-0c9bf63e7b42` | — |
| helper | `L2MinusVanishing.p245e_fl_polylog` | Proved | `3faa7dea` | `ccd736d8-e84f-4cfb-ab86-cf6666c67d7a` | `ArtinPrimitiveRoots.mertens_product` |
| helper | `L2MinusVanishing.p245e_fl_rankin` | Proved | `708462d5` | `ceb13663-ecf3-4f14-b4f7-3ea5cb36691a` | — |
| helper | `L2MinusVanishing.p245e_fl_rem` | Proved | `1da9425f` | `a44c1f75-2f5b-4da3-86ef-20104c7fbaff` | — |
| helper | `L2MinusVanishing.p245e_fl_sift` | Proved | `48a9433c` | `c77fecb9-0e3b-4429-82b9-57aebfa0b6fe` | `SelbergSieve.selberg_bound_simple` |
| helper | `L2MinusVanishing.p245e_fl_upper` | Proved | `452beff1` | `210f3606-6250-40b5-bf24-355e12b5dd09` | `L2MinusVanishing.p245e_fl_w`, `L2MinusVanishing.p245e_fl_rankin`, `L2MinusVanishing.p245e_fl_sift`, `L2MinusVanishing.p245e_fl_polylog`, `L2MinusVanishing.p245e_fl_rem` |
| helper | `L2MinusVanishing.p245e_fl_w` | Proved | `247c7867` | `4b6b18e4-7dfb-4b9e-bcab-9929bc1d7ac6` | — |
| helper | `L2MinusVanishing.p245e_li_facts` | Proved | `3cf73688` | `c6842b2c-987e-4d46-9a17-c84c25da2be1` | — |
| helper | `L2MinusVanishing.p245e_rankin` | Proved | `6a3ed390` | `797c51ef-852a-4d23-9779-a09e9cebf63e` | `L2MinusVanishing.hr_eq_3_2` |
| helper | `L2MinusVanishing.p245e_shifted_omega2` | Proved | `96c34314` | `607ad83f-ff05-4323-a4b1-e50c6037a3a5` | `L2MinusVanishing.hr_eq_3_2` |
| helper | `L2MinusVanishing.p245e_shifted_r0` | Proved | `fedeedba` | `a0be7c6f-6e85-4116-8d04-3434f9490fe5` | `L2MinusVanishing.hr_eq_3_52_instance`, `L2MinusVanishing.p245e_li_facts` |
| helper | `L2MinusVanishing.p245e_shifted_r1` | Proved | `b9985110` | `f88f773a-3689-46ea-a758-d97a5f1efa83` | `L2MinusVanishing.hr_eq_3_52_instance`, `L2MinusVanishing.lemma_4_3_bombieri_instance`, `L2MinusVanishing.p245e_li_facts`, `L2MinusVanishing.p245e_shifted_r0` |
| helper | `L2MinusVanishing.p245e_shifted_setup` | Proved | `add2a4c1` | `b8a02092-29a0-45b5-af28-bb75ff353e2e` | — |
| helper | `L2MinusVanishing.p245e_sift_bound` | Proved | `2fe1d241` | `adfe3861-c3d0-46b4-a36a-50f58d14b5ea` | `SelbergSieve.selberg_bound_simple` |
| helper | `L2MinusVanishing.p245f_abel` | Proved | `4c07ff4c` | `f8149ecd-6428-4885-969c-ae9f45d282cc` | — |
| helper | `L2MinusVanishing.p245f_n2_cover` | Proved | `4f061b92` | `28d5856b-4bf2-4491-9d08-e16c1495c6c0` | — |
| helper | `L2MinusVanishing.p245f_n2_sums` | Proved | `14790109` | `92cad135-96e5-4bad-85c6-51625375a505` | `L2MinusVanishing.lemma_4_6_bt_sum` |
| helper | `L2MinusVanishing.p245f_s_lower` | Proved | `d05a10b2` | `36758d6e-6bae-43b7-9e44-36a1445ce4a4` | `L2MinusVanishing.lemma_4_7_shifted_sieve` |
| helper | `L2MinusVanishing.p245f_sum_lower` | Proved | `36f8e853` | `99652e4c-7bef-4bf9-b060-20acf0ce3379` | `L2MinusVanishing.kappa0_bounds`, `L2MinusVanishing.lemma_4_5_kappa_limit`, `L2MinusVanishing.p245f_abel`, `L2MinusVanishing.p245f_s_lower` |
| helper | `L2MinusVanishing.p245h_chernoff_markov` | Proved | `0a7e7149` | `85d3113c-c81f-4cc3-adcb-949f33cd158e` | — |
| helper | `L2MinusVanishing.p245h_chernoff_prod` | Proved | `42034ab8` | `062cf6b9-ed70-473a-87e9-0b48fe7a16e3` | `L2MinusVanishing.p245h_prime_sq_tail` |
| helper | `L2MinusVanishing.p245h_prime_sq_tail` | Proved | `e7d96da6` | `dc3dcb4a-9035-4801-ad79-4ca8d7118a27` | `L2MinusVanishing.hr_eq_3_2` |
| helper | `L2MinusVanishing.p245h_rankin_ratio` | Proved | `8fe83b05` | `710e1d8d-e3dd-41e2-9146-fe8cb1522a33` | — |
| helper | `L2MinusVanishing.p245h_rankin_split` | Proved | `cc7e0a00` | `42c50093-468d-49f4-8743-c6a235ac68ee` | — |
| helper | `L2MinusVanishing.p245j_abel_upper` | Proved | `b7c50742` | `622f55d9-fb10-409f-a89b-17458e48d326` | — |
| helper | `L2MinusVanishing.p245j_ap_window` | Proved | `f3279ec0` | `a3facea3-fee8-4175-8c64-d195311b2079` | `L2MinusVanishing.lemma_4_5_siegel_walfisz_pi` |
| helper | `L2MinusVanishing.p245j_bracket` | Proved | `18f33366` | `91da3dfa-ddf8-46d9-942f-96867789dc8c` | — |
| helper | `L2MinusVanishing.p245j_crt_class` | Proved | `1cb0cddd` | `644db50b-6595-4ac4-a665-ac4ff2cd5a0b` | — |
| helper | `L2MinusVanishing.p245j_li_bounds` | Proved | `98c472fc` | `79e9909a-40cc-448b-8416-6ecbeac5eb4a` | — |
| helper | `L2MinusVanishing.p245j_mertens_p` | Proved | `26890679` | `7f68c463-2f13-4ecb-b570-7b29759e2ec2` | `TaoFivePrimes.mawia_reciprocal_sum_bound` |
| helper | `L2MinusVanishing.p245j_pcount` | Proved | `5c48379d` | `7c719b8b-b18a-48a7-9901-a07a227007c9` | `L2MinusVanishing.lemma_4_5_siegel_walfisz_pi` |
| helper | `L2MinusVanishing.p245j_qw_bounds` | Proved | `5a312c71` | `56980cbf-fd04-45cb-8afe-2d30617bfa41` | `L2MinusVanishing.p245j_ap_window` |
| helper | `L2MinusVanishing.p245j_s1_lower` | Proved | `8fed27aa` | `c1457d03-ed76-457b-92c0-bec76a0a70f3` | `L2MinusVanishing.lemma_4_8_rankin_lower` |
| helper | `L2MinusVanishing.p245j_v1_lower` | Proved | `6f731b2f` | `5592ea27-e245-4e00-9e6c-6f46360678dd` | `L2MinusVanishing.lemma_5_1_family_qmP`, `L2MinusVanishing.p245j_pcount`, `L2MinusVanishing.p245j_crt_class`, `L2MinusVanishing.p245j_qw_bounds` |
| helper | `L2MinusVanishing.p245k_crt` | Proved | `3223a617` | `e6799f0e-453b-4da9-a987-f3dbd2911d2f` | — |
| helper | `L2MinusVanishing.p245k_decomp` | Proved | `6d621da9` | `0eb49e91-d333-471c-8104-aad80a79a428` | `L2MinusVanishing.sec6_step1_exceptional`, `L2MinusVanishing.p245k_type_bound`, `L2MinusVanishing.p245k_sum_types`, `L2MinusVanishing.p245k_type_exists` |
| helper | `L2MinusVanishing.p245k_rsum` | Proved | `66762bc6` | `97cf2248-145e-4977-99b8-8703e2030ded` | `L2MinusVanishing.lemma_4_10_chernoff` |
| helper | `L2MinusVanishing.p245k_smooth_sum` | Proved | `10000e4b` | `1e602cb3-976b-4d70-980e-328f3e7cd226` | — |
| helper | `L2MinusVanishing.p245k_sum_types` | Proved | `321049bb` | `3b6747f9-7056-46f1-b903-ecfeb623d335` | `L2MinusVanishing.lemma_4_6_bt_sum`, `L2MinusVanishing.p245k_smooth_sum` |
| helper | `L2MinusVanishing.p245k_type_bound` | Proved | `e69a62ac` | `4e238132-c5c6-4106-aab4-247f73d56ce7` | `L2MinusVanishing.lemma_4_1_brun_progression`, `L2MinusVanishing.p245k_crt` |
| helper | `L2MinusVanishing.p245k_type_exists` | Proved | `0339f8d7` | `acaaf39b-583c-4bdc-9e35-4d8ce04dae95` | `L2MinusVanishing.lemma_6_1_key_step` |
| helper | `L2MinusVanishing.p245m_prog_sift` | Proved | `d8116c2e` | `3cda4c09-a445-4dcd-866e-252bd9987ed9` | `SelbergSieve.selberg_bound_simple` |

## Platform theorems outside the mission

| Lean name | Theorem id | Status | Role | Accepted proof by | Imported by |
|---|---|---|---|---|---|
| `ArtinPrimitiveRoots.mertens_product` | `fe3358fb-cb55-41dd-b18d-946e48527d97` | Proved | reference (public platform theorem) | `dbenbenn` | `L2MinusVanishing.lemma_4_1_brun_instance`, `L2MinusVanishing.lemma_4_1_brun_progression`, `L2MinusVanishing.lemma_4_3_bombieri_instance`, `L2MinusVanishing.lemma_4_5_kappa_limit`, `L2MinusVanishing.lemma_4_9_rankin_upper`, `L2MinusVanishing.p245e_fl_polylog` |
| `TaoFivePrimes.mawia_reciprocal_sum_bound` | `a182289a-f875-49fa-b946-9402fe0a3503` | Proved | reference (public platform theorem) | `Eyal1990` | `L2MinusVanishing.lemma_5_2_bad_primes`, `L2MinusVanishing.p245d_hr_asymptotic`, `L2MinusVanishing.p245j_mertens_p` |
| `ABCarmichael.bombieri_vinogradov` | `32c69cbe-d8b2-53e2-a695-00a1308241f7` | Proved | imported platform theorem (outside the mission) | (see the platform) | `L2MinusVanishing.lemma_4_3_bombieri_instance` |
| `ABCarmichael.brun_titchmarsh_mv` | `8197add1-dd59-520d-8bc6-47720bf69a35` | Proved | imported platform theorem (outside the mission) | (see the platform) | `L2MinusVanishing.lemma_4_4_brun_titchmarsh`, `L2MinusVanishing.lemma_4_6_bt_sum` |
| `ArtinPrimitiveRoots.psi_prime_number_theorem` | `602312bc-4b5d-419c-bc5f-dcb64e83f854` | Proved | imported platform theorem (outside the mission) | (see the platform) | `L2MinusVanishing.lemma_5_1_siegel_walfisz` |
| `ArtinPrimitiveRoots.psi_small_conductor_bound` | `f3731b95-55e2-4baa-bcb1-af3bf06be634` | Proved | imported platform theorem (outside the mission) | (see the platform) | `L2MinusVanishing.lemma_5_1_siegel_walfisz` |
| `ArtinPrimitiveRoots.siegel_walfisz` | `821f2b17-0a65-4c7b-a7da-9a5ebf37c3fb` | Proved | imported platform theorem (outside the mission) | (see the platform) | `L2MinusVanishing.lemma_4_5_siegel_walfisz_pi` |
| `SelbergSieve.selberg_bound_simple` | `0aac556e-9974-4dd0-9f4a-6711cc469190` | Proved | imported platform theorem (outside the mission) | (see the platform) | `L2MinusVanishing.p245e_fl_sift`, `L2MinusVanishing.p245e_sift_bound`, `L2MinusVanishing.p245m_prog_sift` |
