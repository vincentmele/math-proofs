# Prove2Me mission `2ab9b785-f68c-4693-8ebb-33a16141967d`

**Carmichael numbers with $(\log x)^{\nu}$ prime factors: lower bounds under the generalised Riemann hypothesis, and an unconditional upper bound**

The formal statements and accepted proofs of the paper *Carmichael numbers with (log x)^ν prime factors: lower bounds under the generalised Riemann hypothesis, and an unconditional upper bound* (`papers/2026-carmichael-many-factors/`, version of 26 December 2026), on
the Prove2Me platform: https://prove2.me/missions/2ab9b785-f68c-4693-8ebb-33a16141967d. Exported on 2026-12-27, from GET records read 17:32-17:35 UTC (statuses re-read by GET later the same day), by GET requests
only. Mission status at export: **Proved**; visibility at export: private (the mission is
made public after the paper's release). 92 of the 92 theorems of the namespace
`GP2aLowerHalf` read Proved: 5 of the 5 goals, 29 of the 29 milestones of
the paper's statements, 2 of the 2 milestones that are not in the paper, and 56
of the 56 helper theorems (proof steps and parts of longer proofs).

The mission was launched with the statements of the paper's first version (definition bundle `GP2aLowerHalf`) and
extended with a second bundle, `GP2aLowerHalfV2`, and the statements of this version. The milestone titles carry the statement numbers of this version. Seven theorem records, which cannot be edited, keep the first version's numbers in their titles: the goal `GP2aLowerHalf.carmichael_lower_half` (Theorem 1.2; here Theorem 1.4, although its row in the first table below shows the record's title), `GP2aLowerHalf.carmichael_lower_half_platform_grh` (Theorem 1.2 with GRH from the platform; here the milestone Theorem 1.4 with GRH from the platform), `GP2aLowerHalf.carmichael_one_supply` (Theorem 1.4; here Theorem 1.11), `GP2aLowerHalf.count_at_one_scale` (Theorem 1.5; here Theorem 1.12), `GP2aLowerHalf.conj2a_lower_half` (Corollary 1.3; here Corollary 1.5), `GP2aLowerHalf.divisors_of_modulus` (Proposition 8.1; here Proposition 10.1) and `GP2aLowerHalf.supply_korselt_modulus` (Proposition 8.2; here Proposition 10.2). The records of the six theorems proved for the author's earlier papers carry the titles of those papers. The
two milestones marked "not in the paper" discharge the hypothesis
`ABCarmichael.GRHStatement` of Theorems 1.3 and 1.4 with the platform's formal proof of GRH
(`GRH.dirichlet_zero_free_bound`), which has not been refereed. In every choice of accepted proofs, as the platform stood when it was read, the platform's proof of Lemma 2.8 (Lichtman's theorem), and through it the proofs of Theorem 1.3 with its step near a point (Section 8.3), Corollary 1.10(iii) and the milestone Theorem 1.3 with GRH from the platform, rest on the platform's formal proofs of the Riemann hypothesis and of GRH, by other contributors, which have not been refereed; the other 37 goals and milestones have a tree of accepted proofs that uses none of the platform's proofs of RH, GRH or ERH (`closure/`). `papers/2026-carmichael-many-factors/FORMAL.md` matches each
numbered statement of the paper to its Lean name.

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
refereed. Built with stock Lean in `lean/` of this repository (`lean/CARMICHAEL-MANY-FACTORS-BUILD.md`): 85 of the mission's 92 theorems (32 of its 36 items and 53 of its 56 helper theorems), with every platform theorem and definition bundle they rest on; Lemmas 2.1, 2.2, 2.3(i), 2.4 and 2.5, theorems of the author's earlier papers, were built there already. Lemma 2.8, Theorem 1.3 with its step near a point (Section 8.3), Corollary 1.10(iii) and the two milestones not in the paper, and two more helper theorems of their proofs, are verified on Prove2Me only.

## Goals and milestones of the paper

| Item | Lean name | Status | Theorem id | Submission used | Platform theorems it imports |
|---|---|---|---|---|---|
| Goal: Theorem 1.8 | `GP2aLowerHalf.carmichael_below_half` | Proved | `fa574581` | `d27217a8-efeb-46f3-91cd-7e2543fe020d` | `GP2aLowerHalf.compactness_uniform`, `GP2aLowerHalf.below_half_near_point` |
| Goal: Theorem 1.3 | `GP2aLowerHalf.carmichael_grh_alone` | Proved | `a4a68acb` | `31425ef4-2ad6-4f78-b1ed-0f59cf64c383` | `GP2aLowerHalf.compactness_uniform`, `GP2aLowerHalf.grh_alone_near_point` |
| Goal: Theorem 1.6 | `GP2aLowerHalf.carmichael_hierarchy` | Proved | `4bdef3b5` | `2dd493c6-8b47-40c0-b2a4-7f586ed34beb` | `GP2aLowerHalf.compactness_uniform`, `GP2aLowerHalf.hierarchy_one_scale_near_point`, `GP2aLowerHalf.hierarchy_two_scales_near_point` |
| Goal: Theorem 1.2 | `GP2aLowerHalf.carmichael_lower_half` | Proved | `180bc7fc` | `d35501b2-4d6f-4439-8fe5-a17c4b5dd74c` | `GP2aLowerHalf.carmichael_one_supply`, `GP2aLowerHalf.hypothesisU_VS` |
| Goal: Theorem 1.9 | `GP2aLowerHalf.carmichael_upper_bound` | Proved | `3cf7118f` | `074b594e-fb93-43bd-b6f1-738915d7002b` | `GP2aLowerHalf.upper_bound_three_classes` |
| Lemma 2.3(ii) | `GP2aLowerHalf.central_binomial_lower` | Proved | `afde1476` | `82b0968c-f566-4677-86c8-b9fd4cfd3381` | — |
| Lemma 2.7 | `GP2aLowerHalf.correction_primes_avoiding` | Proved | `4d276033` | `061a8eb2-0a3b-4e0b-9f55-0671683228e7` | `NearCubicPrimality.uniform_character_prime_count`, `ABCarmichael.p186cq_window`, `ABCarmichael.p186cq_Q_lower`, `ABCarmichael.p186cq_Q_small`, `GP2aLowerHalf.p244f_select_avoid` |
| Lemma 2.9 | `GP2aLowerHalf.powersmooth_count` | Proved | `fda95fc2` | `c01262ce-3189-41ea-9630-cc8e7dd693cb` | `GP2aLowerHalf.p244j_upper_induction`, `GP2aLowerHalf.p244j_lower_induction` |
| Lemma 3.1 | `GP2aLowerHalf.cauchy_bound_size` | Proved | `0d7db20c` | `ba38d2f9-2c04-45af-bcdd-4c937fd8783f` | `GP2aLowerHalf.p244a_coeff_integral` |
| Proposition 4.1 | `GP2aLowerHalf.exact_size_fourier_cauchy` | Proved | `ad9c5a3d` | `41084a64-1393-4343-bbf0-3afb47e0c5ec` | `ABCarmichaelOmega.binomial_mode`, `ABCarmichaelOmega.p212d_size_integral`, `ABCarmichaelOmega.p212d_size_orthogonality`, `ABCarmichaelOmega.p212d_class_c`, `GP2aLowerHalf.central_binomial_lower`, `GP2aLowerHalf.cauchy_bound_size`, `GP2aLowerHalf.p244a_coeff_integral` |
| Lemma 5.1 | `GP2aLowerHalf.lcmUpTo_facts` | Proved | `534ee954` | `33560de8-66f7-4976-83c1-87d9c59f7673` | — |
| Proposition 5.2 | `GP2aLowerHalf.hypothesisU_VS` | Proved | `d5bc783e` | `1807a7ee-bae5-4d0d-80d3-ddc98d9a24f5` | `GP2aLowerHalf.lcmUpTo_facts` |
| Proposition 5.3 | `GP2aLowerHalf.hypothesisU_VS_all` | Proved | `96b0d3d1` | `ae8c316b-da5f-4288-a8dd-0bf255de5560` | `GP2aLowerHalf.lcmUpTo_facts`, `GP2aLowerHalf.p244e_psmooth_upper` |
| Lemma 5.4 | `GP2aLowerHalf.divisors_in_interval` | Proved | `13ff3f83` | `78ac7d9f-bae6-4cc8-a4bb-923e48f6742d` | `GP2aLowerHalf.lcmUpTo_facts`, `GP2aLowerHalf.p244e_psmooth_lower`, `GP2aLowerHalf.p244e_psmooth_upper` |
| Lemma 5.5 | `GP2aLowerHalf.grh_primes_one_mod` | Proved | `0743545c` | `e9ef8f00-91f0-48be-91e3-7d680cacd036` | `ABCarmichael.grh_prime_sum` |
| Lemma 5.6 | `GP2aLowerHalf.montgomery_APstar` | Proved | `f291e720` | `f8248348-be61-49fe-892f-4a90c5234fb9` | `GP2aLowerHalf.divisors_in_interval`, `GP2aLowerHalf.p244e_divbound`, `GP2aLowerHalf.p244e_psi_lower` |
| Lemma 5.7 | `GP2aLowerHalf.one_multiplier` | Proved | `0b99cb2e` | `bb72d7de-8690-4236-be8c-6d693e6e12d8` | — |
| Lemma 6.3 | `GP2aLowerHalf.large_scales_admissible` | Proved | `4a926558` | `3c8da822-26a5-4b2b-b715-b449bf31ce7f` | `GP2aLowerHalf.lcmUpTo_facts` |
| Lemma 6.4 | `GP2aLowerHalf.admissible_consequences` | Proved | `b859d8a8` | `a6e5eed1-9532-4efb-a4aa-994977c81d2b` | `GP2aLowerHalf.lcmUpTo_facts` |
| Theorem 6.5 | `GP2aLowerHalf.core_count` | Proved | `b86ab881` | `45624cb8-e9d9-4558-8fc3-28288c605325` | `GP2aLowerHalf.admissible_consequences`, `GP2aLowerHalf.p244d_cheb`, `GP2aLowerHalf.p244d_engine`, `GP2aLowerHalf.p244d_combin`, `GP2aLowerHalf.p244d_numk`, `GP2aLowerHalf.p244d_numt`, `GP2aLowerHalf.p244d_numf`, `ABCarmichaelOmega.p212e_count`, `ABCarmichaelOmega.p212e_pairs` |
| Theorem 1.12 | `GP2aLowerHalf.count_at_one_scale` | Proved | `4ec79cee` | `20763f88-db9e-4d61-acc8-b9aba408fdd3` | `GP2aLowerHalf.core_count`, `GP2aLowerHalf.large_scales_admissible` |
| Theorem 1.11 | `GP2aLowerHalf.carmichael_one_supply` | Proved | `d0f03a36` | `134d2b7a-b7a5-403f-b216-ef0f64f67523` | `GP2aLowerHalf.count_at_one_scale` |
| Corollary 1.5 | `GP2aLowerHalf.conj2a_lower_half` | Proved | `4fe4b458` | `4e94b53c-6786-4de7-945e-9f690a79f9d7` | `GP2aLowerHalf.carmichael_lower_half` |
| Proposition 8.1 | `GP2aLowerHalf.controllers_prescribed_class` | Proved | `7c5b6eed` | `7cb7d27f-1a32-4152-aa2f-fa482038dccb` | `GP2aLowerHalf.p244f_engine`, `GP2aLowerHalf.p244f_combin`, `GP2aLowerHalf.p244f_numk`, `GP2aLowerHalf.p244f_kappa`, `GP2aLowerHalf.p244f_omega`, `GP2aLowerHalf.p244f_c4`, `GP2aLowerHalf.p244d_numt`, `ABCarmichaelOmega.p212e_count` |
| Proposition 8.2 | `GP2aLowerHalf.two_scales_count` | Proved | `4d935b73` | `e9c8b6db-2f02-4603-b470-269686b84f3a` | `GP2aLowerHalf.controllers_prescribed_class`, `GP2aLowerHalf.p244f_comb`, `GP2aLowerHalf.p244f_kappa` |
| Lemma 8.3 | `GP2aLowerHalf.compactness_uniform` | Proved | `640e7d54` | `02a1e879-8d3a-4b68-8fda-a5df80122903` | `GP2aLowerHalf.compactness_uniform_general` |
| Lemma 8.4 | `GP2aLowerHalf.one_scale_level` | Proved | `19c94f41` | `06ff263f-c802-40a8-9d09-848137751664` | `GP2aLowerHalf.p244f_scale_count` |
| Corollary 1.7 | `GP2aLowerHalf.carmichael_montgomery` | Proved | `6d88daea` | `ca331970-9f36-4d62-8e42-c4857b6fd119` | `GP2aLowerHalf.montgomery_APstar`, `GP2aLowerHalf.carmichael_hierarchy` |
| Lemma 9.1 | `GP2aLowerHalf.rankin_lambda_sum` | Proved | `55ad6f16` | `ec20c2bd-afc8-4c8a-a85f-b3ebb0f14b3c` | `GP2aLowerHalf.p244i_divisor_sum` |
| Corollary 1.10(i) | `GP2aLowerHalf.small_lambda_upper` | Proved | `e3cf9b60` | `b9ce84d5-33f8-4fd4-a987-7a18961a6ca4` | `GP2aLowerHalf.rankin_lambda_sum` |
| Corollary 1.10(ii) | `GP2aLowerHalf.small_lambda_lower_U` | Proved | `ad9a6ce7` | `2fb00dd6-64d2-4cfe-a5b0-61f2ee567c34` | `GP2aLowerHalf.compactness_uniform_general`, `GP2aLowerHalf.p244h_flat_u_near_point` |
| Corollary 1.10(iii) | `GP2aLowerHalf.small_lambda_lower_grh` | Proved | `88fabf25` | `7bb391b5-59ef-4b99-8acc-5f009c99a152` | `GP2aLowerHalf.compactness_uniform_general`, `GP2aLowerHalf.grh_alone_near_point` |
| Proposition 10.1 | `GP2aLowerHalf.divisors_of_modulus` | Proved | `e9392eba` | `62ff9226-58ed-440a-a926-d349df945248` | — |
| Proposition 10.2 | `GP2aLowerHalf.supply_korselt_modulus` | Proved | `385130a7` | `9b08f3fd-733e-4ff5-af8f-c9cbb73eda88` | `GP2aLowerHalf.divisors_of_modulus` |

## Milestones not in the paper

| Item | Lean name | Status | Theorem id | Submission used | Platform theorems it imports |
|---|---|---|---|---|---|
| Theorem 1.4, with GRH from the platform (not in the paper) | `GP2aLowerHalf.carmichael_lower_half_platform_grh` | Proved | `e6d92436` | `509e150f-e09a-45a1-82f7-812ee057c9a5` | `GP2aLowerHalf.carmichael_lower_half`, `GRH.dirichlet_zero_free_bound` |
| Theorem 1.3, with GRH from the platform (not in the paper) | `GP2aLowerHalf.carmichael_grh_alone_platform_grh` | Proved | `1e2e5902` | `d179aa55-e66b-4dd6-b31e-7ebb243d9516` | `GRH.dirichlet_zero_free_bound`, `GP2aLowerHalf.carmichael_grh_alone` |

## Helper theorems (proof steps and parts of longer proofs)

| Item | Lean name | Status | Theorem id | Submission used | Platform theorems it imports |
|---|---|---|---|---|---|
| helper | `GP2aLowerHalf.below_half_near_point` | Proved | `5c8e6b08` | `d0ed5f62-65de-4e7d-8389-2198ec0a533d` | `GP2aLowerHalf.hypothesisU_VS_all`, `GP2aLowerHalf.p244g_par_below`, `GP2aLowerHalf.p244g_glue_poly` |
| helper | `GP2aLowerHalf.compactness_uniform_general` | Proved | `948db423` | `b377ff55-21de-42f9-ba40-5d112fdfe240` | — |
| helper | `GP2aLowerHalf.grh_alone_near_point` | Proved | `a0faa802` | `1a98ca1e-bc31-4d1b-b312-538df5690850` | `GP2aLowerHalf.p244g_par_grh`, `GP2aLowerHalf.p244g_glue_grh` |
| helper | `GP2aLowerHalf.hierarchy_one_scale_near_point` | Proved | `bdf5a6e1` | `690419b8-fe36-425c-890a-239235c3b3eb` | `GP2aLowerHalf.one_scale_level` |
| helper | `GP2aLowerHalf.hierarchy_two_scales_near_point` | Proved | `56799af9` | `63e77489-b20f-474d-8579-1c7847b812b5` | `GP2aLowerHalf.p244g_agp`, `GP2aLowerHalf.p244g_par_hier`, `GP2aLowerHalf.p244g_glue_poly` |
| helper | `GP2aLowerHalf.p244a_coeff_integral` | Proved | `661f685a` | `609167cd-92f0-4355-b10f-8ffc52a4294d` | — |
| helper | `GP2aLowerHalf.p244d_cheb` | Proved | `babf4935` | `466831ff-ac86-48c8-a4fb-faf25656de8f` | — |
| helper | `GP2aLowerHalf.p244d_combin` | Proved | `1f822485` | `c557a278-3df3-4825-9ae6-984021546749` | — |
| helper | `GP2aLowerHalf.p244d_engine` | Proved | `865d06b9` | `d40a1f6a-7453-475e-827e-f003666c9758` | `ABCarmichaelOmega.weighted_correction_primes`, `ABCarmichael.few_exceptional`, `ABCarmichaelOmega.p212e_pool`, `GP2aLowerHalf.exact_size_fourier_cauchy`, `GP2aLowerHalf.p244d_sums` |
| helper | `GP2aLowerHalf.p244d_numf` | Proved | `84f43a06` | `df87d867-ee27-432a-b5dc-ff81131ef028` | — |
| helper | `GP2aLowerHalf.p244d_numk` | Proved | `adfa61e2` | `c4b4d2a8-3121-4d6a-8e5d-f993f09bd3e7` | — |
| helper | `GP2aLowerHalf.p244d_numt` | Proved | `3ad99f2c` | `4e1f32c4-4336-4c58-9905-2119f57a1f2e` | — |
| helper | `GP2aLowerHalf.p244d_sums` | Proved | `c0c02283` | `15daf53b-4d6c-448a-89d8-78ad043e9128` | `ABCarmichaelOmega.p212e_pool` |
| helper | `GP2aLowerHalf.p244e_divbound` | Proved | `e4cbba3b` | `abd98d1f-1c39-4ace-adfc-fa017d421ac4` | — |
| helper | `GP2aLowerHalf.p244e_psi_lower` | Proved | `82964e10` | `48b767c3-8e0f-4218-a1bd-f34c1007af07` | — |
| helper | `GP2aLowerHalf.p244e_psmooth_lower` | Proved | `d56a4248` | `10ab6b72-980e-40ef-a75c-7fa09ea52d8b` | — |
| helper | `GP2aLowerHalf.p244e_psmooth_upper` | Proved | `26a56f4b` | `93654bad-33f8-445c-b71b-4f484996d87d` | `GP2aLowerHalf.p244d_cheb` |
| helper | `GP2aLowerHalf.p244f_c4` | Proved | `120dfc86` | `4c453c58-c775-4e9b-824a-8ea71f082e41` | — |
| helper | `GP2aLowerHalf.p244f_comb` | Proved | `f012d4c9` | `4f4cb62c-04d7-4536-a593-91d1287919ce` | — |
| helper | `GP2aLowerHalf.p244f_combin` | Proved | `58a0d2a5` | `65a4bdc8-cf29-456c-8919-80a5e4c173ed` | — |
| helper | `GP2aLowerHalf.p244f_ctrl_ev` | Proved | `a13c7b4f` | `025eb026-613d-4e45-9be6-f7ea733ef8d0` | — |
| helper | `GP2aLowerHalf.p244f_engine` | Proved | `5a53b3d8` | `01f4d2b4-b248-4781-b59f-8b23d82cef30` | `GP2aLowerHalf.correction_primes_avoiding`, `ABCarmichael.few_exceptional`, `ABCarmichaelOmega.p212e_pool`, `GP2aLowerHalf.exact_size_fourier_cauchy`, `GP2aLowerHalf.p244d_sums` |
| helper | `GP2aLowerHalf.p244f_kappa` | Proved | `dc8240fa` | `bf4b8c87-cbff-4246-a539-22dc24d8fdf1` | — |
| helper | `GP2aLowerHalf.p244f_numf2` | Proved | `27562e59` | `16273d5f-bc7d-4539-ac64-39ee4c07c4fc` | — |
| helper | `GP2aLowerHalf.p244f_numk` | Proved | `4af7963f` | `35ee6a21-7baa-4a8c-a51f-953aee9f540d` | — |
| helper | `GP2aLowerHalf.p244f_omega` | Proved | `fea372d1` | `4038c054-e02c-46c6-a453-c9a4531f7383` | — |
| helper | `GP2aLowerHalf.p244f_scale_count` | Proved | `ba6d0bab` | `5d160de8-e412-43a9-8cde-9a628d3fc48e` | `GP2aLowerHalf.controllers_prescribed_class`, `GP2aLowerHalf.p244f_supply`, `GP2aLowerHalf.p244f_ctrl_ev`, `GP2aLowerHalf.p244f_numf2`, `GP2aLowerHalf.p244d_cheb`, `GP2aLowerHalf.lcmUpTo_facts`, `ABCarmichaelOmega.p212e_pairs` |
| helper | `GP2aLowerHalf.p244f_select_avoid` | Proved | `04184818` | `b14b4a72-4e3d-4bac-9787-d0dbc4d49e3b` | — |
| helper | `GP2aLowerHalf.p244f_supply` | Proved | `dc1be83d` | `013686b2-f81d-46cf-8380-fb4ac855332b` | `GP2aLowerHalf.divisors_in_interval`, `GP2aLowerHalf.one_multiplier` |
| helper | `GP2aLowerHalf.p244g_agp` | Proved | `db168f2e` | `3fa565a9-9807-4761-83b5-09cb59acdd55` | `GP2aLowerHalf.one_multiplier`, `GP2aLowerHalf.divisors_in_interval` |
| helper | `GP2aLowerHalf.p244g_asym` | Proved | `84343cb7` | `dc7d9e6e-9884-4bf2-902c-fb1a7ec5e40e` | — |
| helper | `GP2aLowerHalf.p244g_count` | Proved | `7c112bc5` | `006bc82e-4e94-4bdd-a2f4-831f430ef1f0` | `GP2aLowerHalf.two_scales_count` |
| helper | `GP2aLowerHalf.p244g_ctrl_polylog` | Proved | `2c5c9f6c` | `e74be09b-2b6c-46a6-8f31-070e0ea651f1` | `GP2aLowerHalf.p244g_asym`, `GP2aLowerHalf.p244g_ctrlhyp` |
| helper | `GP2aLowerHalf.p244g_ctrl_power` | Proved | `8c8a3909` | `1f3aaf87-6711-495c-a533-623616945fa3` | `GP2aLowerHalf.p244g_asym`, `GP2aLowerHalf.p244g_ctrlhyp` |
| helper | `GP2aLowerHalf.p244g_ctrlhyp` | Proved | `e0f613f2` | `c6e0c0ee-11f0-4f17-af43-fccbb3abf9c0` | — |
| helper | `GP2aLowerHalf.p244g_final` | Proved | `12991643` | `48022518-9b6e-4669-8a8c-f72fb7d56fe6` | `GP2aLowerHalf.p244g_asym` |
| helper | `GP2aLowerHalf.p244g_glue_grh` | Proved | `9cd2ca45` | `a9aebf18-41f8-4e06-8698-6cfb2a32be30` | `GP2aLowerHalf.p244g_asym`, `GP2aLowerHalf.p244g_count`, `GP2aLowerHalf.p244g_ctrl_power`, `GP2aLowerHalf.p244g_lichtman`, `GP2aLowerHalf.p244g_grhpass`, `GP2aLowerHalf.p244g_final` |
| helper | `GP2aLowerHalf.p244g_glue_poly` | Proved | `21e5217c` | `56567eee-9107-4a45-8b98-a05a6a4529f8` | `GP2aLowerHalf.p244g_asym`, `GP2aLowerHalf.p244g_count`, `GP2aLowerHalf.p244g_ctrl_polylog`, `GP2aLowerHalf.p244g_final` |
| helper | `GP2aLowerHalf.p244g_grhpass` | Proved | `409e59a2` | `a7c6b0a3-6011-4e06-bee0-e01299d6a1de` | `GP2aLowerHalf.grh_primes_one_mod`, `GP2aLowerHalf.one_multiplier`, `GP2aLowerHalf.divisors_in_interval`, `GP2aLowerHalf.p244g_asym` |
| helper | `GP2aLowerHalf.p244g_lichtman` | Proved | `62080ec7` | `c3514e26-6387-438f-8a77-a3355de3925e` | `ABCarmichael.lichtman_theorem_1_1`, `GP2aLowerHalf.p244g_asym` |
| helper | `GP2aLowerHalf.p244g_par_below` | Proved | `47422fb5` | `4808df5a-fa07-44df-b740-457a5cdc0d85` | — |
| helper | `GP2aLowerHalf.p244g_par_grh` | Proved | `ff540c81` | `64d29e90-472a-4c10-af2e-cca1e79ab3e4` | — |
| helper | `GP2aLowerHalf.p244g_par_hier` | Proved | `8e1e4d12` | `fd80f0b8-93a2-48c6-abfc-dd7638e552ed` | — |
| helper | `GP2aLowerHalf.p244h_core_count_flat` | Proved | `18903327` | `25850996-a51b-4769-9faf-4b6f55d57fdc` | `GP2aLowerHalf.admissible_consequences`, `GP2aLowerHalf.p244d_cheb`, `GP2aLowerHalf.p244d_engine`, `GP2aLowerHalf.p244d_combin`, `GP2aLowerHalf.p244d_numk`, `GP2aLowerHalf.p244d_numt`, `GP2aLowerHalf.p244d_numf`, `ABCarmichaelOmega.p212e_count` |
| helper | `GP2aLowerHalf.p244h_flat_one_scale` | Proved | `7cd3fade` | `07691140-cd77-47ef-ab54-2e552161ecfa` | `GP2aLowerHalf.p244h_core_count_flat`, `GP2aLowerHalf.large_scales_admissible`, `GP2aLowerHalf.admissible_consequences`, `GP2aLowerHalf.p244d_cheb` |
| helper | `GP2aLowerHalf.p244h_flat_u_near_point` | Proved | `ede8162e` | `f5a2e3bd-b454-478d-bf07-fcd562c4716c` | `GP2aLowerHalf.p244h_flat_one_scale`, `GP2aLowerHalf.hypothesisU_VS` |
| helper | `GP2aLowerHalf.p244i_divisor_sum` | Proved | `8e1a29d1` | `099b7970-3982-464a-878a-a4dd81badd21` | — |
| helper | `GP2aLowerHalf.p244i_large_prime` | Proved | `bc50bbbb` | `9b589820-a194-4ca8-a82a-61118c98d8df` | — |
| helper | `GP2aLowerHalf.p244i_mid_range` | Proved | `05b197d1` | `3bd2f05e-d6ff-4d85-b940-2dd317e036b9` | — |
| helper | `GP2aLowerHalf.p244j_lower_induction` | Proved | `9ab0370a` | `2656702d-3dcb-4d32-bd9b-23b0d3c8d36e` | `GP2aLowerHalf.p244j_theta_lower`, `GP2aLowerHalf.p244j_powersmooth_recursion` |
| helper | `GP2aLowerHalf.p244j_powersmooth_recursion` | Proved | `230d41fb` | `e9a31664-ecfd-4fd6-8b74-feb9e3068eab` | — |
| helper | `GP2aLowerHalf.p244j_smooth_recursion` | Proved | `9de5bca5` | `e79ec45b-6618-465a-98bb-12ad596ea427` | — |
| helper | `GP2aLowerHalf.p244j_theta_lower` | Proved | `3729a01a` | `8c2bd82c-08bc-4eaa-8fda-8dbd15d890b0` | — |
| helper | `GP2aLowerHalf.p244j_theta_upper` | Proved | `63497858` | `92166bc0-34cb-4a94-933c-6652eb338942` | — |
| helper | `GP2aLowerHalf.p244j_upper_induction` | Proved | `6c6ce99f` | `497b0679-7e56-407d-86e0-7c274f1f2d4a` | `GP2aLowerHalf.p244j_theta_upper`, `GP2aLowerHalf.p244j_smooth_recursion` |
| helper | `GP2aLowerHalf.upper_bound_three_classes` | Proved | `b057769d` | `a5c0c2e0-4beb-4aab-a071-f8b5c478bfa5` | `GP2aLowerHalf.rankin_lambda_sum`, `GP2aLowerHalf.p244i_large_prime`, `GP2aLowerHalf.p244i_mid_range` |

## Platform theorems outside the mission

| Lean name | Theorem id | Status | Role | Accepted proof by | Imported by |
|---|---|---|---|---|---|
| `ABCarmichael.few_exceptional` | `c1dc6cd0-f78e-5cc0-8d56-1b276f89708f` | Proved | reference (public platform theorem) | `vincentmele` | `GP2aLowerHalf.p244d_engine`, `GP2aLowerHalf.p244f_engine` |
| `ABCarmichael.grh_prime_sum` | `1a54d1ee-c1f9-53ea-9031-a65697c5626f` | Proved | reference (public platform theorem) | `vincentmele` | `GP2aLowerHalf.grh_primes_one_mod` |
| `ABCarmichael.lichtman_theorem_1_1` | `714ace9c-92c3-5bba-b4ad-d7f7695629d7` | Proved | reference (public platform theorem) | `vincentmele` | `GP2aLowerHalf.p244g_lichtman` |
| `ABCarmichaelOmega.binomial_mode` | `03a1c384-65fc-5b92-9bc5-e564e3cde038` | Proved | reference (public platform theorem) | `vincentmele` | `GP2aLowerHalf.exact_size_fourier_cauchy` |
| `ABCarmichaelOmega.mean_of_product` | `4667e299-d154-5625-82dc-c76a38fd57b6` | Proved | reference (public platform theorem) | `vincentmele` | — |
| `ABCarmichaelOmega.weighted_correction_primes` | `e24f9dfa-2e38-53df-8fc0-5260df1a1c74` | Proved | reference (public platform theorem) | `vincentmele` | `GP2aLowerHalf.p244d_engine` |
| `ABCarmichael.p186cq_Q_lower` | `47b31a6d-2e6d-5766-aaf7-8c1137d62449` | Proved | imported platform theorem (outside the mission) | (see the platform) | `GP2aLowerHalf.correction_primes_avoiding` |
| `ABCarmichael.p186cq_Q_small` | `6b5837ab-7a1f-5c57-9b38-d7b2e5ff1777` | Proved | imported platform theorem (outside the mission) | (see the platform) | `GP2aLowerHalf.correction_primes_avoiding` |
| `ABCarmichael.p186cq_window` | `33884a50-dff5-5f38-96b5-e706bf76a760` | Proved | imported platform theorem (outside the mission) | (see the platform) | `GP2aLowerHalf.correction_primes_avoiding` |
| `ABCarmichaelOmega.p212d_class_c` | `736e4cd4-4325-5dc4-ba29-0f81a6bd9545` | Proved | imported platform theorem (outside the mission) | (see the platform) | `GP2aLowerHalf.exact_size_fourier_cauchy` |
| `ABCarmichaelOmega.p212d_size_integral` | `9e516cda-fdb1-5c5a-bdc1-b95744fb1377` | Proved | imported platform theorem (outside the mission) | (see the platform) | `GP2aLowerHalf.exact_size_fourier_cauchy` |
| `ABCarmichaelOmega.p212d_size_orthogonality` | `fac7caae-cb48-53e2-a2a6-01336b2d18b1` | Proved | imported platform theorem (outside the mission) | (see the platform) | `GP2aLowerHalf.exact_size_fourier_cauchy` |
| `ABCarmichaelOmega.p212e_count` | `d1506d05-1760-55f3-9c85-b9d0380c2a46` | Proved | imported platform theorem (outside the mission) | (see the platform) | `GP2aLowerHalf.controllers_prescribed_class`, `GP2aLowerHalf.core_count`, `GP2aLowerHalf.p244h_core_count_flat` |
| `ABCarmichaelOmega.p212e_pairs` | `c5710baa-7f7f-5ae2-95bd-751ba7821cdb` | Proved | imported platform theorem (outside the mission) | (see the platform) | `GP2aLowerHalf.core_count`, `GP2aLowerHalf.p244f_scale_count` |
| `ABCarmichaelOmega.p212e_pool` | `39b5e28c-fd8a-530e-8271-3d612833c0a6` | Proved | imported platform theorem (outside the mission) | (see the platform) | `GP2aLowerHalf.p244d_engine`, `GP2aLowerHalf.p244d_sums`, `GP2aLowerHalf.p244f_engine` |
| `GRH.dirichlet_zero_free_bound` | `12cefa1f-e95a-4331-ab94-b8cd47b2d55c` | Proved | imported platform theorem (outside the mission) | (see the platform) | `GP2aLowerHalf.carmichael_grh_alone_platform_grh`, `GP2aLowerHalf.carmichael_lower_half_platform_grh` |
| `NearCubicPrimality.uniform_character_prime_count` | `3faa251d-94bd-5d76-b22c-6dbba600cdfb` | Proved | imported platform theorem (outside the mission) | (see the platform) | `GP2aLowerHalf.correction_primes_avoiding` |
