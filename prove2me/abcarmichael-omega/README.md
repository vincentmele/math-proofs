# Prove2Me mission `b6c50f1a-86a4-429c-8c5c-cc563437ce8e` (public)

**$(a,b)$-Carmichael numbers with a prescribed number of prime factors, under GRH**

Exported 2026-12-25 04:58 UTC, by GET only. The mission is public (release requested 2026-12-25 01:20 UTC); each theorem's visibility at export is in `manifest.json`.
State at export: **18 of 20 theorems Proved**, the five goals among them; 42 helper theorems, 42 of them public.
GRH is the hypothesis `ABCarmichael.GRHStatement` of the count theorems. Three items rest instead on the platform's
formal proof of GRH, which has not been refereed: `count_rad` and `conj2b_in_range` (through the public
`ABCarmichael.published_supply`) and `larsen_wright_theorem_1` (a theorem its authors prove unconditionally by another
route; the formal proof here deduces it from `count_beta0` and the platform's GRH theorem). The two items quoted from
Alford, Grantham, Hayman and Shallue are Open: they state the outcome of a computation whose paper prints no
factorisations. The items labelled "Added" were added as milestones on 2026-12-25, after the first export.

- `definitions/`: the mission's definition bundle, as published.
- `statements/`: each theorem's published module (preamble, blank line, `formal_statement`).
- `submitted/`: the accepted solution files, byte for byte as Prove2Me returns them (for a reduction, the
  accepted sketch).
- `manifest.json`: ids, verdicts, and the platform theorems each accepted file imports.

| Item | Lean name | Status | Theorem id | Submission used | Platform theorems it imports |
|---|---|---|---|---|---|
| Goal 1 | `ABCarmichaelOmega.scale_count` | Proved | `fded2fad` | `8b4b09c7-5ccb-4953-8460-5dfaeeb7eec0` | `ABCarmichael_p186cp_log_lcm`, `ABCarmichaelOmega_p212e_engine`, `ABCarmichaelOmega_p212e_facts_a`, `ABCarmichaelOmega_p212e_facts_b`, `ABCarmichaelOmega_p212e_arith`, `ABCarmichaelOmega_p212e_assemble` |
| Goal 2 | `ABCarmichaelOmega.count_of_supply` | Proved | `8dcbd8a3` | `d9df5f25-3609-414b-af4d-ffbb77373c3e` | `ABCarmichaelOmega_counting_proposition_exact` |
| Goal 3 | `ABCarmichaelOmega.count_beta0` | Proved | `857e512f` | `8d972ae7-9abe-4f26-9372-0a279748339d` | `ABCarmichaelOmega_count_of_supply`, `ABCarmichael_supply_corollary` |
| Goal 4 | `ABCarmichaelOmega.count_rad` | Proved | `c72b96ef` | `21b532c8-bcc3-45c5-806c-86c53c5c4e83` | `ABCarmichaelOmega_count_of_supply`, `ABCarmichael_published_supply` |
| Goal 5 | `ABCarmichaelOmega.prescribed_factor` | Proved | `baf4dd2f` | `4bca692e-81dc-4427-8faf-559549f4b538` | `ABCarmichaelOmega_counting_proposition_exact`, `ABCarmichael_supply_corollary` |
| M1 | `ABCarmichaelOmega.binomial_mode` | Proved | `03a1c384` | `b9681eba-cab7-44c2-af2d-29b9c50b4e65` | — |
| M3 | `ABCarmichaelOmega.mean_of_product` | Proved | `4667e299` | `1f8be9d8-a624-4e69-97ec-6e5a74ff0408` | `ABCarmichaelOmega_p212b_one_factor`, `ABCarmichaelOmega_p212b_gaussian` |
| M5 | `ABCarmichaelOmega.weighted_correction_primes` | Proved | `e24f9dfa` | `fbf5ec51-302a-44ef-9cb1-ad67566d9aab` | `NearCubicPrimality_uniform_character_prime_count`, `ABCarmichael_p186cq_window`, `ABCarmichael_p186cq_Q_lower`, `ABCarmichael_p186cq_Q_small`, `ABCarmichaelOmega_p212c_weighted_selection` |
| M6 | `ABCarmichaelOmega.exact_size_fourier` | Proved | `48de7513` | `51396ab5-a661-4535-914d-7a37446e0ce0` | `ABCarmichaelOmega_p212d_size_integral`, `ABCarmichaelOmega_p212d_size_orthogonality`, `ABCarmichaelOmega_p212d_main_term`, `ABCarmichaelOmega_p212d_class_b`, `ABCarmichaelOmega_p212d_class_c` |
| M7 | `ABCarmichaelOmega.counting_proposition_exact` | Proved | `a6ea7f35` | `8daed520-252d-4dec-b78b-835b57d42e61` | `ABCarmichaelOmega_scale_count` |
| C1 (cited) | `ABCarmichaelOmega.larsen_wright_theorem_1` | Proved | `e24b1d6a` | `79ef2d9a-3618-4bbd-9a3f-d1eef535e4b7` | `ABCarmichaelOmega_count_beta0`, `CarmichaelShort_carmichael_iff_one_one`, `GRH_grh_critical_line_iff`, `OAI_NumberTheory_GRH_generalized_riemann_hypothesis` |
| C2 (cited) | `ABCarmichaelOmega.aghs_every_k` | Open | `4f5d0baf` | — |  |
| C2 (cited) | `ABCarmichaelOmega.aghs_10333229505_factors` | Open | `c6491681` | — |  |
| Added 1 | `ABCarmichaelOmega.scale_count_wide` | Proved | `f53c4ab1` | `542b33c5-1b0c-48b8-a561-136fcb9e2ecf` | `ABCarmichael_p186cp_log_lcm`, `ABCarmichaelOmega_p212e_engine`, `ABCarmichaelOmega_p212e_facts_a`, `ABCarmichaelOmega_p217a_facts_b`, `ABCarmichaelOmega_p217a_facts_c`, `ABCarmichaelOmega_p217a_arith`, `ABCarmichaelOmega_p217a_assemble` |
| Added 2 | `ABCarmichaelOmega.whole_range_count` | Proved | `f89809cd` | `e6378e93-31b4-43da-a9e0-9bf25fc8ab55` | `ABCarmichaelOmega_scale_count_wide` |
| Added 3 | `ABCarmichaelOmega.conj2b_in_range` | Proved | `19bd3883` | `951c3f1e-2477-4bbe-90ff-ab4658fe783c` | `ABCarmichael_published_supply`, `ABCarmichaelOmega_whole_range_count`, `ABCarmichaelOmega_p217c_upper_exponent` |
| Added 4 | `ABCarmichaelOmega.least_exact_omega` | Proved | `47b909ce` | `56b246a3-86f5-423b-8054-180bb1c04f8d` | `ABCarmichaelOmega_p217b_lower`, `ABCarmichaelOmega_p217b_exists` |
| Added 5 | `ABCarmichaelOmega.least_exact_omega_parity` | Proved | `99411dd7` | `52aecd00-58d3-4a56-8534-dc4da9bf77aa` | `ABCarmichael_supply_corollary`, `ABCarmichaelOmega_least_exact_omega` |
| Added 6 | `ABCarmichaelOmega.least_exact_omega_log_loss` | Proved | `cd9fd931` | `4093597a-f921-4b64-ae29-d52c422b1f5b` | `ABCarmichaelOmega_p217e_far`, `ABCarmichaelOmega_p217e_kbound`, `ABCarmichaelOmega_p217e_scale`, `ABCarmichaelOmega_p217e_theta_ge`, `ABCarmichaelOmega_p217b_member`, `ABCarmichaelOmega_p217b_lower` |
| Added 7 | `ABCarmichaelOmega.extremal_carmichael` | Proved | `14cdb0fe` | `9eb7b04d-7229-43f3-b08c-8e12673afff0` | `ABCarmichaelOmega_p217d_omega_upper`, `ABCarmichaelOmega_p217d_largest_prime_lower`, `ABCarmichaelOmega_p217d_carmichael_family` |

Helper theorems (parts of the split of a long proof):

| Item | Lean name | Status | Theorem id | Submission used | Platform theorems it imports |
|---|---|---|---|---|---|
| helper | `ABCarmichaelOmega.p212b_gaussian` | Proved | `02b96d0e` | `3364005e-9ea9-4636-89d3-35f02fd2d9b1` | — |
| helper | `ABCarmichaelOmega.p212b_one_factor` | Proved | `664a14d6` | `a09113a5-fab7-4c89-afcf-e7dc5fdd2b73` | — |
| helper | `ABCarmichaelOmega.p212c_average_good_tuple` | Proved | `6dd23155` | `de5d2c17-6162-47ef-9f20-65e21f59429a` | — |
| helper | `ABCarmichaelOmega.p212c_weighted_selection` | Proved | `7e327897` | `dff01f1c-64ad-455f-b73a-a5db04ad7184` | `ABCarmichaelOmega_p212c_average_good_tuple` |
| helper | `ABCarmichaelOmega.p212d_class_b` | Proved | `61b619ce` | `ac84706c-6efd-4ce8-af15-d3d727ea3313` | — |
| helper | `ABCarmichaelOmega.p212d_class_c` | Proved | `736e4cd4` | `ee26f218-5624-49de-8c05-264964336628` | — |
| helper | `ABCarmichaelOmega.p212d_main_term` | Proved | `a85086ab` | `c5a0ca88-0777-4b91-9c31-18d187016e1d` | `ABCarmichaelOmega_binomial_mode`, `mme_two_pow_le_succ_mul_central_choose` |
| helper | `ABCarmichaelOmega.p212d_size_integral` | Proved | `9e516cda` | `91f62644-7a7a-4a64-8a18-5d82629b7637` | — |
| helper | `ABCarmichaelOmega.p212d_size_orthogonality` | Proved | `fac7caae` | `a0291cac-01f4-4876-8694-c41e66c5f7af` | — |
| helper | `ABCarmichaelOmega.p212e_arith` | Proved | `3ad7b977` | `febb69b7-fc01-443b-88ef-a5d638f55152` | `ABCarmichael_p186cp_rel`, `ABCarmichael_p186cp_lprime`, `ABCarmichael_p186cp_PP`, `ABCarmichaelOmega_p212e_numk`, `ABCarmichaelOmega_p212e_numl` |
| helper | `ABCarmichaelOmega.p212e_assemble` | Proved | `82d1e9ba` | `92dbe673-430b-44cb-9e3e-359694977e37` | `ABCarmichaelOmega_p212e_pairs`, `ABCarmichaelOmega_p212e_count`, `ABCarmichaelOmega_p212e_final` |
| helper | `ABCarmichaelOmega.p212e_count` | Proved | `d1506d05` | `1118be16-d90d-4614-8e9f-d8aebe6654cb` | — |
| helper | `ABCarmichaelOmega.p212e_engine` | Proved | `926fc651` | `ceaec2ff-edf0-4089-8372-7e1aab532095` | `ABCarmichaelOmega_weighted_correction_primes`, `ABCarmichaelOmega_exact_size_fourier`, `ABCarmichael_few_exceptional`, `ABCarmichaelOmega_p212e_pool`, `ABCarmichaelOmega_p212e_sums` |
| helper | `ABCarmichaelOmega.p212e_facts_a` | Proved | `cbebbc18` | `cdd7823e-ad5f-4dc2-9185-cbf1fdeb8839` | — |
| helper | `ABCarmichaelOmega.p212e_facts_b` | Proved | `26fedf65` | `4de704ca-4d1f-4708-a166-e7c9940c6efb` | — |
| helper | `ABCarmichaelOmega.p212e_final` | Proved | `9a1048e2` | `5dca21da-a7ff-4afa-ac79-2942f15114e3` | — |
| helper | `ABCarmichaelOmega.p212e_numk` | Proved | `0f870ad3` | `19dcbd22-54e1-4baa-bbb9-e5f2449f101c` | — |
| helper | `ABCarmichaelOmega.p212e_numl` | Proved | `828fbf1e` | `95b552a1-8cdc-4f07-92ff-e25cebdc7a47` | — |
| helper | `ABCarmichaelOmega.p212e_pairs` | Proved | `c5710baa` | `9cc8a6de-48bb-4a0e-a697-ab1048d21b4e` | — |
| helper | `ABCarmichaelOmega.p212e_pool` | Proved | `39b5e28c` | `b46f4990-c40c-4ded-8290-51c0af8f6060` | `ABCarmichaelOmega_mean_of_product` |
| helper | `ABCarmichaelOmega.p212e_sums` | Proved | `54750d55` | `54f2f762-81ae-4266-8b24-e5f8b661feb2` | `ABCarmichaelOmega_p212e_pool` |
| helper | `ABCarmichaelOmega.p217a_arith` | Proved | `5c7ff860` | `8e680699-a3f2-479d-abd6-e0a4e03edaab` | `ABCarmichael_p186cp_rel`, `ABCarmichael_p186cp_lprime`, `ABCarmichael_p186cp_PP`, `ABCarmichaelOmega_p212e_numk`, `ABCarmichaelOmega_p212e_numl` |
| helper | `ABCarmichaelOmega.p217a_assemble` | Proved | `e1c6196a` | `343caec7-a554-4f87-b40e-b5c1644e784d` | `ABCarmichaelOmega_p212e_pairs`, `ABCarmichaelOmega_p212e_count`, `ABCarmichaelOmega_p217a_final` |
| helper | `ABCarmichaelOmega.p217a_facts_b` | Proved | `1a564568` | `06ae5744-e90f-41c8-a36b-5b5d197637ed` | — |
| helper | `ABCarmichaelOmega.p217a_facts_c` | Proved | `6da86d22` | `606b06e6-cb8b-41ff-a18e-bd417c3c26f0` | — |
| helper | `ABCarmichaelOmega.p217a_final` | Proved | `6d90c66e` | `7ae91d78-e609-4601-942a-5495011f2f36` | — |
| helper | `ABCarmichaelOmega.p217b_exists` | Proved | `46207180` | `28315b19-8947-45e7-be4a-dd77308e7756` | `ABCarmichaelOmega_scale_count_wide`, `ABCarmichaelOmega_p217b_scale`, `ABCarmichaelOmega_p217b_member` |
| helper | `ABCarmichaelOmega.p217b_lower` | Proved | `cb4bcd79` | `b0724525-e70b-46eb-9635-1f622d3c641e` | — |
| helper | `ABCarmichaelOmega.p217b_member` | Proved | `3a539aa9` | `8da1ecb0-fc0e-4053-b114-8f2adcf06ecd` | — |
| helper | `ABCarmichaelOmega.p217b_scale` | Proved | `7a92383c` | `2e68df53-a617-4e0e-b433-a4af5374d28b` | — |
| helper | `ABCarmichaelOmega.p217c_omega_upper` | Proved | `261e5b56` | `8bc2dd60-b9a0-4b49-bf08-eef417652225` | — |
| helper | `ABCarmichaelOmega.p217c_upper_exponent` | Proved | `e0f3c1c1` | `f4bc9c8c-66f7-4e92-95fa-1a2cdc2c8e4d` | `Erdos1210_mertens_reciprocal_prime_upper`, `ABCarmichaelOmega_p217c_omega_upper` |
| helper | `ABCarmichaelOmega.p217d_carmichael_family` | Proved | `46bb409f` | `8d119677-a2c1-4e41-84e2-48efc972544b` | `ABCarmichaelOmega_scale_count_wide`, `ABCarmichael_supply_corollary` |
| helper | `ABCarmichaelOmega.p217d_largest_prime_lower` | Proved | `5890511b` | `4b1284e2-67df-440c-870f-9b28c450ccaa` | — |
| helper | `ABCarmichaelOmega.p217d_omega_upper` | Proved | `0e3d353a` | `8ca08c84-fc8a-48f2-8a47-981ce9f09c40` | — |
| helper | `ABCarmichaelOmega.p217e_arith` | Proved | `e882114f` | `75492af5-aaa8-4fc6-8e4b-ac9e2731ca1d` | `ABCarmichael_p186cp_rel`, `ABCarmichael_p186cp_lprime`, `ABCarmichael_p186cp_PP`, `ABCarmichaelOmega_p217e_numk`, `ABCarmichaelOmega_p212e_numl` |
| helper | `ABCarmichaelOmega.p217e_facts` | Proved | `c7722abf` | `4ec26515-7b5f-4f37-aa13-7f47a04b3df4` | — |
| helper | `ABCarmichaelOmega.p217e_far` | Proved | `239e0542` | `3e183c7a-543e-45a0-87d7-075395d316f5` | `ABCarmichael_p186cp_log_lcm`, `ABCarmichaelOmega_p212e_engine`, `ABCarmichaelOmega_p212e_count`, `ABCarmichaelOmega_p212e_pairs`, `ABCarmichaelOmega_p217e_facts`, `ABCarmichaelOmega_p217e_arith` |
| helper | `ABCarmichaelOmega.p217e_kbound` | Proved | `2772bae6` | `18a96bb8-3a6e-4bad-ae47-d819e87231e6` | — |
| helper | `ABCarmichaelOmega.p217e_numk` | Proved | `85f3ece0` | `662c0599-8ecf-4835-b208-25f53d3f0866` | — |
| helper | `ABCarmichaelOmega.p217e_scale` | Proved | `bad8d0db` | `1f3d26e8-c6a2-446e-bf89-ccda9228bbad` | — |
| helper | `ABCarmichaelOmega.p217e_theta_ge` | Proved | `f963fee2` | `069de847-72e3-4cd2-8cef-ed35ad3469e1` | — |

References of the mission (Proved public theorems): `mme_two_pow_le_succ_mul_central_choose`, `ABCarmichael.few_exceptional`, `ABCarmichael.supply_corollary`, `ABCarmichael.published_supply`, `ACarmichael.baker_harman_theorem_1`, `ABCarmichael.lichtman_theorem_1_1`.
