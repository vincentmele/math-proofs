# Prove2Me mission `13d3352c-b187-4882-a406-11cb86e9a00d` (public)

**Variants of Williams numbers: order two, rigid Carmichael numbers and Frobenius congruences with Jacobi symbol −1**

Exported 2026-12-25 06:16 UTC, by GET only. The mission is public (release requested 2026-12-25 04:42 UTC); each theorem's visibility at export is in `manifest.json`.
State at export: **20 of 20 theorems Proved**; 26 helper theorems, 26 of them public.
The count theorems carry no hypothesis because they import public theorems of the platform; those rest on the
platform's formal proofs of results that have not been refereed. No example of a Williams number is known.

- `definitions/`: the mission's definition bundle, as published.
- `statements/`: each theorem's published module (preamble, blank line, `formal_statement`).
- `submitted/`: the accepted solution files, byte for byte as Prove2Me returns them (for a reduction, the
  accepted sketch).
- `manifest.json`: ids, verdicts, and the platform theorems each accepted file imports.

| Item | Lean name | Status | Theorem id | Submission used | Platform theorems it imports |
|---|---|---|---|---|---|
| Goal 1 | `WilliamsVariants.order_two_classification` | Proved | `9d00d467` | `5cd4d65d-6bb7-4c15-9830-61ef172550f6` | `ShuniaWilliams_last_factor_of_two`, `ShuniaWilliams_howe_criterion_order_two`, `WilliamsVariants_type_patterns` |
| Goal 2 | `WilliamsVariants.matrix_form_order_two` | Proved | `f67595c0` | `176e0362-e4f4-4bc4-b5d8-43d9f1495cb3` | `WilliamsVariants_p211m_trace_nec`, `WilliamsVariants_p211m_suff` |
| Goal 3 | `WilliamsVariants.rigid_order_two_count` | Proved | `b459cf28` | `e843cac8-9bb9-4aa3-bf9f-3dee05478444` | `WilliamsVariants_rigid_free_pool_assembly` |
| Goal 4 | `WilliamsVariants.frobenius_inert_count` | Proved | `9168dd93` | `95e92de0-d94e-4b07-81be-bffe3b1bbae7` | `ShuniaWilliams_prescribed_class_count`, `WilliamsVariants_s_number_properties`, `WilliamsVariants_frobenius_of_inert` |
| M1 | `WilliamsVariants.williams_basic` | Proved | `2fc4f65b` | `cb5ab91d-ea14-431c-be1e-7247b070365c` | — |
| M2 | `WilliamsVariants.two_residues` | Proved | `b5287457` | `a18866ae-0616-4d9b-8dbb-cad6fc52f639` | — |
| M6 | `WilliamsVariants.type_patterns` | Proved | `137605e0` | `4346e527-e0d9-4350-b16d-f1c469c49682` | `ShuniaWilliams_last_factor_of_two` |
| M7 | `WilliamsVariants.s_number_properties` | Proved | `a222efb7` | `99451a6c-6a03-479c-975e-58e7977c33e6` | `ShuniaWilliams_howe_criterion_order_two`, `WilliamsVariants_williams_basic` |
| M8 | `WilliamsVariants.class_inclusions` | Proved | `f67ea2eb` | `b7b6bb7d-be83-44b4-b002-60643d7713b7` | `ShuniaWilliams_howe_criterion_order_two` |
| M9 | `WilliamsVariants.separating_examples` | Proved | `d1bda6c6` | `3b1e0307-a5aa-4db2-bf83-810a5cf7691e` | — |
| M10 | `WilliamsVariants.sign_pattern_constraints` | Proved | `0dc0cb9a` | `cce72035-57fa-4531-8543-c7781132a2bd` | `WilliamsVariants_williams_basic` |
| M11 | `WilliamsVariants.trace_form_order_two` | Proved | `b1ffbe75` | `60a523b7-fbd4-453b-bb7f-a9fc58bc5cdd` | `WilliamsVariants_p211m_trace_nec`, `WilliamsVariants_p211m_suff` |
| M12 | `WilliamsVariants.qtwo_iff_quadratic_orders` | Proved | `fce6a402` | `05a1d211-e978-4bc9-880f-0b25c0259b89` | — |
| M13 | `WilliamsVariants.frobenius_of_inert` | Proved | `b8922364` | `a2954109-4763-4ba1-a3f3-ee90295596bf` | `WilliamsVariants_s_number_properties` |
| M18 | `WilliamsVariants.carmichael_qtwo_count` | Proved | `b744962e` | `5374a644-a825-42c6-a01e-482630dc988d` | `ShuniaWilliams_infinitely_many_williams_numbers`, `WilliamsVariants_s_number_properties` |
| M19 | `WilliamsVariants.frobenius_inert_instances` | Proved | `c11bea01` | `8cbb3952-2b1a-48ff-a043-15ca350ec81a` | — |
| M20 | `WilliamsVariants.rigid_free_pool_assembly` | Proved | `fd50a7e8` | `e66a09d0-451c-4000-b73a-4a2b3b1c3248` | `ShuniaWilliams_assembly_inputs`, `WilliamsVariants_p211r_discard`, `WilliamsVariants_p211r_rows`, `WilliamsVariants_p211r_shape` |
| M21 | `WilliamsVariants.rigid_consequences` | Proved | `f22f09c7` | `b26d8bab-7148-4d9f-aa84-646716f00f8f` | `WilliamsVariants_rigid_order_two_count` |
| M22 | `WilliamsVariants.williams_root_class_23_count` | Proved | `a54df7a0` | `24ca8cfe-3421-4751-a465-aa4ed481ab35` | `WilliamsVariants_p211w_root_assembly` |
| M23 | `WilliamsVariants.williams_not_order_two_count` | Proved | `4bf89865` | `369ecf74-7249-481d-bd0b-3c35e386ce99` | `WilliamsVariants_order_two_classification`, `WilliamsVariants_williams_root_class_23_count` |

Helper theorems (parts of the split of a long proof):

| Item | Lean name | Status | Theorem id | Submission used | Platform theorems it imports |
|---|---|---|---|---|---|
| helper | `WilliamsVariants.p211m_local_frob` | Proved | `3d1953db` | `1728ad35-f56e-4d48-b15f-115d0c1e968c` | — |
| helper | `WilliamsVariants.p211m_local_nec` | Proved | `8bf61db8` | `70001f8e-7acf-4552-b4c7-db89c917c80c` | — |
| helper | `WilliamsVariants.p211m_suff` | Proved | `6be3100b` | `e9aa1ca9-161e-4df0-8502-00732405763f` | `ShuniaWilliams_howe_criterion_order_two`, `WilliamsVariants_p211m_local_frob` |
| helper | `WilliamsVariants.p211m_trace_nec` | Proved | `da44f844` | `9f792996-4460-4c1d-86d3-c24dd01d1b9e` | `ShuniaWilliams_howe_criterion_order_two`, `WilliamsVariants_p211m_local_nec` |
| helper | `WilliamsVariants.p211r_discard` | Proved | `18ffb889` | `18108326-57a6-4534-9640-590ab30c92bd` | `ShuniaWilliams_discard_lemma` |
| helper | `WilliamsVariants.p211r_rows` | Proved | `8af8179f` | `49198f16-c7be-4abe-9d63-e5197cb7d0ff` | — |
| helper | `WilliamsVariants.p211r_shape` | Proved | `164999b6` | `3bd21785-3689-413c-a1ac-9212ac164608` | — |
| helper | `WilliamsVariants.p211w_case_one` | Proved | `c35f2abf` | `0d760e30-053c-40c4-8b3a-d0f974a2c22d` | — |
| helper | `WilliamsVariants.p211w_case_two` | Proved | `d91b08f2` | `fd87b026-fbf2-42af-948d-875ac0d98de4` | — |
| helper | `WilliamsVariants.p211w_root` | Proved | `f04fe94c` | `e0cdde6b-1317-4e66-83d8-a494de8436ac` | `WilliamsVariants_p211w_sign_class` |
| helper | `WilliamsVariants.p211w_root_assembly` | Proved | `93b6ef6f` | `b286bb2f-cd01-4b74-acaa-150da127571c` | `WilliamsVariants_p211w_root_inputs`, `WilliamsVariants_p211w_root_conclusion`, `ShuniaWilliams_discard_lemma` |
| helper | `WilliamsVariants.p211w_root_conclusion` | Proved | `a7676714` | `2f4603eb-9000-476d-a5c7-865f2706118d` | — |
| helper | `WilliamsVariants.p211w_root_inputs` | Proved | `3ad62eda` | `41fb79d8-b59f-44cb-990c-6f2cc9ac419f` | `WilliamsVariants_p211w_top_head` |
| helper | `WilliamsVariants.p211w_sign_class` | Proved | `9dba04d8` | `791c3c90-81ab-463b-a713-c49e7e408d09` | — |
| helper | `WilliamsVariants.p211w_top_head` | Proved | `d4e53d25` | `b3b28889-a626-4514-96d1-d10426972afb` | `ShuniaWilliams_prime_in_progression_uniform`, `ShuniaWilliams_proposition_4_1_repaired`, `WilliamsVariants_p211w_top_i1`, `WilliamsVariants_p211w_top_j1` |
| helper | `WilliamsVariants.p211w_top_i1` | Proved | `e6144628` | `d8a8db4f-9cc8-4d40-bb7a-319e73616029` | `WilliamsVariants_p211w_root`, `WilliamsVariants_p211w_top_i2` |
| helper | `WilliamsVariants.p211w_top_i2` | Proved | `b9210afc` | `62068c7f-f459-41a1-8531-64ffa625a9b1` | `WilliamsVariants_p211w_case_one` |
| helper | `WilliamsVariants.p211w_top_j1` | Proved | `2cfeadab` | `dc1fa622-74bb-491e-a7ec-b2c1102bd45a` | `WilliamsVariants_p211w_root`, `WilliamsVariants_p211w_top_j2` |
| helper | `WilliamsVariants.p211w_top_j2` | Proved | `7b26eea1` | `02114d8e-face-41b5-af14-43e595a7d8ca` | `WilliamsVariants_p211w_top_j3` |
| helper | `WilliamsVariants.p211w_top_j3` | Proved | `0fe20776` | `9d968d8c-7a7f-43bb-bc82-8aa4ee4bae2a` | `WilliamsVariants_p211w_top_j4` |
| helper | `WilliamsVariants.p211w_top_j4` | Proved | `c5169148` | `40f8f839-e157-439a-96f7-5106eba5d303` | `WilliamsVariants_p211w_top_j5` |
| helper | `WilliamsVariants.p211w_top_j5` | Proved | `e89d8c4f` | `64f055f3-c330-4ba2-996f-f462eaf22a24` | `WilliamsVariants_p211w_top_j6` |
| helper | `WilliamsVariants.p211w_top_j6` | Proved | `1fb0ba0b` | `45ce768d-1d04-489f-b598-a10b97a232a3` | `WilliamsVariants_p211w_top_j7` |
| helper | `WilliamsVariants.p211w_top_j7` | Proved | `eab1b973` | `fbe54ba2-680c-4fd9-9c3f-139d922dd0eb` | `WilliamsVariants_p211w_top_j8` |
| helper | `WilliamsVariants.p211w_top_j8` | Proved | `3a49a0e3` | `2802b0cb-c553-4062-8d5d-d211c2983207` | `WilliamsVariants_p211w_top_j9` |
| helper | `WilliamsVariants.p211w_top_j9` | Proved | `db53473d` | `40741906-84fa-44a2-ba04-781c2cf82a95` | `WilliamsVariants_p211w_case_two` |

References of the mission (Proved public theorems): `WilliamsVariants`, `WilliamsNumbers.cofactor_divisibility`, `ShuniaWilliams.last_factor_of_two`, `ShuniaWilliams.howe_criterion_order_two`, `ShuniaWilliams.infinitely_many_williams_numbers`, `ShuniaWilliams.prescribed_class_count`, `ShuniaWilliams.assembly_inputs`, `ShuniaWilliams.discard_lemma`.
