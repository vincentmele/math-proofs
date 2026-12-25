# Prove2Me mission `53570d0b-622a-49b4-a8ea-d0f88e5e207d` (public)

**Carmichael numbers of order three under GRH and one smoothness hypothesis**

Exported 2026-12-25 05:47 UTC, by GET only. The mission is public (release requested 2026-12-25 01:20 UTC); each theorem's visibility at export is in `manifest.json`.
State at export: **20 of 20 theorems Proved**; 19 helper theorems, 19 of them public.
Every goal assumes GRH (`ABCarmichael.GRHStatement`) and a smoothness hypothesis that nobody can prove;
a Proved goal is a proved implication, not an unconditional result.

- `definitions/`: the mission's definition bundle, as published.
- `statements/`: each theorem's published module (preamble, blank line, `formal_statement`).
- `submitted/`: the accepted solution files, byte for byte as Prove2Me returns them (for a reduction, the
  accepted sketch).
- `manifest.json`: ids, verdicts, and the platform theorems each accepted file imports.

| Item | Lean name | Status | Theorem id | Submission used | Platform theorems it imports |
|---|---|---|---|---|---|
| Goal 1 | `HigherCarmichael.agrawal_seven_count` | Proved | `d2afebd1` | `a63f6b8d-4920-46d0-a990-8840cd9c4fac` | `HigherCarmichael_agrawal_count_every_r` |
| Goal 2 | `HigherCarmichael.rigid_order_three_count` | Proved | `dc39d492` | `05e5e51c-0c45-4dc7-9ea4-76f4e1d6951d` | `HigherCarmichael_local_condition_order_three`, `HigherCarmichael_rigid_count_every_order` |
| Goal 3 | `HigherCarmichael.frobenius_type_count` | Proved | `dff55529` | `0770393a-08db-4c1b-b199-509001e85ea6` | `HigherCarmichael_compatible_subfamily_quartic`, `HigherCarmichael_frobenius_type_properties`, `HigherCarmichael_p210n_root_count` |
| Goal 4 | `HigherCarmichael.frobenius_type_seven_count` | Proved | `60c270f1` | `461271c9-c6f7-4f8d-b685-f5a93d919789` | `HigherCarmichael_compatible_subfamily_quartic`, `HigherCarmichael_frobenius_type_properties`, `HigherCarmichael_counterexample_of_cubic_class`, `HigherCarmichael_p210n_root_count` |
| M1 | `HigherCarmichael.howe_theorem_1` | Proved | `cdf5d56b` | `a9d95572-37fb-40b4-9be4-efa87bffeb22` | `HigherCarmichael_p210h_necessity`, `HigherCarmichael_p210h_exponent`, `HigherCarmichael_p210h_power_eq` |
| M2 | `HigherCarmichael.howe_construction` | Proved | `52ac97ac` | `3169ee04-ef6f-4e5a-a5ee-09e4a7f0eeb3` | `HigherCarmichael_howe_theorem_1` |
| M3 | `HigherCarmichael.local_condition_order_three` | Proved | `f37512a9` | `9ac3a69b-ede4-456f-a723-395497c33f64` | — |
| M4 | `HigherCarmichael.frobenius_type_properties` | Proved | `be77a6ae` | `036e71bb-973f-412a-a93b-a26baf8b3d83` | `HigherCarmichael_howe_theorem_1` |
| M5 | `HigherCarmichael.frobenius_congruence` | Proved | `44bb98c1` | `065868e9-4655-4f10-9c9c-1dcecc37a22a` | — |
| M6 | `HigherCarmichael.counterexample_of_cubic_class` | Proved | `a2142835` | `87199528-bad1-47ab-914d-0b425a16843a` | `HigherCarmichael_frobenius_congruence` |
| M8 | `HigherCarmichael.prime_in_class` | Proved | `997727e7` | `58518292-c2b2-44ed-aa5c-fed2a577ffee` | `NearCubicPrimality_uniform_character_theta_count` |
| M9 | `HigherCarmichael.character_gap` | Proved | `c1a6e844` | `8669f7a8-bc2e-4a30-b2a1-19a7f87ebd13` | `CarmichaelShort_t12_prime_char_interval`, `HigherCarmichael_p210e_select`, `HigherCarmichael_p210e_char_bound` |
| M11 | `HigherCarmichael.compatible_subfamily_cubic` | Proved | `2f27a1d8` | `cc0579f9-cdf2-49dc-abb2-7840252bc665` | `HigherCarmichael_p210c_main`, `HigherCarmichael_p210c_lift`, `HigherCarmichael_p210c_roots` |
| M12 | `HigherCarmichael.compatible_subfamily_quartic` | Proved | `f1892a65` | `e1920c1c-ee4e-4df0-b9d4-78642fb5080f` | `HigherCarmichael_p210c_main`, `HigherCarmichael_p210c_lift`, `HigherCarmichael_p210c_roots` |
| M13 | `HigherCarmichael.howe_construction_grh` | Proved | `3e28fe2e` | `b48542d9-9bc5-4a1a-83dc-e2be46102472` | `ACarmichael_fourier_subset_count`, `HigherCarmichael_character_gap` |
| M14 | `HigherCarmichael.rigid_count_every_order` | Proved | `78579370` | `fe8db3a5-5ae0-4751-a92d-b53d06a1bd26` | `HigherCarmichael_p210n_interp`, `HigherCarmichael_p210n_rigid_single` |
| M15 | `HigherCarmichael.agrawal_count_every_r` | Proved | `4ef4f6ef` | `e778d638-7f4c-43fa-9f90-1699cf3eed39` | `HigherCarmichael_compatible_subfamily_cubic`, `HigherCarmichael_counterexample_of_cubic_class`, `HigherCarmichael_p210n_root_count` |
| M16 | `HigherCarmichael.howe_assumption_corollary` | Proved | `d0f52ca5` | `0a474d89-7494-48df-b8f0-9f200f41a7d0` | `ACarmichael_lcm_smooth_bound`, `HigherCarmichael_p210s_asymptotics`, `HigherCarmichael_howe_construction_grh`, `HigherCarmichael_howe_construction` |
| M17 | `HigherCarmichael.davenport_bound` | Proved | `614ac437` | `c30aa5d8-8801-4654-a7d3-589a45c12dbb` | — |
| M18 | `HigherCarmichael.davenport_form` | Proved | `0f96e101` | `90fd1fef-e930-4c43-903e-4fece1eb30b6` | `HigherCarmichael_davenport_bound`, `HigherCarmichael_howe_construction` |

Helper theorems (parts of the split of a long proof):

| Item | Lean name | Status | Theorem id | Submission used | Platform theorems it imports |
|---|---|---|---|---|---|
| helper | `HigherCarmichael.p210c_colour` | Proved | `fe357aa9` | `f0329b17-a591-4754-bcde-d64d82a04bf7` | — |
| helper | `HigherCarmichael.p210c_crt` | Proved | `fe37effd` | `7f903a81-38fd-404e-9a20-573909b96824` | — |
| helper | `HigherCarmichael.p210c_few` | Proved | `cf464f8b` | `54020203-feef-4d9a-9586-e7b1406acae3` | `ACarmichael_card_large_prime_divisors` |
| helper | `HigherCarmichael.p210c_lift` | Proved | `cbaf4b44` | `3bd8c841-93f2-4d40-bd26-4bdc71bf0286` | — |
| helper | `HigherCarmichael.p210c_main` | Proved | `03fffdd0` | `6874928e-154d-4fe9-b2c4-5a2de26aafae` | `HigherCarmichael_p210c_colour`, `HigherCarmichael_p210c_crt`, `HigherCarmichael_p210c_few` |
| helper | `HigherCarmichael.p210c_roots` | Proved | `9376a88a` | `ac369b29-96da-4168-94d4-b59aad61c668` | — |
| helper | `HigherCarmichael.p210e_char_bound` | Proved | `a25236fc` | `f662f4e8-aaf9-43ad-aaa0-a9195337ed43` | — |
| helper | `HigherCarmichael.p210e_select` | Proved | `a4a2a08c` | `ec6fb2bd-0951-46fa-8a36-3e79a326605e` | — |
| helper | `HigherCarmichael.p210h_exponent` | Proved | `5d49d222` | `baefa3be-9cc8-4e98-a887-46486c7cf30a` | — |
| helper | `HigherCarmichael.p210h_necessity` | Proved | `c3a951fc` | `42310da2-604e-4846-b676-e922edf32726` | — |
| helper | `HigherCarmichael.p210h_power_eq` | Proved | `e38defbc` | `633f2c5e-2b16-4287-8ad4-92ea79060a2a` | — |
| helper | `HigherCarmichael.p210n_fourier_step` | Proved | `35279c1b` | `259936c9-f101-4bdb-abbe-8a073b1361dd` | `ACarmichael_fourier_subset_count` |
| helper | `HigherCarmichael.p210n_interp` | Proved | `f42ae864` | `56475bd7-8380-4dfb-a868-f6348c6e7ce5` | — |
| helper | `HigherCarmichael.p210n_rigid_single` | Proved | `441cb9d0` | `db16fee2-ac01-4604-850e-92d098c72ea9` | `HigherCarmichael_howe_construction`, `HigherCarmichael_p210n_subset_count`, `ACarmichael_lcm_smooth_bound`, `ACarmichael_primeCounting_le` |
| helper | `HigherCarmichael.p210n_root_count` | Proved | `ed7a1fd6` | `15e23a34-0216-4be3-b106-e678c22cc57e` | `HigherCarmichael_p210n_interp`, `HigherCarmichael_p210n_root_single` |
| helper | `HigherCarmichael.p210n_root_pool` | Proved | `69f80bf4` | `af09f563-94f0-4c6e-af30-a626fc982754` | `HigherCarmichael_prime_in_class`, `ACarmichael_lcm_smooth_bound`, `ACarmichael_primeCounting_le`, `ACarmichael_card_large_prime_divisors` |
| helper | `HigherCarmichael.p210n_root_single` | Proved | `c8a6b7f5` | `c3a239ed-4218-469f-8c5e-18bfc3771ea4` | `HigherCarmichael_p210n_subset_count`, `HigherCarmichael_p210n_root_pool` |
| helper | `HigherCarmichael.p210n_subset_count` | Proved | `359c8508` | `9789f083-1ab0-42c8-ad4c-9b6efe550f9e` | `HigherCarmichael_character_gap`, `HigherCarmichael_p210n_fourier_step` |
| helper | `HigherCarmichael.p210s_asymptotics` | Proved | `ae315037` | `a879ab52-75b2-440c-9155-02dc3c0cb1e1` | — |

References of the mission (Proved public theorems): `HigherCarmichael`, `ABCarmichael.grh_prime_sum`, `ACarmichael.fourier_subset_count`.
