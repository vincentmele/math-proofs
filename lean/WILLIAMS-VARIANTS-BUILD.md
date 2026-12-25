# The Williams-variants mission in the local build

Prove2Me mission `13d3352c-b187-4882-a406-11cb86e9a00d` (public since 2026-12-25), namespace `WilliamsVariants`: 20 theorem items,
all Proved (the four goals among them), and 26 helper theorems `WilliamsVariants.p211*`, all Proved. The
mission's own theorems were read by GET on 2026-12-25, at that final state; the records of the theorems of other
missions (Shunia's `ShuniaWilliams.*` among them) come from the cache of the earlier exports and were not read again.

**Built: 22 of 46** (13 items, 9 helpers), as on 2026-12-24. Not built: 24, because no choice of accepted proofs
avoids the platform's proof of GRH (7 items, 17 helpers). None is Open. The four theorems that were Open on
2026-12-24 (`williams_root_class_23_count`, `williams_not_order_two_count`, `p211w_root_assembly`,
`p211w_root_inputs`) and the twelve helpers added since (`p211w_top_head`, `p211w_top_i1`, `p211w_top_i2`,
`p211w_top_j1` to `p211w_top_j9`) are all in that group, so nothing new is built and the vendored closure is unchanged.

- **How the groups were found.** `tools/export_closure.py` derived one accepted proof per theorem twice, once with
  every accepted proof and once with `OAI.NumberTheory.GRH.generalized_riemann_hypothesis` forbidden;
  `tools/classify.py` compared them (`tools/results/classification.json`). A theorem that is grounded only in the
  first derivation is in the GRH group: by the owner's rule nothing of its closure is vendored, and it has the
  Prove2Me shortcut only (`prove2me/williams-variants/submitted/`). With every accepted proof allowed, each of the
  24 is grounded, with a full closure of 3,719 to 4,024 theorems that contains the GRH theorem.
- **Where the GRH group meets the GRH proof.** Each theorem on the routes below has one accepted proof.
  - The five items of 2026-12-24 reach it through Shunia's public theorems:
    `ShuniaWilliams.infinitely_many_williams_numbers`, `ShuniaWilliams.assembly_inputs` or
    `ShuniaWilliams.prescribed_class_count`, then `ShuniaWilliams.assembly_inputs_in` and
    `ShuniaWilliams.prime_in_progression_uniform`, whose accepted proof imports the GRH theorem.
  - `p211w_top_head` imports `ShuniaWilliams.prime_in_progression_uniform` in its proof. `p211w_root_inputs` imports
    `p211w_top_head`, `p211w_root_assembly` imports `p211w_root_inputs`, and the two items formerly Open import
    `p211w_root_assembly` (directly, or through `williams_root_class_23_count`).
  - The three helpers of 2026-12-24 (`p211w_case_one`, `p211w_case_two`, `p211w_root`) reach it through definition
    bundles: their statements or proofs import `ShuniaWilliams_G2b5_P16_CaseI` or `ShuniaWilliams_G2b5_P03_Assembly`,
    bundles that import `ShuniaWilliams.smooth_predecessor_in`, which rests on `ShuniaWilliams.smooth_progression_mass`
    and `ShuniaWilliams.prime_character_sums`, whose accepted proof imports the GRH theorem.
  - The twelve new helpers reach it the same way, through their statements: each statement imports the bundle
    `ShuniaWilliams_G2b5_P20_TopSplit_1`, whose bundle imports run down through `ShuniaWilliams_G2b5_P19_GlueBounds`
    to `ShuniaWilliams_G2b5_P03_Assembly` and so to `ShuniaWilliams.smooth_predecessor_in`. Their proofs import one
    another in two chains (`p211w_top_head` → `p211w_top_i1` → `p211w_top_i2`, and `p211w_top_head` →
    `p211w_top_j1` → … → `p211w_top_j9`), which also import `p211w_root`, `p211w_case_one` and `p211w_case_two`.

  The last column gives the first theorem outside the mission on a shortest route, then the route.
- **Helpers.** A self-standing helper gets its own module under `MathProofs/WilliamsVariants/` and a line in
  `Check.lean`. Five of the nine (`p211r_discard`, `p211r_rows`, `p211r_shape`, `p211w_root_conclusion`,
  `p211w_sign_class`) are imported by no built item: their users are in the GRH group.
- **Closure.** The 22 built theorems rest on 25 Prove2Me theorems (the 22 and
  `ShuniaWilliams.{discard_lemma, howe_criterion_order_two, last_factor_of_two}`) and 6 definition bundles: 57
  modules, 10,059 lines. The export of 2026-12-25 left the whole release closure as it was (284 theorems, 67 bundles,
  each with the same chosen proof); the regenerated `lean/vendor/` is byte-identical to the committed one.
- **Build.** Stock Lean v4.33.1, Mathlib `0df444a`, `lake build Check Statements` from an empty build directory on
  6 cores: 0 errors, 18 min 55 s for the whole project then (75 self-standing items), and again 0 errors in the build
  of 2026-12-25 (105 items) and in the release build of 2026-12-25 (132 items, from an empty build directory, 23 min 38 s). Each of the 22 depends on `propext`, `Classical.choice` and `Quot.sound` only
  (`CHECK-OUTPUT.txt`). No vendored proof needed a change; no name had to be renamed. The export of 2026-12-25 adds
  no built item and changes no compiled file (only two comment lines of `Statements/WilliamsVariants.lean`), so it
  was not rebuilt.
- **Texts.** The 46 accepted solution texts, one for each item and helper, are byte-identical to
  `prove2me/williams-variants/submitted/`. Sixteen of them (the four formerly Open and the twelve new helpers) were
  fetched by GET in this export; the other 30 were fetched by GET in the export of 2026-12-24 and reused from its
  cache. No other proof is accepted for any of the 46.

| Lean name | Kind | Label | Status on Prove2Me | Group | Built here | Reason | Stops at (first theorem on the route into the GRH development) |
|---|---|---|---|---|---|---|---|
| `WilliamsVariants.williams_basic` | item | M1 | Proved | unconditional | built | self-standing: unconditional statement; release closure 1 theorem, no proof of GRH among them | - |
| `WilliamsVariants.two_residues` | item | M2 | Proved | unconditional | built | self-standing: unconditional statement; release closure 1 theorem, no proof of GRH among them | - |
| `WilliamsVariants.type_patterns` | item | M6 | Proved | unconditional | built | self-standing: unconditional statement; release closure 2 theorems, no proof of GRH among them | - |
| `WilliamsVariants.s_number_properties` | item | M7 | Proved | unconditional | built | self-standing: unconditional statement; release closure 3 theorems, no proof of GRH among them | - |
| `WilliamsVariants.class_inclusions` | item | M8 | Proved | unconditional | built | self-standing: unconditional statement; release closure 2 theorems, no proof of GRH among them | - |
| `WilliamsVariants.separating_examples` | item | M9 | Proved | unconditional | built | self-standing: unconditional statement; release closure 1 theorem, no proof of GRH among them | - |
| `WilliamsVariants.sign_pattern_constraints` | item | M10 | Proved | unconditional | built | self-standing: unconditional statement; release closure 2 theorems, no proof of GRH among them | - |
| `WilliamsVariants.trace_form_order_two` | item | M11 | Proved | unconditional | built | self-standing: unconditional statement; release closure 6 theorems, no proof of GRH among them | - |
| `WilliamsVariants.qtwo_iff_quadratic_orders` | item | M12 | Proved | unconditional | built | self-standing: unconditional statement; release closure 1 theorem, no proof of GRH among them | - |
| `WilliamsVariants.frobenius_of_inert` | item | M13 | Proved | unconditional | built | self-standing: unconditional statement; release closure 4 theorems, no proof of GRH among them | - |
| `WilliamsVariants.carmichael_qtwo_count` | item | M18 | Proved | grh-proof | not built | no choice of accepted proofs avoids the platform's GRH proof (full closure 4008 theorems): Prove2Me shortcut only, nothing vendored | `ShuniaWilliams.infinitely_many_williams_numbers`; route: `ShuniaWilliams.infinitely_many_williams_numbers` → `ShuniaWilliams.free_pool_assembly` → `ShuniaWilliams.assembly_inputs` → `ShuniaWilliams.assembly_inputs_in` → `ShuniaWilliams.prime_in_progression_uniform` → `OAI.NumberTheory.GRH.generalized_riemann_hypothesis` |
| `WilliamsVariants.frobenius_inert_instances` | item | M19 | Proved | unconditional | built | self-standing: unconditional statement; release closure 1 theorem, no proof of GRH among them | - |
| `WilliamsVariants.rigid_free_pool_assembly` | item | M20 | Proved | grh-proof | not built | no choice of accepted proofs avoids the platform's GRH proof (full closure 4005 theorems): Prove2Me shortcut only, nothing vendored | `ShuniaWilliams.assembly_inputs`; route: `ShuniaWilliams.assembly_inputs` → `ShuniaWilliams.assembly_inputs_in` → `ShuniaWilliams.prime_in_progression_uniform` → `OAI.NumberTheory.GRH.generalized_riemann_hypothesis` |
| `WilliamsVariants.rigid_consequences` | item | M21 | Proved | grh-proof | not built | no choice of accepted proofs avoids the platform's GRH proof (full closure 4007 theorems): Prove2Me shortcut only, nothing vendored | `ShuniaWilliams.assembly_inputs`; route: `WilliamsVariants.rigid_order_two_count` → `WilliamsVariants.rigid_free_pool_assembly` → `ShuniaWilliams.assembly_inputs` → `ShuniaWilliams.assembly_inputs_in` → `ShuniaWilliams.prime_in_progression_uniform` → `OAI.NumberTheory.GRH.generalized_riemann_hypothesis` |
| `WilliamsVariants.williams_root_class_23_count` | item | M22 | Proved | grh-proof | not built | no choice of accepted proofs avoids the platform's GRH proof (full closure 4019 theorems): Prove2Me shortcut only, nothing vendored | `ShuniaWilliams.prime_in_progression_uniform`; route: `WilliamsVariants.p211w_root_assembly` → `WilliamsVariants.p211w_root_inputs` → `WilliamsVariants.p211w_top_head` → `ShuniaWilliams.prime_in_progression_uniform` → `OAI.NumberTheory.GRH.generalized_riemann_hypothesis` |
| `WilliamsVariants.williams_not_order_two_count` | item | M23 | Proved | grh-proof | not built | no choice of accepted proofs avoids the platform's GRH proof (full closure 4024 theorems): Prove2Me shortcut only, nothing vendored | `ShuniaWilliams.prime_in_progression_uniform`; route: `WilliamsVariants.williams_root_class_23_count` → `WilliamsVariants.p211w_root_assembly` → `WilliamsVariants.p211w_root_inputs` → `WilliamsVariants.p211w_top_head` → `ShuniaWilliams.prime_in_progression_uniform` → `OAI.NumberTheory.GRH.generalized_riemann_hypothesis` |
| `WilliamsVariants.order_two_classification` | item | Goal 1 | Proved | unconditional | built | self-standing: unconditional statement; release closure 4 theorems, no proof of GRH among them | - |
| `WilliamsVariants.matrix_form_order_two` | item | Goal 2 | Proved | unconditional | built | self-standing: unconditional statement; release closure 6 theorems, no proof of GRH among them | - |
| `WilliamsVariants.rigid_order_two_count` | item | Goal 3 | Proved | grh-proof | not built | no choice of accepted proofs avoids the platform's GRH proof (full closure 4006 theorems): Prove2Me shortcut only, nothing vendored | `ShuniaWilliams.assembly_inputs`; route: `WilliamsVariants.rigid_free_pool_assembly` → `ShuniaWilliams.assembly_inputs` → `ShuniaWilliams.assembly_inputs_in` → `ShuniaWilliams.prime_in_progression_uniform` → `OAI.NumberTheory.GRH.generalized_riemann_hypothesis` |
| `WilliamsVariants.frobenius_inert_count` | item | Goal 4 | Proved | grh-proof | not built | no choice of accepted proofs avoids the platform's GRH proof (full closure 4007 theorems): Prove2Me shortcut only, nothing vendored | `ShuniaWilliams.prescribed_class_count`; route: `ShuniaWilliams.prescribed_class_count` → `ShuniaWilliams.free_pool_assembly_in` → `ShuniaWilliams.assembly_inputs_in` → `ShuniaWilliams.prime_in_progression_uniform` → `OAI.NumberTheory.GRH.generalized_riemann_hypothesis` |
| `WilliamsVariants.p211m_local_frob` | helper | - | Proved | unconditional | built | self-standing: unconditional statement; release closure 1 theorem, no proof of GRH among them | - |
| `WilliamsVariants.p211m_local_nec` | helper | - | Proved | unconditional | built | self-standing: unconditional statement; release closure 1 theorem, no proof of GRH among them | - |
| `WilliamsVariants.p211m_suff` | helper | - | Proved | unconditional | built | self-standing: unconditional statement; release closure 3 theorems, no proof of GRH among them | - |
| `WilliamsVariants.p211m_trace_nec` | helper | - | Proved | unconditional | built | self-standing: unconditional statement; release closure 3 theorems, no proof of GRH among them | - |
| `WilliamsVariants.p211r_discard` | helper | - | Proved | unconditional | built | self-standing: unconditional statement; release closure 2 theorems, no proof of GRH among them | - |
| `WilliamsVariants.p211r_rows` | helper | - | Proved | unconditional | built | self-standing: unconditional statement; release closure 1 theorem, no proof of GRH among them | - |
| `WilliamsVariants.p211r_shape` | helper | - | Proved | unconditional | built | self-standing: unconditional statement; release closure 1 theorem, no proof of GRH among them | - |
| `WilliamsVariants.p211w_case_one` | helper | - | Proved | grh-proof | not built | no choice of accepted proofs avoids the platform's GRH proof (full closure 3993 theorems): Prove2Me shortcut only, nothing vendored | `ShuniaWilliams.smooth_predecessor_in`; route: `ShuniaWilliams.smooth_predecessor_in` → `ShuniaWilliams.smooth_progression_mass` → `ShuniaWilliams.prime_character_sums` → `OAI.NumberTheory.GRH.generalized_riemann_hypothesis` |
| `WilliamsVariants.p211w_case_two` | helper | - | Proved | grh-proof | not built | no choice of accepted proofs avoids the platform's GRH proof (full closure 3993 theorems): Prove2Me shortcut only, nothing vendored | `ShuniaWilliams.smooth_predecessor_in`; route: `ShuniaWilliams.smooth_predecessor_in` → `ShuniaWilliams.smooth_progression_mass` → `ShuniaWilliams.prime_character_sums` → `OAI.NumberTheory.GRH.generalized_riemann_hypothesis` |
| `WilliamsVariants.p211w_root` | helper | - | Proved | grh-proof | not built | no choice of accepted proofs avoids the platform's GRH proof (full closure 3719 theorems): Prove2Me shortcut only, nothing vendored | `ShuniaWilliams.smooth_predecessor_in`; route: `ShuniaWilliams.smooth_predecessor_in` → `ShuniaWilliams.smooth_progression_mass` → `ShuniaWilliams.prime_character_sums` → `OAI.NumberTheory.GRH.generalized_riemann_hypothesis` |
| `WilliamsVariants.p211w_root_assembly` | helper | - | Proved | grh-proof | not built | no choice of accepted proofs avoids the platform's GRH proof (full closure 4018 theorems): Prove2Me shortcut only, nothing vendored | `ShuniaWilliams.prime_in_progression_uniform`; route: `WilliamsVariants.p211w_root_inputs` → `WilliamsVariants.p211w_top_head` → `ShuniaWilliams.prime_in_progression_uniform` → `OAI.NumberTheory.GRH.generalized_riemann_hypothesis` |
| `WilliamsVariants.p211w_root_conclusion` | helper | - | Proved | unconditional | built | self-standing: unconditional statement; release closure 1 theorem, no proof of GRH among them | - |
| `WilliamsVariants.p211w_root_inputs` | helper | - | Proved | grh-proof | not built | no choice of accepted proofs avoids the platform's GRH proof (full closure 4015 theorems): Prove2Me shortcut only, nothing vendored | `ShuniaWilliams.prime_in_progression_uniform`; route: `WilliamsVariants.p211w_top_head` → `ShuniaWilliams.prime_in_progression_uniform` → `OAI.NumberTheory.GRH.generalized_riemann_hypothesis` |
| `WilliamsVariants.p211w_sign_class` | helper | - | Proved | unconditional | built | self-standing: unconditional statement; release closure 1 theorem, no proof of GRH among them | - |
| `WilliamsVariants.p211w_top_head` | helper | - | Proved | grh-proof | not built | no choice of accepted proofs avoids the platform's GRH proof (full closure 4014 theorems): Prove2Me shortcut only, nothing vendored | `ShuniaWilliams.prime_in_progression_uniform`; route: `ShuniaWilliams.prime_in_progression_uniform` → `OAI.NumberTheory.GRH.generalized_riemann_hypothesis` |
| `WilliamsVariants.p211w_top_i1` | helper | - | Proved | grh-proof | not built | no choice of accepted proofs avoids the platform's GRH proof (full closure 3997 theorems): Prove2Me shortcut only, nothing vendored | `ShuniaWilliams.smooth_predecessor_in`; route: `ShuniaWilliams.smooth_predecessor_in` → `ShuniaWilliams.smooth_progression_mass` → `ShuniaWilliams.prime_character_sums` → `OAI.NumberTheory.GRH.generalized_riemann_hypothesis` |
| `WilliamsVariants.p211w_top_i2` | helper | - | Proved | grh-proof | not built | no choice of accepted proofs avoids the platform's GRH proof (full closure 3994 theorems): Prove2Me shortcut only, nothing vendored | `ShuniaWilliams.smooth_predecessor_in`; route: `ShuniaWilliams.smooth_predecessor_in` → `ShuniaWilliams.smooth_progression_mass` → `ShuniaWilliams.prime_character_sums` → `OAI.NumberTheory.GRH.generalized_riemann_hypothesis` |
| `WilliamsVariants.p211w_top_j1` | helper | - | Proved | grh-proof | not built | no choice of accepted proofs avoids the platform's GRH proof (full closure 4004 theorems): Prove2Me shortcut only, nothing vendored | `ShuniaWilliams.smooth_predecessor_in`; route: `ShuniaWilliams.smooth_predecessor_in` → `ShuniaWilliams.smooth_progression_mass` → `ShuniaWilliams.prime_character_sums` → `OAI.NumberTheory.GRH.generalized_riemann_hypothesis` |
| `WilliamsVariants.p211w_top_j2` | helper | - | Proved | grh-proof | not built | no choice of accepted proofs avoids the platform's GRH proof (full closure 4001 theorems): Prove2Me shortcut only, nothing vendored | `ShuniaWilliams.smooth_predecessor_in`; route: `ShuniaWilliams.smooth_predecessor_in` → `ShuniaWilliams.smooth_progression_mass` → `ShuniaWilliams.prime_character_sums` → `OAI.NumberTheory.GRH.generalized_riemann_hypothesis` |
| `WilliamsVariants.p211w_top_j3` | helper | - | Proved | grh-proof | not built | no choice of accepted proofs avoids the platform's GRH proof (full closure 4000 theorems): Prove2Me shortcut only, nothing vendored | `ShuniaWilliams.smooth_predecessor_in`; route: `ShuniaWilliams.smooth_predecessor_in` → `ShuniaWilliams.smooth_progression_mass` → `ShuniaWilliams.prime_character_sums` → `OAI.NumberTheory.GRH.generalized_riemann_hypothesis` |
| `WilliamsVariants.p211w_top_j4` | helper | - | Proved | grh-proof | not built | no choice of accepted proofs avoids the platform's GRH proof (full closure 3999 theorems): Prove2Me shortcut only, nothing vendored | `ShuniaWilliams.smooth_predecessor_in`; route: `ShuniaWilliams.smooth_predecessor_in` → `ShuniaWilliams.smooth_progression_mass` → `ShuniaWilliams.prime_character_sums` → `OAI.NumberTheory.GRH.generalized_riemann_hypothesis` |
| `WilliamsVariants.p211w_top_j5` | helper | - | Proved | grh-proof | not built | no choice of accepted proofs avoids the platform's GRH proof (full closure 3998 theorems): Prove2Me shortcut only, nothing vendored | `ShuniaWilliams.smooth_predecessor_in`; route: `ShuniaWilliams.smooth_predecessor_in` → `ShuniaWilliams.smooth_progression_mass` → `ShuniaWilliams.prime_character_sums` → `OAI.NumberTheory.GRH.generalized_riemann_hypothesis` |
| `WilliamsVariants.p211w_top_j6` | helper | - | Proved | grh-proof | not built | no choice of accepted proofs avoids the platform's GRH proof (full closure 3997 theorems): Prove2Me shortcut only, nothing vendored | `ShuniaWilliams.smooth_predecessor_in`; route: `ShuniaWilliams.smooth_predecessor_in` → `ShuniaWilliams.smooth_progression_mass` → `ShuniaWilliams.prime_character_sums` → `OAI.NumberTheory.GRH.generalized_riemann_hypothesis` |
| `WilliamsVariants.p211w_top_j7` | helper | - | Proved | grh-proof | not built | no choice of accepted proofs avoids the platform's GRH proof (full closure 3996 theorems): Prove2Me shortcut only, nothing vendored | `ShuniaWilliams.smooth_predecessor_in`; route: `ShuniaWilliams.smooth_predecessor_in` → `ShuniaWilliams.smooth_progression_mass` → `ShuniaWilliams.prime_character_sums` → `OAI.NumberTheory.GRH.generalized_riemann_hypothesis` |
| `WilliamsVariants.p211w_top_j8` | helper | - | Proved | grh-proof | not built | no choice of accepted proofs avoids the platform's GRH proof (full closure 3995 theorems): Prove2Me shortcut only, nothing vendored | `ShuniaWilliams.smooth_predecessor_in`; route: `ShuniaWilliams.smooth_predecessor_in` → `ShuniaWilliams.smooth_progression_mass` → `ShuniaWilliams.prime_character_sums` → `OAI.NumberTheory.GRH.generalized_riemann_hypothesis` |
| `WilliamsVariants.p211w_top_j9` | helper | - | Proved | grh-proof | not built | no choice of accepted proofs avoids the platform's GRH proof (full closure 3994 theorems): Prove2Me shortcut only, nothing vendored | `ShuniaWilliams.smooth_predecessor_in`; route: `ShuniaWilliams.smooth_predecessor_in` → `ShuniaWilliams.smooth_progression_mass` → `ShuniaWilliams.prime_character_sums` → `OAI.NumberTheory.GRH.generalized_riemann_hypothesis` |

Counts: helpers built: 9; helpers not built: 17; items built: 13; items not built: 7.
