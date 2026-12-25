# The ABCarmichaelOmega mission in the local build

Prove2Me mission `b6c50f1a-86a4-429c-8c5c-cc563437ce8e` (public since 2026-12-25; proposal `54d22b2c`), namespace
`ABCarmichaelOmega`: 20 theorem items (18 Proved, the five goals among them; `aghs_every_k` and
`aghs_10333229505_factors`, two cited results, Open) and 42 helper theorems, `ABCarmichaelOmega.p212*` (21) and
`ABCarmichaelOmega.p217*` (21), all Proved. The first 13 items and the 21 `p212*` helpers were read by GET on
2026-12-25; the 7 items added as milestones that day (`scale_count_wide`, `whole_range_count`, `conj2b_in_range`,
`least_exact_omega`, `least_exact_omega_parity`, `least_exact_omega_log_loss`, `extremal_carmichael`) and the 21
`p217*` helpers were read by GET later that day.

**Built: 57 of 62** (15 items, 42 helpers). Not built: 3 items because no choice of accepted proofs avoids the
platform's proof of GRH (`count_rad`, `larsen_wright_theorem_1`, `conj2b_in_range`), 2 because they are Open.

- **How the groups were found.** `tools/export_closure.py` derived one accepted proof per theorem twice, once with
  every accepted proof and once with `OAI.NumberTheory.GRH.generalized_riemann_hypothesis` forbidden;
  `tools/classify.py` compared them (`tools/results/classification.json`). The closures follow chosen proofs,
  statement imports and the theorems that definition bundles import. A theorem that is grounded only in the first
  derivation is in the GRH group: by the owner's rule nothing of its closure is vendored, and it has the Prove2Me
  shortcut only (`prove2me/abcarmichael-omega/submitted/`).
- **The 57 built theorems do not reach the GRH proof.** Each has a release closure (largest:
  `least_exact_omega_parity`, 133 theorems) that holds neither the GRH theorem nor any `OAI.NumberTheory.GRH.*` or
  `GRHLean.*` theorem. Their closures in the derivation that allows every accepted proof do not hold it either. The
  goals and milestones that assume GRH take it as the hypothesis `ABCarmichael.GRHStatement`; of the helpers,
  `p212e_engine`, `p217b_exists`, `p217d_carmichael_family` and `p217e_far` do.
- **Where the GRH group meets the GRH proof.** `count_rad` (Goal 4) reaches it through the public theorem
  `ABCarmichael.published_supply`, whose one accepted proof uses `ACarmichael.supply_every_alpha` and so Hughes's
  Theorem 3 (`HughesCSP.Paper.thm3_cramer`), as for the first paper's GRH-group items. `conj2b_in_range` (Added 3)
  reaches it the same way: its one accepted proof imports `ABCarmichael.published_supply`; its other imports
  `whole_range_count` and `p217c_upper_exponent` need no GRH proof (release closures 66 and 3), so its two helpers
  `p217c_upper_exponent` and `p217c_omega_upper` are built although no built item uses them.
  `larsen_wright_theorem_1` (C1, a cited theorem) imports the GRH theorem itself in its one accepted proof. Its other
  imports need no GRH proof: `count_beta0`, `CarmichaelShort.carmichael_iff_one_one`, and `GRH.grh_critical_line_iff`
  (closure 1). The last column gives the first theorem outside the mission on a shortest route, then the route.
- **Helpers.** Each of the 42 gets its own module under `MathProofs/ABCarmichaelOmega/` and a line in `Check.lean`;
  each `p212*` helper is imported by at least five built items, each `p217*` helper other than the two of
  `conj2b_in_range` by at least one.
- **Closure.** The 57 built theorems rest on 158 Prove2Me theorems and 24 definition bundles: 341 modules, 66,687
  lines. New to the vendored closure on 2026-12-25: the first 30 with `mme_two_pow_le_succ_mul_central_choose` (used
  by `p212d_main_term`) and the bundle `ABCarmichaelOmega`; then the 27 added ones with the public theorem
  `Erdos1210.mertens_reciprocal_prime_upper` (used by `p217c_upper_exponent`), and no new bundle. The GRH-group
  items have full closures of 3,654 (`count_rad`), 3,657 (`conj2b_in_range`) and 2,483 (`larsen_wright_theorem_1`)
  theorems.
- **Build.** Stock Lean v4.33.1, Mathlib `0df444a`, `lake build Check Statements` from an empty build directory on
  6 cores: 0 errors, 23 min 25 s for the whole project (132 self-standing items; 22 min 9 s for the 105 of the first
  build). Built again in the release build of 2026-12-25 (132 self-standing items, from an empty build directory): 0 errors, 23 min 38 s. Each of the 57 depends on `propext`, `Classical.choice` and `Quot.sound` only (`CHECK-OUTPUT.txt`). No
  vendored proof needed a change; no name had to be renamed. `p212e_arith`, `p212e_facts_a`, `p212e_final`,
  `p217a_arith`, `p217a_final`, `p217e_arith` and `least_exact_omega_log_loss` raise `maxHeartbeats`, as published.
- **One generator fix.** The accepted texts of `p212b_gaussian` and `p212b_one_factor` declare a helper
  `theorem solution` inside their own namespace and then the platform's `theorem solution` at the root, which calls
  the helper. `tools/generate_lake.py` used to rename both. It now renames only the root one when a text has more
  than one; the namespaced one is made `private` like any other declaration. No earlier vendored file changed.
- **Texts.** The 60 accepted solution texts, fetched by GET for the 18 Proved items and the 42 helpers (32 in the
  first export, 28 in the second), are byte-identical to `prove2me/abcarmichael-omega/submitted/`. No other proof of
  these theorems is accepted.

| Lean name | Kind | Label | Status on Prove2Me | Group | Built here | Reason | Stops at (first theorem on the route into the GRH development) |
|---|---|---|---|---|---|---|---|
| `ABCarmichaelOmega.scale_count` | item | Goal 1 | Proved | grh-hypothesis | built | self-standing: GRH as hypothesis; release closure 64 theorems, no proof of GRH among them | - |
| `ABCarmichaelOmega.count_of_supply` | item | Goal 2 | Proved | grh-hypothesis | built | self-standing: GRH as hypothesis; release closure 66 theorems, no proof of GRH among them | - |
| `ABCarmichaelOmega.count_beta0` | item | Goal 3 | Proved | grh-hypothesis | built | self-standing: GRH as hypothesis; release closure 129 theorems, no proof of GRH among them | - |
| `ABCarmichaelOmega.count_rad` | item | Goal 4 | Proved | grh-proof | not built | no choice of accepted proofs avoids the platform's GRH proof (full closure 3654 theorems): Prove2Me shortcut only, nothing vendored | `ABCarmichael.published_supply`; route: `ABCarmichael.published_supply` → `ACarmichael.supply_every_alpha` → `HughesCSP.Paper.thm3_cramer` → `HughesCSP.HughesFinal.cramer` → `HughesCSP.KhaleGRH.khaleZF_body` → `HughesCSP.KhaleGRH.hGRH_zf` → `OAI.NumberTheory.GRH.generalized_riemann_hypothesis` |
| `ABCarmichaelOmega.prescribed_factor` | item | Goal 5 | Proved | grh-hypothesis | built | self-standing: GRH as hypothesis; release closure 128 theorems, no proof of GRH among them | - |
| `ABCarmichaelOmega.binomial_mode` | item | M1 | Proved | unconditional | built | self-standing: unconditional statement; release closure 1 theorem, no proof of GRH among them | - |
| `ABCarmichaelOmega.mean_of_product` | item | M3 | Proved | unconditional | built | self-standing: unconditional statement; release closure 3 theorems, no proof of GRH among them | - |
| `ABCarmichaelOmega.weighted_correction_primes` | item | M5 | Proved | grh-hypothesis | built | self-standing: GRH as hypothesis; release closure 32 theorems, no proof of GRH among them | - |
| `ABCarmichaelOmega.exact_size_fourier` | item | M6 | Proved | unconditional | built | self-standing: unconditional statement; release closure 8 theorems, no proof of GRH among them | - |
| `ABCarmichaelOmega.counting_proposition_exact` | item | M7 | Proved | grh-hypothesis | built | self-standing: GRH as hypothesis; release closure 65 theorems, no proof of GRH among them | - |
| `ABCarmichaelOmega.larsen_wright_theorem_1` | item | C1 (cited) | Proved | grh-proof | not built | no choice of accepted proofs avoids the platform's GRH proof (full closure 2483 theorems): Prove2Me shortcut only, nothing vendored | `OAI.NumberTheory.GRH.generalized_riemann_hypothesis`; route: `OAI.NumberTheory.GRH.generalized_riemann_hypothesis`; its one accepted proof imports `OAI.NumberTheory.GRH.generalized_riemann_hypothesis` directly; its other imports `count_beta0`, `CarmichaelShort.carmichael_iff_one_one` and `GRH.grh_critical_line_iff` need no GRH proof (closures 129, 1 and 1) |
| `ABCarmichaelOmega.aghs_every_k` | item | C2 (cited) | Open | not-proved | not built | Open on Prove2Me: no accepted submission (a cited result) | - |
| `ABCarmichaelOmega.aghs_10333229505_factors` | item | C2 (cited) | Open | not-proved | not built | Open on Prove2Me: no accepted submission (a cited result) | - |
| `ABCarmichaelOmega.scale_count_wide` | item | Added 1 | Proved | grh-hypothesis | built | self-standing: GRH as hypothesis; release closure 65 theorems, no proof of GRH among them | - |
| `ABCarmichaelOmega.whole_range_count` | item | Added 2 | Proved | grh-hypothesis | built | self-standing: GRH as hypothesis; release closure 66 theorems, no proof of GRH among them | - |
| `ABCarmichaelOmega.conj2b_in_range` | item | Added 3 | Proved | grh-proof | not built | no choice of accepted proofs avoids the platform's GRH proof (full closure 3657 theorems): Prove2Me shortcut only, nothing vendored | `ABCarmichael.published_supply`; route: `ABCarmichael.published_supply` → `ACarmichael.supply_every_alpha` → `HughesCSP.Paper.thm3_cramer` → `HughesCSP.HughesFinal.cramer` → `HughesCSP.KhaleGRH.khaleZF_body` → `HughesCSP.KhaleGRH.hGRH_zf` → `OAI.NumberTheory.GRH.generalized_riemann_hypothesis`; its one accepted proof imports `ABCarmichael.published_supply` (the route); its other imports `whole_range_count` and `p217c_upper_exponent` need no GRH proof (release closures 66 and 3) |
| `ABCarmichaelOmega.least_exact_omega` | item | Added 4 | Proved | grh-hypothesis | built | self-standing: GRH as hypothesis; release closure 70 theorems, no proof of GRH among them | - |
| `ABCarmichaelOmega.least_exact_omega_parity` | item | Added 5 | Proved | grh-hypothesis | built | self-standing: GRH as hypothesis; release closure 133 theorems, no proof of GRH among them | - |
| `ABCarmichaelOmega.least_exact_omega_log_loss` | item | Added 6 | Proved | grh-hypothesis | built | self-standing: GRH as hypothesis; release closure 67 theorems, no proof of GRH among them | - |
| `ABCarmichaelOmega.extremal_carmichael` | item | Added 7 | Proved | grh-hypothesis | built | self-standing: GRH as hypothesis; release closure 131 theorems, no proof of GRH among them | - |
| `ABCarmichaelOmega.p212b_gaussian` | helper | - | Proved | unconditional | built | self-standing: unconditional statement; release closure 1 theorem, no proof of GRH among them; used by 12 built items | - |
| `ABCarmichaelOmega.p212b_one_factor` | helper | - | Proved | unconditional | built | self-standing: unconditional statement; release closure 1 theorem, no proof of GRH among them; used by 12 built items | - |
| `ABCarmichaelOmega.p212c_average_good_tuple` | helper | - | Proved | unconditional | built | self-standing: unconditional statement; release closure 1 theorem, no proof of GRH among them; used by 12 built items | - |
| `ABCarmichaelOmega.p212c_weighted_selection` | helper | - | Proved | unconditional | built | self-standing: unconditional statement; release closure 2 theorems, no proof of GRH among them; used by 12 built items | - |
| `ABCarmichaelOmega.p212d_class_b` | helper | - | Proved | unconditional | built | self-standing: unconditional statement; release closure 1 theorem, no proof of GRH among them; used by 12 built items | - |
| `ABCarmichaelOmega.p212d_class_c` | helper | - | Proved | unconditional | built | self-standing: unconditional statement; release closure 1 theorem, no proof of GRH among them; used by 12 built items | - |
| `ABCarmichaelOmega.p212d_main_term` | helper | - | Proved | unconditional | built | self-standing: unconditional statement; release closure 3 theorems, no proof of GRH among them; used by 12 built items | - |
| `ABCarmichaelOmega.p212d_size_integral` | helper | - | Proved | unconditional | built | self-standing: unconditional statement; release closure 1 theorem, no proof of GRH among them; used by 12 built items | - |
| `ABCarmichaelOmega.p212d_size_orthogonality` | helper | - | Proved | unconditional | built | self-standing: unconditional statement; release closure 1 theorem, no proof of GRH among them; used by 12 built items | - |
| `ABCarmichaelOmega.p212e_arith` | helper | - | Proved | unconditional | built | self-standing: unconditional statement; release closure 7 theorems, no proof of GRH among them; used by 5 built items | - |
| `ABCarmichaelOmega.p212e_assemble` | helper | - | Proved | unconditional | built | self-standing: unconditional statement; release closure 4 theorems, no proof of GRH among them; used by 5 built items | - |
| `ABCarmichaelOmega.p212e_count` | helper | - | Proved | unconditional | built | self-standing: unconditional statement; release closure 1 theorem, no proof of GRH among them; used by 11 built items | - |
| `ABCarmichaelOmega.p212e_engine` | helper | - | Proved | grh-hypothesis | built | self-standing: GRH as hypothesis; release closure 47 theorems, no proof of GRH among them; used by 11 built items | - |
| `ABCarmichaelOmega.p212e_facts_a` | helper | - | Proved | unconditional | built | self-standing: unconditional statement; release closure 1 theorem, no proof of GRH among them; used by 10 built items | - |
| `ABCarmichaelOmega.p212e_facts_b` | helper | - | Proved | unconditional | built | self-standing: unconditional statement; release closure 1 theorem, no proof of GRH among them; used by 5 built items | - |
| `ABCarmichaelOmega.p212e_final` | helper | - | Proved | unconditional | built | self-standing: unconditional statement; release closure 1 theorem, no proof of GRH among them; used by 5 built items | - |
| `ABCarmichaelOmega.p212e_numk` | helper | - | Proved | unconditional | built | self-standing: unconditional statement; release closure 1 theorem, no proof of GRH among them; used by 10 built items | - |
| `ABCarmichaelOmega.p212e_numl` | helper | - | Proved | unconditional | built | self-standing: unconditional statement; release closure 1 theorem, no proof of GRH among them; used by 11 built items | - |
| `ABCarmichaelOmega.p212e_pairs` | helper | - | Proved | unconditional | built | self-standing: unconditional statement; release closure 1 theorem, no proof of GRH among them; used by 11 built items | - |
| `ABCarmichaelOmega.p212e_pool` | helper | - | Proved | unconditional | built | self-standing: unconditional statement; release closure 4 theorems, no proof of GRH among them; used by 11 built items | - |
| `ABCarmichaelOmega.p212e_sums` | helper | - | Proved | unconditional | built | self-standing: unconditional statement; release closure 5 theorems, no proof of GRH among them; used by 11 built items | - |
| `ABCarmichaelOmega.p217a_arith` | helper | - | Proved | unconditional | built | self-standing: unconditional statement; release closure 7 theorems, no proof of GRH among them; used by 5 built items | - |
| `ABCarmichaelOmega.p217a_assemble` | helper | - | Proved | unconditional | built | self-standing: unconditional statement; release closure 4 theorems, no proof of GRH among them; used by 5 built items | - |
| `ABCarmichaelOmega.p217a_facts_b` | helper | - | Proved | unconditional | built | self-standing: unconditional statement; release closure 1 theorem, no proof of GRH among them; used by 5 built items | - |
| `ABCarmichaelOmega.p217a_facts_c` | helper | - | Proved | unconditional | built | self-standing: unconditional statement; release closure 1 theorem, no proof of GRH among them; used by 5 built items | - |
| `ABCarmichaelOmega.p217a_final` | helper | - | Proved | unconditional | built | self-standing: unconditional statement; release closure 1 theorem, no proof of GRH among them; used by 5 built items | - |
| `ABCarmichaelOmega.p217b_exists` | helper | - | Proved | grh-hypothesis | built | self-standing: GRH as hypothesis; release closure 68 theorems, no proof of GRH among them; used by 2 built items | - |
| `ABCarmichaelOmega.p217b_lower` | helper | - | Proved | unconditional | built | self-standing: unconditional statement; release closure 1 theorem, no proof of GRH among them; used by 3 built items | - |
| `ABCarmichaelOmega.p217b_member` | helper | - | Proved | unconditional | built | self-standing: unconditional statement; release closure 1 theorem, no proof of GRH among them; used by 3 built items | - |
| `ABCarmichaelOmega.p217b_scale` | helper | - | Proved | unconditional | built | self-standing: unconditional statement; release closure 1 theorem, no proof of GRH among them; used by 2 built items | - |
| `ABCarmichaelOmega.p217c_omega_upper` | helper | - | Proved | unconditional | built | self-standing: unconditional statement; release closure 1 theorem, no proof of GRH among them; used by no built item | - |
| `ABCarmichaelOmega.p217c_upper_exponent` | helper | - | Proved | unconditional | built | self-standing: unconditional statement; release closure 3 theorems, no proof of GRH among them; used by no built item | - |
| `ABCarmichaelOmega.p217d_carmichael_family` | helper | - | Proved | grh-hypothesis | built | self-standing: GRH as hypothesis; release closure 128 theorems, no proof of GRH among them; used by 1 built item | - |
| `ABCarmichaelOmega.p217d_largest_prime_lower` | helper | - | Proved | unconditional | built | self-standing: unconditional statement; release closure 1 theorem, no proof of GRH among them; used by 1 built item | - |
| `ABCarmichaelOmega.p217d_omega_upper` | helper | - | Proved | unconditional | built | self-standing: unconditional statement; release closure 1 theorem, no proof of GRH among them; used by 1 built item | - |
| `ABCarmichaelOmega.p217e_arith` | helper | - | Proved | unconditional | built | self-standing: unconditional statement; release closure 7 theorems, no proof of GRH among them; used by 1 built item | - |
| `ABCarmichaelOmega.p217e_facts` | helper | - | Proved | unconditional | built | self-standing: unconditional statement; release closure 1 theorem, no proof of GRH among them; used by 1 built item | - |
| `ABCarmichaelOmega.p217e_far` | helper | - | Proved | grh-hypothesis | built | self-standing: GRH as hypothesis; release closure 61 theorems, no proof of GRH among them; used by 1 built item | - |
| `ABCarmichaelOmega.p217e_kbound` | helper | - | Proved | unconditional | built | self-standing: unconditional statement; release closure 1 theorem, no proof of GRH among them; used by 1 built item | - |
| `ABCarmichaelOmega.p217e_numk` | helper | - | Proved | unconditional | built | self-standing: unconditional statement; release closure 1 theorem, no proof of GRH among them; used by 1 built item | - |
| `ABCarmichaelOmega.p217e_scale` | helper | - | Proved | unconditional | built | self-standing: unconditional statement; release closure 1 theorem, no proof of GRH among them; used by 1 built item | - |
| `ABCarmichaelOmega.p217e_theta_ge` | helper | - | Proved | unconditional | built | self-standing: unconditional statement; release closure 1 theorem, no proof of GRH among them; used by 1 built item | - |

Counts: helpers built: 42; items built: 15; items not built: 5.
