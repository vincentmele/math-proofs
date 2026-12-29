# The mission on Carmichael numbers with many prime factors in the local build

Prove2Me mission `2ab9b785-f68c-4693-8ebb-33a16141967d` (private when read), namespace `GP2aLowerHalf`, of the paper
*Carmichael numbers with $(\log x)^{\nu}$ prime factors: lower bounds under the generalised Riemann hypothesis*. It has
36 theorem items (5 goals, 29 milestones and 2 milestones not in the paper) and 56 helper theorems, all Proved, and the
bundles `GP2aLowerHalf` and `GP2aLowerHalfV2`. They were read by GET on 2026-12-27.

**Built: 85 of 92** (32 items and 53 helpers), 26 of them with GRH as a hypothesis and the others unconditional. The
built items include four of the five goals: Theorems 1.4, 1.6 and 1.8 (`carmichael_lower_half`,
`carmichael_hierarchy`, `carmichael_below_half`) and Theorem 1.9 (`carmichael_upper_bound`).

**Not built: 7** (4 items and 3 helpers). In every choice of accepted proofs, their closure contains the platform's
proofs of GRH or RH, so by the author's rule they have the Prove2Me shortcut only.
- Goal 1, Theorem 1.3 `carmichael_grh_alone`, and Corollary 1.10(iii) `small_lambda_lower_grh`. Both assume GRH as a
  hypothesis. Their proofs use Lichtman's theorem as the platform proved it (`ABCarmichael.lichtman_theorem_1_1`, an
  item of the first paper that is already in its GRH group). That proof's closure holds the platform's RH
  (`mathlib_riemannHypothesis`) and its GRH proof, through `HughesCSP.HughesFinal.cramer`. The paper itself uses
  Lichtman's unconditional theorem.
- The two milestones "with GRH from the platform". They import `GRH.dirichlet_zero_free_bound`, a statement of GRH
  that the platform proves; `carmichael_grh_alone_platform_grh` also goes through the route above.
- The helpers `grh_alone_near_point`, `p244g_glue_grh` and `p244g_lichtman`.

- **How the groups were found.** `tools/export_closure.py` ran three times on the mission's roots:
  - `derivation_release_S.json`: pinned to tree B of the mission's closure check (`tools/inputs/treeB241.nodes.tsv`,
    whose 126 grounded nodes it reproduces with the same submissions), with the platform's proofs of GRH and ERH, the
    six RH- and GRH-type theorems and `TaoFivePrimes.mawia_reciprocal_sum_bound` forbidden;
  - `derivation_full_S.json`: every accepted proof allowed;
  - the classification of `tools/classify.py`.

  Three GRH-free helpers that tree B does not list are built as well: `p244g_ctrl_power`, `p244g_grhpass` and
  `p244g_par_grh`. Their users are among the 7.
- **Closure.** The 85 built theorems bring 85 new Prove2Me theorems and 2 new bundles, the mission's own, into the
  vendored closure, which now has 475 theorems and 72 bundles. Every outside theorem they use was vendored already,
  with the same accepted proof. Every earlier choice is unchanged (390 of 390), and every earlier file is
  byte-identical. No new item predates the licence cut-off: the flagged items are the same 69 as before.
- **Checks.**
  - `check_structure`: 1,023 modules, every import resolved, no cycle, no duplicate public name, every statement
    byte-identical, no `sorry`, `native_decide` or `axiom`, every file with its attribution header.
  - `check_release`: 294 of 294 items have no duplicate pair, and 245 of 245 submitted files are byte-identical.
- **Build.** Stock Lean v4.33.1, Mathlib `0df444a`, `lake build Check Statements`, 2026-12-27 18:45:37 to 18:56:55 UTC
  (11 min 18 s, 6 cores, `LEAN_NUM_THREADS=6`, `tools/heavy` with a 12 GB cap, scope peak 11.9 GB). It ran incrementally
  on the build of the 209 earlier items, which had started from an empty build directory: 259 modules compiled, 0
  errors. Each of the 85 built theorems depends on `propext`, `Classical.choice` and `Quot.sound` only
  (`CHECK-OUTPUT.txt`), the four goals among them. No vendored proof needed a change, and no name had to be renamed.
  `Statements/GP2aLowerHalf.lean` states the 36 items and the self-standing helpers whose statements need only Mathlib.

| Lean name | Kind | Label | Status on Prove2Me | Group | Built here | Reason | Stops at (shortest route to the platform's GRH or RH proofs) |
|---|---|---|---|---|---|---|---|
| `GP2aLowerHalf.carmichael_below_half` | item | Theorem 1.8 | Proved | grh-hypothesis | built | self-standing: GRH as hypothesis; release closure 71 theorems, no proof of GRH, ERH or RH among them | - |
| `GP2aLowerHalf.carmichael_grh_alone` | item | Theorem 1.3 | Proved | grh-proof | not built | no choice of accepted proofs avoids the platform's proofs of GRH and RH (full closure 3663 theorems): Prove2Me shortcut only, nothing vendored | `GP2aLowerHalf.grh_alone_near_point` → `GP2aLowerHalf.p244g_glue_grh` → `GP2aLowerHalf.p244g_lichtman` → `ABCarmichael.lichtman_theorem_1_1` → `HughesCSP.Paper.thm3_cramer` → `HughesCSP.HughesFinal.cramer` → `mathlib_riemannHypothesis` |
| `GP2aLowerHalf.carmichael_hierarchy` | item | Theorem 1.6 | Proved | grh-hypothesis | built | self-standing: GRH as hypothesis; release closure 81 theorems, no proof of GRH, ERH or RH among them | - |
| `GP2aLowerHalf.carmichael_lower_half` | item | Theorem 1.4 | Proved | grh-hypothesis | built | self-standing: GRH as hypothesis; release closure 62 theorems, no proof of GRH, ERH or RH among them | - |
| `GP2aLowerHalf.carmichael_upper_bound` | item | Theorem 1.9 | Proved | unconditional | built | self-standing: unconditional statement; release closure 6 theorems, no proof of GRH, ERH or RH among them | - |
| `GP2aLowerHalf.central_binomial_lower` | item | Lemma 2.3 | Proved | unconditional | built | self-standing: unconditional statement; release closure 1 theorem, no proof of GRH, ERH or RH among them | - |
| `GP2aLowerHalf.correction_primes_avoiding` | item | Lemma 2.7 | Proved | grh-hypothesis | built | self-standing: GRH as hypothesis; release closure 31 theorems, no proof of GRH, ERH or RH among them | - |
| `GP2aLowerHalf.powersmooth_count` | item | Lemma 2.9 | Proved | unconditional | built | self-standing: unconditional statement; release closure 7 theorems, no proof of GRH, ERH or RH among them | - |
| `GP2aLowerHalf.cauchy_bound_size` | item | Lemma 3.1 | Proved | unconditional | built | self-standing: unconditional statement; release closure 2 theorems, no proof of GRH, ERH or RH among them | - |
| `GP2aLowerHalf.exact_size_fourier_cauchy` | item | Proposition 4.1 | Proved | unconditional | built | self-standing: unconditional statement; release closure 8 theorems, no proof of GRH, ERH or RH among them | - |
| `GP2aLowerHalf.lcmUpTo_facts` | item | Lemma 5.1 | Proved | unconditional | built | self-standing: unconditional statement; release closure 1 theorem, no proof of GRH, ERH or RH among them | - |
| `GP2aLowerHalf.hypothesisU_VS` | item | Proposition 5.2 | Proved | unconditional | built | self-standing: unconditional statement; release closure 2 theorems, no proof of GRH, ERH or RH among them | - |
| `GP2aLowerHalf.hypothesisU_VS_all` | item | Proposition 5.3 | Proved | unconditional | built | self-standing: unconditional statement; release closure 4 theorems, no proof of GRH, ERH or RH among them | - |
| `GP2aLowerHalf.divisors_in_interval` | item | Lemma 5.4 | Proved | unconditional | built | self-standing: unconditional statement; release closure 5 theorems, no proof of GRH, ERH or RH among them | - |
| `GP2aLowerHalf.grh_primes_one_mod` | item | Lemma 5.5 | Proved | grh-hypothesis | built | self-standing: GRH as hypothesis; release closure 24 theorems, no proof of GRH, ERH or RH among them | - |
| `GP2aLowerHalf.montgomery_APstar` | item | Lemma 5.6 | Proved | unconditional | built | self-standing: unconditional statement; release closure 8 theorems, no proof of GRH, ERH or RH among them | - |
| `GP2aLowerHalf.one_multiplier` | item | Lemma 5.7 | Proved | unconditional | built | self-standing: unconditional statement; release closure 1 theorem, no proof of GRH, ERH or RH among them | - |
| `GP2aLowerHalf.large_scales_admissible` | item | Lemma 6.3 | Proved | unconditional | built | self-standing: unconditional statement; release closure 2 theorems, no proof of GRH, ERH or RH among them | - |
| `GP2aLowerHalf.admissible_consequences` | item | Lemma 6.4 | Proved | unconditional | built | self-standing: unconditional statement; release closure 2 theorems, no proof of GRH, ERH or RH among them | - |
| `GP2aLowerHalf.core_count` | item | Theorem 6.5 | Proved | grh-hypothesis | built | self-standing: GRH as hypothesis; release closure 57 theorems, no proof of GRH, ERH or RH among them | - |
| `GP2aLowerHalf.count_at_one_scale` | item | Theorem 1.12 | Proved | grh-hypothesis | built | self-standing: GRH as hypothesis; release closure 59 theorems, no proof of GRH, ERH or RH among them | - |
| `GP2aLowerHalf.carmichael_one_supply` | item | Theorem 1.11 | Proved | grh-hypothesis | built | self-standing: GRH as hypothesis; release closure 60 theorems, no proof of GRH, ERH or RH among them | - |
| `GP2aLowerHalf.conj2a_lower_half` | item | Corollary 1.5 | Proved | grh-hypothesis | built | self-standing: GRH as hypothesis; release closure 63 theorems, no proof of GRH, ERH or RH among them | - |
| `GP2aLowerHalf.controllers_prescribed_class` | item | Proposition 8.1 | Proved | grh-hypothesis | built | self-standing: GRH as hypothesis; release closure 54 theorems, no proof of GRH, ERH or RH among them | - |
| `GP2aLowerHalf.two_scales_count` | item | Proposition 8.2 | Proved | grh-hypothesis | built | self-standing: GRH as hypothesis; release closure 56 theorems, no proof of GRH, ERH or RH among them | - |
| `GP2aLowerHalf.compactness_uniform` | item | Lemma 8.3 | Proved | unconditional | built | self-standing: unconditional statement; release closure 2 theorems, no proof of GRH, ERH or RH among them | - |
| `GP2aLowerHalf.one_scale_level` | item | Lemma 8.4 | Proved | grh-hypothesis | built | self-standing: GRH as hypothesis; release closure 66 theorems, no proof of GRH, ERH or RH among them | - |
| `GP2aLowerHalf.carmichael_montgomery` | item | Corollary 1.7 | Proved | grh-hypothesis | built | self-standing: GRH as hypothesis; release closure 85 theorems, no proof of GRH, ERH or RH among them | - |
| `GP2aLowerHalf.rankin_lambda_sum` | item | Lemma 9.1 | Proved | unconditional | built | self-standing: unconditional statement; release closure 2 theorems, no proof of GRH, ERH or RH among them | - |
| `GP2aLowerHalf.small_lambda_upper` | item | Corollary 1.10 | Proved | unconditional | built | self-standing: unconditional statement; release closure 3 theorems, no proof of GRH, ERH or RH among them | - |
| `GP2aLowerHalf.small_lambda_lower_U` | item | Corollary 1.10 | Proved | grh-hypothesis | built | self-standing: GRH as hypothesis; release closure 62 theorems, no proof of GRH, ERH or RH among them | - |
| `GP2aLowerHalf.small_lambda_lower_grh` | item | Corollary 1.10 | Proved | grh-proof | not built | no choice of accepted proofs avoids the platform's proofs of GRH and RH (full closure 3662 theorems): Prove2Me shortcut only, nothing vendored | `GP2aLowerHalf.grh_alone_near_point` → `GP2aLowerHalf.p244g_glue_grh` → `GP2aLowerHalf.p244g_lichtman` → `ABCarmichael.lichtman_theorem_1_1` → `HughesCSP.Paper.thm3_cramer` → `HughesCSP.HughesFinal.cramer` → `mathlib_riemannHypothesis` |
| `GP2aLowerHalf.divisors_of_modulus` | item | Proposition 10.1 | Proved | unconditional | built | self-standing: unconditional statement; release closure 1 theorem, no proof of GRH, ERH or RH among them | - |
| `GP2aLowerHalf.supply_korselt_modulus` | item | Proposition 10.2 | Proved | unconditional | built | self-standing: unconditional statement; release closure 2 theorems, no proof of GRH, ERH or RH among them | - |
| `GP2aLowerHalf.carmichael_lower_half_platform_grh` | item | Theorem 1.4 with GRH from the platform | Proved | grh-proof | not built | no choice of accepted proofs avoids the platform's proofs of GRH and RH (full closure 575 theorems): Prove2Me shortcut only, nothing vendored | `GRH.dirichlet_zero_free_bound` |
| `GP2aLowerHalf.carmichael_grh_alone_platform_grh` | item | Theorem 1.3 with GRH from the platform | Proved | grh-proof | not built | no choice of accepted proofs avoids the platform's proofs of GRH and RH (full closure 3664 theorems): Prove2Me shortcut only, nothing vendored | `GRH.dirichlet_zero_free_bound` |
| `GP2aLowerHalf.below_half_near_point` | helper | step near a point of Thm 1.8 | Proved | grh-hypothesis | built | self-standing: GRH as hypothesis; release closure 68 theorems, no proof of GRH, ERH or RH among them; used by 1 built item | - |
| `GP2aLowerHalf.compactness_uniform_general` | helper | general Lemma 8.3 | Proved | unconditional | built | self-standing: unconditional statement; release closure 1 theorem, no proof of GRH, ERH or RH among them; used by 5 built items | - |
| `GP2aLowerHalf.grh_alone_near_point` | helper | step near a point of Thm 1.3 | Proved | grh-proof | not built | no choice of accepted proofs avoids the platform's proofs of GRH and RH (full closure 3660 theorems): Prove2Me shortcut only, nothing vendored | `GP2aLowerHalf.p244g_glue_grh` → `GP2aLowerHalf.p244g_lichtman` → `ABCarmichael.lichtman_theorem_1_1` → `HughesCSP.Paper.thm3_cramer` → `HughesCSP.HughesFinal.cramer` → `mathlib_riemannHypothesis` |
| `GP2aLowerHalf.hierarchy_one_scale_near_point` | helper | one-scale step of Thm 1.6 | Proved | grh-hypothesis | built | self-standing: GRH as hypothesis; release closure 67 theorems, no proof of GRH, ERH or RH among them; used by 2 built items | - |
| `GP2aLowerHalf.hierarchy_two_scales_near_point` | helper | two-scale step of Thm 1.6 | Proved | grh-hypothesis | built | self-standing: GRH as hypothesis; release closure 71 theorems, no proof of GRH, ERH or RH among them; used by 2 built items | - |
| `GP2aLowerHalf.p244a_coeff_integral` | helper | - | Proved | unconditional | built | self-standing: unconditional statement; release closure 1 theorem, no proof of GRH, ERH or RH among them; used by 14 built items | - |
| `GP2aLowerHalf.p244d_cheb` | helper | - | Proved | unconditional | built | self-standing: unconditional statement; release closure 1 theorem, no proof of GRH, ERH or RH among them; used by 13 built items | - |
| `GP2aLowerHalf.p244d_combin` | helper | - | Proved | unconditional | built | self-standing: unconditional statement; release closure 1 theorem, no proof of GRH, ERH or RH among them; used by 6 built items | - |
| `GP2aLowerHalf.p244d_engine` | helper | - | Proved | grh-hypothesis | built | self-standing: GRH as hypothesis; release closure 47 theorems, no proof of GRH, ERH or RH among them; used by 6 built items | - |
| `GP2aLowerHalf.p244d_numf` | helper | - | Proved | unconditional | built | self-standing: unconditional statement; release closure 1 theorem, no proof of GRH, ERH or RH among them; used by 6 built items | - |
| `GP2aLowerHalf.p244d_numk` | helper | - | Proved | unconditional | built | self-standing: unconditional statement; release closure 1 theorem, no proof of GRH, ERH or RH among them; used by 6 built items | - |
| `GP2aLowerHalf.p244d_numt` | helper | - | Proved | unconditional | built | self-standing: unconditional statement; release closure 1 theorem, no proof of GRH, ERH or RH among them; used by 12 built items | - |
| `GP2aLowerHalf.p244d_sums` | helper | - | Proved | unconditional | built | self-standing: unconditional statement; release closure 5 theorems, no proof of GRH, ERH or RH among them; used by 12 built items | - |
| `GP2aLowerHalf.p244e_divbound` | helper | - | Proved | unconditional | built | self-standing: unconditional statement; release closure 1 theorem, no proof of GRH, ERH or RH among them; used by 2 built items | - |
| `GP2aLowerHalf.p244e_psi_lower` | helper | - | Proved | unconditional | built | self-standing: unconditional statement; release closure 1 theorem, no proof of GRH, ERH or RH among them; used by 2 built items | - |
| `GP2aLowerHalf.p244e_psmooth_lower` | helper | - | Proved | unconditional | built | self-standing: unconditional statement; release closure 1 theorem, no proof of GRH, ERH or RH among them; used by 5 built items | - |
| `GP2aLowerHalf.p244e_psmooth_upper` | helper | - | Proved | unconditional | built | self-standing: unconditional statement; release closure 2 theorems, no proof of GRH, ERH or RH among them; used by 7 built items | - |
| `GP2aLowerHalf.p244f_c4` | helper | - | Proved | unconditional | built | self-standing: unconditional statement; release closure 1 theorem, no proof of GRH, ERH or RH among them; used by 6 built items | - |
| `GP2aLowerHalf.p244f_comb` | helper | - | Proved | unconditional | built | self-standing: unconditional statement; release closure 1 theorem, no proof of GRH, ERH or RH among them; used by 4 built items | - |
| `GP2aLowerHalf.p244f_combin` | helper | - | Proved | unconditional | built | self-standing: unconditional statement; release closure 1 theorem, no proof of GRH, ERH or RH among them; used by 6 built items | - |
| `GP2aLowerHalf.p244f_ctrl_ev` | helper | - | Proved | unconditional | built | self-standing: unconditional statement; release closure 1 theorem, no proof of GRH, ERH or RH among them; used by 3 built items | - |
| `GP2aLowerHalf.p244f_engine` | helper | - | Proved | grh-hypothesis | built | self-standing: GRH as hypothesis; release closure 46 theorems, no proof of GRH, ERH or RH among them; used by 6 built items | - |
| `GP2aLowerHalf.p244f_kappa` | helper | - | Proved | unconditional | built | self-standing: unconditional statement; release closure 1 theorem, no proof of GRH, ERH or RH among them; used by 6 built items | - |
| `GP2aLowerHalf.p244f_numf2` | helper | - | Proved | unconditional | built | self-standing: unconditional statement; release closure 1 theorem, no proof of GRH, ERH or RH among them; used by 3 built items | - |
| `GP2aLowerHalf.p244f_numk` | helper | - | Proved | unconditional | built | self-standing: unconditional statement; release closure 1 theorem, no proof of GRH, ERH or RH among them; used by 6 built items | - |
| `GP2aLowerHalf.p244f_omega` | helper | - | Proved | unconditional | built | self-standing: unconditional statement; release closure 1 theorem, no proof of GRH, ERH or RH among them; used by 6 built items | - |
| `GP2aLowerHalf.p244f_scale_count` | helper | - | Proved | grh-hypothesis | built | self-standing: GRH as hypothesis; release closure 65 theorems, no proof of GRH, ERH or RH among them; used by 3 built items | - |
| `GP2aLowerHalf.p244f_select_avoid` | helper | - | Proved | unconditional | built | self-standing: unconditional statement; release closure 1 theorem, no proof of GRH, ERH or RH among them; used by 7 built items | - |
| `GP2aLowerHalf.p244f_supply` | helper | - | Proved | unconditional | built | self-standing: unconditional statement; release closure 7 theorems, no proof of GRH, ERH or RH among them; used by 3 built items | - |
| `GP2aLowerHalf.p244g_agp` | helper | - | Proved | unconditional | built | self-standing: unconditional statement; release closure 7 theorems, no proof of GRH, ERH or RH among them; used by 2 built items | - |
| `GP2aLowerHalf.p244g_asym` | helper | - | Proved | unconditional | built | self-standing: unconditional statement; release closure 1 theorem, no proof of GRH, ERH or RH among them; used by 3 built items | - |
| `GP2aLowerHalf.p244g_count` | helper | - | Proved | grh-hypothesis | built | self-standing: GRH as hypothesis; release closure 57 theorems, no proof of GRH, ERH or RH among them; used by 3 built items | - |
| `GP2aLowerHalf.p244g_ctrl_polylog` | helper | - | Proved | unconditional | built | self-standing: unconditional statement; release closure 3 theorems, no proof of GRH, ERH or RH among them; used by 3 built items | - |
| `GP2aLowerHalf.p244g_ctrl_power` | helper | - | Proved | unconditional | built | self-standing: unconditional statement; release closure 3 theorems, no proof of GRH, ERH or RH among them; used by no built item | - |
| `GP2aLowerHalf.p244g_ctrlhyp` | helper | - | Proved | unconditional | built | self-standing: unconditional statement; release closure 1 theorem, no proof of GRH, ERH or RH among them; used by 3 built items | - |
| `GP2aLowerHalf.p244g_final` | helper | - | Proved | unconditional | built | self-standing: unconditional statement; release closure 2 theorems, no proof of GRH, ERH or RH among them; used by 3 built items | - |
| `GP2aLowerHalf.p244g_glue_grh` | helper | - | Proved | grh-proof | not built | no choice of accepted proofs avoids the platform's proofs of GRH and RH (full closure 3658 theorems): Prove2Me shortcut only, nothing vendored | `GP2aLowerHalf.p244g_lichtman` → `ABCarmichael.lichtman_theorem_1_1` → `HughesCSP.Paper.thm3_cramer` → `HughesCSP.HughesFinal.cramer` → `mathlib_riemannHypothesis` |
| `GP2aLowerHalf.p244g_glue_poly` | helper | - | Proved | grh-hypothesis | built | self-standing: GRH as hypothesis; release closure 62 theorems, no proof of GRH, ERH or RH among them; used by 3 built items | - |
| `GP2aLowerHalf.p244g_grhpass` | helper | - | Proved | grh-hypothesis | built | self-standing: GRH as hypothesis; release closure 32 theorems, no proof of GRH, ERH or RH among them; used by no built item | - |
| `GP2aLowerHalf.p244g_lichtman` | helper | - | Proved | grh-proof | not built | no choice of accepted proofs avoids the platform's proofs of GRH and RH (full closure 3606 theorems): Prove2Me shortcut only, nothing vendored | `ABCarmichael.lichtman_theorem_1_1` → `HughesCSP.Paper.thm3_cramer` → `HughesCSP.HughesFinal.cramer` → `mathlib_riemannHypothesis` |
| `GP2aLowerHalf.p244g_par_below` | helper | - | Proved | unconditional | built | self-standing: unconditional statement; release closure 1 theorem, no proof of GRH, ERH or RH among them; used by 1 built item | - |
| `GP2aLowerHalf.p244g_par_grh` | helper | - | Proved | unconditional | built | self-standing: unconditional statement; release closure 1 theorem, no proof of GRH, ERH or RH among them; used by no built item | - |
| `GP2aLowerHalf.p244g_par_hier` | helper | - | Proved | unconditional | built | self-standing: unconditional statement; release closure 1 theorem, no proof of GRH, ERH or RH among them; used by 2 built items | - |
| `GP2aLowerHalf.p244h_core_count_flat` | helper | - | Proved | grh-hypothesis | built | self-standing: GRH as hypothesis; release closure 56 theorems, no proof of GRH, ERH or RH among them; used by 1 built item | - |
| `GP2aLowerHalf.p244h_flat_one_scale` | helper | - | Proved | grh-hypothesis | built | self-standing: GRH as hypothesis; release closure 58 theorems, no proof of GRH, ERH or RH among them; used by 1 built item | - |
| `GP2aLowerHalf.p244h_flat_u_near_point` | helper | - | Proved | grh-hypothesis | built | self-standing: GRH as hypothesis; release closure 60 theorems, no proof of GRH, ERH or RH among them; used by 1 built item | - |
| `GP2aLowerHalf.p244i_divisor_sum` | helper | - | Proved | unconditional | built | self-standing: unconditional statement; release closure 1 theorem, no proof of GRH, ERH or RH among them; used by 3 built items | - |
| `GP2aLowerHalf.p244i_large_prime` | helper | - | Proved | unconditional | built | self-standing: unconditional statement; release closure 1 theorem, no proof of GRH, ERH or RH among them; used by 1 built item | - |
| `GP2aLowerHalf.p244i_mid_range` | helper | - | Proved | unconditional | built | self-standing: unconditional statement; release closure 1 theorem, no proof of GRH, ERH or RH among them; used by 1 built item | - |
| `GP2aLowerHalf.p244j_lower_induction` | helper | - | Proved | unconditional | built | self-standing: unconditional statement; release closure 3 theorems, no proof of GRH, ERH or RH among them; used by 1 built item | - |
| `GP2aLowerHalf.p244j_powersmooth_recursion` | helper | - | Proved | unconditional | built | self-standing: unconditional statement; release closure 1 theorem, no proof of GRH, ERH or RH among them; used by 1 built item | - |
| `GP2aLowerHalf.p244j_smooth_recursion` | helper | - | Proved | unconditional | built | self-standing: unconditional statement; release closure 1 theorem, no proof of GRH, ERH or RH among them; used by 1 built item | - |
| `GP2aLowerHalf.p244j_theta_lower` | helper | - | Proved | unconditional | built | self-standing: unconditional statement; release closure 1 theorem, no proof of GRH, ERH or RH among them; used by 1 built item | - |
| `GP2aLowerHalf.p244j_theta_upper` | helper | - | Proved | unconditional | built | self-standing: unconditional statement; release closure 1 theorem, no proof of GRH, ERH or RH among them; used by 1 built item | - |
| `GP2aLowerHalf.p244j_upper_induction` | helper | - | Proved | unconditional | built | self-standing: unconditional statement; release closure 3 theorems, no proof of GRH, ERH or RH among them; used by 1 built item | - |
| `GP2aLowerHalf.upper_bound_three_classes` | helper | display | Proved | unconditional | built | self-standing: unconditional statement; release closure 5 theorems, no proof of GRH, ERH or RH among them; used by 1 built item | - |

Counts: helpers built: 53; helpers not built: 3; items built: 32; items not built: 4.
