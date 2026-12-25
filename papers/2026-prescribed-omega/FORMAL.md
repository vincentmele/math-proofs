# Formal counterparts of the paper's statements

From Table 2 of the paper (`tex/manuscript.tex`), with the statement numbers of the built PDF. The Lean names are
in the namespace `ABCarmichaelOmega` unless another prefix is shown. **State on 2026-12-25, 04:58 UTC: the mission is
live on Prove2Me and reads Proved (public since 01:20 UTC that day, at the owner's release). 18 of its 20 theorems
are proved there, all five goals among them, with 42 helper theorems; the two results quoted from Alford, Grantham,
Hayman and Shallue are not proved.** Seven of the twenty (marked "added") were added as milestones on 2026-12-25 for
the statements of the paper's second version: proved privately with 21 helpers (28 of 28 submissions accepted), then
made public with their proofs and linked as milestones 14–20.

Three of the proved items rest on the platform's formal proof of GRH, which has not been refereed:
`count_rad` and `conj2b_in_range` (both through `ABCarmichael.published_supply`) and `larsen_wright_theorem_1`. The other
15 proved items (12 take GRH as a hypothesis, 3 do not need it) and all 42 helpers do not reach that proof and build
outside the platform with the three standard axioms (`lean/ABCARMICHAEL-OMEGA-BUILD.md`, 57 built theorems).

**The paper here is its second version** (37 pages: a mathematics review, a review of claims and credits and a
confirmation pass for the mathematics; a confirmation pass for the revised section on formal verification). Statement
numbers below are those of the second version.

| Statement of the paper | Lean name | Relation | Lean statement file | Accepted proof as the platform returns it |
|---|---|---|---|---|
| Theorem 1.4 | `ABCarmichaelOmega.scale_count_wide` | same (added) | `prove2me/abcarmichael-omega/statements/ABCarmichaelOmega.scale_count_wide.lean` | `prove2me/abcarmichael-omega/submitted/ABCarmichaelOmega.scale_count_wide.lean` |
| Theorem 1.4 | `ABCarmichaelOmega.scale_count` | the case η = α (the earlier form) | `prove2me/abcarmichael-omega/statements/ABCarmichaelOmega.scale_count.lean` | `prove2me/abcarmichael-omega/submitted/ABCarmichaelOmega.scale_count.lean` |
| Corollary 1.5 | `ABCarmichaelOmega.counting_proposition_exact` | same | `prove2me/abcarmichael-omega/statements/ABCarmichaelOmega.counting_proposition_exact.lean` | `prove2me/abcarmichael-omega/submitted/ABCarmichaelOmega.counting_proposition_exact.lean` |
| Theorem 1.6(i) | `ABCarmichaelOmega.count_of_supply` | same | `prove2me/abcarmichael-omega/statements/ABCarmichaelOmega.count_of_supply.lean` | `prove2me/abcarmichael-omega/submitted/ABCarmichaelOmega.count_of_supply.lean` |
| Theorem 1.6(ii) | `ABCarmichaelOmega.count_beta0` | same | `prove2me/abcarmichael-omega/statements/ABCarmichaelOmega.count_beta0.lean` | `prove2me/abcarmichael-omega/submitted/ABCarmichaelOmega.count_beta0.lean` |
| Theorem 1.6(iii) | `ABCarmichaelOmega.count_rad` | same§ | `prove2me/abcarmichael-omega/statements/ABCarmichaelOmega.count_rad.lean` | `prove2me/abcarmichael-omega/submitted/ABCarmichaelOmega.count_rad.lean` |
| Theorem 1.7 | `ABCarmichaelOmega.prescribed_factor` | same | `prove2me/abcarmichael-omega/statements/ABCarmichaelOmega.prescribed_factor.lean` | `prove2me/abcarmichael-omega/submitted/ABCarmichaelOmega.prescribed_factor.lean` |
| Theorem 1.8 | `ABCarmichaelOmega.whole_range_count` | same (added) | `prove2me/abcarmichael-omega/statements/ABCarmichaelOmega.whole_range_count.lean` | `prove2me/abcarmichael-omega/submitted/ABCarmichaelOmega.whole_range_count.lean` |
| Corollary 1.9 | `ABCarmichaelOmega.conj2b_in_range` | same§ (added) | `prove2me/abcarmichael-omega/statements/ABCarmichaelOmega.conj2b_in_range.lean` | `prove2me/abcarmichael-omega/submitted/ABCarmichaelOmega.conj2b_in_range.lean` |
| Corollary 1.11(a) | `ABCarmichaelOmega.least_exact_omega` | same (added) | `prove2me/abcarmichael-omega/statements/ABCarmichaelOmega.least_exact_omega.lean` | `prove2me/abcarmichael-omega/submitted/ABCarmichaelOmega.least_exact_omega.lean` |
| Corollary 1.11(a) | `ABCarmichaelOmega.least_exact_omega_parity` | a even or b odd (added) | `prove2me/abcarmichael-omega/statements/ABCarmichaelOmega.least_exact_omega_parity.lean` | `prove2me/abcarmichael-omega/submitted/ABCarmichaelOmega.least_exact_omega_parity.lean` |
| Corollary 1.11(b) | `ABCarmichaelOmega.least_exact_omega_log_loss` | the form of its proof‖ (added) | `prove2me/abcarmichael-omega/statements/ABCarmichaelOmega.least_exact_omega_log_loss.lean` | `prove2me/abcarmichael-omega/submitted/ABCarmichaelOmega.least_exact_omega_log_loss.lean` |
| Corollary 1.12 | `ABCarmichaelOmega.extremal_carmichael` | same (added) | `prove2me/abcarmichael-omega/statements/ABCarmichaelOmega.extremal_carmichael.lean` | `prove2me/abcarmichael-omega/submitted/ABCarmichaelOmega.extremal_carmichael.lean` |
| Lemma 2.2 | `ABCarmichael.few_exceptional` | same*; earlier† | (an earlier public theorem; not in this folder) | — |
| Lemma 2.3(a) | `ABCarmichael.published_supply` | same; earlier† | (an earlier public theorem; not in this folder) | — |
| Lemma 2.3(b) | `ABCarmichael.supply_corollary` | its part (a); earlier† | (an earlier public theorem; not in this folder) | — |
| Lemma 3.1(i) | `ABCarmichaelOmega.binomial_mode` | same | `prove2me/abcarmichael-omega/statements/ABCarmichaelOmega.binomial_mode.lean` | `prove2me/abcarmichael-omega/submitted/ABCarmichaelOmega.binomial_mode.lean` |
| Lemma 3.1(ii) | `mme_two_pow_le_succ_mul_central_choose` | same; earlier† | (an earlier public theorem; not in this folder) | — |
| Lemma 3.2 | `ABCarmichaelOmega.mean_of_product` | same | `prove2me/abcarmichael-omega/statements/ABCarmichaelOmega.mean_of_product.lean` | `prove2me/abcarmichael-omega/submitted/ABCarmichaelOmega.mean_of_product.lean` |
| Lemma 4.2 | `ABCarmichaelOmega.weighted_correction_primes` | same* | `prove2me/abcarmichael-omega/statements/ABCarmichaelOmega.weighted_correction_primes.lean` | `prove2me/abcarmichael-omega/submitted/ABCarmichaelOmega.weighted_correction_primes.lean` |
| Proposition 5.1 | `ABCarmichaelOmega.exact_size_fourier` | same | `prove2me/abcarmichael-omega/statements/ABCarmichaelOmega.exact_size_fourier.lean` | `prove2me/abcarmichael-omega/submitted/ABCarmichaelOmega.exact_size_fourier.lean` |
| [LW, Theorem 1] | `ABCarmichaelOmega.larsen_wright_theorem_1` | cited‡ | `prove2me/abcarmichael-omega/statements/ABCarmichaelOmega.larsen_wright_theorem_1.lean` | `prove2me/abcarmichael-omega/submitted/ABCarmichaelOmega.larsen_wright_theorem_1.lean` |
| [AGHS], every k≤19565220 | `ABCarmichaelOmega.aghs_every_k` | cited‡ | `prove2me/abcarmichael-omega/statements/ABCarmichaelOmega.aghs_every_k.lean` | not proved |
| [AGHS], 10333229505 factors | `ABCarmichaelOmega.aghs_10333229505_factors` | cited‡ | `prove2me/abcarmichael-omega/statements/ABCarmichaelOmega.aghs_10333229505_factors.lean` | not proved |

\* The absolute constants C₁, X₀ appear in the formal statement as "there are C₁ ≥ 1 and X₀ such that". † A theorem
proved on the platform in an earlier project. ‡ A statement of other authors, not used in the paper. § The formal
proof rests on the platform's formal proof of GRH. ‖ Part (b) in the form of its proof: with the supply
S⁺(1, a, |b|; α, C) of Definition 9.2 as a hypothesis, in place of Lemma 9.3.
