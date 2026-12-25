# Formal counterparts of the paper's numbered statements

From Table 2 of the paper (`tex/manuscript.tex`), with the statement numbers of the built PDF. Names are in the
namespace `WilliamsVariants` of the mission (public since 2026-12-25, at the owner's release), except those marked §, which are
public theorems of the namespace `ShuniaWilliams` of an earlier project on the Prove2Me platform ("cited").
"Auxiliary" marks helper theorems of the mission that are statements of the paper.

**State of the mission (2026-12-25, 02:18 UTC): all 20 of its theorems are proved on the platform, with 26
helper theorems, all proved** (private then; the mission and all its theorems are public since 04:42 UTC that day). The table below is the paper's Table 2, which was written at 18 of 20: the three
entries marked "not yet proved" there (the formal statement of the hypothesis (A23), Theorem 7.11 and Corollary
7.12) are now proved. The formal proof of (A23) follows the construction of the paper it is taken from with one
congruence changed, was written without reading that paper's own Lean, and rests, like the other count theorems,
on the platform's formal proofs of the generalised Riemann hypothesis and of estimates for smooth shifted primes,
which have not been refereed. The paper's own text now states this state (its Table 2 at 25 December 2026, 02:18 UTC), keeps Theorem 7.11 and Corollary 7.12 as implications from (A23), and credits the size-two trace test to Müller (A note on strong Dickson pseudoprimes, 1998, the remark after Corollary 2.4), in Lucas form; the characteristic-polynomial form and the formal proofs are this paper's. The staged export (`prove2me/williams-variants/`) is of the final state. Of the
mission's theorems, 22 are self-standing and built outside the platform (`lean/WILLIAMS-VARIANTS-BUILD.md`); an
independent review at 18 of 20 found every dependency closure proved and no defect in a proof.

| Statement of the paper | Lean name | Relation; status (24 December 2026, 20:44 UTC) | Published statement | Accepted proof as the platform returns it |
|---|---|---|---|---|
| Theorem 2.3 (m = 2) | `ShuniaWilliams.howe_criterion_order_two` § | same; cited, proved | (a public theorem of an earlier project) | (a public theorem of an earlier project) |
| Proposition 2.4 | `WilliamsVariants.williams_basic` | same; proved | `prove2me/williams-variants/statements/WilliamsVariants.williams_basic.lean` | `prove2me/williams-variants/submitted/WilliamsVariants.williams_basic.lean` |
| Lemma 2.5 | `WilliamsVariants.two_residues` | same; proved | `prove2me/williams-variants/statements/WilliamsVariants.two_residues.lean` | `prove2me/williams-variants/submitted/WilliamsVariants.two_residues.lean` |
| Proposition 2.6 | `WilliamsVariants.s_number_properties` | same; proved | `prove2me/williams-variants/statements/WilliamsVariants.s_number_properties.lean` | `prove2me/williams-variants/submitted/WilliamsVariants.s_number_properties.lean` |
| Proposition 2.7 | `WilliamsVariants.class_inclusions` | same; proved | `prove2me/williams-variants/statements/WilliamsVariants.class_inclusions.lean` | `prove2me/williams-variants/submitted/WilliamsVariants.class_inclusions.lean` |
| Proposition 2.8 | `WilliamsVariants.separating_examples` | same; proved | `prove2me/williams-variants/statements/WilliamsVariants.separating_examples.lean` | `prove2me/williams-variants/submitted/WilliamsVariants.separating_examples.lean` |
| Proposition 2.9 | `WilliamsVariants.sign_pattern_constraints` | same; proved | `prove2me/williams-variants/statements/WilliamsVariants.sign_pattern_constraints.lean` | `prove2me/williams-variants/submitted/WilliamsVariants.sign_pattern_constraints.lean` |
| Proposition 3.1 | `ShuniaWilliams.last_factor_of_two` § | all of it but k_p ∈ ℤ; cited, proved | (a public theorem of an earlier project) | (a public theorem of an earlier project) |
| Theorem 3.2 | `WilliamsVariants.type_patterns` | same; proved | `prove2me/williams-variants/statements/WilliamsVariants.type_patterns.lean` | `prove2me/williams-variants/submitted/WilliamsVariants.type_patterns.lean` |
| Theorem 3.3 | `WilliamsVariants.order_two_classification` | same; proved | `prove2me/williams-variants/statements/WilliamsVariants.order_two_classification.lean` | `prove2me/williams-variants/submitted/WilliamsVariants.order_two_classification.lean` |
| Theorem 4.1 | `WilliamsVariants.matrix_form_order_two` | same; proved | `prove2me/williams-variants/statements/WilliamsVariants.matrix_form_order_two.lean` | `prove2me/williams-variants/submitted/WilliamsVariants.matrix_form_order_two.lean` |
| Theorem 4.2 | `WilliamsVariants.trace_form_order_two` | same; proved | `prove2me/williams-variants/statements/WilliamsVariants.trace_form_order_two.lean` | `prove2me/williams-variants/submitted/WilliamsVariants.trace_form_order_two.lean` |
| Lemma 4.3 | `WilliamsVariants.p211m_local_nec` | same (note 1); auxiliary, proved | `prove2me/williams-variants/statements/WilliamsVariants.p211m_local_nec.lean` | `prove2me/williams-variants/submitted/WilliamsVariants.p211m_local_nec.lean` |
| Lemma 4.4 | `WilliamsVariants.p211m_local_frob` | same; auxiliary, proved | `prove2me/williams-variants/statements/WilliamsVariants.p211m_local_frob.lean` | `prove2me/williams-variants/submitted/WilliamsVariants.p211m_local_frob.lean` |
| Lemma 4.5 | `WilliamsVariants.p211m_trace_nec` | same; auxiliary, proved | `prove2me/williams-variants/statements/WilliamsVariants.p211m_trace_nec.lean` | `prove2me/williams-variants/submitted/WilliamsVariants.p211m_trace_nec.lean` |
| Lemma 4.6 | `WilliamsVariants.p211m_suff` | same; auxiliary, proved | `prove2me/williams-variants/statements/WilliamsVariants.p211m_suff.lean` | `prove2me/williams-variants/submitted/WilliamsVariants.p211m_suff.lean` |
| Theorem 5.1 | `WilliamsVariants.qtwo_iff_quadratic_orders` | same; proved | `prove2me/williams-variants/statements/WilliamsVariants.qtwo_iff_quadratic_orders.lean` | `prove2me/williams-variants/submitted/WilliamsVariants.qtwo_iff_quadratic_orders.lean` |
| Theorem 5.3 | `WilliamsVariants.frobenius_of_inert` | same; proved | `prove2me/williams-variants/statements/WilliamsVariants.frobenius_of_inert.lean` | `prove2me/williams-variants/submitted/WilliamsVariants.frobenius_of_inert.lean` |
| Corollaries 5.4, 6.4 | — | not formalised | — | — |
| Lemma 5.5 | `WilliamsVariants.frobenius_inert_instances` | same; proved | `prove2me/williams-variants/statements/WilliamsVariants.frobenius_inert_instances.lean` | `prove2me/williams-variants/submitted/WilliamsVariants.frobenius_inert_instances.lean` |
| Theorem 6.2 | `WilliamsVariants.carmichael_qtwo_count` | conclusion; proved | `prove2me/williams-variants/statements/WilliamsVariants.carmichael_qtwo_count.lean` | `prove2me/williams-variants/submitted/WilliamsVariants.carmichael_qtwo_count.lean` |
| Theorem 6.3 | `WilliamsVariants.frobenius_inert_count` | conclusion; proved | `prove2me/williams-variants/statements/WilliamsVariants.frobenius_inert_count.lean` | `prove2me/williams-variants/submitted/WilliamsVariants.frobenius_inert_count.lean` |
| Hypothesis (A11) | `ShuniaWilliams.assembly_inputs` § | same; cited, proved | (a public theorem of an earlier project) | (a public theorem of an earlier project) |
| Hypothesis (A23) | `WilliamsVariants.p211w_root_inputs` | same; auxiliary, **not yet proved** | `prove2me/williams-variants/statements/WilliamsVariants.p211w_root_inputs.lean` | `prove2me/williams-variants/submitted/WilliamsVariants.p211w_root_inputs.lean` (proved after the table was written) |
| Lemma 7.4 | `ShuniaWilliams.discard_lemma` § | same; cited, proved | (a public theorem of an earlier project) | (a public theorem of an earlier project) |
| Proposition 7.5 | — | inside the next two proofs (note 2) | — | — |
| Lemma 7.6 | — | inside the proofs of the counts | — | — |
| Theorem 7.7 | `WilliamsVariants.rigid_free_pool_assembly` | conclusion; proved | `prove2me/williams-variants/statements/WilliamsVariants.rigid_free_pool_assembly.lean` | `prove2me/williams-variants/submitted/WilliamsVariants.rigid_free_pool_assembly.lean` |
| Theorem 7.8 | `WilliamsVariants.rigid_order_two_count` | conclusion; proved | `prove2me/williams-variants/statements/WilliamsVariants.rigid_order_two_count.lean` | `prove2me/williams-variants/submitted/WilliamsVariants.rigid_order_two_count.lean` |
| Corollary 7.9 | `WilliamsVariants.rigid_consequences` | (a) same; (b), (c) conclusion; proved | `prove2me/williams-variants/statements/WilliamsVariants.rigid_consequences.lean` | `prove2me/williams-variants/submitted/WilliamsVariants.rigid_consequences.lean` |
| Lemma 7.10 | `WilliamsVariants.p211w_root_conclusion` | weaker (note 3); auxiliary, proved | `prove2me/williams-variants/statements/WilliamsVariants.p211w_root_conclusion.lean` | `prove2me/williams-variants/submitted/WilliamsVariants.p211w_root_conclusion.lean` |
| Theorem 7.11 | `WilliamsVariants.williams_root_class_23_count` | conclusion; **not yet proved** | `prove2me/williams-variants/statements/WilliamsVariants.williams_root_class_23_count.lean` | `prove2me/williams-variants/submitted/WilliamsVariants.williams_root_class_23_count.lean` |
| Corollary 7.12 | `WilliamsVariants.williams_not_order_two_count` | conclusion; **not yet proved** | `prove2me/williams-variants/statements/WilliamsVariants.williams_not_order_two_count.lean` | `prove2me/williams-variants/submitted/WilliamsVariants.williams_not_order_two_count.lean` |
| Lemma 7.13 | `WilliamsVariants.p211w_sign_class` | variant (note 4); auxiliary, proved | `prove2me/williams-variants/statements/WilliamsVariants.p211w_sign_class.lean` | `prove2me/williams-variants/submitted/WilliamsVariants.p211w_sign_class.lean` |

Notes (from the table's caption).

1. The formal statement asserts some i ≥ 0, not i ∈ {0, 1}.
2. The case b = 1 is the auxiliary theorems `p211r_discard`, `p211r_rows`, `p211r_shape` (proved); the case b = p₀ is the
   auxiliary theorem `p211w_root_assembly`, accepted as a reduction to `p211w_root_inputs`.
3. The formal conclusion asserts some prime factor ≡ 23 (mod 24) of type S with all others of type T, without naming it p₀.
4. See the paragraph on routes in the paper's section on formal verification.

The hypotheses (W1) and (W2) of the paper are the cited public theorems `ShuniaWilliams.infinitely_many_williams_numbers`
and `ShuniaWilliams.prescribed_class_count` (proved on the platform). The paper states its counts as implications
from (W1), (W2), (A11), (A23); the formal count theorems carry no such hypothesis because they import those public
theorems, which rest on formal proofs that have not been refereed.

A file under `submitted/` for a theorem that is "not yet proved" is a reduction that the platform accepted as a
sketch: it is a proof of the theorem from helper theorems that are still open, not a proof of the theorem.
