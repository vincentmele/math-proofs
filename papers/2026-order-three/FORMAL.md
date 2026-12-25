# Formal counterparts of the paper's numbered statements

From Table 1 of the paper (`tex/manuscript.tex`), with the statement numbers of the built PDF. The Lean names are
in the namespace `HigherCarmichael` unless another prefix is shown. Every formal theorem listed is proved on the
Prove2Me platform (mission public since 2026-12-25, at the owner's release) and, for the mission's 20 theorems, also built here
outside the platform (`lean/CHECK-OUTPUT.txt`). "Auxiliary" marks helper theorems of the mission that are
statements of the paper.

| Statement of the paper | Lean name | Relation | Accepted proof as the platform returns it | Built module |
|---|---|---|---|---|
| Theorem 1.2(a) | `HigherCarmichael.rigid_count_every_order` | same | `prove2me/higher-carmichael/submitted/HigherCarmichael.rigid_count_every_order.lean` | `lean/MathProofs/HigherCarmichael/rigid_count_every_order.lean` |
| Theorem 1.2(b) | `HigherCarmichael.rigid_order_three_count` | same | `prove2me/higher-carmichael/submitted/HigherCarmichael.rigid_order_three_count.lean` | `lean/MathProofs/HigherCarmichael/rigid_order_three_count.lean` |
| Theorem 1.3 | `HigherCarmichael.frobenius_type_count` | same | `prove2me/higher-carmichael/submitted/HigherCarmichael.frobenius_type_count.lean` | `lean/MathProofs/HigherCarmichael/frobenius_type_count.lean` |
| Theorem 1.4 | `HigherCarmichael.agrawal_count_every_r` | same | `prove2me/higher-carmichael/submitted/HigherCarmichael.agrawal_count_every_r.lean` | `lean/MathProofs/HigherCarmichael/agrawal_count_every_r.lean` |
| Corollary 1.5 | `HigherCarmichael.agrawal_seven_count` | same | `prove2me/higher-carmichael/submitted/HigherCarmichael.agrawal_seven_count.lean` | `lean/MathProofs/HigherCarmichael/agrawal_seven_count.lean` |
| Theorem 1.6 | `HigherCarmichael.frobenius_type_seven_count` | same | `prove2me/higher-carmichael/submitted/HigherCarmichael.frobenius_type_seven_count.lean` | `lean/MathProofs/HigherCarmichael/frobenius_type_seven_count.lean` |
| Theorem 2.1 | `HigherCarmichael.howe_theorem_1` | same | `prove2me/higher-carmichael/submitted/HigherCarmichael.howe_theorem_1.lean` | `lean/MathProofs/HigherCarmichael/howe_theorem_1.lean` |
| Lemma 2.2 | `HigherCarmichael.howe_construction` | same | `prove2me/higher-carmichael/submitted/HigherCarmichael.howe_construction.lean` | `lean/MathProofs/HigherCarmichael/howe_construction.lean` |
| Proposition 2.3 | `HigherCarmichael.local_condition_order_three` | same | `prove2me/higher-carmichael/submitted/HigherCarmichael.local_condition_order_three.lean` | `lean/MathProofs/HigherCarmichael/local_condition_order_three.lean` |
| Lemma 2.4 | `HigherCarmichael.frobenius_type_properties` | same | `prove2me/higher-carmichael/submitted/HigherCarmichael.frobenius_type_properties.lean` | `lean/MathProofs/HigherCarmichael/frobenius_type_properties.lean` |
| Lemma 3.1 | `HigherCarmichael.frobenius_congruence` | same | `prove2me/higher-carmichael/submitted/HigherCarmichael.frobenius_congruence.lean` | `lean/MathProofs/HigherCarmichael/frobenius_congruence.lean` |
| Proposition 3.2 | `HigherCarmichael.counterexample_of_cubic_class` | same | `prove2me/higher-carmichael/submitted/HigherCarmichael.counterexample_of_cubic_class.lean` | `lean/MathProofs/HigherCarmichael/counterexample_of_cubic_class.lean` |
| Lemma 4.1 | `ABCarmichael.grh_prime_sum` | same; platform theorem | (a public theorem of an earlier mission: `prove2me/abcarmichael/submitted/`) | `lean/MathProofs/ABCarmichael/grh_prime_sum.lean` |
| Lemma 4.2 | `HigherCarmichael.prime_in_class` | same | `prove2me/higher-carmichael/submitted/HigherCarmichael.prime_in_class.lean` | `lean/MathProofs/HigherCarmichael/prime_in_class.lean` |
| Lemma 4.3 | `HigherCarmichael.character_gap` | same | `prove2me/higher-carmichael/submitted/HigherCarmichael.character_gap.lean` | `lean/MathProofs/HigherCarmichael/character_gap.lean` |
| Lemma 5.1 | — | not formalised as stated | — | — |
| Lemma 5.2 | `HigherCarmichael.p210n_fourier_step` | same; auxiliary | `prove2me/higher-carmichael/submitted/HigherCarmichael.p210n_fourier_step.lean` | vendored under `lean/vendor/` |
| Lemma 6.1 | `HigherCarmichael.p210c_few` | same; auxiliary | `prove2me/higher-carmichael/submitted/HigherCarmichael.p210c_few.lean` | vendored under `lean/vendor/` |
| Lemma 6.2 | `HigherCarmichael.p210c_lift` | same; auxiliary | `prove2me/higher-carmichael/submitted/HigherCarmichael.p210c_lift.lean` | vendored under `lean/vendor/` |
| Lemma 6.3 | `HigherCarmichael.p210c_colour` | same; auxiliary | `prove2me/higher-carmichael/submitted/HigherCarmichael.p210c_colour.lean` | vendored under `lean/vendor/` |
| Lemma 6.4 | `HigherCarmichael.p210c_crt` | same; auxiliary | `prove2me/higher-carmichael/submitted/HigherCarmichael.p210c_crt.lean` | vendored under `lean/vendor/` |
| Lemma 6.5 | `HigherCarmichael.compatible_subfamily_cubic` | same | `prove2me/higher-carmichael/submitted/HigherCarmichael.compatible_subfamily_cubic.lean` | `lean/MathProofs/HigherCarmichael/compatible_subfamily_cubic.lean` |
| Lemma 6.6 | `HigherCarmichael.compatible_subfamily_quartic` | same | `prove2me/higher-carmichael/submitted/HigherCarmichael.compatible_subfamily_quartic.lean` | `lean/MathProofs/HigherCarmichael/compatible_subfamily_quartic.lean` |
| Lemma 7.1 | `HigherCarmichael.p210n_interp` | same; auxiliary | `prove2me/higher-carmichael/submitted/HigherCarmichael.p210n_interp.lean` | vendored under `lean/vendor/` |
| Proposition 7.2 | `HigherCarmichael.p210n_root_count` | same; auxiliary | `prove2me/higher-carmichael/submitted/HigherCarmichael.p210n_root_count.lean` | vendored under `lean/vendor/` |
| Proposition 8.1 | `HigherCarmichael.howe_construction_grh` | same | `prove2me/higher-carmichael/submitted/HigherCarmichael.howe_construction_grh.lean` | `lean/MathProofs/HigherCarmichael/howe_construction_grh.lean` |
| Corollary 8.2 | `HigherCarmichael.howe_assumption_corollary` | same | `prove2me/higher-carmichael/submitted/HigherCarmichael.howe_assumption_corollary.lean` | `lean/MathProofs/HigherCarmichael/howe_assumption_corollary.lean` |
| Lemma 9.1 | `HigherCarmichael.davenport_bound` | same | `prove2me/higher-carmichael/submitted/HigherCarmichael.davenport_bound.lean` | `lean/MathProofs/HigherCarmichael/davenport_bound.lean` |
| Theorem 9.2 | `HigherCarmichael.davenport_form` | same | `prove2me/higher-carmichael/submitted/HigherCarmichael.davenport_form.lean` | `lean/MathProofs/HigherCarmichael/davenport_form.lean` |
