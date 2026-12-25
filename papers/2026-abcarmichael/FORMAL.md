# Formal verification of the statements of this paper

Prove2Me mission `30385f4b-8518-4280-974e-7415bbab8a7e`. Paths are relative to the repository root. "Self-standing" items (GRH as hypothesis, or unconditional) are built from `lean/` with their whole Prove2Me closure vendored; the others are listed with their accepted submission under `prove2me/` and rest on Prove2Me's verification only. The self-standing items and their vendored closure were also compiled outside Prove2Me with stock Lean; see the repository README for what is and is not built, and `lean/CHECK-OUTPUT.txt` for the axioms of each built item.

| Statement | Role | Lean name | Repository path | Group |
|---|---|---|---|---|
| Lemma 2.1 | milestone | [`ABCarmichael.forced_conditions`](https://prove2.me/theorems/7b48e8ae-706b-57a4-ad98-11c46becdac9) | `lean/MathProofs/ABCarmichael/forced_conditions.lean` | unconditional |
| Lemma 2.2 | milestone | [`ABCarmichael.factor_necessary`](https://prove2.me/theorems/38196c90-a743-5aeb-9e9a-8e1966192215) | `lean/MathProofs/ABCarmichael/factor_necessary.lean` | unconditional |
| Lemma 3.1 | milestone | [`ABCarmichael.grh_prime_sum`](https://prove2.me/theorems/1a54d1ee-c1f9-53ea-9031-a65697c5626f) | `lean/MathProofs/ABCarmichael/grh_prime_sum.lean` | GRH as hypothesis |
| Lemma 4.1 | milestone | [`ABCarmichael.few_exceptional`](https://prove2.me/theorems/c1dc6cd0-f78e-5cc0-8d56-1b276f89708f) | `lean/MathProofs/ABCarmichael/few_exceptional.lean` | GRH as hypothesis |
| Lemma 4.2 | milestone | [`ABCarmichael.correction_primes`](https://prove2.me/theorems/cf85a0b4-0bbc-5c64-a4f6-f79e13cea612) | `lean/MathProofs/ABCarmichael/correction_primes.lean` | GRH as hypothesis |
| Theorem 4.3 | milestone | [`ABCarmichael.equidistribution`](https://prove2.me/theorems/eb38e7d6-c58e-5b87-b2b1-736e3aa34730) | `lean/MathProofs/ABCarmichael/equidistribution.lean` | GRH as hypothesis |
| Proposition 5.1 | milestone | [`ABCarmichael.counting_proposition`](https://prove2.me/theorems/ed65fcc6-708e-5ae2-a553-23e299fe6a08) | `lean/MathProofs/ABCarmichael/counting_proposition.lean` | GRH as hypothesis |
| (6.1) (a theorem of another Prove2Me mission, cited here) | milestone | [`ACarmichael.baker_harman_theorem_1`](https://prove2.me/theorems/6bbb23f7-4a29-5f35-a505-2ad807870b55) | (Prove2Me only: an item of another, public mission; not copied here) | platform GRH proof in closure (Prove2Me only) |
| (6.2) | milestone | [`ABCarmichael.lichtman_theorem_1_1`](https://prove2.me/theorems/714ace9c-92c3-5bba-b4ad-d7f7695629d7) | `prove2me/abcarmichael/submitted/ABCarmichael.lichtman_theorem_1_1.lean` | platform GRH proof in closure (Prove2Me only) |
| Lemma 6.1 | milestone | [`ABCarmichael.published_supply`](https://prove2.me/theorems/05ef6319-5e20-583f-bf49-9137a3c20ca1) | `prove2me/abcarmichael/submitted/ABCarmichael.published_supply.lean` | platform GRH proof in closure (Prove2Me only) |
| (6.3) | milestone | [`ABCarmichael.bombieri_vinogradov`](https://prove2.me/theorems/32c69cbe-d8b2-53e2-a695-00a1308241f7) | `lean/MathProofs/ABCarmichael/bombieri_vinogradov.lean` | unconditional |
| (6.4) | milestone | [`ABCarmichael.brun_titchmarsh_mv`](https://prove2.me/theorems/8197add1-dd59-520d-8bc6-47720bf69a35) | `lean/MathProofs/ABCarmichael/brun_titchmarsh_mv.lean` | unconditional |
| Divisor bound | milestone | [`ABCarmichael.divisor_bound`](https://prove2.me/theorems/78a33fcd-7e8b-577a-8460-592a03fbc2be) | `lean/MathProofs/ABCarmichael/divisor_bound.lean` | unconditional |
| Lemma 6.3 | milestone | [`ABCarmichael.phi_reciprocal_mean`](https://prove2.me/theorems/844121e5-a794-5964-8fcc-6d46c8794569) | `lean/MathProofs/ABCarmichael/phi_reciprocal_mean.lean` | unconditional |
| Lemma 6.4 | milestone | [`ABCarmichael.h_weight_lemma`](https://prove2.me/theorems/6818b84a-23c6-536b-bbab-a1eb92f1c873) | `lean/MathProofs/ABCarmichael/h_weight_lemma.lean` | unconditional |
| Proposition 6.2 | milestone | [`ABCarmichael.supply_in_class`](https://prove2.me/theorems/fda544bf-1f94-5882-b806-eacd329cc49d) | `lean/MathProofs/ABCarmichael/supply_in_class.lean` | unconditional |
| Corollary 6.5 | milestone | [`ABCarmichael.supply_corollary`](https://prove2.me/theorems/57eada38-4cac-5230-a3ab-07430fbec1e9) | `lean/MathProofs/ABCarmichael/supply_corollary.lean` | unconditional |
| Theorem 1.3 (i)–(ii) | goal | [`ABCarmichael.classification`](https://prove2.me/theorems/a874f61f-34a9-57b0-8e07-b555d572779a) | `lean/MathProofs/ABCarmichael/classification.lean` | GRH as hypothesis |
| Theorem 1.3 (iii) | goal | [`ABCarmichael.count_rad`](https://prove2.me/theorems/c5a4686f-14dc-5dec-bf47-c5e723e8953a) | `prove2me/abcarmichael/submitted/ABCarmichael.count_rad.lean` | platform GRH proof in closure (Prove2Me only) |
| Theorem 1.6 | goal | [`ABCarmichael.count_of_supply`](https://prove2.me/theorems/6bcb867b-3ef4-5ed9-a1a8-d74d5ff10240) | `lean/MathProofs/ABCarmichael/count_of_supply.lean` | GRH as hypothesis |
| Theorem 1.7 | goal | [`ABCarmichael.prescribed_factor`](https://prove2.me/theorems/f6c2a76c-ad3d-5c25-97bb-01c4f1cce50b) | `lean/MathProofs/ABCarmichael/prescribed_factor.lean` | GRH as hypothesis |
| Theorem 1.9 | goal | [`ABCarmichael.rational_korselt`](https://prove2.me/theorems/4e171d62-dec4-5c92-92c2-a3e84cabf1c1) | `lean/MathProofs/ABCarmichael/rational_korselt.lean` | GRH as hypothesis |
| Corollary 1.4 | milestone | [`ABCarmichael.gen_carmichael`](https://prove2.me/theorems/87a4782f-5473-52be-a21d-0b1cf02cc47b) | `prove2me/abcarmichael/submitted/ABCarmichael.gen_carmichael.lean` | platform GRH proof in closure (Prove2Me only) |
| Corollary 1.8 | milestone | [`ABCarmichael.wright_question_4`](https://prove2.me/theorems/284b31c1-c8d8-5ea0-bfff-12c29b0ed794) | `lean/MathProofs/ABCarmichael/wright_question_4.lean` | GRH as hypothesis |
| Proposition 7.1 | milestone | [`ABCarmichael.prime_dividing_a`](https://prove2.me/theorems/48e22505-cb69-5139-95f6-0a6b34a9d2da) | `prove2me/abcarmichael/submitted/ABCarmichael.prime_dividing_a.lean` | platform GRH proof in closure (Prove2Me only) |
