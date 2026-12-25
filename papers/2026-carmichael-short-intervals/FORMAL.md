# Formal verification of the statements of this paper

Prove2Me mission `188e5290-fddd-4507-a0bb-7525e73d8c52`. Paths are relative to the repository root. "Self-standing" items (GRH as hypothesis, or unconditional) are built from `lean/` with their whole Prove2Me closure vendored; the others are listed with their accepted submission under `prove2me/` and rest on Prove2Me's verification only. The self-standing items and their vendored closure were also compiled outside Prove2Me with stock Lean; see the repository README for what is and is not built, and `lean/CHECK-OUTPUT.txt` for the axioms of each built item.

The rows below are Table 1 of the paper (Section 6, "Formal verification"), in its order, with its statement labels and its relations; references in brackets are to the paper's bibliography ([1] Alford, Granville and Pomerance; [9] Lichtman; [11] the first paper, `papers/2026-abcarmichael/`). The last column is the group computed here from the dependency closures; it agrees with the paper's status on every row. The thirteen auxiliary theorems of the mission are not listed (`prove2me/carmichael-short/manifest.json`).

| Statement | Lean name | Relation | Repository path | Group |
|---|---|---|---|---|
| Theorem 1.1 | [`CarmichaelShort.short_intervals`](https://prove2.me/theorems/f518d8b2-7c68-5361-b5de-5b7366035350) | same | `prove2me/carmichael-short/submitted/CarmichaelShort.short_intervals.lean` | platform GRH proof in closure (Prove2Me only) |
| Theorem 1.2 | [`CarmichaelShort.least_in_class`](https://prove2.me/theorems/6a8ea3ac-efbf-5dc4-a070-243c5af9bf9d) | same | `lean/MathProofs/CarmichaelShort/least_in_class.lean` | GRH as hypothesis |
| Corollary 1.3 | [`CarmichaelShort.least_in_class_lichtman`](https://prove2.me/theorems/c8128650-608e-5839-8fb9-3e47b82b1dbb) | same | `prove2me/carmichael-short/submitted/CarmichaelShort.least_in_class_lichtman.lean` | platform GRH proof in closure (Prove2Me only) |
| Corollary 1.4 | [`CarmichaelShort.least_in_class_every_theta`](https://prove2.me/theorems/8abdaa0c-7c6e-527b-9a89-a5003ea43edb) | same | `lean/MathProofs/CarmichaelShort/least_in_class_every_theta.lean` | GRH as hypothesis |
| Lemma 1.5 | [`CarmichaelShort.korselt_lemma`](https://prove2.me/theorems/978554e8-1656-5a76-9073-e81c89c11fee) | same | `lean/MathProofs/CarmichaelShort/korselt_lemma.lean` | unconditional |
| Korselt's criterion [1, p. 703] | [`CarmichaelShort.carmichael_iff_one_one`](https://prove2.me/theorems/0a7cd7d6-6492-5ff1-9ab1-f88644c34eed) | both directions ‡ | `lean/MathProofs/CarmichaelShort/carmichael_iff_one_one.lean` | unconditional |
| Lemma 1.6 | [`CarmichaelShort.supply_lichtman`](https://prove2.me/theorems/29d6fcbc-3215-5da6-ad2c-6ba2a4fa0f2a) | same | `prove2me/carmichael-short/submitted/CarmichaelShort.supply_lichtman.lean` | platform GRH proof in closure (Prove2Me only) |
| [9, Theorem 1.1] | [`ABCarmichael.lichtman_theorem_1_1`](https://prove2.me/theorems/714ace9c-92c3-5bba-b4ad-d7f7695629d7) | the case a > 0 | `prove2me/abcarmichael/submitted/ABCarmichael.lichtman_theorem_1_1.lean` | platform GRH proof in closure (Prove2Me only) |
| S(θ) ⇒ S(1, 1, 1; θ) | [`CarmichaelShort.supplyOne_to_supply`](https://prove2.me/theorems/be71ec75-f112-5dbb-9435-af9144b5da5a) | same | `lean/MathProofs/CarmichaelShort/supplyOne_to_supply.lean` | unconditional |
| Lemma 2.1 | [`CarmichaelShort.borel_caratheodory_deriv`](https://prove2.me/theorems/0d495850-780e-5600-9ab6-e80f38e48f56) | same | `lean/MathProofs/CarmichaelShort/borel_caratheodory_deriv.lean` | unconditional |
| Lemma 2.2 | [`CarmichaelShort.grh_prime_sum_twisted`](https://prove2.me/theorems/e52614f9-3836-508b-a10d-c1bec67c1645) | same | `lean/MathProofs/CarmichaelShort/grh_prime_sum_twisted.lean` | GRH as hypothesis |
| [11, Lemma 3.1] | [`ABCarmichael.grh_prime_sum`](https://prove2.me/theorems/1a54d1ee-c1f9-53ea-9031-a65697c5626f) | the case ∆ = 0 | `lean/MathProofs/ABCarmichael/grh_prime_sum.lean` | GRH as hypothesis |
| Lemma 3.1 | [`CarmichaelShort.few_exceptional_cells`](https://prove2.me/theorems/d3e65c7e-56c0-5a7f-b9ff-7dbe99434515) | same ∗ | `lean/MathProofs/CarmichaelShort/few_exceptional_cells.lean` | GRH as hypothesis |
| Lemma 3.2 | [`CarmichaelShort.correction_primes`](https://prove2.me/theorems/7039e4f0-59e5-5a88-bfaf-31381db9dcee) | same ∗ | `lean/MathProofs/CarmichaelShort/correction_primes.lean` | GRH as hypothesis |
| Lemma 4.1 | [`CarmichaelShort.weight_lemma`](https://prove2.me/theorems/abf7b45a-39ed-5c67-b73a-afb5c9530c8d) | stronger ∥ | `lean/MathProofs/CarmichaelShort/weight_lemma.lean` | unconditional |
| (4.1) | [`CarmichaelShort.brun_titchmarsh_interval`](https://prove2.me/theorems/a8f0ba10-63de-5ea9-bd7f-17d7310728fc) | same | (statement only: `prove2me/carmichael-short/statements/CarmichaelShort.brun_titchmarsh_interval.lean`) | Open, unused |
| Lemma 4.2 | [`CarmichaelShort.spread_lemma`](https://prove2.me/theorems/6eb28791-ef1e-58ed-82b4-db8b1701af12) | same | `lean/MathProofs/CarmichaelShort/spread_lemma.lean` | unconditional |
| Lemma 4.3 | [`CarmichaelShort.local_limit`](https://prove2.me/theorems/73c46099-e39f-5a85-a886-4b762783ee75) | stronger ∥ | `lean/MathProofs/CarmichaelShort/local_limit.lean` | unconditional |
| Lemma 5.1 | [`CarmichaelShort.exact_moment`](https://prove2.me/theorems/8d623fe5-b466-5e71-81e4-115b9c9a0169) | same | `lean/MathProofs/CarmichaelShort/exact_moment.lean` | unconditional |
| Proposition 5.2 | [`CarmichaelShort.tuples_prescribed_product`](https://prove2.me/theorems/1128b439-e92b-5add-8b17-ccb16299b1de) | same | `lean/MathProofs/CarmichaelShort/tuples_prescribed_product.lean` | unconditional |

Notes, from the caption of the paper's Table 1:

- "Same" means that the formal statement says what the statement of the paper says, with the conventions of Lean (natural numbers and integers; counts as cardinalities of sets; "for large x" and "for large m" written with an explicit threshold).
- ∗ The absolute constants C1, U0 and X0 of Sections 2 and 3.1 appear in the formal statement as "there are C1 ≥ 1, U0 ≥ 0 and X0 such that", in front of the statement.
- ‡ A number is a Carmichael number if and only if it is a (1, 1)-Carmichael number in the sense of [11].
- ∥ In Lemma 4.1 the formal statement also asserts that Φh is integrable; in Lemma 4.3, part (iii) is stated for every continuous even function with the two bounds of Lemma 4.1(b) in place of Φh.
- The four rows in the group "platform GRH proof in closure" are those the paper marks § (the formal proof rests on the platform's formal proof of GRH; not compiled outside the platform).
