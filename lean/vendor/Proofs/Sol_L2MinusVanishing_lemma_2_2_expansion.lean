/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `L2MinusVanishing.lemma_2_2_expansion`, Prove2Me theorem 63b2622a-805f-52e9-8eea-558733a0f593
  https://prove2.me/theorems/63b2622a-805f-52e9-8eea-558733a0f593
Submission 500fad14-abfe-4ce6-a406-2f26a62090b3 by vincentmele,
  submitted 2026-12-27 02:23 UTC, accepted 2026-12-27 02:25 UTC.
Statement by vincentmele, published 2026-12-26 20:09 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 02:25 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_L2MinusVanishing_lemma_2_2_expansion`;
  2 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import Theorems.Thm_L2MinusVanishing_thm_2_1_product_formula
import Theorems.Thm_L2MinusVanishing_p245b_uv_basic

open L2MinusVanishing

namespace P245BExp

private lemma alg (O : Finset ℕ) (u v : ℕ → ℤ) :
    ∏ p ∈ O, (u p + v p) - ∏ p ∈ O, (u p - v p) =
      2 * ∑ S ∈ O.powerset.filter (fun S => Odd S.card), (∏ p ∈ S, v p) * ∏ p ∈ O \ S, u p := by
  have h1 : ∏ p ∈ O, (u p + v p) =
      ∑ t ∈ O.powerset, (∏ p ∈ t, v p) * ∏ p ∈ O \ t, u p :=
    calc ∏ p ∈ O, (u p + v p) = ∏ p ∈ O, (v p + u p) :=
          Finset.prod_congr rfl (fun p _ => add_comm _ _)
      _ = _ := Finset.prod_add v u O
  have h2 : ∏ p ∈ O, (u p - v p) =
      ∑ t ∈ O.powerset, (-1 : ℤ) ^ t.card * ((∏ p ∈ t, v p) * ∏ p ∈ O \ t, u p) :=
    calc ∏ p ∈ O, (u p - v p) = ∏ p ∈ O, (-v p + u p) :=
          Finset.prod_congr rfl (fun p _ => by ring)
      _ = ∑ t ∈ O.powerset, (∏ p ∈ t, -v p) * ∏ p ∈ O \ t, u p := Finset.prod_add (fun p => -v p) u O
      _ = _ := Finset.sum_congr rfl (fun t _ => by rw [Finset.prod_neg, mul_assoc])
  rw [h1, h2, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  by_cases h : Odd t.card
  · simp [h, h.neg_one_pow]; ring
  · have he : Even t.card := Nat.not_odd_iff_even.mp h
    simp [h, he.neg_one_pow]

private lemma split (n : ℕ) (f : ℕ → ℤ) :
    ∏ p ∈ n.primeFactors, f p = (∏ p ∈ Epart n, f p) * ∏ p ∈ Opart n, f p := by
  classical
  rw [← Finset.prod_filter_mul_prod_filter_not n.primeFactors (fun p => Even (n.factorization p))]
  congr 1
  refine Finset.prod_congr ?_ (fun _ _ => rfl)
  ext p
  simp [Opart, Nat.not_even_iff_odd]

end P245BExp

theorem _root_.P2MRelease.sol_L2MinusVanishing_lemma_2_2_expansion (n : ℕ) (hn : IsOddComposite n) :
    (L2minus n : ℤ) =
        (∏ p ∈ Epart n, (uP n p + vP n p)) *
          ∑ S ∈ (Opart n).powerset.filter (fun S => Odd S.card),
            (∏ p ∈ S, vP n p) * ∏ p ∈ Opart n \ S, uP n p ∧
      ∀ p ∈ n.primeFactors,
        2 * uP n p = (AP n p : ℤ) - aP n p ∧ 2 * vP n p = (GP n p : ℤ) - aP n p ∧
          0 ≤ uP n p ∧ 0 ≤ vP n p := by
  refine ⟨?_, fun p hp => p245b_uv_basic n p hn (Nat.prime_of_mem_primeFactors hp)
    (Nat.dvd_of_mem_primeFactors hp)⟩
  have h21 := thm_2_1_product_formula n hn
  have hs := P245BExp.split n (fun p => uP n p + vP n p)
  have ha := P245BExp.alg (Opart n) (uP n) (vP n)
  set X : ℤ := ∏ p ∈ Epart n, (uP n p + vP n p) with hX
  set Y : ℤ := ∏ p ∈ Opart n, (uP n p + vP n p) with hY
  set Z : ℤ := ∏ p ∈ Opart n, (uP n p - vP n p) with hZ
  set W : ℤ := ∑ S ∈ (Opart n).powerset.filter (fun S => Odd S.card),
            (∏ p ∈ S, vP n p) * ∏ p ∈ Opart n \ S, uP n p with hW
  have hq : (L2minus n : ℚ) = (((X * W : ℤ)) : ℚ) := by
    rw [h21]
    have hs' : (∏ p ∈ n.primeFactors, ((uP n p + vP n p : ℤ) : ℚ)) = ((X * Y : ℤ) : ℚ) := by
      rw [← hs]; push_cast; rfl
    have hZ' : (∏ p ∈ Opart n, ((uP n p - vP n p : ℤ) : ℚ)) = (Z : ℚ) := by
      rw [hZ]; push_cast; rfl
    have hX' : (∏ p ∈ Epart n, ((uP n p + vP n p : ℤ) : ℚ)) = (X : ℚ) := by
      rw [hX]; push_cast; rfl
    rw [hs', hZ', hX']
    have : (Y : ℚ) - Z = 2 * W := by exact_mod_cast ha
    push_cast
    linear_combination (X : ℚ) / 2 * this
  exact_mod_cast hq
