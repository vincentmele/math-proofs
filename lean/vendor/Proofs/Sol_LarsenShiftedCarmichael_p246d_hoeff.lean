/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246d_hoeff`, Prove2Me theorem 2944e65f-7bf7-5984-a6de-282e0207ed05
  https://prove2.me/theorems/2944e65f-7bf7-5984-a6de-282e0207ed05
Submission 6b3f86f0-e40c-4efd-ba6f-982af71cbb15 by vincentmele,
  submitted 2026-12-30 01:45 UTC, accepted 2026-12-30 01:46 UTC.
Statement by vincentmele, published 2026-12-30 01:41 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 01:46 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246d_hoeff`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

/-!
A Chernoff–Hoeffding bound for the sizes of subsets of a finite set. Put `J = |T|` and `t = 4γ`. A subset `S` with
`|S| < (1/2 - γ) J` has `exp (t ((1/2 - γ) J - |S|)) ≥ 1`, so the number of such subsets is at most
`∑_S exp (t m - t |S|) = exp (t m) (1 + exp (-t))^J`, with `m = (1/2 - γ) J`. Since
`exp (t (1/2 - γ)) (1 + exp (-t)) = 2 exp (-t γ) cosh (t/2) ≤ 2 exp (-t γ + t²/8) = 2 exp (-2 γ²)`, this is at most
`2^J exp (-2 γ² J)`.
-/

open LarsenShiftedCarmichael Finset

open Classical in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246d_hoeff {ι : Type} (T : Finset ι) (γ : ℝ) (hγ : 0 ≤ γ) :
    (((T.powerset.filter fun S => (S.card : ℝ) < (1 / 2 - γ) * T.card).card : ℕ) : ℝ) ≤
      (2 : ℝ) ^ T.card * Real.exp (-2 * γ ^ 2 * T.card) := by
  set J : ℕ := T.card with hJ
  set t : ℝ := 4 * γ with ht
  set m : ℝ := (1 / 2 - γ) * J with hm
  have h1 : (((T.powerset.filter fun S => (S.card : ℝ) < m).card : ℕ) : ℝ) ≤
      ∑ S ∈ T.powerset, Real.exp (t * m - t * S.card) := by
    rw [Finset.card_filter]
    push_cast
    apply Finset.sum_le_sum
    intro S _
    split_ifs with h
    · apply Real.one_le_exp
      have : 0 ≤ t := by rw [ht]; linarith
      nlinarith
    · exact (Real.exp_pos _).le
  have h2 : ∑ S ∈ T.powerset, Real.exp (t * m - t * S.card) =
      Real.exp (t * m) * (1 + Real.exp (-t)) ^ J := by
    have e1 : ∀ S ∈ T.powerset, Real.exp (t * m - t * S.card) =
        Real.exp (t * m) * (Real.exp (-t) ^ S.card * (1 : ℝ) ^ (T.card - S.card)) := by
      intro S _
      rw [one_pow, mul_one, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; ring
    rw [Finset.sum_congr rfl e1, ← Finset.mul_sum, Finset.sum_pow_mul_eq_add_pow]
    rw [add_comm]
  have h3 : Real.exp (t * m) * (1 + Real.exp (-t)) ^ J ≤ (2 : ℝ) ^ J * Real.exp (-2 * γ ^ 2 * J) := by
    have hk : Real.exp (t * (1 / 2 - γ)) * (1 + Real.exp (-t)) ≤ 2 * Real.exp (-2 * γ ^ 2) := by
      have hc := Real.cosh_le_exp_half_sq (t / 2)
      rw [Real.cosh_eq] at hc
      have e2 : Real.exp (t * (1 / 2 - γ)) * (1 + Real.exp (-t)) =
          Real.exp (-(t * γ)) * (Real.exp (t / 2) + Real.exp (-(t / 2))) := by
        rw [mul_add, mul_add, mul_one, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        have a1 : t * (1 / 2 - γ) = -(t * γ) + t / 2 := by ring
        have a2 : -(t * γ) + t / 2 + -t = -(t * γ) + -(t / 2) := by ring
        rw [a1, a2]
      rw [e2]
      have e3 : Real.exp (-(t * γ)) * Real.exp ((t / 2) ^ 2 / 2) = Real.exp (-2 * γ ^ 2) := by
        rw [← Real.exp_add]; congr 1; rw [ht]; ring
      calc Real.exp (-(t * γ)) * (Real.exp (t / 2) + Real.exp (-(t / 2)))
          ≤ Real.exp (-(t * γ)) * (2 * Real.exp ((t / 2) ^ 2 / 2)) := by
            apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
            linarith
        _ = 2 * Real.exp (-2 * γ ^ 2) := by rw [← e3]; ring
    have e4 : Real.exp (t * m) * (1 + Real.exp (-t)) ^ J =
        (Real.exp (t * (1 / 2 - γ)) * (1 + Real.exp (-t))) ^ J := by
      rw [mul_pow, ← Real.exp_nat_mul, hm]
      congr 2; ring
    rw [e4]
    calc (Real.exp (t * (1 / 2 - γ)) * (1 + Real.exp (-t))) ^ J ≤ (2 * Real.exp (-2 * γ ^ 2)) ^ J :=
          pow_le_pow_left₀ (by positivity) hk J
      _ = (2 : ℝ) ^ J * Real.exp (-2 * γ ^ 2 * J) := by
          rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
  calc _ ≤ _ := h1
    _ = _ := h2
    _ ≤ _ := h3
