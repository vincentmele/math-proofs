/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.cor_lc_liminf`, Prove2Me theorem cf598fe4-0382-5b0c-9b1a-015d23ecd62b
  https://prove2.me/theorems/cf598fe4-0382-5b0c-9b1a-015d23ecd62b
Submission f8da160e-bbd0-4ec7-92d1-26342af924b0 by vincentmele,
  submitted 2026-12-30 22:41 UTC, accepted 2026-12-30 22:43 UTC.
Statement by vincentmele, published 2026-12-30 22:22 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 22:43 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_cor_lc_liminf`;
  4 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelLC
import Theorems.Thm_LarsenShiftedCarmichael_cor_lc_divisor
import Theorems.Thm_LarsenShiftedCarmichael_erdos_coprime_products_plus

open LarsenShiftedCarmichael

namespace QLC

private lemma tot_real (n : ℕ) : (Nat.totient n : ℝ) = n * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
  have h := congrArg (Rat.cast : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors n)
  push_cast at h
  exact h

private lemma tot_ratio_le {Q n : ℕ} (hQ : 0 < Q) (hdvd : Q ∣ n) (hn : 0 < n) :
    (Nat.totient n : ℝ) / n ≤ (Nat.totient Q : ℝ) / Q := by
  rw [tot_real n, tot_real Q]
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hQ' : (Q : ℝ) ≠ 0 := by positivity
  rw [mul_div_cancel_left₀ _ hn', mul_div_cancel_left₀ _ hQ']
  apply Finset.prod_le_prod_of_subset_of_le_one (Nat.primeFactors_mono hdvd hn.ne')
  · intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    linarith
  · intro p hp _
    have : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
    linarith

/-- `λ₊(Q) = lcm{p + 1}` divides `ψ(Q) = ∏ (p + 1)` for `Q ≠ 1`. -/
private lemma lam_dvd (Q : ℕ) (hQ : Q ≠ 1) : lambdaA (-1) Q ∣ ∏ p ∈ Q.primeFactors, (p + 1) := by
  unfold lambdaA
  rw [if_neg hQ]
  apply Finset.lcm_dvd
  intro r hr
  have h : ((r : ℤ) - -1).natAbs = r + 1 := by
    have : ((r : ℤ) - -1) = ((r + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.natAbs_natCast]
  rw [h]
  exact Finset.dvd_prod_of_mem (fun p => p + 1) hr

/-- (C1) for `0 mod Q`: an odd `Q` prime to `∏ (p + 1)` is prime to `2 λ₊(Q)`. -/
private lemma cop (Q : ℕ) (hodd : Odd Q) (hc : Nat.Coprime Q (∏ p ∈ Q.primeFactors, (p + 1))) :
    Nat.Coprime Q (2 * lambdaA (-1) Q) := by
  apply Nat.Coprime.mul_right
  · exact Nat.coprime_two_right.mpr hodd
  · by_cases h1 : Q = 1
    · subst h1; exact Nat.coprime_one_left _
    · exact Nat.Coprime.coprime_dvd_right (lam_dvd Q h1) hc

end QLC

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_cor_lc_liminf (ε : ℝ) (hε : 0 < ε) :
    {n : ℕ | ABCarmichael.IsABCarmichael (-1) (-1) n ∧ (Nat.totient n : ℝ) / n < ε}.Infinite := by
  obtain ⟨Q, hQodd, hQsq, hQcop, hQlt⟩ := erdos_coprime_products_plus ε hε
  have hQpos : 0 < Q := hQodd.pos
  obtain ⟨x₀, hx₀⟩ := cor_lc_divisor Q hQpos hQsq (QLC.cop Q hQodd hQcop) (1 / 216) (by norm_num)
  by_contra hinf
  have hfin := Set.not_infinite.1 hinf
  set A := {n : ℕ | ABCarmichael.IsABCarmichael (-1) (-1) n ∧ (Nat.totient n : ℝ) / n < ε} with hA
  set X : ℝ := max x₀ (((A.ncard : ℝ) + 1) ^ 216) with hX
  have h1 := hx₀ X (le_max_left _ _)
  have hle : lcCountAP 0 Q X ≤ A.ncard := by
    unfold lcCountAP
    apply Set.ncard_le_ncard _ hfin
    intro n hn
    obtain ⟨hn1, hn2, -⟩ := hn
    have hQn : Q ∣ n := by exact_mod_cast Int.modEq_zero_iff_dvd.1 hn2
    refine ⟨hn1, lt_of_le_of_lt (QLC.tot_ratio_le hQpos hQn (by have := hn1.1; omega)) hQlt⟩
  have h2 : (A.ncard : ℝ) + 1 ≤ X ^ ((1 : ℝ) / 216) := by
    have hX2 : ((A.ncard : ℝ) + 1) ^ 216 ≤ X := le_max_right _ _
    have h3 := Real.rpow_le_rpow (by positivity) hX2 (show (0 : ℝ) ≤ 1 / 216 by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h3
    norm_num at h3
    exact h3
  have h4 : X ^ ((1 : ℝ) / 108 - 1 / 216) = X ^ ((1 : ℝ) / 216) := by norm_num
  rw [h4] at h1
  have h5 : (lcCountAP 0 Q X : ℝ) ≤ A.ncard := by exact_mod_cast hle
  linarith
