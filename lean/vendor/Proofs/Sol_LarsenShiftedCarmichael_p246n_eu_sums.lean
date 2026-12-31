/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246n_eu_sums`, Prove2Me theorem d6daec33-bad9-5c9d-8ad4-38ff0a8ab341
  https://prove2.me/theorems/d6daec33-bad9-5c9d-8ad4-38ff0a8ab341
Submission 23b5b1a1-1a58-408c-85ea-69372ad619c3 by vincentmele,
  submitted 2026-12-30 05:30 UTC, accepted 2026-12-30 05:33 UTC.
Statement by vincentmele, published 2026-12-30 05:25 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 05:33 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246n_eu_sums`;
  3 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

/-! The sum over primes of the logarithms of the local factors: at most three bad primes (`2s` each), the primes
`p ≤ 4s²` (`3s p^{-σ}`), and the primes `p > 4s²` (`5s² p^{-2σ}`), with `σ = 1 − 1/(s+1)`. -/

namespace LarsenShiftedCarmichael.P246nEU

open Finset

private lemma es_tele (t : ℝ) (ht : 1 ≤ t) :
    1 / ((t + 1) * Real.sqrt (t + 1)) ≤ 2 * (1 / Real.sqrt t - 1 / Real.sqrt (t + 1)) := by
  have ha := Real.sqrt_pos.mpr (show (0 : ℝ) < t by linarith)
  have hb := Real.sqrt_pos.mpr (show (0 : ℝ) < t + 1 by linarith)
  have ha2 := Real.sq_sqrt (show (0 : ℝ) ≤ t by linarith)
  have hb2 := Real.sq_sqrt (show (0 : ℝ) ≤ t + 1 by linarith)
  have hab : Real.sqrt t ≤ Real.sqrt (t + 1) := Real.sqrt_le_sqrt (by linarith)
  set a := Real.sqrt t
  set b := Real.sqrt (t + 1)
  rw [show t + 1 = b ^ 2 by rw [hb2]]
  have hba : (b - a) * (b + a) = 1 := by nlinarith
  have e2 : b - a = 1 / (b + a) := by
    rw [eq_div_iff (by positivity)]
    exact hba
  rw [div_sub_div _ _ ha.ne' hb.ne', one_mul, mul_one, e2, div_div, mul_one_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hab (le_of_lt (mul_pos hb hb)), mul_pos ha hb,
    mul_le_mul_of_nonneg_left hab (le_of_lt (mul_pos ha hb)), mul_le_mul_of_nonneg_left hab hb.le]

private lemma es_tail (M : ℕ) (hM : 1 ≤ M) (N : ℕ) :
    ∑ n ∈ Ioc M N, 1 / ((n : ℝ) * Real.sqrt n) ≤ 2 / Real.sqrt M := by
  have key : ∀ j : ℕ, ∑ n ∈ Ioc M (M + j), 1 / ((n : ℝ) * Real.sqrt n) ≤
      2 / Real.sqrt M - 2 / Real.sqrt (M + j) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← Nat.add_assoc, Finset.sum_Ioc_succ_top (by omega)]
      have ht : (1 : ℝ) ≤ ((M + j : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ M + j by omega)
      have := es_tele ((M + j : ℕ) : ℝ) ht
      push_cast at this ih ⊢
      rw [show (M : ℝ) + ((j : ℝ) + 1) = (M : ℝ) + (j : ℝ) + 1 by ring]
      have e : 2 * (1 / Real.sqrt (M + j) - 1 / Real.sqrt (M + j + 1)) =
          2 / Real.sqrt (M + j) - 2 / Real.sqrt (M + j + 1) := by ring
      linarith
  by_cases hNM : N ≤ M
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]
    positivity
  · obtain ⟨j, rfl⟩ : ∃ j, N = M + j := ⟨N - M, by omega⟩
    refine (key j).trans ?_
    have : 0 ≤ 2 / Real.sqrt ((M : ℝ) + j) := by positivity
    push_cast
    linarith

private lemma es_harm (M : ℕ) : ∑ n ∈ Icc 1 M, 1 / (n : ℝ) ≤ 1 + Real.log M := by
  have := harmonic_le_one_add_log M
  simp_rw [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at this
  simpa [one_div] using this

end LarsenShiftedCarmichael.P246nEU

open LarsenShiftedCarmichael.P246nEU Finset in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246n_eu_sums : ∃ A₂ : ℝ, 0 < A₂ ∧ ∀ s : ℕ, 3 ≤ s → ∀ (N : ℕ) (B : Finset ℕ), B.card ≤ 3 →
    ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime,
      (if p ∈ B then 2 * (s : ℝ) else if p ≤ 4 * s ^ 2 then 3 * s * (p : ℝ) ^ (-(1 - 1 / ((s : ℝ) + 1)))
        else 5 * (s : ℝ) ^ 2 * ((p : ℝ) ^ (-(1 - 1 / ((s : ℝ) + 1)))) ^ 2) ≤
      A₂ * ((s : ℝ) + 1) * Real.log ((s : ℝ) + 1) := by
  refine ⟨140, by norm_num, fun s hs N B hB => ?_⟩
  classical
  have hs3 : (3 : ℝ) ≤ s := by exact_mod_cast hs
  set σ : ℝ := 1 - 1 / ((s : ℝ) + 1) with hσ
  set M : ℕ := 4 * s ^ 2 with hM
  have hM1 : 1 ≤ M := by rw [hM]; nlinarith
  have hMr : (M : ℝ) = 4 * (s : ℝ) ^ 2 := by rw [hM]; push_cast; ring
  have hlog1 : 1 ≤ Real.log ((s : ℝ) + 1) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9
    linarith
  have hσ1 : 1 - σ = 1 / ((s : ℝ) + 1) := by rw [hσ]; ring
  -- `M^{1/(s+1)} ≤ e²`
  have hMe : ((M : ℝ)) ^ (1 / ((s : ℝ) + 1)) ≤ Real.exp 2 := by
    have h1 : (M : ℝ) ≤ Real.exp (2 * ((s : ℝ) + 1)) := by
      rw [hMr]
      have e1 : (s : ℝ) ≤ Real.exp s := by linarith [Real.add_one_le_exp (s : ℝ)]
      have e2 : (4 : ℝ) ≤ Real.exp 2 := by
        have := Real.exp_one_gt_d9
        have h22 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith
      have e3 : (s : ℝ) ^ 2 ≤ Real.exp s ^ 2 := pow_le_pow_left₀ (by positivity) e1 2
      calc 4 * (s : ℝ) ^ 2 ≤ Real.exp 2 * Real.exp s ^ 2 :=
            mul_le_mul e2 e3 (by positivity) (by positivity)
        _ = Real.exp (2 * ((s : ℝ) + 1)) := by
            rw [← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf
    calc ((M : ℝ)) ^ (1 / ((s : ℝ) + 1)) ≤ (Real.exp (2 * ((s : ℝ) + 1))) ^ (1 / ((s : ℝ) + 1)) :=
          Real.rpow_le_rpow (by positivity) h1 (by positivity)
      _ = Real.exp 2 := by
          rw [← Real.exp_mul]
          congr 1
          field_simp
  -- termwise bound
  have hterm : ∀ p ∈ (Finset.range (N + 1)).filter Nat.Prime,
      (if p ∈ B then 2 * (s : ℝ) else if p ≤ 4 * s ^ 2 then 3 * s * (p : ℝ) ^ (-σ)
        else 5 * (s : ℝ) ^ 2 * ((p : ℝ) ^ (-σ)) ^ 2) ≤
      (if p ∈ B then 2 * (s : ℝ) else 0) + (if p ≤ M then 3 * s * Real.exp 2 * (1 / (p : ℝ)) else 0) +
        (if M < p then 5 * (s : ℝ) ^ 2 * (1 / ((p : ℝ) * Real.sqrt p)) else 0) := by
    intro p hp
    have hpp := (Finset.mem_filter.mp hp).2
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpp.one_lt.le
    have hp0 : (0 : ℝ) < p := by linarith
    have hnn1 : 0 ≤ (if p ≤ M then 3 * s * Real.exp 2 * (1 / (p : ℝ)) else 0) := by
      split_ifs <;> positivity
    have hnn2 : 0 ≤ (if M < p then 5 * (s : ℝ) ^ 2 * (1 / ((p : ℝ) * Real.sqrt p)) else 0) := by
      split_ifs <;> positivity
    by_cases hB' : p ∈ B
    · rw [if_pos hB', if_pos hB']
      linarith
    · rw [if_neg hB', if_neg hB', zero_add]
      by_cases hpM : p ≤ M
      · rw [if_pos (show p ≤ 4 * s ^ 2 by rw [← hM]; exact hpM), if_pos hpM, if_neg (by omega), add_zero]
        have : (p : ℝ) ^ (-σ) ≤ Real.exp 2 * (1 / (p : ℝ)) := by
          have e1 : (p : ℝ) ^ (-σ) = (p : ℝ) ^ (1 - σ) * (1 / (p : ℝ)) := by
            rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add hp0]
            ring_nf
          rw [e1]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [hσ1]
          calc (p : ℝ) ^ (1 / ((s : ℝ) + 1)) ≤ (M : ℝ) ^ (1 / ((s : ℝ) + 1)) :=
                Real.rpow_le_rpow hp0.le (by exact_mod_cast hpM) (by positivity)
            _ ≤ Real.exp 2 := hMe
        have hs0 : (0 : ℝ) ≤ 3 * s := by positivity
        calc 3 * (s : ℝ) * (p : ℝ) ^ (-σ) ≤ 3 * s * (Real.exp 2 * (1 / (p : ℝ))) :=
              mul_le_mul_of_nonneg_left this hs0
          _ = 3 * s * Real.exp 2 * (1 / (p : ℝ)) := by ring
      · rw [if_neg (show ¬ p ≤ 4 * s ^ 2 by rw [← hM]; exact hpM), if_neg hpM, if_pos (by omega), zero_add]
        have h2σ : -(3 / 2 : ℝ) ≥ -σ * 2 := by
          rw [hσ]
          have : (0 : ℝ) < (s : ℝ) + 1 := by positivity
          rw [ge_iff_le, show -(1 - 1 / ((s : ℝ) + 1)) * 2 = -2 + 2 / ((s : ℝ) + 1) by ring]
          have : 2 / ((s : ℝ) + 1) ≤ 1 / 2 := by
            rw [div_le_iff₀ (by positivity)]
            linarith
          linarith
        have : ((p : ℝ) ^ (-σ)) ^ 2 ≤ 1 / ((p : ℝ) * Real.sqrt p) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
          push_cast
          calc (p : ℝ) ^ (-σ * 2) ≤ (p : ℝ) ^ (-(3 / 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hp1 h2σ
            _ = 1 / ((p : ℝ) * Real.sqrt p) := by
                rw [Real.rpow_neg hp0.le, Real.sqrt_eq_rpow, one_div]
                congr 1
                rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hp0, Real.rpow_one]
        have hs0 : (0 : ℝ) ≤ 5 * (s : ℝ) ^ 2 := by positivity
        exact mul_le_mul_of_nonneg_left this hs0
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  -- the three sums
  have hS1 : ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, (if p ∈ B then 2 * (s : ℝ) else 0) ≤ 6 * (s : ℝ) := by
    rw [← Finset.sum_filter]
    calc ∑ p ∈ ((Finset.range (N + 1)).filter Nat.Prime).filter (· ∈ B), 2 * (s : ℝ)
        = (((Finset.range (N + 1)).filter Nat.Prime).filter (· ∈ B)).card * (2 * s) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 3 * (2 * s) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have : (((Finset.range (N + 1)).filter Nat.Prime).filter (· ∈ B)).card ≤ B.card := by
            apply Finset.card_le_card
            intro p hp
            exact (Finset.mem_filter.mp hp).2
          exact_mod_cast this.trans hB
      _ = 6 * s := by ring
  have hS2 : ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime,
      (if p ≤ M then 3 * s * Real.exp 2 * (1 / (p : ℝ)) else 0) ≤
      3 * s * Real.exp 2 * (1 + 4 * Real.log ((s : ℝ) + 1)) := by
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc ∑ p ∈ ((Finset.range (N + 1)).filter Nat.Prime).filter (· ≤ M), 1 / (p : ℝ)
        ≤ ∑ n ∈ Icc 1 M, 1 / (n : ℝ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro p hp
            rw [Finset.mem_filter, Finset.mem_filter] at hp
            rw [Finset.mem_Icc]
            exact ⟨hp.1.2.one_lt.le, hp.2⟩
          · intro n _ _
            positivity
      _ ≤ 1 + Real.log M := es_harm M
      _ ≤ 1 + 4 * Real.log ((s : ℝ) + 1) := by
          have : Real.log (M : ℝ) ≤ Real.log (((s : ℝ) + 1) ^ 4) := by
            apply Real.log_le_log (by exact_mod_cast hM1)
            rw [hMr]
            nlinarith [sq_nonneg ((s : ℝ) - 1), sq_nonneg (s : ℝ)]
          rw [Real.log_pow] at this
          push_cast at this
          linarith
  have hS3 : ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime,
      (if M < p then 5 * (s : ℝ) ^ 2 * (1 / ((p : ℝ) * Real.sqrt p)) else 0) ≤ 5 * (s : ℝ) := by
    have hsqrt : Real.sqrt (M : ℝ) = 2 * s := by
      rw [hMr, show 4 * (s : ℝ) ^ 2 = (2 * s) ^ 2 by ring]
      exact Real.sqrt_sq (by positivity)
    have hsub : ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime,
        (if M < p then (1 : ℝ) / ((p : ℝ) * Real.sqrt p) else (0 : ℝ)) ≤
          ∑ n ∈ Ioc M N, (1 : ℝ) / ((n : ℝ) * Real.sqrt n) := by
      rw [← Finset.sum_filter]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_range] at hp
        rw [Finset.mem_Ioc]
        exact ⟨hp.2, by omega⟩
      · intro n _ _
        positivity
    have heq : ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime,
        (if M < p then 5 * (s : ℝ) ^ 2 * (1 / ((p : ℝ) * Real.sqrt p)) else 0) =
        5 * (s : ℝ) ^ 2 * ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime,
          (if M < p then (1 : ℝ) / ((p : ℝ) * Real.sqrt p) else (0 : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      split_ifs <;> ring
    rw [heq]
    calc 5 * (s : ℝ) ^ 2 * ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime,
          (if M < p then (1 : ℝ) / ((p : ℝ) * Real.sqrt p) else (0 : ℝ))
        ≤ 5 * (s : ℝ) ^ 2 * (2 / Real.sqrt M) :=
          mul_le_mul_of_nonneg_left (hsub.trans (es_tail M hM1 N)) (by positivity)
      _ = 5 * s := by
          rw [hsqrt]
          field_simp
  have he2 : Real.exp 2 ≤ 8 := by
    have := Real.exp_one_lt_d9
    have h22 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos 1]
  have hsl : (s : ℝ) ≤ ((s : ℝ) + 1) * Real.log ((s : ℝ) + 1) := by nlinarith
  have hfin : 3 * s * Real.exp 2 * (1 + 4 * Real.log ((s : ℝ) + 1)) ≤
      120 * ((s : ℝ) + 1) * Real.log ((s : ℝ) + 1) := by
    have h1 : 3 * (s : ℝ) * Real.exp 2 ≤ 24 * ((s : ℝ) + 1) := by nlinarith
    have h2 : 1 + 4 * Real.log ((s : ℝ) + 1) ≤ 5 * Real.log ((s : ℝ) + 1) := by linarith
    calc 3 * s * Real.exp 2 * (1 + 4 * Real.log ((s : ℝ) + 1)) ≤ 24 * ((s : ℝ) + 1) * (5 * Real.log ((s : ℝ) + 1)) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 120 * ((s : ℝ) + 1) * Real.log ((s : ℝ) + 1) := by ring
  have hpos : 0 ≤ ((s : ℝ) + 1) * Real.log ((s : ℝ) + 1) := by positivity
  nlinarith
