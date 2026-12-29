/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `GP2aLowerHalf.p244h_flat_one_scale`, Prove2Me theorem 7cd3fade-1c33-5d23-a4e1-9cbd0ca5748f
  https://prove2.me/theorems/7cd3fade-1c33-5d23-a4e1-9cbd0ca5748f
Submission 07691140-cd77-47ef-ab54-2e552161ecfa by vincentmele,
  submitted 2026-12-27 13:29 UTC, accepted 2026-12-27 13:30 UTC.
Statement by vincentmele, published 2026-12-27 13:04 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 13:30 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_GP2aLowerHalf_p244h_flat_one_scale`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2
import Theorems.Thm_GP2aLowerHalf_p244h_core_count_flat
import Theorems.Thm_GP2aLowerHalf_large_scales_admissible
import Theorems.Thm_GP2aLowerHalf_admissible_consequences
import Theorems.Thm_GP2aLowerHalf_p244d_cheb

open GP2aLowerHalf

theorem _root_.P2MRelease.sol_GP2aLowerHalf_p244h_flat_one_scale (hGRH : ABCarmichael.GRHStatement) (B : ℝ) (hB : 2 < B) (hVS : VS B)
    (τ : ℝ) (hτ : 0 < τ) (β : ℝ) (hβ : 0 < β) (ε : ℝ) (hε : 0 < ε) :
    ∃ Ystar : ℝ, ∀ Y : ℝ, Ystar ≤ Y → ∀ R : ℕ,
      Real.log Y ^ (B - 1 + τ) ≤ (R : ℝ) → (R : ℝ) ≤ Real.log Y ^ (1 / τ) →
        Y ^ ((1 - 1 / B - ε) * R) ≤
          ({n : ℕ | ABCarmichael.IsABCarmichael 1 1 n ∧ n.primeFactors.card = R ∧ (n : ℝ) ≤ Y ^ R ∧
            (carmLambda n : ℝ) ≤ (Y ^ R) ^ β}.ncard : ℝ) := by
  obtain ⟨C₁, X₀, hC₁, hcore⟩ := p244h_core_count_flat hGRH
  obtain ⟨Cπ, hCπ, hCheb⟩ := p244d_cheb
  set ε' : ℝ := min (min ε (1 / 4)) β with hε'
  have hε'0 : 0 < ε' := lt_min (lt_min hε (by norm_num)) hβ
  have hε'ε : ε' ≤ ε := le_trans (min_le_left _ _) (min_le_left _ _)
  have hε'1 : ε' < 1 / 2 := lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _)) (by norm_num)
  have hε'β : ε' ≤ β := min_le_right _ _
  obtain ⟨Y1, hY1⟩ := large_scales_admissible C₁ X₀ hC₁ B τ ε' hB hτ hε'0 hε'1 hVS
  set T : ℝ := max 1 ((2 * Cπ / β) ^ (1 / τ)) with hT
  have hT1 : 1 ≤ T := le_max_left _ _
  refine ⟨max Y1 (Real.exp T), fun Y hY R hR1 hR2 => ?_⟩
  have hYY1 : Y1 ≤ Y := le_trans (le_max_left _ _) hY
  have hYT : Real.exp T ≤ Y := le_trans (le_max_right _ _) hY
  have hY0 : 0 < Y := lt_of_lt_of_le (Real.exp_pos _) hYT
  have hlogY : T ≤ Real.log Y := (Real.le_log_iff_exp_le hY0).2 hYT
  have hl1 : 1 ≤ Real.log Y := le_trans hT1 hlogY
  have hl0 : 0 < Real.log Y := by linarith
  have hY1' : 1 ≤ Y := by
    have := Real.exp_le_exp.2 (show (0 : ℝ) ≤ T by linarith)
    rw [Real.exp_zero] at this
    linarith
  have hadm := hY1 Y hYY1
  have hcnt := hcore B τ ε' Y hB hτ hε'0 hε'1 hadm R (by simpa [Rminus] using hR1) (by simpa [Rplus] using hR2)
  -- the bound `D ≤ (Y^R)^β`
  obtain ⟨_, ⟨_, _, hYD, hlogD, _, _⟩, _, _, _⟩ :=
    admissible_consequences C₁ X₀ B τ ε' Y hB hτ hε'0 hε'1 Cπ hCπ hCheb hadm
  obtain ⟨_, _, _, _, _, ⟨_, h8κ, _⟩⟩ := hadm
  have hRm : Rminus B τ Y ≤ (R : ℝ) := by simpa [Rminus] using hR1
  have hklam : (kappa B Y : ℝ) * Real.log Y ≤ ε' / 8 * (R : ℝ) * Real.log Y := by
    have h1 : (kappa B Y : ℝ) ≤ ε' / 8 * (R : ℝ) := by
      have := mul_le_mul_of_nonneg_left hRm hε'0.le
      linarith
    exact mul_le_mul_of_nonneg_right h1 hl0.le
  -- `λ^τ ≥ 2 Cπ / β`
  have hlτ : 2 * Cπ / β ≤ Real.log Y ^ τ := by
    have h1 : (2 * Cπ / β) ^ (1 / τ) ≤ Real.log Y := le_trans (le_max_right _ _) hlogY
    have h2 : 0 ≤ 2 * Cπ / β := by positivity
    have h3 := Real.rpow_le_rpow (Real.rpow_nonneg h2 _) h1 hτ.le
    rwa [← Real.rpow_mul h2, one_div, inv_mul_cancel₀ hτ.ne', Real.rpow_one] at h3
  have hRlam : Real.log Y ^ (B + τ) ≤ (R : ℝ) * Real.log Y := by
    have : Real.log Y ^ (B + τ) = Real.log Y ^ (B - 1 + τ) * Real.log Y := by
      rw [show B + τ = (B - 1 + τ) + 1 by ring, Real.rpow_add hl0, Real.rpow_one]
    rw [this]
    exact mul_le_mul_of_nonneg_right hR1 hl0.le
  have hClam : Cπ * smoothY B Y ≤ β / 2 * ((R : ℝ) * Real.log Y) := by
    have h1 : smoothY B Y = Real.log Y ^ B := rfl
    have h2 : Real.log Y ^ (B + τ) = Real.log Y ^ B * Real.log Y ^ τ := Real.rpow_add hl0 _ _
    have hB0 : 0 < Real.log Y ^ B := Real.rpow_pos_of_pos hl0 _
    have h4 : 2 * Cπ ≤ Real.log Y ^ τ * β := (div_le_iff₀ hβ).1 hlτ
    have h5 := mul_le_mul_of_nonneg_left h4 hB0.le
    have h6 := mul_le_mul_of_nonneg_left hRlam hβ.le
    rw [h2] at h6
    rw [h1]
    linarith only [h5, h6]
  have hlogDle : Real.log (Dmod B Y) ≤ β * ((R : ℝ) * Real.log Y) := by
    have h5 : ε' / 8 * (R : ℝ) * Real.log Y ≤ β / 2 * ((R : ℝ) * Real.log Y) := by
      have hRl : 0 ≤ (R : ℝ) * Real.log Y := by positivity
      have h7 : ε' / 8 ≤ β / 2 := by linarith
      calc ε' / 8 * (R : ℝ) * Real.log Y = ε' / 8 * ((R : ℝ) * Real.log Y) := by ring
        _ ≤ β / 2 * ((R : ℝ) * Real.log Y) := mul_le_mul_of_nonneg_right h7 hRl
    linarith
  have hDpos : 0 < Dmod B Y := lt_of_lt_of_le hY0 hYD
  have hDle : Dmod B Y ≤ (Y ^ R) ^ β := by
    rw [Real.rpow_def_of_pos (pow_pos hY0 R), Real.log_pow]
    calc Dmod B Y = Real.exp (Real.log (Dmod B Y)) := (Real.exp_log hDpos).symm
      _ ≤ Real.exp ((R : ℝ) * Real.log Y * β) := Real.exp_le_exp.2 (by linarith)
  -- compare the two sets
  have hfin : {n : ℕ | ABCarmichael.IsABCarmichael 1 1 n ∧ n.primeFactors.card = R ∧ (n : ℝ) ≤ Y ^ R ∧
      (carmLambda n : ℝ) ≤ (Y ^ R) ^ β}.Finite :=
    (Set.finite_Iic ⌊Y ^ R⌋₊).subset fun n hn => Set.mem_Iic.2 (Nat.le_floor hn.2.2.1)
  have hsub : {n : ℕ | ABCarmichael.IsABCarmichael 1 1 n ∧ n.primeFactors.card = R ∧ (n : ℝ) ≤ Y ^ R ∧
        (carmLambda n : ℝ) ≤ Dmod B Y} ⊆
      {n : ℕ | ABCarmichael.IsABCarmichael 1 1 n ∧ n.primeFactors.card = R ∧ (n : ℝ) ≤ Y ^ R ∧
        (carmLambda n : ℝ) ≤ (Y ^ R) ^ β} :=
    fun n hn => ⟨hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.trans hDle⟩
  have hnc := Set.ncard_le_ncard hsub hfin
  have hnc' : (({n : ℕ | ABCarmichael.IsABCarmichael 1 1 n ∧ n.primeFactors.card = R ∧ (n : ℝ) ≤ Y ^ R ∧
        (carmLambda n : ℝ) ≤ Dmod B Y}.ncard : ℕ) : ℝ) ≤ ({n : ℕ | ABCarmichael.IsABCarmichael 1 1 n ∧
        n.primeFactors.card = R ∧ (n : ℝ) ≤ Y ^ R ∧ (carmLambda n : ℝ) ≤ (Y ^ R) ^ β}.ncard : ℝ) := by
    exact_mod_cast hnc
  have hexp : Y ^ ((1 - 1 / B - ε) * R) ≤ Y ^ ((1 - 1 / B - ε') * R) := by
    apply Real.rpow_le_rpow_of_exponent_le hY1'
    exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg R)
  exact hexp.trans (hcnt.trans hnc')
