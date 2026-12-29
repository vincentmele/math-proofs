/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `GP2aLowerHalf.p244h_flat_u_near_point`, Prove2Me theorem ede8162e-4575-556e-9689-6f1939ba483d
  https://prove2.me/theorems/ede8162e-4575-556e-9689-6f1939ba483d
Submission f5a2e3bd-b454-478d-bf07-fcd562c4716c by vincentmele,
  submitted 2026-12-27 13:34 UTC, accepted 2026-12-27 13:37 UTC.
Statement by vincentmele, published 2026-12-27 13:04 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 13:37 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_GP2aLowerHalf_p244h_flat_u_near_point`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2
import Theorems.Thm_GP2aLowerHalf_p244h_flat_one_scale
import Theorems.Thm_GP2aLowerHalf_hypothesisU_VS

open GP2aLowerHalf

theorem _root_.P2MRelease.sol_GP2aLowerHalf_p244h_flat_u_near_point (hGRH : ABCarmichael.GRHStatement) (hU : HypothesisU) (β : ℝ) (hβ : 0 < β)
    (ν₀ : ℝ) (hν₀ : ν₀ ∈ Set.Ioo (1 / 2 : ℝ) 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ a b : ℝ, a < ν₀ ∧ ν₀ < b ∧ ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ k : ℕ, nu k x ∈ Set.Ioo a b →
      x ^ (nu k x - ε) ≤ carmichaelCountFlat k x β := by
  obtain ⟨hν1, hν2⟩ := hν₀
  -- the margins
  set δ : ℝ := min (ε / 3) ((ν₀ - 1 / 2) / 2) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ1 : δ ≤ ε / 3 := min_le_left _ _
  have hδ2 : δ ≤ (ν₀ - 1 / 2) / 2 := min_le_right _ _
  set δ2 : ℝ := min (δ / 2) ((1 - ν₀) / 2) with hδ2def
  have hδ20 : 0 < δ2 := lt_min (by linarith) (by linarith)
  have hδ21 : δ2 ≤ δ / 2 := min_le_left _ _
  have hδ22 : δ2 ≤ (1 - ν₀) / 2 := min_le_right _ _
  set a : ℝ := ν₀ - δ / 2 with ha
  set b : ℝ := ν₀ + δ2 with hb
  have ha0 : 0 < a := by linarith
  have hb1 : b < 1 := by linarith
  have hab : a < b := by linarith
  refine ⟨a, b, by linarith, by linarith, ?_⟩
  -- the supply exponent `B`
  have h1m : 0 < 1 - ν₀ + δ := by linarith
  set B : ℝ := 1 / (1 - ν₀ + δ) with hBdef
  have hB0 : 0 < B := by positivity
  have hB2 : 2 < B := by
    rw [hBdef, lt_div_iff₀ h1m]; linarith
  have hBinv : 1 - 1 / B = ν₀ - δ := by
    rw [hBdef, one_div_one_div]; ring
  have hVS : VS B := hypothesisU_VS hU B hB2
  have h1a : 0 < 1 - a := by linarith
  have h1b : 0 < 1 - b := by linarith
  -- the choice of τ
  have hτ1 : 0 < 1 / (1 - a) - B := by
    rw [sub_pos, lt_div_iff₀ h1a, hBdef, div_mul_eq_mul_div, one_mul, div_lt_one h1m]
    rw [ha]; linarith
  have hτ2 : 0 < (1 - b) / b := div_pos h1b (by linarith)
  set τ : ℝ := min (1 / (1 - a) - B) ((1 - b) / b) with hτdef
  have hτ : 0 < τ := lt_min hτ1 hτ2
  have hτa : B + τ ≤ 1 / (1 - a) := by
    have := min_le_left (1 / (1 - a) - B) ((1 - b) / b); linarith
  have hτb : τ ≤ (1 - b) / b := min_le_right _ _
  have hτa' : (B + τ) * (1 - a) ≤ 1 := by
    rwa [le_div_iff₀ h1a] at hτa
  have hτb' : τ * b ≤ 1 - b := by
    rwa [le_div_iff₀ (by linarith : 0 < b)] at hτb
  obtain ⟨Ys, hYs⟩ := p244h_flat_one_scale hGRH B hB2 hVS τ hτ β hβ (ε / 2) (by linarith)
  set c : ℝ := max (Real.log (max Ys 1)) 1 with hc
  have hc1 : 1 ≤ c := le_max_right _ _
  have hc0 : 0 < c := by linarith
  have hcl : Real.log (max Ys 1) ≤ c := le_max_left _ _
  set s1 : ℝ := max (max (Real.log c / (1 - b)) (Real.log 2 / a)) 1 with hs1
  have hs1a : Real.log c / (1 - b) ≤ s1 := le_trans (le_max_left _ _) (le_max_left _ _)
  have hs1b : Real.log 2 / a ≤ s1 := le_trans (le_max_right _ _) (le_max_left _ _)
  have hs1c : 1 ≤ s1 := le_max_right _ _
  refine ⟨Real.exp (Real.exp s1), fun x hx k hk => ?_⟩
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  set t : ℝ := Real.log x with ht
  have htl : Real.exp s1 ≤ t := (Real.le_log_iff_exp_le hxpos).2 hx
  have htpos : 0 < t := lt_of_lt_of_le (Real.exp_pos _) htl
  set s : ℝ := Real.log t with hs
  have hsl : s1 ≤ s := (Real.le_log_iff_exp_le htpos).2 htl
  have hspos : 0 < s := by linarith
  set ν : ℝ := nu k x with hν
  have hνm' : a ≤ ν := hk.1.le
  have hνp' : ν ≤ b := hk.2.le
  have hν0 : 0 < ν := by linarith
  have hlogk : Real.log (k : ℝ) = ν * s := by
    have : ν = Real.log (k : ℝ) / s := rfl
    rw [this]; field_simp
  have hk0 : (k : ℝ) ≠ 0 := by
    intro h
    rw [h, Real.log_zero] at hlogk
    have : 0 < ν * s := mul_pos hν0 hspos
    linarith
  have hkpos : 0 < (k : ℝ) := lt_of_le_of_ne (Nat.cast_nonneg k) (Ne.symm hk0)
  have hkexp : (k : ℝ) = Real.exp (ν * s) := by rw [← hlogk, Real.exp_log hkpos]
  have hk2R : (2 : ℝ) ≤ k := by
    rw [hkexp]
    have h : Real.log 2 ≤ ν * s := by
      have h1 : Real.log 2 ≤ a * s := by
        have := hs1b.trans hsl
        rwa [div_le_iff₀ ha0, mul_comm] at this
      exact h1.trans (mul_le_mul_of_nonneg_right hνm' hspos.le)
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (ν * s) := Real.exp_le_exp.2 h
  have hk2 : 2 ≤ k := by exact_mod_cast hk2R
  -- the scale `Y := x ^ (1/k)`
  set Y : ℝ := Real.exp (t / k) with hY
  have hlogY : Real.log Y = t / k := Real.log_exp _
  have hlamexp : t / k = Real.exp ((1 - ν) * s) := by
    have ht' : t = Real.exp s := (Real.exp_log htpos).symm
    rw [hkexp]
    conv_lhs => rw [ht']
    rw [← Real.exp_sub]; congr 1; ring
  have hlampos : 0 < t / k := div_pos htpos hkpos
  have hloglam : Real.log (t / k) = (1 - ν) * s := by rw [hlamexp, Real.log_exp]
  have hlamc : c ≤ t / k := by
    have h : Real.log c ≤ (1 - ν) * s := by
      have h1 : Real.log c ≤ (1 - b) * s := by
        have := hs1a.trans hsl
        rwa [div_le_iff₀ h1b, mul_comm] at this
      exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) hspos.le)
    calc c = Real.exp (Real.log c) := (Real.exp_log hc0).symm
      _ ≤ Real.exp ((1 - ν) * s) := Real.exp_le_exp.2 h
      _ = t / k := hlamexp.symm
  have hYYs : Ys ≤ Y := by
    have hpos : 0 < max Ys 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    calc Ys ≤ max Ys 1 := le_max_left _ _
      _ = Real.exp (Real.log (max Ys 1)) := (Real.exp_log hpos).symm
      _ ≤ Real.exp (t / k) := Real.exp_le_exp.2 (hcl.trans hlamc)
  have hR1 : Real.log Y ^ (B - 1 + τ) ≤ (k : ℝ) := by
    rw [hlogY, Real.rpow_def_of_pos hlampos, hloglam, hkexp]
    apply Real.exp_le_exp.2
    have h : (1 - ν) * (B - 1 + τ) ≤ ν := by
      have h2 : (1 - ν) ≤ (1 - a) := by linarith
      have h3 : 0 < B + τ := by linarith
      have h4 := mul_le_mul_of_nonneg_right h2 h3.le
      have h5 : (1 - ν) * (B + τ) ≤ 1 := by linarith
      linarith
    have h6 := mul_le_mul_of_nonneg_right h hspos.le
    linarith
  have hR2 : (k : ℝ) ≤ Real.log Y ^ (1 / τ) := by
    rw [hlogY, Real.rpow_def_of_pos hlampos, hloglam, hkexp]
    apply Real.exp_le_exp.2
    have h : ν ≤ (1 - ν) * (1 / τ) := by
      rw [mul_one_div, le_div_iff₀ hτ]
      have h4 := mul_le_mul_of_nonneg_left hνp' hτ.le
      linarith
    have h6 := mul_le_mul_of_nonneg_right h hspos.le
    linarith
  have hcount := hYs Y hYYs k hR1 hR2
  have hYk : Y ^ k = x := by
    rw [hY, ← Real.exp_nat_mul]
    have : (k : ℝ) * (t / k) = t := by field_simp
    rw [this, ht, Real.exp_log hxpos]
  have hpow : Y ^ ((1 - 1 / B - ε / 2) * (k : ℝ)) = x ^ (1 - 1 / B - ε / 2) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.rpow_def_of_pos hxpos, hlogY, ← ht]
    congr 1; field_simp
  rw [hpow, hYk] at hcount
  have hx1 : (1 : ℝ) ≤ x := by
    have := Real.exp_pos s1
    have h2 : (1 : ℝ) ≤ Real.exp (Real.exp s1) := by
      rw [← Real.exp_zero]; exact Real.exp_le_exp.2 this.le
    linarith
  refine le_trans ?_ hcount
  apply Real.rpow_le_rpow_of_exponent_le hx1
  rw [hBinv]
  have : ν ≤ ν₀ + δ / 2 := by linarith
  linarith
