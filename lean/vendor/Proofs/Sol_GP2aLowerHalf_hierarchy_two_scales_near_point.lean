/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `GP2aLowerHalf.hierarchy_two_scales_near_point`, Prove2Me theorem 56799af9-f559-59c5-9b30-76ad811458cc
  https://prove2.me/theorems/56799af9-f559-59c5-9b30-76ad811458cc
Submission 63e77489-b20f-474d-8579-1c7847b812b5 by vincentmele,
  submitted 2026-12-27 14:10 UTC, accepted 2026-12-27 14:15 UTC.
Statement by vincentmele, published 2026-12-27 02:28 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 14:15 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_GP2aLowerHalf_hierarchy_two_scales_near_point`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2
import Theorems.Thm_GP2aLowerHalf_p244g_agp
import Theorems.Thm_GP2aLowerHalf_p244g_par_hier
import Theorems.Thm_GP2aLowerHalf_p244g_glue_poly

open GP2aLowerHalf

/-- `c_θ(ν) ≤ θ + 1/2 − 1/(2ν)` for `0 < ν < 1` (equality for `ν < 1/(2θ)`). -/
private lemma cTheta_le (θ ν : ℝ) (hθ : 0 < θ) (hν0 : 0 < ν) (hν1 : ν < 1) :
    cTheta θ ν ≤ θ + 1 / 2 - 1 / (2 * ν) := by
  have hν' : ν ≠ 0 := hν0.ne'
  unfold cTheta
  split_ifs with h
  · have h2θ : 0 < 2 * θ := by linarith
    rw [div_le_iff₀ h2θ] at h
    rw [← sub_nonneg]
    have e : θ + 1 / 2 - 1 / (2 * ν) - θ * ν = (2 * θ * ν - 1) * (1 - ν) / (2 * ν) := by
      field_simp; ring
    rw [e]
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  · have e : θ - (1 - ν) / (2 * ν) = θ + 1 / 2 - 1 / (2 * ν) := by field_simp; ring
    rw [e]

/-- Theorem 1.6 near a point `ν₀ ∈ (1/(1+2θ), 1/(2θ)]` (two scales): supplies of Alford, Granville and Pomerance at
level `θ` for the controllers (`B₂`) and for the passengers (`B₁`). -/
theorem _root_.P2MRelease.sol_GP2aLowerHalf_hierarchy_two_scales_near_point (hGRH : ABCarmichael.GRHStatement) (θ : ℝ) (hθ₀ : 1 / 2 < θ)
    (hθ₁ : θ < 1) (hAP : APStar θ)
    (ν₀ : ℝ) (hν₀ : ν₀ ∈ Set.Ioc (1 / (1 + 2 * θ)) (1 / (2 * θ))) (ε : ℝ) (hε : 0 < ε) :
    ∃ a b : ℝ, a < ν₀ ∧ ν₀ < b ∧ ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ k : ℕ, nu k x ∈ Set.Ioo a b →
      x ^ (cTheta θ (nu k x) - ε) ≤ carmichaelCount k x := by
  obtain ⟨a, b, μ, ν', B₁, B₂, ha, haν, hνb, hb, hB₂, hθB₂, hμ0, hμ1, hμa, hν'1, hν'a, hν'q, hqb, hB₁,
    hB₁a, hexp⟩ := p244g_par_hier θ hθ₀ hθ₁ ν₀ hν₀ ε hε
  have hθ0 : 0 < θ := by linarith
  have hB₁0 : 0 < B₁ := by linarith
  have hB₂0 : 0 < B₂ := by linarith
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = (θ * (1 - 1 / B₂) - 1 / 2) / 4 := ⟨_, rfl⟩
  have hiB₂ : 0 < 1 / B₂ := by positivity
  have hγ0 : 0 < γ := by rw [hγ]; linarith
  have hγθ : γ ≤ (θ - 1 / 2) / 4 := by
    rw [hγ]; have : θ * (1 / B₂) ≥ 0 := by positivity
    nlinarith
  have hγ1 : γ ≤ 1 / 4 := by linarith
  have hiB₁ : 1 / B₁ < 1 := by rw [div_lt_one hB₁0]; exact hB₁
  have hiB₁0 : 0 < 1 / B₁ := by positivity
  have hθB₁ : 0 < θ * (1 - 1 / B₁) := mul_pos hθ0 (by linarith)
  obtain ⟨ε', hε'⟩ : ∃ e : ℝ, e = min (min (γ / 3) (ε / 6)) (θ * (1 - 1 / B₁) / 6) := ⟨_, rfl⟩
  have hε'0 : 0 < ε' := by rw [hε']; exact lt_min (lt_min (by linarith) (by linarith)) (by linarith)
  have hε'1 : ε' ≤ γ / 3 := by rw [hε']; exact le_trans (min_le_left _ _) (min_le_left _ _)
  have hε'2 : ε' ≤ ε / 6 := by rw [hε']; exact le_trans (min_le_left _ _) (min_le_right _ _)
  have hε'3 : ε' ≤ θ * (1 - 1 / B₁) / 6 := by rw [hε']; exact min_le_right _ _
  have hε'u : ε' < 1 := by linarith
  -- `θ(1 − ε') ≥ 1/2`, so the passengers' multiplier is at most `√Y`
  have hθε : 1 / 2 ≤ θ * (1 - ε') := by
    have : θ * ε' ≤ ε' := mul_le_of_le_one_left hε'0.le hθ₁.le
    nlinarith
  -- the controllers (`B₂`) and the passengers (`B₁`): Alford–Granville–Pomerance at level `θ`
  obtain ⟨Yc, hYc⟩ := p244g_agp θ B₂ ε' hθ0 hθ₁ (by linarith) (hAP B₂ (by linarith)) hε'0 hε'u
  obtain ⟨Yp, hYp⟩ := p244g_agp θ B₁ ε' hθ0 hθ₁ hB₁ (hAP B₁ hB₁) hε'0 hε'u
  have hCtrl : ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y → ∃ h : ℕ, 1 ≤ h ∧ (h : ℝ) ≤ Y ∧ ∃ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ Real.sqrt Y < p ∧ (p : ℝ) ≤ Y ∧ (p - 1) ∣ h * lcmUpTo (Real.log Y ^ B₂)) ∧
      Y ^ (1 / 2 + 3 * γ) ≤ P.card := by
    refine ⟨max Yc 1, fun Y hY => ?_⟩
    have hY1 : 1 ≤ Y := le_trans (le_max_right _ _) hY
    obtain ⟨h, hh1, hhY, P, hP, hN⟩ := hYc Y (le_trans (le_max_left _ _) hY)
    refine ⟨h, hh1, ?_, P, hP, le_trans (Real.rpow_le_rpow_of_exponent_le hY1 ?_) hN⟩
    · calc (h : ℝ) ≤ Y ^ (1 - θ * (1 - ε')) := hhY
        _ ≤ Y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY1 (by nlinarith)
        _ = Y := Real.rpow_one Y
    · rw [hγ] at hε'1 ⊢; linarith
  have hPass : ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y → ∃ h : ℕ, 1 ≤ h ∧ (h : ℝ) ≤ Real.sqrt Y ∧ ∃ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ Real.sqrt Y < p ∧ (p : ℝ) ≤ Y ∧ (p - 1) ∣ h * lcmUpTo (Real.log Y ^ B₁)) ∧
      Y ^ (θ * (1 - 1 / B₁) - 3 * ε') ≤ P.card := by
    refine ⟨max Yp 1, fun Y hY => ?_⟩
    have hY1 : 1 ≤ Y := le_trans (le_max_right _ _) hY
    obtain ⟨h, hh1, hhY, P, hP, hN⟩ := hYp Y (le_trans (le_max_left _ _) hY)
    refine ⟨h, hh1, ?_, P, hP, hN⟩
    calc (h : ℝ) ≤ Y ^ (1 - θ * (1 - ε')) := hhY
      _ ≤ Y ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)
      _ = Real.sqrt Y := (Real.sqrt_eq_rpow Y).symm
  -- the count at two scales
  obtain ⟨x₀, hx₀⟩ := p244g_glue_poly hGRH a b μ ν' B₁ B₂ γ (θ * (1 - 1 / B₁) - 3 * ε')
    (θ + 1 / 2 - 1 / (2 * b) - ε) ha (by linarith) hb hB₂ hμ0 hμ1 hμa hν'1 hν'a hν'q hqb hB₁ hB₁a hγ0
    hγ1 (by linarith) (by linarith) (by nlinarith) hCtrl hPass
  refine ⟨a, b, haν, hνb, max x₀ 1, fun x hx k hk => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  refine le_trans (Real.rpow_le_rpow_of_exponent_le hx1 ?_) (hx₀ x (le_trans (le_max_left _ _) hx) k hk)
  have hν0 : 0 < nu k x := lt_trans ha hk.1
  have hν1 : nu k x < 1 := lt_trans hk.2 hb
  have h1 := cTheta_le θ (nu k x) hθ0 hν0 hν1
  have h2 : 1 / (2 * b) ≤ 1 / (2 * nu k x) :=
    one_div_le_one_div_of_le (by linarith) (by linarith [hk.2])
  linarith
