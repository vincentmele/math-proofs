/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `GP2aLowerHalf.below_half_near_point`, Prove2Me theorem 5c8e6b08-a72b-5274-8baa-2dc08e656389
  https://prove2.me/theorems/5c8e6b08-a72b-5274-8baa-2dc08e656389
Submission d0ed5f62-65de-4e7d-8389-2198ec0a533d by vincentmele,
  submitted 2026-12-27 14:10 UTC, accepted 2026-12-27 14:13 UTC.
Statement by vincentmele, published 2026-12-27 02:21 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 14:13 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_GP2aLowerHalf_below_half_near_point`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2
import Theorems.Thm_GP2aLowerHalf_hypothesisU_VS_all
import Theorems.Thm_GP2aLowerHalf_p244g_par_below
import Theorems.Thm_GP2aLowerHalf_p244g_glue_poly

open GP2aLowerHalf

/-- A supply `𝒮(Y, (log Y)^B)` from `VS(B)`, in the form the two-scale count takes (multiplier `h = 1`). -/
private lemma supply_of_VS (B c : ℝ) (hVS : VS B) (hc : 0 < c) :
    ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y → ∃ h : ℕ, 1 ≤ h ∧ (h : ℝ) ≤ Real.sqrt Y ∧ (h : ℝ) ≤ Y ∧ ∃ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ Real.sqrt Y < p ∧ (p : ℝ) ≤ Y ∧ (p - 1) ∣ h * lcmUpTo (Real.log Y ^ B)) ∧
      Y ^ (1 - 1 / B - c) ≤ P.card := by
  obtain ⟨Yc, hYc⟩ := hVS c hc
  refine ⟨max Yc 1, fun Y hY => ⟨1, le_rfl, ?_, ?_, supply Y (Real.log Y ^ B), ?_, ?_⟩⟩
  · have : (1 : ℝ) ≤ Y := le_trans (le_max_right _ _) hY
    rw [Nat.cast_one, Real.one_le_sqrt]; exact this
  · rw [Nat.cast_one]; exact le_trans (le_max_right _ _) hY
  · intro p hp
    unfold supply at hp
    rw [Finset.mem_filter] at hp
    obtain ⟨-, hpp, hps, hpY, hpd⟩ := hp
    exact ⟨hpp, hps, hpY, by rw [one_mul]; exact hpd⟩
  · exact hYc Y (le_trans (le_max_left _ _) hY)

/-- Theorem 1.8 near a point `ν₀ ∈ (1/3, 1/2]`: two scales with the supplies `𝒮(Y, (log Y)^B)` of Hypothesis U. -/
theorem _root_.P2MRelease.sol_GP2aLowerHalf_below_half_near_point (hGRH : ABCarmichael.GRHStatement) (hU : HypothesisU)
    (ν₀ : ℝ) (hν₀ : ν₀ ∈ Set.Ioc (1 / 3) (1 / 2)) (ε : ℝ) (hε : 0 < ε) :
    ∃ a b : ℝ, a < ν₀ ∧ ν₀ < b ∧ ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ k : ℕ, nu k x ∈ Set.Ioo a b →
      x ^ ((3 * nu k x - 1) / (2 * nu k x) - ε) ≤ carmichaelCount k x := by
  obtain ⟨a, b, μ, ν', B₁, B₂, ha, haν, hνb, hb, hB₂, hμ0, hμ1, hμa, hν'1, hν'a, hν'q, hqb, hB₁, hB₁a,
    hexp⟩ := p244g_par_below ν₀ hν₀ ε hε
  have hB₂0 : 0 < B₂ := by linarith
  have hB₁0 : 0 < B₁ := by linarith
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = (1 / 2 - 1 / B₂) / 4 := ⟨_, rfl⟩
  have hiB₂ : 1 / B₂ < 1 / 2 := by rw [div_lt_div_iff₀ hB₂0 (by norm_num)]; linarith
  have hγ0 : 0 < γ := by rw [hγ]; linarith
  have hγ1 : γ ≤ 1 / 4 := by
    have : 0 < 1 / B₂ := by positivity
    rw [hγ]; linarith
  have hiB₁ : 1 / B₁ < 1 := by rw [div_lt_one hB₁0]; exact hB₁
  have hiB₁0 : 0 < 1 / B₁ := by positivity
  obtain ⟨ε', hε'⟩ : ∃ e : ℝ, e = min (min γ (ε / 2)) ((1 - 1 / B₁) / 2) := ⟨_, rfl⟩
  have hε'0 : 0 < ε' := by rw [hε']; exact lt_min (lt_min hγ0 (by linarith)) (by linarith)
  have hε'1 : ε' ≤ ε / 2 := by rw [hε']; exact le_trans (min_le_left _ _) (min_le_right _ _)
  have hε'2 : ε' ≤ (1 - 1 / B₁) / 2 := by rw [hε']; exact min_le_right _ _
  -- the two supplies, from `VS(B₂)` and `VS(B₁)` (Proposition 5.3)
  obtain ⟨Yc, hYc⟩ := supply_of_VS B₂ γ (hypothesisU_VS_all hU B₂ (by linarith)) hγ0
  obtain ⟨Yp, hYp⟩ := supply_of_VS B₁ ε' (hypothesisU_VS_all hU B₁ hB₁) hε'0
  have hCtrl : ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y → ∃ h : ℕ, 1 ≤ h ∧ (h : ℝ) ≤ Y ∧ ∃ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ Real.sqrt Y < p ∧ (p : ℝ) ≤ Y ∧ (p - 1) ∣ h * lcmUpTo (Real.log Y ^ B₂)) ∧
      Y ^ (1 / 2 + 3 * γ) ≤ P.card := by
    refine ⟨Yc, fun Y hY => ?_⟩
    obtain ⟨h, hh1, -, hhY, P, hP, hN⟩ := hYc Y hY
    refine ⟨h, hh1, hhY, P, hP, ?_⟩
    have e : 1 - 1 / B₂ - γ = 1 / 2 + 3 * γ := by rw [hγ]; ring
    rwa [e] at hN
  have hPass : ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y → ∃ h : ℕ, 1 ≤ h ∧ (h : ℝ) ≤ Real.sqrt Y ∧ ∃ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ Real.sqrt Y < p ∧ (p : ℝ) ≤ Y ∧ (p - 1) ∣ h * lcmUpTo (Real.log Y ^ B₁)) ∧
      Y ^ (1 - 1 / B₁ - ε') ≤ P.card := by
    refine ⟨Yp, fun Y hY => ?_⟩
    obtain ⟨h, hh1, hhs, -, P, hP, hN⟩ := hYp Y hY
    exact ⟨h, hh1, hhs, P, hP, hN⟩
  -- the count at two scales
  obtain ⟨x₀, hx₀⟩ := p244g_glue_poly hGRH a b μ ν' B₁ B₂ γ (1 - 1 / B₁ - ε') ((3 * b - 1) / (2 * b) - ε)
    ha (by linarith) hb hB₂ hμ0 hμ1 hμa hν'1 hν'a hν'q hqb hB₁ hB₁a hγ0 hγ1 (by linarith) (by linarith)
    (by linarith) hCtrl hPass
  refine ⟨a, b, haν, hνb, max x₀ 1, fun x hx k hk => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  refine le_trans (Real.rpow_le_rpow_of_exponent_le hx1 ?_) (hx₀ x (le_trans (le_max_left _ _) hx) k hk)
  -- `(3ν − 1)/(2ν)` increases with `ν`
  have hν0 : 0 < nu k x := lt_trans ha hk.1
  have hb0 : 0 < b := by linarith
  have h1 : (3 * nu k x - 1) / (2 * nu k x) ≤ (3 * b - 1) / (2 * b) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [hk.2]
  linarith
