/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `GP2aLowerHalf.hierarchy_one_scale_near_point`, Prove2Me theorem bdf5a6e1-4721-502c-8195-6a868acfbce5
  https://prove2.me/theorems/bdf5a6e1-4721-502c-8195-6a868acfbce5
Submission 690419b8-fe36-425c-890a-239235c3b3eb by vincentmele,
  submitted 2026-12-27 13:59 UTC, accepted 2026-12-27 14:02 UTC.
Statement by vincentmele, published 2026-12-27 02:28 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 14:02 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_GP2aLowerHalf_hierarchy_one_scale_near_point`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2
import Theorems.Thm_GP2aLowerHalf_one_scale_level

open GP2aLowerHalf

/-- Theorem 1.6 near a point `ν₀ > 1/(2θ)` (one scale): Lemma 8.4 at one `B` with `2θ/(2θ−1) < B < 1/(1−ν₀)`,
on a compact neighbourhood of `ν₀`. -/
theorem _root_.P2MRelease.sol_GP2aLowerHalf_hierarchy_one_scale_near_point (hGRH : ABCarmichael.GRHStatement) (θ : ℝ) (hθ₀ : 1 / 2 < θ)
    (hθ₁ : θ < 1) (hAP : ∀ B : ℝ, 2 * θ < B → APStarB θ B)
    (ν₀ : ℝ) (hν₀ : ν₀ ∈ Set.Ioo (1 / (2 * θ)) 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ a b : ℝ, a < ν₀ ∧ ν₀ < b ∧ ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ k : ℕ, nu k x ∈ Set.Ioo a b →
      x ^ (θ * nu k x - ε) ≤ carmichaelCount k x := by
  obtain ⟨hν₁, hν₂⟩ := hν₀
  have hθpos : 0 < θ := by linarith
  have h2θ : 0 < 2 * θ := by linarith
  have hεθ : 0 < ε / (3 * θ) := by positivity
  have hεθ' : θ * (ε / (3 * θ)) = ε / 3 := by field_simp
  -- the level `t = 1 − 1/B`, strictly between `max(1/(2θ), ν₀ − ε/(3θ))` and `ν₀`
  set m : ℝ := max (1 / (2 * θ)) (ν₀ - ε / (3 * θ)) with hm
  have hmν : m < ν₀ := max_lt hν₁ (by linarith)
  set t : ℝ := (m + ν₀) / 2 with ht
  have hut : 1 / (2 * θ) < t := by
    have : 1 / (2 * θ) ≤ m := le_max_left _ _
    linarith
  have htν : t < ν₀ := by linarith
  have htlow : ν₀ - ε / (3 * θ) ≤ t := by
    have : ν₀ - ε / (3 * θ) ≤ m := le_max_right _ _
    linarith
  have hθt : 1 / 2 < θ * t := by
    have h1 : θ * (1 / (2 * θ)) = 1 / 2 := by field_simp
    have h2 : θ * (1 / (2 * θ)) < θ * t := mul_lt_mul_of_pos_left hut hθpos
    linarith
  have ht1 : t < 1 := by linarith
  have ht0 : 0 < t := by
    have : 0 < 1 / (2 * θ) := by positivity
    linarith
  have h1t : 0 < 1 - t := by linarith
  set B : ℝ := 1 / (1 - t) with hB
  have hBt : 1 - 1 / B = t := by rw [hB, one_div_one_div]; ring
  have hB1 : 1 < B := by rw [hB, lt_one_div (by norm_num) h1t]; linarith
  have hθB : 1 / 2 < θ * (1 - 1 / B) := by rw [hBt]; exact hθt
  have h2θB : 2 * θ < B := by
    rw [hB, lt_one_div h2θ h1t]
    -- `1 − t < 1/(2θ)`: from `2θ t > 1 > 2θ − 1`
    have h3 : 2 * θ * t > 1 := by nlinarith
    rw [lt_div_iff₀ h2θ]
    nlinarith
  -- the neighbourhood `[ν₀ − r, ν₀ + r] ⊂ (t, 1)` on which `θν ≤ θν₀ + ε/3`
  set r : ℝ := min (min ((ν₀ - t) / 2) ((1 - ν₀) / 2)) (ε / (3 * θ)) with hr
  have hr0 : 0 < r := lt_min (lt_min (by linarith) (by linarith)) hεθ
  have hr1 : r ≤ (ν₀ - t) / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hr2 : r ≤ (1 - ν₀) / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hr3 : r ≤ ε / (3 * θ) := min_le_right _ _
  have hIsub : Set.Icc (ν₀ - r) (ν₀ + r) ⊆ Set.Ioo (1 - 1 / B) 1 := by
    intro ν hν
    rw [hBt]
    exact ⟨by linarith [hν.1], by linarith [hν.2]⟩
  obtain ⟨x₁, hx₁⟩ := one_scale_level hGRH θ B hθ₀ hθ₁ hB1 hθB (hAP B h2θB)
    (Set.Icc (ν₀ - r) (ν₀ + r)) isCompact_Icc hIsub (ε / 3) (by linarith)
  refine ⟨ν₀ - r, ν₀ + r, by linarith, by linarith, max x₁ 1, fun x hx k hk => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  have hmain := hx₁ x (le_trans (le_max_left _ _) hx) k ⟨hk.1.le, hk.2.le⟩
  refine le_trans (Real.rpow_le_rpow_of_exponent_le hx1 ?_) hmain
  rw [hBt]
  have hνb : θ * nu k x ≤ θ * (ν₀ + r) := mul_le_mul_of_nonneg_left hk.2.le hθpos.le
  have hθr : θ * r ≤ ε / 3 := by
    have := mul_le_mul_of_nonneg_left hr3 hθpos.le
    linarith
  have hθt' : θ * (ν₀ - ε / (3 * θ)) ≤ θ * t := mul_le_mul_of_nonneg_left htlow hθpos.le
  nlinarith
