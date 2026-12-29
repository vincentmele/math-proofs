/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `GP2aLowerHalf.carmichael_hierarchy`, Prove2Me theorem 4bdef3b5-19be-5daa-8468-0afcd9173a48
  https://prove2.me/theorems/4bdef3b5-19be-5daa-8468-0afcd9173a48
Submission 2dd493c6-8b47-40c0-b2a4-7f586ed34beb by vincentmele,
  submitted 2026-12-27 14:16 UTC, accepted 2026-12-27 14:19 UTC.
Statement by vincentmele, published 2026-12-27 02:27 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 14:19 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_GP2aLowerHalf_carmichael_hierarchy`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2
import Theorems.Thm_GP2aLowerHalf_compactness_uniform
import Theorems.Thm_GP2aLowerHalf_hierarchy_one_scale_near_point
import Theorems.Thm_GP2aLowerHalf_hierarchy_two_scales_near_point

open GP2aLowerHalf

/-- Theorem 1.6: part (i) from the one-scale and two-scale steps near a point, part (ii) from the one-scale step,
each with the compactness lemma. -/
theorem _root_.P2MRelease.sol_GP2aLowerHalf_carmichael_hierarchy (hGRH : ABCarmichael.GRHStatement) (θ : ℝ) (hθ₀ : 1 / 2 < θ) (hθ₁ : θ < 1) :
    (APStar θ → ∀ I : Set ℝ, IsCompact I → I ⊆ Set.Ioo (1 / (1 + 2 * θ)) 1 → ∀ ε : ℝ, 0 < ε →
      ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x → ∀ k : ℕ, nu k x ∈ I →
        x ^ (cTheta θ (nu k x) - ε) ≤ carmichaelCount k x) ∧
    ((∀ B : ℝ, 2 * θ < B → APStarB θ B) → ∀ I : Set ℝ, IsCompact I → I ⊆ Set.Ioo (1 / (2 * θ)) 1 →
      ∀ ε : ℝ, 0 < ε → ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x → ∀ k : ℕ, nu k x ∈ I →
        x ^ (cTheta θ (nu k x) - ε) ≤ carmichaelCount k x) := by
  have hθ : 0 < θ := by linarith
  have key1 : (∀ B : ℝ, 2 * θ < B → APStarB θ B) → ∀ ν₀ ∈ Set.Ioo (1 / (2 * θ)) 1, ∀ ε : ℝ, 0 < ε →
      ∃ a b : ℝ, a < ν₀ ∧ ν₀ < b ∧ ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ k : ℕ, nu k x ∈ Set.Ioo a b →
        x ^ (cTheta θ (nu k x) - ε) ≤ carmichaelCount k x := by
    intro hAP ν₀ hν₀ ε hε
    obtain ⟨a, b, ha, hb, x₀, hx₀⟩ := hierarchy_one_scale_near_point hGRH θ hθ₀ hθ₁ hAP ν₀ hν₀ ε hε
    refine ⟨max a (1 / (2 * θ)), b, max_lt ha hν₀.1, hb, x₀, fun x hx k hk => ?_⟩
    have hk1 : nu k x ∈ Set.Ioo a b := ⟨lt_of_le_of_lt (le_max_left _ _) hk.1, hk.2⟩
    have hc : cTheta θ (nu k x) = θ * nu k x := by
      unfold cTheta
      rw [if_pos (le_of_lt (lt_of_le_of_lt (le_max_right _ _) hk.1))]
    rw [hc]
    exact hx₀ x hx k hk1
  constructor
  · intro hAP I hI hIsub ε hε
    have hAP2 : ∀ B : ℝ, 2 * θ < B → APStarB θ B := fun B hB => hAP B (by linarith)
    refine compactness_uniform I hI (cTheta θ) ?_ ε hε
    intro ν₀ hν₀ ε' hε'
    have hν := hIsub hν₀
    by_cases h : 1 / (2 * θ) < ν₀
    · obtain ⟨a, b, ha, hb, x₀, hx₀⟩ := key1 hAP2 ν₀ ⟨h, hν.2⟩ ε' hε'
      exact ⟨a, b, ha, hb, x₀, fun x hx k hk => hx₀ x hx k hk.1⟩
    · obtain ⟨a, b, ha, hb, x₀, hx₀⟩ :=
        hierarchy_two_scales_near_point hGRH θ hθ₀ hθ₁ hAP ν₀ ⟨hν.1, not_lt.1 h⟩ ε' hε'
      exact ⟨a, b, ha, hb, x₀, fun x hx k hk => hx₀ x hx k hk.1⟩
  · intro hAP I hI hIsub ε hε
    refine compactness_uniform I hI (cTheta θ) ?_ ε hε
    intro ν₀ hν₀ ε' hε'
    obtain ⟨a, b, ha, hb, x₀, hx₀⟩ := key1 hAP ν₀ (hIsub hν₀) ε' hε'
    exact ⟨a, b, ha, hb, x₀, fun x hx k hk => hx₀ x hx k hk.1⟩
