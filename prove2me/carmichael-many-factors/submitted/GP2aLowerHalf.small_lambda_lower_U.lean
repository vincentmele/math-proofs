import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2
import Theorems.Thm_GP2aLowerHalf_compactness_uniform_general
import Theorems.Thm_GP2aLowerHalf_p244h_flat_u_near_point

open GP2aLowerHalf

/-- Corollary 1.10(ii): the step near a point for `C♭` under GRH and Hypothesis U, and the general compactness lemma. -/
theorem solution (hGRH : ABCarmichael.GRHStatement) (hU : HypothesisU) (β : ℝ) (hβ : 0 < β)
    (I : Set ℝ) (hI : IsCompact I) (hIsub : I ⊆ Set.Ioo (1 / 2) 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x → ∀ k : ℕ, nu k x ∈ I →
      x ^ (nu k x - ε) ≤ carmichaelCountFlat k x β := by
  refine compactness_uniform_general (fun k x => carmichaelCountFlat k x β) I hI (fun ν => ν) ?_ ε hε
  intro ν₀ hν₀ ε' hε'
  obtain ⟨a, b, ha, hb, x₀, hx₀⟩ := p244h_flat_u_near_point hGRH hU β hβ ν₀ (hIsub hν₀) ε' hε'
  exact ⟨a, b, ha, hb, x₀, fun x hx k hk => hx₀ x hx k hk.1⟩
