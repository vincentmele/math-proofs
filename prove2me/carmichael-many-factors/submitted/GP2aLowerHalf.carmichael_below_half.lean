import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2
import Theorems.Thm_GP2aLowerHalf_compactness_uniform
import Theorems.Thm_GP2aLowerHalf_below_half_near_point

open GP2aLowerHalf

/-- Theorem 1.8: from the step near a point and the compactness lemma. -/
theorem solution (hGRH : ABCarmichael.GRHStatement) (hU : HypothesisU)
    (I : Set ℝ) (hI : IsCompact I) (hIsub : I ⊆ Set.Ioc (1 / 3) (1 / 2)) (ε : ℝ) (hε : 0 < ε) :
    ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x → ∀ k : ℕ, nu k x ∈ I →
      x ^ ((3 * nu k x - 1) / (2 * nu k x) - ε) ≤ carmichaelCount k x := by
  refine compactness_uniform I hI (fun ν => (3 * ν - 1) / (2 * ν)) ?_ ε hε
  intro ν₀ hν₀ ε' hε'
  obtain ⟨a, b, ha, hb, x₀, hx₀⟩ := below_half_near_point hGRH hU ν₀ (hIsub hν₀) ε' hε'
  exact ⟨a, b, ha, hb, x₀, fun x hx k hk => hx₀ x hx k hk.1⟩
