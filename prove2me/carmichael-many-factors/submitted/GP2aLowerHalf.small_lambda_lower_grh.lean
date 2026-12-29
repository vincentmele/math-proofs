import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2
import Theorems.Thm_GP2aLowerHalf_compactness_uniform_general
import Theorems.Thm_GP2aLowerHalf_grh_alone_near_point

open GP2aLowerHalf

/-- Corollary 1.10(iii): the step near a point of Theorem 1.3 (valid for every `β > 0`) and the general compactness lemma. -/
theorem solution (hGRH : ABCarmichael.GRHStatement) (β : ℝ) (hβ : 0 < β)
    (I : Set ℝ) (hI : IsCompact I) (hIsub : I ⊆ Set.Ioo (1 / 2) 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x → ∀ k : ℕ, nu k x ∈ I →
      x ^ (1 - 1 / (2 * nu k x) - ε) ≤ carmichaelCountFlat k x β := by
  refine compactness_uniform_general (fun k x => carmichaelCountFlat k x β) I hI (fun ν => 1 - 1 / (2 * ν)) ?_ ε hε
  intro ν₀ hν₀ ε' hε'
  obtain ⟨a, b, ha, hb, x₀, hx₀⟩ := grh_alone_near_point hGRH ν₀ (hIsub hν₀) ε' hε' β hβ
  exact ⟨a, b, ha, hb, x₀, fun x hx k hk => hx₀ x hx k hk.1⟩
