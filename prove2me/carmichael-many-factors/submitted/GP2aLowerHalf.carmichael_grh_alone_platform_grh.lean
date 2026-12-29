import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2
import Theorems.Thm_GRH_dirichlet_zero_free_bound
import Theorems.Thm_GP2aLowerHalf_carmichael_grh_alone

open GP2aLowerHalf

/-- Theorem 1.3 with the platform's proof of the generalised Riemann hypothesis in place of the hypothesis. -/
theorem solution
    (I : Set ℝ) (hI : IsCompact I) (hIsub : I ⊆ Set.Ioo (1 / 2) 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x → ∀ k : ℕ, nu k x ∈ I →
      x ^ (1 - 1 / (2 * nu k x) - ε) ≤ carmichaelCount k x :=
  carmichael_grh_alone (fun _ _ χ _ h1 h2 => GRH.dirichlet_zero_free_bound χ h1 h2) I hI hIsub ε hε
