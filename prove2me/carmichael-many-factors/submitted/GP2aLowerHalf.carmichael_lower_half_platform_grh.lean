import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Theorems.Thm_GP2aLowerHalf_carmichael_lower_half
import Theorems.Thm_GRH_dirichlet_zero_free_bound

open GP2aLowerHalf

theorem solution (hU : HypothesisU)
    (I : Set ℝ) (hI : IsCompact I) (hIsub : I ⊆ Set.Ioo (1 / 2) 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x → ∀ k : ℕ, nu k x ∈ I →
      x ^ (nu k x - ε) ≤ carmichaelCount k x :=
  carmichael_lower_half (fun _ _ χ _ h1 h2 => GRH.dirichlet_zero_free_bound χ h1 h2) hU I hI hIsub ε hε

