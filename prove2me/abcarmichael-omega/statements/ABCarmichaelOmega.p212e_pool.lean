import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
open ABCarmichael

namespace ABCarmichaelOmega

theorem p212e_pool (P : Finset ℕ) (hP : P.Nonempty) (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2)
    (x : Σ f : ℕ, DirichletCharacter ℂ f) :
    ContinuousOn (poolWeight P ρ x) (Set.Icc 0 1) ∧ (∀ θ : ℝ, 0 ≤ poolWeight P ρ x θ) ∧
      (∫ θ in (0 : ℝ)..1, poolWeight P ρ x θ) ≤
        Real.sqrt (Real.pi / (8 * ρ * (1 - ρ) * P.card)) := by
  sorry

end ABCarmichaelOmega
