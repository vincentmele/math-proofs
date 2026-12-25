import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
open ABCarmichael

namespace ABCarmichaelOmega

theorem p212d_size_integral {k : ℕ} (P' : Finset ℕ) (qs : Fin k → ℕ) (ρ : ℝ) (L : ℕ)
    (ϑ : DirichletCharacter ℂ L) (R : ℕ) :
    (∫ θ in (0 : ℝ)..1, phase (-(R : ℝ) * θ) *
        ((∏ p ∈ P', ((ρ : ℂ) * (ϑ (p : ZMod L) * phase θ) + ((1 - ρ : ℝ) : ℂ))) *
          ∏ j, ((1 + ϑ ((qs j : ℕ) : ZMod L) * phase θ) / 2))) =
      ∑ B ∈ P'.powerset, ∑ K ∈ (Finset.univ : Finset (Fin k)).powerset,
        if B.card + K.card = R then
          ((ρ ^ B.card * (1 - ρ) ^ (P'.card - B.card) * (1 / 2 : ℝ) ^ k : ℝ) : ℂ) *
            ϑ ((((∏ p ∈ B, p) * ∏ j ∈ K, qs j : ℕ)) : ZMod L)
        else 0 := by
  sorry

end ABCarmichaelOmega
