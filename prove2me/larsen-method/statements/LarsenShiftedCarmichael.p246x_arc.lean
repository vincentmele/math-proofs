import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

open Classical in
theorem p246x_arc {G : Type} [CommGroup G] [Fintype G] (ψ : G →* ℂ) (θ : ℝ) (hθ : 0 ≤ θ) :
    (∀ g : G, ψ g ^ (Finset.univ.image ψ).card = 1) ∧
    ((Finset.univ.filter fun g : G => ψ g = 1).card * (Finset.univ.image ψ).card = Fintype.card G) ∧
    (∀ N : ℕ, 0 < N → (∀ g : G, ψ g ^ N = 1) → (Finset.univ.image ψ).card ≤ N) ∧
    ((Finset.univ.filter fun g : G => ∃ φ : ℝ, |φ| ≤ θ ∧ ψ g = Complex.exp (φ * Complex.I)).card : ℝ) *
        ((Finset.univ.image ψ).card : ℝ) ≤
      (Fintype.card G : ℝ) * (((Finset.univ.image ψ).card : ℝ) * θ / Real.pi + 2) := by
  sorry

end LarsenShiftedCarmichael
