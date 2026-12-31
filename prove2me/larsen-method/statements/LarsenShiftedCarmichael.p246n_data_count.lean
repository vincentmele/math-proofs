import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

open Classical in
theorem p246n_data_count (s w : ℕ) (hs : 0 < s) (z Y : ℝ) (hz : 0 < z) (hY : 0 ≤ Y) (ℓ₀ : ℕ)
    (S : ((ℓ : ℕ) → DirichletCharacter ℂ ℓ) → Finset ℕ) (𝒴 : Finset ((ℓ : ℕ) → DirichletCharacter ℂ ℓ))
    (h𝒴 : ∀ ψ ∈ 𝒴, (∀ ℓ ∈ S ψ, ℓ.Prime ∧ z < ℓ ∧ ψ ℓ ^ s = 1) ∧ (∀ ℓ ∉ S ψ, ψ ℓ = 1) ∧
      (S ψ).card ≤ w ∧ ((∏ ℓ ∈ S ψ, ℓ : ℕ) : ℝ) < Y) :
    ((𝒴.filter fun ψ => ℓ₀ ∈ S ψ).card : ℝ) ≤ (s : ℝ) ^ w * (Y / z) := by
  sorry

end LarsenShiftedCarmichael
