import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

open NumberField in
theorem p246n_ideal_local (K : Type) [Field K] [NumberField K] (ℓ : ℕ) (hℓ : ℓ.Prime) :
    ∃ (g : ℕ) (d : Fin g → ℕ), (∀ i, 1 ≤ d i) ∧ ∑ i, d i ≤ Module.finrank ℚ K ∧
      ∀ k : ℕ, Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = ℓ ^ k} =
        Nat.card {e : Fin g → ℕ // ∑ i, e i * d i = k} := by
  sorry

end LarsenShiftedCarmichael
