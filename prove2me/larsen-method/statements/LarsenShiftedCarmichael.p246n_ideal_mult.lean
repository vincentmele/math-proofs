import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

open NumberField in
theorem p246n_ideal_mult (K : Type) [Field K] [NumberField K] (m n : ℕ) (hmn : m.Coprime n) :
    Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m * n} =
      Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m} * Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} := by
  sorry

end LarsenShiftedCarmichael
