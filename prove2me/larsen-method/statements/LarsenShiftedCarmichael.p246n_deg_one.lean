import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

open NumberField Polynomial in
theorem p246n_deg_one (s m ℓ : ℕ) (hℓ : ℓ.Prime) (hℓsm : ¬ ℓ ∣ s * m)
    (hirr : Irreducible (X ^ s - C (m : ℚ))) (F : Type) [Field F] [NumberField F]
    (hF : Module.finrank ℚ F = s) (α : F) (hα : α ^ s = m) :
    Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = ℓ} = Nat.card {z : ZMod ℓ // z ^ s = (m : ZMod ℓ)} := by
  sorry

end LarsenShiftedCarmichael
