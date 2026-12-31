import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

open Classical in
theorem p246n_local_sum (ℓ s : ℕ) (hℓ : ℓ.Prime) (hs : 0 < s) (a b : ℕ) :
    ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ ℓ)).filter (fun χ => χ ≠ 1 ∧ χ ^ s = 1),
        χ (a : ZMod ℓ) * (starRingEnd ℂ) (χ (b : ZMod ℓ)) =
      (Nat.card {z : ZMod ℓ // z ^ s = (a : ZMod ℓ) * (b : ZMod ℓ) ^ (s - 1)} : ℂ) - 1 := by
  sorry

end LarsenShiftedCarmichael
