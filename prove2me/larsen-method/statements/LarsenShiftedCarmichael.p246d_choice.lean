import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

open Classical in
theorem p246d_choice {ι κ : Type} (C : Finset ι) (J : ℕ) (hJ : J ≤ C.card) (s : Finset κ) (K : κ → Finset ι)
    (hK : ∀ k ∈ s, ((C ∩ K k).card : ℝ) ≤ (C.card : ℝ) / 4) :
    (((C.powersetCard J).filter fun T => ∃ k ∈ s, (J : ℝ) / 2 < ((T ∩ K k).card : ℝ)).card : ℝ) ≤
      (s.card : ℝ) * Real.exp (-(J : ℝ) / 16) * ((C.powersetCard J).card : ℝ) := by
  sorry

end LarsenShiftedCarmichael
