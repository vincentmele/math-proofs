import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

open NumberField in
theorem p246n_discr (s p p' : ℕ) (hs : s.Prime) (hp : p.Prime) (hp' : p'.Prime) (hpp' : p ≠ p')
    (hps : p ≠ s) (hp's : p' ≠ s) (F : Type) [Field F] [NumberField F] (hF : Module.finrank ℚ F = s)
    (α : F) (hα : α ^ s = ((p * p' ^ (s - 1) : ℕ) : F)) :
    |(discr F : ℝ)| ≤ (s : ℝ) ^ s * ((p : ℝ) * p') ^ (s - 1) := by
  sorry

end LarsenShiftedCarmichael
