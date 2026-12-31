import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

open NumberField nonZeroDivisors in
theorem p246n_hsl (K : Type) [Field K] [NumberField K] (hK : 2 ≤ Module.finrank ℚ K) (x : ℝ) (hx : 0 < x) :
    |(Nat.card {I : (Ideal (𝓞 K))⁰ // ((Ideal.absNorm (I : Ideal (𝓞 K)) : ℕ) : ℝ) ≤ x} : ℝ) -
        dedekindZeta_residue K * x| ≤
      ((Module.finrank ℚ K : ℝ) + 1) ^ (29 * ((Module.finrank ℚ K : ℝ) + 1)) *
        |(discr K : ℝ)| ^ (1 / ((Module.finrank ℚ K : ℝ) + 1)) *
        Real.log |(discr K : ℝ)| ^ Module.finrank ℚ K *
        x ^ (1 - 2 / ((Module.finrank ℚ K : ℝ) + 1)) := by
  sorry

end LarsenShiftedCarmichael
