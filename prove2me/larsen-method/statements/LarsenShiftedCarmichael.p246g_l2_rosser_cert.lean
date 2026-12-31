import Mathlib
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_FiniteWeights

namespace LarsenShiftedCarmichael

theorem p246g_l2_rosser_cert (P D : ℕ) (hP : Squarefree P) (hD : ∀ p ∈ P.primeFactors, p < D) :
    MathlibNt.SieveTheory.LinearSieve.IsLowerMoebiusOn P
      (MathlibNt.SieveTheory.LinearSieve.lowerRosserWeight P D) := by
  sorry

end LarsenShiftedCarmichael
