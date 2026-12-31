import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem p246n_tau_sum (j : ℕ) (Q : ℝ) (hQ : 1 ≤ Q) :
    ∑ q ∈ (Finset.Icc 1 ⌊Q⌋₊).filter Squarefree, (j : ℝ) ^ q.primeFactors.card ≤
      Q * (1 + Real.log Q) ^ j := by
  sorry

end LarsenShiftedCarmichael
