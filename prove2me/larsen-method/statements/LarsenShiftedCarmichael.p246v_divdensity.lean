import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem p246v_divdensity (N w : ℕ) (hN : Squarefree N) (hw : 2 * w < N.primeFactors.card)
    (g : ℕ) (hg : g ∣ N) :
    (((Nat.divisors N).filter fun d => d.primeFactors.card = w ∧ g ∣ d).card : ℝ) ≤
      (((Nat.divisors N).filter fun d => d.primeFactors.card = w).card : ℝ) / 2 ^ g.primeFactors.card := by
  sorry

end LarsenShiftedCarmichael
