import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem p246v_badcount (N w : ℕ) (hN : Squarefree N) (hodd : ¬ 2 ∣ N)
    (hw : 2 * w < N.primeFactors.card) (P : ℝ) (hP : 1 < P)
    (hNP : ∀ p ∈ N.primeFactors, (p : ℝ) ≤ P) (q : ℕ) (hq : 1 ≤ q) (L : ℝ) (hL : 1 ≤ L) :
    ((((Nat.divisors N).filter fun d => d.primeFactors.card = w).filter
        fun d => 2 * (q : ℝ) / L < (Nat.gcd q (2 * d) : ℝ)).card : ℝ) ≤
      L * (((Nat.divisors N).filter fun d => d.primeFactors.card = w).card : ℝ) *
        (1 / 2 : ℝ) ^ (Real.log (q / L) / Real.log P) := by
  sorry

end LarsenShiftedCarmichael
