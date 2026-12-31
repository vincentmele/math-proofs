import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem p246n_offdiag : ∃ A c : ℝ, 0 < A ∧ 0 < c ∧
    ∀ s p p' : ℕ, s.Prime → 3 ≤ s → p.Prime → p'.Prime → p ≠ p' → p ≠ s → p' ≠ s → ∀ Q : ℝ, 16 ≤ Q →
      |∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (if Squarefree q then
          ∏ ℓ ∈ q.primeFactors, ((Nat.card {z : ZMod ℓ // z ^ s = ((p * p' ^ (s - 1) : ℕ) : ZMod ℓ)} : ℝ) - 1)
          else 0)| ≤
        Q * Real.exp (A * (s + 1) * Real.log (s + Real.log Q + Real.log (p * p'))) *
          (Real.exp (-c * Real.sqrt (Real.log Q)) + (p * p' : ℝ) * Q ^ (-1 / ((s : ℝ) + 1)) +
            Q ^ (-1 / (2 * ((s : ℝ) + 1)))) := by
  sorry

end LarsenShiftedCarmichael
