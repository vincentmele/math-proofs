import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2

namespace GP2aLowerHalf

theorem p244i_mid_range (x t s : ℝ) (k : ℕ) (hx : 1 < x) (ht : 0 < t) :
    ({n : ℕ | ABCarmichael.IsABCarmichael 1 1 n ∧ n.primeFactors.card = k ∧ (n : ℝ) ≤ x ∧
        x ^ t ≤ (n : ℝ) ∧ ∀ p : ℕ, p.Prime → p ∣ n → (p : ℝ) ≤ x ^ s}.ncard : ℝ) ≤
      x ^ (t + s) + x ^ (1 - t) *
        ∑ m ∈ (Finset.Icc 1 ⌊x ^ (t + s)⌋₊).filter
          (fun m => Squarefree m ∧ m.primeFactors.card ≤ k), (1 : ℝ) / (carmLambda m : ℝ) := by
  sorry

end GP2aLowerHalf
