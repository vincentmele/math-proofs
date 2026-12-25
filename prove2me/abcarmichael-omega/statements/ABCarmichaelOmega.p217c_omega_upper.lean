import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
open ABCarmichael

namespace ABCarmichaelOmega

theorem p217c_omega_upper (X : ℝ) (hX : 0 ≤ X) (k : ℕ) (hk : 1 ≤ k) :
    ({n : ℕ | (n : ℝ) ≤ X ∧ k ≤ n.primeFactors.card}.ncard : ℝ) * (k.factorial : ℝ) ≤
      X * (∑ p ∈ (Finset.range (⌊X⌋₊ + 1)).filter Nat.Prime, (1 : ℝ) / p) ^ k := by
  sorry

end ABCarmichaelOmega
