import Mathlib

namespace ABCarmichaelOmega

theorem p217b_lower (n k : ℕ) (hsq : Squarefree n) (hk : n.primeFactors.card = k) :
    ∑ i ∈ Finset.range k, Real.log ((Nat.nth Nat.Prime i : ℕ) : ℝ) ≤ Real.log (n : ℝ) := by
  sorry

end ABCarmichaelOmega
