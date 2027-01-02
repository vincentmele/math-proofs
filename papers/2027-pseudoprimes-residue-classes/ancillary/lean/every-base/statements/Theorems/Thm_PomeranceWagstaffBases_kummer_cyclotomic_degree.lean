import Mathlib

namespace PomeranceWagstaffBases

theorem kummer_cyclotomic_degree (n ℓ a : ℕ) (hn : 0 < n) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (hℓn : ℓ ∣ n) (ha : ∀ b : ℕ, b ^ ℓ ≠ a) (K : Type*) [Field K] [NumberField K]
    [Polynomial.IsSplittingField ℚ K
      ((Polynomial.X ^ n - 1) * (Polynomial.X ^ ℓ - Polynomial.C (a : ℚ)))] :
    Module.finrank ℚ K = ℓ * n.totient := by
  sorry

end PomeranceWagstaffBases
