import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem lemma_lc_residues (q : ℕ) (hq : 0 < q) (a : ℤ) (ha : Int.gcd a q = 1)
    (h12 : ∃ n : ℤ, n ≡ a [ZMOD q] ∧ n ≡ 1 [ZMOD 12]) :
    ∃ a₁ a₂ : ℤ, Int.gcd a₁ (Nat.lcm q 4) = 1 ∧ Int.gcd a₂ (Nat.lcm q 4) = 1 ∧
      a₁ ≡ 1 [ZMOD 4] ∧ a₂ ≡ 1 [ZMOD 4] ∧
      (∀ ℓ ∈ q.primeFactors, ℓ ≠ 2 → ¬ (ℓ : ℤ) ∣ a₁ + 1 ∧ ¬ (ℓ : ℤ) ∣ a₂ + 1) ∧
      a₁ * a₂ ≡ a [ZMOD q] := by
  sorry

end LarsenShiftedCarmichael
