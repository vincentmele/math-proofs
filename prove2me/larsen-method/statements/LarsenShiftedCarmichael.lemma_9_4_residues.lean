import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem lemma_9_4_residues (q : ℕ) (hq : 0 < q) (a : ℤ) (ha : Int.gcd a q = 1)
    (h12 : ∃ n : ℤ, n ≡ a [ZMOD q] ∧ (n ≡ 1 [ZMOD 12] ∨ n ≡ 11 [ZMOD 12])) :
    ∃ k : ℕ, (k = 2 ∨ k = 3) ∧ ∃ as : Fin k → ℤ,
      (∀ i, Int.gcd (as i) (Nat.lcm q 4) = 1 ∧ as i ≡ 3 [ZMOD 4] ∧
        ∀ ℓ ∈ q.primeFactors, ℓ ≠ 2 → ¬ (ℓ : ℤ) ∣ as i - 1) ∧
      (∏ i, as i) ≡ a [ZMOD q] := by
  sorry

end LarsenShiftedCarmichael
