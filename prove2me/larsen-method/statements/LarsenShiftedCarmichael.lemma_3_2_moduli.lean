import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem lemma_3_2_moduli (t : ℤ) (ht : Odd t) (htE : ¬ InE t) (c : ℤ) (hc4 : c % 4 = 3)
    (hcK : ∀ ℓ ∈ (Klcm t).primeFactors, ¬ (ℓ : ℤ) ∣ c ∧ ¬ (ℓ : ℤ) ∣ c - 1)
    (hct : ∀ q : ℕ, q.Prime → (q : ℤ) ≡ c [ZMOD (4 * Klcm t : ℕ)] → jacobiSym t q = 1)
    (ι : ℝ) (hι : 0 < ι) :
    (∃ C : ℝ, 0 < C ∧ ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y →
      C * y / Real.log y ^ 3 ≤
        ({q : ℕ | q.Prime ∧ (q : ℝ) ≤ y ∧ (q : ℤ) ≡ c [ZMOD (4 * Klcm t : ℕ)] ∧
          Odd ((q - 1) / 2) ∧ Squarefree ((q - 1) / 2) ∧ 2 ≤ ((q - 1) / 2).primeFactors.card ∧
          ∀ ℓ ∈ ((q - 1) / 2).primeFactors, y ^ ((1 : ℝ) / 6 - ι) ≤ (ℓ : ℝ)}.ncard : ℝ)) ∧
    ∀ q : ℕ, q.Prime → (q : ℤ) ≡ c [ZMOD (4 * Klcm t : ℕ)] →
      jacobiSym t q = 1 ∧ Odd (orderOf (t : ZMod q)) := by
  sorry

end LarsenShiftedCarmichael
