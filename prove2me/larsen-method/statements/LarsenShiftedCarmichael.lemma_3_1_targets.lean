import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem lemma_3_1_targets (t : ℤ) (ht : Odd t) :
    (∀ q : ℕ, q.Prime → q % 4 = 3 → ¬ (q : ℤ) ∣ t →
      (Odd (orderOf (t : ZMod q)) ↔ jacobiSym t q = 1) ∧
      jacobiSym t q =
        Int.sign t * ∏ ℓ ∈ (sqf t).primeFactors, (-1 : ℤ) ^ ((ℓ - 1) / 2) * jacobiSym q ℓ ∧
      (q % 3 = 2 →
        (InE t → jacobiSym t q = -1) ∧ ((∃ s : ℤ, t = s ^ 2 ∨ t = 3 * s ^ 2) → jacobiSym t q = 1))) ∧
    (¬ InE t → ∃ c : ℤ, c % 4 = 3 ∧
      (∀ ℓ ∈ (Klcm t).primeFactors, ¬ (ℓ : ℤ) ∣ c ∧ ¬ (ℓ : ℤ) ∣ c - 1) ∧
      ∀ q : ℕ, q.Prime → (q : ℤ) ≡ c [ZMOD (4 * Klcm t : ℕ)] → jacobiSym t q = 1) ∧
    (InE t → ∀ q : ℕ, q.Prime → q % 4 = 3 → q % 3 = 2 → ¬ (q : ℤ) ∣ t →
      ¬ Odd (orderOf (t : ZMod q))) ∧
    (¬ InE t → ∃ c : ℤ, c % 4 = 3 ∧
      (∀ ℓ ∈ (Klcm t).primeFactors, ¬ (ℓ : ℤ) ∣ c ∧ ¬ (ℓ : ℤ) ∣ c - 1) ∧
      ∀ q : ℕ, q.Prime → (q : ℤ) ≡ c [ZMOD (4 * Klcm t : ℕ)] → Odd (orderOf (t : ZMod q))) := by
  sorry

end LarsenShiftedCarmichael
