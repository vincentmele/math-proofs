import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

open Classical in
theorem lemma_4_8_davenport {A : Type} [CommGroup A] [Fintype A] (lam : ℕ) (hlam : 2 ≤ lam)
    (hA : (Monoid.exponent A : ℝ) * (2 + Real.log (Fintype.card A)) ≤ (lam : ℝ) ^ 2) :
    (∀ (n : ℕ), lam ^ 2 ≤ n → ∀ s : Fin n → A, ∃ I : Finset (Fin n), I.Nonempty ∧ ∏ i ∈ I, s i = 1) ∧
    (∀ (n : ℕ), 2 * lam ^ 2 ≤ n → ∀ s : Fin n → A,
      (2 : ℝ) ^ n / (n : ℝ) ^ (lam ^ 2 + 1) ≤
        ((((Finset.univ : Finset (Fin n)).powerset.filter fun I => ∏ i ∈ I, s i = 1).card : ℕ) : ℝ)) := by
  sorry

end LarsenShiftedCarmichael
