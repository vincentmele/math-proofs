import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

open Classical in
theorem p246r_atysum (y : ℝ) (hy : 1 ≤ y) (Q₀ : Finset ℕ) (hQ : ∀ q ∈ Q₀, q.Prime ∧ (q : ℝ) ≤ y)
    (m : ℕ) (π₃ r : ℝ) (hπ₃ : 0 ≤ π₃) (hm : 4 * m ≤ Q₀.card)
    (hr : 16 * (m : ℝ) ^ 2 * y ^ 2 * π₃ ≤ r * (Q₀.card : ℝ) ^ 2) (hr0 : 0 ≤ r) (hr2 : r ≤ 1 / 2) :
    ∑ T ∈ Q₀.powerset.filter (fun T => 1 ≤ T.card ∧ T.card ≤ m ∧
        ∃ χ : DirichletCharacter ℂ (∏ q ∈ T, q), χ.IsPrimitive ∧
          (Q₀.card.choose (2 * T.card) : ℝ) / 4 <
            ‖∑ U ∈ Q₀.powersetCard (2 * T.card), χ ((∏ q ∈ U, q : ℕ) : ZMod (∏ q ∈ T, q))‖),
      π₃ ^ T.card ≤ 480 * r := by
  sorry

end LarsenShiftedCarmichael
