import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem p246r_far (Q₀ T : Finset ℕ) (hQ : ∀ q ∈ Q₀, q.Prime) (hT : T ⊆ Q₀) (hs : 1 ≤ T.card)
    (hN : 4 * T.card ^ 2 + 2 * T.card ≤ Q₀.card)
    (χ : DirichletCharacter ℂ (∏ q ∈ T, q))
    (htyp : ‖∑ U ∈ Q₀.powersetCard (2 * T.card), χ ((∏ q ∈ U, q : ℕ) : ZMod (∏ q ∈ T, q))‖ ≤
      (Q₀.card.choose (2 * T.card) : ℝ) / 4)
    (β : ℝ) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧
      ((Q₀ \ T).card : ℝ) ≤ 128 * Real.pi ^ 2 * T.card *
        (Real.logb 4 (16 * Real.pi ^ 2 * T.card) + 1) ^ 2 * η ^ 2 *
        (((Q₀ \ T).filter fun q : ℕ => η ≤
          distNearestInt (Complex.arg (χ (q : ZMod (∏ q ∈ T, q))) / (2 * Real.pi) - β)).card : ℝ) := by
  sorry

end LarsenShiftedCarmichael
