import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem p246r_lemma_7_4 (Q₀ T : Finset ℕ) (hQ : ∀ q ∈ Q₀, q.Prime) (hT : T ⊆ Q₀) (hs : 1 ≤ T.card)
    (hN : 4 * T.card ^ 2 + 2 * T.card ≤ Q₀.card)
    (χ : DirichletCharacter ℂ (∏ q ∈ T, q))
    (htyp : ‖∑ U ∈ Q₀.powersetCard (2 * T.card), χ ((∏ q ∈ U, q : ℕ) : ZMod (∏ q ∈ T, q))‖ ≤
      (Q₀.card.choose (2 * T.card) : ℝ) / 4)
    (β : ℝ) :
    ((Q₀ \ T).card : ℝ) ≤ 8 * Real.pi ^ 2 * T.card *
      ∑ q ∈ Q₀ \ T, distNearestInt (Complex.arg (χ (q : ZMod (∏ q ∈ T, q))) / (2 * Real.pi) - β) ^ 2 := by
  sorry

end LarsenShiftedCarmichael
