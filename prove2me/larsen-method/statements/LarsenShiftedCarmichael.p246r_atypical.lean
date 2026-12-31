import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

open Classical in
theorem p246r_atypical (Q₀ : Finset ℕ) (hQ : ∀ q ∈ Q₀, q.Prime) (y : ℝ) (hy : 1 ≤ y)
    (hQy : ∀ q ∈ Q₀, (q : ℝ) ≤ y) (s : ℕ) :
    (((Finset.Icc 1 ⌊y ^ s⌋₊).filter (fun n => ∃ χ : DirichletCharacter ℂ n, χ.IsPrimitive ∧
        (Q₀.card.choose (2 * s) : ℝ) / 4 <
          ‖∑ U ∈ Q₀.powersetCard (2 * s), χ ((∏ q ∈ U, q : ℕ) : ZMod n)‖)).card : ℝ) *
      (Q₀.card.choose (2 * s) : ℝ) ≤ 240 * y ^ (2 * s) := by
  sorry

end LarsenShiftedCarmichael
