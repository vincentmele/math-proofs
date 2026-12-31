import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem p246n_hyperbola (g a : ℕ → ℝ) (X D : ℝ) (hD : 1 ≤ D) (hDX : D ≤ X) :
    ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ∑ x ∈ n.divisorsAntidiagonal, g x.1 * a x.2 =
      ∑ d ∈ Finset.Icc 1 ⌊D⌋₊, g d * ∑ m ∈ Finset.Icc 1 ⌊X / d⌋₊, a m +
        ∑ m ∈ Finset.Icc 1 ⌊X / D⌋₊, a m * ∑ d ∈ Finset.Icc 1 ⌊X / m⌋₊, g d -
        (∑ d ∈ Finset.Icc 1 ⌊D⌋₊, g d) * ∑ m ∈ Finset.Icc 1 ⌊X / D⌋₊, a m := by
  sorry

end LarsenShiftedCarmichael
