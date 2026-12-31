import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

open PowerSeries in
theorem p246n_eu_local (s : ℕ) (hs : 3 ≤ s) (g : ℕ) (d : Fin g → ℕ) (hd : ∀ i, 1 ≤ d i) (hds : ∑ i, d i ≤ s)
    (φ : ℝ) (hφ : -1 ≤ φ ∧ φ ≤ (s : ℝ) - 1) (x : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ 3 / 5) (K : ℕ) :
    (∑ k ∈ Finset.range (K + 1), |coeff k ((1 + C φ * X) * (∏ i, (1 - X ^ d i)) * PowerSeries.mk 1)| * x ^ k ≤
        Real.exp (2 * s)) ∧
    (φ = ((Finset.univ.filter fun i => d i = 1).card : ℝ) - 1 →
      (∑ k ∈ Finset.range (K + 1), |coeff k ((1 + C φ * X) * (∏ i, (1 - X ^ d i)) * PowerSeries.mk 1)| *
          x ^ k ≤ Real.exp (3 * s * x)) ∧
      (2 * s * x ≤ 1 → ∑ k ∈ Finset.range (K + 1),
          |coeff k ((1 + C φ * X) * (∏ i, (1 - X ^ d i)) * PowerSeries.mk 1)| * x ^ k ≤
            Real.exp (5 * s ^ 2 * x ^ 2))) := by
  sorry

end LarsenShiftedCarmichael
