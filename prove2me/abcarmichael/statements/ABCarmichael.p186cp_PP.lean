import Mathlib
import Definitions.Def_ABCarmichael
open Real Filter
open scoped Topology

namespace ABCarmichael

theorem p186cp_PP (c : ℕ) (a : ℤ) (X : ℝ) (hX : 1 < X) (P : Finset ℕ) {k : ℕ}
    (qs : Fin k → ℕ) (hPp : ∀ p ∈ P, p.Prime)
    (hP : ∀ p ∈ P, Real.sqrt X < p)
    (hq : ∀ j, 0 < (c : ℤ) * qs j - a ∧ (((c : ℤ) * qs j - a : ℤ) : ℝ) ≤ X ^ ((3 : ℝ) / 2)) :
    (P \ P.filter (fun p => ∀ j, p ≠ qs j ∧ ¬ ((p : ℤ) ∣ (c : ℤ) * qs j - a))).card ≤ 4 * k := by
  sorry

end ABCarmichael
