import Mathlib
import Definitions.Def_ABCarmichael
open Real Filter
open scoped Topology

namespace ABCarmichael

theorem p186cp_final (x α e δ m nn Lp D : ℝ) (k : ℕ) (hx : 1 < x) (he : 0 < e) (hα : 0 ≤ α)
    (hm : 0 < m) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hδe : δ ≤ e / 12)
    (hnn : 0 < nn) (hq : (1 - α - e / 2) * Real.log x ≤ Real.log (nn / m))
    (hLp : 0 < Lp) (hLD : Lp ≤ D)
    (hD : Real.log (2 * D) ≤ e / 4 * m * Real.log x) :
    (x ^ ((1 + 2 * δ) * m)) ^ (1 - α - e) ≤
      (2 : ℝ) ^ k / (2 * Lp) * (nn / m) ^ ((1 - δ) * m) := by
  sorry

end ABCarmichael
