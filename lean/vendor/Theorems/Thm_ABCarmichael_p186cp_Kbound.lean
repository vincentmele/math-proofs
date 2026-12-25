import Mathlib
import Definitions.Def_ABCarmichael
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_p186cp_Kbound
open Real Filter
open scoped Topology

namespace ABCarmichael

theorem p186cp_Kbound (x e₁ : ℝ) (hx : 1 < x) (hl : 1 ≤ Real.log x) (he₁ : 0 < e₁) (N : ℝ)
    (hN : x ^ (1 - e₁) ≤ N) (k : ℕ) (hk : 3 * (Real.log 1620 + e₁ * Real.log x) ≤ k) :
    3 / 2 * (15 * x / ((1 / 3 : ℝ) ^ 2 * N * Real.log x)) * (0.71 : ℝ) ^ k ≤ 1 / 8 := by
  p2m_close @P2MRelease.sol_ABCarmichael_p186cp_Kbound

end ABCarmichael
