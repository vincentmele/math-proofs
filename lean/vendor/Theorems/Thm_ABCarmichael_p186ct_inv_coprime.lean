import Mathlib
import Definitions.Def_ABCarmichael
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_p186ct_inv_coprime
open Real Filter
open scoped Topology

namespace ABCarmichael

theorem p186ct_inv_coprime (q N : ℕ) (hq : 1 ≤ q) :
    ((Nat.totient q : ℝ) / q) * ∑ m ∈ Finset.Icc 1 N, (1 / (m : ℝ)) ≤
      ∑ m ∈ (Finset.Icc 1 N).filter (fun m : ℕ => Nat.Coprime m q), (1 / (m : ℝ)) := by
  p2m_close @P2MRelease.sol_ABCarmichael_p186ct_inv_coprime

end ABCarmichael
