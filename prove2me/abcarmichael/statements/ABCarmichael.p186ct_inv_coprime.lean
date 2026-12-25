import Mathlib
import Definitions.Def_ABCarmichael
open Real Filter
open scoped Topology

namespace ABCarmichael

theorem p186ct_inv_coprime (q N : ℕ) (hq : 1 ≤ q) :
    ((Nat.totient q : ℝ) / q) * ∑ m ∈ Finset.Icc 1 N, (1 / (m : ℝ)) ≤
      ∑ m ∈ (Finset.Icc 1 N).filter (fun m : ℕ => Nat.Coprime m q), (1 / (m : ℝ)) := by
  sorry

end ABCarmichael
