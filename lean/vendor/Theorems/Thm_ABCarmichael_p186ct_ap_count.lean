import Mathlib
import Definitions.Def_ABCarmichael
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_p186ct_ap_count
open Real Filter
open scoped Topology

namespace ABCarmichael

theorem p186ct_ap_count (q : ℕ) (j : ℤ) (d : ℕ) (t z : ℝ) (hq : 1 ≤ q) (hd : 1 ≤ d)
    (hdq : Nat.Coprime d q) (ht : 0 ≤ t) (hz : 0 ≤ z) :
    |(((Finset.Ioc ⌊t⌋₊ ⌊t + z⌋₊).filter
        (fun n : ℕ => (n : ℤ) ≡ j [ZMOD q] ∧ d ∣ n)).card : ℝ) - z / ((q : ℝ) * d)| ≤ 2 := by
  p2m_close @P2MRelease.sol_ABCarmichael_p186ct_ap_count

end ABCarmichael
