/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichael.p186ct_ap_count`, Prove2Me theorem 79d7a637-5bb9-5d29-98bd-fd4df5cc715c
  https://prove2.me/theorems/79d7a637-5bb9-5d29-98bd-fd4df5cc715c
Statement by vincentmele, published 2026-12-23 07:06 UTC.
Proof used: accepted submission e1888be8-4187-44b6-b5f9-648d108e6cba by vincentmele,
  submitted 2026-12-23 07:07 UTC, accepted 2026-12-23 07:09 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichael_p186ct_ap_count.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-23 07:06 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichael_p186ct_ap_count`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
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
