/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichael.p186ct_inv_coprime`, Prove2Me theorem 9d989072-c00a-5e5e-b93a-7afe658fbbb0
  https://prove2.me/theorems/9d989072-c00a-5e5e-b93a-7afe658fbbb0
Statement by vincentmele, published 2026-12-23 07:06 UTC.
Proof used: accepted submission d534c979-954a-40fa-969c-37393fe3e82e by vincentmele,
  submitted 2026-12-23 07:09 UTC, accepted 2026-12-23 07:10 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichael_p186ct_inv_coprime.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-23 07:06 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichael_p186ct_inv_coprime`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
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
