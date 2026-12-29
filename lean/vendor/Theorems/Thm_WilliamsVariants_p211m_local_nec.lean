/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `WilliamsVariants.p211m_local_nec`, Prove2Me theorem 8bf61db8-70c4-5e1d-8137-e015292efa7d
  https://prove2.me/theorems/8bf61db8-70c4-5e1d-8137-e015292efa7d
Statement by vincentmele, published 2026-12-24 19:28 UTC.
Proof used: accepted submission 70001f8e-7acf-4552-b4c7-db89c917c80c by vincentmele,
  submitted 2026-12-24 19:30 UTC, accepted 2026-12-24 19:31 UTC;
  its module is `vendor/Proofs/Sol_WilliamsVariants_p211m_local_nec.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-24 19:28 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_WilliamsVariants_p211m_local_nec`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_WilliamsVariants_p211m_local_nec

namespace WilliamsVariants

theorem p211m_local_nec (p n : ℕ) [Fact p.Prime] (hn : 1 ≤ n)
    (h : ∀ M : Matrix (Fin 2) (Fin 2) (ZMod p), (M ^ n).trace = M.trace) :
    ∃ i : ℕ, n % (p ^ 2 - 1) = p ^ i % (p ^ 2 - 1) := by
  p2m_close @P2MRelease.sol_WilliamsVariants_p211m_local_nec

end WilliamsVariants
