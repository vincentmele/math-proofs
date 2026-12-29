/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `WilliamsVariants.p211m_local_frob`, Prove2Me theorem 3d1953db-f950-5496-9240-1342839a03a0
  https://prove2.me/theorems/3d1953db-f950-5496-9240-1342839a03a0
Statement by vincentmele, published 2026-12-24 19:28 UTC.
Proof used: accepted submission 1728ad35-f56e-4d48-b15f-115d0c1e968c by vincentmele,
  submitted 2026-12-24 19:29 UTC, accepted 2026-12-24 19:30 UTC;
  its module is `vendor/Proofs/Sol_WilliamsVariants_p211m_local_frob.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-24 19:28 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_WilliamsVariants_p211m_local_frob`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_WilliamsVariants_p211m_local_frob

namespace WilliamsVariants

theorem p211m_local_frob (p n : ℕ) [Fact p.Prime] (hn : 1 ≤ n)
    (h : ∃ i : ℕ, n % (p ^ 2 - 1) = p ^ i % (p ^ 2 - 1))
    (M : Matrix (Fin 2) (Fin 2) (ZMod p)) : (M ^ n).charpoly = M.charpoly := by
  p2m_close @P2MRelease.sol_WilliamsVariants_p211m_local_frob

end WilliamsVariants
