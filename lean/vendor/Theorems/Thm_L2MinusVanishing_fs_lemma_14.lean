/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `L2MinusVanishing.fs_lemma_14`, Prove2Me theorem 88558f87-8dc9-5c00-a630-fb59bba43e4e
  https://prove2.me/theorems/88558f87-8dc9-5c00-a630-fb59bba43e4e
Statement by vincentmele, published 2026-12-26 20:02 UTC.
Proof used: accepted submission 1f5ba041-4ed6-43c9-985a-187d93b6328d by vincentmele,
  submitted 2026-12-27 02:12 UTC, accepted 2026-12-27 02:14 UTC;
  its module is `vendor/Proofs/Sol_L2MinusVanishing_fs_lemma_14.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-26 20:02 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_L2MinusVanishing_fs_lemma_14`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import P2MRelease.Close
import Proofs.Sol_L2MinusVanishing_fs_lemma_14

namespace L2MinusVanishing

theorem fs_lemma_14 (n p : ℕ) (hn : IsOddComposite n) (hp : p.Prime) (hpn : p ∣ n) :
    (LmPlus n p : ℚ) = (1 / 2) * ((Nat.gcd (n ^ 2 - 1) (p - 1) : ℚ) - Nat.gcd (n - 1) (p - 1)) := by
  p2m_close @P2MRelease.sol_L2MinusVanishing_fs_lemma_14

end L2MinusVanishing
