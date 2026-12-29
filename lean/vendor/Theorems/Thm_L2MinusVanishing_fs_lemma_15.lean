/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `L2MinusVanishing.fs_lemma_15`, Prove2Me theorem 1f58a4fd-3683-5d2e-8ecd-d793b1c453a8
  https://prove2.me/theorems/1f58a4fd-3683-5d2e-8ecd-d793b1c453a8
Statement by vincentmele, published 2026-12-26 20:03 UTC.
Proof used: accepted submission 73584f84-d692-4499-86fe-9543611634da by vincentmele,
  submitted 2026-12-27 02:17 UTC, accepted 2026-12-27 02:20 UTC;
  its module is `vendor/Proofs/Sol_L2MinusVanishing_fs_lemma_15.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-26 20:03 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_L2MinusVanishing_fs_lemma_15`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import P2MRelease.Close
import Proofs.Sol_L2MinusVanishing_fs_lemma_15

namespace L2MinusVanishing

theorem fs_lemma_15 (n p : ℕ) (hn : IsOddComposite n) (hp : p.Prime) (hpn : p ∣ n) :
    (LmMinus n p : ℚ) =
      (1 / 2) * ((Nat.gcd (Nat.gcd (p ^ 2 - 1) (n ^ 2 - 1)) ((n : ℤ) - p).natAbs : ℚ) -
        Nat.gcd (n - 1) (p - 1)) := by
  p2m_close @P2MRelease.sol_L2MinusVanishing_fs_lemma_15

end L2MinusVanishing
