/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `WilliamsVariants.p211m_suff`, Prove2Me theorem 6be3100b-436a-5a7b-9fbf-a90e711b0ecd
  https://prove2.me/theorems/6be3100b-436a-5a7b-9fbf-a90e711b0ecd
Statement by vincentmele, published 2026-12-24 19:29 UTC.
Proof used: accepted submission e9aa1ca9-161e-4df0-8502-00732405763f by vincentmele,
  submitted 2026-12-24 19:32 UTC, accepted 2026-12-24 19:33 UTC;
  its module is `vendor/Proofs/Sol_WilliamsVariants_p211m_suff.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-24 19:29 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_WilliamsVariants_p211m_suff`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ShuniaWilliams
import P2MRelease.Close
import Proofs.Sol_WilliamsVariants_p211m_suff

namespace WilliamsVariants

theorem p211m_suff (n : ℕ) (hn : 2 ≤ n) (h : n.Prime ∨ ShuniaWilliams.IsCarmichaelOfOrder 2 n) :
    ∀ A : Matrix (Fin 2) (Fin 2) ℤ,
      ((A ^ n).charpoly).map (Int.castRingHom (ZMod n)) =
        (A.charpoly).map (Int.castRingHom (ZMod n)) := by
  p2m_close @P2MRelease.sol_WilliamsVariants_p211m_suff

end WilliamsVariants
