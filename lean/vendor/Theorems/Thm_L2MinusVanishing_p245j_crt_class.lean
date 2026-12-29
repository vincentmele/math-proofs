/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `L2MinusVanishing.p245j_crt_class`, Prove2Me theorem 1cb0cddd-5806-5eb0-9cd1-7d232dbe6d73
  https://prove2.me/theorems/1cb0cddd-5806-5eb0-9cd1-7d232dbe6d73
Statement by vincentmele, published 2026-12-27 03:06 UTC.
Proof used: accepted submission 644db50b-6595-4ac4-a665-ac4ff2cd5a0b by vincentmele,
  submitted 2026-12-27 03:19 UTC, accepted 2026-12-27 03:20 UTC;
  its module is `vendor/Proofs/Sol_L2MinusVanishing_p245j_crt_class.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 03:06 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_L2MinusVanishing_p245j_crt_class`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import Definitions.Def_L2MinusVanishingV2
import P2MRelease.Close
import Proofs.Sol_L2MinusVanishing_p245j_crt_class

namespace L2MinusVanishing

theorem p245j_crt_class (w : ℝ) (hw : 5 ≤ w) (n : ℕ) (hn : Nat.Coprime n (Mw w)) :
    ∃ c : ℕ, Nat.Coprime c (Mw w) ∧ ∀ P : ℕ, P ≡ c [MOD Mw w] → InAw w (n * P) := by
  p2m_close @P2MRelease.sol_L2MinusVanishing_p245j_crt_class

end L2MinusVanishing
