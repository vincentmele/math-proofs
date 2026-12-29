/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `L2MinusVanishing.lemma_4_4_brun_titchmarsh`, Prove2Me theorem fe24d97a-df52-5459-bad7-64d01a79633d
  https://prove2.me/theorems/fe24d97a-df52-5459-bad7-64d01a79633d
Statement by vincentmele, published 2026-12-26 20:36 UTC.
Proof used: accepted submission 43cc8b11-f3b0-4fda-941e-211dbe5c934b by vincentmele,
  submitted 2026-12-27 01:52 UTC, accepted 2026-12-27 01:57 UTC;
  its module is `vendor/Proofs/Sol_L2MinusVanishing_lemma_4_4_brun_titchmarsh.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-26 20:36 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_L2MinusVanishing_lemma_4_4_brun_titchmarsh`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import P2MRelease.Close
import Proofs.Sol_L2MinusVanishing_lemma_4_4_brun_titchmarsh

namespace L2MinusVanishing

theorem lemma_4_4_brun_titchmarsh (k : ℕ) (l : ℤ) (x : ℝ) (hk : 1 ≤ k) (hkx : (k : ℝ) < x)
    (hkl : IsCoprime (k : ℤ) l) :
    (piAP x k l : ℝ) < 3 * x / ((Nat.totient k : ℝ) * Real.log (x / k)) := by
  p2m_close @P2MRelease.sol_L2MinusVanishing_lemma_4_4_brun_titchmarsh

end L2MinusVanishing
