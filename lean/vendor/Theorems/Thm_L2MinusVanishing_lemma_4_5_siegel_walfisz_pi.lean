/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `L2MinusVanishing.lemma_4_5_siegel_walfisz_pi`, Prove2Me theorem f2cb597b-8fe4-5030-9b2c-cbbb6b9c678c
  https://prove2.me/theorems/f2cb597b-8fe4-5030-9b2c-cbbb6b9c678c
Statement by vincentmele, published 2026-12-27 02:45 UTC.
Proof used: accepted submission 284c5dfd-0a9e-4b3d-8722-e4db1cb03b73 by vincentmele,
  submitted 2026-12-27 03:15 UTC, accepted 2026-12-27 03:17 UTC;
  its module is `vendor/Proofs/Sol_L2MinusVanishing_lemma_4_5_siegel_walfisz_pi.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 02:45 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_L2MinusVanishing_lemma_4_5_siegel_walfisz_pi`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import P2MRelease.Close
import Proofs.Sol_L2MinusVanishing_lemma_4_5_siegel_walfisz_pi

namespace L2MinusVanishing

theorem lemma_4_5_siegel_walfisz_pi (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, ∀ (q : ℕ) (x : ℝ) (a : ℤ), 1 ≤ q → 2 ≤ x → IsCoprime a (q : ℤ) →
      |(piAP x q a : ℝ) - li x / (Nat.totient q : ℝ)| ≤ C * x / Real.log x ^ A := by
  p2m_close @P2MRelease.sol_L2MinusVanishing_lemma_4_5_siegel_walfisz_pi

end L2MinusVanishing
