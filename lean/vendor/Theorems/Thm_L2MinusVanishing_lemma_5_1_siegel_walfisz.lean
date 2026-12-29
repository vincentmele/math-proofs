/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `L2MinusVanishing.lemma_5_1_siegel_walfisz`, Prove2Me theorem 8c28f1ed-797c-5a62-964c-d991996bbb38
  https://prove2.me/theorems/8c28f1ed-797c-5a62-964c-d991996bbb38
Statement by vincentmele, published 2026-12-26 20:44 UTC.
Proof used: accepted submission 8aaeb62e-05d1-41f9-9073-53252d9a2b76 by vincentmele,
  submitted 2026-12-27 01:52 UTC, accepted 2026-12-27 02:03 UTC;
  its module is `vendor/Proofs/Sol_L2MinusVanishing_lemma_5_1_siegel_walfisz.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-26 20:44 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_L2MinusVanishing_lemma_5_1_siegel_walfisz`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import P2MRelease.Close
import Proofs.Sol_L2MinusVanishing_lemma_5_1_siegel_walfisz

namespace L2MinusVanishing

theorem lemma_5_1_siegel_walfisz (q : ℕ) (hq : 1 ≤ q) (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x → ∀ a : ℕ, Nat.Coprime a q →
      |∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => n ≡ a [MOD q]), (ArithmeticFunction.vonMangoldt n : ℝ) -
          x / (Nat.totient q : ℝ)| ≤ C * x * Real.log x ^ (-A) := by
  p2m_close @P2MRelease.sol_L2MinusVanishing_lemma_5_1_siegel_walfisz

end L2MinusVanishing
