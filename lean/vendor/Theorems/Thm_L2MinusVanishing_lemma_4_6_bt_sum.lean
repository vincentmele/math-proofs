/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `L2MinusVanishing.lemma_4_6_bt_sum`, Prove2Me theorem b47c383e-2cee-52e9-ab48-62585e3ffa6e
  https://prove2.me/theorems/b47c383e-2cee-52e9-ab48-62585e3ffa6e
Statement by vincentmele, published 2026-12-26 20:41 UTC.
Proof used: accepted submission bb6e09f1-24d0-472f-81fa-4664e7f3ee93 by vincentmele,
  submitted 2026-12-27 01:52 UTC, accepted 2026-12-27 01:57 UTC;
  its module is `vendor/Proofs/Sol_L2MinusVanishing_lemma_4_6_bt_sum.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-26 20:41 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_L2MinusVanishing_lemma_4_6_bt_sum`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import P2MRelease.Close
import Proofs.Sol_L2MinusVanishing_lemma_4_6_bt_sum

namespace L2MinusVanishing

theorem lemma_4_6_bt_sum (ℓ : ℕ) (hℓ : ℓ.Prime) (h5 : 5 ≤ ℓ) (y : ℝ) (hy : 3 ≤ y) :
    ∑ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter (fun p : ℕ => p.Prime ∧ (p % ℓ = 1 ∨ p % ℓ = ℓ - 1)), (1 : ℝ) / p ≤
      12 * (2 + Real.log ℓ + Real.log (Real.log y)) / ((ℓ : ℝ) - 1) := by
  p2m_close @P2MRelease.sol_L2MinusVanishing_lemma_4_6_bt_sum

end L2MinusVanishing
