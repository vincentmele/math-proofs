/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `L2MinusVanishing.lemma_4_8_key_step`, Prove2Me theorem de1a978f-0031-5130-9d11-3441f50c4ae8
  https://prove2.me/theorems/de1a978f-0031-5130-9d11-3441f50c4ae8
Statement by vincentmele, published 2026-12-26 20:43 UTC.
Proof used: accepted submission aa3dfe0a-b811-474e-9368-cf7a8f78d031 by vincentmele,
  submitted 2026-12-27 02:29 UTC, accepted 2026-12-27 02:29 UTC;
  its module is `vendor/Proofs/Sol_L2MinusVanishing_lemma_4_8_key_step.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-26 20:43 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_L2MinusVanishing_lemma_4_8_key_step`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import P2MRelease.Close
import Proofs.Sol_L2MinusVanishing_lemma_4_8_key_step

namespace L2MinusVanishing

theorem lemma_4_8_key_step :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ n p : ℕ, 1 < n → ¬ n.Prime → n % 12 = 1 → L2minus n ≠ 0 →
      p ∈ Qset x → p ∣ n → ∃ ℓ : ℕ, ℓ.Prime ∧ Bpar x ≤ ℓ ∧ ℓ ∣ n + 1 ∧ ℓ ∣ p ^ 2 - 1 := by
  p2m_close @P2MRelease.sol_L2MinusVanishing_lemma_4_8_key_step

end L2MinusVanishing
