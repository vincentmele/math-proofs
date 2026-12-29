/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `L2MinusVanishing.lemma_6_1_key_step`, Prove2Me theorem 9713b39a-30ff-525f-bd8c-66db8691a954
  https://prove2.me/theorems/9713b39a-30ff-525f-bd8c-66db8691a954
Statement by vincentmele, published 2026-12-27 02:50 UTC.
Proof used: accepted submission e871cb80-2647-4257-a5de-71cae129a781 by vincentmele,
  submitted 2026-12-27 03:22 UTC, accepted 2026-12-27 03:23 UTC;
  its module is `vendor/Proofs/Sol_L2MinusVanishing_lemma_6_1_key_step.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 02:50 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_L2MinusVanishing_lemma_6_1_key_step`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import Definitions.Def_L2MinusVanishingV2
import P2MRelease.Close
import Proofs.Sol_L2MinusVanishing_lemma_6_1_key_step

namespace L2MinusVanishing

theorem lemma_6_1_key_step :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ n p : ℕ, 1 < n → ¬ n.Prime → n % 12 = 1 → L2minus n ≠ 0 →
      p ∈ Sprime x (R0 x n) → p ∣ n → ∃ ℓ : ℕ, ℓ.Prime ∧ y1 x < ℓ ∧ ℓ ∣ n + 1 ∧ ℓ ∣ p ^ 2 - 1 := by
  p2m_close @P2MRelease.sol_L2MinusVanishing_lemma_6_1_key_step

end L2MinusVanishing
