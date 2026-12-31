/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.lemma_4_11_scales`, Prove2Me theorem 10842019-33f0-5f7b-9a82-8966ab2879a4
  https://prove2.me/theorems/10842019-33f0-5f7b-9a82-8966ab2879a4
Statement by vincentmele, published 2026-12-29 18:21 UTC.
Proof used: accepted submission 2baa2a0c-6201-4d5c-b736-123a93936966 by vincentmele,
  submitted 2026-12-29 19:05 UTC, accepted 2026-12-29 19:06 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_lemma_4_11_scales.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-29 18:21 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_lemma_4_11_scales`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_lemma_4_11_scales

namespace LarsenShiftedCarmichael

theorem lemma_4_11_scales (c : ℝ) (hc : 0 < c) (S : Set ℝ) (cnt : ℝ → ℝ) (hmono : Monotone cnt)
    (hdense : ∀ η : ℝ, 0 < η → ∃ X₁ : ℝ, ∀ X : ℝ, X₁ ≤ X →
      ∃ s ∈ S, 1 < s ∧ s ≤ X ∧ Real.log X ≤ (1 + η) * Real.log s)
    (hcount : ∀ ε : ℝ, 0 < ε → ∃ s₁ : ℝ, ∀ s ∈ S, s₁ ≤ s → s ^ (c - ε) < cnt s) :
    ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → X ^ (c - ε) < cnt X := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_lemma_4_11_scales

end LarsenShiftedCarmichael
