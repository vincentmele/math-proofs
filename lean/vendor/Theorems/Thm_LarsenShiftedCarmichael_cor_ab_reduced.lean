/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.cor_ab_reduced`, Prove2Me theorem ed7cee5c-caef-5e35-a48e-4fdc2e54944c
  https://prove2.me/theorems/ed7cee5c-caef-5e35-a48e-4fdc2e54944c
Statement by vincentmele, published 2026-12-31 02:24 UTC.
Proof used: accepted submission 0aac4ac4-7d1c-4dcb-aa4c-257d7567eef5 by vincentmele,
  submitted 2026-12-31 03:02 UTC, accepted 2026-12-31 03:10 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_cor_ab_reduced.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-31 02:24 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_cor_ab_reduced`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelAB
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_cor_ab_reduced

namespace LarsenShiftedCarmichael

theorem cor_ab_reduced (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : Odd b) :
    (∀ (m : ℕ), 0 < m → ∀ (r : ℤ), Int.gcd r m = 1 →
      ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → x ^ ((1 : ℝ) / 108 - ε) < (abCountAP a b r m x : ℝ)) ↔
    ((a = 1 ∧ (b ≡ 1 [ZMOD 12] ∨ b ≡ 11 [ZMOD 12])) ∨ (a = -1 ∧ b ≡ 11 [ZMOD 12])) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_cor_ab_reduced

end LarsenShiftedCarmichael
