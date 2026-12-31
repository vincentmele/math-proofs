/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246b_transfer`, Prove2Me theorem e6ef4c1f-f98c-5bf2-8cc7-b514f187752b
  https://prove2.me/theorems/e6ef4c1f-f98c-5bf2-8cc7-b514f187752b
Statement by vincentmele, published 2026-12-28 01:06 UTC.
Proof used: accepted submission 4932ba75-0ff6-4425-86ad-f1670d5c3fa6 by vincentmele,
  submitted 2026-12-28 01:10 UTC, accepted 2026-12-28 01:11 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246b_transfer.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-28 01:06 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246b_transfer`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246b_transfer

namespace LarsenShiftedCarmichael

theorem p246b_transfer (P : ℕ) (hP : 0 < P) (S T : ℝ → Set ℕ)
    (hS : ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ y : ℝ, x₀ ≤ y →
      y ^ ((1 : ℝ) / 108 - ε) < ((S y).ncard : ℝ))
    (hSb : ∀ y : ℝ, ∀ N ∈ S y, (N : ℝ) ≤ y)
    (hTb : ∀ x : ℝ, ∀ n ∈ T x, (n : ℝ) ≤ x)
    (hmap : ∀ y : ℝ, ∀ N ∈ S y, N ≠ 1 → P * N ∈ T (P * y)) (ε : ℝ) (hε : 0 < ε) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → x ^ ((1 : ℝ) / 108 - ε) < ((T x).ncard : ℝ) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246b_transfer

end LarsenShiftedCarmichael
