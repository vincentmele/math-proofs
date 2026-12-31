/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.thm_ab_iff`, Prove2Me theorem 45719194-2e50-5e00-b75e-f22734efee4f
  https://prove2.me/theorems/45719194-2e50-5e00-b75e-f22734efee4f
Statement by vincentmele, published 2026-12-31 02:22 UTC.
Proof used: accepted submission 3714b1d3-7627-4c12-8a50-5996d07a928a by vincentmele,
  submitted 2026-12-31 02:58 UTC, accepted 2026-12-31 03:10 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_thm_ab_iff.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-31 02:22 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_thm_ab_iff`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelAB
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_thm_ab_iff

namespace LarsenShiftedCarmichael

theorem thm_ab_iff (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : Odd b) (m : ℕ) (hm : 0 < m) (r : ℤ) :
    ((∃ n : ℕ, ABCarmichael.IsABCarmichael a b n ∧ Int.gcd n b = 1 ∧ (n : ℤ) ≡ r [ZMOD m]) ↔
      IsABCompatible a b r m) ∧
    (IsABCompatible a b r m ↔
      ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → x ^ ((1 : ℝ) / 108 - ε) < (abCountAP a b r m x : ℝ)) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_thm_ab_iff

end LarsenShiftedCarmichael
