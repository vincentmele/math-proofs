/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.cor_lc_divisor`, Prove2Me theorem 0ab3e862-fd9c-52cf-a207-8bb819181f1b
  https://prove2.me/theorems/0ab3e862-fd9c-52cf-a207-8bb819181f1b
Statement by vincentmele, published 2026-12-30 19:03 UTC.
Proof used: accepted submission 0b3bfcd9-294e-4818-a794-318d361231ab by vincentmele,
  submitted 2026-12-30 20:05 UTC, accepted 2026-12-30 20:07 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_cor_lc_divisor.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 19:03 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_cor_lc_divisor`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelLC
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_cor_lc_divisor

namespace LarsenShiftedCarmichael

theorem cor_lc_divisor (d : ℕ) (hd : 0 < d) (hsq : Squarefree d)
    (hcop : Nat.Coprime d (2 * lambdaA (-1) d)) (ε : ℝ) (hε : 0 < ε) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → x ^ ((1 : ℝ) / 108 - ε) < (lcCountAP 0 d x : ℝ) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_cor_lc_divisor

end LarsenShiftedCarmichael
