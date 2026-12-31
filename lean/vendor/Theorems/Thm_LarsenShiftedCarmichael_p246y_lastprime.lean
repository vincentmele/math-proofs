/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246y_lastprime`, Prove2Me theorem 9f26b33e-be00-581a-88bc-f8e07f9613fc
  https://prove2.me/theorems/9f26b33e-be00-581a-88bc-f8e07f9613fc
Statement by vincentmele, published 2026-12-29 23:00 UTC.
Proof used: accepted submission 085adca1-e338-4976-83dc-c22231d3c657 by vincentmele,
  submitted 2026-12-29 23:04 UTC, accepted 2026-12-29 23:37 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246y_lastprime.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-29 23:00 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246y_lastprime`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246y_lastprime

namespace LarsenShiftedCarmichael

theorem p246y_lastprime (v : ℤ) (hv : Squarefree v) (hv1 : v ≠ 1) (W : ℕ) (hW : 0 < W)
    (hWv : 8 * v ∣ (W : ℤ)) (c : ℕ) (hcW : Nat.Coprime c W) (hc4 : c % 4 = 3)
    (hcc : Nat.Coprime ((c - 1) / 2) (W / 2)) (hj : jacobiSym v ((c - 1) / 2) = 1) (N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ N < p ∧ p ≡ c [MOD W] ∧
      ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ (p - 1) / 2 → jacobiSym v ℓ = 1 := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246y_lastprime

end LarsenShiftedCarmichael
