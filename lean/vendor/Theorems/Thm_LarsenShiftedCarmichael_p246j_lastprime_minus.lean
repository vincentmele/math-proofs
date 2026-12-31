/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246j_lastprime_minus`, Prove2Me theorem a6fbbe2b-b803-5905-ad05-20eff1f2aaf4
  https://prove2.me/theorems/a6fbbe2b-b803-5905-ad05-20eff1f2aaf4
Statement by vincentmele, published 2026-12-30 18:02 UTC.
Proof used: accepted submission abb81cfc-857d-4dc5-a112-91d11bf83ac6 by vincentmele,
  submitted 2026-12-30 18:18 UTC, accepted 2026-12-30 18:26 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246j_lastprime_minus.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 18:02 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246j_lastprime_minus`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246j_lastprime_minus

namespace LarsenShiftedCarmichael

theorem p246j_lastprime_minus (v : ℤ) (hv : Squarefree v) (hv1 : v ≠ 1) (W : ℕ) (hW : 0 < W)
    (hWv : 8 * v ∣ (W : ℤ)) (c : ℕ) (hcW : Nat.Coprime c W) (hc4 : c % 4 = 1)
    (hcc : Nat.Coprime ((c + 1) / 2) (W / 2)) (hj : jacobiSym v ((c + 1) / 2) = 1) (N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ N < p ∧ p ≡ c [MOD W] ∧
      ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ (p + 1) / 2 → jacobiSym v ℓ = 1 := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246j_lastprime_minus

end LarsenShiftedCarmichael
