/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246k_class_minus`, Prove2Me theorem 722d66dc-8190-5a4b-a85a-bfdb5bdf0488
  https://prove2.me/theorems/722d66dc-8190-5a4b-a85a-bfdb5bdf0488
Statement by vincentmele, published 2026-12-29 21:06 UTC.
Proof used: accepted submission c71103c5-d03d-4b86-8a24-1f773eeb8d93 by vincentmele,
  submitted 2026-12-29 21:07 UTC, accepted 2026-12-29 21:08 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246k_class_minus.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-29 21:06 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246k_class_minus`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246k_class_minus

namespace LarsenShiftedCarmichael

theorem p246k_class_minus (d r e : ℕ) (b : ℤ) (hd : 0 < d) (hr : 0 < r) (he : 0 < e)
    (hre : Nat.Coprime r e) (hcop : Int.gcd (b * d - 1) r = 1) :
    ∃ c : ℕ, c < d * r * e ∧ Nat.Coprime c (d * r * e) ∧ ∀ p : ℕ,
      ((p : ℤ) ≡ c [ZMOD ((d * r * e : ℕ) : ℤ)] ↔
        ((p : ℤ) ≡ b * d - 1 [ZMOD ((d * r : ℕ) : ℤ)] ∧ (p : ℤ) ≡ -1 [ZMOD ((d * e : ℕ) : ℤ)])) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246k_class_minus

end LarsenShiftedCarmichael
