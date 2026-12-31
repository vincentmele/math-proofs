/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246g_l2_class_exists`, Prove2Me theorem 84011384-6c4f-5f22-852c-4b55b4e9b014
  https://prove2.me/theorems/84011384-6c4f-5f22-852c-4b55b4e9b014
Statement by vincentmele, published 2026-12-29 17:42 UTC.
Proof used: accepted submission 2e5d272b-864c-42f6-bd25-f4753a11e6ad by vincentmele,
  submitted 2026-12-29 17:52 UTC, accepted 2026-12-29 17:53 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246g_l2_class_exists.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-29 17:42 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246g_l2_class_exists`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246g_l2_class_exists

namespace LarsenShiftedCarmichael

theorem p246g_l2_class_exists (d r e : ℕ) (b : ℤ) (hd : 0 < d) (hr : 0 < r) (he : 0 < e)
    (hre : Nat.Coprime r e) (hcop : Int.gcd (b * d + 1) r = 1) :
    ∃ c : ℕ, c < d * r * e ∧ Nat.Coprime c (d * r * e) ∧ ∀ p : ℕ,
      ((p : ℤ) ≡ c [ZMOD ((d * r * e : ℕ) : ℤ)] ↔
        ((p : ℤ) ≡ b * d + 1 [ZMOD ((d * r : ℕ) : ℤ)] ∧ (p : ℤ) ≡ 1 [ZMOD ((d * e : ℕ) : ℤ)])) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246g_l2_class_exists

end LarsenShiftedCarmichael
