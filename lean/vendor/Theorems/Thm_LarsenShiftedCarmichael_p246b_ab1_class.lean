/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246b_ab1_class`, Prove2Me theorem e20faef3-b237-5f3b-bb24-c3e3fa835871
  https://prove2.me/theorems/e20faef3-b237-5f3b-bb24-c3e3fa835871
Statement by vincentmele, published 2026-12-31 02:32 UTC.
Proof used: accepted submission a05b25f7-fa47-44c0-9b86-80ec0f00e321 by vincentmele,
  submitted 2026-12-31 02:42 UTC, accepted 2026-12-31 02:43 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246b_ab1_class.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-31 02:32 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246b_ab1_class`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246b_ab1_class

namespace LarsenShiftedCarmichael

theorem p246b_ab1_class (g μ lam : ℕ) (ρ b e : ℤ) (hμ : 0 < μ) (hlam : 0 < lam) (hgl : Nat.Coprime g lam)
    (hgo : Odd g) (hbo : Odd b) (heo : Odd e) (hρ : Int.gcd ρ μ = 1)
    (hC2 : ((Nat.gcd μ lam : ℕ) : ℤ) ∣ (g : ℤ) * ρ - b)
    (hB3 : 3 ∣ μ → ρ ≡ e [ZMOD 3]) (hB4 : 4 ∣ μ → ρ ≡ e [ZMOD 4])
    (hA3 : 3 ∣ lam → (g : ℤ) * e ≡ b [ZMOD 3]) (hA4 : 4 ∣ lam → (g : ℤ) * e ≡ b [ZMOD 4]) :
    ∃ t : ℤ, t ≡ ρ [ZMOD (μ : ℤ)] ∧ t * (g : ℤ) ≡ b [ZMOD (lam : ℤ)] ∧ t ≡ e [ZMOD 12] := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246b_ab1_class

end LarsenShiftedCarmichael
