/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246a_lc_class`, Prove2Me theorem 5e17165e-8678-5a10-9aa8-8c0e156285c3
  https://prove2.me/theorems/5e17165e-8678-5a10-9aa8-8c0e156285c3
Statement by vincentmele, published 2026-12-30 19:08 UTC.
Proof used: accepted submission 434799c8-14f4-4071-a9f6-6227d4565116 by vincentmele,
  submitted 2026-12-30 19:13 UTC, accepted 2026-12-30 19:15 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246a_lc_class.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 19:08 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246a_lc_class`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246a_lc_class

namespace LarsenShiftedCarmichael

theorem p246a_lc_class (g μ lam : ℕ) (ρ : ℤ) (hμ : 0 < μ) (hlam : 0 < lam) (hgl : Nat.Coprime g lam)
    (hgo : Odd g) (hl2 : 2 ∣ lam) (hρ : Int.gcd ρ μ = 1)
    (hC2 : ((Nat.gcd μ lam : ℕ) : ℤ) ∣ (g : ℤ) * ρ + 1)
    (hB3 : 3 ∣ μ → ρ ≡ 1 [ZMOD 3]) (hB4 : 4 ∣ μ → ρ ≡ 1 [ZMOD 4])
    (hA3 : 3 ∣ lam → (g : ℤ) ≡ 2 [ZMOD 3]) (hA4 : 4 ∣ lam → (g : ℤ) ≡ 3 [ZMOD 4]) :
    ∃ t : ℤ, t ≡ ρ [ZMOD (μ : ℤ)] ∧ t * (g : ℤ) ≡ -1 [ZMOD (lam : ℤ)] ∧ t ≡ 1 [ZMOD 12] := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246a_lc_class

end LarsenShiftedCarmichael
