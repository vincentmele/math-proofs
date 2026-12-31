/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246a_lc_final`, Prove2Me theorem bcc1b727-90d5-573f-8706-ec9b933ca502
  https://prove2.me/theorems/bcc1b727-90d5-573f-8706-ec9b933ca502
Statement by vincentmele, published 2026-12-30 19:11 UTC.
Proof used: accepted submission 755000b3-a6c7-40e3-970a-e36658d2aae3 by vincentmele,
  submitted 2026-12-30 19:26 UTC, accepted 2026-12-30 19:29 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246a_lc_final.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 19:11 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246a_lc_final`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelLC
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246a_lc_final

namespace LarsenShiftedCarmichael

theorem p246a_lc_final (m : ℕ) (hm : 0 < m) (r : ℤ) (ρ : ℤ) (μ : ℕ) (hμpos : 0 < μ)
    (hrρ : r = (Int.gcd r m : ℤ) * ρ) (hmμ : m = Int.gcd r m * μ)
    (P₀ : ℕ) (hP0 : 0 < P₀) (r₁ : ℤ) (hr₁m : r₁ ≡ r [ZMOD m])
    (hcomp : IsLCCompatible r₁ (P₀ * m)) (hgcd : Int.gcd r₁ ((P₀ * m : ℕ) : ℤ) = P₀ * Int.gcd r m)
    (a3 a4 : ℕ) (ha3 : a3 = 1 ∨ a3 = 2) (ha4 : a4 = 1 ∨ a4 = 3)
    (hP3 : P₀ % 3 = a3) (hP4 : P₀ % 4 = a4) (F3 F4 : Prop)
    (hl3 : 3 ∣ lambdaA (-1) (P₀ * Int.gcd r m) → 3 ∣ lambdaA (-1) (Int.gcd r m) ∨ F3)
    (hl4 : 4 ∣ lambdaA (-1) (P₀ * Int.gcd r m) → 4 ∣ lambdaA (-1) (Int.gcd r m) ∨ F4)
    (hA3 : (3 ∣ lambdaA (-1) (Int.gcd r m) ∨ F3) → (a3 * Int.gcd r m) % 3 = 2)
    (hB3 : 3 ∣ μ → ((a3 : ℤ) * ρ) % 3 = 1)
    (hA4 : (4 ∣ lambdaA (-1) (Int.gcd r m) ∨ F4) → (a4 * Int.gcd r m) % 4 = 3)
    (hB4 : 4 ∣ μ → ((a4 : ℤ) * ρ) % 4 = 1) :
    ∃ t : ℤ, LCClass r₁ (P₀ * m) t ∧ t ≡ 1 [ZMOD 12] := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246a_lc_final

end LarsenShiftedCarmichael
