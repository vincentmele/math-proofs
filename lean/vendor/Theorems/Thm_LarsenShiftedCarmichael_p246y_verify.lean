/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246y_verify`, Prove2Me theorem 41c98fc5-e75b-5e84-b6d8-e3ac539fdf89
  https://prove2.me/theorems/41c98fc5-e75b-5e84-b6d8-e3ac539fdf89
Statement by vincentmele, published 2026-12-29 23:00 UTC.
Proof used: accepted submission 0ba7333e-8685-41d7-83d3-ea47d3b33b2c by vincentmele,
  submitted 2026-12-29 23:07 UTC, accepted 2026-12-29 23:08 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246y_verify.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-29 23:00 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246y_verify`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246y_verify

namespace LarsenShiftedCarmichael

theorem p246y_verify (q g : ℕ) (hq : 0 < q) (hgodd : Odd g) (a : ℤ) (ha : Int.gcd a q = 1)
    (S : Finset ℕ) (hSne : S.Nonempty) (pk : ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p % 4 = 3 ∧ g < p ∧ p < pk)
    (hpk : pk.Prime ∧ pk % 4 = 3 ∧ g < pk)
    (hcopS : ∀ p ∈ S, Nat.Coprime ((p - 1) / 2) (q * g * ∏ p' ∈ S, p'))
    (hcopk : Nat.Coprime ((pk - 1) / 2) (q * g * ∏ p' ∈ S, p'))
    (hmod : ((pk * ∏ p ∈ S, p : ℕ) : ℤ) ≡ a [ZMOD q])
    (hsq : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ ∏ p ∈ insert pk S, (p - 1) / 2 →
      jacobiSym ((g * (pk * ∏ p ∈ S, p) : ℕ) : ℤ) ℓ = 1) :
    ∃ P : ℕ, Squarefree P ∧ Odd P ∧ 2 ≤ P.primeFactors.card ∧
      (∀ p ∈ P.primeFactors, p % 4 = 3 ∧ ¬ p ∣ g) ∧
      Odd (carLam P / 2) ∧ Nat.Coprime (carLam P / 2) q ∧ Nat.Coprime (carLam P / 2) (g * P) ∧
      (a : ZMod q)⁻¹ * (P : ZMod q) = 1 ∧ IsSquare (((g * P : ℕ) : ZMod (carLam P / 2))) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246y_verify

end LarsenShiftedCarmichael
