/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246b_ab1_mult_minus`, Prove2Me theorem 7e25c9be-c2a7-550d-91e6-554d69bc563b
  https://prove2.me/theorems/7e25c9be-c2a7-550d-91e6-554d69bc563b
Statement by vincentmele, published 2026-12-31 02:34 UTC.
Proof used: accepted submission ca796900-1f23-4d40-8762-c83664127f64 by vincentmele,
  submitted 2026-12-31 02:53 UTC, accepted 2026-12-31 02:54 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246b_ab1_mult_minus.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-31 02:34 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246b_ab1_mult_minus`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246b_ab1_mult_minus

namespace LarsenShiftedCarmichael

theorem p246b_ab1_mult_minus (q : ℕ) (hq : 0 < q) (A : ℤ) (hA : Int.gcd A q = 1)
    (h12 : ∃ n : ℤ, n ≡ A [ZMOD q] ∧ n ≡ 1 [ZMOD 12]) (g : ℕ) (hg : 0 < g) (hgodd : Odd g)
    (hgsq : Squarefree g) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    ∃ P : ℕ, Squarefree P ∧ Odd P ∧ 2 ≤ P.primeFactors.card ∧
      (∀ p ∈ P.primeFactors, p % 4 = 1 ∧ ¬ p ∣ g) ∧
      Odd (lambdaA (-1) P / 2) ∧ Nat.Coprime (lambdaA (-1) P / 2) q ∧
      Nat.Coprime (lambdaA (-1) P / 2) (g * P) ∧
      (A : ZMod q)⁻¹ * (P : ZMod q) = 1 ∧
      IsSquare (((ε * ((g * P : ℕ) : ℤ) : ℤ)) : ZMod (lambdaA (-1) P / 2)) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246b_ab1_mult_minus

end LarsenShiftedCarmichael
