/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246b_ab1_mult_plus`, Prove2Me theorem a83709dd-549f-567b-b739-bd72a728be6d
  https://prove2.me/theorems/a83709dd-549f-567b-b739-bd72a728be6d
Statement by vincentmele, published 2026-12-31 02:34 UTC.
Proof used: accepted submission 80138dfa-7e39-4f33-80f6-6a3481b0e6cf by vincentmele,
  submitted 2026-12-31 02:50 UTC, accepted 2026-12-31 02:53 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246b_ab1_mult_plus.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-31 02:34 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246b_ab1_mult_plus`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246b_ab1_mult_plus

namespace LarsenShiftedCarmichael

theorem p246b_ab1_mult_plus (q : ℕ) (hq : 0 < q) (A : ℤ) (hA : Int.gcd A q = 1)
    (h12 : ∃ n : ℤ, n ≡ A [ZMOD q] ∧ (n ≡ 1 [ZMOD 12] ∨ n ≡ 11 [ZMOD 12])) (g : ℕ) (hg : 0 < g)
    (hgodd : Odd g) (hgsq : Squarefree g) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    ∃ P : ℕ, Squarefree P ∧ Odd P ∧ 2 ≤ P.primeFactors.card ∧
      (∀ p ∈ P.primeFactors, p % 4 = 3 ∧ ¬ p ∣ g) ∧
      Odd (lambdaA 1 P / 2) ∧ Nat.Coprime (lambdaA 1 P / 2) q ∧
      Nat.Coprime (lambdaA 1 P / 2) (g * P) ∧ (A : ZMod q)⁻¹ * (P : ZMod q) = 1 ∧
      IsSquare (((ε * ((g * P : ℕ) : ℤ) : ℤ)) : ZMod (lambdaA 1 P / 2)) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246b_ab1_mult_plus

end LarsenShiftedCarmichael
