/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246b_ab1_red_plus`, Prove2Me theorem a19f8c73-7e9c-5583-b51a-c7305671bc91
  https://prove2.me/theorems/a19f8c73-7e9c-5583-b51a-c7305671bc91
Statement by vincentmele, published 2026-12-31 02:37 UTC.
Proof used: accepted submission 42d773e0-585f-4ec3-83d6-aab82e873ac0 by vincentmele,
  submitted 2026-12-31 03:03 UTC, accepted 2026-12-31 03:07 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246b_ab1_red_plus.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-31 02:37 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246b_ab1_red_plus`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelAB
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246b_ab1_red_plus

namespace LarsenShiftedCarmichael

theorem p246b_ab1_red_plus (b : ℤ) (hb : Odd b) (m : ℕ) (hm : 0 < m) (r : ℤ) (hr : IsABCompatible 1 b r m) :
    ∃ (P₀ : ℕ) (r' : ℤ), 0 < P₀ ∧ Squarefree P₀ ∧ Nat.Coprime P₀ (m * b.natAbs) ∧
      P₀.primeFactors.card ≤ 1 ∧
      r' ≡ r [ZMOD m] ∧ r' ≡ 0 [ZMOD P₀] ∧ IsABCompatible 1 b r' (P₀ * m) ∧
      Int.gcd r' (P₀ * m) = P₀ * Int.gcd r m ∧ ∃ t : ℤ, ABClass 1 b r' (P₀ * m) t ∧ ABStar 1 t := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246b_ab1_red_plus

end LarsenShiftedCarmichael
