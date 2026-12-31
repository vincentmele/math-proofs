/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.ab_reduction`, Prove2Me theorem a09ce5ba-cb93-5705-a77e-dc20b299d5cd
  https://prove2.me/theorems/a09ce5ba-cb93-5705-a77e-dc20b299d5cd
Statement by vincentmele, published 2026-12-31 02:19 UTC.
Proof used: accepted submission 7e86ec81-bd0d-451c-8e7c-92c39cdc9873 by vincentmele,
  submitted 2026-12-31 03:07 UTC, accepted 2026-12-31 03:10 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_ab_reduction.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-31 02:19 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_ab_reduction`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelAB
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_ab_reduction

namespace LarsenShiftedCarmichael

theorem ab_reduction (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : Odd b) (m : ℕ) (hm : 0 < m) (r : ℤ)
    (hr : IsABCompatible a b r m) :
    ∃ (P₀ : ℕ) (r' : ℤ), 0 < P₀ ∧ Squarefree P₀ ∧ Nat.Coprime P₀ (m * b.natAbs) ∧
      P₀.primeFactors.card ≤ (if a = 1 then 1 else 2) ∧
      r' ≡ r [ZMOD m] ∧ r' ≡ 0 [ZMOD P₀] ∧ IsABCompatible a b r' (P₀ * m) ∧
      Int.gcd r' (P₀ * m) = P₀ * Int.gcd r m ∧ ∃ t : ℤ, ABClass a b r' (P₀ * m) t ∧ ABStar a t := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_ab_reduction

end LarsenShiftedCarmichael
