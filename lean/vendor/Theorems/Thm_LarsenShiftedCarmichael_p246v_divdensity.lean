/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246v_divdensity`, Prove2Me theorem a0d532ed-2649-58ee-8b50-875601fb507d
  https://prove2.me/theorems/a0d532ed-2649-58ee-8b50-875601fb507d
Statement by vincentmele, published 2026-12-29 21:14 UTC.
Proof used: accepted submission 422e1505-158a-4c33-9db8-d74a8a2f9227 by vincentmele,
  submitted 2026-12-29 21:14 UTC, accepted 2026-12-29 21:16 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246v_divdensity.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-29 21:14 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246v_divdensity`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246v_divdensity

namespace LarsenShiftedCarmichael

theorem p246v_divdensity (N w : ℕ) (hN : Squarefree N) (hw : 2 * w < N.primeFactors.card)
    (g : ℕ) (hg : g ∣ N) :
    (((Nat.divisors N).filter fun d => d.primeFactors.card = w ∧ g ∣ d).card : ℝ) ≤
      (((Nat.divisors N).filter fun d => d.primeFactors.card = w).card : ℝ) / 2 ^ g.primeFactors.card := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246v_divdensity

end LarsenShiftedCarmichael
