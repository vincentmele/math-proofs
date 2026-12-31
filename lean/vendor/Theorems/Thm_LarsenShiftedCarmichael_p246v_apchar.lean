/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246v_apchar`, Prove2Me theorem 5efdd669-9ffa-55b1-ab94-07ca249c8df8
  https://prove2.me/theorems/5efdd669-9ffa-55b1-ab94-07ca249c8df8
Statement by vincentmele, published 2026-12-29 21:16 UTC.
Proof used: accepted submission 686d8167-6ecd-4f94-812d-cadea9827cbe by vincentmele,
  submitted 2026-12-29 21:16 UTC, accepted 2026-12-29 21:17 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246v_apchar.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-29 21:16 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246v_apchar`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246v_apchar

namespace LarsenShiftedCarmichael

theorem p246v_apchar (q : ℕ) (hq : 1 ≤ q) (X : ℝ) (hX : 1 ≤ X) :
    apError X q ≤
      2 * ((1 / (Nat.totient q : ℝ)) *
          (∑ χ : DirichletCharacter ℂ q, ⨆ X' : Set.Icc (0 : ℝ) X, ‖psiPrime χ.primitiveCharacter X'‖) +
        2 * Real.log q + 2 * Real.sqrt X * Real.log X) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246v_apchar

end LarsenShiftedCarmichael
