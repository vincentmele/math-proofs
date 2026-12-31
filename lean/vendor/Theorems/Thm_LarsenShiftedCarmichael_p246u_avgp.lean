/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246u_avgp`, Prove2Me theorem 94d1286c-7f6a-5b95-9e47-434657fb0708
  https://prove2.me/theorems/94d1286c-7f6a-5b95-9e47-434657fb0708
Statement by vincentmele, published 2026-12-30 02:11 UTC.
Proof used: accepted submission 9de73f51-0e01-4493-baec-1b01f11465c4 by vincentmele,
  submitted 2026-12-30 02:19 UTC, accepted 2026-12-30 02:20 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246u_avgp.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 02:11 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246u_avgp`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246u_avgp

namespace LarsenShiftedCarmichael

theorem p246u_avgp (f : ℕ → ℝ) (hf : ∀ q, 0 ≤ f q) (X d : ℕ) (Z : ℝ) (hZ : 1 < Z) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ Z < p) (B x : ℝ) (hB : 0 < B) (hx : 0 < x) :
    ∑ p ∈ P.filter (fun p => x / (p * B) <
        ∑ q ∈ (Finset.Icc 1 X).filter (fun q => 2 * p * d ∣ q), f q), (1 : ℝ) / p ≤
      B * (Real.log X / Real.log Z) / x * ∑ q ∈ (Finset.Icc 1 X).filter (fun q => 2 * d ∣ q), f q := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246u_avgp

end LarsenShiftedCarmichael
