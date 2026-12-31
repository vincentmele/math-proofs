/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246n_discr`, Prove2Me theorem 73d87988-d9d2-5517-a7ff-e5811b30875f
  https://prove2.me/theorems/73d87988-d9d2-5517-a7ff-e5811b30875f
Statement by vincentmele, published 2026-12-30 04:51 UTC.
Proof used: accepted submission e1d729e1-df2c-48f6-90b5-e49c4825344a by vincentmele,
  submitted 2026-12-30 05:03 UTC, accepted 2026-12-30 05:05 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246n_discr.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 04:51 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246n_discr`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246n_discr

namespace LarsenShiftedCarmichael

open NumberField in
theorem p246n_discr (s p p' : ℕ) (hs : s.Prime) (hp : p.Prime) (hp' : p'.Prime) (hpp' : p ≠ p')
    (hps : p ≠ s) (hp's : p' ≠ s) (F : Type) [Field F] [NumberField F] (hF : Module.finrank ℚ F = s)
    (α : F) (hα : α ^ s = ((p * p' ^ (s - 1) : ℕ) : F)) :
    |(discr F : ℝ)| ≤ (s : ℝ) ^ s * ((p : ℝ) * p') ^ (s - 1) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246n_discr

end LarsenShiftedCarmichael
