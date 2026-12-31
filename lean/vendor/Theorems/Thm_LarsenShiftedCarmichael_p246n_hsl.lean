/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246n_hsl`, Prove2Me theorem 3c822cb0-b0cd-524a-81ff-fbd6fe9af9e7
  https://prove2.me/theorems/3c822cb0-b0cd-524a-81ff-fbd6fe9af9e7
Statement by vincentmele, published 2026-12-30 04:17 UTC.
Proof used: accepted submission 1fe7f3f7-5b6b-4794-997a-7632f10aebd3 by vincentmele,
  submitted 2026-12-30 05:40 UTC, accepted 2026-12-30 11:02 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246n_hsl.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 04:17 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246n_hsl`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246n_hsl

namespace LarsenShiftedCarmichael

open NumberField nonZeroDivisors in
theorem p246n_hsl (K : Type) [Field K] [NumberField K] (hK : 2 ≤ Module.finrank ℚ K) (x : ℝ) (hx : 0 < x) :
    |(Nat.card {I : (Ideal (𝓞 K))⁰ // ((Ideal.absNorm (I : Ideal (𝓞 K)) : ℕ) : ℝ) ≤ x} : ℝ) -
        dedekindZeta_residue K * x| ≤
      ((Module.finrank ℚ K : ℝ) + 1) ^ (29 * ((Module.finrank ℚ K : ℝ) + 1)) *
        |(discr K : ℝ)| ^ (1 / ((Module.finrank ℚ K : ℝ) + 1)) *
        Real.log |(discr K : ℝ)| ^ Module.finrank ℚ K *
        x ^ (1 - 2 / ((Module.finrank ℚ K : ℝ) + 1)) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246n_hsl

end LarsenShiftedCarmichael
