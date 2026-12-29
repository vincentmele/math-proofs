/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichael.p186cp_glue`, Prove2Me theorem 46dcce2f-df8c-583e-90ad-f7fdc1bc2e51
  https://prove2.me/theorems/46dcce2f-df8c-583e-90ad-f7fdc1bc2e51
Statement by vincentmele, published 2026-12-23 04:42 UTC.
Proof used: accepted submission d7c48430-bccc-4a63-9104-730c36ddcf79 by vincentmele,
  submitted 2026-12-23 04:51 UTC, accepted 2026-12-23 04:52 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichael_p186cp_glue.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-23 04:42 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichael_p186cp_glue`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_p186cp_glue
open Real Filter
open scoped Topology

namespace ABCarmichael

theorem p186cp_glue (α : ℝ) (hα₀ : 0 < α) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hs : 0 ≤ 1 - α - ε / 2)
    (F : ℝ → ℝ) (hF : Monotone F)
    (key : ∀ᶠ x : ℝ in atTop,
      (x ^ ((1 + 2 * (Real.log x) ^ (-(1 : ℝ) / 3)) * (⌈x ^ α * Real.log x⌉₊ : ℝ))) ^ (1 - α - ε / 2) ≤
        F (x ^ ((1 + 2 * (Real.log x) ^ (-(1 : ℝ) / 3)) * (⌈x ^ α * Real.log x⌉₊ : ℝ)))) :
    ∀ᶠ T : ℝ in atTop, T ^ (1 - α - ε) ≤ F T := by
  p2m_close @P2MRelease.sol_ABCarmichael_p186cp_glue

end ABCarmichael
