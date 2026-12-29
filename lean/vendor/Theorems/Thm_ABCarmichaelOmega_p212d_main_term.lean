/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichaelOmega.p212d_main_term`, Prove2Me theorem a85086ab-5c96-58bc-b71b-f33ae7134998
  https://prove2.me/theorems/a85086ab-5c96-58bc-b71b-f33ae7134998
Statement by vincentmele, published 2026-12-25 00:34 UTC.
Proof used: accepted submission c5a0ca88-0777-4b91-9c31-18d187016e1d by vincentmele,
  submitted 2026-12-25 00:46 UTC, accepted 2026-12-25 00:47 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichaelOmega_p212d_main_term.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-25 00:34 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichaelOmega_p212d_main_term`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import P2MRelease.Close
import Proofs.Sol_ABCarmichaelOmega_p212d_main_term
open ABCarmichael

namespace ABCarmichaelOmega

theorem p212d_main_term {k : ℕ} (P' : Finset ℕ) (qs : Fin k → ℕ) (m : ℕ) (hm : 1 ≤ m)
    (hmn : m < P'.card) (ρ : ℝ) (hρ : ρ = (m : ℝ) / P'.card) :
    3 / (20 * ((k : ℝ) + 1) * Real.sqrt m) ≤
      subsetProductSizeProb P' qs ρ 1 0 (m + k / 2) := by
  p2m_close @P2MRelease.sol_ABCarmichaelOmega_p212d_main_term

end ABCarmichaelOmega
