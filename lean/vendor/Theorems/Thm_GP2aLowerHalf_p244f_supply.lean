/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GP2aLowerHalf.p244f_supply`, Prove2Me theorem dc1be83d-c1ee-5ff6-9e0b-e8b25f0de176
  https://prove2.me/theorems/dc1be83d-c1ee-5ff6-9e0b-e8b25f0de176
Statement by vincentmele, published 2026-12-27 13:00 UTC.
Proof used: accepted submission 013686b2-f81d-46cf-8380-fb4ac855332b by vincentmele,
  submitted 2026-12-27 13:32 UTC, accepted 2026-12-27 13:34 UTC;
  its module is `vendor/Proofs/Sol_GP2aLowerHalf_p244f_supply.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 13:00 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GP2aLowerHalf_p244f_supply`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2
import P2MRelease.Close
import Proofs.Sol_GP2aLowerHalf_p244f_supply

namespace GP2aLowerHalf

theorem p244f_supply (θ B : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hB : 1 < B) (hAP : APStarB θ B)
    (c : ℝ) (hc : 0 < c) :
    ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y → ∃ (h : ℕ) (P : Finset ℕ), 1 ≤ h ∧ (h : ℝ) ≤ Y ∧
      (∀ p ∈ P, p.Prime ∧ Real.sqrt Y < p ∧ (p : ℝ) ≤ Y ∧ (p - 1) ∣ h * lcmUpTo (Real.log Y ^ B)) ∧
      Y ^ (θ * (1 - 1 / B) - c) ≤ (P.card : ℝ) := by
  p2m_close @P2MRelease.sol_GP2aLowerHalf_p244f_supply

end GP2aLowerHalf
