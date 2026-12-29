/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GP2aLowerHalf.p244d_sums`, Prove2Me theorem c0c02283-7471-51b5-8d56-ed74cad8be9b
  https://prove2.me/theorems/c0c02283-7471-51b5-8d56-ed74cad8be9b
Statement by vincentmele, published 2026-12-27 01:00 UTC.
Proof used: accepted submission 15daf53b-4d6c-448a-89d8-78ad043e9128 by vincentmele,
  submitted 2026-12-27 01:25 UTC, accepted 2026-12-27 01:37 UTC;
  its module is `vendor/Proofs/Sol_GP2aLowerHalf_p244d_sums.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 01:00 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GP2aLowerHalf_p244d_sums`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Theorems.Thm_ABCarmichaelOmega_p212e_pool
import P2MRelease.Close
import Proofs.Sol_GP2aLowerHalf_p244d_sums

namespace GP2aLowerHalf

theorem p244d_sums {κ : ℕ} (P : Finset ℕ) (hP : P.Nonempty) (D η : ℝ) (L' : ℕ) (ρ : ℝ)
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2) (qs : Fin κ → ℕ) (K B : ℝ)
    (hK : ((ABCarmichael.exceptionalChars P D η).ncard : ℝ) ≤ K)
    (hB : Real.sqrt (Real.pi / (8 * ρ * (1 - ρ) * P.card)) ≤ B) :
    (∑ᶠ x ∈ {x | x ∈ ABCarmichael.exceptionalChars P D η ∧ x.2 ≠ 1 ∧ x.1 ∣ L'},
        (∫ θ in (0 : ℝ)..1,
          ABCarmichaelOmega.poolWeight P ρ x θ *
            ∏ j, ‖(1 + x.2 ((qs j : ℕ) : ZMod x.1) * ABCarmichaelOmega.phase θ) / 2‖) ≤
      ∑ᶠ x ∈ {x | x ∈ ABCarmichael.exceptionalChars P D η ∧ ¬ x.1 ∣ 1},
        (∫ θ in (0 : ℝ)..1,
          ABCarmichaelOmega.poolWeight P ρ x θ *
            ∏ j, ‖(1 + x.2 ((qs j : ℕ) : ZMod x.1) * ABCarmichaelOmega.phase θ) / 2‖)) ∧
    (∑ᶠ x ∈ {x | x ∈ ABCarmichael.exceptionalChars P D η ∧ ¬ x.1 ∣ 1},
        (∫ θ in (0 : ℝ)..1, ABCarmichaelOmega.poolWeight P ρ x θ)) ≤ K * B := by
  p2m_close @P2MRelease.sol_GP2aLowerHalf_p244d_sums

end GP2aLowerHalf
