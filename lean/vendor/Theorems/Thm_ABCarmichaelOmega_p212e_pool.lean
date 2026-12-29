/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichaelOmega.p212e_pool`, Prove2Me theorem 39b5e28c-fd8a-530e-8271-3d612833c0a6
  https://prove2.me/theorems/39b5e28c-fd8a-530e-8271-3d612833c0a6
Statement by vincentmele, published 2026-12-25 00:36 UTC.
Proof used: accepted submission b46f4990-c40c-4ded-8290-51c0af8f6060 by vincentmele,
  submitted 2026-12-25 00:52 UTC, accepted 2026-12-25 00:53 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichaelOmega_p212e_pool.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-25 00:36 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichaelOmega_p212e_pool`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import P2MRelease.Close
import Proofs.Sol_ABCarmichaelOmega_p212e_pool
open ABCarmichael

namespace ABCarmichaelOmega

theorem p212e_pool (P : Finset ℕ) (hP : P.Nonempty) (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2)
    (x : Σ f : ℕ, DirichletCharacter ℂ f) :
    ContinuousOn (poolWeight P ρ x) (Set.Icc 0 1) ∧ (∀ θ : ℝ, 0 ≤ poolWeight P ρ x θ) ∧
      (∫ θ in (0 : ℝ)..1, poolWeight P ρ x θ) ≤
        Real.sqrt (Real.pi / (8 * ρ * (1 - ρ) * P.card)) := by
  p2m_close @P2MRelease.sol_ABCarmichaelOmega_p212e_pool

end ABCarmichaelOmega
