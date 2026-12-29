/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichaelOmega.mean_of_product`, Prove2Me theorem 4667e299-d154-5625-82dc-c76a38fd57b6
  https://prove2.me/theorems/4667e299-d154-5625-82dc-c76a38fd57b6
Statement by vincentmele, published 2026-12-25 00:26 UTC.
Proof used: accepted submission 1f8be9d8-a624-4e69-97ec-6e5a74ff0408 by vincentmele,
  submitted 2026-12-25 00:51 UTC, accepted 2026-12-25 00:52 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichaelOmega_mean_of_product.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-25 00:26 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichaelOmega_mean_of_product`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import P2MRelease.Close
import Proofs.Sol_ABCarmichaelOmega_mean_of_product
open ABCarmichael

namespace ABCarmichaelOmega

theorem mean_of_product (N : ℕ) (hN : 1 ≤ N) (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2)
    (z : Fin N → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) :
    (∫ θ in (0 : ℝ)..1, ∏ i, ‖(1 - (ρ : ℂ)) + (ρ : ℂ) * z i * phase θ‖) ≤
        (∫ θ in (0 : ℝ)..1, ‖(1 - (ρ : ℂ)) + (ρ : ℂ) * phase θ‖ ^ N) ∧
      (∫ θ in (0 : ℝ)..1, ‖(1 - (ρ : ℂ)) + (ρ : ℂ) * phase θ‖ ^ N) ≤
        Real.sqrt (Real.pi / (8 * ρ * (1 - ρ) * N)) := by
  p2m_close @P2MRelease.sol_ABCarmichaelOmega_mean_of_product

end ABCarmichaelOmega
