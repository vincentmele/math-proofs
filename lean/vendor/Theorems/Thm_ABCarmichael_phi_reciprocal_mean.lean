/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichael.phi_reciprocal_mean`, Prove2Me theorem 844121e5-a794-5964-8fcc-6d46c8794569
  https://prove2.me/theorems/844121e5-a794-5964-8fcc-6d46c8794569
Statement by vincentmele, published 2026-12-22 20:41 UTC.
Proof used: accepted submission 20c4bb66-8c8c-4819-b033-088647b82b8b by vincentmele,
  submitted 2026-12-22 22:35 UTC, accepted 2026-12-22 22:36 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichael_phi_reciprocal_mean.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-22 20:41 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichael_phi_reciprocal_mean`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_phi_reciprocal_mean
open Real Filter
open scoped Topology

namespace ABCarmichael

theorem phi_reciprocal_mean (w : ℕ) (hw : 1 ≤ w) :
    ∃ κ γ C : ℝ, 0 < κ ∧ ∀ t : ℝ, 1 ≤ t →
      |(∑ n ∈ (Finset.Icc 1 ⌊t⌋₊).filter (fun n : ℕ => Nat.Coprime n w),
          (1 : ℝ) / (Nat.totient n : ℝ)) - (κ * Real.log t + γ)| ≤ C * t ^ (-(1 : ℝ) / 2) := by
  p2m_close @P2MRelease.sol_ABCarmichael_phi_reciprocal_mean

end ABCarmichael
