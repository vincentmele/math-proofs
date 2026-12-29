/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `HigherCarmichael.p210c_colour`, Prove2Me theorem fe357aa9-eb95-554e-9ace-ff0f98a7a9b8
  https://prove2.me/theorems/fe357aa9-eb95-554e-9ace-ff0f98a7a9b8
Statement by vincentmele, published 2026-12-24 17:02 UTC.
Proof used: accepted submission f0329b17-a591-4754-bcde-d64d82a04bf7 by vincentmele,
  submitted 2026-12-24 17:04 UTC, accepted 2026-12-24 17:05 UTC;
  its module is `vendor/Proofs/Sol_HigherCarmichael_p210c_colour.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-24 17:02 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_HigherCarmichael_p210c_colour`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_HigherCarmichael_p210c_colour
open Real Filter
open scoped Topology

namespace HigherCarmichael

theorem p210c_colour (K : ℕ) (hK : 0 < K) (W : ℕ → Finset ℕ) (res : ℕ → ℕ → ℕ) (P : Finset ℕ)
    (hcol : ∀ ℓ, ((P.filter (fun p => ℓ ∈ W p)).image (res ℓ)).card ≤ K) :
    ∃ P₁ ⊆ P, (∀ ℓ, ∀ p ∈ P₁, ∀ q ∈ P₁, ℓ ∈ W p → ℓ ∈ W q → res ℓ p = res ℓ q) ∧
      ∑ p ∈ P, ((K : ℝ)⁻¹) ^ (W p).card ≤ (P₁.card : ℝ) := by
  p2m_close @P2MRelease.sol_HigherCarmichael_p210c_colour

end HigherCarmichael
