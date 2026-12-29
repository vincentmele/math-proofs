/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichaelOmega.scale_count_wide`, Prove2Me theorem f53c4ab1-03b9-5685-8c8a-8250d77d943d
  https://prove2.me/theorems/f53c4ab1-03b9-5685-8c8a-8250d77d943d
Statement by vincentmele, published 2026-12-25 04:31 UTC.
Proof used: accepted submission 542b33c5-1b0c-48b8-a561-136fcb9e2ecf by vincentmele,
  submitted 2026-12-25 04:46 UTC, accepted 2026-12-25 04:47 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichaelOmega_scale_count_wide.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-25 04:31 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichaelOmega_scale_count_wide`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import P2MRelease.Close
import Proofs.Sol_ABCarmichaelOmega_scale_count_wide
open ABCarmichael

namespace ABCarmichaelOmega

theorem scale_count_wide (hGRH : GRHStatement) (c : ℕ) (hc : 1 ≤ c) (a u v : ℤ)
    (ha : a ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) (M₀ : ℕ) (hM₀ : 1 ≤ M₀)
    (hM₀uv : Nat.Coprime M₀ (u * v).natAbs)
    (α : ℝ) (hα₀ : 0 < α) (hα₁ : α < 1 / 2) (hS : Supply c a (u * v).natAbs α)
    (ε : ℝ) (hε : 0 < ε) (η : ℝ) (hη : 0 < η) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ R : ℕ, x ^ α * Real.log x ≤ R → (R : ℝ) ≤ x ^ (1 - η) →
      Real.exp ((1 - ε) * R * Real.log (x / R)) ≤ ((exactOmegaSet c a u v M₀ x R).ncard : ℝ) := by
  p2m_close @P2MRelease.sol_ABCarmichaelOmega_scale_count_wide

end ABCarmichaelOmega
