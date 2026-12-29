/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichaelOmega.scale_count`, Prove2Me theorem fded2fad-28aa-5d6d-a255-63b28fcdcb66
  https://prove2.me/theorems/fded2fad-28aa-5d6d-a255-63b28fcdcb66
Statement by vincentmele, published 2026-12-25 00:28 UTC.
Proof used: accepted submission 8b4b09c7-5ccb-4953-8460-5dfaeeb7eec0 by vincentmele,
  submitted 2026-12-25 01:08 UTC, accepted 2026-12-25 01:09 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichaelOmega_scale_count.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-25 00:28 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichaelOmega_scale_count`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import P2MRelease.Close
import Proofs.Sol_ABCarmichaelOmega_scale_count
open ABCarmichael

namespace ABCarmichaelOmega

theorem scale_count (hGRH : GRHStatement) (c : ℕ) (hc : 1 ≤ c) (a u v : ℤ)
    (ha : a ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) (M₀ : ℕ) (hM₀ : 1 ≤ M₀)
    (hM₀uv : Nat.Coprime M₀ (u * v).natAbs)
    (α : ℝ) (hα₀ : 0 < α) (hα₁ : α < 1 / 2) (hS : Supply c a (u * v).natAbs α)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ R : ℕ, x ^ α * Real.log x ≤ R → (R : ℝ) ≤ x ^ (1 - α) →
      Real.exp ((1 - ε) * R * Real.log (x / R)) ≤ ((exactOmegaSet c a u v M₀ x R).ncard : ℝ) := by
  p2m_close @P2MRelease.sol_ABCarmichaelOmega_scale_count

end ABCarmichaelOmega
