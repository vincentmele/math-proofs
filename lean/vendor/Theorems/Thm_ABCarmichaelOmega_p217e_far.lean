/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichaelOmega.p217e_far`, Prove2Me theorem 239e0542-df9f-594b-b0c3-f87052d016f7
  https://prove2.me/theorems/239e0542-df9f-594b-b0c3-f87052d016f7
Statement by vincentmele, published 2026-12-25 04:40 UTC.
Proof used: accepted submission 3e183c7a-543e-45a0-87d7-075395d316f5 by vincentmele,
  submitted 2026-12-25 04:47 UTC, accepted 2026-12-25 04:48 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichaelOmega_p217e_far.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-25 04:40 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichaelOmega_p217e_far`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import P2MRelease.Close
import Proofs.Sol_ABCarmichaelOmega_p217e_far
open ABCarmichael

namespace ABCarmichaelOmega

theorem p217e_far (hGRH : GRHStatement) (c : ℕ) (hc : 1 ≤ c) (a u v : ℤ)
    (ha : a ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) (M₀ : ℕ) (hM₀ : 1 ≤ M₀)
    (hM₀uv : Nat.Coprime M₀ (u * v).natAbs)
    (α : ℝ) (hα₀ : 0 < α) (hα₁ : α < 1 / 2) (hS : Supply c a (u * v).natAbs α) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ k R : ℕ, 1 ≤ k → (k : ℝ) ≤ Real.log x →
      60 * ((k : ℝ) + 1) * (135 * x / ((supplyCount c a (u * v).natAbs α x : ℝ) * Real.log x)) *
        (0.71 : ℝ) ^ k ≤ 1 →
      x ^ α * Real.log x ≤ R →
      (R : ℝ) * k ≤ 0.015 * ((supplyCount c a (u * v).natAbs α x : ℝ) - 4 * k) →
      (exactOmegaSet c a u v M₀ x R).Nonempty := by
  p2m_close @P2MRelease.sol_ABCarmichaelOmega_p217e_far

end ABCarmichaelOmega
