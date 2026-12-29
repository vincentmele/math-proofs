/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichael.few_exceptional`, Prove2Me theorem c1dc6cd0-f78e-5cc0-8d56-1b276f89708f
  https://prove2.me/theorems/c1dc6cd0-f78e-5cc0-8d56-1b276f89708f
Statement by vincentmele, published 2026-12-22 20:38 UTC.
Proof used: accepted submission d5af12f6-4eec-41a8-80a0-6c9bdc911d68 by vincentmele,
  submitted 2026-12-23 02:03 UTC, accepted 2026-12-23 02:05 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichael_few_exceptional.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-22 20:38 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichael_few_exceptional`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_few_exceptional
open Real Filter
open scoped Topology

namespace ABCarmichael

theorem few_exceptional (hGRH : GRHStatement) :
    ∃ C₁ X₀ : ℝ, 1 ≤ C₁ ∧ ∀ X : ℝ, X₀ ≤ X →
    ∀ k₀ : ℕ, 1 ≤ k₀ → ∀ A : Set (ZMod k₀), A.Nonempty → (∀ t ∈ A, IsUnit t) →
    ∀ P : Finset ℕ, (∀ p ∈ P, IsAdmissible k₀ A p ∧ Real.sqrt X < p ∧ (p : ℝ) ≤ X) →
    ∀ D η : ℝ, X ≤ D → 0 < η → η ≤ 1 / 3 →
    10 ^ 4 * C₁ * (Nat.totient k₀ : ℝ) *
        (Real.sqrt X * (Real.log X) ^ 2 * Real.log (3 * D * k₀)) ≤ η ^ 2 * P.card →
    ((exceptionalChars P D η).ncard : ℝ) ≤ 15 * X / (η ^ 2 * P.card * Real.log X) := by
  p2m_close @P2MRelease.sol_ABCarmichael_few_exceptional

end ABCarmichael
