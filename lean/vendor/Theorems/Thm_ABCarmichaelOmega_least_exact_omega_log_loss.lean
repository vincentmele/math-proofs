/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichaelOmega.least_exact_omega_log_loss`, Prove2Me theorem cd9fd931-1d4f-5729-a1b6-08c8caaa1a6c
  https://prove2.me/theorems/cd9fd931-1d4f-5729-a1b6-08c8caaa1a6c
Statement by vincentmele, published 2026-12-25 04:34 UTC.
Proof used: accepted submission 4093597a-f921-4b64-ae29-d52c422b1f5b by vincentmele,
  submitted 2026-12-25 04:48 UTC, accepted 2026-12-25 04:49 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichaelOmega_least_exact_omega_log_loss.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-25 04:34 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichaelOmega_least_exact_omega_log_loss`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import P2MRelease.Close
import Proofs.Sol_ABCarmichaelOmega_least_exact_omega_log_loss
open ABCarmichael

namespace ABCarmichaelOmega

theorem least_exact_omega_log_loss (hGRH : GRHStatement) (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0)
    (α : ℝ) (hα₀ : 0 < α) (hα₁ : α < 1 / 2) (C : ℝ) (hC : 1 ≤ C)
    (hSplus : ∀ᶠ x : ℝ in Filter.atTop,
      x / (Real.log x) ^ C ≤ (supplyCount 1 a b.natAbs α x : ℝ))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      ∃ S : ℕ, IsLeast {n : ℕ | IsABCarmichael a b n ∧ Nat.Coprime n (2 * a * b).natAbs ∧
          n.primeFactors.card = k} S ∧
        ∑ i ∈ Finset.range k, Real.log ((Nat.nth Nat.Prime i : ℕ) : ℝ) ≤ Real.log (S : ℝ) ∧
        Real.log (S : ℝ) ≤ ∑ i ∈ Finset.range k, Real.log ((Nat.nth Nat.Prime i : ℕ) : ℝ) +
          (C - 1 + ε) * (k : ℝ) * Real.log (Real.log (k : ℝ)) := by
  p2m_close @P2MRelease.sol_ABCarmichaelOmega_least_exact_omega_log_loss

end ABCarmichaelOmega
