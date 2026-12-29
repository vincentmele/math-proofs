/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichaelOmega.least_exact_omega_parity`, Prove2Me theorem 99411dd7-cea0-56e7-95b2-ac1586212371
  https://prove2.me/theorems/99411dd7-cea0-56e7-95b2-ac1586212371
Statement by vincentmele, published 2026-12-25 04:32 UTC.
Proof used: accepted submission 52aecd00-58d3-4a56-8534-dc4da9bf77aa by vincentmele,
  submitted 2026-12-25 04:42 UTC, accepted 2026-12-25 04:47 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichaelOmega_least_exact_omega_parity.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-25 04:32 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichaelOmega_least_exact_omega_parity`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import P2MRelease.Close
import Proofs.Sol_ABCarmichaelOmega_least_exact_omega_parity
open ABCarmichael

namespace ABCarmichaelOmega

theorem least_exact_omega_parity (hGRH : GRHStatement) (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : Even a ∨ Odd b) (η : ℝ) (hη₀ : 0 < η) (hη₁ : η < 1) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      ∃ S : ℕ, IsLeast {n : ℕ | IsABCarmichael a b n ∧ Nat.Coprime n (2 * a * b).natAbs ∧
          n.primeFactors.card = k} S ∧
        ∑ i ∈ Finset.range k, Real.log ((Nat.nth Nat.Prime i : ℕ) : ℝ) ≤ Real.log (S : ℝ) ∧
        Real.log (S : ℝ) ≤ (k : ℝ) * Real.log (k : ℝ) / (1 - η) := by
  p2m_close @P2MRelease.sol_ABCarmichaelOmega_least_exact_omega_parity

end ABCarmichaelOmega
