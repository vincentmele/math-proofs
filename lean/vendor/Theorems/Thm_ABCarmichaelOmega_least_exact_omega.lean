/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichaelOmega.least_exact_omega`, Prove2Me theorem 47b909ce-c815-540a-94ac-51c42ac22629
  https://prove2.me/theorems/47b909ce-c815-540a-94ac-51c42ac22629
Statement by vincentmele, published 2026-12-25 04:31 UTC.
Proof used: accepted submission 56b246a3-86f5-423b-8054-180bb1c04f8d by vincentmele,
  submitted 2026-12-25 04:41 UTC, accepted 2026-12-25 04:47 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichaelOmega_least_exact_omega.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-25 04:31 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichaelOmega_least_exact_omega`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import P2MRelease.Close
import Proofs.Sol_ABCarmichaelOmega_least_exact_omega
open ABCarmichael

namespace ABCarmichaelOmega

theorem least_exact_omega (hGRH : GRHStatement) (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0)
    (α : ℝ) (hα₀ : 0 < α) (hα₁ : α < 1 / 2) (hS : Supply 1 a b.natAbs α)
    (η : ℝ) (hη₀ : 0 < η) (hη₁ : η < 1) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      ∃ S : ℕ, IsLeast {n : ℕ | IsABCarmichael a b n ∧ Nat.Coprime n (2 * a * b).natAbs ∧
          n.primeFactors.card = k} S ∧
        ∑ i ∈ Finset.range k, Real.log ((Nat.nth Nat.Prime i : ℕ) : ℝ) ≤ Real.log (S : ℝ) ∧
        Real.log (S : ℝ) ≤ (k : ℝ) * Real.log (k : ℝ) / (1 - η) := by
  p2m_close @P2MRelease.sol_ABCarmichaelOmega_least_exact_omega

end ABCarmichaelOmega
