/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichaelOmega.whole_range_count`, Prove2Me theorem f89809cd-9a39-5301-9c94-6c023d0a98fd
  https://prove2.me/theorems/f89809cd-9a39-5301-9c94-6c023d0a98fd
Statement by vincentmele, published 2026-12-25 04:31 UTC.
Proof used: accepted submission e6378e93-31b4-43da-a9e0-9bf25fc8ab55 by vincentmele,
  submitted 2026-12-25 04:40 UTC, accepted 2026-12-25 04:47 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichaelOmega_whole_range_count.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-25 04:31 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichaelOmega_whole_range_count`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import P2MRelease.Close
import Proofs.Sol_ABCarmichaelOmega_whole_range_count
open ABCarmichael

namespace ABCarmichaelOmega

theorem whole_range_count (hGRH : GRHStatement) (c : ℕ) (hc : 1 ≤ c) (a u v : ℤ)
    (ha : a ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) (M₀ : ℕ) (hM₀ : 1 ≤ M₀)
    (hM₀uv : Nat.Coprime M₀ (u * v).natAbs)
    (α : ℝ) (hα₀ : 0 < α) (hα₁ : α < 1 / 2) (hS : Supply c a (u * v).natAbs α)
    (ε : ℝ) (hε : 0 < ε) (η : ℝ) (hη : 0 < η) (hαεη : α + ε ≤ 1 - η) :
    ∃ X₁ : ℝ, ∀ X : ℝ, X₁ ≤ X → ∀ R : ℕ,
      (α + ε) * (Real.log X / Real.log (Real.log X)) ≤ R →
      (R : ℝ) ≤ (1 - η) * (Real.log X / Real.log (Real.log X)) →
      X ^ (1 - (R : ℝ) * Real.log (Real.log X) / Real.log X - ε) ≤
        ({n : ℕ | Squarefree n ∧ (n : ℝ) ≤ X ∧ n.primeFactors.card = R ∧
          ∀ p ∈ n.primeFactors, Int.gcd ((c : ℤ) * p - a) (u * v) = 1 ∧
            ((Nat.lcm M₀ ((c : ℤ) * p - a).natAbs : ℕ) : ℤ) ∣ v * n - u}.ncard : ℝ) := by
  p2m_close @P2MRelease.sol_ABCarmichaelOmega_whole_range_count

end ABCarmichaelOmega
