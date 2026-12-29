/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `CarmichaelShort.least_in_class_every_theta`, Prove2Me theorem 8abdaa0c-7c6e-527b-9a89-a5003ea43edb
  https://prove2.me/theorems/8abdaa0c-7c6e-527b-9a89-a5003ea43edb
Statement by vincentmele, published 2026-12-22 21:26 UTC.
Proof used: accepted submission d463eea8-279f-4884-b3e5-7bde4699fc3b by vincentmele,
  submitted 2026-12-23 06:05 UTC, accepted 2026-12-23 06:06 UTC;
  its module is `vendor/Proofs/Sol_CarmichaelShort_least_in_class_every_theta.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-22 21:26 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_CarmichaelShort_least_in_class_every_theta`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_FCG_NumberTheory_Carmichael
import Definitions.Def_CarmichaelShort
import P2MRelease.Close
import Proofs.Sol_CarmichaelShort_least_in_class_every_theta
open Real Filter
open scoped Topology

namespace CarmichaelShort

theorem least_in_class_every_theta (hGRH : ABCarmichael.GRHStatement)
    (hS : ∀ θ : ℝ, 0 < θ → SupplyOne θ) (ε : ℝ) (hε : 0 < ε) :
    ∃ τ : ℝ, 2 < τ ∧ ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ a : ℤ, Int.gcd a m = 1 →
      a ≡ 1 [ZMOD (smoothPart m (Real.log m ^ τ) : ℤ)] →
      ∃ n : ℕ, IsCarmichael n ∧ (n : ℤ) ≡ a [ZMOD m] ∧ (n : ℝ) ≤ (m : ℝ) ^ (2 + ε) := by
  p2m_close @P2MRelease.sol_CarmichaelShort_least_in_class_every_theta

end CarmichaelShort
