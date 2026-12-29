/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `CarmichaelShort.least_in_class`, Prove2Me theorem 6a8ea3ac-efbf-5dc4-a070-243c5af9bf9d
  https://prove2.me/theorems/6a8ea3ac-efbf-5dc4-a070-243c5af9bf9d
Statement by vincentmele, published 2026-12-22 21:26 UTC.
Proof used: accepted submission f149c9ae-9ebc-452f-befa-4fafedc39aad by vincentmele,
  submitted 2026-12-23 05:13 UTC, accepted 2026-12-23 05:15 UTC;
  its module is `vendor/Proofs/Sol_CarmichaelShort_least_in_class.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-22 21:26 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_CarmichaelShort_least_in_class`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_FCG_NumberTheory_Carmichael
import Definitions.Def_CarmichaelShort
import P2MRelease.Close
import Proofs.Sol_CarmichaelShort_least_in_class
open Real Filter
open scoped Topology

namespace CarmichaelShort

theorem least_in_class (hGRH : ABCarmichael.GRHStatement) (θ : ℝ) (hθ : 0 < θ) (hθ' : θ < 1 / 2)
    (hS : SupplyOne θ) (τ : ℝ) (hτ : 2 < τ) (hτθ : τ < 1 / θ) (ε : ℝ) (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ a : ℤ, Int.gcd a m = 1 →
      a ≡ 1 [ZMOD (smoothPart m (Real.log m ^ τ) : ℤ)] →
      ∃ n : ℕ, IsCarmichael n ∧ (n : ℤ) ≡ a [ZMOD m] ∧ (n : ℝ) ≤ (m : ℝ) ^ (2 * τ / (τ - 2) + ε) := by
  p2m_close @P2MRelease.sol_CarmichaelShort_least_in_class

end CarmichaelShort
