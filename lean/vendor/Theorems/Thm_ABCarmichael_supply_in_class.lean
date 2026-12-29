/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichael.supply_in_class`, Prove2Me theorem fda544bf-1f94-5882-b806-eacd329cc49d
  https://prove2.me/theorems/fda544bf-1f94-5882-b806-eacd329cc49d
Statement by vincentmele, published 2026-12-22 20:42 UTC.
Proof used: accepted submission 49211007-9cb4-4fcf-a4dd-7f7fdddb29a7 by vincentmele,
  submitted 2026-12-23 07:20 UTC, accepted 2026-12-23 08:05 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichael_supply_in_class.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-22 20:42 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichael_supply_in_class`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_supply_in_class
open Real Filter
open scoped Topology

namespace ABCarmichael

theorem supply_in_class (c : ℕ) (hc : 1 ≤ c) (a : ℤ) (ha : a ≠ 0) (hca : IsCoprime (c : ℤ) a)
    (k₁ : ℕ) (hk₁ : 1 ≤ k₁) (r : ℤ) (hr : IsCoprime r (k₁ : ℤ)) (β : ℝ) (hβ : beta0 < β)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, x ^ (1 - ε) ≤
      ({p : ℕ | p.Prime ∧ x < p ∧ (p : ℝ) ≤ 2 * x ∧ (p : ℤ) ≡ r [ZMOD k₁] ∧
        ∀ q ∈ ((c : ℤ) * p - a).natAbs.primeFactors, (q : ℝ) ≤ x ^ β}.ncard : ℝ) := by
  p2m_close @P2MRelease.sol_ABCarmichael_supply_in_class

end ABCarmichael
