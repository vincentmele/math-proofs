/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `HigherCarmichael.compatible_subfamily_cubic`, Prove2Me theorem 2f27a1d8-92e6-5ebd-89a5-c9e050443a87
  https://prove2.me/theorems/2f27a1d8-92e6-5ebd-89a5-c9e050443a87
Statement by vincentmele, published 2026-12-24 16:24 UTC.
Proof used: accepted submission cc0579f9-cdf2-49dc-abb2-7840252bc665 by vincentmele,
  submitted 2026-12-24 17:11 UTC, accepted 2026-12-24 17:12 UTC;
  its module is `vendor/Proofs/Sol_HigherCarmichael_compatible_subfamily_cubic.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-24 16:24 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_HigherCarmichael_compatible_subfamily_cubic`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ABCarmichael
import Definitions.Def_HigherCarmichael
import P2MRelease.Close
import Proofs.Sol_HigherCarmichael_compatible_subfamily_cubic
open Real Filter
open scoped Topology

namespace HigherCarmichael

theorem compatible_subfamily_cubic (r c : ℕ) (hr : r.Prime) (hcr : c < r) (hc3 : c ^ 3 % r = 1)
    (hc1 : c ≠ 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x → ∀ P₀ : Finset ℕ,
      (∀ p ∈ P₀, p.Prime ∧ (p : ℝ) ≤ x ∧ p % 12 = 11 ∧ p % r = c) →
      ∃ P₁ : Finset ℕ, P₁ ⊆ P₀ ∧ x ^ (-ε) * (P₀.card : ℝ) ≤ (P₁.card : ℝ) ∧
        ∃ g : ℕ, ∀ p ∈ P₁, g ≡ p [MOD p ^ 3 - 1] := by p2m_close @P2MRelease.sol_HigherCarmichael_compatible_subfamily_cubic

end HigherCarmichael
