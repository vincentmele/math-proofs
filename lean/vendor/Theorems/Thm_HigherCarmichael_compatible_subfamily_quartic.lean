/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `HigherCarmichael.compatible_subfamily_quartic`, Prove2Me theorem f1892a65-6989-57b8-bacf-4244fc297e66
  https://prove2.me/theorems/f1892a65-6989-57b8-bacf-4244fc297e66
Statement by vincentmele, published 2026-12-24 16:25 UTC.
Proof used: accepted submission e1920c1c-ee4e-4df0-b9d4-78642fb5080f by vincentmele,
  submitted 2026-12-24 17:12 UTC, accepted 2026-12-24 17:13 UTC;
  its module is `vendor/Proofs/Sol_HigherCarmichael_compatible_subfamily_quartic.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-24 16:25 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_HigherCarmichael_compatible_subfamily_quartic`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ABCarmichael
import Definitions.Def_HigherCarmichael
import P2MRelease.Close
import Proofs.Sol_HigherCarmichael_compatible_subfamily_quartic
open Real Filter
open scoped Topology

namespace HigherCarmichael

theorem compatible_subfamily_quartic (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x → ∀ P₀ : Finset ℕ,
      (∀ p ∈ P₀, p.Prime ∧ (p : ℝ) ≤ x ∧ p % 72 = 11) →
      ∃ P₁ : Finset ℕ, P₁ ⊆ P₀ ∧ x ^ (-ε) * (P₀.card : ℝ) ≤ (P₁.card : ℝ) ∧
        ∃ g : ℕ, ∀ p ∈ P₁, g ≡ p [MOD (p + 1) * (p ^ 3 - 1)] := by p2m_close @P2MRelease.sol_HigherCarmichael_compatible_subfamily_quartic

end HigherCarmichael
