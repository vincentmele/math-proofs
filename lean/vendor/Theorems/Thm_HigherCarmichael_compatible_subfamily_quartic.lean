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
