import Mathlib
import P2MRelease.Close
import Proofs.Sol_HigherCarmichael_p210c_colour
open Real Filter
open scoped Topology

namespace HigherCarmichael

theorem p210c_colour (K : ℕ) (hK : 0 < K) (W : ℕ → Finset ℕ) (res : ℕ → ℕ → ℕ) (P : Finset ℕ)
    (hcol : ∀ ℓ, ((P.filter (fun p => ℓ ∈ W p)).image (res ℓ)).card ≤ K) :
    ∃ P₁ ⊆ P, (∀ ℓ, ∀ p ∈ P₁, ∀ q ∈ P₁, ℓ ∈ W p → ℓ ∈ W q → res ℓ p = res ℓ q) ∧
      ∑ p ∈ P, ((K : ℝ)⁻¹) ^ (W p).card ≤ (P₁.card : ℝ) := by
  p2m_close @P2MRelease.sol_HigherCarmichael_p210c_colour

end HigherCarmichael
