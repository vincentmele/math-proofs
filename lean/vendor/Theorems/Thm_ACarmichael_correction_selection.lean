import Mathlib
import P2MRelease.Close
import Proofs.Sol_ACarmichael_correction_selection
open Real Filter
open scoped Topology

namespace ACarmichael

theorem correction_selection (A : Finset ℕ) (hA : 0 < A.card) (𝒳 : Finset (ℕ → ℂ)) (s : ℤ)
    (c : ℝ) (k : ℕ)
    (hc : ∀ f ∈ 𝒳, ∑ q ∈ A, ‖(1 + f q) / 2‖ ^ 2 ≤ c * A.card)
    (hk : 8 * (𝒳.card : ℝ) * Real.sqrt c ^ k + 2 * (k : ℝ) ^ 2 / A.card < 1) :
    ∃ Q : Finset ℕ, Q ⊆ A ∧ Q.card = k ∧
      (∀ q ∈ Q, ∀ q' ∈ Q, q ≠ q' → (q : ℤ) ≠ q' + s) ∧
      ∑ f ∈ 𝒳, ∏ q ∈ Q, ‖(1 + f q) / 2‖ < 1 / 8 := by
  p2m_close @P2MRelease.sol_ACarmichael_correction_selection

end ACarmichael
