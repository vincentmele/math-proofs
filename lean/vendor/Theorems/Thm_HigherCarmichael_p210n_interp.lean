import Mathlib
import P2MRelease.Close
import Proofs.Sol_HigherCarmichael_p210n_interp
open Real Filter
open scoped Topology

namespace HigherCarmichael

theorem p210n_interp (Q : ℕ → Prop) (a κ e : ℝ) (ha : 0 < a) (hκ : 0 < κ) (he : 0 < e)
    (h : ∀ᶠ x : ℝ in atTop, ∃ m : ℕ, x ^ a ≤ (m : ℝ) ∧ (m : ℝ) ≤ x ^ a + 1 ∧
      ∃ F : Finset ℕ, (∀ n ∈ F, Q n ∧ (n : ℝ) ≤ x ^ (e * m)) ∧ x ^ (κ * m) ≤ (F.card : ℝ))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, T ^ (κ / e - ε) ≤ ({n : ℕ | Q n ∧ (n : ℝ) ≤ T}.ncard : ℝ) := by
  p2m_close @P2MRelease.sol_HigherCarmichael_p210n_interp

end HigherCarmichael
