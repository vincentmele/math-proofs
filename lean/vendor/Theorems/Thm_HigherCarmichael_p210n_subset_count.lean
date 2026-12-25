import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ABCarmichael
import Definitions.Def_HigherCarmichael
import P2MRelease.Close
import Proofs.Sol_HigherCarmichael_p210n_subset_count
open Real Filter
open scoped Topology

namespace HigherCarmichael

theorem p210n_subset_count (hGRH : ABCarmichael.GRHStatement) (σ b ε K : ℝ)
    (hσ : 0 < σ) (hb : 0 ≤ b) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h1 : σ + b < 1 / 2) (h2 : σ + 3 * b + 3 * ε < 1) :
    ∀ᶠ x : ℝ in atTop, ∀ M : ℕ, 2 ≤ M → Real.log M ≤ K * x ^ σ →
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ x / 2 < (p : ℝ) ∧ (p : ℝ) ≤ x ∧ Nat.Coprime p M) →
        x ^ (1 - b) ≤ (P.card : ℝ) →
        ∃ m : ℕ, x ^ (σ + 2 * b + 2 * ε) ≤ (m : ℝ) ∧ (m : ℝ) ≤ x ^ (σ + 2 * b + 2 * ε) + 1 ∧
          ∃ F : Finset (Finset ℕ), (∀ B ∈ F, B ⊆ P ∧ ∏ p ∈ B, p ≡ 1 [MOD M] ∧
              (1 - ε) * m ≤ (B.card : ℝ) ∧ (B.card : ℝ) ≤ (1 + ε) * m) ∧
            x ^ ((1 - σ - 3 * b - 5 * ε) * m) ≤ (F.card : ℝ) := by
  p2m_close @P2MRelease.sol_HigherCarmichael_p210n_subset_count

end HigherCarmichael
