import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ABCarmichael
import Definitions.Def_HigherCarmichael
import P2MRelease.Close
import Proofs.Sol_HigherCarmichael_p210n_root_pool
open Real Filter
open scoped Topology

namespace HigherCarmichael

theorem p210n_root_pool (hGRH : ABCarmichael.GRHStatement) (f : ℕ → ℕ) (C : ℕ → Prop) (r c : ℕ)
    (hf0 : ∀ p, 3 ≤ p → 2 ≤ f p) (hfle : ∀ p, f p ≤ 2 * p ^ 4)
    (hfcop : ∀ p, 1 ≤ p → Nat.Coprime p (f p))
    (hfmod : ∀ a b, 1 ≤ b → a ≡ b [MOD f b] → f b ∣ f a)
    (hrc : ∀ p, C p → r ∣ f p ∧ p % r = c)
    (hcompat : ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x → ∀ P₀ : Finset ℕ,
      (∀ p ∈ P₀, p.Prime ∧ (p : ℝ) ≤ x ∧ C p) → ∃ P₁ : Finset ℕ, P₁ ⊆ P₀ ∧
        x ^ (-ε) * (P₀.card : ℝ) ≤ (P₁.card : ℝ) ∧ ∃ g : ℕ, ∀ p ∈ P₁, g ≡ p [MOD f p])
    (σ β ε : ℝ) (hσ : 0 < σ) (hβ : 0 ≤ β) (hε : 0 < ε)
    (h1 : σ + β + 3 * ε < 1 / 2) (hS : SmoothSupply C f σ β) :
    ∃ K : ℝ, ∀ᶠ x : ℝ in atTop, ∃ (P : Finset ℕ) (p₀ : ℕ), p₀.Prime ∧ x < p₀ ∧
      Real.log p₀ ≤ K * x ^ σ ∧ 2 ≤ f p₀ ∧ Real.log (f p₀) ≤ K * x ^ σ ∧
      x ^ (1 - (β + 3 * ε)) ≤ (P.card : ℝ) ∧ p₀ % r = c ∧
      ∀ p ∈ P, p.Prime ∧ x / 2 < (p : ℝ) ∧ (p : ℝ) ≤ x ∧ Nat.Coprime p (f p₀) ∧
        f p ∣ f p₀ ∧ p₀ ≡ p [MOD f p] ∧ p % r = c := by
  p2m_close @P2MRelease.sol_HigherCarmichael_p210n_root_pool

end HigherCarmichael
