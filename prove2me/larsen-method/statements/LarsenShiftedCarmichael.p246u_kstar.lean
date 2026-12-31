import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

open Classical in
theorem p246u_kstar (α γ c₀ : ℝ) (hγα : γ < α) (hc₀ : 0 < c₀) :
    ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → ∀ x : ℝ, Real.exp 1 ≤ Real.log x → Real.log x ≤ y ^ γ →
    ∀ Q : Finset ℕ, (∀ q ∈ Q, q.Prime) →
      (∀ p : ℕ, p.Prime → p ≠ 2 → ∀ q ∈ Q, q ≡ 1 [MOD p] → y ^ α ≤ (p : ℝ)) →
    ∀ D : Finset ℕ, D.Nonempty → (∀ d ∈ D, Nat.Coprime d (∏ q ∈ Q, q)) →
      (∀ p : ℕ, p.Prime → p ≠ 2 → 1 < ∏ q ∈ Q.filter (fun q => q ≡ 1 [MOD p]), q →
        ∀ c : ℕ, Nat.Coprime c (∏ q ∈ Q.filter (fun q => q ≡ 1 [MOD p]), q) →
          ((D.filter fun d => d ≡ c [MOD ∏ q ∈ Q.filter (fun q => q ≡ 1 [MOD p]), q]).card : ℝ) ≤
            2 * D.card / Nat.totient (∏ q ∈ Q.filter (fun q => q ≡ 1 [MOD p]), q)) →
    ∀ k : ℕ, Nat.Coprime k (∏ q ∈ Q, q) → ∀ σ : ℤ, ∀ H : Subgroup (ZMod (∏ q ∈ Q, q))ˣ, H ≠ ⊤ →
      Odd H.index →
      ((D.filter fun d => ∃ u ∈ H, (u : ZMod (∏ q ∈ Q, q)) =
          ((((d * k : ℕ) : ℤ) + σ : ℤ) : ZMod (∏ q ∈ Q, q))).card : ℝ) <
        c₀ * D.card / (Real.log x * Real.log (Real.log x)) := by
  sorry

end LarsenShiftedCarmichael
