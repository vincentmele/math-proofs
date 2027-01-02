import Mathlib
import Definitions.Def_PomeranceWagstaff
import Definitions.Def_PomeranceWagstaffBases
import PWExist3
import Head_odd_classes_count
import Head_even_classes_count

namespace PomeranceWagstaffBases

open PomeranceWagstaff in
theorem counts_of_inputs
    (hS : ∀ (m q₀ : ℕ) (a₀ : ℤ) (ℓ₀ : ℕ), 0 < m → 0 < q₀ → Even q₀ → Int.gcd a₀ q₀ = 1 →
      Int.gcd (a₀ - 1) q₀ = 2 → 0 < ℓ₀ →
      ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
        x ^ ((1 : ℝ) / 108 - ε) < ((Seeds m q₀ a₀ ℓ₀ x).ncard : ℝ))
    (hM : ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (α : ℤ) (G : ℕ), 0 < q → 4 ∣ q → χ ^ 2 = 1 →
      Int.gcd α q = 1 → 0 < G →
      (ResidueFactorization q χ α ↔ ∃ P : ℕ, IsMultiplier q χ α G P))
    (hR : ∀ a q α : ℕ, 1 ≤ a → 0 < q → 4 * a ∣ q → Nat.Coprime α q → jacobiSym (a : ℤ) α = 1 →
      (((3 ∣ q → (α ≡ 1 [MOD 3] ↔ α ≡ 1 [MOD 4])) ∧
          (sqfPart a = 5 ∨ sqfPart a = 15 → (α ≡ 1 [MOD 5] ↔ α ≡ 1 [MOD 4]))) →
        ∃ u : Fin (if α ≡ 1 [MOD 4] then 2 else 3) → ℕ,
          (∀ i, IsAdmissible q (u i) ∧ jacobiSym (a : ℤ) (u i) = 1) ∧ ∏ i, u i ≡ α [MOD q]) ∧
      (¬ ((3 ∣ q → (α ≡ 1 [MOD 3] ↔ α ≡ 1 [MOD 4])) ∧
          (sqfPart a = 5 ∨ sqfPart a = 15 → (α ≡ 1 [MOD 5] ↔ α ≡ 1 [MOD 4]))) →
        ∀ (k : ℕ) (u : Fin k → ℕ), 2 ≤ k →
          (∀ i, IsAdmissible q (u i) ∧ jacobiSym (a : ℤ) (u i) = 1) → ¬ ∏ i, u i ≡ α [MOD q]))
    (hA : ∀ a ℓ W c : ℕ, 2 ≤ a → ℓ.Prime → ℓ ≠ 2 → 0 < W → ℓ ∣ W → Nat.Coprime c W →
      c ≡ 1 [MOD ℓ] →
      {p : ℕ | p.Prime ∧ (∃ j : ℕ, Nat.Coprime j (orderOf (c : ZMod W)) ∧ p ≡ c ^ j [MOD W]) ∧
        ∃ x : ZMod p, x ^ ℓ = (a : ZMod p)}.Infinite) :
    (∀ a r m : ℕ, 2 ≤ a → 0 < m → ¬ Even (Nat.gcd r m) → CondH a r m → CondG a r m →
      ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
        x ^ ((1 : ℝ) / 108 - ε) <
          ({n : ℕ | (n : ℝ) ≤ x ∧ n ≡ r [MOD m] ∧ Odd n ∧ IsPseudoprime a n}.ncard : ℝ)) ∧
    (∀ a r m : ℕ, 2 ≤ a → 0 < m → Even (Nat.gcd r m) → CondH a r m → CondIIIstar a r m →
      ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
        x ^ ((1 : ℝ) / 108 - ε) <
          ({n : ℕ | (n : ℝ) ≤ x ∧ n ≡ r [MOD m] ∧ IsPseudoprime a n}.ncard : ℝ)) := by
  -- the four inputs are theorems here (stages 5b to 5d); the conclusion follows from `odd_classes_count` and `even_classes_count`
  exact ⟨fun a r m ha hm hg hH hG ε hε => odd_classes_count a r m ha hm hg hH hG ε hε,
    fun a r m ha hm hev hH hIII ε hε => even_classes_count a r m ha hm hev hH hIII ε hε⟩

end PomeranceWagstaffBases
