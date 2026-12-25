import Mathlib

namespace WilliamsVariants

theorem p211w_root
    (U : Finset ℕ) (q : ℕ → ℕ) (m t : ℕ)
    (hne : U.Nonempty)
    (hmod : ∀ u ∈ U, u % 24 = 11)
    (hq : ∀ u ∈ U, q u = 1 ∨ ((q u).Prime ∧ 3 < q u ∧ q u ∣ u + 1 ∧ ¬ (q u) ^ 2 ∣ u + 1))
    (hsign : ∀ u ∈ U, ∀ v ∈ U, ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 →
      ¬ (ℓ ∣ u - 1 ∧ ℓ ∣ v + 1))
    (hm : 1 < m) (hodd : Odd m) (ht : (t ^ 2 + 1) % m = 0)
    (hum : ∀ u ∈ U, u % m = t % m)
    (C_pp Z0p : ℝ) (hCpp : 0 < C_pp)
    (hprog : ∀ Z : ℝ, Z0p ≤ Z → ∀ L : ℕ, 2 ≤ L → ∀ g : ℕ,
      Nat.Coprime g L →
        ∃ p0 : ℕ, p0.Prime ∧ Z < p0 ∧ p0 ≡ g [MOD L] ∧
          Real.log p0 ≤ C_pp * Real.log (L * Z))
    (Z : ℝ) (hZ : Z0p ≤ Z) (hZ2 : 2 ≤ Z) :
    let d : ℕ → ℕ := fun u => (u ^ 2 - 1) / q u
    let L : ℕ := U.lcm d
    ∃ p0 : ℕ, p0.Prime ∧ Z < p0 ∧
      p0 % 48 = 47 ∧ p0 % m = t % m ∧
      (∀ u ∈ U, p0 ≡ u [MOD d u / 2]) ∧
      L ∣ p0 ^ 2 - 1 ∧
      (∀ u ∈ U, d u ∣ p0 ^ 2 - 1) ∧
      Real.log p0 ≤ C_pp * Real.log ((2 * m * L) * Z) := by
  sorry

end WilliamsVariants
