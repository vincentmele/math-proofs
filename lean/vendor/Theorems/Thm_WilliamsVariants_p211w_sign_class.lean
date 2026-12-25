import Mathlib
import P2MRelease.Close
import Proofs.Sol_WilliamsVariants_p211w_sign_class

namespace WilliamsVariants

theorem p211w_sign_class
    (U : Finset ℕ) (q : ℕ → ℕ) (m t : ℕ)
    (hne : U.Nonempty)
    (hmod : ∀ u ∈ U, u % 24 = 11)
    (hq : ∀ u ∈ U, q u = 1 ∨ ((q u).Prime ∧ 3 < q u ∧ q u ∣ u + 1 ∧ ¬ (q u) ^ 2 ∣ u + 1))
    (hsign : ∀ u ∈ U, ∀ v ∈ U, ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 →
      ¬ (ℓ ∣ u - 1 ∧ ℓ ∣ v + 1))
    (hm : 1 < m) (hodd : Odd m) (ht : (t ^ 2 + 1) % m = 0)
    (hum : ∀ u ∈ U, u % m = t % m) :
    let d : ℕ → ℕ := fun u => (u ^ 2 - 1) / q u
    let L : ℕ := U.lcm d
    ∃ g : ℕ,
      g % 48 = 47 ∧
      g % m = t % m ∧
      (∀ u ∈ U, g ≡ u [MOD d u / 2]) ∧
      g ^ 2 ≡ 1 [MOD L] ∧
      Nat.Coprime g (2 * m * L) ∧
      Nat.Coprime L m := by
  p2m_close @P2MRelease.sol_WilliamsVariants_p211w_sign_class

end WilliamsVariants
