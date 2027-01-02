import Mathlib

namespace PomeranceWagstaffBases

theorem power_residue_primes_of_frobenius
    (hF : ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
      [IsGalois K L] (σ : L ≃ₐ[K] L) (S : Finset ℕ),
      ∃ p : ℕ, p.Prime ∧ p ∉ S ∧ ∃ P : Ideal (NumberField.RingOfIntegers L), P.IsMaximal ∧
        (p : NumberField.RingOfIntegers L) ∈ P ∧ IsArithFrobAt ℤ σ P)
    (a ℓ W c : ℕ) (ha : 2 ≤ a) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (hW : 0 < W) (hℓW : ℓ ∣ W) (hc : Nat.Coprime c W) (hc1 : c ≡ 1 [MOD ℓ]) :
    {p : ℕ | p.Prime ∧ (∃ j : ℕ, Nat.Coprime j (orderOf (c : ZMod W)) ∧ p ≡ c ^ j [MOD W]) ∧
      ∃ x : ZMod p, x ^ ℓ = (a : ZMod p)}.Infinite := by
  sorry

end PomeranceWagstaffBases
