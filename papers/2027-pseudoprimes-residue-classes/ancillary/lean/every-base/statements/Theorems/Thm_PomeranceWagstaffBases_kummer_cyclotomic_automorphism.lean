import Mathlib

namespace PomeranceWagstaffBases

theorem kummer_cyclotomic_automorphism (W ℓ a c : ℕ) (hW : 0 < W) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (hℓW : ℓ ∣ W) (ha : 0 < a) (hc : Nat.Coprime c W) (hc1 : c ≡ 1 [MOD ℓ])
    (L : Type) [Field L] [NumberField L]
    [Polynomial.IsSplittingField ℚ L
      ((Polynomial.X ^ W - 1) * (Polynomial.X ^ ℓ - Polynomial.C (a : ℚ)))]
    (α ζ : L) (hα : α ^ ℓ = (a : L)) (hζ : IsPrimitiveRoot ζ W) :
    ∃ σ : L ≃ₐ[ℚ] L, σ α = α ∧ σ ζ = ζ ^ c := by
  sorry

end PomeranceWagstaffBases
