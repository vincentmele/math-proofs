import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf

namespace GP2aLowerHalf

theorem exact_size_fourier_cauchy {κ : ℕ} (P P' : Finset ℕ) (hPne : P.Nonempty)
    (hPp : ∀ p ∈ P, p.Prime) (hP' : P' ⊆ P) (qs : Fin κ → ℕ) (hqp : ∀ j, (qs j).Prime)
    (hqinj : Function.Injective qs) (hqP' : ∀ j, qs j ∉ P') (L' : ℕ) (hL' : 1 ≤ L')
    (hcopP' : ∀ p ∈ P', Nat.Coprime p L') (hcopq : ∀ j, Nat.Coprime (qs j) L')
    (D : ℝ) (hD : (L' : ℝ) ≤ D) (η : ℝ) (hη : 0 < η)
    (m : ℕ) (hm : 1 ≤ m) (hmn : m < P'.card) (ρ : ℝ) (hρ : ρ = (m : ℝ) / P'.card)
    (hη3 : η ≤ 1 / 3) (hρη : ρ ≤ η) (hρ4 : ρ ≤ 1 / 4)
    (hsum : η * P.card + ((P \ P').card : ℝ) ≤ 3 * η * P'.card)
    (g : ℤ) (hg : IsCoprime g (L' : ℤ)) :
    (Nat.totient L' : ℝ)⁻¹ *
      (3 / (20 * ((κ : ℝ) + 1) * Real.sqrt m) -
        ((1 - 2 * ρ) ^ (P \ P').card)⁻¹ *
          ∑ᶠ x ∈ {x | x ∈ ABCarmichael.exceptionalChars P D η ∧ x.2 ≠ 1 ∧ x.1 ∣ L'},
            (∫ θ in (0 : ℝ)..1,
              ABCarmichaelOmega.poolWeight P ρ x θ *
                ∏ j, ‖(1 + x.2 ((qs j : ℕ) : ZMod x.1) * ABCarmichaelOmega.phase θ) / 2‖) -
        (Nat.totient L' : ℝ) *
          ((3 * η) ^ ((m : ℤ) - ⌈(κ : ℝ) / 2⌉) *
            Real.exp (4 / 3 * ρ * m + (m : ℝ) ^ 2 / (5 * η ^ 2 * P'.card)))) ≤
      ABCarmichaelOmega.subsetProductSizeProb P' qs ρ L' g (m + κ / 2) := by
  sorry

end GP2aLowerHalf
