import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf

namespace GP2aLowerHalf

theorem admissible_consequences (C₁ X₀ B τ ε Y : ℝ) (hB : 2 < B) (hτ : 0 < τ) (hε₀ : 0 < ε)
    (hε₁ : ε < 1 / 2) (Cπ : ℝ) (hCπ : 1 ≤ Cπ)
    (hCheb : ∀ t : ℝ, 2 ≤ t → (Nat.primeCounting ⌊t⌋₊ : ℝ) ≤ Cπ * t / Real.log t)
    (hY : Admissible C₁ X₀ B τ ε Y) :
    ((∀ r : ℕ, r.Prime → Real.sqrt Y < r → smoothY B Y < r) ∧
      ∀ ℓ ∈ (Lpool B Y).primeFactors, (ℓ : ℝ) ≤ smoothY B Y) ∧
    (35 ≤ kappa B Y ∧ etaY B Y ≤ 1 / 4 ∧ Y ≤ Dmod B Y ∧
      Real.log (Dmod B Y) ≤ Cπ * smoothY B Y + (kappa B Y : ℝ) * Real.log Y ∧
      3 / 4 * (Npool B Y : ℝ) ≤ (nPrime B Y : ℝ) ∧ 9 * (kappa B Y : ℝ) ≤ 3 / 4 * (Npool B Y : ℝ)) ∧
    ((∀ p ∈ pool B Y, ABCarmichael.IsAdmissible 1 Set.univ p ∧ Real.sqrt Y < p ∧ (p : ℝ) ≤ Y) ∧
      X₀ ≤ Y ∧ Y ≤ Dmod B Y ∧ 0 < etaY B Y ∧ etaY B Y ≤ 1 / 3 ∧
      10 ^ 4 * C₁ * (Nat.totient 1 : ℝ) *
          (Real.sqrt Y * Real.log Y ^ 2 * Real.log (3 * Dmod B Y * 1)) ≤ etaY B Y ^ 2 * (Npool B Y : ℝ)) ∧
    (((kappa B Y : ℝ) + 1) * Kexc B Y * (0.71 : ℝ) ^ kappa B Y ≤ 1 / 100) ∧
    (∀ m : ℕ, 3 / 4 * Rminus B τ Y ≤ (m : ℝ) → (m : ℝ) ≤ Rplus τ Y →
      40 * Real.exp 2 * ((kappa B Y : ℝ) + 1) * Real.sqrt m * Dmod B Y *
        (3 * etaY B Y) ^ ((m : ℤ) - ⌈(kappa B Y : ℝ) / 2⌉) ≤ 1) := by
  sorry

end GP2aLowerHalf
