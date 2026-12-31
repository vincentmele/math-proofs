import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

open Classical in
theorem p246n_sieve (s : ℕ) (hs : 0 < s) (P : Finset ℕ) (Q : ℝ)
    (Z : Finset ((ℓ : ℕ) → DirichletCharacter ℂ ℓ))
    (hZ : ∀ Ψ ∈ Z, ∃ T : Finset ℕ, (∀ ℓ ∈ T, ℓ.Prime ∧ Ψ ℓ ≠ 1 ∧ Ψ ℓ ^ s = 1) ∧ (∀ ℓ ∉ T, Ψ ℓ = 1) ∧
      ((∏ ℓ ∈ T, ℓ : ℕ) : ℝ) ≤ Q ∧ (P.card : ℝ) ≤ 2 * ‖∑ p ∈ P, ∏ ℓ ∈ T, Ψ ℓ (p : ZMod ℓ)‖) :
    (Z.card : ℝ) * (P.card : ℝ) ^ 2 ≤
      4 * ((P.card : ℝ) * ∑ q ∈ (Finset.Icc 1 ⌊Q⌋₊).filter Squarefree, ((s - 1 : ℕ) : ℝ) ^ q.primeFactors.card +
        ∑ p ∈ P, ∑ p' ∈ P.erase p, |∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (if Squarefree q then
          ∏ ℓ ∈ q.primeFactors, ((Nat.card {z : ZMod ℓ // z ^ s = ((p * p' ^ (s - 1) : ℕ) : ZMod ℓ)} : ℝ) - 1)
          else 0)|) := by
  sorry

end LarsenShiftedCarmichael
