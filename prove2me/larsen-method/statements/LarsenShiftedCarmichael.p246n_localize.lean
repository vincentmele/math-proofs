import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem p246n_localize (k r : ℕ) (hk : 0 < k) (hr : r.Prime) (hrk : ¬ r ∣ k)
    (χ : DirichletCharacter ℂ k) (hχ : χ ^ r = 1) :
    ∃ (S : Finset ℕ) (ψ : (ℓ : ℕ) → DirichletCharacter ℂ ℓ), S ⊆ k.primeFactors ∧
      (∀ ℓ ∈ S, ψ ℓ ≠ 1 ∧ ψ ℓ ^ r = 1) ∧ (∀ ℓ ∉ S, ψ ℓ = 1) ∧
      ∀ n : ℕ, n.Coprime k → χ (n : ZMod k) = ∏ ℓ ∈ S, ψ ℓ (n : ZMod ℓ) := by
  sorry

end LarsenShiftedCarmichael
