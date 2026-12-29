import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2

namespace GP2aLowerHalf

theorem p244f_combin (Y : ℝ) (hY : 16 ≤ Y) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ Real.sqrt Y < p ∧ (p : ℝ) ≤ Y)
    (M : ℕ) (hM : 1 ≤ M) (hMd : ∀ p ∈ P, (p - 1) ∣ M)
    (κ : ℕ) (qs : Fin κ → ℕ) (hqp : ∀ j, (qs j).Prime)
    (hq : ∀ j, 0.55 * Y < (qs j : ℝ) ∧ (qs j : ℝ) < 0.95 * Y) (hqM : ∀ j, ¬ qs j ∣ M)
    (ω n' : ℕ) (hω : (P.filter fun p => p ∣ M).card ≤ ω) (hn' : n' + 2 * κ + ω ≤ P.card) :
    ∃ P' : Finset ℕ, P' ⊆ P ∧ P'.card = n' ∧ (∀ j, qs j ∉ P') ∧ 1 ≤ ctrlLprime M qs ∧
      (ctrlLprime M qs : ℝ) ≤ M * Y ^ κ ∧
      (∀ p ∈ P', Nat.Coprime p (ctrlLprime M qs) ∧ (p - 1) ∣ ctrlLprime M qs) ∧
      (∀ j, Nat.Coprime (qs j) (ctrlLprime M qs) ∧ (qs j - 1) ∣ ctrlLprime M qs) := by
  sorry

end GP2aLowerHalf
