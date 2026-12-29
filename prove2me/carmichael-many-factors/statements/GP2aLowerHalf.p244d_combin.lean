import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf

namespace GP2aLowerHalf

theorem p244d_combin (Y : ℝ) (hY : 16 ≤ Y) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ Real.sqrt Y < p ∧ (p : ℝ) ≤ Y)
    (Lm : ℕ) (hLm : 1 ≤ Lm) (hLmd : ∀ p ∈ P, (p - 1) ∣ Lm)
    (hLmc : ∀ r : ℕ, r.Prime → Real.sqrt Y < r → ¬ r ∣ Lm)
    (κ : ℕ) (qs : Fin κ → ℕ) (hqp : ∀ j, (qs j).Prime)
    (hq : ∀ j, 0.55 * Y < (qs j : ℝ) ∧ (qs j : ℝ) < 0.95 * Y) (n' : ℕ)
    (hn' : n' + 2 * κ ≤ P.card) :
    ∃ (P' : Finset ℕ) (L' : ℕ), P' ⊆ P ∧ P'.card = n' ∧ (∀ j, qs j ∉ P') ∧ 1 ≤ L' ∧
      (L' : ℝ) ≤ Lm * Y ^ κ ∧ (∀ p ∈ P, (p - 1) ∣ L') ∧ (∀ j, (qs j - 1) ∣ L') ∧
      (∀ p ∈ P', Nat.Coprime p L') ∧ (∀ j, Nat.Coprime (qs j) L') := by
  sorry

end GP2aLowerHalf
