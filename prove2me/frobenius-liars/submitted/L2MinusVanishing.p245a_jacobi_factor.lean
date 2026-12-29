import Mathlib
import Definitions.Def_L2MinusVanishing

theorem solution (a : ℤ) (n : ℕ) (hn : n ≠ 0) :
    jacobiSym a n = ∏ p ∈ n.primeFactors, jacobiSym a p ^ n.factorization p := by
  have h := Nat.multiplicative_factorization (fun m => jacobiSym a m) ?_ (jacobiSym.one_right a) hn
  · rw [h, Finsupp.prod, Nat.support_factorization]
    apply Finset.prod_congr rfl
    intro p hp
    exact jacobiSym.pow_right a p _
  · intro x y hxy
    by_cases hx : x = 0
    · subst hx
      have : y = 1 := by simpa using hxy
      subst this; simp [jacobiSym.zero_right]
    by_cases hy : y = 0
    · subst hy
      have : x = 1 := by simpa using hxy
      subst this; simp [jacobiSym.zero_right]
    exact jacobiSym.mul_right' a hx hy
