import Definitions.Def_Helfgott_WeightedCounting
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

open scoped BigOperators

namespace Helfgott

def IsOddPrime (n : ℕ) : Prop := Nat.Prime n ∧ Odd n

noncomputable def badTripleIndices (N : ℕ) : Finset ((ℕ × ℕ) × ℕ) := by
  classical
  exact (tripleIndices N).filter
    (fun t => ¬ (IsOddPrime t.1.1 ∧ IsOddPrime t.1.2 ∧ IsOddPrime t.2))

noncomputable def weightedTripleTerm (a b : ℕ → ℝ) (t : (ℕ × ℕ) × ℕ) : ℝ :=
  (ArithmeticFunction.vonMangoldt t.1.1 : ℝ) *
    (ArithmeticFunction.vonMangoldt t.1.2 : ℝ) *
    (ArithmeticFunction.vonMangoldt t.2 : ℝ) * (a t.1.1 * a t.1.2 * b t.2)

end Helfgott
