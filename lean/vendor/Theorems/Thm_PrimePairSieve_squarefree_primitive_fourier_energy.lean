import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Nat.Squarefree
import P2MRelease.Close
import Proofs.Sol_PrimePairSieve_squarefree_primitive_fourier_energy
open scoped BigOperators
set_option autoImplicit false

theorem PrimePairSieve_squarefree_primitive_fourier_energy
    (q : ℕ) [NeZero q] (d : ℕ) (hq : Squarefree q) (hd : 2 ∣ d)
    (A : Finset ℕ)
    (hA : ∀ n ∈ A, ∀ p ∈ q.primeFactors, ¬ p ∣ n*(n+d)) :
    (∏ p ∈ q.primeFactors,
      if p ∣ d then 1 / ((p : ℝ)-1) else 2 / ((p : ℝ)-2)) * (A.card : ℝ)^2 ≤
      ∑ u : (ZMod q)ˣ, ‖∑ n ∈ A, ZMod.stdAddChar (u.val*(n : ZMod q))‖^2 := by p2m_close @P2MRelease.sol_PrimePairSieve_squarefree_primitive_fourier_energy
