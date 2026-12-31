import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem p246n_euler_tau (s : ℕ) (hs : 1 ≤ s) (a : ℕ → ℝ) (ha1 : a 1 = 1)
    (hamul : ∀ m n, m.Coprime n → a (m * n) = a m * a n)
    (haloc : ∀ ℓ, ℓ.Prime → ∃ (g : ℕ) (d : Fin g → ℕ), (∀ i, 1 ≤ d i) ∧ ∑ i, d i ≤ s ∧
      ∀ k, a (ℓ ^ k) = Nat.card {e : Fin g → ℕ // ∑ i, e i * d i = k}) :
    (∀ n, 1 ≤ n → 0 ≤ a n) ∧
      (∀ Y : ℝ, 1 ≤ Y → ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, a n / n ≤ (1 + Real.log Y) ^ s) ∧
      (∀ Y : ℝ, 1 ≤ Y → ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊,
        |∑ x ∈ n.divisorsAntidiagonal, ((ArithmeticFunction.moebius x.1 : ℤ) : ℝ) * a x.2| ≤
          Y * (1 + Real.log Y) ^ s) := by
  sorry

end LarsenShiftedCarmichael
