import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem p246n_hyp_est (s : ℕ) (hs : 1 ≤ s) (a b h f : ℕ → ℝ) (κ E H A A' c c' : ℝ)
    (hκ : 0 ≤ κ) (hE : 0 ≤ E) (hA : 0 < A) (hA' : 0 < A') (hc : 0 < c) (hc' : 0 < c')
    (ha0 : ∀ n, 1 ≤ n → 0 ≤ a n)
    (ha1 : ∀ Y : ℝ, 1 ≤ Y → ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, a n / n ≤ (1 + Real.log Y) ^ s)
    (hb : ∀ n, 1 ≤ n → b n = ∑ x ∈ n.divisorsAntidiagonal, ((ArithmeticFunction.moebius x.1 : ℤ) : ℝ) * a x.2)
    (hb1 : ∀ Y : ℝ, 1 ≤ Y → ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, |b n| ≤ Y * (1 + Real.log Y) ^ s)
    (hf : ∀ q, 1 ≤ q → f q = ∑ x ∈ q.divisorsAntidiagonal, b x.1 * h x.2)
    (hI : ∀ Y : ℝ, 1 ≤ Y → |∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, a n - κ * Y| ≤ E * Y ^ (1 - 2 / ((s : ℝ) + 1)))
    (hh : ∀ N : ℕ, ∑ e ∈ Finset.Icc 1 N, |h e| * (e : ℝ) ^ (-(1 - 1 / ((s : ℝ) + 1))) ≤ H)
    (hM : ∀ y : ℝ, 2 ≤ y → |∑ d ∈ Finset.Icc 1 ⌊y⌋₊, ((ArithmeticFunction.moebius d : ℤ) : ℝ)| ≤
      A * y * Real.exp (-c * Real.sqrt (Real.log y)))
    (hm : ∀ y : ℝ, 2 ≤ y → |∑ d ∈ Finset.Icc 1 ⌊y⌋₊, ((ArithmeticFunction.moebius d : ℤ) : ℝ) / d| ≤
      A' * Real.exp (-c' * Real.sqrt (Real.log y)))
    (Q : ℝ) (hQ : 16 ≤ Q) :
    |∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, f q| ≤
      H * Q * ((κ * A' + 2 * A * (1 + Real.log Q) ^ s) * Real.exp (-(min c c' / 2) * Real.sqrt (Real.log Q)) +
        ((s : ℝ) + 3) * E * Q ^ (-1 / ((s : ℝ) + 1)) + (1 + Real.log Q) ^ s * Q ^ (-1 / (2 * ((s : ℝ) + 1)))) := by
  sorry

end LarsenShiftedCarmichael
