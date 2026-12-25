import Mathlib
import Definitions.Def_ABCarmichael
open Real Filter
open scoped Topology

namespace ABCarmichael

theorem count_rad (hGRH : GRHStatement) (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hrad : ∀ p ∈ b.natAbs.primeFactors, (p : ℤ) ∣ a) (ε : ℝ) (hε : 0 < ε) :
    (∀ᶠ T : ℝ in atTop,
      T ^ ((7039 : ℝ) / 10000 - ε) ≤ countCoprime a b T ∧
      T ^ ((7039 : ℝ) / 10000 - ε) ≤ countPrimeTo a b (2 * a * b) T) ∧
    (0 < a → ∀ᶠ T : ℝ in atTop,
      T ^ (1 - lichtmanExp - ε) ≤ countCoprime a b T ∧
      T ^ (1 - lichtmanExp - ε) ≤ countPrimeTo a b (2 * a * b) T) := by
  sorry

end ABCarmichael
