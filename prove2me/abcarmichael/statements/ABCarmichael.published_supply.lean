import Mathlib
import Definitions.Def_ABCarmichael
open Real Filter
open scoped Topology

namespace ABCarmichael

theorem published_supply (a : ℤ) (ha : a ≠ 0) (e : ℕ) (he : 1 ≤ e)
    (hrad : ∀ p ∈ e.primeFactors, (p : ℤ) ∣ a) :
    (∀ α : ℝ, (2961 : ℝ) / 10000 ≤ α → α < 1 → Supply 1 a e α) ∧
    (0 < a → ∀ α : ℝ, lichtmanExp < α → α < 1 → Supply 1 a e α) := by
  sorry

end ABCarmichael
