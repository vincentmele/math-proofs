import Mathlib
import Definitions.Def_ABCarmichael
open Real Filter
open scoped Topology

namespace ABCarmichael

theorem supply_corollary (α : ℝ) (hα₀ : beta0 < α) (hα₁ : α < 1) :
    (∀ (a : ℤ) (e : ℕ), a ≠ 0 → 1 ≤ e → (Even a ∨ Odd e) → Supply 1 a e α) ∧
    (∀ (c : ℕ) (a : ℤ), 1 ≤ c → a ≠ 0 → IsCoprime (c : ℤ) a →
      Supply c a (a * c).natAbs α) := by
  sorry

end ABCarmichael
