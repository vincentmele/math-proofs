import Mathlib
import Theorems.Thm_Helfgott_large_sieve_weighted_book
open Real Finset
open scoped BigOperators Classical

namespace Helfgott

private theorem large_sieve_weighted_core {ι : Type*} (s : Finset ι) (α δ : ι → ℝ)
    (hδ : ∀ r ∈ s, 0 < δ r)
    (hsep : ∀ r ∈ s, ∀ r' ∈ s, r ≠ r' → δ r ≤ |(α r - α r') - round (α r - α r')|)
    (M N : ℕ) (a : ℕ → ℂ) :
    ∑ r ∈ s, ((N : ℝ) + 3 / 2 * (δ r)⁻¹)⁻¹ * ‖∑ n ∈ Ioc M (M + N), a n * Complex.exp (2 * Real.pi * Complex.I * (α r * n))‖ ^ 2 ≤
      ∑ n ∈ Ioc M (M + N), ‖a n‖ ^ 2 := by
  simpa [Helfgott.ebook] using Helfgott.large_sieve_weighted_book s α δ hδ hsep M N a

end Helfgott

theorem _root_.P2MRelease.sol_Helfgott_large_sieve_weighted_core {ι : Type*} (s : Finset ι) (α δ : ι → ℝ)
    (hδ : ∀ r ∈ s, 0 < δ r)
    (hsep : ∀ r ∈ s, ∀ r' ∈ s, r ≠ r' → δ r ≤ |(α r - α r') - round (α r - α r')|)
    (M N : ℕ) (a : ℕ → ℂ) :
    ∑ r ∈ s, ((N : ℝ) + 3 / 2 * (δ r)⁻¹)⁻¹ * ‖∑ n ∈ Ioc M (M + N), a n * Complex.exp (2 * Real.pi * Complex.I * (α r * n))‖ ^ 2 ≤
      ∑ n ∈ Ioc M (M + N), ‖a n‖ ^ 2 :=
  Helfgott.large_sieve_weighted_core s α δ hδ hsep M N a
