import P2MRelease.Close
import Proofs.Sol_Helfgott_large_sieve_weighted_book


import Mathlib
import Definitions.Def_V2T33_TIIDefs2

open Real Finset MeasureTheory

namespace Helfgott

/-- **The large sieve with weights** (Montgomery–Vaughan, Mathematika 20 (1973), (1.6)). -/
theorem large_sieve_weighted_book {ι : Type*} (s : Finset ι) (α δ : ι → ℝ)
    (hδ : ∀ r ∈ s, 0 < δ r)
    (hsep : ∀ r ∈ s, ∀ r' ∈ s, r ≠ r' → δ r ≤ |(α r - α r') - round (α r - α r')|)
    (M N : ℕ) (a : ℕ → ℂ) :
    ∑ r ∈ s, ((N : ℝ) + 3 / 2 * (δ r)⁻¹)⁻¹ *
        ‖∑ n ∈ Ioc M (M + N), a n * Helfgott.ebook (α r * n)‖ ^ 2 ≤
      ∑ n ∈ Ioc M (M + N), ‖a n‖ ^ 2 := by p2m_close @P2MRelease.sol_Helfgott_large_sieve_weighted_book

end Helfgott
