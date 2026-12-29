/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `Helfgott.large_sieve_weighted_book`, Prove2Me theorem e008f271-8889-5ae2-8870-87306a898d60
  https://prove2.me/theorems/e008f271-8889-5ae2-8870-87306a898d60
Statement by Barry_Wu, published 2026-12-12 05:27 UTC.
Proof used: accepted submission 548fad74-140a-4e9e-93ec-34fff37e07e3 by Barry Zhou,
  submitted 2026-12-12 20:10 UTC, accepted 2026-12-12 20:11 UTC;
  its module is `vendor/Proofs/Sol_Helfgott_large_sieve_weighted_book.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-12 05:27 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_Helfgott_large_sieve_weighted_book`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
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
