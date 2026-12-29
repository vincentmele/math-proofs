/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `Helfgott.large_sieve_weighted_core`, Prove2Me theorem fd72052e-45df-5b2f-bb1f-ada4e614e20b
  https://prove2.me/theorems/fd72052e-45df-5b2f-bb1f-ada4e614e20b
Statement by Barry_Wu, published 2026-12-14 01:32 UTC.
Proof used: accepted submission 8252d240-66b8-4c9a-86f8-ffff678797e3 by Barry_Wu,
  submitted 2026-12-14 01:34 UTC, accepted 2026-12-14 01:35 UTC;
  its module is `vendor/Proofs/Sol_Helfgott_large_sieve_weighted_core.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-14 01:32 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_Helfgott_large_sieve_weighted_core`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_Helfgott_large_sieve_weighted_core
open Real Finset
open scoped BigOperators Classical

namespace Helfgott
theorem large_sieve_weighted_core {ι : Type*} (s : Finset ι) (α δ : ι → ℝ)
    (hδ : ∀ r ∈ s, 0 < δ r)
    (hsep : ∀ r ∈ s, ∀ r' ∈ s, r ≠ r' → δ r ≤ |(α r - α r') - round (α r - α r')|)
    (M N : ℕ) (a : ℕ → ℂ) :
    ∑ r ∈ s, ((N : ℝ) + 3 / 2 * (δ r)⁻¹)⁻¹ * ‖∑ n ∈ Ioc M (M + N), a n * Complex.exp (2 * Real.pi * Complex.I * (α r * n))‖ ^ 2 ≤
      ∑ n ∈ Ioc M (M + N), ‖a n‖ ^ 2 := by p2m_close @P2MRelease.sol_Helfgott_large_sieve_weighted_core
end Helfgott
