/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `Helfgott.sum_weighted_mu_sq_div_totient_book`, Prove2Me theorem 55024e84-e7d9-553c-8305-aa69c2fd378c
  https://prove2.me/theorems/55024e84-e7d9-553c-8305-aa69c2fd378c
Statement by Barry_Wu, published 2026-12-12 05:27 UTC.
Proof used: accepted submission 5ef51def-6f03-43d1-91a7-5a181a378e0f by Barry Zhou,
  submitted 2026-12-12 20:21 UTC, accepted 2026-12-12 20:22 UTC;
  its module is `vendor/Proofs/Sol_Helfgott_sum_weighted_mu_sq_div_totient_book.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-12 05:27 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_Helfgott_sum_weighted_mu_sq_div_totient_book`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import P2MRelease.Close
import Proofs.Sol_Helfgott_sum_weighted_mu_sq_div_totient_book


import Mathlib

open Real Finset MeasureTheory

namespace Helfgott

/-- **[MV73, Lemma 8]**-type lower bound for `∑ (1 + r/R)⁻¹ μ(r)²/φ(r)`. -/
theorem sum_weighted_mu_sq_div_totient_book {R : ℝ} (hR : 2 ≤ R) :
    Real.log R + 0.25068 ≤ ∑ r ∈ (Icc 1 ⌊R⌋₊).filter Squarefree,
      (1 + r / R)⁻¹ * (1 / Nat.totient r : ℝ) := by p2m_close @P2MRelease.sol_Helfgott_sum_weighted_mu_sq_div_totient_book

end Helfgott
