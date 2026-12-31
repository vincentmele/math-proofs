/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `HughesCSP.Paper.pollack_brun_upper_corrected`, Prove2Me theorem bb79a02d-9587-5afd-b1d1-a5fe1d321222
  https://prove2.me/theorems/bb79a02d-9587-5afd-b1d1-a5fe1d321222
Statement by vincentmele, published 2026-12-22 01:18 UTC.
Proof used: accepted submission 56aa9bd0-373b-4adf-8f18-665fbcd1254a by vincentmele,
  submitted 2026-12-22 01:37 UTC, accepted 2026-12-22 01:40 UTC;
  its module is `vendor/Proofs/Sol_HughesCSP_Paper_pollack_brun_upper_corrected.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-22 01:18 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_HughesCSP_Paper_pollack_brun_upper_corrected`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_HughesCSP_Paper_pollack_brun_upper_corrected

import Mathlib

-- Clean-room statement of the generalized upper-bound sieve used in Pollack
-- (Glasgow Math. J. 62 (2020), 187-199), Sections 2.4-2.5, written from the paper's
-- mathematics and the local clean-room Pollack/Shiu files. No forbidden author file was opened.
--
-- Target name: HughesCSP.Paper.pollack_brun_upper_corrected (canonical name announced 2026-12-22).

namespace HughesCSP.Paper

open Finset

/-- Upper-bound Selberg/Brun sieve for an integer interval with at most `k + 1` forbidden
residue classes per prime `p ≤ z`, the zero class included, in the multiplicative-weight
form used by Pollack's categories (2) and (3).

For each prime `p ≤ z`, `Ω p ⊆ {0, …, p - 1}` contains `0`, `ν p + 1 ≤ |Ω p| ≤ k + 1`,
and `ν p < p`, `ν p ≤ k`. Then the number of `n ∈ (A, B]` avoiding all classes `Ω p` is at
most
`C * (B - A)/log z * ∏_{p ≤ z} (1 - ν p / p) + C * z^2 * (1 + log z)^(3(k+1))`.
The error term is explicit and independent of `A`, `B`, `ν`, `Ω`; the threshold `Z0`
and the constant `C` depend only on `k`. -/
theorem pollack_brun_upper_corrected :
  ∀ (k : ℕ), ∃ C Z0 : ℝ, 0 < C ∧ 2 ≤ Z0 ∧
    ∀ (z : ℕ), Z0 ≤ (z : ℝ) → ∀ (A B : ℕ) (ν : ℕ → ℕ) (Ω : ℕ → Finset ℕ),
      (∀ p ∈ Nat.primesLE z,
        0 ∈ Ω p ∧ Ω p ⊆ Finset.range p ∧ ν p < p ∧ ν p ≤ k ∧
          ν p + 1 ≤ (Ω p).card ∧ (Ω p).card ≤ k + 1) →
      (((Finset.Ioc A B).filter
          (fun n : ℕ => ∀ p ∈ Nat.primesLE z, n % p ∉ Ω p)).card : ℝ) ≤
        C * ((((B - A : ℕ) : ℝ) / Real.log (z : ℝ)) *
              ∏ p ∈ Nat.primesLE z, (1 - (ν p : ℝ) / (p : ℝ))) +
          C * (z : ℝ) ^ 2 *
              (1 + Real.log (z : ℝ)) ^ (3 * (k + 1)) := by
  p2m_close @P2MRelease.sol_HughesCSP_Paper_pollack_brun_upper_corrected

end HughesCSP.Paper
