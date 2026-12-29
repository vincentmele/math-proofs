/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `L2MinusVanishing.p245f_n2_sums`, Prove2Me theorem 14790109-903b-5ad5-8612-9664a3f0bc0e
  https://prove2.me/theorems/14790109-903b-5ad5-8612-9664a3f0bc0e
Statement by vincentmele, published 2026-12-27 01:32 UTC.
Proof used: accepted submission 92cad135-96e5-4bad-85c6-51625375a505 by vincentmele,
  submitted 2026-12-27 02:05 UTC, accepted 2026-12-27 02:08 UTC;
  its module is `vendor/Proofs/Sol_L2MinusVanishing_p245f_n2_sums.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 01:32 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_L2MinusVanishing_p245f_n2_sums`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import P2MRelease.Close
import Proofs.Sol_L2MinusVanishing_p245f_n2_sums

namespace L2MinusVanishing

open Classical in
theorem p245f_n2_sums (c : ℝ) (h0 : 0 ≤ c) (h1 : c < 1) : ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    x * (∑ ℓ ∈ (Finset.Icc 1 (⌊Tpar x⌋₊ + 1)).filter (fun ℓ : ℕ => ℓ.Prime ∧ Bpar x ≤ ℓ),
        (1 / (ℓ : ℝ)) * ∑ p ∈ (Finset.Icc 1 ⌊Tpar x⌋₊).filter
          (fun p : ℕ => p.Prime ∧ (p % ℓ = 1 ∨ p % ℓ = ℓ - 1)), 1 / (p : ℝ)) +
    ∑ ℓ ∈ (Finset.Icc 1 (⌊Tpar x⌋₊ + 1)).filter (fun ℓ : ℕ => ℓ.Prime ∧ Bpar x ≤ ℓ),
        (((Finset.Icc 1 ⌊Tpar x⌋₊).filter
          (fun p : ℕ => p.Prime ∧ (p % ℓ = 1 ∨ p % ℓ = ℓ - 1))).card : ℝ) ≤
      x * Real.exp (-c * lam x) := by
  p2m_close @P2MRelease.sol_L2MinusVanishing_p245f_n2_sums

end L2MinusVanishing
