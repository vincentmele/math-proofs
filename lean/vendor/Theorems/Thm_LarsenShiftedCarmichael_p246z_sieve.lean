/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246z_sieve`, Prove2Me theorem b77a2762-90b7-55b4-b4e7-dd2177712028
  https://prove2.me/theorems/b77a2762-90b7-55b4-b4e7-dd2177712028
Statement by vincentmele, published 2026-12-30 03:12 UTC.
Proof used: accepted submission ae76bd85-66c1-417d-8288-9681b38d1d38 by vincentmele,
  submitted 2026-12-30 03:12 UTC, accepted 2026-12-30 03:16 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246z_sieve.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 03:12 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246z_sieve`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246z_sieve

namespace LarsenShiftedCarmichael

open Classical in
theorem p246z_sieve (x z : ℝ) (t j J : ℕ) (hx : 8 ≤ x) (hz : 1 ≤ z) (hj : 1 ≤ j) (hjJ : 4 * j ≤ J ^ 2)
    (𝔅 : Finset ℕ) (h𝔅 : ∀ B ∈ 𝔅, Odd B ∧ Squarefree B) (M : ℕ) (hM : ∀ B ∈ 𝔅, B ≤ M)
    (w : ℕ → ℝ) (hw : ∀ B ∈ 𝔅, 0 ≤ w B) (hW : 0 < ∑ B ∈ 𝔅, w B) (R : ℝ)
    (hR : R * ∑ B ∈ 𝔅, w B ^ 2 ≤ (∑ B ∈ 𝔅, w B) ^ 2) (𝒬 : Finset ℕ)
    (h𝒬 : ∀ q ∈ 𝒬, Odd q ∧ z < q ∧ (q : ℝ) ≤ x ∧ ArithmeticFunction.cardFactors q ≤ t ∧
      ∑ B ∈ 𝔅.filter (fun B : ℕ => jacobiSym (B : ℤ) q ≠ 1), w B ≤ (1 / (J : ℝ) ^ 2) * ∑ B ∈ 𝔅, w B)
    (hM4 : (M : ℝ) ^ 4 ≤ (z / 2) ^ j)
    (hM2 : 32 * ((j : ℝ) * Real.log x ^ 3 * ((j * t + 1 : ℕ) : ℝ) ^ t) ^ j < (M : ℝ) ^ 2)
    (hRj : 16 * (2 * (j : ℝ) * Real.log x ^ 3 * ((j * t + 1 : ℕ) : ℝ) ^ t) ^ j < R) :
    (((Finset.Icc 1 ⌊x⌋₊).filter (fun k : ℕ => k % 4 = 2 ∧ ∃ q ∈ 𝒬, q ∣ k)).card : ℝ) ≤ x / Real.log x ^ 2 := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246z_sieve

end LarsenShiftedCarmichael
