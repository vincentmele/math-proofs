/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246u_lower`, Prove2Me theorem e06d67ff-d2b9-51a9-b0aa-35cf17ecaddb
  https://prove2.me/theorems/e06d67ff-d2b9-51a9-b0aa-35cf17ecaddb
Statement by vincentmele, published 2026-12-30 02:15 UTC.
Proof used: accepted submission 5f440760-dd87-4b40-8a65-f1cb44bfacfe by vincentmele,
  submitted 2026-12-30 02:46 UTC, accepted 2026-12-30 02:49 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246u_lower.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 02:15 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246u_lower`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246u_lower

namespace LarsenShiftedCarmichael

open Classical in
theorem p246u_lower (a : ℤ) (ha : a = 1 ∨ a = -1) (q₀ : ℕ) (hq₀ : 0 < q₀) (hq₀e : Even q₀) (a₀ : ℤ)
    (ha₀ : Int.gcd a₀ q₀ = 1) (ha₀' : Int.gcd (a₀ - a) q₀ = 2) (ι δ : ℝ) (hι : 0 < ι)
    (hι' : ι ≤ 1 / 100) (hδ : 4 * ι < δ) (hδ' : δ ≤ 1 / 5) :
    ∃ c : ℝ, 0 < c ∧ ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ d dstar : ℕ, Odd d →
      (d : ℝ) ≤ x ^ (δ - 4 * ι) → d ≤ 2 * Nat.totient d → Nat.Coprime d q₀ → d ≡ dstar [MOD q₀] →
      ∑ q ∈ (Finset.Icc 1 ⌊x ^ δ⌋₊).filter (fun q => 2 * d ∣ q), apError ((d : ℝ) * x) q <
        x / Real.log x ^ 10 →
      c * x / Real.log x ^ 2 ≤
        (((Finset.Icc 1 ⌊x⌋₊).filter fun k => Even k ∧ x ^ ι < ((k / 2).minFac : ℝ) ∧
          ¬ (k / 2).Prime ∧ ((dstar * k : ℕ) : ℤ) ≡ a₀ - a [ZMOD q₀] ∧
          (((d * k : ℕ) : ℤ) + a).natAbs.Prime).card : ℝ) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246u_lower

end LarsenShiftedCarmichael
