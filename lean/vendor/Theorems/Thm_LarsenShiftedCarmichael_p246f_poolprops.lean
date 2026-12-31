/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246f_poolprops`, Prove2Me theorem 385cfe47-914d-5a86-8e5c-48f91fe2e6b7
  https://prove2.me/theorems/385cfe47-914d-5a86-8e5c-48f91fe2e6b7
Statement by vincentmele, published 2026-12-30 05:00 UTC.
Proof used: accepted submission 5c10b4ab-abb9-441a-b51c-3b944f820a4f by vincentmele,
  submitted 2026-12-30 05:17 UTC, accepted 2026-12-30 05:19 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246f_poolprops.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 05:00 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246f_poolprops`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246f_poolprops

namespace LarsenShiftedCarmichael

open Classical in
theorem p246f_poolprops (a : ℤ) (ha : a = 1 ∨ a = -1) (q₀ : ℕ) (a₀ : ℤ) (y x : ℝ) (hy : 1 ≤ y) (w : ℕ)
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ Real.sqrt y ≤ q ∧ (q : ℝ) ≤ y)
    (dstar k : ℕ) (hk : 0 < k) (hkx : (k : ℝ) ≤ x) (hbig : x + 1 < Real.sqrt y ^ w * k)
    (hres : ((dstar * k : ℕ) : ℤ) ≡ a₀ - a [ZMOD q₀]) :
    (((((Nat.divisors (∏ q ∈ Q, q)).filter fun d => d.primeFactors.card = w).filter fun d : ℕ => d ≡ dstar [MOD q₀] ∧ (((d * k : ℕ) : ℤ) + a).natAbs.Prime).image fun d => (((d * k : ℕ) : ℤ) + a).natAbs).card = (((Nat.divisors (∏ q ∈ Q, q)).filter fun d => d.primeFactors.card = w).filter fun d : ℕ => d ≡ dstar [MOD q₀] ∧ (((d * k : ℕ) : ℤ) + a).natAbs.Prime).card) ∧
    ∀ p ∈ (((Nat.divisors (∏ q ∈ Q, q)).filter fun d => d.primeFactors.card = w).filter fun d : ℕ => d ≡ dstar [MOD q₀] ∧ (((d * k : ℕ) : ℤ) + a).natAbs.Prime).image fun d => (((d * k : ℕ) : ℤ) + a).natAbs,
      p.Prime ∧ x < p ∧ p ≤ ⌊y⌋₊ ^ w * ⌊x⌋₊ + 1 ∧ (p : ℤ) ≡ a₀ [ZMOD q₀] ∧
        ∃ d : ℕ, d ∣ ∏ q ∈ Q, q ∧ (p : ℤ) = d * k + a := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246f_poolprops

end LarsenShiftedCarmichael
