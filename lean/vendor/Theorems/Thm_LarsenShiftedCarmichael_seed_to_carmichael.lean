/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.seed_to_carmichael`, Prove2Me theorem 292ed3ca-34b1-50ef-8c0c-0ab5e9987607
  https://prove2.me/theorems/292ed3ca-34b1-50ef-8c0c-0ab5e9987607
Statement by vincentmele, published 2026-12-27 00:31 UTC.
Proof used: accepted submission 7363626b-0ec1-4af8-8be4-7b46556719f1 by vincentmele,
  submitted 2026-12-28 01:25 UTC, accepted 2026-12-28 01:26 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_seed_to_carmichael.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 00:31 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_seed_to_carmichael`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_seed_to_carmichael

namespace LarsenShiftedCarmichael

theorem seed_to_carmichael (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : Odd b) (P : ℕ)
    (hP : AdmissibleMultiplier a b P) (a₀ : ℤ)
    (ha₀ : (a₀ : ZMod (multModulus a P)) ^ 2 =
      (b : ZMod (multModulus a P)) * ((P : ZMod (multModulus a P)))⁻¹)
    (ha₀4 : a₀ ≡ a + 2 [ZMOD 4]) (ha₀g : Int.gcd (a₀ - a) (4 * multModulus a P : ℕ) = 2)
    (q₀ : ℕ) (hq₀ : q₀ = 4 * multModulus a P)
    (ℓ₀ : ℕ) (hℓ₀ : ℓ₀ = Nat.lcm 2 (orderOf (a₀ : ZMod q₀)))
    (N : ℕ) (hN₁ : N ≠ 1) (hNsq : Squarefree N) (hNcop : Nat.Coprime N (2 * b.natAbs * P * q₀))
    (hNω : N.primeFactors.card ≡ 2 [MOD ℓ₀])
    (hNp : ∀ p ∈ N.primeFactors, (p : ℤ) ≡ a₀ [ZMOD q₀] ∧ ((p : ℤ) - a) ∣ ((P : ℤ) * N - b)) :
    ABCarmichael.IsABCarmichael a b (P * N) ∧ Nat.Coprime (P * N) (2 * b).natAbs := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_seed_to_carmichael

end LarsenShiftedCarmichael
