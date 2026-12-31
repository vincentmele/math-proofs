/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.carmichael_class_step`, Prove2Me theorem 4aceb4f8-b932-5769-8b00-5354c68adaa1
  https://prove2.me/theorems/4aceb4f8-b932-5769-8b00-5354c68adaa1
Statement by vincentmele, published 2026-12-27 18:18 UTC.
Proof used: accepted submission 22375acf-5f63-4770-942c-6f3dfe42bf6d by vincentmele,
  submitted 2026-12-28 01:15 UTC, accepted 2026-12-28 01:16 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_carmichael_class_step.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 18:18 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_carmichael_class_step`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_carmichael_class_step

namespace LarsenShiftedCarmichael

theorem carmichael_class_step (m : ℕ) (hm : 1 ≤ m) (r : ℤ) (hr : Int.gcd r m = 1) (p₀ : ℕ)
    (hp₀ : p₀.Prime) (hp₀m : m < p₀) (hp₀3 : 3 < p₀) (hp₀r : (p₀ : ℤ) ≡ r [ZMOD m])
    (q₀ : ℕ) (hq₀ : q₀ = Nat.lcm 4 (Nat.lcm m (p₀ - 1)))
    (N : ℕ) (hN₁ : N ≠ 1) (hNsq : Squarefree N) (hNcop : Nat.Coprime N (2 * p₀))
    (hNω : N.primeFactors.card ≡ 2 [MOD 2])
    (hNp : ∀ p ∈ N.primeFactors, (p : ℤ) ≡ (q₀ : ℤ) - 1 [ZMOD q₀] ∧ ((p : ℤ) - 1) ∣ ((p₀ : ℤ) * N - 1)) :
    ABCarmichael.IsABCarmichael 1 1 (p₀ * N) ∧ ((p₀ * N : ℕ) : ℤ) ≡ r [ZMOD m] := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_carmichael_class_step

end LarsenShiftedCarmichael
