/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246f_zerosum`, Prove2Me theorem f778e736-3add-537e-97a3-2bf34f1d8918
  https://prove2.me/theorems/f778e736-3add-537e-97a3-2bf34f1d8918
Statement by vincentmele, published 2026-12-30 04:58 UTC.
Proof used: accepted submission 152bad85-89ef-4267-a869-c1eefbcaf948 by vincentmele,
  submitted 2026-12-30 05:15 UTC, accepted 2026-12-30 05:16 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246f_zerosum.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 04:58 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246f_zerosum`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246f_zerosum

namespace LarsenShiftedCarmichael

theorem p246f_zerosum (L ℓ₀ : ℕ) (hL : 0 < L) (hℓ₀ : 0 < ℓ₀) (C : Finset ℕ) (hC : ∀ p ∈ C, Nat.Coprime p L)
    (J : ℕ) (hlam : 2 ≤ carLam L)
    (hnum : ((carLam L * ℓ₀ : ℕ) : ℝ) * (2 + Real.log ((L * ℓ₀ : ℕ) : ℝ)) ≤ (carLam L : ℝ) ^ 2)
    (hJ : ⌈(J : ℝ) / 2⌉₊ + carLam L ^ 2 ≤ J) :
    ∃ Bf : Finset ℕ → Finset ℕ, ∀ T ∈ C.powersetCard J, Bf T ⊆ T ∧ ⌈(J : ℝ) / 2⌉₊ ≤ (Bf T).card ∧
      (Bf T).card < ⌈(J : ℝ) / 2⌉₊ + carLam L ^ 2 ∧ (∏ p ∈ Bf T, p) ≡ 1 [MOD L] ∧
      (Bf T).card ≡ 0 [MOD ℓ₀] := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246f_zerosum

end LarsenShiftedCarmichael
