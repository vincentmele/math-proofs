/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246z_eff_size`, Prove2Me theorem 25e02aaf-36f6-5f76-9df0-a1f3c16eea6e
  https://prove2.me/theorems/25e02aaf-36f6-5f76-9df0-a1f3c16eea6e
Statement by vincentmele, published 2026-12-30 03:03 UTC.
Proof used: accepted submission b499a646-2b66-49a0-a05c-adcb682cf058 by vincentmele,
  submitted 2026-12-30 03:03 UTC, accepted 2026-12-30 03:04 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246z_eff_size.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 03:03 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246z_eff_size`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246z_eff_size

namespace LarsenShiftedCarmichael

theorem p246z_eff_size (C : Finset ℕ) (hC : ∀ p ∈ C, p.Prime) (J a : ℕ) (haJ : a ≤ J) (hJN : J ≤ C.card)
    (Bf : Finset ℕ → Finset ℕ) (hBf : ∀ T ∈ C.powersetCard J, Bf T ⊆ T ∧ a ≤ (Bf T).card)
    (𝔅 : Finset ℕ) (h𝔅 : 𝔅 = (C.powersetCard J).image (fun T => ∏ p ∈ Bf T, p)) (w : ℕ → ℝ)
    (hw : ∀ B, w B = (((C.powersetCard J).filter (fun T => ∏ p ∈ Bf T, p = B)).card : ℝ)) :
    ∑ B ∈ 𝔅, w B = (C.card.choose J : ℝ) ∧
      ((C.card : ℝ) / J) ^ a * ∑ B ∈ 𝔅, w B ^ 2 ≤ (∑ B ∈ 𝔅, w B) ^ 2 := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246z_eff_size

end LarsenShiftedCarmichael
