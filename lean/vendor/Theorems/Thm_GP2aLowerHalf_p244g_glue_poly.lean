/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GP2aLowerHalf.p244g_glue_poly`, Prove2Me theorem 21e5217c-9c0d-5731-b40f-d54695f40c6e
  https://prove2.me/theorems/21e5217c-9c0d-5731-b40f-d54695f40c6e
Statement by vincentmele, published 2026-12-27 13:02 UTC.
Proof used: accepted submission 56567eee-9107-4a45-8b98-a05a6a4529f8 by vincentmele,
  submitted 2026-12-27 13:59 UTC, accepted 2026-12-27 14:05 UTC;
  its module is `vendor/Proofs/Sol_GP2aLowerHalf_p244g_glue_poly.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 13:02 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GP2aLowerHalf_p244g_glue_poly`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2
import P2MRelease.Close
import Proofs.Sol_GP2aLowerHalf_p244g_glue_poly

namespace GP2aLowerHalf

theorem p244g_glue_poly (hGRH : ABCarmichael.GRHStatement) (a b μ ν' B₁ B₂ γ e₁ E : ℝ)
    (ha : 0 < a) (hab : a < b) (hb : b < 1) (hB₂ : 2 < B₂) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hμa : 1 - a < μ) (hν'1 : μ * (1 - 1 / B₂) < ν') (hν'a : ν' < a) (hν'q : ν' + μ / B₂ < 1)
    (hqb : μ / B₂ < 1 - b) (hB₁ : 1 < B₁) (hB₁a : B₁ * (1 - a) < μ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 4)
    (hEe : E < e₁) (he0 : 0 < e₁) (he1 : e₁ ≤ 1)
    (hCtrl : ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y → ∃ h : ℕ, 1 ≤ h ∧ (h : ℝ) ≤ Y ∧ ∃ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ Real.sqrt Y < p ∧ (p : ℝ) ≤ Y ∧ (p - 1) ∣ h * lcmUpTo (Real.log Y ^ B₂)) ∧
      Y ^ (1 / 2 + 3 * γ) ≤ P.card)
    (hPass : ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y → ∃ h : ℕ, 1 ≤ h ∧ (h : ℝ) ≤ Real.sqrt Y ∧ ∃ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ Real.sqrt Y < p ∧ (p : ℝ) ≤ Y ∧ (p - 1) ∣ h * lcmUpTo (Real.log Y ^ B₁)) ∧
      Y ^ e₁ ≤ P.card) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ k : ℕ, nu k x ∈ Set.Ioo a b → x ^ E ≤ carmichaelCount k x := by
  p2m_close @P2MRelease.sol_GP2aLowerHalf_p244g_glue_poly

end GP2aLowerHalf
