/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246r_famb`, Prove2Me theorem d2209a52-7014-5293-8f78-546ce4b4ff3e
  https://prove2.me/theorems/d2209a52-7014-5293-8f78-546ce4b4ff3e
Statement by vincentmele, published 2026-12-30 00:52 UTC.
Proof used: accepted submission a43c57f0-6d08-4687-a2ec-64814e7606d8 by vincentmele,
  submitted 2026-12-30 01:14 UTC, accepted 2026-12-30 01:18 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246r_famb.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 00:52 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246r_famb`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246r_famb

namespace LarsenShiftedCarmichael

theorem p246r_famb (y ρ L T₀ X₀ : ℝ) (Nn : ℕ) (Q₀ T : Finset ℕ) (μ : Finset ℕ → ℝ)
    (hQ : ∀ q ∈ Q₀, q.Prime) (hTQ : T ⊆ Q₀) (hne : T.Nonempty) (hsy : (T.card : ℝ) ≤ y ^ ρ)
    (hN : 16 * (y ^ ρ) ^ 2 ≤ (Q₀.card : ℝ)) (hL : 0 < L) (hNn : 0 < Nn) (hT₀ : 0 < T₀)
    (hμlow : ∀ F ⊆ Q₀, 2 * (F.card : ℝ) * T₀ ≤ 3 * L ^ 4 * Q₀.card * μ F)
    (hμmono : ∀ F ⊆ Q₀, 0 ≤ μ F ∧ μ F ≤ T₀)
    (hX₀ : X₀ * (384 * Real.pi ^ 2 * L ^ 4 * y ^ ρ *
      (Real.logb 4 (16 * Real.pi ^ 2 * y ^ ρ) + 1) ^ 2) ≤ T₀)
    (hNnX : 4 / (Nn : ℝ) ^ 2 * T₀ ≤ X₀)
    (χ : DirichletCharacter ℂ (∏ q ∈ T, q))
    (htyp : ‖∑ U ∈ Q₀.powersetCard (2 * T.card), χ ((∏ q ∈ U, q : ℕ) : ZMod (∏ q ∈ T, q))‖ ≤
      (Q₀.card.choose (2 * T.card) : ℝ) / 4)
    (β : ℝ) :
    ∃ (F : Finset ℕ) (η : ℝ), F ⊆ Q₀ ∧ X₀ ≤ μ F ∧ 2 / (Nn : ℝ) ≤ η ∧ X₀ ≤ η ^ 2 * μ F ∧
      ∀ q ∈ F, η ≤ distNearestInt (Complex.arg (χ (q : ZMod (∏ q ∈ T, q))) / (2 * Real.pi) - β) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246r_famb

end LarsenShiftedCarmichael
