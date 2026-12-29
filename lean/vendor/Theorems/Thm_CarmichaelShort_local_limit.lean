/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `CarmichaelShort.local_limit`, Prove2Me theorem 73c46099-e39f-5a85-a886-4b762783ee75
  https://prove2.me/theorems/73c46099-e39f-5a85-a886-4b762783ee75
Statement by vincentmele, published 2026-12-22 21:25 UTC.
Proof used: accepted submission da424cab-9904-4022-82f9-cb54de7ba03d by vincentmele,
  submitted 2026-12-23 07:13 UTC, accepted 2026-12-23 07:16 UTC;
  its module is `vendor/Proofs/Sol_CarmichaelShort_local_limit.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-22 21:25 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_CarmichaelShort_local_limit`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_FCG_NumberTheory_Carmichael
import Definitions.Def_CarmichaelShort
import P2MRelease.Close
import Proofs.Sol_CarmichaelShort_local_limit
open Real Filter
open scoped Topology

namespace CarmichaelShort

theorem local_limit :
    ∃ M₀ C₄ : ℝ, 1 ≤ M₀ ∧ ∀ X : ℝ, 16 ≤ X →
    ∀ P' : Finset ℕ, (∀ p ∈ P', p.Prime ∧ X / 2 < p ∧ (p : ℝ) ≤ X) →
    ∀ (k : ℕ) (qs : Fin k → ℕ), (∀ j, (qs j).Prime ∧ X / 3 < qs j ∧ (qs j : ℝ) ≤ X) →
    ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 2 → max (k : ℝ) M₀ ≤ ρ * P'.card →
    let M : ℝ := ρ * P'.card
    let F₀ : ℝ → ℂ := fun ω =>
      (∏ p ∈ P', ((1 - ρ : ℝ) + (ρ : ℂ) * ((p : ℂ) ^ ((ω : ℂ) * Complex.I)))) *
        ∏ j, (1 + ((qs j : ℕ) : ℂ) ^ ((ω : ℂ) * Complex.I)) / 2
    let μ : ℝ := ρ * ∑ p ∈ P', Real.log p + 1 / 2 * ∑ j, Real.log (qs j)
    let V : ℝ := ρ * (1 - ρ) * ∑ p ∈ P', Real.log p ^ 2 + 1 / 4 * ∑ j, Real.log (qs j) ^ 2
    let ωs : ℝ := 1 / (10 * Real.log X)
    -- (i)
    (1 / 4 * M * Real.log X ^ 2 ≤ V ∧ V ≤ 2 * M * Real.log X ^ 2) ∧
    -- (ii)
    (∀ ω : ℝ, |ω| ≤ ωs → ‖F₀ ω‖ ≤ Real.exp (-(ω ^ 2 * V / 4))) ∧
    -- (iii), for every Φ with the properties of Lemma 4.1 that the proof uses (see the formalization note)
    (∀ h : ℝ, 0 < h → h ≤ 1 → ∀ Φ : ℝ → ℝ, Continuous Φ → (∀ ω, Φ (-ω) = Φ ω) →
      (∀ ω, |Φ ω| ≤ h / 2 ∧ h / 2 * (1 - ω ^ 2 * h ^ 2 / 8) ≤ Φ ω) →
      h / 2 * (2 * Real.pi * V) ^ (-(1 / 2 : ℝ)) * (1 - C₄ * M ^ (-(1 / 8 : ℝ))) ≤
        ((1 / (2 * Real.pi) : ℝ) *
          ∫ ω in Set.Icc (-ωs) ωs, (Φ ω : ℂ) * Complex.exp (-(Complex.I * ω * μ)) * F₀ ω).re) := by
  p2m_close @P2MRelease.sol_CarmichaelShort_local_limit

end CarmichaelShort
