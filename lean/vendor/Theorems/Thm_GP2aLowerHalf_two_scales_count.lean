/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GP2aLowerHalf.two_scales_count`, Prove2Me theorem 4d935b73-827b-56d4-a84c-bc484b7de45d
  https://prove2.me/theorems/4d935b73-827b-56d4-a84c-bc484b7de45d
Statement by vincentmele, published 2026-12-27 02:23 UTC.
Proof used: accepted submission e9c8b6db-2f02-4603-b470-269686b84f3a by vincentmele,
  submitted 2026-12-27 13:48 UTC, accepted 2026-12-27 13:54 UTC;
  its module is `vendor/Proofs/Sol_GP2aLowerHalf_two_scales_count.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 02:23 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GP2aLowerHalf_two_scales_count`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2
import P2MRelease.Close
import Proofs.Sol_GP2aLowerHalf_two_scales_count

namespace GP2aLowerHalf

theorem two_scales_count (hGRH : ABCarmichael.GRHStatement) :
    ∃ C₁ X₀ : ℝ, 1 ≤ C₁ ∧ ∀ (Y η : ℝ) (P : Finset ℕ) (M R : ℕ), CtrlHyp C₁ X₀ Y η P M R →
      ∀ (P₁ : Finset ℕ) (m₁ : ℕ), (∀ p ∈ P₁, p.Prime ∧ Y < p ∧ (p - 1) ∣ M ∧ ¬ p ∣ M) →
        1 ≤ m₁ → m₁ ≤ P₁.card →
        ∃ S : Finset ℕ, ∃ L' : ℕ, 1 ≤ L' ∧ (L' : ℝ) ≤ ctrlD Y η P.card M ∧
          (P₁.card.choose m₁ : ℝ) * ctrlBound Y η P.card M R ≤ (S.card : ℝ) ∧
          ∀ n ∈ S, ABCarmichael.IsABCarmichael 1 1 n ∧ n.primeFactors.card = m₁ + R ∧
            (n.primeFactors ∩ P₁).card = m₁ ∧ (∀ p : ℕ, p ∈ n.primeFactors → p ∉ P₁ → (p : ℝ) ≤ Y) ∧
            (n : ℝ) ≤ ((P₁.sup id : ℕ) : ℝ) ^ m₁ * Y ^ R ∧ carmLambda n ∣ L' := by
  p2m_close @P2MRelease.sol_GP2aLowerHalf_two_scales_count

end GP2aLowerHalf
