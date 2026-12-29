/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `HigherCarmichael.character_gap`, Prove2Me theorem c1a6e844-6e3d-572a-bfa1-980529c69a4c
  https://prove2.me/theorems/c1a6e844-6e3d-572a-bfa1-980529c69a4c
Statement by vincentmele, published 2026-12-24 16:24 UTC.
Proof used: accepted submission 8669f7a8-bc2e-4a30-b2a1-19a7f87ebd13 by vincentmele,
  submitted 2026-12-24 17:11 UTC, accepted 2026-12-24 17:13 UTC;
  its module is `vendor/Proofs/Sol_HigherCarmichael_character_gap.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-24 16:24 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_HigherCarmichael_character_gap`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ABCarmichael
import Definitions.Def_HigherCarmichael
import P2MRelease.Close
import Proofs.Sol_HigherCarmichael_character_gap
open Real Filter
open scoped Topology

namespace HigherCarmichael

open Classical in
theorem character_gap (hGRH : ABCarmichael.GRHStatement) :
    ∃ C₁ X₁ : ℝ, 1 ≤ C₁ ∧ ∀ x : ℝ, X₁ ≤ x → ∀ M : ℕ, 2 ≤ M → ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ x / 2 < (p : ℝ) ∧ (p : ℝ) ≤ x ∧ Nat.Coprime p M) → 1 ≤ P.card →
      Real.sqrt x * (Real.log x) ^ 2 * Real.log (M * x) ≤ (P.card : ℝ) / C₁ →
      ∃ S ⊆ P, (P.card : ℝ) / 2 ≤ (S.card : ℝ) ∧
        let toUnit : ℕ → (ZMod M)ˣ :=
          fun p => if h : Nat.Coprime p M then ZMod.unitOfCoprime p h else 1
        let D : Subgroup (ZMod M)ˣ := Subgroup.closure (toUnit '' (S : Set ℕ))
        ∀ ψ : D →* ℂˣ, ψ ≠ 1 →
          (S.card : ℝ) * ((P.card : ℝ) / (100 * C₁ * x * Real.log x)) ≤
            ∑ p : S, |Complex.arg (((ψ (⟨toUnit p.1,
              Subgroup.subset_closure ⟨p.1, p.2, rfl⟩⟩ : D)) : ℂˣ) : ℂ)| / (2 * Real.pi) := by p2m_close @P2MRelease.sol_HigherCarmichael_character_gap

end HigherCarmichael
