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
