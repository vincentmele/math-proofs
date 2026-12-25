import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_FCG_NumberTheory_Carmichael
import Definitions.Def_CarmichaelShort
open Real Filter
open scoped Topology

namespace CarmichaelShort

theorem t12_induced_primitive (Q : ℕ) [NeZero Q] :
    ∃ F : DirichletCharacter ℂ Q → (Σ f : ℕ, DirichletCharacter ℂ f), Function.Injective F ∧
      ∀ ϑ, 1 ≤ (F ϑ).1 ∧ (F ϑ).1 ∣ Q ∧ (F ϑ).2.IsPrimitive ∧ (ϑ ≠ 1 → (F ϑ).1 ≠ 1) ∧
        ∀ n : ℕ, n.Coprime Q → ϑ (n : ZMod Q) = (F ϑ).2 (n : ZMod (F ϑ).1) := by
  sorry

end CarmichaelShort
