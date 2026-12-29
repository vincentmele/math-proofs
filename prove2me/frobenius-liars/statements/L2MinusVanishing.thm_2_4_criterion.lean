import Mathlib
import Definitions.Def_L2MinusVanishing

namespace L2MinusVanishing

theorem thm_2_4_criterion (n : ℕ) (hn : IsOddComposite n) :
    L2minus n ≠ 0 ↔
      (∀ p ∈ n.primeFactors, 0 < uP n p + vP n p) ∧
        ((∃ p ∈ Opart n, 0 < uP n p ∧ 0 < vP n p) ∨
          Odd ((Opart n).filter (fun p : ℕ => 0 < vP n p)).card) := by
  sorry

end L2MinusVanishing
