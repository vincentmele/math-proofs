import Mathlib
import Definitions.Def_L2MinusVanishing

namespace L2MinusVanishing

theorem lemma_2_2_expansion (n : ℕ) (hn : IsOddComposite n) :
    (L2minus n : ℤ) =
        (∏ p ∈ Epart n, (uP n p + vP n p)) *
          ∑ S ∈ (Opart n).powerset.filter (fun S => Odd S.card),
            (∏ p ∈ S, vP n p) * ∏ p ∈ Opart n \ S, uP n p ∧
      ∀ p ∈ n.primeFactors,
        2 * uP n p = (AP n p : ℤ) - aP n p ∧ 2 * vP n p = (GP n p : ℤ) - aP n p ∧
          0 ≤ uP n p ∧ 0 ≤ vP n p := by
  sorry

end L2MinusVanishing
