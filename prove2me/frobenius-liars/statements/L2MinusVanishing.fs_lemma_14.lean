import Mathlib
import Definitions.Def_L2MinusVanishing

namespace L2MinusVanishing

theorem fs_lemma_14 (n p : ℕ) (hn : IsOddComposite n) (hp : p.Prime) (hpn : p ∣ n) :
    (LmPlus n p : ℚ) = (1 / 2) * ((Nat.gcd (n ^ 2 - 1) (p - 1) : ℚ) - Nat.gcd (n - 1) (p - 1)) := by
  sorry

end L2MinusVanishing
