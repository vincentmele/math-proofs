import Mathlib
import Definitions.Def_L2MinusVanishing

namespace L2MinusVanishing

theorem fs_lemma_15 (n p : ℕ) (hn : IsOddComposite n) (hp : p.Prime) (hpn : p ∣ n) :
    (LmMinus n p : ℚ) =
      (1 / 2) * ((Nat.gcd (Nat.gcd (p ^ 2 - 1) (n ^ 2 - 1)) ((n : ℤ) - p).natAbs : ℚ) -
        Nat.gcd (n - 1) (p - 1)) := by
  sorry

end L2MinusVanishing
