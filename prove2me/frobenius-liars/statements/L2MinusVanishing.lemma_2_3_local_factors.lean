import Mathlib
import Definitions.Def_L2MinusVanishing

namespace L2MinusVanishing

theorem lemma_2_3_local_factors (n p : ℕ) (hn : IsOddComposite n) (hp : p.Prime) (hpn : p ∣ n) :
    (0 < uP n p ↔ sval n < padicValNat 2 (p - 1) ∨
        ∃ ℓ : ℕ, ℓ.Prime ∧ Odd ℓ ∧ ℓ ∣ Nat.gcd (n + 1) (p - 1)) ∧
    (0 < vP n p ↔ padicValNat 2 (p - 1) = sval n ∨
        ∃ ℓ : ℕ, ℓ.Prime ∧ Odd ℓ ∧ ℓ ∣ Nat.gcd (n + 1) (p + 1)) := by
  sorry

end L2MinusVanishing
