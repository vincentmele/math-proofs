import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelAB
import Theorems.Thm_LarsenShiftedCarmichael_p246b_ab1_red_minus
import Theorems.Thm_LarsenShiftedCarmichael_p246b_ab1_red_plus

open LarsenShiftedCarmichael in
theorem solution (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : Odd b) (m : ℕ) (hm : 0 < m) (r : ℤ)
    (hr : IsABCompatible a b r m) :
    ∃ (P₀ : ℕ) (r' : ℤ), 0 < P₀ ∧ Squarefree P₀ ∧ Nat.Coprime P₀ (m * b.natAbs) ∧
      P₀.primeFactors.card ≤ (if a = 1 then 1 else 2) ∧
      r' ≡ r [ZMOD m] ∧ r' ≡ 0 [ZMOD P₀] ∧ IsABCompatible a b r' (P₀ * m) ∧
      Int.gcd r' (P₀ * m) = P₀ * Int.gcd r m ∧ ∃ t : ℤ, ABClass a b r' (P₀ * m) t ∧ ABStar a t := by
  rcases ha with rfl | rfl
  · obtain ⟨P₀, r', h1, h2, h3, h4, h5⟩ := p246b_ab1_red_plus b hb m hm r hr
    exact ⟨P₀, r', h1, h2, h3, by rw [if_pos rfl]; exact h4, h5⟩
  · obtain ⟨P₀, r', h1, h2, h3, h4, h5⟩ := p246b_ab1_red_minus b hb m hm r hr
    exact ⟨P₀, r', h1, h2, h3, by rw [if_neg (by norm_num)]; exact h4, h5⟩
