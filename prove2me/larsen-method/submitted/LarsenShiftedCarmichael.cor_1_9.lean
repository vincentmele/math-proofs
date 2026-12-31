import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3
import Theorems.Thm_LarsenShiftedCarmichael_thm_1_8
import Theorems.Thm_LarsenShiftedCarmichael_erdos_coprime_products
import Theorems.Thm_LarsenShiftedCarmichael_cor_1_9_from_thm_1_8

open LarsenShiftedCarmichael

theorem solution :
    (∀ m : ℕ, 0 < m → Nat.Coprime m (2 * Nat.totient m) → ∀ ε : ℝ, 0 < ε →
      ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → x ^ ((1 : ℝ) / 108 - ε) < (carmichaelCountAP 0 m x : ℝ)) ∧
    (∀ ε : ℝ, 0 < ε →
      {n : ℕ | ABCarmichael.IsABCarmichael 1 1 n ∧ (Nat.totient n : ℝ) / n < ε}.Infinite) :=
  cor_1_9_from_thm_1_8
    (fun m hm r hr ε hε => LarsenShiftedCarmichael.thm_1_8 m hm r hr ε hε)
    (fun ε hε => erdos_coprime_products ε hε)
