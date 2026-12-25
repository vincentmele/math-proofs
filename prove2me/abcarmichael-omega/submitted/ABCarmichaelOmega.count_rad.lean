import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Theorems.Thm_ABCarmichaelOmega_count_of_supply
import Theorems.Thm_ABCarmichael_published_supply
open ABCarmichael

namespace ABCarmichaelOmega

theorem p212f_count_rad_main (hGRH : GRHStatement) (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hrad : ∀ p ∈ b.natAbs.primeFactors, (p : ℤ) ∣ a) (ε : ℝ) (hε : 0 < ε) :
    (∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R →
      (R : ℝ) ^ ((1 / ((2961 : ℝ) / 10000) - 1 - ε) * R) ≤
        countExact a b ((R : ℝ) ^ ((R : ℝ) / ((2961 : ℝ) / 10000))) R) ∧
    (0 < a → ∀ α : ℝ, lichtmanExp < α → α < 1 / 2 →
      ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R →
        (R : ℝ) ^ ((1 / α - 1 - ε) * R) ≤ countExact a b ((R : ℝ) ^ ((R : ℝ) / α)) R) := by
  have hb1 : 1 ≤ b.natAbs := Int.natAbs_pos.mpr hb
  have hpub := published_supply a ha b.natAbs hb1 hrad
  refine ⟨?_, fun hapos α hα hα1 => ?_⟩
  · exact count_of_supply hGRH a b ha hb ((2961 : ℝ) / 10000) (by norm_num) (by norm_num)
      (hpub.1 _ le_rfl (by norm_num)) ε hε
  · have hL0 : 0 < lichtmanExp := by unfold lichtmanExp; positivity
    exact count_of_supply hGRH a b ha hb α (by linarith) hα1 (hpub.2 hapos α hα (by linarith)) ε hε

end ABCarmichaelOmega

theorem solution (hGRH : ABCarmichael.GRHStatement) (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hrad : ∀ p ∈ b.natAbs.primeFactors, (p : ℤ) ∣ a) (ε : ℝ) (hε : 0 < ε) :
    (∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R →
      (R : ℝ) ^ ((1 / ((2961 : ℝ) / 10000) - 1 - ε) * R) ≤
        ABCarmichaelOmega.countExact a b ((R : ℝ) ^ ((R : ℝ) / ((2961 : ℝ) / 10000))) R) ∧
    (0 < a → ∀ α : ℝ, ABCarmichael.lichtmanExp < α → α < 1 / 2 →
      ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R →
        (R : ℝ) ^ ((1 / α - 1 - ε) * R) ≤
          ABCarmichaelOmega.countExact a b ((R : ℝ) ^ ((R : ℝ) / α)) R) :=
  ABCarmichaelOmega.p212f_count_rad_main hGRH a b ha hb hrad ε hε
