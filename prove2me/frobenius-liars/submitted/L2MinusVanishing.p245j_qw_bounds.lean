import Mathlib
import Definitions.Def_L2MinusVanishing
import Definitions.Def_L2MinusVanishingV2
import Theorems.Thm_L2MinusVanishing_p245j_ap_window

open L2MinusVanishing

theorem solution :
    ∃ w₀ : ℝ, ∀ w : ℝ, w₀ ≤ w →
      (qw w).Prime ∧ qw w % 40 = 21 ∧ w < (qw w : ℝ) ∧ (qw w : ℝ) ≤ 2 * w := by
  obtain ⟨w₁, hw₁⟩ := p245j_ap_window 40 21 (by norm_num) (by
    rw [Int.isCoprime_iff_gcd_eq_one]; norm_num)
  refine ⟨w₁, fun w hw => ?_⟩
  obtain ⟨p, hp, hpm, hpw1, hpw2⟩ := hw₁ w hw
  have hp40 : p % 40 = 21 := by
    have := Int.natCast_modEq_iff.1 (show ((p : ℕ) : ℤ) ≡ ((21 : ℕ) : ℤ) [ZMOD ((40 : ℕ) : ℤ)] by exact_mod_cast hpm)
    simpa [Nat.ModEq] using this
  have hne : {p : ℕ | p.Prime ∧ p % 40 = 21 ∧ w < (p : ℝ)}.Nonempty := ⟨p, hp, hp40, hpw1⟩
  have hmem := Nat.sInf_mem hne
  have hle : qw w ≤ p := Nat.sInf_le ⟨hp, hp40, hpw1⟩
  refine ⟨hmem.1, hmem.2.1, hmem.2.2, ?_⟩
  have h1 : (qw w : ℝ) ≤ p := by exact_mod_cast hle
  linarith
