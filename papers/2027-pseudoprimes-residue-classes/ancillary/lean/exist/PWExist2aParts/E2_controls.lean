import Mathlib
import PWExist2aStatement

namespace PW2a

/-! ### Controls of the statement file -/

lemma cp_2_5 : coprimePart 2 5 = 5 := by decide +kernel
lemma cp_2_3 : coprimePart 2 3 = 3 := by decide +kernel

lemma ell_2_5 : ell 2 5 = 4 := by
  unfold ell
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨by decide +kernel, ?_⟩
  intro m hm hm0
  interval_cases m <;> decide +kernel

lemma ell_2_3 : ell 2 3 = 2 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  unfold ell
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨by decide +kernel, ?_⟩
  intro m hm hm0
  interval_cases m
  decide +kernel

theorem control_341 : Control_341 :=
  ⟨by norm_num, by norm_num, by decide +kernel⟩

theorem control_OddCovered_2 : Control_OddCovered_2 :=
  ⟨2, 1, le_rfl, Nat.one_pos, by norm_num, by norm_num⟩

/-- Only representations `12 = b ^ e` with `b ≥ 2`: `b = 12`, `e = 1` (and `12 % 12 = 0`). -/
theorem control_not_OddCovered_12 : Control_not_OddCovered_12 := by
  rintro ⟨b, e, hb, he, hbe, hb12⟩
  have hb' : b ≤ 12 := by
    calc b = b ^ 1 := (pow_one b).symm
      _ ≤ b ^ e := Nat.pow_le_pow_right (by omega) he
      _ = 12 := hbe
  have he' : e ≤ 12 := by
    have : 2 ^ e ≤ b ^ e := Nat.pow_le_pow_left hb e
    have h2 : e < 2 ^ e := Nat.lt_two_pow_self
    omega
  have key : ∀ b ∈ Finset.range 13, ∀ e ∈ Finset.range 13, 2 ≤ b → 0 < e → b ^ e = 12 → b % 12 = 0 := by
    decide +kernel
  exact hb12 (key b (Finset.mem_range.mpr (by omega)) e (Finset.mem_range.mpr (by omega)) hb he hbe)

theorem control_not_OddCovered_144 : Control_not_OddCovered_144 := by
  rintro ⟨b, e, hb, he, hbe, hb12⟩
  have hb' : b ≤ 144 := by
    calc b = b ^ 1 := (pow_one b).symm
      _ ≤ b ^ e := Nat.pow_le_pow_right (by omega) he
      _ = 144 := hbe
  have he' : e ≤ 8 := by
    by_contra h
    have h9 : 9 ≤ e := by omega
    have h1 : 2 ^ 9 ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) h9
    have h2 : 2 ^ e ≤ b ^ e := Nat.pow_le_pow_left hb e
    omega
  have key : ∀ b ∈ Finset.range 145, ∀ e ∈ Finset.range 9, 2 ≤ b → 0 < e → b ^ e = 144 → b % 12 = 0 := by
    decide +kernel
  exact hb12 (key b (Finset.mem_range.mpr (by omega)) e (Finset.mem_range.mpr (by omega)) hb he hbe)

theorem control_hyp_2_15_36 : Control_hyp_2_15_36 := by
  refine ⟨control_OddCovered_2, by decide, ?_, ?_⟩
  · unfold CondH
    rw [show Nat.gcd 15 36 = 3 by norm_num, cp_2_3, ell_2_3]
    norm_num
  · unfold CondG
    rw [show Nat.gcd 15 36 = 3 by norm_num, cp_2_3]
    norm_num

theorem control_fail_15_20 : Control_fail_15_20 := by
  unfold Control_fail_15_20 CondH
  rw [show Nat.gcd 15 20 = 5 by norm_num, cp_2_5, ell_2_5]
  norm_num

theorem control_ZPlus_k_dvd : Control_ZPlus_k_dvd := by
  refine ⟨by decide +kernel, ?_⟩
  rw [orderOf_eq_one_iff]
  decide +kernel

theorem control_C : Control_C := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

end PW2a
