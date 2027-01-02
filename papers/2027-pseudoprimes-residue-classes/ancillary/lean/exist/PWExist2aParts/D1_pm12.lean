import Mathlib
import PWExist2aStatement
import PWExistStatement
import B0
import B1
import A

namespace PW2a

/-! ### Step 1 of the paper, Theorems 8.1 and 8.2: when does the class of `α` contain an integer `≡ ±1 (mod 12)`? -/

lemma exists_pm12 (d α : ℕ) (hd : d ∣ 12) (h2 : 2 ∣ d → α % 2 = 1) (h3 : 3 ∣ d → α % 3 ≠ 0)
    (h12 : d = 12 → α % 12 = 1 ∨ α % 12 = 11) :
    ∃ c, (c = 1 ∨ c = 11) ∧ α ≡ c [MOD d] := by
  have hd12 : d ≤ 12 := Nat.le_of_dvd (by norm_num) hd
  by_cases h1 : α ≡ 1 [MOD d]
  · exact ⟨1, Or.inl rfl, h1⟩
  · refine ⟨11, Or.inr rfl, ?_⟩
    unfold Nat.ModEq at h1 ⊢
    interval_cases d <;> omega

lemma pm12_of_not (α q : ℕ) (hq : q ≠ 0) (hαq : Nat.Coprime α q)
    (h : ¬ ∃ t, t ≡ α [MOD q] ∧ (t % 12 = 1 ∨ t % 12 = 11)) :
    12 ∣ q ∧ (α % 12 = 5 ∨ α % 12 = 7) := by
  by_contra hcon
  apply h
  have hd : Nat.gcd q 12 ∣ 12 := Nat.gcd_dvd_right _ _
  have hαd : Nat.Coprime α (Nat.gcd q 12) := Nat.Coprime.coprime_dvd_right (Nat.gcd_dvd_left q 12) hαq
  have hdq : Nat.gcd q 12 ∣ q := Nat.gcd_dvd_left _ _
  have h2 : 2 ∣ Nat.gcd q 12 → α % 2 = 1 := by
    intro h2
    have : Nat.Coprime α 2 := Nat.Coprime.coprime_dvd_right h2 hαd
    have := Nat.coprime_two_right.mp this
    exact Nat.odd_iff.mp this
  have h3 : 3 ∣ Nat.gcd q 12 → α % 3 ≠ 0 := by
    intro h3 h0
    have : Nat.Coprime α 3 := Nat.Coprime.coprime_dvd_right h3 hαd
    have h3' : 3 ∣ α := by omega
    have := Nat.Coprime.eq_one_of_dvd this.symm h3'
    omega
  have h12 : Nat.gcd q 12 = 12 → α % 12 = 1 ∨ α % 12 = 11 := by
    intro h12
    have h12q : 12 ∣ q := by rw [← h12]; exact hdq
    have h2' := h2 (by rw [h12]; norm_num)
    have h3' := h3 (by rw [h12]; norm_num)
    have : ¬ (α % 12 = 5 ∨ α % 12 = 7) := fun h => hcon ⟨h12q, h⟩
    omega
  obtain ⟨c, hc, hαc⟩ := exists_pm12 _ α hd h2 h3 h12
  obtain ⟨t, ht1, ht2⟩ := Nat.chineseRemainder' hαc
  refine ⟨t, ht1, ?_⟩
  have : t % 12 = c % 12 := ht2
  omega

end PW2a
