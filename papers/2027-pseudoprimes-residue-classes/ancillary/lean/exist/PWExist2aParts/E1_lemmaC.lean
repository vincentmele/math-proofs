import Mathlib
import PWExist2aStatement
import A

namespace PW2a

/-! ### Lemma C (the notes on existence, section 2.2): `Φ_k(b)` modulo 4 and modulo 3 -/

lemma table12C : ∀ B : ZMod 12, ∀ κ ∈ ({13, 5, 7, 11} : Finset ℕ),
    ((∑ i ∈ Finset.range κ, B ^ i).val % 4 =
      if B.val % 4 = 0 then 1 else if B.val % 4 = 1 then κ % 4 else if B.val % 4 = 2 then 3 else 1) ∧
    ((∑ i ∈ Finset.range κ, B ^ i).val % 3 = if B.val % 3 = 1 then κ % 3 else 1) := by
  decide +kernel

theorem lemmaC : LemmaC := by
  intro k hk hk5 b
  have hk2 : k % 2 = 1 := by
    have := hk.eq_one_or_self_of_dvd 2
    by_contra h
    have h2 : 2 ∣ k := by omega
    rcases this h2 with h | h <;> omega
  have hk3 : k % 3 ≠ 0 := by
    intro h
    have h3 : 3 ∣ k := by omega
    rcases hk.eq_one_or_self_of_dvd 3 h3 with h | h <;> omega
  obtain ⟨κ, hκ, hkmod, hκle⟩ : ∃ κ ∈ ({13, 5, 7, 11} : Finset ℕ), k % 12 = κ % 12 ∧ κ ≤ k := by
    have h12 : k % 12 = 1 ∨ k % 12 = 5 ∨ k % 12 = 7 ∨ k % 12 = 11 := by omega
    rcases h12 with h | h | h | h
    · exact ⟨13, by simp, by omega, by omega⟩
    · exact ⟨5, by simp, by omega, by omega⟩
    · exact ⟨7, by simp, by omega, by omega⟩
    · exact ⟨11, by simp, by omega, by omega⟩
  have hκ2 : 2 ≤ κ := by simp only [Finset.mem_insert, Finset.mem_singleton] at hκ; omega
  have hsum : ∑ i ∈ Finset.range k, (b : ZMod 12) ^ i = ∑ i ∈ Finset.range κ, (b : ZMod 12) ^ i :=
    geom12_congr _ κ k hκ2 hκle hkmod
  have hcast : (((∑ i ∈ Finset.range k, b ^ i : ℤ)) : ZMod 12) =
      ∑ i ∈ Finset.range κ, (b : ZMod 12) ^ i := by
    rw [← hsum]; push_cast; rfl
  have hval := ZMod.val_intCast (n := 12) (∑ i ∈ Finset.range k, b ^ i)
  rw [hcast] at hval
  have hb := ZMod.val_intCast (n := 12) b
  obtain ⟨t4, t3⟩ := table12C (b : ZMod 12) κ hκ
  have hκ' : κ = 13 ∨ κ = 5 ∨ κ = 7 ∨ κ = 11 := by simpa using hκ
  push_cast at hval hb
  constructor
  · by_cases h0 : b % 4 = 0
    · rw [if_pos h0]
      have : (b : ZMod 12).val % 4 = 0 := by omega
      rw [if_pos this] at t4
      omega
    · rw [if_neg h0]
      by_cases h1 : b % 4 = 1
      · rw [if_pos h1]
        have : (b : ZMod 12).val % 4 = 1 := by omega
        rw [if_neg (by omega), if_pos this] at t4
        omega
      · rw [if_neg h1]
        by_cases h2 : b % 4 = 2
        · rw [if_pos h2]
          have : (b : ZMod 12).val % 4 = 2 := by omega
          rw [if_neg (by omega), if_neg (by omega), if_pos this] at t4
          omega
        · rw [if_neg h2]
          have : (b : ZMod 12).val % 4 ≠ 0 ∧ (b : ZMod 12).val % 4 ≠ 1 ∧ (b : ZMod 12).val % 4 ≠ 2 := by omega
          rw [if_neg this.1, if_neg this.2.1, if_neg this.2.2] at t4
          omega
  · by_cases h1 : b % 3 = 1
    · rw [if_pos h1]
      have : (b : ZMod 12).val % 3 = 1 := by omega
      rw [if_pos this] at t3
      omega
    · rw [if_neg h1]
      have : (b : ZMod 12).val % 3 ≠ 1 := by omega
      rw [if_neg this] at t3
      omega

end PW2a
