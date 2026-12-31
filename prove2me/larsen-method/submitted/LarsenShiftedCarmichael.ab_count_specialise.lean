import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3
import Definitions.Def_LarsenShiftedCarmichaelAB
import Definitions.Def_LarsenShiftedCarmichaelLC

namespace P262S
lemma ab_odd {a b : ℤ} (ha : a = 1 ∨ a = -1) (hb : Odd b) {n : ℕ}
    (h : ABCarmichael.IsABCarmichael a b n) : Odd n := by
  by_contra hev
  have h2 : 2 ∣ n := by
    rcases Nat.even_or_odd n with he | ho
    · exact even_iff_two_dvd.1 he
    · exact absurd ho hev
  have hn1 : 1 < n := h.1
  have hnp : ¬ n.Prime := h.2.1
  have hsq : Squarefree n := h.2.2.1
  obtain ⟨k, hk⟩ := h2
  have hk2 : 2 ≤ k := by
    have : k ≠ 1 := by
      rintro rfl
      exact hnp (by rw [hk]; exact Nat.prime_two)
    omega
  set q := k.minFac with hq
  have hqp : q.Prime := Nat.minFac_prime (by omega)
  have hqk : q ∣ k := Nat.minFac_dvd k
  have hqn : q ∣ n := by rw [hk]; exact Dvd.dvd.mul_left hqk 2
  have hq2 : q ≠ 2 := by
    intro hq2
    rw [hq2] at hqk
    obtain ⟨j, hj⟩ := hqk
    have : 2 * 2 ∣ n := ⟨j, by rw [hk, hj]; ring⟩
    have := hsq 2 this
    exact absurd this (by norm_num)
  have hmem : q ∈ n.primeFactors := by
    rw [Nat.mem_primeFactors]; exact ⟨hqp, hqn, by omega⟩
  have h3 := h.2.2.2.2 q hmem
  have hodd := hqp.odd_of_ne_two hq2
  obtain ⟨j, hj⟩ := hodd
  obtain ⟨c, hc⟩ := hb
  have h4 : (2 : ℤ) ∣ (q : ℤ) - a := by rcases ha with rfl | rfl <;> omega
  have h5 : (2 : ℤ) ∣ (n : ℤ) - b := dvd_trans h4 h3
  omega
end P262S

open LarsenShiftedCarmichael in
theorem solution (a b : ℤ) (hb : Odd b) (m : ℕ) (r : ℤ) (x : ℝ) :
    (abCountAP a b 0 1 x : ℝ) = ABCarmichael.countPrimeTo a b (2 * b) x ∧
    abCountAP 1 1 r m x = carmichaelCountAP r m x ∧ abCountAP (-1) (-1) r m x = lcCountAP r m x := by
  refine ⟨?_, ?_, ?_⟩
  · unfold abCountAP ABCarmichael.countPrimeTo
    congr 2
    ext n
    simp [Int.modEq_one]
  · unfold abCountAP carmichaelCountAP
    congr 1
    ext n
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨h1, -, h3, h4⟩; exact ⟨h1, h3, h4⟩
    · rintro ⟨h1, h3, h4⟩
      refine ⟨h1, ?_, h3, h4⟩
      have := P262S.ab_odd (Or.inl rfl) (⟨0, by norm_num⟩ : Odd (1 : ℤ)) h1
      simpa using Nat.coprime_two_right.2 this
  · unfold abCountAP lcCountAP
    congr 1
    ext n
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨h1, -, h3, h4⟩; exact ⟨h1, h3, h4⟩
    · rintro ⟨h1, h3, h4⟩
      refine ⟨h1, ?_, h3, h4⟩
      have := P262S.ab_odd (Or.inr rfl) (⟨-1, by norm_num⟩ : Odd (-1 : ℤ)) h1
      simpa using Nat.coprime_two_right.2 this
