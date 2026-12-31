/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246s_parity`, Prove2Me theorem 8646dead-a56f-54f8-82da-180b616c11a7
  https://prove2.me/theorems/8646dead-a56f-54f8-82da-180b616c11a7
Submission fac6f40f-0ca1-4b69-85f1-1e5d03458303 by vincentmele,
  submitted 2026-12-29 23:20 UTC, accepted 2026-12-29 23:21 UTC.
Statement by vincentmele, published 2026-12-29 23:12 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-29 23:21 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246s_parity`;
  2 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib

namespace S6Par

private lemma cop_mod (m n : ℕ) : Nat.Coprime (m % n) n ↔ Nat.Coprime m n := by
  unfold Nat.Coprime; rw [← Nat.gcd_rec n m, Nat.gcd_comm]

private lemma jac_pm (v : ℤ) (W : ℕ) (hvW : v.natAbs ∣ W) (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓW : ¬ ℓ ∣ W) :
    jacobiSym v ℓ = 1 ∨ jacobiSym v ℓ = -1 := by
  apply jacobiSym.eq_one_or_neg_one
  rw [Int.gcd_eq_natAbs]
  simp only [Int.natAbs_natCast]
  have : ¬ ℓ ∣ v.natAbs := fun h => hℓW (h.trans hvW)
  exact (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hℓ).mpr this))

end S6Par

open S6Par in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246s_parity (v : ℤ) (W c : ℕ) (hW : 0 < W) (hWv : 8 * v ∣ (W : ℤ)) (hc4 : c % 4 = 3)
    (hcW : Nat.Coprime ((c - 1) / 2) (W / 2)) (hJ : jacobiSym v ((c - 1) / 2) = 1)
    (z : ℝ) (p : ℕ) (hp : p.Prime) (hpc : p ≡ c [MOD W]) (hz : (((p - 1) / 2 : ℕ) : ℝ) < z ^ 3)
    (hsift : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ (p - 1) / 2 → ¬ ℓ ∣ W → jacobiSym v ℓ = -1 → z ≤ (ℓ : ℝ)) :
    (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ (p - 1) / 2 → jacobiSym v ℓ = 1) ∨
    (∃ ℓ : ℕ, ℓ.Prime ∧ z ≤ (ℓ : ℝ) ∧ ℓ ^ 2 ∣ (p - 1) / 2) ∨
    (∃ s ℓ₁ ℓ₂ : ℕ, (∀ q ∈ s.primeFactors, ¬ q ∣ W ∧ jacobiSym v q = 1) ∧ ℓ₁.Prime ∧ ℓ₂.Prime ∧
      z ≤ (ℓ₁ : ℝ) ∧ ℓ₁ < ℓ₂ ∧ (p - 1) / 2 = s * ℓ₁ * ℓ₂) := by
  -- arithmetic of W
  have h8 : 8 * v.natAbs ∣ W := by
    have h' := Int.natAbs_dvd_natAbs.mpr hWv
    rwa [Int.natAbs_mul, Int.natAbs_natCast] at h'
  obtain ⟨k, hk⟩ := h8
  have hv0 : v.natAbs ≠ 0 := by
    intro h; rw [h] at hk; omega
  have hvW : v.natAbs ∣ W := ⟨8 * k, by rw [hk]; ring⟩
  set W' : ℕ := W / 2 with hW'
  have hk' : W = 8 * (v.natAbs * k) := by rw [hk]; ring
  have hW'eq : W' = 4 * (v.natAbs * k) := by rw [hW']; omega
  have hW2 : W = 2 * W' := by rw [hW'eq]; omega
  have hW'0 : 0 < W' := by omega
  have hm : 4 * v.natAbs ∣ W' := ⟨k, by rw [hW'eq]; ring⟩
  have hW'ev : 2 ∣ W' := ⟨2 * (v.natAbs * k), by rw [hW'eq]; ring⟩
  -- p and c
  have h4W : 4 ∣ W := ⟨2 * v.natAbs * k, by rw [hk]; ring⟩
  have hp4 : p % 4 = 3 := by
    have := Nat.ModEq.of_dvd h4W hpc
    unfold Nat.ModEq at this; omega
  set n : ℕ := (p - 1) / 2 with hn
  set n' : ℕ := (c - 1) / 2 with hn'
  have hpn : p = 2 * n + 1 := by omega
  have hcn : c = 2 * n' + 1 := by omega
  have hnn' : n ≡ n' [MOD W'] := by
    have h1 : 2 * n + 1 ≡ 2 * n' + 1 [MOD 2 * W'] := by rw [← hpn, ← hcn, ← hW2]; exact hpc
    have h2 : 2 * n ≡ 2 * n' [MOD 2 * W'] := Nat.ModEq.add_right_cancel' 1 h1
    exact Nat.ModEq.mul_left_cancel' (by norm_num) h2
  have hncop : Nat.Coprime n W' := by
    rw [← cop_mod n W', hnn', cop_mod]; exact hcW
  have odd_of : ∀ a : ℕ, Nat.Coprime a W' → Odd a := by
    intro a ha
    have h2 : Nat.Coprime a 2 := Nat.Coprime.coprime_dvd_right hW'ev ha
    exact Nat.coprime_two_right.mp h2
  have hnodd : Odd n := odd_of n hncop
  have hn'odd : Odd n' := odd_of n' hcW
  have hn0 : n ≠ 0 := by intro h; have := Nat.odd_iff.mp hnodd; omega
  have hJn : jacobiSym v n = 1 := by
    rw [jacobiSym.mod_right v hnodd, ← Nat.mod_mod_of_dvd n hm, hnn', Nat.mod_mod_of_dvd n' hm,
      ← jacobiSym.mod_right v hn'odd]
    exact hJ
  have hnW : Nat.Coprime n W := by
    rw [hW2]; exact Nat.Coprime.mul_right (Nat.coprime_two_right.mpr hnodd) hncop
  have hndvdW : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ n → ¬ ℓ ∣ W := by
    intro ℓ hℓ hℓn hℓW
    have := Nat.dvd_gcd hℓn hℓW
    rw [hnW.gcd_eq_one] at this
    exact hℓ.one_lt.ne' (Nat.dvd_one.mp this)
  have hz0 : 0 < z := by
    by_contra h; push_neg at h
    have h1 : z ^ 3 ≤ 0 := by
      have : z ^ 3 = z * z ^ 2 := by ring
      rw [this]; exact mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg z)
    have h2 : (0 : ℝ) ≤ ((n : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  by_cases hall : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ n → jacobiSym v ℓ = 1
  · exact Or.inl hall
  push_neg at hall
  obtain ⟨ℓ₁, hℓ₁, hℓ₁n, hℓ₁J⟩ := hall
  have hℓ₁J' : jacobiSym v ℓ₁ = -1 :=
    (jac_pm v W hvW ℓ₁ hℓ₁ (hndvdW ℓ₁ hℓ₁ hℓ₁n)).resolve_left hℓ₁J
  have hzℓ₁ := hsift ℓ₁ hℓ₁ hℓ₁n (hndvdW ℓ₁ hℓ₁ hℓ₁n) hℓ₁J'
  obtain ⟨m₁, hm₁⟩ := hℓ₁n
  have hm₁0 : m₁ ≠ 0 := by rintro rfl; simp at hm₁; exact hn0 hm₁
  have : NeZero ℓ₁ := ⟨hℓ₁.ne_zero⟩
  have : NeZero m₁ := ⟨hm₁0⟩
  have hJm₁ : jacobiSym v m₁ = -1 := by
    have := hJn
    rw [hm₁, jacobiSym.mul_right, hℓ₁J'] at this
    linarith
  obtain ⟨ℓ₂, hℓ₂, hℓ₂m, hℓ₂J⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one hJm₁
  have hℓ₂n : ℓ₂ ∣ n := by rw [hm₁]; exact Dvd.dvd.mul_left hℓ₂m ℓ₁
  have hzℓ₂ := hsift ℓ₂ hℓ₂ hℓ₂n (hndvdW ℓ₂ hℓ₂ hℓ₂n) hℓ₂J
  by_cases heq : ℓ₂ = ℓ₁
  · right; left
    refine ⟨ℓ₁, hℓ₁, hzℓ₁, ?_⟩
    rw [heq] at hℓ₂m
    obtain ⟨r, hr⟩ := hℓ₂m
    exact ⟨r, by rw [hm₁, hr]; ring⟩
  right; right
  obtain ⟨s, hs⟩ := hℓ₂m
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs; exact hm₁0 hs
  have : NeZero ℓ₂ := ⟨hℓ₂.ne_zero⟩
  have : NeZero s := ⟨hs0⟩
  have hns : n = s * ℓ₁ * ℓ₂ := by rw [hm₁, hs]; ring
  have hU : ∀ q ∈ s.primeFactors, ¬ q ∣ W ∧ jacobiSym v q = 1 := by
    intro q hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqs := Nat.dvd_of_mem_primeFactors hq
    have hqn : q ∣ n := by rw [hns]; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right hqs _) _
    refine ⟨hndvdW q hqp hqn, ?_⟩
    rcases jac_pm v W hvW q hqp (hndvdW q hqp hqn) with h | h
    · exact h
    · exfalso
      have hzq := hsift q hqp hqn (hndvdW q hqp hqn) h
      have hqle : q ≤ s := Nat.le_of_dvd (Nat.pos_of_ne_zero hs0) hqs
      have hle : ℓ₁ * ℓ₂ * q ≤ n := by
        rw [hns]
        calc ℓ₁ * ℓ₂ * q ≤ ℓ₁ * ℓ₂ * s := Nat.mul_le_mul_left _ hqle
          _ = s * ℓ₁ * ℓ₂ := by ring
      have hleR : (ℓ₁ : ℝ) * ℓ₂ * q ≤ (n : ℝ) := by exact_mod_cast hle
      have hz3 : z ^ 3 ≤ (ℓ₁ : ℝ) * ℓ₂ * q := by
        have : z ^ 3 = z * z * z := by ring
        rw [this]
        apply mul_le_mul (mul_le_mul hzℓ₁ hzℓ₂ hz0.le (by positivity)) hzq hz0.le (by positivity)
      linarith
  rcases lt_or_gt_of_ne heq with hlt | hgt
  · exact ⟨s, ℓ₂, ℓ₁, hU, hℓ₂, hℓ₁, hzℓ₂, hlt, by rw [hns]; ring⟩
  · exact ⟨s, ℓ₁, ℓ₂, hU, hℓ₁, hℓ₂, hzℓ₁, hgt, hns⟩
