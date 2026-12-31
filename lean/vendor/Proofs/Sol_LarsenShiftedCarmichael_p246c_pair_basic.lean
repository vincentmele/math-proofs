/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246c_pair_basic`, Prove2Me theorem d1e7bad7-6b62-5381-be1d-52fbe61df0a8
  https://prove2.me/theorems/d1e7bad7-6b62-5381-be1d-52fbe61df0a8
Submission 2c2524a6-e007-48e9-a113-9d406ad0dc6e by vincentmele,
  submitted 2026-12-28 01:41 UTC, accepted 2026-12-28 01:42 UTC.
Statement by vincentmele, published 2026-12-28 01:08 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-28 01:42 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246c_pair_basic`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_LarsenShiftedCarmichael_p246c_pair_data
import Theorems.Thm_LarsenShiftedCarmichael_p246c_pair_coprime

open LarsenShiftedCarmichael

/-- `b p₂ p₃` is not in `E` when `p₂ > 3` is a prime not dividing `b p₃`. -/
private lemma p246c_not_InE (b : ℤ) (p₂ p₃ : ℕ) (h2 : p₂.Prime) (hgt : 3 < p₂) (hb2 : ¬ (p₂ : ℤ) ∣ b)
    (hp3 : ¬ (p₂ : ℤ) ∣ (p₃ : ℤ)) : ¬ InE (b * ((p₂ * p₃ : ℕ) : ℤ)) := by
  rintro ⟨s, -, h | h⟩
  · have hp : Prime (p₂ : ℤ) := Nat.prime_iff_prime_int.1 h2
    have hd : (p₂ : ℤ) ∣ s ^ 2 := ⟨-(b * p₃), by push_cast at h; linarith⟩
    obtain ⟨t, rfl⟩ := hp.dvd_of_dvd_pow hd
    have hne : (p₂ : ℤ) ≠ 0 := hp.ne_zero
    have : (p₂ : ℤ) * (b * p₃) = (p₂ : ℤ) * (-(p₂ * t ^ 2)) := by push_cast at h; linarith
    have h5 := mul_left_cancel₀ hne this
    have : (p₂ : ℤ) ∣ b * p₃ := ⟨-(t ^ 2), by linarith⟩
    rcases hp.dvd_or_dvd this with h6 | h6
    · exact hb2 h6
    · exact hp3 h6
  · have hp : Prime (p₂ : ℤ) := Nat.prime_iff_prime_int.1 h2
    have hd : (p₂ : ℤ) ∣ 3 * s ^ 2 := ⟨-(b * p₃), by push_cast at h; linarith⟩
    have hd2 : (p₂ : ℤ) ∣ s ^ 2 := by
      rcases hp.dvd_or_dvd hd with h3 | h3
      · exfalso
        have := Int.le_of_dvd (by norm_num) h3
        omega
      · exact h3
    obtain ⟨t, rfl⟩ := hp.dvd_of_dvd_pow hd2
    have hne : (p₂ : ℤ) ≠ 0 := hp.ne_zero
    have : (p₂ : ℤ) * (b * p₃) = (p₂ : ℤ) * (-3 * (p₂ * t ^ 2)) := by push_cast at h; linarith
    have h5 := mul_left_cancel₀ hne this
    have : (p₂ : ℤ) ∣ b * p₃ := ⟨-3 * t ^ 2, by rw [h5]; ring⟩
    rcases hp.dvd_or_dvd this with h6 | h6
    · exact hb2 h6
    · exact hp3 h6

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246c_pair_basic (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : b ≠ 0) (T n₂ n₃ : ℕ)
    (hn₂ : 2 ^ 100 < n₂) (hbn : (b.natAbs : ℝ) < (n₂ : ℝ) ^ ((1 : ℝ) / 100))
    (hn₃ : (2 * n₂ : ℝ) < (n₃ : ℝ) ^ ((1 : ℝ) / 100)) (p₂ p₃ : ℕ)
    (hp₂ : p₂ ∈ P2set a T n₂) (hp₃ : p₃ ∈ P3set a b T n₂ n₃)
    (hord : Odd (orderOf ((b : ZMod (multModulus a (p₂ * p₃))) *
      ((p₂ * p₃ : ℕ) : ZMod (multModulus a (p₂ * p₃)))⁻¹))) :
    AdmissibleMultiplier a b (p₂ * p₃) := by
  have hcop := p246c_pair_coprime a b ha hb T n₂ n₃ hn₂ hbn hn₃ p₂ p₃ hp₂ hp₃
  have hn2a : n₂ ≤ p₂ := by
    simp only [P2set, Finset.mem_filter, Finset.mem_Ico] at hp₂
    exact hp₂.1.1
  obtain ⟨h2, h3, h23, hp3, hbp, e2, e3, o2, o3, q2p3, f2, f3, c2, c3⟩ :=
    p246c_pair_data a b ha hb T n₂ n₃ hn₂ hbn hn₃ p₂ p₃ hp₂ hp₃
  have hgt : 3 < p₂ := by
    have : (2 : ℕ) ^ 100 ≥ 3 := by norm_num
    omega
  have hodd2 : Odd p₂ := h2.odd_of_ne_two (by omega)
  have hodd3 : Odd p₃ := h3.odd_of_ne_two (by omega)
  have hnd : ∀ r ∈ (p₂ * p₃).primeFactors, ¬ (r : ℤ) ∣ b := by
    intro r hr hdvd
    have hr' : r = p₂ ∨ r = p₃ := by
      rw [Nat.primeFactors_mul h2.ne_zero h3.ne_zero, h2.primeFactors, h3.primeFactors] at hr
      simpa using hr
    have h1 : r ∣ b.natAbs := Int.natCast_dvd.1 hdvd
    have h4 := Nat.le_of_dvd (Int.natAbs_pos.2 hb) h1
    rcases hr' with rfl | rfl <;> omega
  refine ⟨Nat.mul_pos h2.pos h3.pos, ?_, hodd2.mul hodd3, ?_, ?_, hord, ?_⟩
  · exact Nat.squarefree_mul_iff.2 ⟨(Nat.coprime_primes h2 h3).2 h23.ne, Irreducible.squarefree h2,
      Irreducible.squarefree h3⟩
  · intro r hr
    refine ⟨hnd r hr, ?_⟩
    have hr' : r = p₂ ∨ r = p₃ := by
      rw [Nat.primeFactors_mul h2.ne_zero h3.ne_zero, h2.primeFactors, h3.primeFactors] at hr
      simpa using hr
    obtain ⟨j2, hj2⟩ := o2
    obtain ⟨j3, hj3⟩ := o3
    rcases hr' with rfl | rfl
    · unfold Int.ModEq; omega
    · unfold Int.ModEq; omega
  · have : Nat.gcd (multModulus a (p₂ * p₃)) (b.natAbs * (p₂ * p₃)) = 1 := hcop
    simpa [Int.gcd, Int.natAbs_mul] using this
  · exact p246c_not_InE b p₂ p₃ h2 hgt (hnd p₂ (by simp [Nat.primeFactors_mul h2.ne_zero h3.ne_zero, h2.primeFactors, h3.primeFactors]))
      (by
        intro h
        have := Int.natCast_dvd_natCast.1 h
        have := (Nat.prime_dvd_prime_iff_eq h2 h3).1 this
        omega)
