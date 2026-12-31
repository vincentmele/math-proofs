import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

open LarsenShiftedCarmichael

lemma p246c_natAbs_eq (a : ℤ) (ha : a = 1 ∨ a = -1) (p : ℕ) (hp : p.Prime) (h3 : 3 ≤ p) :
    ((p : ℤ) - a).natAbs = 2 * halfShift a p := by
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  obtain ⟨k, hk⟩ := hodd
  unfold halfShift
  rcases ha with rfl | rfl <;> omega

theorem solution (a : ℤ) (ha : a = 1 ∨ a = -1) (p₂ p₃ : ℕ) (h₂ : p₂.Prime) (h₃ : p₃.Prime) (hne : p₂ ≠ p₃)
    (hp₂ : 3 ≤ p₂) (hp₃ : 3 ≤ p₃) :
    multModulus a (p₂ * p₃) = Nat.lcm (halfShift a p₂) (halfShift a p₃) := by
  have hP : p₂ * p₃ ≠ 1 := by
    have : 9 ≤ p₂ * p₃ := by nlinarith
    omega
  have hpf : (p₂ * p₃).primeFactors = {p₂, p₃} := by
    rw [Nat.primeFactors_mul h₂.ne_zero h₃.ne_zero, h₂.primeFactors, h₃.primeFactors]
    rfl
  unfold multModulus lambdaA
  rw [if_neg hP, hpf, Finset.lcm_insert, Finset.lcm_singleton, normalize_eq, lcm_eq_nat_lcm,
    p246c_natAbs_eq a ha p₂ h₂ hp₂, p246c_natAbs_eq a ha p₃ h₃ hp₃, Nat.lcm_mul_left]
  omega
