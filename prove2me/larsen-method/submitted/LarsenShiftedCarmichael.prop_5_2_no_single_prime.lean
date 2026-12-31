import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace P246a

open LarsenShiftedCarmichael

theorem multModulus_one_prime (r : ℕ) (hr : r.Prime) : multModulus 1 r = (r - 1) / 2 := by
  have h1 : r ≠ 1 := hr.ne_one
  simp only [multModulus, lambdaA, h1, if_false, Nat.Prime.primeFactors hr]
  have : ((r : ℤ) - 1).natAbs = r - 1 := by
    have := hr.one_lt
    omega
  simp [this]

theorem solution_aux (r : ℕ) (hr : r.Prime) : ¬ AdmissibleMultiplier 1 (-1) r := by
  rintro ⟨hP0, hsq, hodd, hcond, hgcd, hord, hE⟩
  have hr4 : (r : ℤ) ≡ 1 + 2 [ZMOD 4] :=
    (hcond r (by simp [Nat.Prime.primeFactors hr])).2
  have hr3 : r % 4 = 3 := by
    have := Int.emod_emod_of_dvd (r : ℤ) (dvd_refl 4)
    unfold Int.ModEq at hr4
    omega
  have hM : multModulus 1 r = (r - 1) / 2 := multModulus_one_prime r hr
  obtain ⟨M, hMdef⟩ : ∃ M, multModulus 1 r = M := ⟨_, rfl⟩
  rw [hMdef] at hord hgcd
  have hMv : M = (r - 1) / 2 := by rw [← hMdef, hM]
  by_cases hM1 : M = 1
  · have hr3' : r = 3 := by omega
    apply hE
    subst hr3'
    exact ⟨1, odd_one, Or.inr (by norm_num)⟩
  · have hM3 : 3 ≤ M := by omega
    have : Fact (2 < M) := ⟨by omega⟩
    have hrM : (r : ZMod M) = 1 := by
      have : r = 2 * M + 1 := by omega
      rw [this]
      push_cast
      simp
    rw [hrM] at hord
    have hinv : (1 : ZMod M)⁻¹ = 1 := ZMod.inv_eq_of_mul_eq_one M _ _ (by simp)
    rw [hinv] at hord
    simp only [mul_one, Int.cast_neg, Int.cast_one] at hord
    have h2 : orderOf (-1 : ZMod M) = 2 := by
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact orderOf_eq_prime (by simp) ZMod.neg_one_ne_one
    rw [h2] at hord
    exact absurd hord (by decide)

end P246a

open LarsenShiftedCarmichael in
theorem solution (r : ℕ) (hr : r.Prime) : ¬ AdmissibleMultiplier 1 (-1) r :=
  P246a.solution_aux r hr
