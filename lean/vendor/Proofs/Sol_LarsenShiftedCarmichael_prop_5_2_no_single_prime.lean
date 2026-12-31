/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.prop_5_2_no_single_prime`, Prove2Me theorem 01a797b0-a07a-56a4-859c-f1788f2549b9
  https://prove2.me/theorems/01a797b0-a07a-56a4-859c-f1788f2549b9
Submission 6bad5a7f-6ad1-4580-84c4-92c8d4d6ef4c by vincentmele,
  submitted 2026-12-28 01:23 UTC, accepted 2026-12-28 01:24 UTC.
Statement by vincentmele, published 2026-12-27 17:51 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-28 01:24 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_prop_5_2_no_single_prime`;
  2 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace P246a

open LarsenShiftedCarmichael

private theorem multModulus_one_prime (r : ℕ) (hr : r.Prime) : multModulus 1 r = (r - 1) / 2 := by
  have h1 : r ≠ 1 := hr.ne_one
  simp only [multModulus, lambdaA, h1, if_false, Nat.Prime.primeFactors hr]
  have : ((r : ℤ) - 1).natAbs = r - 1 := by
    have := hr.one_lt
    omega
  simp [this]

private theorem solution_aux (r : ℕ) (hr : r.Prime) : ¬ AdmissibleMultiplier 1 (-1) r := by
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
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_prop_5_2_no_single_prime (r : ℕ) (hr : r.Prime) : ¬ AdmissibleMultiplier 1 (-1) r :=
  P246a.solution_aux r hr
