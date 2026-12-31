/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246c_modulus`, Prove2Me theorem 5a2a7a93-15d2-59f5-af32-be12017c7489
  https://prove2.me/theorems/5a2a7a93-15d2-59f5-af32-be12017c7489
Submission 353098b4-abd5-472a-9790-78b42855538c by vincentmele,
  submitted 2026-12-28 01:12 UTC, accepted 2026-12-28 01:13 UTC.
Statement by vincentmele, published 2026-12-28 01:07 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-28 01:13 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246c_modulus`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

open LarsenShiftedCarmichael

private lemma p246c_natAbs_eq (a : ℤ) (ha : a = 1 ∨ a = -1) (p : ℕ) (hp : p.Prime) (h3 : 3 ≤ p) :
    ((p : ℤ) - a).natAbs = 2 * halfShift a p := by
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  obtain ⟨k, hk⟩ := hodd
  unfold halfShift
  rcases ha with rfl | rfl <;> omega

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246c_modulus (a : ℤ) (ha : a = 1 ∨ a = -1) (p₂ p₃ : ℕ) (h₂ : p₂.Prime) (h₃ : p₃.Prime) (hne : p₂ ≠ p₃)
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
