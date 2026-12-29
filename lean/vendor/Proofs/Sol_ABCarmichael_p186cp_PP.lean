/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichael.p186cp_PP`, Prove2Me theorem 4e938a44-a951-5018-ba20-7af77d44c4c1
  https://prove2.me/theorems/4e938a44-a951-5018-ba20-7af77d44c4c1
Submission bb2260b7-1262-4983-b8cf-0f88429f1455 by vincentmele,
  submitted 2026-12-23 04:55 UTC, accepted 2026-12-23 04:56 UTC.
Statement by vincentmele, published 2026-12-23 04:46 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 04:56 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichael_p186cp_PP`;
  2 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Theorems.Thm_ACarmichael_card_large_prime_divisors
open Real Filter
open scoped Topology

namespace ABCarmichael

private theorem p186_three (X : ℝ) (hX : 1 < X) (n : ℕ) (hn : 0 < n)
    (hn2 : (n : ℝ) ≤ X ^ ((3 : ℝ) / 2)) :
    (n.primeFactors.filter (fun p : ℕ => Real.sqrt X < p)).card ≤ 3 := by
  have hs : 1 < Real.sqrt X := by
    rw [Real.lt_sqrt (by norm_num)]; first | linarith | nlinarith
  have h := ACarmichael.card_large_prime_divisors n hn.ne' (Real.sqrt X) hs
  have hlog1 : Real.log (Real.sqrt X) = Real.log X / 2 := by
    rw [Real.log_sqrt (by linarith)]
  have hlog2 : Real.log n ≤ 3 / 2 * Real.log X := by
    have := Real.log_le_log (by exact_mod_cast hn) hn2
    rwa [Real.log_rpow (by linarith)] at this
  have hX0 : 0 < Real.log X := Real.log_pos hX
  rw [hlog1] at h
  have : ((n.primeFactors.filter (fun p : ℕ => Real.sqrt X < p)).card : ℝ) ≤ 3 := by
    first | linarith | nlinarith
  exact_mod_cast this

private theorem p186_PP (c : ℕ) (a : ℤ) (X : ℝ) (hX : 1 < X) (P : Finset ℕ) {k : ℕ}
    (qs : Fin k → ℕ) (hPp : ∀ p ∈ P, p.Prime)
    (hP : ∀ p ∈ P, Real.sqrt X < p)
    (hq : ∀ j, 0 < (c : ℤ) * qs j - a ∧ (((c : ℤ) * qs j - a : ℤ) : ℝ) ≤ X ^ ((3 : ℝ) / 2)) :
    (P \ P.filter (fun p => ∀ j, p ≠ qs j ∧ ¬ ((p : ℤ) ∣ (c : ℤ) * qs j - a))).card ≤ 4 * k := by
  classical
  have hsub : P \ P.filter (fun p => ∀ j, p ≠ qs j ∧ ¬ ((p : ℤ) ∣ (c : ℤ) * qs j - a)) ⊆
      (Finset.univ : Finset (Fin k)).biUnion (fun j =>
        insert (qs j) ((((c : ℤ) * qs j - a).natAbs.primeFactors).filter
          (fun p : ℕ => Real.sqrt X < p))) := by
    intro p hp
    rw [Finset.mem_sdiff, Finset.mem_filter] at hp
    obtain ⟨hpP, hpn⟩ := hp
    have : ∃ j, p = qs j ∨ ((p : ℤ) ∣ (c : ℤ) * qs j - a) := by
      by_contra hcon
      push_neg at hcon
      exact hpn ⟨hpP, fun j => ⟨(hcon j).1, (hcon j).2⟩⟩
    obtain ⟨j, hj⟩ := this
    rw [Finset.mem_biUnion]
    refine ⟨j, Finset.mem_univ _, ?_⟩
    rw [Finset.mem_insert]
    rcases hj with h | h
    · exact Or.inl h
    · right
      rw [Finset.mem_filter, Nat.mem_primeFactors]
      refine ⟨⟨hPp p hpP, ?_, ?_⟩, hP p hpP⟩
      · exact Int.natCast_dvd.1 h
      · exact Int.natAbs_ne_zero.2 (hq j).1.ne'
  calc _ ≤ ((Finset.univ : Finset (Fin k)).biUnion (fun j =>
        insert (qs j) ((((c : ℤ) * qs j - a).natAbs.primeFactors).filter
          (fun p : ℕ => Real.sqrt X < p)))).card := Finset.card_le_card hsub
    _ ≤ ∑ j : Fin k, (insert (qs j) ((((c : ℤ) * qs j - a).natAbs.primeFactors).filter
          (fun p : ℕ => Real.sqrt X < p))).card := Finset.card_biUnion_le
    _ ≤ ∑ _j : Fin k, 4 := by
        apply Finset.sum_le_sum
        intro j _
        refine (Finset.card_insert_le _ _).trans ?_
        have := p186_three X hX ((c : ℤ) * qs j - a).natAbs (Int.natAbs_pos.2 (hq j).1.ne') (by
          have h1 : ((((c : ℤ) * qs j - a).natAbs : ℕ) : ℝ) = (((c : ℤ) * qs j - a : ℤ) : ℝ) := by
            rw [← Int.cast_natCast, Int.natAbs_of_nonneg (hq j).1.le]
          rw [h1]; exact (hq j).2)
        omega
    _ = 4 * k := by simp [mul_comm]

end ABCarmichael

open ABCarmichael

theorem _root_.P2MRelease.sol_ABCarmichael_p186cp_PP (c : ℕ) (a : ℤ) (X : ℝ) (hX : 1 < X) (P : Finset ℕ) {k : ℕ}
    (qs : Fin k → ℕ) (hPp : ∀ p ∈ P, p.Prime)
    (hP : ∀ p ∈ P, Real.sqrt X < p)
    (hq : ∀ j, 0 < (c : ℤ) * qs j - a ∧ (((c : ℤ) * qs j - a : ℤ) : ℝ) ≤ X ^ ((3 : ℝ) / 2)) :
    (P \ P.filter (fun p => ∀ j, p ≠ qs j ∧ ¬ ((p : ℤ) ∣ (c : ℤ) * qs j - a))).card ≤ 4 * k :=
  p186_PP c a X hX P qs hPp hP hq
