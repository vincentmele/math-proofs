/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.prop_5_2_table`, Prove2Me theorem f19f9960-fdde-5aa4-a7e3-e8f01c3e6daa
  https://prove2.me/theorems/f19f9960-fdde-5aa4-a7e3-e8f01c3e6daa
Submission 7e301543-ae7f-4315-8920-b0ba1461ec6e by vincentmele,
  submitted 2026-12-28 01:24 UTC, accepted 2026-12-28 01:25 UTC.
Statement by vincentmele, published 2026-12-27 00:34 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-28 01:25 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_prop_5_2_table`;
  55 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace P246a

open LarsenShiftedCarmichael

/-- `t` is not in `E` when `|t| ≤ n²` and no `s ≤ n` has `t = -s²` or `t = -3 s²`. -/
private theorem notE_of (t : ℤ) (n : ℕ) (hn : t.natAbs ≤ n ^ 2)
    (h : ∀ s ∈ Finset.range (n + 1), t ≠ -(s : ℤ) ^ 2 ∧ t ≠ -3 * (s : ℤ) ^ 2) : ¬ InE t := by
  rintro ⟨s, -, hs⟩
  have key : (s.natAbs : ℤ) ^ 2 = s ^ 2 := by rw [Int.natAbs_sq]
  have hsn : s.natAbs ≤ n := by
    by_contra hlt
    push Not at hlt
    have h1 : n + 1 ≤ s.natAbs := hlt
    have h2 : ((n : ℤ) + 1) ^ 2 ≤ (s.natAbs : ℤ) ^ 2 := by
      have : ((n : ℤ) + 1) ≤ (s.natAbs : ℤ) := by exact_mod_cast h1
      nlinarith
    have h3 : (t.natAbs : ℤ) ≤ (n : ℤ) ^ 2 := by exact_mod_cast hn
    rcases hs with hs | hs
    · have : (t.natAbs : ℤ) = s ^ 2 := by rw [hs, Int.natCast_natAbs]; simp [abs_of_nonneg (sq_nonneg s)]
      nlinarith
    · have : (t.natAbs : ℤ) = 3 * s ^ 2 := by
        rw [hs, Int.natCast_natAbs]
        have : (0:ℤ) ≤ 3 * s ^ 2 := by positivity
        rw [abs_of_nonpos (by linarith)]; ring
      nlinarith
  have := h s.natAbs (Finset.mem_range.2 (by omega))
  rcases hs with hs | hs
  · exact this.1 (by rw [key]; exact hs)
  · exact this.2 (by rw [key]; exact hs)

private theorem squarefree_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) : Squarefree (∏ p ∈ S, p) := by
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq => ?_)
    fun p hp => (hS p hp).squarefree
  simp only [← Nat.coprime_iff_isRelPrime]
  exact (Nat.coprime_primes (hS p hp) (hS q hq)).mpr hpq

private theorem adm_of (a b : ℤ) (S : Finset ℕ) (P M inv o : ℕ)
    (hS : ∀ p ∈ S, p.Prime) (hP : ∏ p ∈ S, p = P) (hP1 : P ≠ 1) (hPodd : Odd P)
    (hr : ∀ p ∈ S, ¬ (p : ℤ) ∣ b ∧ (p : ℤ) ≡ a + 2 [ZMOD 4])
    (hM : (S.lcm fun r : ℕ => ((r : ℤ) - a).natAbs) / 2 = M)
    (hgcd : Int.gcd (M : ℤ) (b * P) = 1)
    (hinv : (P : ZMod M) * (inv : ZMod M) = 1)
    (ho : Odd o) (hpow : ((b : ZMod M) * (inv : ZMod M)) ^ o = 1)
    (hE : ¬ InE (b * P)) : AdmissibleMultiplier a b P := by
  have hpf : P.primeFactors = S := by rw [← hP]; exact Nat.primeFactors_prod hS
  have hmm : multModulus a P = M := by
    simp only [multModulus, lambdaA, hP1, if_false, hpf]; exact hM
  refine ⟨?_, ?_, hPodd, ?_, ?_, ?_, hE⟩
  · rw [← hP]; exact Finset.prod_pos (fun p hp => (hS p hp).pos)
  · rw [← hP]; exact squarefree_prod_primes S hS
  · rw [hpf]; exact hr
  · rw [hmm]; exact hgcd
  · rw [hmm]
    have : ((P : ℕ) : ZMod M)⁻¹ = inv := ZMod.inv_eq_of_mul_eq_one M _ _ hinv
    rw [this]
    exact Odd.of_dvd_nat ho (orderOf_dvd_of_pow_eq_one hpow)

private theorem row_pos_1 : AdmissibleMultiplier (1) (-1) 161 :=
  adm_of (1) (-1) {7, 23} 161 33 8 5 (by decide +kernel) (by decide) (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide +kernel)
    (notE_of _ 13 (by norm_num) (by decide +kernel))

private theorem row_pos_3 : AdmissibleMultiplier (1) (-3) 517 :=
  adm_of (1) (-3) {11, 47} 517 115 113 11 (by decide +kernel) (by decide) (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide +kernel)
    (notE_of _ 40 (by norm_num) (by decide +kernel))

private theorem row_pos_9 : AdmissibleMultiplier (1) (-9) 11 :=
  adm_of (1) (-9) {11} 11 5 1 1 (by decide +kernel) (by decide) (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide +kernel)
    (notE_of _ 10 (by norm_num) (by decide +kernel))

private theorem row_pos_25 : AdmissibleMultiplier (1) (-25) 83 :=
  adm_of (1) (-25) {83} 83 41 1 5 (by decide +kernel) (by decide) (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide +kernel)
    (notE_of _ 46 (by norm_num) (by decide +kernel))

private theorem row_pos_27 : AdmissibleMultiplier (1) (-27) 3013 :=
  adm_of (1) (-27) {23, 131} 3013 715 472 15 (by decide +kernel) (by decide) (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide +kernel)
    (notE_of _ 286 (by norm_num) (by decide +kernel))

private theorem row_pos_49 : AdmissibleMultiplier (1) (-49) 11 :=
  adm_of (1) (-49) {11} 11 5 1 1 (by decide +kernel) (by decide) (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide +kernel)
    (notE_of _ 24 (by norm_num) (by decide +kernel))

private theorem row_pos_75 : AdmissibleMultiplier (1) (-75) 6049 :=
  adm_of (1) (-75) {23, 263} 6049 1441 450 65 (by decide +kernel) (by decide) (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide +kernel)
    (notE_of _ 674 (by norm_num) (by decide +kernel))

private theorem row_pos_81 : AdmissibleMultiplier (1) (-81) 83 :=
  adm_of (1) (-81) {83} 83 41 1 1 (by decide +kernel) (by decide) (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide +kernel)
    (notE_of _ 82 (by norm_num) (by decide +kernel))

private theorem row_pos_121 : AdmissibleMultiplier (1) (-121) 59 :=
  adm_of (1) (-121) {59} 59 29 1 7 (by decide +kernel) (by decide) (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide +kernel)
    (notE_of _ 85 (by norm_num) (by decide +kernel))

private theorem row_pos_147 : AdmissibleMultiplier (1) (-147) 2461 :=
  adm_of (1) (-147) {23, 107} 2461 583 348 65 (by decide +kernel) (by decide) (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide +kernel)
    (notE_of _ 602 (by norm_num) (by decide +kernel))

private theorem row_pos_169 : AdmissibleMultiplier (1) (-169) 11 :=
  adm_of (1) (-169) {11} 11 5 1 1 (by decide +kernel) (by decide) (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide +kernel)
    (notE_of _ 44 (by norm_num) (by decide +kernel))

private theorem row_pos_225 : AdmissibleMultiplier (1) (-225) 59 :=
  adm_of (1) (-225) {59} 59 29 1 7 (by decide +kernel) (by decide) (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide +kernel)
    (notE_of _ 116 (by norm_num) (by decide +kernel))

private theorem row_pos_243 : AdmissibleMultiplier (1) (-243) 517 :=
  adm_of (1) (-243) {11, 47} 517 115 113 11 (by decide +kernel) (by decide) (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide +kernel)
    (notE_of _ 355 (by norm_num) (by decide +kernel))

private theorem row_pos_289 : AdmissibleMultiplier (1) (-289) 11 :=
  adm_of (1) (-289) {11} 11 5 1 1 (by decide +kernel) (by decide) (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide +kernel)
    (notE_of _ 57 (by norm_num) (by decide +kernel))

private theorem row_pos_361 : AdmissibleMultiplier (1) (-361) 59 :=
  adm_of (1) (-361) {59} 59 29 1 7 (by decide +kernel) (by decide) (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide +kernel)
    (notE_of _ 146 (by norm_num) (by decide +kernel))

private theorem row_pos_363 : AdmissibleMultiplier (1) (-363) 3901 :=
  adm_of (1) (-363) {47, 83} 3901 943 212 11 (by decide +kernel) (by decide) (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide +kernel)
    (notE_of _ 1190 (by norm_num) (by decide +kernel))

private theorem row_pos_441 : AdmissibleMultiplier (1) (-441) 59 :=
  adm_of (1) (-441) {59} 59 29 1 7 (by decide +kernel) (by decide) (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide +kernel)
    (notE_of _ 162 (by norm_num) (by decide +kernel))

private theorem row_pos_507 : AdmissibleMultiplier (1) (-507) 2461 :=
  adm_of (1) (-507) {23, 107} 2461 583 348 5 (by decide +kernel) (by decide) (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide +kernel)
    (notE_of _ 1118 (by norm_num) (by decide +kernel))

private theorem row_pos_529 : AdmissibleMultiplier (1) (-529) 11 :=
  adm_of (1) (-529) {11} 11 5 1 1 (by decide +kernel) (by decide) (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide +kernel)
    (notE_of _ 77 (by norm_num) (by decide +kernel))

private theorem row_pos_625 : AdmissibleMultiplier (1) (-625) 161 :=
  adm_of (1) (-625) {7, 23} 161 33 8 5 (by decide +kernel) (by decide) (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide +kernel)
    (notE_of _ 318 (by norm_num) (by decide +kernel))

private theorem row_pos_675 : AdmissibleMultiplier (1) (-675) 2461 :=
  adm_of (1) (-675) {23, 107} 2461 583 348 65 (by decide +kernel) (by decide) (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide +kernel)
    (notE_of _ 1289 (by norm_num) (by decide +kernel))

private theorem row_pos_729 : AdmissibleMultiplier (1) (-729) 11 :=
  adm_of (1) (-729) {11} 11 5 1 1 (by decide +kernel) (by decide) (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide +kernel)
    (notE_of _ 90 (by norm_num) (by decide +kernel))

private theorem row_pos_841 : AdmissibleMultiplier (1) (-841) 161 :=
  adm_of (1) (-841) {7, 23} 161 33 8 5 (by decide +kernel) (by decide) (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide +kernel)
    (notE_of _ 368 (by norm_num) (by decide +kernel))

private theorem row_pos_867 : AdmissibleMultiplier (1) (-867) 2461 :=
  adm_of (1) (-867) {23, 107} 2461 583 348 65 (by decide +kernel) (by decide) (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide +kernel)
    (notE_of _ 1461 (by norm_num) (by decide +kernel))

private theorem row_pos_961 : AdmissibleMultiplier (1) (-961) 59 :=
  adm_of (1) (-961) {59} 59 29 1 7 (by decide +kernel) (by decide) (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide +kernel)
    (notE_of _ 239 (by norm_num) (by decide +kernel))

private theorem row_neg_1 : AdmissibleMultiplier (-1) (-1) 5 :=
  adm_of (-1) (-1) {5} 5 3 2 1 (by decide +kernel) (by decide) (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide +kernel)
    (notE_of _ 3 (by norm_num) (by decide +kernel))

private theorem row_neg_3 : AdmissibleMultiplier (-1) (-3) 241 :=
  adm_of (-1) (-3) {241} 241 121 120 5 (by decide +kernel) (by decide) (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide +kernel)
    (notE_of _ 27 (by norm_num) (by decide +kernel))

private theorem row_neg_9 : AdmissibleMultiplier (-1) (-9) 13 :=
  adm_of (-1) (-9) {13} 13 7 6 3 (by decide +kernel) (by decide) (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide +kernel)
    (notE_of _ 11 (by norm_num) (by decide +kernel))

private theorem row_neg_25 : AdmissibleMultiplier (-1) (-25) 13 :=
  adm_of (-1) (-25) {13} 13 7 6 3 (by decide +kernel) (by decide) (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide +kernel)
    (notE_of _ 19 (by norm_num) (by decide +kernel))

private theorem row_neg_27 : AdmissibleMultiplier (-1) (-27) 241 :=
  adm_of (-1) (-27) {241} 241 121 120 5 (by decide +kernel) (by decide) (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide +kernel)
    (notE_of _ 81 (by norm_num) (by decide +kernel))

private theorem row_neg_49 : AdmissibleMultiplier (-1) (-49) 5 :=
  adm_of (-1) (-49) {5} 5 3 2 1 (by decide +kernel) (by decide) (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide +kernel)
    (notE_of _ 16 (by norm_num) (by decide +kernel))

private theorem row_neg_75 : AdmissibleMultiplier (-1) (-75) 73 :=
  adm_of (-1) (-75) {73} 73 37 36 1 (by decide +kernel) (by decide) (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide +kernel)
    (notE_of _ 74 (by norm_num) (by decide +kernel))

private theorem row_neg_81 : AdmissibleMultiplier (-1) (-81) 13 :=
  adm_of (-1) (-81) {13} 13 7 6 3 (by decide +kernel) (by decide) (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide +kernel)
    (notE_of _ 33 (by norm_num) (by decide +kernel))

private theorem row_neg_121 : AdmissibleMultiplier (-1) (-121) 5 :=
  adm_of (-1) (-121) {5} 5 3 2 1 (by decide +kernel) (by decide) (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide +kernel)
    (notE_of _ 25 (by norm_num) (by decide +kernel))

private theorem row_neg_147 : AdmissibleMultiplier (-1) (-147) 241 :=
  adm_of (-1) (-147) {241} 241 121 120 55 (by decide +kernel) (by decide) (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide +kernel)
    (notE_of _ 189 (by norm_num) (by decide +kernel))

private theorem row_neg_169 : AdmissibleMultiplier (-1) (-169) 5 :=
  adm_of (-1) (-169) {5} 5 3 2 1 (by decide +kernel) (by decide) (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide +kernel)
    (notE_of _ 30 (by norm_num) (by decide +kernel))

private theorem row_neg_225 : AdmissibleMultiplier (-1) (-225) 13 :=
  adm_of (-1) (-225) {13} 13 7 6 1 (by decide +kernel) (by decide) (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide +kernel)
    (notE_of _ 55 (by norm_num) (by decide +kernel))

private theorem row_neg_243 : AdmissibleMultiplier (-1) (-243) 241 :=
  adm_of (-1) (-243) {241} 241 121 120 1 (by decide +kernel) (by decide) (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide +kernel)
    (notE_of _ 242 (by norm_num) (by decide +kernel))

private theorem row_neg_289 : AdmissibleMultiplier (-1) (-289) 5 :=
  adm_of (-1) (-289) {5} 5 3 2 1 (by decide +kernel) (by decide) (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide +kernel)
    (notE_of _ 39 (by norm_num) (by decide +kernel))

private theorem row_neg_361 : AdmissibleMultiplier (-1) (-361) 5 :=
  adm_of (-1) (-361) {5} 5 3 2 1 (by decide +kernel) (by decide) (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide +kernel)
    (notE_of _ 43 (by norm_num) (by decide +kernel))

private theorem row_neg_363 : AdmissibleMultiplier (-1) (-363) 793 :=
  adm_of (-1) (-363) {13, 61} 793 217 81 15 (by decide +kernel) (by decide) (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide +kernel)
    (notE_of _ 537 (by norm_num) (by decide +kernel))

private theorem row_neg_441 : AdmissibleMultiplier (-1) (-441) 37 :=
  adm_of (-1) (-441) {37} 37 19 18 9 (by decide +kernel) (by decide) (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide +kernel)
    (notE_of _ 128 (by norm_num) (by decide +kernel))

private theorem row_neg_507 : AdmissibleMultiplier (-1) (-507) 73 :=
  adm_of (-1) (-507) {73} 73 37 36 3 (by decide +kernel) (by decide) (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide +kernel)
    (notE_of _ 193 (by norm_num) (by decide +kernel))

private theorem row_neg_529 : AdmissibleMultiplier (-1) (-529) 5 :=
  adm_of (-1) (-529) {5} 5 3 2 1 (by decide +kernel) (by decide) (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide +kernel)
    (notE_of _ 52 (by norm_num) (by decide +kernel))

private theorem row_neg_625 : AdmissibleMultiplier (-1) (-625) 13 :=
  adm_of (-1) (-625) {13} 13 7 6 3 (by decide +kernel) (by decide) (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide +kernel)
    (notE_of _ 91 (by norm_num) (by decide +kernel))

private theorem row_neg_675 : AdmissibleMultiplier (-1) (-675) 73 :=
  adm_of (-1) (-675) {73} 73 37 36 9 (by decide +kernel) (by decide) (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide +kernel)
    (notE_of _ 222 (by norm_num) (by decide +kernel))

private theorem row_neg_729 : AdmissibleMultiplier (-1) (-729) 13 :=
  adm_of (-1) (-729) {13} 13 7 6 1 (by decide +kernel) (by decide) (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide +kernel)
    (notE_of _ 98 (by norm_num) (by decide +kernel))

private theorem row_neg_841 : AdmissibleMultiplier (-1) (-841) 5 :=
  adm_of (-1) (-841) {5} 5 3 2 1 (by decide +kernel) (by decide) (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide +kernel)
    (notE_of _ 65 (by norm_num) (by decide +kernel))

private theorem row_neg_867 : AdmissibleMultiplier (-1) (-867) 73 :=
  adm_of (-1) (-867) {73} 73 37 36 9 (by decide +kernel) (by decide) (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide +kernel)
    (notE_of _ 252 (by norm_num) (by decide +kernel))

private theorem row_neg_961 : AdmissibleMultiplier (-1) (-961) 5 :=
  adm_of (-1) (-961) {5} 5 3 2 1 (by decide +kernel) (by decide) (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide +kernel)
    (notE_of _ 70 (by norm_num) (by decide +kernel))

private def Elist : List ℤ := [-1, -3, -9, -25, -27, -49, -75, -81, -121, -147, -169, -225, -243, -289, -361, -363, -441, -507, -529, -625, -675, -729, -841, -867, -961]

private theorem E_small (b : ℤ) (hE : InE b) (hb : |b| ≤ 1000) : b ∈ Elist := by
  obtain ⟨s, hs, h⟩ := hE
  obtain ⟨k, hk, hko⟩ : ∃ k : ℕ, (k : ℤ) ^ 2 = s ^ 2 ∧ Odd k :=
    ⟨s.natAbs, by rw [← Int.natAbs_sq]; simp, Int.natAbs_odd.2 hs⟩
  have hb' := abs_le.1 hb
  have hk31 : k ≤ 31 := by
    by_contra hlt
    have h32 : (32 : ℤ) ≤ k := by exact_mod_cast (by omega : 32 ≤ k)
    rcases h with h | h <;> rw [← hk] at h <;> nlinarith
  rcases h with h | h <;> rw [← hk] at h <;> subst h <;> interval_cases k <;>
    first | (exfalso; revert hko; decide) | (exfalso; norm_num at hb'; done) | (simp [Elist])

end P246a

open LarsenShiftedCarmichael P246a in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_prop_5_2_table :
    (∀ t ∈ multiplierTable, AdmissibleMultiplier t.1 t.2.1 t.2.2) ∧
    (∀ a b : ℤ, (a = 1 ∨ a = -1) → InE b → |b| ≤ 1000 → ∃ P : ℕ, (a, b, P) ∈ multiplierTable) := by
  refine ⟨?_, ?_⟩
  · simp only [multiplierTable, List.forall_mem_cons]
    exact ⟨row_pos_1, row_pos_3, row_pos_9, row_pos_25, row_pos_27, row_pos_49, row_pos_75, row_pos_81, row_pos_121, row_pos_147, row_pos_169, row_pos_225, row_pos_243, row_pos_289, row_pos_361, row_pos_363, row_pos_441, row_pos_507, row_pos_529, row_pos_625, row_pos_675, row_pos_729, row_pos_841, row_pos_867, row_pos_961, row_neg_1, row_neg_3, row_neg_9, row_neg_25, row_neg_27, row_neg_49, row_neg_75, row_neg_81, row_neg_121, row_neg_147, row_neg_169, row_neg_225, row_neg_243, row_neg_289, row_neg_361, row_neg_363, row_neg_441, row_neg_507, row_neg_529, row_neg_625, row_neg_675, row_neg_729, row_neg_841, row_neg_867, row_neg_961, fun x hx => by simp at hx⟩
  · intro a b ha hbE hb
    have hmem := E_small b hbE hb
    have key : ∀ b ∈ Elist, (∃ t ∈ multiplierTable, t.1 = 1 ∧ t.2.1 = b) ∧
        (∃ t ∈ multiplierTable, t.1 = -1 ∧ t.2.1 = b) := by decide
    rcases ha with rfl | rfl
    · obtain ⟨⟨x, y, z⟩, ht, h1, h2⟩ := (key b hmem).1
      simp only at h1 h2
      subst h1 h2
      exact ⟨z, ht⟩
    · obtain ⟨⟨x, y, z⟩, ht, h1, h2⟩ := (key b hmem).2
      simp only at h1 h2
      subst h1 h2
      exact ⟨z, ht⟩
