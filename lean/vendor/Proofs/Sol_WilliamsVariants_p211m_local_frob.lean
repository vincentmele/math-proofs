/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `WilliamsVariants.p211m_local_frob`, Prove2Me theorem 3d1953db-f950-5496-9240-1342839a03a0
  https://prove2.me/theorems/3d1953db-f950-5496-9240-1342839a03a0
Submission 1728ad35-f56e-4d48-b15f-115d0c1e968c by vincentmele,
  submitted 2026-12-24 19:29 UTC, accepted 2026-12-24 19:30 UTC.
Statement by vincentmele, published 2026-12-24 19:28 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-24 19:30 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_WilliamsVariants_p211m_local_frob`;
  5 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib

open Polynomial

namespace P211m

private lemma trace_pow {R K : Type*} [CommRing R] [CommRing K] (ι : R →+* K)
    (M : Matrix (Fin 2) (Fin 2) R) (l m : K)
    (hs : l + m = ι M.trace) (hp : l * m = ι M.det) :
    ∀ k : ℕ, ι (M ^ k).trace = l ^ k + m ^ k ∧ ι (M ^ (k + 1)).trace = l ^ (k + 1) + m ^ (k + 1) := by
  have hCH : M ^ 2 = M.trace • M - M.det • (1 : Matrix (Fin 2) (Fin 2) R) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;>
      ring
  intro k
  induction k with
  | zero => simp [Matrix.trace_fin_two, hs, one_add_one_eq_two] <;> exact map_ofNat ι 2
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have h2 : M ^ (k + 1 + 1) = M.trace • M ^ (k + 1) - M.det • M ^ k := by
      have : M ^ (k + 1 + 1) = M ^ k * M ^ 2 := by rw [← pow_add]
      rw [this, hCH, mul_sub, Matrix.mul_smul, Matrix.mul_smul, mul_one, ← pow_succ]
    rw [h2, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, map_sub, smul_eq_mul, smul_eq_mul,
      map_mul, map_mul, ih.1, ih.2, ← hs, ← hp]
    ring

private lemma frob_dichotomy {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [CharP K p] (l m s e : K)
    (hs : l + m = s) (he : l * m = e) (hsp : s ^ p = s) (hep : e ^ p = e) :
    (l ^ p = l ∧ m ^ p = m) ∨ (l ^ p = m ∧ m ^ p = l) := by
  have h0 : l ^ 2 - s * l + e = 0 := by rw [← hs, ← he]; ring
  have h1 : (l ^ 2 - s * l + e) ^ p = 0 := by rw [h0, zero_pow (Fact.out : p.Prime).ne_zero]
  have h2 : (l ^ p) ^ 2 - s * l ^ p + e = 0 := by
    have : (l ^ 2 - s * l + e) ^ p = (l ^ p) ^ 2 - s * l ^ p + e := by
      rw [add_pow_char, sub_pow_char, mul_pow, hsp, hep, ← pow_mul, ← pow_mul, mul_comm 2 p]
    rw [← this]; exact h1
  have h3 : (l ^ p - l) * (l ^ p - m) = 0 := by
    have : (l ^ p - l) * (l ^ p - m) = (l ^ p) ^ 2 - s * l ^ p + e := by rw [← hs, ← he]; ring
    rw [this]; exact h2
  have hmp : m ^ p = s - l ^ p := by
    rw [← hs, show l + m - l ^ p = (l + m) - l ^ p from rfl]
    have : (l + m) ^ p = l ^ p + m ^ p := add_pow_char l m p
    rw [hs, hsp] at this
    rw [← hs] at this
    linear_combination -this
  rcases mul_eq_zero.1 h3 with h | h
  · left
    have hl : l ^ p = l := sub_eq_zero.1 h
    refine ⟨hl, ?_⟩
    rw [hmp, hl, ← hs]; ring
  · right
    have hl : l ^ p = m := sub_eq_zero.1 h
    refine ⟨hl, ?_⟩
    rw [hmp, hl, ← hs]; ring

private lemma orbit {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [CharP K p] (l m s e : K)
    (hs : l + m = s) (he : l * m = e) (hsp : s ^ p = s) (hep : e ^ p = e) :
    ∀ j : ℕ, (l ^ (p ^ j) = l ∧ m ^ (p ^ j) = m) ∨ (l ^ (p ^ j) = m ∧ m ^ (p ^ j) = l) := by
  have D := frob_dichotomy l m s e hs he hsp hep
  intro j
  induction j with
  | zero => left; simp
  | succ j ih =>
    rw [pow_succ, pow_mul, pow_mul]
    rcases ih with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact D
    · rw [h1, h2]
      rcases D with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · right; exact ⟨h4, h3⟩
      · left; exact ⟨h4, h3⟩

private lemma pow_mod_eq {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] (x : K) (hx : x ^ (p ^ 2) = x)
    {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a % (p ^ 2 - 1) = b % (p ^ 2 - 1)) :
    x ^ a = x ^ b := by
  by_cases h0 : x = 0
  · subst h0; rw [zero_pow (by omega), zero_pow (by omega)]
  · have hp := (Fact.out : p.Prime)
    have hpos : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ hp.pos
    have h1 : x ^ (p ^ 2 - 1) = 1 := by
      have : x * x ^ (p ^ 2 - 1) = x * 1 := by
        rw [← pow_succ', Nat.sub_add_cancel hpos, hx, mul_one]
      exact mul_left_cancel₀ h0 this
    have key : ∀ c : ℕ, x ^ c = x ^ (c % (p ^ 2 - 1)) := by
      intro c
      conv_lhs => rw [← Nat.div_add_mod c (p ^ 2 - 1), pow_add, pow_mul, h1, one_pow, one_mul]
    rw [key a, key b, hab]

private lemma sq_fix {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [CharP K p] (l m s e : K)
    (hs : l + m = s) (he : l * m = e) (hsp : s ^ p = s) (hep : e ^ p = e) :
    l ^ (p ^ 2) = l := by
  have D := frob_dichotomy l m s e hs he hsp hep
  rw [pow_two, pow_mul]
  rcases D with ⟨h1, _⟩ | ⟨h1, h2⟩
  · rw [h1, h1]
  · rw [h1, h2]

end P211m

theorem _root_.P2MRelease.sol_WilliamsVariants_p211m_local_frob (p n : ℕ) [Fact p.Prime] (hn : 1 ≤ n)
    (h : ∃ i : ℕ, n % (p ^ 2 - 1) = p ^ i % (p ^ 2 - 1))
    (M : Matrix (Fin 2) (Fin 2) (ZMod p)) : (M ^ n).charpoly = M.charpoly := by
  obtain ⟨i, hi⟩ := h
  have hp := (Fact.out : p.Prime)
  let K := AlgebraicClosure (ZMod p)
  let ι : ZMod p →+* K := algebraMap (ZMod p) K
  haveI : CharP K p := charP_of_injective_algebraMap ι.injective p
  have hι : Function.Injective ι := ι.injective
  have hroot : ∃ l : K, l ^ 2 - ι M.trace * l + ι M.det = 0 := by
    obtain ⟨l, hl⟩ := IsAlgClosed.exists_root
      (C (1 : K) * X ^ 2 + C (-(ι M.trace)) * X + C (ι M.det)) (by
        rw [degree_quadratic (one_ne_zero)]; norm_num)
    refine ⟨l, ?_⟩
    have := hl
    simp only [IsRoot.def, eval_add, eval_mul, eval_C, eval_pow, eval_X] at this
    linear_combination this
  obtain ⟨l, hl⟩ := hroot
  set m : K := ι M.trace - l with hm
  have hs : l + m = ι M.trace := by rw [hm]; ring
  have hpr : l * m = ι M.det := by rw [hm]; linear_combination -hl
  have hsp : (ι M.trace) ^ p = ι M.trace := by rw [← map_pow, ZMod.pow_card]
  have hep : (ι M.det) ^ p = ι M.det := by rw [← map_pow, ZMod.pow_card]
  have orb := P211m.orbit l m _ _ hs hpr hsp hep
  have hl2 : l ^ (p ^ 2) = l := P211m.sq_fix l m _ _ hs hpr hsp hep
  have hm2 : m ^ (p ^ 2) = m :=
    P211m.sq_fix m l _ _ (by rw [add_comm]; exact hs) (by rw [mul_comm]; exact hpr) hsp hep
  have hpi : 1 ≤ p ^ i := Nat.one_le_pow _ _ hp.pos
  have hn1 : l ^ n = l ^ (p ^ i) := P211m.pow_mod_eq l hl2 hn hpi hi
  have hn2 : m ^ n = m ^ (p ^ i) := P211m.pow_mod_eq m hm2 hn hpi hi
  have htr : l ^ n + m ^ n = l + m ∧ l ^ n * m ^ n = l * m := by
    rw [hn1, hn2]
    rcases orb i with ⟨a, b⟩ | ⟨a, b⟩
    · rw [a, b]; exact ⟨rfl, rfl⟩
    · rw [a, b]; exact ⟨add_comm _ _, mul_comm _ _⟩
  have h1 : ι (M ^ n).trace = ι M.trace := by
    rw [(P211m.trace_pow ι M l m hs hpr n).1, htr.1, hs]
  have h2 : ι (M ^ n).det = ι M.det := by
    rw [Matrix.det_pow, map_pow, ← hpr, mul_pow, htr.2]
  rw [Matrix.charpoly_fin_two, Matrix.charpoly_fin_two, hι h1, hι h2]
