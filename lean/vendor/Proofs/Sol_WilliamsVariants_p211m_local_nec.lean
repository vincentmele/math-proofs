/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `WilliamsVariants.p211m_local_nec`, Prove2Me theorem 8bf61db8-70c4-5e1d-8137-e015292efa7d
  https://prove2.me/theorems/8bf61db8-70c4-5e1d-8137-e015292efa7d
Submission 70001f8e-7acf-4552-b4c7-db89c917c80c by vincentmele,
  submitted 2026-12-24 19:30 UTC, accepted 2026-12-24 19:31 UTC.
Statement by vincentmele, published 2026-12-24 19:28 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-24 19:31 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_WilliamsVariants_p211m_local_nec`;
  2 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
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

end P211m

theorem _root_.P2MRelease.sol_WilliamsVariants_p211m_local_nec (p n : ℕ) [Fact p.Prime] (hn : 1 ≤ n)
    (h : ∀ M : Matrix (Fin 2) (Fin 2) (ZMod p), (M ^ n).trace = M.trace) :
    ∃ i : ℕ, n % (p ^ 2 - 1) = p ^ i % (p ^ 2 - 1) := by
  have hp := (Fact.out : p.Prime)
  have hdiag : ∀ a : ZMod p, a ^ n = a := by
    intro a
    have := h (Matrix.diagonal ![a, 0])
    simpa [Matrix.diagonal_pow, Matrix.trace_diagonal, Fin.sum_univ_two,
      zero_pow (by omega : n ≠ 0)] using this
  let F := GaloisField p 2
  haveI : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = p ^ 2 := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p 2 (by norm_num)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hord : orderOf g = p ^ 2 - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units, GaloisField.card p 2 (by norm_num)]
  let γ : F := g
  have hγpow : γ ^ (p ^ 2) = γ := by rw [← hcard]; exact FiniteField.pow_card γ
  have hγ0 : γ ≠ 0 := g.ne_zero
  have hp2 : p ^ 2 ≥ 2 * p := by nlinarith [hp.two_le]
  -- Frobenius does not fix the generator
  have hne : γ ^ p ≠ γ := by
    intro hfix
    have h1 : γ ^ (p - 1) = 1 := by
      have : γ * γ ^ (p - 1) = γ * 1 := by
        rw [← pow_succ', Nat.sub_add_cancel hp.one_le, hfix, mul_one]
      exact mul_left_cancel₀ hγ0 this
    have h2 : g ^ (p - 1) = 1 := Units.ext (by simpa using h1)
    have h3 := orderOf_dvd_of_pow_eq_one h2
    rw [hord] at h3
    have h4 := Nat.le_of_dvd (by have := hp.two_le; omega) h3
    have h5 := hp.two_le
    generalize p ^ 2 = q at *
    omega
  let ι : ZMod p →+* F := algebraMap (ZMod p) F
  have hint : IsIntegral (ZMod p) γ := Algebra.IsIntegral.isIntegral γ
  have hmon := minpoly.monic hint
  have hdeg_le : (minpoly (ZMod p) γ).natDegree ≤ 2 := by
    have := minpoly.natDegree_le (A := ZMod p) γ
    rwa [GaloisField.finrank p (by norm_num)] at this
  have hdeg_pos := minpoly.natDegree_pos hint
  have hdeg2 : (minpoly (ZMod p) γ).natDegree = 2 := by
    by_contra hcon
    have h1 : (minpoly (ZMod p) γ).natDegree = 1 := by omega
    have h2 := hmon.eq_X_add_C h1
    have h3 := minpoly.aeval (ZMod p) γ
    rw [h2] at h3
    simp only [map_add, aeval_X, aeval_C] at h3
    have h4 : γ = ι (-(minpoly (ZMod p) γ).coeff 0) := by
      rw [map_neg]; exact eq_neg_of_add_eq_zero_left h3
    apply hne
    conv_lhs => rw [h4]
    rw [← map_pow, ZMod.pow_card]
    exact h4.symm
  have hE : γ ^ 2 - ι (-(minpoly (ZMod p) γ).coeff 1) * γ + ι ((minpoly (ZMod p) γ).coeff 0) = 0 := by
    have h3 := minpoly.aeval (ZMod p) γ
    rw [Polynomial.aeval_eq_sum_range, hdeg2] at h3
    have hc2 : (minpoly (ZMod p) γ).coeff 2 = 1 := by
      have := hmon.coeff_natDegree; rwa [hdeg2] at this
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, hc2, Algebra.smul_def] at h3
    simp only [map_neg, map_one, one_mul, pow_zero, pow_one] at h3 ⊢
    linear_combination h3
  set t : ZMod p := -(minpoly (ZMod p) γ).coeff 1 with ht
  set d : ZMod p := (minpoly (ZMod p) γ).coeff 0 with hd
  set m : F := ι t - γ with hm
  have hs : γ + m = ι !![0, -d; 1, t].trace := by
    simp [Matrix.trace_fin_two, hm]
  have hpr : γ * m = ι !![0, -d; 1, t].det := by
    simp [Matrix.det_fin_two_of, hm]
    linear_combination -hE
  have hsp : (ι t) ^ p = ι t := by rw [← map_pow, ZMod.pow_card]
  have hdp : (ι d) ^ p = ι d := by rw [← map_pow, ZMod.pow_card]
  have hs' : γ + m = ι t := by rw [hm]; ring
  have hpr' : γ * m = ι d := by rw [hm]; linear_combination -hE
  have hD := P211m.frob_dichotomy γ m _ _ hs' hpr' hsp hdp
  have hmγ : m = γ ^ p := by
    rcases hD with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact absurd h1 hne
    · exact h1.symm
  have htr := (P211m.trace_pow ι !![0, -d; 1, t] γ m hs hpr n).1
  have hCt := h !![0, -d; 1, t]
  rw [hCt] at htr
  have hsum : γ ^ n + m ^ n = ι t := by
    rw [← htr]; simp [Matrix.trace_fin_two]
  have hprod : γ ^ n * m ^ n = ι d := by
    rw [← mul_pow, hpr', ← map_pow, hdiag]
  have hz : (γ ^ n - γ) * (γ ^ n - m) = 0 := by
    linear_combination (γ ^ n) * hsum - (γ ^ n) * hs' - hprod + hpr'
  have hgn : ∀ k : ℕ, γ ^ n = γ ^ k → n % (p ^ 2 - 1) = k % (p ^ 2 - 1) := by
    intro k hk
    have : g ^ n = g ^ k := Units.ext (by simpa using hk)
    have := (pow_eq_pow_iff_modEq).1 this
    rwa [hord] at this
  rcases mul_eq_zero.1 hz with h1 | h1
  · refine ⟨0, ?_⟩
    simpa using hgn 1 (by simpa using sub_eq_zero.1 h1)
  · refine ⟨1, ?_⟩
    have : γ ^ n = γ ^ p := by rw [← hmγ]; exact sub_eq_zero.1 h1
    simpa using hgn p this
