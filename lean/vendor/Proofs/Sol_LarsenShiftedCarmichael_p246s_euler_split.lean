/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246s_euler_split`, Prove2Me theorem 1418f906-bec2-578b-a8fe-307b7711d2c4
  https://prove2.me/theorems/1418f906-bec2-578b-a8fe-307b7711d2c4
Submission 240f5f24-053a-4140-af4a-120af6a7d3f8 by vincentmele,
  submitted 2026-12-29 23:27 UTC, accepted 2026-12-29 23:28 UTC.
Statement by vincentmele, published 2026-12-29 23:14 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-29 23:28 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246s_euler_split`;
  8 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Theorems.Thm_LarsenShiftedCarmichael_p246s_split_recip

open LarsenShiftedCarmichael

namespace S6Eu

/-- The weight `𝔖(s)/s`. -/
private noncomputable def fS (s : ℕ) : ℝ := (∏ p ∈ s.primeFactors.filter (fun p => 2 < p), (1 - 2 / (p : ℝ))⁻¹) / s

private lemma fS_one : fS 1 = 1 := by simp [fS]

private lemma fS_mul {m n : ℕ} (hmn : Nat.Coprime m n) : fS (m * n) = fS m * fS n := by
  unfold fS
  rw [Nat.Coprime.primeFactors_mul hmn, Finset.filter_union,
    Finset.prod_union (Finset.disjoint_filter_filter (Nat.Coprime.disjoint_primeFactors hmn))]
  push_cast
  rw [div_mul_div_comm]

private lemma fS_pow (p : ℕ) (hp : p.Prime) (n : ℕ) :
    fS (p ^ (n + 1)) = ((if 2 < p then (1 - 2 / (p : ℝ))⁻¹ else 1) / p) * (1 / (p : ℝ)) ^ n := by
  unfold fS
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [Nat.primeFactors_prime_pow (Nat.succ_ne_zero n) hp, Finset.filter_singleton]
  split_ifs with h
  · rw [Finset.prod_singleton]; push_cast; rw [one_div_pow, pow_succ]; field_simp
  · rw [Finset.prod_empty]; push_cast; rw [one_div_pow, pow_succ]; field_simp

private lemma fS_summable (p : ℕ) (hp : p.Prime) : Summable (fun n : ℕ => fS (p ^ n)) := by
  rw [← summable_nat_add_iff 1]
  have h1 : (1 / (p : ℝ)) < 1 := by
    rw [div_lt_one (by exact_mod_cast hp.pos)]; exact_mod_cast hp.one_lt
  have h0 : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
  have := (summable_geometric_of_lt_one h0 h1).mul_left
    ((if 2 < p then (1 - 2 / (p : ℝ))⁻¹ else 1) / p)
  refine this.congr (fun n => ?_)
  rw [fS_pow p hp n]

private lemma fS_nonneg (s : ℕ) : 0 ≤ fS s := by
  unfold fS
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply Finset.prod_nonneg
  intro p hp
  have h2 : 2 < p := (Finset.mem_filter.mp hp).2
  have : (3 : ℝ) ≤ p := by exact_mod_cast h2
  have : 0 < 1 - 2 / (p : ℝ) := by
    rw [sub_pos, div_lt_one (by linarith)]; linarith
  positivity

private lemma fS_tsum (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) :
    ∑' n : ℕ, fS (p ^ n) = 1 + ((1 - 2 / (p : ℝ))⁻¹ / p) * (1 - 1 / (p : ℝ))⁻¹ := by
  rw [(fS_summable p hp).tsum_eq_zero_add, pow_zero, fS_one]
  have h1 : (1 / (p : ℝ)) < 1 := by
    rw [div_lt_one (by exact_mod_cast hp.pos)]; exact_mod_cast hp.one_lt
  have h0 : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
  have : ∀ n : ℕ, fS (p ^ (n + 1)) = ((1 - 2 / (p : ℝ))⁻¹ / p) * (1 / (p : ℝ)) ^ n := by
    intro n; rw [fS_pow p hp n, if_pos (by omega)]
  simp_rw [this]
  rw [tsum_mul_left, tsum_geometric_of_lt_one h0 h1]

private lemma local_le (p : ℕ) (hp3 : 3 ≤ p) :
    ((1 - 2 / (p : ℝ))⁻¹ / p) * (1 - 1 / (p : ℝ))⁻¹ ≤ 1 / (p : ℝ) + 12 * ((p : ℝ) ^ 2)⁻¹ := by
  have hq : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hq0 : (0 : ℝ) < p := by linarith
  have e : ((1 - 2 / (p : ℝ))⁻¹ / p) * (1 - 1 / (p : ℝ))⁻¹ = (p : ℝ) / (((p : ℝ) - 2) * ((p : ℝ) - 1)) := by
    have h2 : (p : ℝ) - 2 ≠ 0 := by linarith
    have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp
  rw [e, div_le_iff₀ (by nlinarith)]
  have : (1 / (p : ℝ) + 12 * ((p : ℝ) ^ 2)⁻¹) = ((p : ℝ) + 12) / (p : ℝ) ^ 2 := by
    field_simp
  rw [this, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith

end S6Eu

open S6Eu in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246s_euler_split (v : ℤ) (hv : Squarefree v) (hv1 : v ≠ 1) (W : ℕ) (hW : 0 < W)
    (hWv : 8 * v ∣ (W : ℤ)) :
    ∃ E : ℝ, ∀ T : ℕ, 3 ≤ T →
      ∑ s ∈ (Finset.Icc 1 T).filter (fun s => ∀ q ∈ s.primeFactors, ¬ q ∣ W ∧ jacobiSym v q = 1),
        (∏ p ∈ s.primeFactors.filter (fun p => 2 < p), (1 - 2 / (p : ℝ))⁻¹) / s ≤
        E * Real.sqrt (Real.log T) := by
  classical
  have hW2 : 2 ∣ W := by
    have h : (2 : ℤ) ∣ (W : ℤ) := (Dvd.intro (4 * v) (by ring)).trans hWv
    exact_mod_cast h
  obtain ⟨E₀, hE₀⟩ := p246s_split_recip v hv hv1 W hW hWv
  refine ⟨Real.exp (E₀ + 24), ?_⟩
  intro T hT
  set Q := (Finset.range (T + 1)).filter (fun p => p.Prime ∧ ¬ p ∣ W ∧ jacobiSym v p = 1) with hQ
  have hQp : ∀ p ∈ Q, p.Prime ∧ 3 ≤ p := by
    intro p hp
    obtain ⟨-, hpp, hpW, -⟩ := Finset.mem_filter.mp hp
    refine ⟨hpp, ?_⟩
    have : p ≠ 2 := by rintro rfl; exact hpW hW2
    have := hpp.two_le; omega
  -- the Euler product over Q
  obtain ⟨-, hHas⟩ := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
    (f := fS) fS_one (fun hmn => fS_mul hmn)
    (fun hp => (fS_summable _ hp).norm) Q
  set S₀ := (Finset.Icc 1 T).filter (fun s => ∀ q ∈ s.primeFactors, ¬ q ∣ W ∧ jacobiSym v q = 1)
    with hS₀
  have hmem : ∀ s ∈ S₀, s ∈ Nat.factoredNumbers Q := by
    intro s hs
    obtain ⟨hs1, hsU⟩ := Finset.mem_filter.mp hs
    obtain ⟨hs1, hsT⟩ := Finset.mem_Icc.mp hs1
    rw [Nat.mem_factoredNumbers']
    intro p hp hps
    have hpf : p ∈ s.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hps, by omega⟩
    obtain ⟨hpW, hpJ⟩ := hsU p hpf
    simp only [hQ, Finset.mem_filter, Finset.mem_range]
    exact ⟨by have := Nat.le_of_dvd (by omega) hps; omega, hp, hpW, hpJ⟩
  have hle1 : ∑ s ∈ S₀, fS s ≤ ∏ p ∈ Q with p.Prime, ∑' n : ℕ, fS (p ^ n) := by
    rw [← Finset.sum_subtype_of_mem fS hmem]
    exact sum_le_hasSum _ (fun i _ => fS_nonneg _) hHas
  have hQfilt : Q.filter Nat.Prime = Q := Finset.filter_true_of_mem (fun p hp => (hQp p hp).1)
  have hle2 : ∏ p ∈ Q with p.Prime, ∑' n : ℕ, fS (p ^ n) ≤
      Real.exp (∑ p ∈ Q, (1 / (p : ℝ) + 12 * ((p : ℝ) ^ 2)⁻¹)) := by
    rw [hQfilt, Real.exp_sum]
    apply Finset.prod_le_prod
    · intro p hp
      rw [fS_tsum p (hQp p hp).1 (hQp p hp).2]
      have := fS_nonneg p
      have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (hQp p hp).2
      have : 0 < 1 - 2 / (p : ℝ) := by rw [sub_pos, div_lt_one (by linarith)]; linarith
      have : 0 < 1 - 1 / (p : ℝ) := by rw [sub_pos, div_lt_one (by linarith)]; linarith
      positivity
    · intro p hp
      rw [fS_tsum p (hQp p hp).1 (hQp p hp).2]
      calc 1 + ((1 - 2 / (p : ℝ))⁻¹ / p) * (1 - 1 / (p : ℝ))⁻¹
          ≤ 1 + (1 / (p : ℝ) + 12 * ((p : ℝ) ^ 2)⁻¹) := by
            have := local_le p (hQp p hp).2; linarith
        _ ≤ Real.exp (1 / (p : ℝ) + 12 * ((p : ℝ) ^ 2)⁻¹) := by
            have := Real.add_one_le_exp (1 / (p : ℝ) + 12 * ((p : ℝ) ^ 2)⁻¹); linarith
  have hsq : ∑ p ∈ Q, ((p : ℝ) ^ 2)⁻¹ ≤ 2 := by
    have hsub : Q ⊆ Finset.Ioo 0 (T + 1) := by
      intro p hp
      have := (hQp p hp).1.pos
      have := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
      exact Finset.mem_Ioo.mpr ⟨by omega, by omega⟩
    calc ∑ p ∈ Q, ((p : ℝ) ^ 2)⁻¹ ≤ ∑ i ∈ Finset.Ioo 0 (T + 1), ((i : ℝ) ^ 2)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)
      _ ≤ 2 / ((0 : ℕ) + 1 : ℝ) := sum_Ioo_inv_sq_le 0 (T + 1)
      _ = 2 := by norm_num
  have hrec := hE₀ T hT
  have hT3 : (3 : ℝ) ≤ T := by exact_mod_cast hT
  have hlT : 0 < Real.log T := Real.log_pos (by linarith)
  have hsum : ∑ p ∈ Q, (1 / (p : ℝ) + 12 * ((p : ℝ) ^ 2)⁻¹) ≤ Real.log (Real.log T) / 2 + (E₀ + 24) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have : ∑ p ∈ Q, (1 : ℝ) / p ≤ Real.log (Real.log T) / 2 + E₀ := hrec
    linarith
  have hsqrt : Real.sqrt (Real.log T) = Real.exp (Real.log (Real.log T) / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hlT]; ring_nf
  calc ∑ s ∈ S₀, (∏ p ∈ s.primeFactors.filter (fun p => 2 < p), (1 - 2 / (p : ℝ))⁻¹) / s
      = ∑ s ∈ S₀, fS s := rfl
    _ ≤ _ := hle1
    _ ≤ _ := hle2
    _ ≤ Real.exp (Real.log (Real.log T) / 2 + (E₀ + 24)) := Real.exp_le_exp.mpr hsum
    _ = Real.exp (E₀ + 24) * Real.sqrt (Real.log T) := by rw [hsqrt, ← Real.exp_add]; ring_nf
