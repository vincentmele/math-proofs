/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `GP2aLowerHalf.divisors_of_modulus`, Prove2Me theorem e9392eba-5986-5b3e-a41f-9cef87a31301
  https://prove2.me/theorems/e9392eba-5986-5b3e-a41f-9cef87a31301
Submission 62ff9226-58ed-440a-a926-d349df945248 by vincentmele,
  submitted 2026-12-27 01:48 UTC, accepted 2026-12-27 01:50 UTC.
Statement by vincentmele, published 2026-12-26 21:21 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 01:50 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_GP2aLowerHalf_divisors_of_modulus`;
  8 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib

namespace GP2aLowerHalf

/-- A multiplicative arithmetic function `n ↦ n ^ (-σ)`. -/
private theorem p244b_exists_F (σ : ℝ) :
    ∃ f : ArithmeticFunction ℝ, f.IsMultiplicative ∧
      ∀ n : ℕ, 0 < n → f n = (n : ℝ) ^ (-σ) := by
  let g : ZeroHom ℕ ℝ := ⟨fun n => if n = 0 then 0 else (n : ℝ) ^ (-σ), by simp⟩
  refine ⟨(g : ArithmeticFunction ℝ), ?_, ?_⟩
  · refine ArithmeticFunction.IsMultiplicative.iff_ne_zero.2 ⟨?_, ?_⟩
    · show (if (1 : ℕ) = 0 then 0 else ((1 : ℕ) : ℝ) ^ (-σ)) = 1
      simp
    · intro m n hm hn _
      have hmn : m * n ≠ 0 := Nat.mul_ne_zero hm hn
      show (if m * n = 0 then 0 else ((m * n : ℕ) : ℝ) ^ (-σ)) =
        (if m = 0 then 0 else (m : ℝ) ^ (-σ)) * (if n = 0 then 0 else (n : ℝ) ^ (-σ))
      simp only [hm, hn, hmn, if_false, Nat.cast_mul]
      exact Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)
  · intro n hn
    show (if n = 0 then 0 else (n : ℝ) ^ (-σ)) = (n : ℝ) ^ (-σ)
    simp [hn.ne']

private theorem p244b_count_le (Y σ : ℝ) (hY : 1 ≤ Y) (hσ : 0 ≤ σ) (L : ℕ) (hL : L ≠ 0) :
    ((L.divisors.filter fun d : ℕ => (d : ℝ) ≤ Y).card : ℝ) ≤
      Y ^ σ * ∑ d ∈ L.divisors, (d : ℝ) ^ (-σ) := by
  have hpos : ∀ d ∈ L.divisors, (0 : ℝ) < d := fun d hd => by
    exact_mod_cast Nat.pos_of_mem_divisors hd
  calc ((L.divisors.filter fun d : ℕ => (d : ℝ) ≤ Y).card : ℝ)
      = ∑ d ∈ L.divisors.filter (fun d : ℕ => (d : ℝ) ≤ Y), (1 : ℝ) := by simp
    _ ≤ ∑ d ∈ L.divisors.filter (fun d : ℕ => (d : ℝ) ≤ Y), (Y / (d : ℝ)) ^ σ := by
        refine Finset.sum_le_sum fun d hd => ?_
        rw [Finset.mem_filter] at hd
        have := hpos d hd.1
        exact Real.one_le_rpow ((one_le_div this).2 hd.2) hσ
    _ ≤ ∑ d ∈ L.divisors, (Y / (d : ℝ)) ^ σ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun d hd _ => ?_
        have := hpos d hd
        positivity
    _ = Y ^ σ * ∑ d ∈ L.divisors, (d : ℝ) ^ (-σ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d hd => ?_
        have := hpos d hd
        rw [Real.div_rpow (by linarith) this.le, Real.rpow_neg this.le, div_eq_mul_inv]

private theorem p244b_sum_divisors_le (σ : ℝ) (hσ : 0 < σ) (L : ℕ) (hL : L ≠ 0) :
    ∑ d ∈ L.divisors, (d : ℝ) ^ (-σ) ≤ ∏ p ∈ L.primeFactors, (1 - (p : ℝ) ^ (-σ))⁻¹ := by
  obtain ⟨f, hf, hfv⟩ := p244b_exists_F σ
  have h1 : ∑ d ∈ L.divisors, (d : ℝ) ^ (-σ) =
      (f * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) L := by
    rw [ArithmeticFunction.coe_mul_zeta_apply]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [hfv d (Nat.pos_of_mem_divisors hd)]
  have hm : (f * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)).IsMultiplicative :=
    hf.mul ArithmeticFunction.isMultiplicative_zeta.natCast
  rw [h1, hm.multiplicative_factorization _ hL]
  unfold Finsupp.prod
  rw [Nat.support_factorization]
  have key : ∀ p ∈ L.primeFactors,
      0 ≤ (f * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) (p ^ L.factorization p) ∧
      (f * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) (p ^ L.factorization p) ≤
        (1 - (p : ℝ) ^ (-σ))⁻¹ := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have ht0 : 0 ≤ (p : ℝ) ^ (-σ) := by positivity
    have ht1 : (p : ℝ) ^ (-σ) < 1 := by
      rw [Real.rpow_neg hp0.le]
      have : (1 : ℝ) < (p : ℝ) ^ σ := Real.one_lt_rpow (by exact_mod_cast hpp.one_lt) hσ
      exact inv_lt_one_of_one_lt₀ this
    rw [ArithmeticFunction.coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hpp]
    have e : ∑ i ∈ Finset.range (L.factorization p + 1), f (p ^ i) =
        ∑ i ∈ Finset.range (L.factorization p + 1), ((p : ℝ) ^ (-σ)) ^ i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hfv _ (pow_pos hpp.pos i)]
      push_cast
      exact (Real.rpow_pow_comm hp0.le _ _).symm
    rw [e]
    refine ⟨Finset.sum_nonneg fun i _ => pow_nonneg ht0 i, ?_⟩
    have := geom_sum_Ico_le_of_lt_one (m := 0) (n := L.factorization p + 1) ht0 ht1
    rw [← Finset.range_eq_Ico] at this
    simpa using this
  exact Finset.prod_le_prod (fun p hp => (key p hp).1) (fun p hp => (key p hp).2)

private theorem p244b_inv_one_sub_le (t t₀ : ℝ) (ht : 0 ≤ t) (ht0 : t ≤ t₀) (h0 : t₀ < 1) :
    (1 - t)⁻¹ ≤ Real.exp ((1 - t₀)⁻¹ * t) := by
  have h1 : 0 < 1 - t := by linarith
  have h2 : 0 < 1 - t₀ := by linarith
  have e : (1 - t)⁻¹ = 1 + t * (1 - t)⁻¹ := by field_simp <;> ring
  calc (1 - t)⁻¹ = 1 + t * (1 - t)⁻¹ := e
    _ ≤ 1 + t * (1 - t₀)⁻¹ := by
        have := mul_le_mul_of_nonneg_left (inv_anti₀ h2 (by linarith : 1 - t₀ ≤ 1 - t)) ht
        linarith
    _ = (1 - t₀)⁻¹ * t + 1 := by ring
    _ ≤ Real.exp ((1 - t₀)⁻¹ * t) := Real.add_one_le_exp _

private theorem p244b_euler_le (σ : ℝ) (hσ : 0 < σ) (L : ℕ) (hL : L ≠ 0) :
    ∑ d ∈ L.divisors, (d : ℝ) ^ (-σ) ≤
      Real.exp ((1 - (2 : ℝ) ^ (-σ))⁻¹ * ∑ p ∈ L.primeFactors, (p : ℝ) ^ (-σ)) := by
  refine (p244b_sum_divisors_le σ hσ L hL).trans ?_
  rw [Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_le_prod (fun p hp => ?_) (fun p hp => ?_)
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have ht1 : (p : ℝ) ^ (-σ) < 1 := by
      rw [Real.rpow_neg hp0.le]
      have : (1 : ℝ) < (p : ℝ) ^ σ := Real.one_lt_rpow (by exact_mod_cast hpp.one_lt) hσ
      exact inv_lt_one_of_one_lt₀ this
    exact inv_nonneg.2 (by linarith)
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    have h20 : (2 : ℝ) ^ (-σ) < 1 := by
      rw [Real.rpow_neg (by norm_num)]
      have : (1 : ℝ) < (2 : ℝ) ^ σ := Real.one_lt_rpow (by norm_num) hσ
      exact inv_lt_one_of_one_lt₀ this
    exact p244b_inv_one_sub_le _ _ (by positivity)
      (Real.rpow_le_rpow_of_nonpos (by norm_num) h2 (by linarith)) h20

private theorem p244b_sum_Icc_le (q : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (q - 1) ≤ (N : ℝ) ^ q / q := by
  induction N with
  | zero => simp [Real.zero_rpow hq0.ne']
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hb := rpow_one_add_le_one_add_mul_self (s := -1 / ((N : ℝ) + 1))
      (by rw [neg_div, neg_le_neg_iff, div_le_one hN1]; linarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)]) hq0.le hq1
    have e1 : 1 + -1 / ((N : ℝ) + 1) = (N : ℝ) / ((N : ℝ) + 1) := by field_simp; ring
    rw [e1, Real.div_rpow (Nat.cast_nonneg N) hN1.le] at hb
    have hpos : 0 < ((N : ℝ) + 1) ^ q := Real.rpow_pos_of_pos hN1 q
    rw [div_le_iff₀ hpos] at hb
    have e2 : ((N : ℝ) + 1) ^ (q - 1) = ((N : ℝ) + 1) ^ q / ((N : ℝ) + 1) :=
      Real.rpow_sub_one hN1.ne' q
    have h3 : (N : ℝ) ^ q + q * ((N : ℝ) + 1) ^ (q - 1) ≤ ((N : ℝ) + 1) ^ q := by
      rw [e2]
      have : ((N : ℝ) + 1) ^ q * (1 + q * (-1 / ((N : ℝ) + 1))) =
          ((N : ℝ) + 1) ^ q - q * (((N : ℝ) + 1) ^ q / ((N : ℝ) + 1)) := by ring
      linarith
    push_cast
    calc ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (q - 1) + ((N : ℝ) + 1) ^ (q - 1)
        ≤ (N : ℝ) ^ q / q + ((N : ℝ) + 1) ^ (q - 1) := by linarith
      _ = ((N : ℝ) ^ q + q * ((N : ℝ) + 1) ^ (q - 1)) / q := by field_simp
      _ ≤ ((N : ℝ) + 1) ^ q / q := div_le_div_of_nonneg_right h3 hq0.le

private theorem p244b_prime_sum_le (σ : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (L : ℕ) (hL : L ≠ 0) (z : ℝ)
    (hz : 1 < z) :
    ∑ p ∈ L.primeFactors, (p : ℝ) ^ (-σ) ≤
      z ^ (1 - σ) / (1 - σ) + Real.log L / Real.log z * z ^ (-σ) := by
  have hz0 : 0 < z := by linarith
  have hlz : 0 < Real.log z := Real.log_pos hz
  rw [← Finset.sum_filter_add_sum_filter_not L.primeFactors (fun p : ℕ => (p : ℝ) ≤ z)]
  apply add_le_add
  · -- small primes
    have hq0 : 0 < 1 - σ := by linarith
    calc ∑ p ∈ L.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ z), (p : ℝ) ^ (-σ)
        ≤ ∑ n ∈ Finset.Icc 1 ⌊z⌋₊, (n : ℝ) ^ ((1 - σ) - 1) := by
          have e : (1 - σ) - 1 = -σ := by ring
          rw [e]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun n _ _ => by positivity)
          intro p hp
          rw [Finset.mem_filter] at hp
          rw [Finset.mem_Icc]
          exact ⟨(Nat.prime_of_mem_primeFactors hp.1).one_lt.le, Nat.le_floor hp.2⟩
      _ ≤ (⌊z⌋₊ : ℝ) ^ (1 - σ) / (1 - σ) := p244b_sum_Icc_le _ hq0 (by linarith) _
      _ ≤ z ^ (1 - σ) / (1 - σ) := by
          gcongr
          exact Nat.floor_le hz0.le
  · -- large primes
    set S := L.primeFactors.filter (fun p : ℕ => ¬ (p : ℝ) ≤ z) with hS
    have hcard : (S.card : ℝ) ≤ Real.log L / Real.log z := by
      rw [le_div_iff₀ hlz]
      have h1 : z ^ S.card ≤ (L : ℝ) := by
        calc z ^ S.card = ∏ p ∈ S, z := by simp
          _ ≤ ∏ p ∈ S, (p : ℝ) := by
              refine Finset.prod_le_prod (fun p _ => hz0.le) (fun p hp => ?_)
              rw [hS, Finset.mem_filter] at hp
              exact (not_le.1 hp.2).le
          _ = ((∏ p ∈ S, p : ℕ) : ℝ) := by push_cast; rfl
          _ ≤ (L : ℝ) := by
              have hd : (∏ p ∈ S, p) ∣ L :=
                (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)).trans
                  (Nat.prod_primeFactors_dvd L)
              exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hL) hd
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_pow] at h2
      exact h2
    calc ∑ p ∈ S, (p : ℝ) ^ (-σ) ≤ S.card • z ^ (-σ) := by
          refine Finset.sum_le_card_nsmul _ _ _ fun p hp => ?_
          rw [hS, Finset.mem_filter] at hp
          exact Real.rpow_le_rpow_of_nonpos hz0 (not_le.1 hp.2).le (by linarith)
      _ = (S.card : ℝ) * z ^ (-σ) := by rw [nsmul_eq_mul]
      _ ≤ Real.log L / Real.log z * z ^ (-σ) := by
          gcongr

private theorem p244b_main (A C ε : ℝ) (hA : 1 < A) (hC : 1 ≤ C) (hε : 0 < ε) :
    ∃ Y₁ : ℝ, ∀ Y : ℝ, Y₁ ≤ Y → ∀ L : ℕ, 1 ≤ L → Real.log (L : ℝ) ≤ C * Real.log Y ^ A →
      ((L.divisors.filter fun d : ℕ => (d : ℝ) ≤ Y).card : ℝ) ≤ Y ^ (1 - 1 / A + ε) := by
  have hA0 : 0 < A := by linarith
  set e : ℝ := min ε (1 / (2 * A)) with he
  have he0 : 0 < e := lt_min hε (by positivity)
  have heε : e ≤ ε := min_le_left _ _
  have heA : e ≤ 1 / (2 * A) := min_le_right _ _
  have hAe : A * e ≤ 1 / 2 := by
    calc A * e ≤ A * (1 / (2 * A)) := by gcongr
      _ = 1 / 2 := by field_simp
  set σ : ℝ := 1 - 1 / A + e / 2 with hσ
  have h1A : 1 / A < 1 := by rw [div_lt_one hA0]; exact hA
  have h1A0 : 0 < 1 / A := by positivity
  have hσ0 : 0 < σ := by linarith
  set q : ℝ := 1 - σ with hq
  have hqe : q = 1 / A - e / 2 := by rw [hq, hσ]; ring
  have hAq : A * q = 1 - A * e / 2 := by
    rw [hqe]; field_simp
  have hq0 : 0 < q := by
    rw [hqe]
    have : e / 2 ≤ 1 / (4 * A) := by
      have : e ≤ 1 / (2 * A) := heA
      calc e / 2 ≤ 1 / (2 * A) / 2 := by gcongr
        _ = 1 / (4 * A) := by field_simp; ring
    have h4 : 1 / (4 * A) < 1 / A := by
      apply one_div_lt_one_div_of_lt hA0; linarith
    linarith
  have hσ1 : σ < 1 := by linarith
  set β : ℝ := A * e / 2 with hβ
  have hβ0 : 0 < β := by positivity
  have hβ1 : β ≤ 1 / 4 := by rw [hβ]; linarith
  set K : ℝ := 1 / q + C with hK
  have hK0 : 0 < K := by positivity
  set t₀ : ℝ := (2 : ℝ) ^ (-σ) with ht₀
  have ht₀1 : t₀ < 1 := by
    rw [ht₀, Real.rpow_neg (by norm_num)]
    have : (1 : ℝ) < (2 : ℝ) ^ σ := Real.one_lt_rpow (by norm_num) hσ0
    exact inv_lt_one_of_one_lt₀ this
  set c : ℝ := (1 - t₀)⁻¹ with hc
  have hc0 : 0 < c := inv_pos.2 (by linarith)
  set M : ℝ := 2 * c * K / e with hM
  have hM0 : 0 < M := by positivity
  refine ⟨Real.exp (max (Real.exp 1) (M ^ (1 / β))), ?_⟩
  intro Y hY L hL hlogL
  set lam : ℝ := Real.log Y with hlam
  have hY0 : 0 < Y := lt_of_lt_of_le (Real.exp_pos _) hY
  have hlam_ge : max (Real.exp 1) (M ^ (1 / β)) ≤ lam := by
    rw [hlam]; exact (Real.le_log_iff_exp_le hY0).2 hY
  have hlamE : Real.exp 1 ≤ lam := (le_max_left _ _).trans hlam_ge
  have hlam1 : 1 < lam := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hlam0 : 0 < lam := by linarith
  have hlamlog : 1 ≤ Real.log lam := (Real.le_log_iff_exp_le hlam0).2 hlamE
  have hY1 : 1 ≤ Y := by
    have : 0 < lam := hlam0
    rw [hlam] at this
    exact (Real.log_pos_iff hY0.le).1 this |>.le
  have hL0 : L ≠ 0 := by omega
  -- the threshold z = lam ^ A
  set z : ℝ := lam ^ A with hz
  have hz1 : 1 < z := Real.one_lt_rpow hlam1 hA0
  have hlogz : Real.log z = A * Real.log lam := by rw [hz, Real.log_rpow hlam0]
  have hlogz1 : 1 ≤ Real.log z := by
    rw [hlogz]; nlinarith
  have hpsum := p244b_prime_sum_le σ hσ0 hσ1 L hL0 z hz1
  -- bound the two terms
  have hexp1 : A * (1 - σ) = 1 - β := by
    rw [hβ, hσ]; field_simp; ring
  have hz_q : z ^ (1 - σ) = lam ^ (1 - β) := by
    rw [hz, ← Real.rpow_mul hlam0.le, hexp1]
  have hz_σ : z ^ (-σ) = lam ^ (-(A * σ)) := by
    rw [hz, ← Real.rpow_mul hlam0.le]; congr 1; ring
  have hlogL0 : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg (by exact_mod_cast hL)
  have hdiv : Real.log (L : ℝ) / Real.log z ≤ C * lam ^ A := by
    calc Real.log (L : ℝ) / Real.log z ≤ Real.log (L : ℝ) := div_le_self hlogL0 hlogz1
      _ ≤ C * lam ^ A := hlogL
  have hterm2 : Real.log (L : ℝ) / Real.log z * z ^ (-σ) ≤ C * lam ^ (1 - β) := by
    calc Real.log (L : ℝ) / Real.log z * z ^ (-σ) ≤ (C * lam ^ A) * z ^ (-σ) := by
          gcongr
      _ = C * lam ^ (1 - β) := by
          rw [hz_σ, mul_assoc, ← Real.rpow_add hlam0]
          congr 2
          have : 1 - β = A * q := by rw [hAq, hβ]
          rw [this, hq]; ring
  have hS : ∑ p ∈ L.primeFactors, (p : ℝ) ^ (-σ) ≤ K * lam ^ (1 - β) := by
    have hq' : 1 - σ = q := rfl
    calc _ ≤ z ^ (1 - σ) / (1 - σ) + Real.log L / Real.log z * z ^ (-σ) := hpsum
      _ ≤ lam ^ (1 - β) / q + C * lam ^ (1 - β) := by
          rw [hz_q]; gcongr
      _ = K * lam ^ (1 - β) := by rw [hK]; ring
  -- Euler product bound
  have hE := p244b_euler_le σ hσ0 L hL0
  have hcS : c * ∑ p ∈ L.primeFactors, (p : ℝ) ^ (-σ) ≤ (e / 2) * lam := by
    have hMlam : M ≤ lam ^ β := by
      calc M = (M ^ (1 / β)) ^ β := by
            rw [← Real.rpow_mul hM0.le, one_div, inv_mul_cancel₀ hβ0.ne', Real.rpow_one]
        _ ≤ lam ^ β := by
            apply Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans hlam_ge) hβ0.le
    have hprod : lam ^ (1 - β) * lam ^ β = lam := by
      rw [← Real.rpow_add hlam0]; simp
    have h5 : M * lam ^ (1 - β) ≤ lam := by
      calc M * lam ^ (1 - β) ≤ lam ^ β * lam ^ (1 - β) := by
            gcongr
        _ = lam := by rw [mul_comm]; exact hprod
    calc c * ∑ p ∈ L.primeFactors, (p : ℝ) ^ (-σ) ≤ c * (K * lam ^ (1 - β)) := by gcongr
      _ = (e / 2) * (M * lam ^ (1 - β)) := by rw [hM]; field_simp
      _ ≤ (e / 2) * lam := by gcongr
  have hexp : Real.exp (c * ∑ p ∈ L.primeFactors, (p : ℝ) ^ (-σ)) ≤ Y ^ (e / 2) := by
    rw [Real.rpow_def_of_pos hY0]
    apply Real.exp_le_exp.2
    rw [← hlam]; linarith
  calc ((L.divisors.filter fun d : ℕ => (d : ℝ) ≤ Y).card : ℝ)
      ≤ Y ^ σ * ∑ d ∈ L.divisors, (d : ℝ) ^ (-σ) := p244b_count_le Y σ hY1 hσ0.le L hL0
    _ ≤ Y ^ σ * Y ^ (e / 2) := by
        gcongr
        exact hE.trans (by simpa [hc, ht₀] using hexp)
    _ = Y ^ (1 - 1 / A + e) := by
        rw [← Real.rpow_add hY0, hσ]; congr 1; ring
    _ ≤ Y ^ (1 - 1 / A + ε) := by
        apply Real.rpow_le_rpow_of_exponent_le hY1
        linarith

end GP2aLowerHalf

open GP2aLowerHalf

theorem _root_.P2MRelease.sol_GP2aLowerHalf_divisors_of_modulus (A C ε : ℝ) (hA : 1 < A) (hC : 1 ≤ C) (hε : 0 < ε) :
    ∃ Y₁ : ℝ, ∀ Y : ℝ, Y₁ ≤ Y → ∀ L : ℕ, 1 ≤ L → Real.log (L : ℝ) ≤ C * Real.log Y ^ A →
      ((L.divisors.filter fun d : ℕ => (d : ℝ) ≤ Y).card : ℝ) ≤ Y ^ (1 - 1 / A + ε) :=
  p244b_main A C ε hA hC hε
