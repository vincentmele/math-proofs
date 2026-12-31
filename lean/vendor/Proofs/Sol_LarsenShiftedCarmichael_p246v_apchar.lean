/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246v_apchar`, Prove2Me theorem 5efdd669-9ffa-55b1-ab94-07ca249c8df8
  https://prove2.me/theorems/5efdd669-9ffa-55b1-ab94-07ca249c8df8
Submission 686d8167-6ecd-4f94-812d-cadea9827cbe by vincentmele,
  submitted 2026-12-29 21:16 UTC, accepted 2026-12-29 21:17 UTC.
Statement by vincentmele, published 2026-12-29 21:16 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-29 21:17 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246v_apchar`;
  17 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

/-!
One modulus: `max_{(c,q)=1} |π(X; q, c) − π(X)/φ(q)|` is at most
`2 (φ(q)⁻¹ Σ_{χ mod q} max_{X' ≤ X} |ψ'(X', χ*)| + 2 log q + 2 √X log X)`, where `χ*` is the primitive character
inducing `χ`.

Steps. (1) `π(X; q, c) − π(X)/φ(q) = Σ_{p ≤ X} (1/log p) b(p)` with `b(p) = log p ([p ≡ c] − 1/φ(q))`; by Abel's
inequality (the weights `1/log p` decrease) it is at most `(1/log 2) max_{k ≤ X} |Σ_{p ≤ k} b(p)|`.
(2) By the orthogonality of characters, `Σ_{p ≤ k} b(p) = φ(q)⁻¹ Σ_χ χ̄(c) (θ(k, χ) − [χ = χ₀] θ(k))`.
(3) `θ(k, χ)` differs from `θ(k, χ*)` only at primes dividing `q` (at most `2 log q`), the principal character
cancels against `θ(k)`, and for `χ ≠ χ₀` the sum `θ(k, χ*)` differs from `ψ(k, χ*) = ψ'(k, χ*)` by at most
`ψ(k) − θ(k) ≤ 2 √k log k` (Mathlib's `Chebyshev.psi_sub_theta_le`).
-/

open LarsenShiftedCarmichael Finset

namespace PaApChar

/-- Abel's inequality for decreasing nonnegative weights. -/
private lemma abel (b w : ℕ → ℝ) (hw : Antitone w) (hw0 : ∀ m, 0 ≤ w m) (M : ℝ) (N : ℕ)
    (hG : ∀ j ≤ N, |∑ k ∈ range j, b k| ≤ M) :
    |∑ k ∈ range N, w k * b k| ≤ w 0 * M := by
  have hM : 0 ≤ M := by simpa using hG 0 (Nat.zero_le _)
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [range_zero, sum_empty, abs_zero]; exact mul_nonneg (hw0 0) hM
  have h := Finset.sum_range_by_parts w b N
  simp only [smul_eq_mul] at h
  rw [h]
  have h1 : |w (N - 1) * ∑ i ∈ range N, b i| ≤ w (N - 1) * M := by
    rw [abs_mul, abs_of_nonneg (hw0 _)]
    exact mul_le_mul_of_nonneg_left (hG N le_rfl) (hw0 _)
  have h2 : |∑ i ∈ range (N - 1), (w (i + 1) - w i) * ∑ k ∈ range (i + 1), b k| ≤
      ∑ i ∈ range (N - 1), (w i - w (i + 1)) * M := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
    rw [abs_mul, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hw (Nat.le_succ i)))]
    refine mul_le_mul_of_nonneg_left (hG (i + 1) ?_) (sub_nonneg.2 (hw (Nat.le_succ i)))
    have := mem_range.1 hi; omega
  have h3 : ∑ i ∈ range (N - 1), (w i - w (i + 1)) * M = (w 0 - w (N - 1)) * M := by
    rw [← sum_mul, sum_range_sub']
  calc _ ≤ |w (N - 1) * ∑ i ∈ range N, b i| +
        |∑ i ∈ range (N - 1), (w (i + 1) - w i) * ∑ k ∈ range (i + 1), b k| := abs_sub _ _
    _ ≤ w (N - 1) * M + (w 0 - w (N - 1)) * M := by rw [← h3]; exact add_le_add h1 h2
    _ = w 0 * M := by ring

private lemma piAP_eq (Y : ℝ) (hY : 0 ≤ Y) (q c : ℕ) :
    piAP Y q (c : ℤ) =
      ((Finset.range (⌊Y⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ p ≡ c [MOD q])).card := by
  unfold piAP
  rw [← Set.ncard_coe_finset]
  congr 1
  ext p
  simp only [Set.mem_setOf_eq, Finset.coe_filter, Finset.mem_range]
  rw [← Int.natCast_modEq_iff, Nat.lt_succ_iff, Nat.le_floor_iff hY]
  tauto

private lemma pi_eq (Y : ℝ) :
    Nat.primeCounting ⌊Y⌋₊ = ((Finset.range (⌊Y⌋₊ + 1)).filter (fun p : ℕ => p.Prime)).card := by
  simp [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]

/-- The weights `1/log p`. -/
private noncomputable def wt (k : ℕ) : ℝ := 1 / Real.log (max (k : ℝ) 2)

private lemma wt_antitone : Antitone wt := by
  intro a b hab
  unfold wt
  have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have ha : Real.log 2 ≤ Real.log (max (a : ℝ) 2) :=
    Real.log_le_log (by norm_num) (le_max_right _ _)
  have hab' : max (a : ℝ) 2 ≤ max (b : ℝ) 2 := max_le_max (by exact_mod_cast hab) le_rfl
  exact one_div_le_one_div_of_le (lt_of_lt_of_le h2 ha)
    (Real.log_le_log (lt_of_lt_of_le (by norm_num) (le_max_right _ _)) hab')

private lemma wt_nonneg (k : ℕ) : 0 ≤ wt k := by
  unfold wt
  exact one_div_nonneg.2 (Real.log_nonneg (le_trans (by norm_num) (le_max_right _ _)))

private lemma wt_zero_le : wt 0 ≤ 2 := by
  unfold wt
  have : max ((0 : ℕ) : ℝ) 2 = 2 := by norm_num
  rw [this]
  have := Real.log_two_gt_d9
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- The summands `b(p) = log p ([p ≡ c] − 1/φ(q))`. -/
private noncomputable def bb (q c k : ℕ) : ℝ :=
  if k.Prime then Real.log k * ((if k ≡ c [MOD q] then 1 else 0) - 1 / (Nat.totient q : ℝ)) else 0

private lemma err_eq (X : ℝ) (hX : 0 ≤ X) (q c : ℕ) :
    (piAP X q (c : ℤ) : ℝ) - (Nat.primeCounting ⌊X⌋₊ : ℝ) / (Nat.totient q : ℝ) =
      ∑ k ∈ range (⌊X⌋₊ + 1), wt k * bb q c k := by
  rw [piAP_eq X hX, pi_eq, Finset.card_filter, Finset.card_filter]
  push_cast
  rw [Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold bb wt
  by_cases hk : k.Prime
  · have h2 : (2 : ℝ) ≤ k := by exact_mod_cast hk.two_le
    rw [max_eq_left h2]
    have hlog : Real.log k ≠ 0 := (Real.log_pos (by linarith)).ne'
    by_cases hc : k ≡ c [MOD q]
    · simp only [hk, hc, and_self, if_true]; field_simp
    · simp only [hk, hc, and_false, if_false, if_true, true_and]; field_simp
  · simp [hk]

private lemma range_succ_eq_Ioc (f : ℕ → ℝ) (hf : f 0 = 0) (k : ℕ) :
    ∑ i ∈ range (k + 1), f i = ∑ i ∈ Ioc 0 k, f i := by
  have : range (k + 1) = insert 0 (Ioc 0 k) := by
    ext n; simp only [mem_range, mem_insert, mem_Ioc]; omega
  rw [this, sum_insert (by simp), hf, zero_add]

/-- A Dirichlet character of level `1` takes the value `1`. -/
private lemma level_one_apply (m : ℕ) (hm : m = 1) (ψ : DirichletCharacter ℂ m) (a : ZMod m) : ψ a = 1 := by
  subst hm
  rw [DirichletCharacter.level_one ψ]
  exact MulChar.one_apply (isUnit_of_subsingleton a)

private lemma norm_psiPrime_le {q : ℕ} (χ : DirichletCharacter ℂ q) {X Y : ℝ} (hY0 : 0 ≤ Y) (hYX : Y ≤ X) :
    ‖psiPrime χ Y‖ ≤ (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ArithmeticFunction.vonMangoldt n) + X := by
  unfold psiPrime psiChar
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sum_le _ _).trans ?_
    calc ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, ‖(ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)‖
        ≤ ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, ArithmeticFunction.vonMangoldt n := by
          refine Finset.sum_le_sum fun n _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _)
      _ ≤ ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ArithmeticFunction.vonMangoldt n := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
          exact Finset.Icc_subset_Icc le_rfl (Nat.floor_mono hYX)
  · split_ifs
    · rw [Complex.norm_real, Real.norm_of_nonneg hY0]; exact hYX
    · rw [norm_zero]; linarith

private lemma le_sup {q : ℕ} (χ : DirichletCharacter ℂ q) (X Y : ℝ) (hY0 : 0 ≤ Y) (hYX : Y ≤ X) :
    ‖psiPrime χ Y‖ ≤ ⨆ Y : Set.Icc (0 : ℝ) X, ‖psiPrime χ Y‖ := by
  have hb : BddAbove (Set.range fun Y : Set.Icc (0 : ℝ) X => ‖psiPrime χ Y‖) := by
    refine ⟨(∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ArithmeticFunction.vonMangoldt n) + X, ?_⟩
    rintro _ ⟨Y, rfl⟩
    exact norm_psiPrime_le χ Y.2.1 Y.2.2
  exact le_ciSup hb ⟨Y, Set.mem_Icc.2 ⟨hY0, hYX⟩⟩

private lemma sup_nonneg {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℝ) (hX : 0 ≤ X) :
    0 ≤ ⨆ Y : Set.Icc (0 : ℝ) X, ‖psiPrime χ Y‖ :=
  le_trans (norm_nonneg _) (le_sup χ X 0 le_rfl hX)

/-- Step (3), the primes dividing `q`. -/
private lemma theta_diff_le (q : ℕ) (hq : 1 ≤ q) (χ : DirichletCharacter ℂ q) (k : ℕ) :
    ‖∑ p ∈ (Ioc 0 k).filter Nat.Prime, (Real.log p : ℂ) * (χ (p : ZMod q) -
        χ.primitiveCharacter (p : ZMod χ.conductor))‖ ≤ 2 * Real.log q := by
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ p ∈ (Ioc 0 k).filter Nat.Prime,
      ‖(Real.log p : ℂ) * (χ (p : ZMod q) - χ.primitiveCharacter (p : ZMod χ.conductor))‖ ≤
        if p ∣ q then 2 * Real.log p else 0 := by
    intro p hp
    rw [mem_filter] at hp
    have hlogp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.2.one_lt.le)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlogp]
    split_ifs with hpq
    · have : ‖χ (p : ZMod q) - χ.primitiveCharacter (p : ZMod χ.conductor)‖ ≤ 2 := by
        refine (norm_sub_le _ _).trans ?_
        have := χ.norm_le_one (p : ZMod q)
        have := χ.primitiveCharacter.norm_le_one (p : ZMod χ.conductor)
        linarith
      nlinarith
    · have hcop : IsCoprime (p : ℤ) (q : ℤ) :=
        Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hp.2).2 hpq)
      have := χ.primitiveCharacter_apply_of_isCoprime hcop
      simp only [Int.cast_natCast] at this
      rw [this, sub_self, norm_zero, mul_zero]
  refine (sum_le_sum hterm).trans ?_
  rw [← Finset.sum_filter]
  have hsub : ((Ioc 0 k).filter Nat.Prime).filter (fun p => p ∣ q) ⊆ q.primeFactors := by
    intro p hp
    simp only [mem_filter] at hp
    exact Nat.mem_primeFactors.2 ⟨hp.1.2, hp.2, by omega⟩
  calc ∑ p ∈ ((Ioc 0 k).filter Nat.Prime).filter (fun p => p ∣ q), 2 * Real.log p
      ≤ ∑ p ∈ q.primeFactors, 2 * Real.log p := by
        refine sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => ?_
        have := (Nat.prime_of_mem_primeFactors hp).one_lt
        have : (1 : ℝ) ≤ p := by exact_mod_cast this.le
        exact mul_nonneg (by norm_num) (Real.log_nonneg this)
    _ = 2 * Real.log (∏ p ∈ q.primeFactors, (p : ℝ)) := by
        rw [← mul_sum, Real.log_prod]
        intro p hp
        exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    _ ≤ 2 * Real.log q := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        have hpos : (0 : ℝ) < ∏ p ∈ q.primeFactors, (p : ℝ) := by
          refine prod_pos fun p hp => ?_
          exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
        refine Real.log_le_log hpos ?_
        rw [← Nat.cast_prod]
        exact_mod_cast Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd q)

/-- Step (3), the primitive character against `ψ'`. -/
private lemma theta_prim_le (q : ℕ) (hq : 1 ≤ q) (χ : DirichletCharacter ℂ q) [Decidable (χ = 1)] (X : ℝ) (hX : 1 ≤ X) (k : ℕ)
    (hk : (k : ℝ) ≤ X) :
    ‖∑ p ∈ (Ioc 0 k).filter Nat.Prime, (Real.log p : ℂ) * χ.primitiveCharacter (p : ZMod χ.conductor) -
        (if χ = 1 then ∑ p ∈ (Ioc 0 k).filter Nat.Prime, (Real.log p : ℂ) else 0)‖ ≤
      ‖psiPrime χ.primitiveCharacter (k : ℝ)‖ + 2 * Real.sqrt X * Real.log X := by
  have : NeZero q := ⟨by omega⟩
  have hRHS : 0 ≤ ‖psiPrime χ.primitiveCharacter (k : ℝ)‖ + 2 * Real.sqrt X * Real.log X := by
    have := Real.log_nonneg hX
    positivity
  by_cases h1 : χ = 1
  · rw [if_pos h1]
    have hc : χ.conductor = 1 := (DirichletCharacter.eq_one_iff_conductor_eq_one).1 h1
    have : ∑ p ∈ (Ioc 0 k).filter Nat.Prime, (Real.log p : ℂ) * χ.primitiveCharacter (p : ZMod χ.conductor) =
        ∑ p ∈ (Ioc 0 k).filter Nat.Prime, (Real.log p : ℂ) := by
      refine sum_congr rfl fun p _ => ?_
      rw [level_one_apply χ.conductor hc, mul_one]
    rw [this, sub_self, norm_zero]
    exact hRHS
  · rw [if_neg h1, sub_zero]
    have hne : χ.primitiveCharacter ≠ 1 := by
      intro h
      apply h1
      rw [← χ.changeLevel_primitiveCharacter, h, map_one]
    have hpsi : psiPrime χ.primitiveCharacter (k : ℝ) = psiChar χ.primitiveCharacter (k : ℝ) := by
      unfold psiPrime; rw [if_neg hne, sub_zero]
    rw [hpsi]
    unfold psiChar
    rw [Nat.floor_natCast]
    have hIcc : Finset.Icc 1 k = Ioc 0 k := by ext n; simp only [mem_Icc, mem_Ioc]; omega
    rw [hIcc, ← Finset.sum_filter_add_sum_filter_not (Ioc 0 k) Nat.Prime]
    have hprime : ∑ p ∈ (Ioc 0 k).filter Nat.Prime,
        (ArithmeticFunction.vonMangoldt p : ℂ) * χ.primitiveCharacter (p : ZMod χ.conductor) =
        ∑ p ∈ (Ioc 0 k).filter Nat.Prime, (Real.log p : ℂ) * χ.primitiveCharacter (p : ZMod χ.conductor) := by
      refine sum_congr rfl fun p hp => ?_
      rw [mem_filter] at hp
      rw [ArithmeticFunction.vonMangoldt_apply_prime hp.2]
    rw [hprime]
    set A := ∑ p ∈ (Ioc 0 k).filter Nat.Prime, (Real.log p : ℂ) * χ.primitiveCharacter (p : ZMod χ.conductor)
    set B := ∑ n ∈ (Ioc 0 k).filter (fun n => ¬ n.Prime),
      (ArithmeticFunction.vonMangoldt n : ℂ) * χ.primitiveCharacter (n : ZMod χ.conductor)
    have hB : ‖B‖ ≤ Chebyshev.psi k - Chebyshev.theta k := by
      rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
      refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (χ.primitiveCharacter.norm_le_one _)
    have hpt : Chebyshev.psi k - Chebyshev.theta k ≤ 2 * Real.sqrt X * Real.log X := by
      rcases Nat.eq_zero_or_pos k with h0 | hpos
      · rw [h0, Nat.cast_zero, Chebyshev.psi_zero, Chebyshev.theta_zero, sub_zero]
        have := Real.log_nonneg hX
        positivity
      · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hpos
        refine (Chebyshev.psi_sub_theta_le hk1).trans ?_
        have h1 : Real.sqrt k ≤ Real.sqrt X := Real.sqrt_le_sqrt hk
        have h2 : Real.log k ≤ Real.log X := Real.log_le_log (by linarith) hk
        have h3 : 0 ≤ Real.log k := Real.log_nonneg hk1
        have h4 : 0 ≤ Real.sqrt k := Real.sqrt_nonneg _
        have h5 : 0 ≤ Real.sqrt X := Real.sqrt_nonneg _
        nlinarith
    calc ‖A‖ = ‖(A + B) - B‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖A + B‖ + ‖B‖ := norm_sub_le _ _
      _ ≤ ‖A + B‖ + 2 * Real.sqrt X * Real.log X := by linarith

open Classical in
/-- Step (2): the partial sums through characters. -/
private lemma partial_le (q : ℕ) (hq : 1 ≤ q) (c : ℕ) (hc : Nat.Coprime c q) (X : ℝ) (hX : 1 ≤ X) (k : ℕ)
    (hk : (k : ℝ) ≤ X) :
    |∑ p ∈ (Ioc 0 k).filter Nat.Prime,
        Real.log p * ((if p ≡ c [MOD q] then 1 else 0) - 1 / (Nat.totient q : ℝ))| ≤
      (1 / (Nat.totient q : ℝ)) *
          (∑ χ : DirichletCharacter ℂ q, ⨆ X' : Set.Icc (0 : ℝ) X, ‖psiPrime χ.primitiveCharacter X'‖) +
        2 * Real.log q + 2 * Real.sqrt X * Real.log X := by
  have : NeZero q := ⟨by omega⟩
  set P := (Ioc 0 k).filter Nat.Prime with hP
  set φq : ℝ := (Nat.totient q : ℝ) with hφq
  have hφpos : 0 < φq := by rw [hφq]; exact_mod_cast Nat.totient_pos.2 (by omega)
  have hcu : IsUnit (c : ZMod q) := (ZMod.isUnit_iff_coprime c q).2 hc
  set a : ZMod q := (c : ZMod q) with ha
  set Θ : ℂ := ∑ p ∈ P, (Real.log p : ℂ) with hΘ
  set Tχ : DirichletCharacter ℂ q → ℂ := fun χ => ∑ p ∈ P, (Real.log p : ℂ) * χ (p : ZMod q) with hTχ
  set Tp : DirichletCharacter ℂ q → ℂ := fun χ => ∑ p ∈ P, (Real.log p : ℂ) *
    χ.primitiveCharacter (p : ZMod χ.conductor) with hTp
  -- orthogonality
  have htot : ((Nat.totient q : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.2 (by omega)).ne'
  have horth : ∀ p : ℕ, (1 / (φq : ℂ)) * ∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * χ (p : ZMod q) =
      if p ≡ c [MOD q] then (1 : ℂ) else 0 := by
    intro p
    rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hcu (p : ZMod q)]
    have hiff : a = (p : ZMod q) ↔ p ≡ c [MOD q] := by
      rw [ha, ZMod.natCast_eq_natCast_iff]; exact Nat.ModEq.comm
    by_cases h : p ≡ c [MOD q]
    · rw [if_pos h, if_pos (hiff.2 h), hφq, Complex.ofReal_natCast]
      exact one_div_mul_cancel htot
    · rw [if_neg h, if_neg (fun h' => h (hiff.1 h')), mul_zero]
  have hone : ∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * (if χ = 1 then Θ else 0) = Θ := by
    simp only [mul_ite, mul_zero]
    rw [Finset.sum_ite_eq' Finset.univ (1 : DirichletCharacter ℂ q), if_pos (Finset.mem_univ _)]
    have hu : IsUnit a⁻¹ := IsUnit.of_mul_eq_one a (ZMod.inv_mul_of_unit a hcu)
    rw [MulChar.one_apply hu, one_mul]
  have hsplit : ∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * (Tχ χ - Tp χ) +
      ∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * (Tp χ - if χ = 1 then Θ else 0) =
      ∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * Tχ χ - Θ := by
    rw [← Finset.sum_add_distrib]
    have : ∀ χ : DirichletCharacter ℂ q, χ a⁻¹ * (Tχ χ - Tp χ) + χ a⁻¹ * (Tp χ - if χ = 1 then Θ else 0) =
        χ a⁻¹ * Tχ χ - χ a⁻¹ * (if χ = 1 then Θ else 0) := fun χ => by ring
    simp only [this]
    rw [Finset.sum_sub_distrib, hone]
  have hcast : ((∑ p ∈ P, Real.log p * ((if p ≡ c [MOD q] then 1 else 0) - 1 / φq) : ℝ) : ℂ) =
      ∑ p ∈ P, ((Real.log p : ℝ) : ℂ) * ((if p ≡ c [MOD q] then (1 : ℂ) else 0) - 1 / (φq : ℂ)) := by
    rw [Complex.ofReal_sum]
    refine sum_congr rfl fun p _ => ?_
    split_ifs <;> simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_zero, Complex.ofReal_div]
  have hsum : ((∑ p ∈ P, Real.log p * ((if p ≡ c [MOD q] then 1 else 0) - 1 / φq) : ℝ) : ℂ) =
      (1 / (φq : ℂ)) * (∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * (Tχ χ - Tp χ) +
        ∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * (Tp χ - if χ = 1 then Θ else 0)) := by
    rw [hsplit, hcast]
    simp_rw [← horth]
    simp only [hTχ, hΘ, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_comm]
      refine sum_congr rfl fun χ _ => sum_congr rfl fun p _ => ?_
      ring
    · refine sum_congr rfl fun p _ => ?_
      ring
  -- norms
  have hcard : (Finset.univ : Finset (DirichletCharacter ℂ q)).card = Nat.totient q := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  have hb1 : ‖∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * (Tχ χ - Tp χ)‖ ≤ φq * (2 * Real.log q) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ χ : DirichletCharacter ℂ q, ‖χ a⁻¹ * (Tχ χ - Tp χ)‖
        ≤ ∑ _χ : DirichletCharacter ℂ q, 2 * Real.log q := by
          refine sum_le_sum fun χ _ => ?_
          rw [norm_mul]
          have h1 := χ.norm_le_one a⁻¹
          have h2 : ‖Tχ χ - Tp χ‖ ≤ 2 * Real.log q := by
            have := theta_diff_le q hq χ k
            simp only [hTχ, hTp, ← Finset.sum_sub_distrib, ← mul_sub]
            exact this
          have h3 : 0 ≤ ‖Tχ χ - Tp χ‖ := norm_nonneg _
          nlinarith
      _ = φq * (2 * Real.log q) := by rw [Finset.sum_const, hcard, nsmul_eq_mul, hφq]
  have hb2 : ‖∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * (Tp χ - if χ = 1 then Θ else 0)‖ ≤
      (∑ χ : DirichletCharacter ℂ q, ⨆ X' : Set.Icc (0 : ℝ) X, ‖psiPrime χ.primitiveCharacter X'‖) +
        φq * (2 * Real.sqrt X * Real.log X) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ χ : DirichletCharacter ℂ q, ‖χ a⁻¹ * (Tp χ - if χ = 1 then Θ else 0)‖
        ≤ ∑ χ : DirichletCharacter ℂ q, ((⨆ X' : Set.Icc (0 : ℝ) X, ‖psiPrime χ.primitiveCharacter X'‖) +
            2 * Real.sqrt X * Real.log X) := by
          refine sum_le_sum fun χ _ => ?_
          rw [norm_mul]
          have h1 := χ.norm_le_one a⁻¹
          have h2 := theta_prim_le q hq χ X hX k hk
          have h3 := le_sup χ.primitiveCharacter X k (Nat.cast_nonneg k) hk
          have h4 : 0 ≤ ‖Tp χ - if χ = 1 then Θ else 0‖ := norm_nonneg _
          have h5 : ‖Tp χ - if χ = 1 then Θ else 0‖ ≤
              (⨆ X' : Set.Icc (0 : ℝ) X, ‖psiPrime χ.primitiveCharacter X'‖) + 2 * Real.sqrt X * Real.log X := by
            refine le_trans ?_ (add_le_add h3 le_rfl)
            simpa only [hTp, hΘ, hP] using h2
          nlinarith
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, hcard, nsmul_eq_mul, hφq]
  have hz := congrArg norm hsum
  rw [Complex.norm_real, Real.norm_eq_abs] at hz
  rw [hz, norm_mul]
  have hinv : ‖(1 / (φq : ℂ))‖ = 1 / φq := by
    rw [norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hφpos.le]
  rw [hinv]
  calc 1 / φq * ‖∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * (Tχ χ - Tp χ) +
        ∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * (Tp χ - if χ = 1 then Θ else 0)‖
      ≤ 1 / φq * (φq * (2 * Real.log q) +
          ((∑ χ : DirichletCharacter ℂ q, ⨆ X' : Set.Icc (0 : ℝ) X, ‖psiPrime χ.primitiveCharacter X'‖) +
            φq * (2 * Real.sqrt X * Real.log X))) := by
        refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hb1 hb2)) (by positivity)
    _ = _ := by field_simp; ring

end PaApChar

open PaApChar in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246v_apchar (q : ℕ) (hq : 1 ≤ q) (X : ℝ) (hX : 1 ≤ X) :
    apError X q ≤
      2 * ((1 / (Nat.totient q : ℝ)) *
          (∑ χ : DirichletCharacter ℂ q, ⨆ X' : Set.Icc (0 : ℝ) X, ‖psiPrime χ.primitiveCharacter X'‖) +
        2 * Real.log q + 2 * Real.sqrt X * Real.log X) := by
  classical
  set M := (1 / (Nat.totient q : ℝ)) *
      (∑ χ : DirichletCharacter ℂ q, ⨆ X' : Set.Icc (0 : ℝ) X, ‖psiPrime χ.primitiveCharacter X'‖) +
    2 * Real.log q + 2 * Real.sqrt X * Real.log X with hM
  have hX0 : 0 ≤ X := by linarith
  have hMnn : 0 ≤ M := by
    have h1 : 0 ≤ ∑ χ : DirichletCharacter ℂ q, ⨆ X' : Set.Icc (0 : ℝ) X, ‖psiPrime χ.primitiveCharacter X'‖ :=
      sum_nonneg fun χ _ => sup_nonneg _ X hX0
    have h2 : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
    have h3 : 0 ≤ Real.log X := Real.log_nonneg hX
    have h4 : 0 ≤ (1 / (Nat.totient q : ℝ)) *
        ∑ χ : DirichletCharacter ℂ q, ⨆ X' : Set.Icc (0 : ℝ) X, ‖psiPrime χ.primitiveCharacter X'‖ :=
      mul_nonneg (by positivity) h1
    have h5 : 0 ≤ 2 * Real.sqrt X * Real.log X := mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) h3
    rw [hM]; exact add_nonneg (add_nonneg h4 (by positivity)) h5
  unfold apError
  have : Nonempty {c : ℕ // c < q ∧ Nat.Coprime c q} := by
    refine ⟨⟨1 % q, Nat.mod_lt _ hq, ?_⟩⟩
    rcases Nat.lt_or_ge 1 q with h | h
    · rw [Nat.mod_eq_of_lt h]; exact Nat.coprime_one_left _
    · have : q = 1 := by omega
      subst this; simp
  refine ciSup_le fun c => ?_
  rw [err_eq X hX0 q c.1]
  have hG : ∀ j ≤ ⌊X⌋₊ + 1, |∑ k ∈ range j, bb q c.1 k| ≤ M := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · rw [h0, range_zero, sum_empty, abs_zero]; exact hMnn
    · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      have hk : (k : ℝ) ≤ X := by
        have : k ≤ ⌊X⌋₊ := by omega
        exact (Nat.cast_le.2 this).trans (Nat.floor_le hX0)
      rw [range_succ_eq_Ioc (bb q c.1) (by simp [bb, Nat.not_prime_zero]) k]
      have : ∑ i ∈ Ioc 0 k, bb q c.1 i = ∑ p ∈ (Ioc 0 k).filter Nat.Prime,
          Real.log p * ((if p ≡ c.1 [MOD q] then 1 else 0) - 1 / (Nat.totient q : ℝ)) := by
        rw [Finset.sum_filter]; rfl
      rw [this]
      exact partial_le q hq c.1 c.2.2 X hX k hk
  have habel := abel (bb q c.1) wt wt_antitone wt_nonneg M (⌊X⌋₊ + 1) hG
  calc _ ≤ wt 0 * M := habel
    _ ≤ 2 * M := mul_le_mul_of_nonneg_right wt_zero_le hMnn
