/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246p_lower`, Prove2Me theorem 86bbce40-ee72-5b33-8ac1-bc8caf673baf
  https://prove2.me/theorems/86bbce40-ee72-5b33-8ac1-bc8caf673baf
Submission fbb679ba-c73c-4585-b684-bfb322bf151f by vincentmele,
  submitted 2026-12-29 18:30 UTC, accepted 2026-12-29 18:34 UTC.
Statement by vincentmele, published 2026-12-29 18:22 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-29 18:34 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246p_lower`;
  4 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_TPB_AnalyticNumberTheory_Sieve_LinearSieve
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_FiniteWeights
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_JurkatRichert_JurkatRicher_91a0617e2a42
import Definitions.Def_TPB_MathlibNt_SieveTheory_Switching_SuzukiPrimeSums
import Definitions.Def_TPB_MathlibNt_SieveTheory_Switching_WeightedCounting
import Theorems.Thm_LarsenShiftedCarmichael_p246p_rosser
import Theorems.Thm_LarsenShiftedCarmichael_p246p_locprod
import Theorems.Thm_LarsenShiftedCarmichael_p246p_bvsum
import Theorems.Thm_GapTwo_Chen_at_five

/-!
The lower bound `#{p ∈ [n, 2n) prime : p ≡ c (mod N), P⁻((p - a)/2) ≥ n^{1/100}} ≥ c₁ n / (φ(N) log² n)`,
`c₁` absolute: the lower Rosser sieve (`p246p_rosser`) at sieve level `z = D^{1/5}`, `D = ⌈n^{1/20}⌉`, with
the density `ν(2) = 1/2`, `ν(q) = 1/(q - 1)` (`p246p_locprod`), the Bombieri–Vinogradov remainder bound
(`p246p_bvsum`) and `f(5) ≥ 1/2` (`GapTwo.Chen.at_five`).
-/

open Finset Real Filter

namespace LarsenShiftedCarmichael.P246pLow

open LarsenShiftedCarmichael

private theorem half_eq (a : ℤ) (ha : a = 1 ∨ a = -1) (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) :
    2 * (halfShift a p : ℤ) + a = p := by
  have hodd : Odd p := hp.eq_two_or_odd'.resolve_left (by omega)
  obtain ⟨k, hk⟩ := hodd
  unfold halfShift
  rcases ha with rfl | rfl
  · have : ((p : ℤ) - 1) / 2 = k := by rw [hk]; push_cast; omega
    rw [this, Int.toNat_of_nonneg (by positivity), hk]; push_cast; ring
  · have : ((p : ℤ) - -1) / 2 = k + 1 := by rw [hk]; push_cast; omega
    rw [this, Int.toNat_of_nonneg (by positivity), hk]; push_cast; ring

private theorem not_dvd_N (a c : ℤ) (N : ℕ) (hca : Int.gcd (c - a) N = 1) (p m ℓ : ℕ)
    (hpm : 2 * (m : ℤ) + a = p) (hpc : (p : ℤ) ≡ c [ZMOD N]) (hℓ : ℓ.Prime) (hℓm : ℓ ∣ m) :
    ¬ ℓ ∣ N := by
  intro hℓN
  have e : (p : ℤ) - a = 2 * m := by linarith
  have h1 : (ℓ : ℤ) ∣ (p : ℤ) - a := by
    rw [e]; exact Dvd.dvd.mul_left (Int.natCast_dvd_natCast.2 hℓm) 2
  have h2 : (ℓ : ℤ) ∣ c - p := (Int.natCast_dvd_natCast.2 hℓN).trans (Int.ModEq.dvd hpc)
  have h3 : (ℓ : ℤ) ∣ c - a := by
    have e : c - a = ((p : ℤ) - a) + (c - p) := by ring
    rw [e]; exact dvd_add h1 h2
  have h4 : ℓ ∣ Int.gcd (c - a) N := Int.dvd_gcd h3 (Int.natCast_dvd_natCast.2 hℓN)
  rw [hca] at h4
  exact hℓ.not_dvd_one h4

/-- `f(5) ≥ 1/2` for the Jurkat–Richert lower function. -/
private theorem f5 : (1 / 2 : ℝ) ≤ MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne.jr1965f 5 := by
  have h := GapTwo.Chen.at_five
  have hJ : 0 ≤ MathlibNt.SieveTheory.SwitchingPrinciple.jurkatRichertJ := by
    unfold MathlibNt.SieveTheory.SwitchingPrinciple.jurkatRichertJ
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro u hu
    apply div_nonneg _ (by linarith [hu.1])
    unfold MathlibNt.SieveTheory.SwitchingPrinciple.jurkatRichertInnerIntegral
    apply intervalIntegral.integral_nonneg (by linarith [hu.1])
    intro t ht
    apply div_nonneg (Real.log_nonneg (by linarith [ht.1])) (by linarith [ht.1])
  have hg : 1 ≤ Real.exp Real.eulerMascheroniConstant :=
    Real.one_le_exp (le_of_lt (lt_trans (by norm_num) Real.one_half_lt_eulerMascheroniConstant))
  have hl4 : (1.3 : ℝ) < Real.log 4 := by
    have h2 := Real.log_two_gt_d9
    have e : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [e]; linarith
  have hprod := mul_le_mul_of_nonneg_right hg
    (by linarith : (0 : ℝ) ≤ Real.log 4 + MathlibNt.SieveTheory.SwitchingPrinciple.jurkatRichertJ)
  linarith

private theorem li_diff (n : ℕ) (hn : 3 ≤ n) :
    (n : ℝ) / Real.log (2 * n) ≤ (∫ t in (2 : ℝ)..((2 * n - 1 : ℕ) : ℝ), 1 / Real.log t) -
      ∫ t in (2 : ℝ)..((n - 1 : ℕ) : ℝ), 1 / Real.log t := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have e1 : ((2 * n - 1 : ℕ) : ℝ) = 2 * n - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  have e2 : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [e1, e2]
  have hcont : ContinuousOn (fun t : ℝ => 1 / Real.log t) (Set.Icc 2 (2 * n)) := by
    apply ContinuousOn.div continuousOn_const
    · exact Real.continuousOn_log.mono (fun t ht => by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith [ht.1])
    · intro t ht; exact (Real.log_pos (by linarith [ht.1])).ne'
  have hint : ∀ u v : ℝ, 2 ≤ u → u ≤ 2 * n → 2 ≤ v → v ≤ 2 * n →
      IntervalIntegrable (fun t : ℝ => 1 / Real.log t) MeasureTheory.volume u v := by
    intro u v hu1 hu2 hv1 hv2
    apply (hcont.mono _).intervalIntegrable
    intro t ht
    rw [Set.mem_uIcc] at ht
    constructor <;> rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
  rw [intervalIntegral.integral_interval_sub_left (hint 2 _ le_rfl (by linarith) (by linarith) (by linarith))
    (hint 2 _ le_rfl (by linarith) (by linarith) (by linarith))]
  have hl : 0 < Real.log (2 * n) := Real.log_pos (by linarith)
  calc (n : ℝ) / Real.log (2 * n) = ∫ t in ((n : ℝ) - 1)..(2 * n - 1), 1 / Real.log (2 * n) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; field_simp; ring
    _ ≤ ∫ t in ((n : ℝ) - 1)..(2 * n - 1), 1 / Real.log t := by
        apply intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
          (hint _ _ (by linarith) (by linarith) (by linarith) (by linarith))
        intro t ht
        have h1 : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
        have h2 : Real.log t ≤ Real.log (2 * n) := Real.log_le_log (by linarith [ht.1]) (by linarith [ht.2])
        exact div_le_div_of_nonneg_left (by norm_num) h1 h2

end LarsenShiftedCarmichael.P246pLow

open LarsenShiftedCarmichael LarsenShiftedCarmichael.P246pLow

set_option maxHeartbeats 1000000 in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246p_lower :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ a : ℤ, (a = 1 ∨ a = -1) → ∀ (N : ℕ) (c : ℤ), 0 < N → Int.gcd c N = 1 →
      Int.gcd (c - a) N = 1 →
      ∀ᶠ n : ℕ in Filter.atTop,
        c₁ * (n / (Nat.totient N * Real.log n ^ 2)) ≤
          ({p : ℕ | n ≤ p ∧ p < 2 * n ∧ p.Prime ∧
            (n : ℝ) ^ ((1 : ℝ) / 100) ≤ ((halfShift a p).minFac : ℝ) ∧
            (p : ℤ) ≡ c [ZMOD N]}.ncard : ℝ) := by
  classical
  obtain ⟨A₀, hA₀, hros⟩ := LarsenShiftedCarmichael.p246p_rosser
  obtain ⟨K, hK2, hloc⟩ := LarsenShiftedCarmichael.p246p_locprod
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c₂ : ℝ := 25 * Real.log 2 / (4 * (1 + K / Real.log 2)) with hc₂
  have hK0 : 0 < 1 + K / Real.log 2 := by positivity
  have hc₂0 : 0 < c₂ := by positivity
  refine ⟨c₂ / 2, by positivity, ?_⟩
  intro a ha N c hN hc hca
  have hbv := LarsenShiftedCarmichael.p246p_bvsum a ha N c hN hc hca
  have hφN : (0 : ℝ) < Nat.totient N := by exact_mod_cast Nat.totient_pos.2 hN
  set M : ℝ := 4 * A₀ * Real.exp (Real.sqrt K) with hM
  have hM0 : 0 < M := by positivity
  set L₀ : ℝ := max (max (20 * 5 ^ 13) (20 * M ^ 3)) (max (2 * Nat.totient N / c₂) 100) with hL₀
  have hev : ∀ᶠ n : ℕ in atTop, L₀ ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop L₀
  filter_upwards [hbv, hev] with n hbvn hn
  have hL1 : 20 * 5 ^ 13 ≤ Real.log n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hL2 : 20 * M ^ 3 ≤ Real.log n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hL3 : 2 * Nat.totient N / c₂ ≤ Real.log n :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hL4 : 100 ≤ Real.log n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hlogn : 0 < Real.log n := by linarith
  have hn1 : (1 : ℝ) < n := by
    by_contra h; push_neg at h
    have : Real.log n ≤ 0 := Real.log_nonpos (Nat.cast_nonneg _) h
    linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hn5 : 5 ≤ n := by
    by_contra h; push_neg at h
    have : (n : ℝ) ≤ 5 := by exact_mod_cast h.le
    have : Real.log n ≤ Real.log 5 := Real.log_le_log hn0 this
    have : Real.log 5 < 5 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have := Real.add_one_le_exp (5 : ℝ); linarith
    linarith
  have hn5r : (5 : ℝ) ≤ n := by exact_mod_cast hn5
  -- the level `D` and the sieving limit `z`
  set u : ℝ := (n : ℝ) ^ ((1 : ℝ) / 20) with hu
  have hlu : Real.log u = Real.log n / 20 := by rw [hu, Real.log_rpow hn0]; ring
  have hu2 : 2 ≤ u := by
    by_contra h; push_neg at h
    have hu0 : 0 < u := by positivity
    have : Real.log u < Real.log 2 := Real.log_lt_log hu0 h
    have : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9; linarith
    linarith
  set D : ℕ := ⌈u⌉₊ with hD
  have hDu : u ≤ D := Nat.le_ceil u
  have hD2 : 2 ≤ D := by
    have : (2 : ℝ) ≤ D := le_trans hu2 hDu
    exact_mod_cast this
  have hD0 : (0 : ℝ) < D := by linarith
  have hDn : (D : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 10) := by
    have h1 : (D : ℝ) < u + 1 := Nat.ceil_lt_add_one (by linarith)
    have h2 : (n : ℝ) ^ ((1 : ℝ) / 10) = u ^ 2 := by
      rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
    rw [h2]
    have h3 := mul_nonneg (sub_nonneg.2 hu2) (by linarith : (0 : ℝ) ≤ u + 1)
    have h4 : u + 1 ≤ u ^ 2 := by ring_nf at h3 ⊢; linarith
    linarith
  have hlD1 : Real.log n / 20 ≤ Real.log D := by rw [← hlu]; exact Real.log_le_log (by linarith) hDu
  have hlD2 : Real.log D ≤ Real.log n / 10 := by
    have := Real.log_le_log hD0 hDn
    rw [Real.log_rpow hn0] at this; linarith
  set z : ℝ := (D : ℝ) ^ ((1 : ℝ) / 5) with hz
  have hlz : Real.log z = Real.log D / 5 := by rw [hz, Real.log_rpow hD0]; ring
  have hlD0 : 0 < Real.log D := by linarith
  have ht5 : Real.log D / Real.log z = 5 := by rw [hlz]; field_simp
  have hzn : (n : ℝ) ^ ((1 : ℝ) / 100) ≤ z := by
    have h1 : u ^ ((1 : ℝ) / 5) ≤ z := Real.rpow_le_rpow (by positivity) hDu (by norm_num)
    have h2 : u ^ ((1 : ℝ) / 5) = (n : ℝ) ^ ((1 : ℝ) / 100) := by
      rw [hu, ← Real.rpow_mul hn0.le]; norm_num
    linarith
  have hn100 : 1 < (n : ℝ) ^ ((1 : ℝ) / 100) := Real.one_lt_rpow hn1 (by norm_num)
  have hz1 : 1 < z := lt_of_lt_of_le hn100 hzn
  have hz2 : 2 ≤ z := by
    have : 2 ≤ (n : ℝ) ^ ((1 : ℝ) / 100) := by
      have h1 : Real.log 2 < Real.log ((n : ℝ) ^ ((1 : ℝ) / 100)) := by
        rw [Real.log_rpow hn0]
        have := Real.log_two_lt_d9; linarith
      exact (Real.log_lt_log_iff (by norm_num) (by positivity)).1 h1 |>.le
    linarith
  -- the sieving primes and the sieve
  set Q := (Finset.range ⌈z⌉₊).filter (fun q : ℕ => q.Prime ∧ (q : ℝ) < z ∧ ¬ q ∣ N) with hQ
  have hQp : ∀ q ∈ Q, q.Prime := fun q hq => (mem_filter.1 hq).2.1
  set P := ∏ q ∈ Q, q with hP
  have hPsq : Squarefree P := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro x hx y hy hxy
      exact Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes (hQp x hx) (hQp y hy)).2 hxy)
    · intro i hi; exact (Nat.prime_iff.1 (hQp i hi)).squarefree
  have hPf : P.primeFactors = Q := Nat.primeFactors_prod hQp
  set νL : ℕ → ℝ := fun q => if q = 2 then (1 / 2 : ℝ) else 1 / ((q : ℝ) - 1) with hνL
  have hνp : ∀ q : ℕ, q.Prime → 0 < νL q ∧ νL q < 1 := by
    intro q hq
    simp only [hνL]
    split_ifs with h2
    · norm_num
    · have : (3 : ℝ) ≤ q := by
        have := hq.two_le; exact_mod_cast (by omega : 3 ≤ q)
      constructor
      · apply div_pos one_pos; linarith
      · rw [div_lt_one (by linarith)]; linarith
  have hnu_prime : ∀ q : ℕ, q.Prime → ArithmeticFunction.prodPrimeFactors νL q = νL q := by
    intro q hq
    rw [ArithmeticFunction.prodPrimeFactors_apply hq.ne_zero, Nat.Prime.primeFactors hq, prod_singleton]
  set X : ℝ := ((∫ t in (2 : ℝ)..((2 * n - 1 : ℕ) : ℝ), 1 / Real.log t) -
      ∫ t in (2 : ℝ)..((n - 1 : ℕ) : ℝ), 1 / Real.log t) / (Nat.totient N : ℝ) with hX
  have hXlo : (n : ℝ) / (2 * Real.log n * Nat.totient N) ≤ X := by
    have h1 := li_diff n (by omega)
    have h2 : Real.log (2 * n) ≤ 2 * Real.log n := by
      rw [Real.log_mul (by norm_num) hn0.ne']
      have : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by linarith)
      linarith
    have h3 : (n : ℝ) / (2 * Real.log n) ≤ (n : ℝ) / Real.log (2 * n) :=
      div_le_div_of_nonneg_left hn0.le (Real.log_pos (by linarith)) h2
    have h4 := le_trans h3 h1
    rw [hX]
    calc (n : ℝ) / (2 * Real.log n * Nat.totient N) = (n : ℝ) / (2 * Real.log n) / Nat.totient N := by
          rw [div_div]
      _ ≤ _ := div_le_div_of_nonneg_right h4 hφN.le
  have hX0 : 0 ≤ X := le_trans (by positivity) hXlo
  set base := (Finset.Ico n (2 * n)).filter (fun p : ℕ => p.Prime ∧ (p : ℤ) ≡ c [ZMOD N]) with hbase
  let S : BoundingSieve := {
    support := base.image (halfShift a)
    prodPrimes := P
    prodPrimes_squarefree := hPsq
    weights := fun _ => 1
    weights_nonneg := fun _ => zero_le_one
    totalMass := X
    nu := ArithmeticFunction.prodPrimeFactors νL
    nu_mult := ArithmeticFunction.IsMultiplicative.prodPrimeFactors νL
    nu_pos_of_prime := fun q hq _ => by rw [hnu_prime q hq]; exact (hνp q hq).1
    nu_lt_one_of_prime := fun q hq _ => by rw [hnu_prime q hq]; exact (hνp q hq).2 }
  have hSnu : ∀ p ∈ P.primeFactors, S.nu p = νL p :=
    fun p hp => hnu_prime p (Nat.prime_of_mem_primeFactors hp)
  have hSloc : MathlibNt.SieveTheory.SwitchingPrinciple.HasDimensionOneLocalProductBound S K := by
    intro z₁ z₂ h1 h2
    have := hloc P.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp) z₁ z₂ h1 h2
    refine le_trans (le_of_eq ?_) this
    apply prod_congr rfl
    intro p hp
    rw [hSnu p (mem_filter.1 hp).1]
  have hpz : ∀ p ∈ S.prodPrimes.primeFactors, (p : ℝ) < z := by
    intro p hp
    have hp' : p ∈ Q := by rw [← hPf]; exact hp
    exact (mem_filter.1 hp').2.2.1
  have hlogD13 : (Real.log D / Real.log z) ^ 13 ≤ Real.log D := by rw [ht5]; linarith
  have hlogDe : Real.exp 1 ≤ Real.log D := by
    have := Real.exp_one_lt_d9; linarith
  have key := hros S K hX0 hK2 hSloc D z hD2 hz1 hpz (by rw [ht5]; norm_num) hlogD13 hlogDe
  rw [ht5] at key
  -- the error term of the sieve
  have herr : A₀ * Real.exp (Real.sqrt K) * Real.log D ^ (-(1 / 3 : ℝ)) ≤ 1 / 4 := by
    have hM3 : M ^ 3 ≤ Real.log D := by linarith
    have e : (M ^ 3) ^ ((1 : ℝ) / 3) = M := by
      rw [show ((1 : ℝ) / 3) = ((3 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.pow_rpow_inv_natCast hM0.le (by norm_num)
    have h13 : M ≤ Real.log D ^ ((1 : ℝ) / 3) := by
      calc M = (M ^ 3) ^ ((1 : ℝ) / 3) := e.symm
        _ ≤ Real.log D ^ ((1 : ℝ) / 3) := Real.rpow_le_rpow (by positivity) hM3 (by norm_num)
    have hpos : 0 < Real.log D ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hlD0 _
    rw [Real.rpow_neg hlD0.le, ← div_eq_mul_inv, div_le_iff₀ hpos]
    rw [hM] at h13
    linarith
  -- the main term
  have hVeq : AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S = ∏ p ∈ Q, (1 - νL p) := by
    unfold AnalyticNumberTheory.Sieve.sieveProductPrimeFactors
    show ∏ p ∈ P.primeFactors, (1 - S.nu p) = _
    rw [hPf]
    apply prod_congr rfl
    intro p hp
    rw [hnu_prime p (hQp p hp)]
  set V := AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S with hV
  have hVpos : 0 < V := by
    rw [hVeq]; apply prod_pos; intro p hp; linarith [(hνp p (hQp p hp)).2]
  have hlz0 : 0 < Real.log z := Real.log_pos hz1
  have hVlo : Real.log 2 / ((1 + K / Real.log 2) * Real.log z) ≤ V := by
    have h := hloc Q hQp 2 z le_rfl hz2
    have hfilt : Q.filter (fun p : ℕ => (2 : ℝ) ≤ p ∧ (p : ℝ) < z) = Q := by
      apply filter_eq_self.2
      intro p hp
      exact ⟨by exact_mod_cast (hQp p hp).two_le, (mem_filter.1 hp).2.2.1⟩
    rw [hfilt, prod_inv_distrib] at h
    have h' : (∏ p ∈ Q, (1 - νL p))⁻¹ ≤ Real.log z / Real.log 2 * (1 + K / Real.log 2) := h
    rw [← hVeq] at h'
    rw [inv_le_comm₀ hVpos (by positivity)] at h'
    calc Real.log 2 / ((1 + K / Real.log 2) * Real.log z)
        = (Real.log z / Real.log 2 * (1 + K / Real.log 2))⁻¹ := by field_simp
      _ ≤ V := h'
  -- the sifted sum is at most the count
  have hsift : S.siftedSum ≤ ({p : ℕ | n ≤ p ∧ p < 2 * n ∧ p.Prime ∧
      (n : ℝ) ^ ((1 : ℝ) / 100) ≤ ((halfShift a p).minFac : ℝ) ∧ (p : ℤ) ≡ c [ZMOD N]}.ncard : ℝ) := by
    have h1 : S.siftedSum = (((base.image (halfShift a)).filter (fun m => Nat.Coprime P m)).card : ℝ) := by
      show (∑ d ∈ base.image (halfShift a), if Nat.Coprime P d then (1 : ℝ) else 0) = _
      rw [sum_boole]
    rw [h1]
    set S0 := (Finset.Ico n (2 * n)).filter (fun p : ℕ => p.Prime ∧
      (n : ℝ) ^ ((1 : ℝ) / 100) ≤ ((halfShift a p).minFac : ℝ) ∧ (p : ℤ) ≡ c [ZMOD N]) with hS0
    have hset : {p : ℕ | n ≤ p ∧ p < 2 * n ∧ p.Prime ∧
        (n : ℝ) ^ ((1 : ℝ) / 100) ≤ ((halfShift a p).minFac : ℝ) ∧ (p : ℤ) ≡ c [ZMOD N]} = ↑S0 := by
      ext p
      rw [Finset.mem_coe, hS0, Finset.mem_filter, Finset.mem_Ico, Set.mem_setOf_eq]
      tauto
    rw [hset, Set.ncard_coe_finset]
    have hsub : (base.image (halfShift a)).filter (fun m => Nat.Coprime P m) ⊆ S0.image (halfShift a) := by
      intro m hm
      rw [mem_filter, mem_image] at hm
      obtain ⟨⟨p, hp, rfl⟩, hcop⟩ := hm
      rw [mem_image]
      refine ⟨p, ?_, rfl⟩
      rw [hbase, mem_filter, mem_Ico] at hp
      rw [hS0, mem_filter, mem_Ico]
      refine ⟨hp.1, hp.2.1, ?_, hp.2.2⟩
      have hp3 : 3 ≤ p := by omega
      have he := half_eq a ha p hp.2.1 hp3
      have hm2 : 2 ≤ halfShift a p := by
        have h1 : (n : ℤ) ≤ p := by exact_mod_cast hp.1.1
        have h2 : (5 : ℤ) ≤ n := by exact_mod_cast hn5
        have : (2 : ℤ) ≤ halfShift a p := by rcases ha with rfl | rfl <;> omega
        exact_mod_cast this
      by_contra hlt
      push_neg at hlt
      have hq : (halfShift a p).minFac.Prime := Nat.minFac_prime (by omega)
      have hqm : (halfShift a p).minFac ∣ halfShift a p := Nat.minFac_dvd _
      have hqN := not_dvd_N a c N hca p (halfShift a p) _ he hp.2.2 hq hqm
      have hqz : ((halfShift a p).minFac : ℝ) < z := lt_of_lt_of_le hlt hzn
      have hqQ : (halfShift a p).minFac ∈ Q := by
        rw [hQ, mem_filter, mem_range]
        exact ⟨Nat.lt_ceil.2 hqz, hq, hqz, hqN⟩
      have hqP : (halfShift a p).minFac ∣ P := Finset.dvd_prod_of_mem _ hqQ
      have hc1 := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left hqP hcop) hqm
      exact hq.one_lt.ne' hc1
    have := le_trans (card_le_card hsub) card_image_le
    exact_mod_cast this
  -- the remainders
  have hmult : ∀ d : ℕ, S.multSum d = (((Finset.Ico n (2 * n)).filter
      (fun p : ℕ => p.Prime ∧ (p : ℤ) ≡ c [ZMOD N] ∧ d ∣ halfShift a p)).card : ℝ) := by
    intro d
    show (∑ m ∈ base.image (halfShift a), if d ∣ m then (1 : ℝ) else 0) = _
    rw [sum_boole, filter_image, card_image_of_injOn]
    · congr 2
      rw [hbase, filter_filter]
      apply filter_congr
      intro p _
      tauto
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [coe_filter, hbase, mem_filter, mem_Ico, Set.mem_setOf_eq] at hp₁ hp₂
      have e1 := half_eq a ha p₁ hp₁.1.2.1 (by omega)
      have e2 := half_eq a ha p₂ hp₂.1.2.1 (by omega)
      have heq' : halfShift a p₁ = halfShift a p₂ := heq
      rw [heq'] at e1
      exact_mod_cast e1.symm.trans e2
  have hrem : ∑ d ∈ S.prodPrimes.divisors.filter (fun d => d < D), |S.rem d| ≤
      (n : ℝ) / Real.log n ^ 3 := by
    have hs : ∀ d ∈ P.divisors.filter (fun d => d < D), Squarefree d ∧ Nat.Coprime d N ∧ d < D := by
      intro d hd
      rw [mem_filter, Nat.mem_divisors] at hd
      refine ⟨hPsq.squarefree_of_dvd hd.1.1, ?_, hd.2⟩
      apply Nat.coprime_of_dvd
      intro k hk hkd hkN
      have hkP : k ∣ P := hkd.trans hd.1.1
      have hkQ : k ∈ Q := by rw [← hPf]; exact Nat.mem_primeFactors.2 ⟨hk, hkP, hPsq.ne_zero⟩
      exact (mem_filter.1 hkQ).2.2.2 hkN
    have hb := hbvn D (P.divisors.filter (fun d => d < D)) hDn hs
    refine le_trans (le_of_eq ?_) hb
    apply sum_congr rfl
    intro d hd
    have hd0 : d ≠ 0 := (hs d hd).1.ne_zero
    congr 1
    show S.multSum d - S.nu d * S.totalMass = _
    rw [hmult d]
    rw [show S.nu d = ∏ q ∈ d.primeFactors, νL q from ArithmeticFunction.prodPrimeFactors_apply hd0]
  -- assembly
  have hf := f5
  set Y : ℝ := (n : ℝ) / (Nat.totient N * Real.log n ^ 2) with hY
  have hY0 : 0 < Y := by positivity
  have hXV : 4 * c₂ * Y ≤ X * V := by
    have hlz2 : Real.log z ≤ Real.log n / 50 := by rw [hlz]; linarith
    have hV1 : Real.log 2 / ((1 + K / Real.log 2) * (Real.log n / 50)) ≤ V := by
      refine le_trans ?_ hVlo
      apply div_le_div_of_nonneg_left hlog2.le (by positivity)
      exact mul_le_mul_of_nonneg_left hlz2 hK0.le
    have hX1 : 0 < (n : ℝ) / (2 * Real.log n * Nat.totient N) := by positivity
    calc 4 * c₂ * Y = (n : ℝ) / (2 * Real.log n * Nat.totient N) *
          (Real.log 2 / ((1 + K / Real.log 2) * (Real.log n / 50))) := by
          rw [hc₂, hY]; field_simp; ring
      _ ≤ X * V := mul_le_mul hXlo hV1 (by positivity) hX0
  have hrem2 : (n : ℝ) / Real.log n ^ 3 ≤ c₂ / 2 * Y := by
    have e : (n : ℝ) / Real.log n ^ 3 = Y * (Nat.totient N / Real.log n) := by
      rw [hY]; field_simp
    rw [e]
    have : (Nat.totient N : ℝ) / Real.log n ≤ c₂ / 2 := by
      rw [div_le_iff₀ hlogn]
      have := hL3
      rw [div_le_iff₀ hc₂0] at this
      linarith
    calc Y * ((Nat.totient N : ℝ) / Real.log n) ≤ Y * (c₂ / 2) := mul_le_mul_of_nonneg_left this hY0.le
      _ = c₂ / 2 * Y := mul_comm _ _
  have hfe : 1 / 4 ≤ MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne.jr1965f 5 -
      A₀ * Real.exp (Real.sqrt K) * Real.log D ^ (-(1 / 3 : ℝ)) := by linarith
  have hXV0 : 0 ≤ X * V := by positivity
  have hmain : X * V / 4 ≤ X * V * (MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne.jr1965f 5 -
      A₀ * Real.exp (Real.sqrt K) * Real.log D ^ (-(1 / 3 : ℝ))) := by
    calc X * V / 4 = X * V * (1 / 4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hfe hXV0
  have hkey : X * V * (MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne.jr1965f 5 -
      A₀ * Real.exp (Real.sqrt K) * Real.log D ^ (-(1 / 3 : ℝ))) -
      ∑ d ∈ S.prodPrimes.divisors.filter (fun d => d < D), |S.rem d| ≤ S.siftedSum := key
  linarith
