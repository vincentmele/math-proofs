/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichael.p186cu_main`, Prove2Me theorem 6d514d97-15dc-5adb-823b-dd3fab456602
  https://prove2.me/theorems/6d514d97-15dc-5adb-823b-dd3fab456602
Submission 80198531-5dbc-455e-b276-faf0c3e6b24d by vincentmele,
  submitted 2026-12-23 07:16 UTC, accepted 2026-12-23 07:17 UTC.
Statement by vincentmele, published 2026-12-23 07:12 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 07:17 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichael_p186cu_main`;
  9 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Theorems.Thm_ABCarmichael_h_weight_lemma
open Real Filter
open scoped Topology

namespace ABCarmichael


private theorem p186cu_BVmulti (Qs : Finset ℕ) (Lf tf : ℕ → ℕ) (g : ℕ → ℕ → ℝ) (hg : ∀ q v, 0 ≤ g q v)
    (B : ℝ) (K : ℕ)
    (hB : ∀ v : ℕ → ℕ, (∀ q, Nat.Coprime (v q) q) → ∑ q ∈ Qs, g q (v q) ≤ B) :
    ∀ S : Finset ℕ, (∀ m ∈ S, Lf m ∈ Qs) → (∀ m ∈ S, Nat.Coprime (tf m) (Lf m)) →
      (∀ q, (S.filter (fun m => Lf m = q)).card ≤ K) →
      ∑ m ∈ S, g (Lf m) (tf m) ≤ K * B := by
  induction K with
  | zero =>
    intro S _ _ hK
    have : S = ∅ := by
      by_contra hne
      obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have := hK (Lf m)
      have h2 : 0 < (S.filter (fun m' => Lf m' = Lf m)).card :=
        Finset.card_pos.mpr ⟨m, by simp [hm]⟩
      omega
    simp [this]
  | succ K ih =>
    intro S hL ht hK
    classical
    let rep : ℕ → ℕ := fun q => if h : ∃ m ∈ S, Lf m = q then h.choose else 0
    have hrep : ∀ q, (∃ m ∈ S, Lf m = q) → rep q ∈ S ∧ Lf (rep q) = q := by
      intro q h
      simp only [rep, dif_pos h]
      exact h.choose_spec
    let v : ℕ → ℕ := fun q => if h : ∃ m ∈ S, Lf m = q then tf (rep q) else 1
    have hv : ∀ q, Nat.Coprime (v q) q := by
      intro q
      by_cases h : ∃ m ∈ S, Lf m = q
      · simp only [v, dif_pos h]
        have := hrep q h
        have h2 := ht _ this.1
        rwa [this.2] at h2
      · simp only [v, dif_neg h]; exact Nat.coprime_one_left _
    set R : Finset ℕ := (S.image Lf).image rep with hR
    have hRS : R ⊆ S := by
      intro m hm
      rw [hR, Finset.mem_image] at hm
      obtain ⟨q, hq, rfl⟩ := hm
      rw [Finset.mem_image] at hq
      obtain ⟨m', hm', rfl⟩ := hq
      exact (hrep _ ⟨m', hm', rfl⟩).1
    have hinj : Set.InjOn rep ((S.image Lf : Finset ℕ) : Set ℕ) := by
      intro q1 h1 q2 h2 he
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at h1 h2
      obtain ⟨m1, hm1, rfl⟩ := h1
      obtain ⟨m2, hm2, rfl⟩ := h2
      have e1 := (hrep _ ⟨m1, hm1, rfl⟩).2
      have e2 := (hrep _ ⟨m2, hm2, rfl⟩).2
      rw [← e1, ← e2, he]
    have hsumR : ∑ m ∈ R, g (Lf m) (tf m) ≤ B := by
      rw [hR, Finset.sum_image hinj]
      have : ∑ q ∈ S.image Lf, g (Lf (rep q)) (tf (rep q)) = ∑ q ∈ S.image Lf, g q (v q) := by
        apply Finset.sum_congr rfl
        intro q hq
        rw [Finset.mem_image] at hq
        obtain ⟨m', hm', rfl⟩ := hq
        have h := hrep _ ⟨m', hm', rfl⟩
        simp only [v, dif_pos (⟨m', hm', rfl⟩ : ∃ m ∈ S, Lf m = Lf m')]
        rw [h.2]
      rw [this]
      calc ∑ q ∈ S.image Lf, g q (v q) ≤ ∑ q ∈ Qs, g q (v q) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro q hq
              rw [Finset.mem_image] at hq
              obtain ⟨m', hm', rfl⟩ := hq
              exact hL _ hm'
            · intro q _ _; exact hg _ _
        _ ≤ B := hB v hv
    have hS' : ∀ q, ((S \ R).filter (fun m => Lf m = q)).card ≤ K := by
      intro q
      by_cases h : ∃ m ∈ S, Lf m = q
      · have hr := hrep q h
        have hsub : (S \ R).filter (fun m => Lf m = q) ⊆ (S.filter (fun m => Lf m = q)).erase (rep q) := by
          intro m hm
          simp only [Finset.mem_filter, Finset.mem_sdiff] at hm
          simp only [Finset.mem_erase, Finset.mem_filter]
          refine ⟨?_, hm.1.1, hm.2⟩
          intro hmq
          apply hm.1.2
          rw [hR, Finset.mem_image]
          exact ⟨Lf m, Finset.mem_image.mpr ⟨m, hm.1.1, rfl⟩, by rw [hm.2, hmq]⟩
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (by simp [hr.1, hr.2])] at h1
        have := hK q
        omega
      · have : (S \ R).filter (fun m => Lf m = q) = ∅ := by
          ext m
          simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.notMem_empty, iff_false]
          rintro ⟨⟨hm, _⟩, hq⟩
          exact h ⟨m, hm, hq⟩
        rw [this]; simp
    have h2 := ih (S \ R) (fun m hm => hL m (Finset.mem_sdiff.mp hm).1)
      (fun m hm => ht m (Finset.mem_sdiff.mp hm).1) hS'
    have hsplit := Finset.sum_sdiff (f := fun m => g (Lf m) (tf m)) hRS
    push_cast
    linarith



private lemma p186cu_swap (c : ℕ) (a r : ℤ) (k₁ : ℕ) (I P : Finset ℕ) :
    ∑ p ∈ P, (((I.filter (fun m : ℕ => (m : ℤ) ∣ (c : ℤ) * p - a)).card : ℕ) : ℝ) =
      ∑ m ∈ I, (((P.filter (fun p : ℕ => (m : ℤ) ∣ (c : ℤ) * p - a)).card : ℕ) : ℝ) := by
  simp_rw [Finset.card_filter]
  push_cast
  exact Finset.sum_comm

private lemma p186cu_pt (c : ℕ) (a r : ℤ) (k₁ m L v : ℕ) (x X0 : ℝ) (hx : 0 ≤ x) (hX : X0 ≤ x)
    (hiff : ∀ p : ℕ, p.Prime → X0 < p →
      (((p : ℤ) ≡ r [ZMOD k₁] ∧ (m : ℤ) ∣ (c : ℤ) * p - a) ↔ p ≡ v [MOD L])) :
    ((∫ t in (2 : ℝ)..(2 * x), 1 / Real.log t) - (∫ t in (2 : ℝ)..x, 1 / Real.log t)) /
        (Nat.totient L : ℝ) -
      |(((Finset.range (⌊2 * x⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ p ≡ v [MOD L])).card : ℝ) -
          (∫ t in (2 : ℝ)..(2 * x), 1 / Real.log t) / (Nat.totient L : ℝ)| -
      |(((Finset.range (⌊x⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ p ≡ v [MOD L])).card : ℝ) -
          (∫ t in (2 : ℝ)..x, 1 / Real.log t) / (Nat.totient L : ℝ)| ≤
      (((((Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ (p : ℤ) ≡ r [ZMOD k₁])).filter
          (fun p : ℕ => (m : ℤ) ∣ (c : ℤ) * p - a)).card : ℕ) : ℝ) := by
  have hle : ⌊x⌋₊ ≤ ⌊2 * x⌋₊ := Nat.floor_le_floor (by linarith)
  have h1 : ((((Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ (p : ℤ) ≡ r [ZMOD k₁])).filter
          (fun p : ℕ => (m : ℤ) ∣ (c : ℤ) * p - a)) ) =
      (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ p ≡ v [MOD L]) := by
    rw [Finset.filter_filter]
    apply Finset.filter_congr
    intro p hp
    rw [Finset.mem_Ioc] at hp
    have hpx : x < p := by
      have := Nat.lt_floor_add_one x
      have h2 : (⌊x⌋₊ : ℝ) + 1 ≤ p := by exact_mod_cast hp.1
      linarith
    constructor
    · rintro ⟨⟨hp1, hp2⟩, hp3⟩
      exact ⟨hp1, (hiff p hp1 (by linarith)).mp ⟨hp2, hp3⟩⟩
    · rintro ⟨hp1, hp2⟩
      obtain ⟨h3, h4⟩ := (hiff p hp1 (by linarith)).mpr hp2
      exact ⟨⟨hp1, h3⟩, h4⟩
  have h2 : ((Finset.range (⌊2 * x⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ p ≡ v [MOD L])).card =
      ((Finset.range (⌊x⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ p ≡ v [MOD L])).card +
      ((Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ p ≡ v [MOD L])).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext p
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_range, Finset.mem_Ioc]
      constructor
      · rintro ⟨hp, hq⟩
        by_cases h : p < ⌊x⌋₊ + 1
        · exact Or.inl ⟨h, hq⟩
        · exact Or.inr ⟨⟨by omega, by omega⟩, hq⟩
      · rintro (⟨hp, hq⟩ | ⟨⟨hp1, hp2⟩, hq⟩)
        · exact ⟨by omega, hq⟩
        · exact ⟨by omega, hq⟩
    · rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc] at hp1 hp2
      omega
  rw [h1]
  have h3 : (((Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ p ≡ v [MOD L])).card : ℝ) =
      (((Finset.range (⌊2 * x⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ p ≡ v [MOD L])).card : ℝ) -
      (((Finset.range (⌊x⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ p ≡ v [MOD L])).card : ℝ) := by
    rw [h2]; push_cast; ring
  rw [h3]
  set A := (((Finset.range (⌊2 * x⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ p ≡ v [MOD L])).card : ℝ)
  set B := (((Finset.range (⌊x⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ p ≡ v [MOD L])).card : ℝ)
  set I2 := ∫ t in (2 : ℝ)..(2 * x), 1 / Real.log t
  set I1 := ∫ t in (2 : ℝ)..x, 1 / Real.log t
  have e1 := neg_abs_le (A - I2 / (Nat.totient L : ℝ))
  have e2 := le_abs_self (B - I1 / (Nat.totient L : ℝ))
  have : (I2 - I1) / (Nat.totient L : ℝ) = I2 / (Nat.totient L : ℝ) - I1 / (Nat.totient L : ℝ) := sub_div _ _ _
  rw [this]
  linarith [abs_nonneg (A - I2 / (Nat.totient L : ℝ)), abs_nonneg (B - I1 / (Nat.totient L : ℝ)),
    neg_abs_le (B - I1 / (Nat.totient L : ℝ)), le_abs_self (A - I2 / (Nat.totient L : ℝ))]



private lemma p186cu_Pi (x : ℝ) (hx : 2 ≤ x) :
    x / (2 * Real.log x) ≤
      (∫ t in (2 : ℝ)..(2 * x), 1 / Real.log t) - (∫ t in (2 : ℝ)..x, 1 / Real.log t) := by
  have hcont : ContinuousOn (fun t : ℝ => 1 / Real.log t) (Set.Ici 2) := by
    apply ContinuousOn.div continuousOn_const
    · exact Real.continuousOn_log.mono (fun t ht => by
        simp only [Set.mem_Ici] at ht; simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith)
    · intro t ht
      simp only [Set.mem_Ici] at ht
      exact (Real.log_pos (by linarith)).ne'
  have hi : ∀ u : ℝ, 2 ≤ u → IntervalIntegrable (fun t : ℝ => 1 / Real.log t) MeasureTheory.volume 2 u := by
    intro u hu
    apply ContinuousOn.intervalIntegrable
    apply hcont.mono
    intro t ht
    rw [Set.uIcc_of_le hu] at ht
    exact ht.1
  have hi2 : IntervalIntegrable (fun t : ℝ => 1 / Real.log t) MeasureTheory.volume x (2 * x) := by
    apply ContinuousOn.intervalIntegrable
    apply hcont.mono
    intro t ht
    rw [Set.uIcc_of_le (by linarith)] at ht
    exact le_trans hx ht.1
  rw [intervalIntegral.integral_interval_sub_left (hi _ (by linarith)) (hi x hx)]
  have hlog2 : Real.log (2 * x) ≤ 2 * Real.log x := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    have : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
    linarith
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  have hmono : ∫ t in x..(2 * x), 1 / Real.log (2 * x) ≤ ∫ t in x..(2 * x), 1 / Real.log t := by
    apply intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hi2
    intro t ht
    have h1 : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
    exact one_div_le_one_div_of_le h1 (Real.log_le_log (by linarith [ht.1]) ht.2)
  refine le_trans ?_ hmono
  rw [intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  have : (2 * x - x) * (1 / Real.log (2 * x)) = x / Real.log (2 * x) := by ring
  rw [this]
  exact div_le_div_of_nonneg_left (by linarith) (Real.log_pos (by linarith)) hlog2

private lemma p186cu_HI (c : ℕ) (hc : 1 ≤ c) (a : ℤ) (ha : a ≠ 0) (hca : IsCoprime (c : ℤ) a)
    (k₁ : ℕ) (hk₁ : 1 ≤ k₁) (r : ℤ) (hr : IsCoprime r (k₁ : ℤ)) :
    ∃ κ T : ℝ, 0 < κ ∧ ∀ M : ℝ, T ≤ M → 1 ≤ M →
      κ * Real.log 2 / 2 ≤ ∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, hWeight c a k₁ r m := by
  obtain ⟨κ, γ, C, hκ, -, hb, -⟩ := h_weight_lemma c hc a ha hca k₁ hk₁ r hr
  refine ⟨κ, (4 * |C| / (κ * Real.log 2) + 1) ^ 3, hκ, ?_⟩
  intro M hT hM1
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hM0 : 0 < M := by linarith
  have h1 := hb M hM1
  have h2 := hb (2 * M) (by linarith)
  have hsplit : ∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, hWeight c a k₁ r m =
      (∑ d ∈ Finset.Icc 1 ⌊2 * M⌋₊, hWeight c a k₁ r d) - ∑ d ∈ Finset.Icc 1 ⌊M⌋₊, hWeight c a k₁ r d := by
    have hle : ⌊M⌋₊ ≤ ⌊2 * M⌋₊ := Nat.floor_le_floor (by linarith)
    have e : ∀ n : ℕ, Finset.Icc 1 n = Finset.Ioc 0 n := by
      intro n; ext y; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
    rw [e, e]
    have := Finset.sum_Ioc_consecutive (fun d => hWeight c a k₁ r d) (Nat.zero_le ⌊M⌋₊) hle
    linarith
  rw [hsplit]
  have hlog : Real.log (2 * M) = Real.log 2 + Real.log M := Real.log_mul (by norm_num) hM0.ne'
  have hCnn : 0 ≤ C := by
    have h0 := abs_nonneg (∑ d ∈ Finset.Icc 1 ⌊M⌋₊, hWeight c a k₁ r d - (κ * Real.log M + γ))
    have hp : 0 < M ^ (-(1 : ℝ) / 3) := Real.rpow_pos_of_pos hM0 _
    by_contra hneg
    push_neg at hneg
    nlinarith
  have hpow : (2 * M) ^ (-(1 : ℝ) / 3) ≤ M ^ (-(1 : ℝ) / 3) :=
    Real.rpow_le_rpow_of_nonpos hM0 (by linarith) (by norm_num)
  have hM3 : 4 * C / (κ * Real.log 2) + 1 ≤ M ^ (1 / 3 : ℝ) := by
    have h3 : ((4 * |C| / (κ * Real.log 2) + 1) ^ 3) ^ (1 / 3 : ℝ) ≤ M ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hT (by norm_num)
    have h4 : ((4 * |C| / (κ * Real.log 2) + 1) ^ 3) ^ (1 / 3 : ℝ) = 4 * |C| / (κ * Real.log 2) + 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [h4, abs_of_nonneg hCnn] at h3
    exact h3
  have hs : 0 < M ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hM0 _
  have hneg : M ^ (-(1 : ℝ) / 3) = (M ^ (1 / 3 : ℝ))⁻¹ := by
    rw [← Real.rpow_neg hM0.le]; congr 1; ring
  have hCs : C * M ^ (-(1 : ℝ) / 3) ≤ κ * Real.log 2 / 4 := by
    rw [hneg, ← div_eq_mul_inv, div_le_iff₀ hs]
    have : 4 * C / (κ * Real.log 2) ≤ M ^ (1 / 3 : ℝ) := by linarith
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have hC2 : C * (2 * M) ^ (-(1 : ℝ) / 3) ≤ κ * Real.log 2 / 4 :=
    le_trans (mul_le_mul_of_nonneg_left hpow hCnn) hCs
  rw [abs_le] at h1 h2
  rw [hlog] at h2
  nlinarith [h1.1, h1.2, h2.1, h2.2]


private lemma p186cu_fibre (k₁ : ℕ) (hk₁ : 1 ≤ k₁) (S : Finset ℕ) (q : ℕ) :
    (S.filter (fun m => Nat.lcm m k₁ = q)).card ≤ k₁.divisors.card := by
  apply Finset.card_le_card_of_injOn (fun m => Nat.gcd m k₁)
  · intro m _
    simp only [Finset.mem_coe, Nat.mem_divisors]
    exact ⟨Nat.gcd_dvd_right _ _, by omega⟩
  · intro m hm m' hm' he
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at hm hm'
    have e1 := Nat.gcd_mul_lcm m k₁
    have e2 := Nat.gcd_mul_lcm m' k₁
    simp only at he
    rw [hm.2, he] at e1
    rw [hm'.2] at e2
    have : m * k₁ = m' * k₁ := by rw [← e1, ← e2]
    exact Nat.eq_of_mul_eq_mul_right (by omega) this

private lemma p186cu_mem (η : ℝ) (hη : 0 < η) (hη2 : η < 1 / 2) (k₁ : ℕ) (hk₁ : 1 ≤ k₁) (x Y : ℝ) (hx : 1 < x)
    (hxY : x ≤ Y) (m : ℕ) (hm1 : 1 ≤ m) (hm2 : (m : ℝ) ≤ 2 * (x ^ (1 / 2 - η : ℝ) / (2 * k₁))) :
    Nat.lcm m k₁ ∈ (Finset.range ⌈Y ^ (1 / 2 - η / 2 : ℝ)⌉₊).filter
          (fun q : ℕ => 1 ≤ q ∧ (q : ℝ) < Y ^ (1 / 2 - η / 2 : ℝ)) := by
  have hk : (1 : ℝ) ≤ k₁ := by exact_mod_cast hk₁
  have hl1 : 1 ≤ Nat.lcm m k₁ := Nat.lcm_pos (by omega) (by omega)
  have hle : Nat.lcm m k₁ ≤ m * k₁ := by
    have e := Nat.gcd_mul_lcm m k₁
    have hg : 1 ≤ Nat.gcd m k₁ := Nat.gcd_pos_of_pos_left _ (by omega)
    calc Nat.lcm m k₁ = 1 * Nat.lcm m k₁ := by ring
      _ ≤ Nat.gcd m k₁ * Nat.lcm m k₁ := Nat.mul_le_mul_right _ hg
      _ = m * k₁ := e
  have hlt : (Nat.lcm m k₁ : ℝ) < Y ^ (1 / 2 - η / 2 : ℝ) := by
    have h1 : ((Nat.lcm m k₁ : ℕ) : ℝ) ≤ (m : ℝ) * k₁ := by exact_mod_cast hle
    have h2 : (m : ℝ) * k₁ ≤ x ^ (1 / 2 - η : ℝ) := by
      have := mul_le_mul_of_nonneg_right hm2 (by linarith : (0 : ℝ) ≤ k₁)
      have e : 2 * (x ^ (1 / 2 - η : ℝ) / (2 * k₁)) * k₁ = x ^ (1 / 2 - η : ℝ) := by
        field_simp
      linarith
    have h3 : x ^ (1 / 2 - η : ℝ) < x ^ (1 / 2 - η / 2 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt hx (by linarith)
    have h4 : x ^ (1 / 2 - η / 2 : ℝ) ≤ Y ^ (1 / 2 - η / 2 : ℝ) :=
      Real.rpow_le_rpow (by linarith) hxY (by linarith)
    linarith
  simp only [Finset.mem_filter, Finset.mem_range]
  refine ⟨?_, hl1, hlt⟩
  exact Nat.lt_ceil.mpr hlt

private lemma p186cu_cases (c : ℕ) (hc : 1 ≤ c) (a : ℤ) (ha : a ≠ 0) (hca : IsCoprime (c : ℤ) a)
    (k₁ : ℕ) (hk₁ : 1 ≤ k₁) (r : ℤ) (hr : IsCoprime r (k₁ : ℤ)) :
    ∀ m : ℕ, ∃ v : ℕ, Nat.Coprime v (Nat.lcm m k₁) ∧
      (0 < hWeight c a k₁ r m → 1 ≤ m → ∀ p : ℕ, p.Prime → ((|a| + c + k₁ : ℤ) : ℝ) < p →
        (((p : ℤ) ≡ r [ZMOD k₁] ∧ (m : ℤ) ∣ (c : ℤ) * p - a) ↔ p ≡ v [MOD Nat.lcm m k₁])) := by
  obtain ⟨κ, γ, C, hκ, hA, -⟩ := h_weight_lemma c hc a ha hca k₁ hk₁ r hr
  intro m
  by_cases h : 0 < hWeight c a k₁ r m ∧ 1 ≤ m
  · obtain ⟨t, ht, hiff⟩ := (hA m h.2).1 h.1
    have hL : (0 : ℤ) < (Nat.lcm m k₁ : ℕ) := by
      have : 1 ≤ Nat.lcm m k₁ := Nat.lcm_pos (by omega) (by omega)
      exact_mod_cast this
    have hnn : 0 ≤ t % (Nat.lcm m k₁ : ℕ) := Int.emod_nonneg _ hL.ne'
    refine ⟨(t % (Nat.lcm m k₁ : ℕ)).toNat, ?_, ?_⟩
    · rw [← Nat.isCoprime_iff_coprime, Int.toNat_of_nonneg hnn]
      have : t % (Nat.lcm m k₁ : ℕ) = t + (Nat.lcm m k₁ : ℤ) * (-(t / (Nat.lcm m k₁ : ℕ))) := by
        rw [Int.emod_def]; ring
      rw [this]
      exact ht.add_mul_left_left _
    · intro _ _ p hp hpX
      have hX : (|a| + c + k₁ : ℤ) < p := by exact_mod_cast hpX
      rw [hiff p hp hX]
      have e : (((t % (Nat.lcm m k₁ : ℕ)).toNat : ℕ) : ℤ) = t % (Nat.lcm m k₁ : ℕ) := Int.toNat_of_nonneg hnn
      rw [← Int.natCast_modEq_iff, e]
      exact ⟨fun h => h.trans (Int.mod_modEq _ _).symm, fun h => h.trans (Int.mod_modEq _ _)⟩
  · exact ⟨1, Nat.coprime_one_left _, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩

private theorem p186cu_main_aux (c : ℕ) (hc : 1 ≤ c) (a : ℤ) (ha : a ≠ 0) (hca : IsCoprime (c : ℤ) a)
    (k₁ : ℕ) (hk₁ : 1 ≤ k₁) (r : ℤ) (hr : IsCoprime r (k₁ : ℤ)) (η : ℝ) (hη : 0 < η) (hη2 : η < 1 / 2) (C : ℝ)
    (hBV : ∀ Y : ℝ, 2 ≤ Y → ∀ v : ℕ → ℕ, (∀ q, Nat.Coprime (v q) q) →
      ∑ q ∈ (Finset.range ⌈Y ^ (1 / 2 - η / 2)⌉₊).filter
          (fun q : ℕ => 1 ≤ q ∧ (q : ℝ) < Y ^ (1 / 2 - η / 2)),
        |(((Finset.range (⌊Y⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ p ≡ v q [MOD q])).card : ℝ) -
          (∫ t in (2 : ℝ)..Y, 1 / Real.log t) / (Nat.totient q : ℝ)| ≤
        C * (Y * Real.log Y ^ (-2 : ℝ)))
    (M : ℝ → ℝ) (hM : ∀ x, M x = x ^ (1 / 2 - η : ℝ) / (2 * k₁)) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ x : ℝ in atTop,
      c₀ * x / Real.log x ≤
        ∑ p ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ (p : ℤ) ≡ r [ZMOD k₁]),
          (((Finset.Ioc ⌊M x⌋₊ ⌊2 * M x⌋₊).filter
            (fun m : ℕ => (m : ℤ) ∣ (c : ℤ) * p - a)).card : ℝ) := by
  obtain ⟨κ, T, hκ, hHI⟩ := p186cu_HI c hc a ha hca k₁ hk₁ r hr
  choose v hvc hvi using p186cu_cases c hc a ha hca k₁ hk₁ r hr
  refine ⟨κ * Real.log 2 / 8, by positivity, ?_⟩
  have hθ : 0 < 1 / 2 - η := by linarith
  have hMev : ∀ᶠ x : ℝ in atTop, max T 1 ≤ M x := by
    have h1 : Tendsto M atTop atTop := by
      have : M = fun x : ℝ => x ^ (1 / 2 - η : ℝ) / (2 * k₁) := funext hM
      rw [this]
      have hk : (0 : ℝ) < 2 * k₁ := by
        have : (1 : ℝ) ≤ k₁ := by exact_mod_cast hk₁
        linarith
      exact (tendsto_rpow_atTop hθ).atTop_div_const hk
    exact h1.eventually_ge_atTop _
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set K : ℕ := k₁.divisors.card with hK
  filter_upwards [hMev, eventually_ge_atTop (max 2 ((|a| + c + k₁ : ℤ) : ℝ)),
    eventually_ge_atTop (Real.exp (24 * K * |C| / (κ * Real.log 2)))] with x hMx hx2 hxe
  have hx2' : 2 ≤ x := le_trans (le_max_left _ _) hx2
  have hxX : ((|a| + c + k₁ : ℤ) : ℝ) ≤ x := le_trans (le_max_right _ _) hx2
  have hx1 : 1 < x := by linarith
  have hlx : 0 < Real.log x := Real.log_pos hx1
  have hxpos : 0 < x := by linarith
  have hlxL : 24 * K * |C| / (κ * Real.log 2) ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).mpr hxe
  have hMT : T ≤ M x := le_trans (le_max_left _ _) hMx
  have hM1 : 1 ≤ M x := le_trans (le_max_right _ _) hMx
  have hI := hHI (M x) hMT hM1
  set I : Finset ℕ := Finset.Ioc ⌊M x⌋₊ ⌊2 * M x⌋₊ with hIdef
  set P : Finset ℕ := (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ (p : ℤ) ≡ r [ZMOD k₁]) with hP
  rw [p186cu_swap c a r k₁ I P]
  set Pi : ℝ := (∫ t in (2 : ℝ)..(2 * x), 1 / Real.log t) - (∫ t in (2 : ℝ)..x, 1 / Real.log t) with hPi
  have hPi1 := p186cu_Pi x hx2'
  have hPipos : 0 ≤ Pi := le_trans (by positivity) hPi1
  have hmI : ∀ m ∈ I, 1 ≤ m ∧ (m : ℝ) ≤ 2 * (x ^ (1 / 2 - η : ℝ) / (2 * k₁)) := by
    intro m hm
    rw [hIdef, Finset.mem_Ioc] at hm
    refine ⟨by omega, ?_⟩
    have h1 : (m : ℝ) ≤ ⌊2 * M x⌋₊ := by exact_mod_cast hm.2
    have h2 : (⌊2 * M x⌋₊ : ℝ) ≤ 2 * M x := Nat.floor_le (by linarith)
    calc (m : ℝ) ≤ 2 * M x := h1.trans h2
      _ = _ := by rw [hM x]
  -- BV at Y = x and Y = 2x
  have hBVY : ∀ Y : ℝ, x ≤ Y → 2 ≤ Y →
      ∑ m ∈ I, |(((Finset.range (⌊Y⌋₊ + 1)).filter
          (fun p : ℕ => p.Prime ∧ p ≡ v m [MOD Nat.lcm m k₁])).card : ℝ) -
        (∫ t in (2 : ℝ)..Y, 1 / Real.log t) / (Nat.totient (Nat.lcm m k₁) : ℝ)| ≤
        K * (C * (Y * Real.log Y ^ (-2 : ℝ))) := by
    intro Y hxY hY2
    exact p186cu_BVmulti _ (fun m => Nat.lcm m k₁) v
      (fun q w => |(((Finset.range (⌊Y⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ p ≡ w [MOD q])).card : ℝ) -
        (∫ t in (2 : ℝ)..Y, 1 / Real.log t) / (Nat.totient q : ℝ)|)
      (fun _ _ => abs_nonneg _) _ K (fun w hw => hBV Y hY2 w hw) I
      (fun m hm => p186cu_mem η hη hη2 k₁ hk₁ x Y hx1 hxY m (hmI m hm).1 (hmI m hm).2)
      (fun m _ => hvc m) (fun q => p186cu_fibre k₁ hk₁ I q)
  have hB1 := hBVY x le_rfl hx2'
  have hB2 := hBVY (2 * x) (by linarith) (by linarith)
  -- per-m lower bound
  have hper : ∀ m ∈ I,
      Pi * hWeight c a k₁ r m -
        |(((Finset.range (⌊2 * x⌋₊ + 1)).filter
          (fun p : ℕ => p.Prime ∧ p ≡ v m [MOD Nat.lcm m k₁])).card : ℝ) -
        (∫ t in (2 : ℝ)..(2 * x), 1 / Real.log t) / (Nat.totient (Nat.lcm m k₁) : ℝ)| -
        |(((Finset.range (⌊x⌋₊ + 1)).filter
          (fun p : ℕ => p.Prime ∧ p ≡ v m [MOD Nat.lcm m k₁])).card : ℝ) -
        (∫ t in (2 : ℝ)..x, 1 / Real.log t) / (Nat.totient (Nat.lcm m k₁) : ℝ)| ≤
      (((P.filter (fun p : ℕ => (m : ℤ) ∣ (c : ℤ) * p - a)).card : ℕ) : ℝ) := by
    intro m hm
    by_cases hpos : 0 < hWeight c a k₁ r m
    · have hpt := p186cu_pt c a r k₁ m (Nat.lcm m k₁) (v m) x ((|a| + c + k₁ : ℤ) : ℝ) hxpos.le hxX
        (fun p hp hpX => hvi m hpos (hmI m hm).1 p hp hpX)
      have hW : hWeight c a k₁ r m = 1 / (Nat.totient (Nat.lcm m k₁) : ℝ) := by
        unfold hWeight at hpos ⊢
        split_ifs at hpos ⊢ with hh
        · rfl
        · exact absurd hpos (lt_irrefl _)
      rw [hW]
      have e : Pi * (1 / (Nat.totient (Nat.lcm m k₁) : ℝ)) = Pi / (Nat.totient (Nat.lcm m k₁) : ℝ) := by ring
      rw [e]
      exact hpt
    · have h0 : hWeight c a k₁ r m ≤ 0 := not_lt.mp hpos
      have : Pi * hWeight c a k₁ r m ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hPipos h0
      have := abs_nonneg ((((Finset.range (⌊2 * x⌋₊ + 1)).filter
          (fun p : ℕ => p.Prime ∧ p ≡ v m [MOD Nat.lcm m k₁])).card : ℝ) -
        (∫ t in (2 : ℝ)..(2 * x), 1 / Real.log t) / (Nat.totient (Nat.lcm m k₁) : ℝ))
      have := abs_nonneg ((((Finset.range (⌊x⌋₊ + 1)).filter
          (fun p : ℕ => p.Prime ∧ p ≡ v m [MOD Nat.lcm m k₁])).card : ℝ) -
        (∫ t in (2 : ℝ)..x, 1 / Real.log t) / (Nat.totient (Nat.lcm m k₁) : ℝ))
      have := Nat.cast_nonneg (α := ℝ) ((P.filter (fun p : ℕ => (m : ℤ) ∣ (c : ℤ) * p - a)).card)
      linarith
  have hsum := Finset.sum_le_sum hper
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  -- final arithmetic
  have hCa : |C| * (x * Real.log x ^ (-2 : ℝ)) ≥ 0 := by positivity
  have hrp : Real.log x ^ (-2 : ℝ) = 1 / Real.log x ^ 2 := by
    rw [Real.rpow_neg hlx.le]; norm_cast; simp
  have hlog2x : Real.log x ≤ Real.log (2 * x) := Real.log_le_log hxpos (by linarith)
  have hl2x : 0 < Real.log (2 * x) := lt_of_lt_of_le hlx hlog2x
  have hrp2 : Real.log (2 * x) ^ (-2 : ℝ) ≤ Real.log x ^ (-2 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hlx hlog2x (by norm_num)
  have hKn : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hB1' : K * (C * (x * Real.log x ^ (-2 : ℝ))) ≤ K * (|C| * (x * (1 / Real.log x ^ 2))) := by
    apply mul_le_mul_of_nonneg_left _ hKn
    rw [← hrp]
    exact mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
  have hB2' : K * (C * (2 * x * Real.log (2 * x) ^ (-2 : ℝ))) ≤ K * (|C| * (2 * x * (1 / Real.log x ^ 2))) := by
    apply mul_le_mul_of_nonneg_left _ hKn
    rw [← hrp]
    calc C * (2 * x * Real.log (2 * x) ^ (-2 : ℝ)) ≤ |C| * (2 * x * Real.log (2 * x) ^ (-2 : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
      _ ≤ |C| * (2 * x * Real.log x ^ (-2 : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg C)
          exact mul_le_mul_of_nonneg_left hrp2 (by positivity)
  have hHIpos : 0 < κ * Real.log 2 / 2 := by positivity
  have hPiH : x / (2 * Real.log x) * (κ * Real.log 2 / 2) ≤ Pi * ∑ m ∈ I, hWeight c a k₁ r m :=
    mul_le_mul hPi1 hI hHIpos.le hPipos
  have hΛ : 24 * K * |C| ≤ Real.log x * (κ * Real.log 2) := by
    have := (div_le_iff₀ (by positivity : 0 < κ * Real.log 2)).mp hlxL
    linarith
  -- goal: κ log2 /8 * x / log x ≤ sum of counts
  have hgoal : κ * Real.log 2 / 8 * x / Real.log x + K * (|C| * (x * (1 / Real.log x ^ 2))) +
      K * (|C| * (2 * x * (1 / Real.log x ^ 2))) ≤ x / (2 * Real.log x) * (κ * Real.log 2 / 2) := by
    have e1 : x / (2 * Real.log x) * (κ * Real.log 2 / 2) = κ * Real.log 2 / 4 * x / Real.log x := by
      field_simp; ring
    have e2 : K * (|C| * (x * (1 / Real.log x ^ 2))) + K * (|C| * (2 * x * (1 / Real.log x ^ 2))) =
        3 * K * |C| * x / Real.log x ^ 2 := by field_simp; ring
    rw [e1]
    have : 3 * K * |C| * x / Real.log x ^ 2 ≤ κ * Real.log 2 / 8 * x / Real.log x := by
      rw [div_le_div_iff₀ (by positivity) hlx]
      have h3 : 3 * K * |C| ≤ Real.log x * (κ * Real.log 2) / 8 := by linarith
      nlinarith [mul_le_mul_of_nonneg_right h3 (le_of_lt hxpos), hlx]
    have e3 : κ * Real.log 2 / 4 * x / Real.log x = κ * Real.log 2 / 8 * x / Real.log x * 2 := by ring
    linarith
  linarith

end ABCarmichael

open ABCarmichael

theorem _root_.P2MRelease.sol_ABCarmichael_p186cu_main (c : ℕ) (hc : 1 ≤ c) (a : ℤ) (ha : a ≠ 0) (hca : IsCoprime (c : ℤ) a)
    (k₁ : ℕ) (hk₁ : 1 ≤ k₁) (r : ℤ) (hr : IsCoprime r (k₁ : ℤ)) (η : ℝ) (hη : 0 < η) (hη2 : η < 1 / 2) (C : ℝ)
    (hBV : ∀ Y : ℝ, 2 ≤ Y → ∀ v : ℕ → ℕ, (∀ q, Nat.Coprime (v q) q) →
      ∑ q ∈ (Finset.range ⌈Y ^ (1 / 2 - η / 2)⌉₊).filter
          (fun q : ℕ => 1 ≤ q ∧ (q : ℝ) < Y ^ (1 / 2 - η / 2)),
        |(((Finset.range (⌊Y⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ p ≡ v q [MOD q])).card : ℝ) -
          (∫ t in (2 : ℝ)..Y, 1 / Real.log t) / (Nat.totient q : ℝ)| ≤
        C * (Y * Real.log Y ^ (-2 : ℝ)))
    (M : ℝ → ℝ) (hM : ∀ x, M x = x ^ (1 / 2 - η : ℝ) / (2 * k₁)) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ x : ℝ in atTop,
      c₀ * x / Real.log x ≤
        ∑ p ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ (p : ℤ) ≡ r [ZMOD k₁]),
          (((Finset.Ioc ⌊M x⌋₊ ⌊2 * M x⌋₊).filter
            (fun m : ℕ => (m : ℤ) ∣ (c : ℤ) * p - a)).card : ℝ) :=
  p186cu_main_aux c hc a ha hca k₁ hk₁ r hr η hη hη2 C hBV M hM
