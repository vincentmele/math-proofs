import Mathlib
import Definitions.Def_L2MinusVanishing
import Definitions.Def_L2MinusVanishingV2
import Theorems.Thm_ArtinPrimitiveRoots_mertens_product
import Theorems.Thm_L2MinusVanishing_p245m_prog_sift
import Theorems.Thm_L2MinusVanishing_p245e_rankin

open L2MinusVanishing

namespace P245M41P

lemma prod_mono_of_one_le {α : Type*} [DecidableEq α] {s t : Finset α} (h : s ⊆ t) (f : α → ℝ)
    (hf : ∀ a ∈ t, 1 ≤ f a) : ∏ a ∈ s, f a ≤ ∏ a ∈ t, f a := by
  rw [← Finset.prod_sdiff h]
  have h1 : 1 ≤ ∏ a ∈ t \ s, f a := by
    calc (1 : ℝ) = ∏ a ∈ t \ s, (1 : ℝ) := by simp
      _ ≤ ∏ a ∈ t \ s, f a :=
        Finset.prod_le_prod (fun _ _ => zero_le_one) fun a ha => hf a (Finset.mem_sdiff.1 ha).1
  have h0 : 0 ≤ ∏ a ∈ s, f a :=
    Finset.prod_nonneg fun a ha => (zero_le_one.trans (hf a (h ha)))
  nlinarith

/-- `∏_{p ≤ y} (1 - 1/p)⁻¹` -/
noncomputable def gp (y : ℝ) : ℝ := ∏ p ∈ (Finset.range (⌊y⌋₊ + 1)).filter Nat.Prime, (1 - 1 / (p : ℝ))⁻¹

lemma factor_ge_one {p : ℕ} (hp : p.Prime) : 1 ≤ (1 - 1 / (p : ℝ))⁻¹ := by
  have : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h3 : 0 < 1 - 1 / (p : ℝ) := by
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) this
    linarith
  rw [one_le_inv₀ h3]
  have : 0 < 1 / (p : ℝ) := by positivity
  linarith

lemma gp_ge_one (y : ℝ) : 1 ≤ gp y := by
  unfold gp
  calc (1 : ℝ) = ∏ p ∈ (Finset.range (⌊y⌋₊ + 1)).filter Nat.Prime, (1 : ℝ) := by simp
    _ ≤ _ := Finset.prod_le_prod (fun _ _ => zero_le_one) fun p hp =>
        factor_ge_one (Finset.mem_filter.1 hp).2

lemma totient_sqfree (d : ℕ) (hd : Squarefree d) :
    (Nat.totient d : ℝ) = ∏ ℓ ∈ d.primeFactors, ((ℓ : ℝ) - 1) := by
  have hd0 : 0 < d := hd.ne_zero.bot_lt
  have h := Nat.totient_mul_prod_primeFactors d
  rw [Nat.prod_primeFactors_of_squarefree hd] at h
  have : Nat.totient d = ∏ p ∈ d.primeFactors, (p - 1) :=
    Nat.eq_of_mul_eq_mul_left hd0 (by rw [mul_comm, h] : d * Nat.totient d = d * ∏ p ∈ d.primeFactors, (p - 1))
  rw [this]
  push_cast
  refine Finset.prod_congr rfl fun ℓ hℓ => ?_
  rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hℓ).one_le]
  simp

lemma factor_le_pow {p : ℕ} (hp : p.Prime) : 1 + 4 / ((p : ℝ) - 1) ≤ ((1 - 1 / (p : ℝ))⁻¹) ^ 4 := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have e : (1 - 1 / (p : ℝ))⁻¹ = 1 + 1 / ((p : ℝ) - 1) := by
    field_simp
    ring
  rw [e]
  have := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / ((p : ℝ) - 1) by
    have : 0 < 1 / ((p : ℝ) - 1) := by positivity
    linarith) 4
  calc 1 + 4 / ((p : ℝ) - 1) = 1 + (4 : ℕ) * (1 / ((p : ℝ) - 1)) := by push_cast; ring
    _ ≤ _ := this

/-- the sum over squarefree `d ≤ y` of `4^ν(d) / φ(d)` -/
lemma sum_sqfree_le (D : Finset ℕ) (y : ℝ) (hD : ∀ d ∈ D, Squarefree d ∧ (d : ℝ) ≤ y) :
    ∑ d ∈ D, (4 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ) ≤ gp y ^ 4 := by
  classical
  set P := (Finset.range (⌊y⌋₊ + 1)).filter Nat.Prime with hP
  set h : ℕ → ℝ := fun p => 4 / ((p : ℝ) - 1) with hh
  have hnn : ∀ p ∈ P, 0 ≤ h p := by
    intro p hp
    have := (Finset.mem_filter.1 hp).2.two_le
    have : (2 : ℝ) ≤ p := by exact_mod_cast this
    simp only [hh]
    apply div_nonneg (by norm_num); linarith
  have e1 : ∀ d ∈ D, (4 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ) = ∏ p ∈ d.primeFactors, h p := by
    intro d hd
    rw [totient_sqfree d (hD d hd).1]
    have : (4 : ℝ) ^ d.primeFactors.card = ∏ p ∈ d.primeFactors, (4 : ℝ) := by simp
    rw [this, ← Finset.prod_div_distrib]
  have hsub : ∀ d ∈ D, d.primeFactors ∈ P.powerset := by
    intro d hd
    rw [Finset.mem_powerset]
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.le_of_dvd (hD d hd).1.ne_zero.bot_lt (Nat.dvd_of_mem_primeFactors hp)
    simp only [hP, Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, hpp⟩
    have : p ≤ ⌊y⌋₊ := Nat.le_floor (le_trans (by exact_mod_cast hpd) (hD d hd).2)
    omega
  calc ∑ d ∈ D, (4 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)
      = ∑ d ∈ D, ∏ p ∈ d.primeFactors, h p := Finset.sum_congr rfl e1
    _ = ∑ t ∈ D.image Nat.primeFactors, ∏ p ∈ t, h p := by
        rw [Finset.sum_image]
        intro d1 hd1 d2 hd2 hEq
        have := (hD d1 hd1).1
        have := (hD d2 hd2).1
        rw [← Nat.prod_primeFactors_of_squarefree (hD d1 hd1).1,
          ← Nat.prod_primeFactors_of_squarefree (hD d2 hd2).1]
        rw [hEq]
    _ ≤ ∑ t ∈ P.powerset, ∏ p ∈ t, h p := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro t ht
          obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 ht
          exact hsub d hd
        · intro t ht _
          exact Finset.prod_nonneg fun p hp => hnn p (Finset.mem_powerset.1 ht hp)
    _ = ∏ p ∈ P, (1 + h p) := (Finset.prod_one_add P).symm
    _ ≤ ∏ p ∈ P, ((1 - 1 / (p : ℝ))⁻¹) ^ 4 := by
        apply Finset.prod_le_prod
        · intro p hp
          have := hnn p hp
          linarith
        · intro p hp
          exact factor_le_pow (Finset.mem_filter.1 hp).2
    _ = gp y ^ 4 := by
        unfold gp
        rw [Finset.prod_pow]


lemma gp_mono {y y' : ℝ} (h : y ≤ y') : gp y ≤ gp y' := by
  unfold gp
  apply prod_mono_of_one_le
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
    exact ⟨by have := Nat.floor_le_floor h; omega, hp.2⟩
  · intro p hp
    exact factor_ge_one (Finset.mem_filter.1 hp).2

lemma mertens_two_sided : ∃ c0 CM : ℝ, 0 < c0 ∧ 1 ≤ CM ∧ ∀ y : ℝ, 2 ≤ y →
    c0 * Real.log y ≤ gp y ∧ gp y ≤ CM * Real.log y := by
  have hT := ArtinPrimitiveRoots.mertens_product
  have hc : 0 < Real.exp (-Real.eulerMascheroniConstant) := Real.exp_pos _
  set e0 := Real.exp (-Real.eulerMascheroniConstant) with he0
  have hev1 := hT.eventually (lt_mem_nhds (show e0 / 2 < e0 by linarith))
  have hev2 := hT.eventually (gt_mem_nhds (show e0 < 2 * e0 by linarith))
  obtain ⟨y0, hy0⟩ := Filter.eventually_atTop.1 (hev1.and hev2)
  set y1 := max y0 2 with hy1
  have hy12 : 2 ≤ y1 := le_max_right _ _
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hly1 : 0 < Real.log y1 := Real.log_pos (by linarith)
  have hg1 := gp_ge_one y1
  set M2 := max (2 / e0) (gp y1 / Real.log 2) with hM2
  refine ⟨min (1 / (2 * e0)) (1 / Real.log y1), max 1 (M2), ?_, le_max_left _ _, ?_⟩
  · apply lt_min (by positivity) (by positivity)
  intro y hy
  have hlogy : 0 < Real.log y := Real.log_pos (by linarith)
  have hgp1 : 1 ≤ gp y := gp_ge_one y
  by_cases hyy : y1 ≤ y
  · obtain ⟨h1, h2⟩ := hy0 y (le_trans (le_max_left _ _) hyy)
    have hgp : gp y = (ArtinPrimitiveRoots.mertensProduct y)⁻¹ := by
      unfold gp ArtinPrimitiveRoots.mertensProduct
      rw [Finset.prod_inv_distrib]
    have hmpos : 0 < ArtinPrimitiveRoots.mertensProduct y := by
      by_contra hneg
      push_neg at hneg
      have : ArtinPrimitiveRoots.mertensProduct y * Real.log y ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hneg hlogy.le
      linarith
    constructor
    · -- lower: gp y = 1/mp ≥ log y/(2 e0)
      rw [hgp, ← one_div, le_div_iff₀ hmpos]
      calc min (1 / (2 * e0)) (1 / Real.log y1) * Real.log y * ArtinPrimitiveRoots.mertensProduct y
          ≤ (1 / (2 * e0)) * (ArtinPrimitiveRoots.mertensProduct y * Real.log y) := by
            have := min_le_left (1 / (2 * e0)) (1 / Real.log y1)
            nlinarith [mul_pos hmpos hlogy]
        _ ≤ (1 / (2 * e0)) * (2 * e0) := by
            apply mul_le_mul_of_nonneg_left h2.le (by positivity)
        _ = 1 := by field_simp
    · rw [hgp, inv_eq_one_div, div_le_iff₀ hmpos]
      have h3 : 2 / e0 ≤ M2 := le_max_left _ _
      have h4 : 1 ≤ (2 / e0) * (e0 / 2) := by field_simp; exact le_rfl
      calc (1 : ℝ) ≤ (2 / e0) * (e0 / 2) := h4
        _ ≤ (2 / e0) * (ArtinPrimitiveRoots.mertensProduct y * Real.log y) :=
            mul_le_mul_of_nonneg_left h1.le (by positivity)
        _ ≤ M2 * (ArtinPrimitiveRoots.mertensProduct y * Real.log y) :=
            mul_le_mul_of_nonneg_right h3 (by positivity)
        _ ≤ max 1 M2 * (ArtinPrimitiveRoots.mertensProduct y * Real.log y) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
        _ = max 1 M2 * Real.log y * ArtinPrimitiveRoots.mertensProduct y := by ring
  · push_neg at hyy
    constructor
    · calc min (1 / (2 * e0)) (1 / Real.log y1) * Real.log y ≤ (1 / Real.log y1) * Real.log y :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hlogy.le
        _ ≤ 1 := by
            rw [one_div, inv_mul_le_iff₀ hly1, mul_one]
            exact Real.log_le_log (by linarith) hyy.le
        _ ≤ gp y := hgp1
    · calc gp y ≤ gp y1 := gp_mono hyy.le
        _ = (gp y1 / Real.log 2) * Real.log 2 := by field_simp
        _ ≤ (gp y1 / Real.log 2) * Real.log y := by
            apply mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) hy)
            positivity
        _ ≤ M2 * Real.log y := mul_le_mul_of_nonneg_right (le_max_right _ _) hlogy.le
        _ ≤ max 1 M2 * Real.log y := mul_le_mul_of_nonneg_right (le_max_right _ _) hlogy.le

noncomputable def G (A : Finset ℕ) : ℝ := ∏ p ∈ A, (1 - 1 / (p : ℝ))⁻¹

lemma G_one_le (A : Finset ℕ) (hA : ∀ p ∈ A, p.Prime) : 1 ≤ G A := by
  unfold G
  calc (1 : ℝ) = ∏ p ∈ A, (1 : ℝ) := by simp
    _ ≤ _ := Finset.prod_le_prod (fun _ _ => zero_le_one) fun p hp => factor_ge_one (hA p hp)

lemma G_mono {A B : Finset ℕ} (h : A ⊆ B) (hB : ∀ p ∈ B, p.Prime) : G A ≤ G B :=
  prod_mono_of_one_le h _ fun p hp => factor_ge_one (hB p hp)

lemma G_eq (A : Finset ℕ) (hA : ∀ p ∈ A, p.Prime) :
    G A = ∏ p ∈ A, (1 + 1 / ((p : ℝ) - 1)) := by
  unfold G
  refine Finset.prod_congr rfl fun p hp => ?_
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hA p hp).two_le
  have : (p : ℝ) - 1 ≠ 0 := by linarith
  have : (p : ℝ) ≠ 0 := by linarith
  field_simp
  ring

lemma prod_inv_G (A : Finset ℕ) : ∏ p ∈ A, (1 - 1 / (p : ℝ)) = (G A)⁻¹ := by
  unfold G
  rw [Finset.prod_inv_distrib, inv_inv]

lemma gp_eq_G (y : ℝ) : gp y = G ((Finset.range (⌊y⌋₊ + 1)).filter Nat.Prime) := rfl

lemma three_pow_le (d : ℕ) (hd : Squarefree d) :
    (3 : ℝ) ^ d.primeFactors.card ≤ d * ((4 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) := by
  have hφ := totient_sqfree d hd
  have hdR : (d : ℝ) = ∏ ℓ ∈ d.primeFactors, (ℓ : ℝ) := by
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hd]
    push_cast; rfl
  have hφpos : (0 : ℝ) < Nat.totient d := by exact_mod_cast Nat.totient_pos.2 hd.ne_zero.bot_lt
  rw [mul_div_assoc', le_div_iff₀ hφpos, hφ, hdR]
  have e1 : (3 : ℝ) ^ d.primeFactors.card = ∏ _ℓ ∈ d.primeFactors, (3 : ℝ) := by simp
  have e2 : (4 : ℝ) ^ d.primeFactors.card = ∏ _ℓ ∈ d.primeFactors, (4 : ℝ) := by simp
  rw [e1, e2, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod
  · intro p hp
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    have : (2 : ℝ) ≤ p := by exact_mod_cast this
    nlinarith
  · intro p hp
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    have : (2 : ℝ) ≤ p := by exact_mod_cast this
    nlinarith

lemma R_bound (Q' : Finset ℕ) (hQ' : ∀ p ∈ Q', p.Prime) (y : ℝ) (hy : 0 ≤ y) :
    ∑ d ∈ (∏ p ∈ Q', p).divisors, (if (d : ℝ) ≤ y then (3 : ℝ) ^ d.primeFactors.card else 0) ≤
      y * gp y ^ 4 := by
  classical
  have hsq : Squarefree (∏ p ∈ Q', p) := by
    refine Finset.squarefree_prod_of_pairwise_isCoprime ?_ fun p hp => (hQ' p hp).squarefree
    intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes (hQ' p hp) (hQ' q hq)).2 hpq)
  set D := (∏ p ∈ Q', p).divisors.filter (fun d : ℕ => (d : ℝ) ≤ y) with hD
  rw [← Finset.sum_filter]
  have hDmem : ∀ d ∈ D, Squarefree d ∧ (d : ℝ) ≤ y := by
    intro d hd
    rw [hD, Finset.mem_filter] at hd
    exact ⟨Squarefree.squarefree_of_dvd (Nat.mem_divisors.1 hd.1).1 hsq, hd.2⟩
  calc ∑ d ∈ D, (3 : ℝ) ^ d.primeFactors.card
      ≤ ∑ d ∈ D, y * ((4 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) := by
        apply Finset.sum_le_sum
        intro d hd
        obtain ⟨hs, hdy⟩ := hDmem d hd
        refine (three_pow_le d hs).trans ?_
        exact mul_le_mul_of_nonneg_right hdy (div_nonneg (by positivity) (Nat.cast_nonneg _))
    _ = y * ∑ d ∈ D, (4 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ) := by rw [Finset.mul_sum]
    _ ≤ y * gp y ^ 4 := by
        exact mul_le_mul_of_nonneg_left (sum_sqfree_le D y hDmem) hy

lemma log_pow5_le (x : ℝ) (hx : 1 ≤ x) : Real.log x ^ 5 ≤ 10 ^ 5 * x ^ (1 / 2 : ℝ) := by
  have h := Real.log_le_rpow_div (by linarith : 0 ≤ x) (show (0 : ℝ) < 1 / 10 by norm_num)
  have h0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have h2 : Real.log x ≤ 10 * x ^ (1 / 10 : ℝ) := by
    calc Real.log x ≤ x ^ (1 / 10 : ℝ) / (1 / 10) := h
      _ = 10 * x ^ (1 / 10 : ℝ) := by field_simp
  calc Real.log x ^ 5 ≤ (10 * x ^ (1 / 10 : ℝ)) ^ 5 := pow_le_pow_left₀ h0 h2 5
    _ = 10 ^ 5 * (x ^ (1 / 10 : ℝ)) ^ 5 := by rw [mul_pow]
    _ = 10 ^ 5 * x ^ (1 / 2 : ℝ) := by
        congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
        norm_num

lemma small_case (Y : ℝ) (q b : ℕ) (hq : 1 ≤ q) (x : ℝ) (hxY : x = Y / q) (Q : Finset ℕ) (hx1 : 1 ≤ x)
    (hQ : ∀ p ∈ Q, p.Prime ∧ ¬ p ∣ q ∧ (p : ℝ) < x) :
    (((Finset.Icc 1 ⌊Y⌋₊).filter (fun n : ℕ => n ≡ b [MOD q] ∧ ∀ p ∈ Q, ¬ p ∣ n)).card : ℝ) ≤
      3 * gp x * x * ∏ p ∈ Q, (1 - 1 / (p : ℝ)) := by
  have hQp : ∀ p ∈ Q, p.Prime := fun p hp => (hQ p hp).1
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hY0 : 0 ≤ Y := by
    have : 1 ≤ Y / q := hxY ▸ hx1
    rw [le_div_iff₀ hqR] at this; linarith
  have h0 := L2MinusVanishing.p245m_prog_sift Y q b hq 1 le_rfl (∅ : Finset ℕ) (by simp) hY0
  simp only [Finset.prod_empty, Nat.divisors_one, Finset.sum_singleton, Nat.primeFactors_one,
    Finset.prod_const_one] at h0
  norm_num at h0
  rw [← hxY] at h0
  have hcnt : (((Finset.Icc 1 ⌊Y⌋₊).filter (fun n : ℕ => n ≡ b [MOD q] ∧ ∀ p ∈ Q, ¬ p ∣ n)).card : ℝ) ≤
      3 * x := by
    refine le_trans ?_ (by linarith : x + 2 ≤ 3 * x)
    refine le_trans ?_ h0
    have hsub : (Finset.Icc 1 ⌊Y⌋₊).filter (fun n : ℕ => n ≡ b [MOD q] ∧ ∀ p ∈ Q, ¬ p ∣ n) ⊆
        (Finset.Icc 1 ⌊Y⌋₊).filter (fun n : ℕ => n ≡ b [MOD q]) := by
      intro n hn
      simp only [Finset.mem_filter] at hn ⊢
      exact ⟨hn.1, hn.2.1⟩
    exact_mod_cast Finset.card_le_card hsub
  have hGQ : G Q ≤ gp x := by
    rw [gp_eq_G]
    apply G_mono
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨by have := Nat.le_floor (le_of_lt (hQ p hp).2.2); omega, hQp p hp⟩
    · intro p hp; exact (Finset.mem_filter.1 hp).2
  rw [prod_inv_G]
  have hG1 := G_one_le Q hQp
  have hGpos : 0 < G Q := by linarith
  have hkey : x ≤ gp x * x * (G Q)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hGpos]
    have : 0 ≤ x := by linarith
    nlinarith [mul_nonneg this (sub_nonneg.2 hGQ)]
  calc _ ≤ 3 * x := hcnt
    _ ≤ 3 * (gp x * x * (G Q)⁻¹) := by linarith
    _ = _ := by ring

lemma large_case (c0 CM : ℝ) (hc0 : 0 < c0) (hCM : 1 ≤ CM)
    (hM : ∀ y : ℝ, 2 ≤ y → c0 * Real.log y ≤ gp y ∧ gp y ≤ CM * Real.log y)
    (Y : ℝ) (q b : ℕ) (hq : 1 ≤ q) (x : ℝ) (hxY : x = Y / q)
    (hx : (2 : ℝ) ^ 128 < x) (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime ∧ ¬ p ∣ q ∧ (p : ℝ) < x) :
    (((Finset.Icc 1 ⌊Y⌋₊).filter (fun n : ℕ => n ≡ b [MOD q] ∧ ∀ p ∈ Q, ¬ p ∣ n)).card : ℝ) * G Q ≤
      (128 * (2 + 2 * 10 ^ 5 * CM ^ 5) * CM / c0) * x := by
  have hQp : ∀ p ∈ Q, p.Prime := fun p hp => (hQ p hp).1
  have hx2 : (2 : ℝ) ^ 128 ≥ 2 := by norm_num
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hY0 : 0 ≤ Y := by
    have : 1 ≤ Y / q := hxY ▸ hx1
    rw [le_div_iff₀ hqR] at this; linarith
  set L := Real.log x with hL
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL128 : 128 * Real.log 2 ≤ L := by
    have := Real.log_le_log (by positivity) hx.le
    rwa [Real.log_pow] at this
  have hL0 : 0 < L := by nlinarith
  have hLx : 1 ≤ L := by
    have := Real.log_two_gt_d9
    nlinarith
  -- the cut-off w = x^(1/64)
  set w := x ^ (1 / 64 : ℝ) with hw
  have hw0 : 0 < w := Real.rpow_pos_of_pos hx0 _
  have hw64 : w ^ 64 = x := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
  have hw4 : 4 ≤ w := by
    by_contra h
    push_neg at h
    have : w ^ 64 < 4 ^ 64 := pow_lt_pow_left₀ h hw0.le (by norm_num)
    have h2 : (4 : ℝ) ^ 64 = 2 ^ 128 := by norm_num
    linarith
  have hlogw : Real.log w = L / 64 := by
    rw [hw, Real.log_rpow hx0]; ring
  set a := ⌊w⌋₊ with ha
  have ha1 : (a : ℝ) ≤ w := Nat.floor_le hw0.le
  have ha2 : w - 1 < a := by have := Nat.lt_floor_add_one w; linarith
  have ha3 : w / 2 ≤ a := by linarith
  have ha4 : (2 : ℝ) ≤ a := by linarith
  have ha0 : (0 : ℝ) < a := by linarith
  have hloga : L / 128 ≤ Real.log a := by
    have h1 : Real.log (w / 2) ≤ Real.log a := Real.log_le_log (by positivity) ha3
    rw [Real.log_div hw0.ne' (by norm_num), hlogw] at h1
    nlinarith
  -- y = x^(1/2)
  set y := x ^ (1 / 2 : ℝ) with hy
  have hyw : y = w ^ 32 := by
    rw [hy, hw, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
  have hy2 : y * y = x := by
    rw [hy, ← Real.rpow_add hx0]; norm_num
  have hy1 : 1 ≤ y := by
    rw [hyw]; exact one_le_pow₀ (by linarith)
  have hyx : y ≤ x := by nlinarith
  -- Q' and the rest
  classical
  set Q' := Q.filter (fun p => p ≤ a) with hQ'
  have hQ'p : ∀ p ∈ Q', p.Prime := fun p hp => hQp p (Finset.mem_filter.1 hp).1
  have hQ'sub : Q' ⊆ Q := Finset.filter_subset _ _
  set cnt := (((Finset.Icc 1 ⌊Y⌋₊).filter (fun n : ℕ => n ≡ b [MOD q] ∧ ∀ p ∈ Q, ¬ p ∣ n)).card : ℝ) with hcnt
  have hcnt' : cnt ≤ (((Finset.Icc 1 ⌊Y⌋₊).filter
      (fun n : ℕ => n ≡ b [MOD q] ∧ ∀ p ∈ Q', ¬ p ∣ n)).card : ℝ) := by
    rw [hcnt]
    have hsub : (Finset.Icc 1 ⌊Y⌋₊).filter (fun n : ℕ => n ≡ b [MOD q] ∧ ∀ p ∈ Q, ¬ p ∣ n) ⊆
        (Finset.Icc 1 ⌊Y⌋₊).filter (fun n : ℕ => n ≡ b [MOD q] ∧ ∀ p ∈ Q', ¬ p ∣ n) := by
      intro n hn
      rw [Finset.mem_filter] at hn ⊢
      exact ⟨hn.1, hn.2.1, fun p hp => hn.2.2 p (hQ'sub hp)⟩
    exact_mod_cast Finset.card_le_card hsub
  have hsb := L2MinusVanishing.p245m_prog_sift Y q b hq y hy1 Q'
    (fun p hp => ⟨hQ'p p hp, (hQ p (hQ'sub hp)).2.1⟩) hY0
  rw [← hxY] at hsb
  have hz : (2 : ℝ) ≤ (a : ℝ) + 1 := by linarith
  have hQz : ∀ p ∈ Q', (p : ℝ) < (a : ℝ) + 1 := by
    intro p hp
    have := (Finset.mem_filter.1 hp).2
    have : (p : ℝ) ≤ a := by exact_mod_cast this
    linarith
  have hzy : ((a : ℝ) + 1) ^ 16 ≤ y := by
    have h1 : (a : ℝ) + 1 ≤ 2 * w := by linarith
    have h2 : ((a : ℝ) + 1) ^ 16 ≤ (2 * w) ^ 16 := pow_le_pow_left₀ (by linarith) h1 16
    have h3 : (2 : ℝ) ^ 16 ≤ w ^ 16 := pow_le_pow_left₀ (by norm_num) (by linarith) 16
    calc ((a : ℝ) + 1) ^ 16 ≤ (2 * w) ^ 16 := h2
      _ = 2 ^ 16 * w ^ 16 := by rw [mul_pow]
      _ ≤ w ^ 16 * w ^ 16 := mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = w ^ 32 := by ring
      _ = y := hyw.symm
  have hrk := p245e_rankin Q' hQ'p ((a : ℝ) + 1) y hz hQz hzy
  rw [← G_eq Q' hQ'p] at hrk
  set T' := G Q' with hT'
  have hT'1 : 1 ≤ T' := G_one_le Q' hQ'p
  have hT'pos : 0 < T' := by linarith
  set Ssum := ∑ l ∈ (∏ p ∈ Q', p).divisors,
      (if (l : ℝ) ^ 2 ≤ y then ∏ p ∈ l.primeFactors, (1 : ℝ) / ((p : ℝ) - 1) else 0) with hSsum
  have hSpos : 0 < Ssum := lt_of_lt_of_le (by positivity) hrk
  have hxS : x / Ssum ≤ 2 * x / T' := by
    calc x / Ssum ≤ x / ((1 / 2) * T') := div_le_div_of_nonneg_left hx0.le (by positivity) hrk
      _ = 2 * x / T' := by field_simp
  have hR := R_bound Q' hQ'p y (by linarith)
  have hcnt2 : cnt ≤ 2 * x / T' + 2 * (y * gp y ^ 4) := by
    refine hcnt'.trans (hsb.trans ?_)
    exact add_le_add hxS (by linarith)
  -- splitting G Q
  set Q2 := Q.filter (fun p => ¬ p ≤ a) with hQ2
  have hGQ : G Q = T' * G Q2 := by
    unfold G
    rw [hT', G, hQ', hQ2]
    exact (Finset.prod_filter_mul_prod_filter_not Q (fun p => p ≤ a) _).symm
  have hGx : gp x = G ((Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime) := rfl
  set S1 := (Finset.range (a + 1)).filter Nat.Prime with hS1
  set S2 := ((Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime).filter (fun p => ¬ p ≤ a) with hS2
  have hwx : w ≤ x := by
    calc w = w ^ 1 := (pow_one w).symm
      _ ≤ w ^ 64 := pow_le_pow_right₀ (by linarith) (by norm_num)
      _ = x := hw64
  have hax : a ≤ ⌊x⌋₊ := Nat.floor_le_floor hwx
  have hS1eq : S1 = ((Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime).filter (fun p => p ≤ a) := by
    ext p
    simp only [hS1, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨by omega, h2⟩, by omega⟩
    · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨by omega, h2⟩
  have hga : gp (a : ℝ) = G S1 := by
    rw [gp_eq_G, Nat.floor_natCast]
  have hgxsplit : gp x = G S1 * G S2 := by
    rw [hGx, hS1eq]
    exact (Finset.prod_filter_mul_prod_filter_not _ (fun p => p ≤ a) _).symm
  have hQ2sub : Q2 ⊆ S2 := by
    intro p hp
    simp only [hQ2, hS2, Finset.mem_filter, Finset.mem_range] at hp ⊢
    exact ⟨⟨by have := Nat.le_floor (le_of_lt (hQ p hp.1).2.2); omega, hQp p hp.1⟩, hp.2⟩
  have hS2p : ∀ p ∈ S2, p.Prime := fun p hp => (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).2
  have hS1p : ∀ p ∈ S1, p.Prime := fun p hp => (Finset.mem_filter.1 hp).2
  have hG2 : G Q2 ≤ G S2 := G_mono hQ2sub hS2p
  have hT'S1 : T' ≤ G S1 := by
    apply G_mono _ hS1p
    intro p hp
    simp only [hQ', hS1, Finset.mem_filter, Finset.mem_range] at hp ⊢
    exact ⟨by omega, hQp p hp.1⟩
  have hS1pos : 0 < G S1 := lt_of_lt_of_le zero_lt_one (G_one_le S1 hS1p)
  have hS2one : 1 ≤ G S2 := G_one_le S2 hS2p
  -- Mertens
  have hgx := (hM x (by linarith)).2
  have hga' := (hM (a : ℝ) ha4).1
  have hgy : gp y ≤ CM * L := (gp_mono hyx).trans hgx
  have hgxpos : 0 < gp x := lt_of_lt_of_le zero_lt_one (gp_ge_one x)
  have hCMpos : 0 < CM := by linarith
  have hgapos : 0 < gp (a : ℝ) := by rw [hga]; exact hS1pos
  -- G S2 = gp x / gp a
  have hG2' : G S2 = gp x / G S1 := by rw [hgxsplit]; field_simp
  -- main estimate
  have hRbd : y * gp y ^ 4 ≤ y * (CM * L) ^ 4 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [gp_ge_one y]) hgy 4) (by linarith)
  have hRgx : y * gp y ^ 4 * gp x ≤ 10 ^ 5 * CM ^ 5 * x := by
    have h5 := log_pow5_le x hx1
    have : y * (CM * L) ^ 4 * (CM * L) = CM ^ 5 * y * L ^ 5 := by ring
    calc y * gp y ^ 4 * gp x ≤ y * (CM * L) ^ 4 * (CM * L) :=
          mul_le_mul hRbd hgx hgxpos.le (by positivity)
      _ = CM ^ 5 * y * L ^ 5 := this
      _ ≤ CM ^ 5 * y * (10 ^ 5 * y) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          simpa [hy] using h5
      _ = 10 ^ 5 * CM ^ 5 * (y * y) := by ring
      _ = 10 ^ 5 * CM ^ 5 * x := by rw [hy2]
  have hmain : cnt * G Q ≤ (2 * x + 2 * (y * gp y ^ 4) * T') * G Q2 := by
    rw [hGQ]
    calc cnt * (T' * G Q2) ≤ (2 * x / T' + 2 * (y * gp y ^ 4)) * (T' * G Q2) :=
          mul_le_mul_of_nonneg_right hcnt2 (by have := G_one_le Q2 (fun p hp => hQp p (Finset.mem_filter.1 hp).1); positivity)
      _ = (2 * x + 2 * (y * gp y ^ 4) * T') * G Q2 := by field_simp
  have hT'gx : T' ≤ gp x := by
    refine hT'S1.trans ?_
    rw [hgxsplit]
    calc G S1 = G S1 * 1 := (mul_one _).symm
      _ ≤ G S1 * G S2 := mul_le_mul_of_nonneg_left hS2one hS1pos.le
  have hstep1 : (2 * x + 2 * (y * gp y ^ 4) * T') * G Q2 ≤
      (2 * x + 2 * 10 ^ 5 * CM ^ 5 * x) * (gp x / G S1) := by
    have hRnn : 0 ≤ y * gp y ^ 4 := by have := gp_ge_one y; positivity
    have h1 : y * gp y ^ 4 * T' ≤ 10 ^ 5 * CM ^ 5 * x :=
      le_trans (mul_le_mul_of_nonneg_left hT'gx hRnn) hRgx
    have h2 : G Q2 ≤ gp x / G S1 := by rw [← hG2']; exact hG2
    have hG2pos : 0 ≤ G Q2 := by have := G_one_le Q2 (fun p hp => hQp p (Finset.mem_filter.1 hp).1); linarith
    exact mul_le_mul (by linarith) h2 hG2pos (by positivity)
  have hstep2 : gp x / G S1 ≤ (CM * L) / (c0 * (L / 128)) := by
    have : c0 * (L / 128) ≤ G S1 :=
      calc c0 * (L / 128) ≤ c0 * Real.log a := mul_le_mul_of_nonneg_left hloga hc0.le
        _ ≤ gp (a : ℝ) := hga'
        _ = G S1 := hga
    exact div_le_div₀ (by positivity) hgx (by positivity) this
  calc cnt * G Q ≤ (2 * x + 2 * (y * gp y ^ 4) * T') * G Q2 := hmain
    _ ≤ (2 * x + 2 * 10 ^ 5 * CM ^ 5 * x) * (gp x / G S1) := hstep1
    _ ≤ (2 * x + 2 * 10 ^ 5 * CM ^ 5 * x) * ((CM * L) / (c0 * (L / 128))) :=
        mul_le_mul_of_nonneg_left hstep2 (by positivity)
    _ = (128 * (2 + 2 * 10 ^ 5 * CM ^ 5) * CM / c0) * x := by field_simp

end P245M41P

open P245M41P in
theorem solution : ∃ B₅ : ℝ, ∀ (Y : ℝ) (q b : ℕ) (Q : Finset ℕ), 1 ≤ q → 1 ≤ Y / q →
      (∀ p ∈ Q, p.Prime ∧ ¬ p ∣ q ∧ (p : ℝ) < Y / q) →
      (((Finset.Icc 1 ⌊Y⌋₊).filter (fun n : ℕ => n ≡ b [MOD q] ∧ ∀ p ∈ Q, ¬ p ∣ n)).card : ℝ) ≤
        B₅ * (Y / q) * ∏ p ∈ Q, (1 - 1 / (p : ℝ)) := by
  obtain ⟨c0, CM, hc0, hCM, hM⟩ := mertens_two_sided
  refine ⟨max (3 * gp ((2 : ℝ) ^ 128)) (128 * (2 + 2 * 10 ^ 5 * CM ^ 5) * CM / c0), ?_⟩
  intro Y q b Q hq hx1 hQ
  set x := Y / (q : ℝ) with hxdef
  have hQp : ∀ p ∈ Q, p.Prime := fun p hp => (hQ p hp).1
  have hG1 := G_one_le Q hQp
  have hGpos : 0 < G Q := by linarith
  have hx0 : 0 ≤ x := by linarith
  by_cases hbig : (2 : ℝ) ^ 128 < x
  · have h := large_case c0 CM hc0 hCM hM Y q b hq x hxdef hbig Q hQ
    rw [prod_inv_G, ← div_eq_mul_inv, le_div_iff₀ hGpos]
    refine h.trans ?_
    have hB : 0 ≤ 128 * (2 + 2 * 10 ^ 5 * CM ^ 5) * CM / c0 := by positivity
    calc 128 * (2 + 2 * 10 ^ 5 * CM ^ 5) * CM / c0 * x
        ≤ max (3 * gp ((2 : ℝ) ^ 128)) (128 * (2 + 2 * 10 ^ 5 * CM ^ 5) * CM / c0) * x :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hx0
      _ = _ := rfl
  · push_neg at hbig
    have h := small_case Y q b hq x hxdef Q hx1 hQ
    refine h.trans ?_
    have hP : 0 ≤ ∏ p ∈ Q, (1 - 1 / (p : ℝ)) := by
      rw [prod_inv_G]; positivity
    have : 3 * gp x ≤ max (3 * gp ((2 : ℝ) ^ 128)) (128 * (2 + 2 * 10 ^ 5 * CM ^ 5) * CM / c0) :=
      (by have := gp_mono hbig; linarith : 3 * gp x ≤ 3 * gp ((2 : ℝ) ^ 128)).trans (le_max_left _ _)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hx0) hP
