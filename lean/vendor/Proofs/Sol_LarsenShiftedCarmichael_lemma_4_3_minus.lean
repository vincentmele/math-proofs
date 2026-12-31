/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.lemma_4_3_minus`, Prove2Me theorem 5fc463cf-cd67-5744-9cd7-c458afec6993
  https://prove2.me/theorems/5fc463cf-cd67-5744-9cd7-c458afec6993
Submission e6a3e8e3-0af8-4062-a9d1-50ee7d6cf29c by vincentmele,
  submitted 2026-12-29 20:56 UTC, accepted 2026-12-29 20:59 UTC.
Statement by vincentmele, published 2026-12-29 18:20 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-29 20:59 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_lemma_4_3_minus`;
  13 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_HughesCSP_Paper_pollack_brun_upper_corrected
import Theorems.Thm_MertensTheorems_mertens_second

open LarsenShiftedCarmichael

namespace Lemma3Aux

open Real Finset

/-- Mertens: `∏_{p ≤ z} (1 - 1/p) ≤ C / log z`. -/
private lemma prod_le_inv_log : ∃ C : ℝ, 0 < C ∧ ∀ z : ℕ, 2 ≤ z →
    ∏ p ∈ Nat.primesLE z, (1 - 1 / (p : ℝ)) ≤ C / Real.log z := by
  obtain ⟨M, C, hC, h⟩ := MertensTheorems.mertens_second
  refine ⟨Real.exp (C / Real.log 2 - M), Real.exp_pos _, fun z hz => ?_⟩
  have hz1 : (1 : ℝ) < z := by exact_mod_cast hz
  have hz2 : (2 : ℝ) ≤ z := by exact_mod_cast hz
  have hlogz : 0 < Real.log z := Real.log_pos hz1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsum := h z hz
  have hle : Real.log 2 ≤ Real.log z := Real.log_le_log (by norm_num) hz2
  have hCz : C / Real.log z ≤ C / Real.log 2 :=
    div_le_div_of_nonneg_left hC hlog2 hle
  have hlow : Real.log (Real.log z) + M - C / Real.log 2 ≤
      ∑ p ∈ Nat.primesLE z, (1 : ℝ) / p := by
    have h1 : ∑ p ∈ Nat.primesLE z, (1 : ℝ) / p =
        ∑ p ∈ (Finset.range (z + 1)).filter Nat.Prime, (1 : ℝ) / p := rfl
    rw [h1]
    have := (abs_le.1 hsum).1
    linarith
  have hprod : ∏ p ∈ Nat.primesLE z, (1 - 1 / (p : ℝ)) ≤
      ∏ p ∈ Nat.primesLE z, Real.exp (-(1 / (p : ℝ))) := by
    apply Finset.prod_le_prod
    · intro p hp
      have hp2 : (2 : ℝ) ≤ p := by
        have := (Nat.mem_primesLE.1 hp).2.two_le
        exact_mod_cast this
      have : 1 / (p : ℝ) ≤ 1 := by
        rw [div_le_one (by linarith)]; linarith
      linarith
    · intro p _
      have := Real.add_one_le_exp (-(1 / (p : ℝ)))
      linarith
  rw [← Real.exp_sum, Finset.sum_neg_distrib] at hprod
  refine hprod.trans ?_
  have : Real.exp (-∑ p ∈ Nat.primesLE z, (1 : ℝ) / p) ≤
      Real.exp (-(Real.log (Real.log z) + M - C / Real.log 2)) :=
    Real.exp_le_exp.2 (by linarith)
  refine le_trans this ?_
  have e : Real.exp (-(Real.log (Real.log z) + M - C / Real.log 2)) =
      Real.exp (C / Real.log 2 - M) / Real.log z := by
    rw [show -(Real.log (Real.log z) + M - C / Real.log 2) =
      (C / Real.log 2 - M) + -Real.log (Real.log z) by ring, Real.exp_add, Real.exp_neg,
      Real.exp_log hlogz]
    ring
  rw [e]

/-- The forbidden residue classes at `p` for the pair `k`, `d k - 1` (`p ∣ d r + (p - 1)` means `d r ≡ 1`). -/
private def Om (d p : ℕ) : Finset ℕ := (Finset.range p).filter (fun r => r = 0 ∨ p ∣ d * r + (p - 1))

/-- The number of non-zero forbidden classes. -/
private def nu (d p : ℕ) : ℕ := if p ∣ d then 0 else 1

private lemma Om_of_dvd {d p : ℕ} (hp : p.Prime) (h : p ∣ d) : Om d p = {0} := by
  ext r
  simp only [Om, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
  constructor
  · rintro ⟨_, h0 | h1⟩
    · exact h0
    · exfalso
      have h2 : p ∣ d * r := Dvd.dvd.mul_right h r
      have h3 : p ∣ p - 1 := (Nat.dvd_add_right h2).1 h1
      have h4 := hp.two_le
      have := Nat.le_of_dvd (by omega) h3
      omega
  · rintro rfl
    exact ⟨hp.pos, Or.inl rfl⟩

private lemma Om_of_not_dvd {d p : ℕ} (hp : p.Prime) (h : ¬ p ∣ d) :
    ∃ r₀, 0 < r₀ ∧ r₀ < p ∧ Om d p = {0, r₀} := by
  have := Fact.mk hp
  have ha : (d : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.natCast_eq_zero_iff]
  have key : ∀ r : ℕ, p ∣ d * r + (p - 1) ↔ (r : ZMod p) = (d : ZMod p)⁻¹ := by
    intro r
    rw [← ZMod.natCast_eq_zero_iff]
    have hp1 : 1 ≤ p := hp.one_lt.le
    push_cast [Nat.cast_sub hp1]
    rw [ZMod.natCast_self]
    constructor
    · intro h0
      have h1 : (d : ZMod p) * r = 1 := by linear_combination h0
      calc (r : ZMod p) = (d : ZMod p)⁻¹ * ((d : ZMod p) * r) := by field_simp
        _ = (d : ZMod p)⁻¹ := by rw [h1]; ring
    · intro h0
      rw [h0, mul_inv_cancel₀ ha]; ring
  set r₀ := ((d : ZMod p)⁻¹).val with hr₀
  have hr₀lt : r₀ < p := ZMod.val_lt _
  have hr₀cast : (r₀ : ZMod p) = (d : ZMod p)⁻¹ := ZMod.natCast_zmod_val _
  have hr₀pos : 0 < r₀ := by
    rcases Nat.eq_zero_or_pos r₀ with h0 | h0
    · exfalso
      rw [h0] at hr₀cast
      simp only [Nat.cast_zero] at hr₀cast
      have : (d : ZMod p)⁻¹ = 0 := by linear_combination -hr₀cast
      exact ha (inv_eq_zero.1 this)
    · exact h0
  refine ⟨r₀, hr₀pos, hr₀lt, ?_⟩
  ext r
  simp only [Om, Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hr, h0 | h1⟩
    · exact Or.inl h0
    · right
      have h2 := (key r).1 h1
      have h3 : r = (r : ZMod p).val := (ZMod.val_cast_of_lt hr).symm
      rw [h3, h2]
  · rintro (rfl | rfl)
    · exact ⟨hp.pos, by simp⟩
    · exact ⟨hr₀lt, Or.inr ((key r₀).2 hr₀cast)⟩

private lemma pollack_hyp {d p : ℕ} (hp : p.Prime) :
    0 ∈ Om d p ∧ Om d p ⊆ Finset.range p ∧ nu d p < p ∧ nu d p ≤ 1 ∧
      nu d p + 1 ≤ (Om d p).card ∧ (Om d p).card ≤ 1 + 1 := by
  have hp2 := hp.two_le
  have hsub : Om d p ⊆ Finset.range p := Finset.filter_subset _ _
  have h0 : 0 ∈ Om d p := by
    simp only [Om, Finset.mem_filter, Finset.mem_range]
    exact ⟨hp.pos, by simp⟩
  by_cases h : p ∣ d
  · have e := Om_of_dvd hp h
    have hn : nu d p = 0 := by simp [nu, h]
    rw [e, hn]
    simp
    omega
  · obtain ⟨r₀, hpos, hlt, e⟩ := Om_of_not_dvd hp h
    have hn : nu d p = 1 := by simp [nu, h]
    have hc : (Om d p).card = 2 := by
      rw [e, Finset.card_insert_of_notMem (by simpa using hpos.ne), Finset.card_singleton]
    rw [hn, hc]
    refine ⟨h0, hsub, by omega, le_rfl, le_rfl, le_rfl⟩

private lemma one_le_f {p : ℕ} (hp : 2 ≤ p) : 1 ≤ (1 - 1 / (p : ℝ))⁻¹ := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have h1 : 0 < 1 - 1 / (p : ℝ) := by
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp'
    linarith
  rw [one_le_inv₀ h1]
  have : 0 < 1 / (p : ℝ) := by positivity
  linarith

private lemma prod_nu_le (z d : ℕ) (hd : d ≠ 0) :
    ∏ p ∈ Nat.primesLE z, (1 - (nu d p : ℝ) / p) ≤
      (∏ p ∈ Nat.primesLE z, (1 - 1 / (p : ℝ))) *
        (2 * ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), (1 - 2 / (p : ℝ))⁻¹) := by
  have h1 : ∏ p ∈ Nat.primesLE z, (1 - (nu d p : ℝ) / p) =
      (∏ p ∈ Nat.primesLE z, (1 - 1 / (p : ℝ))) *
        ∏ p ∈ Nat.primesLE z, (if p ∣ d then (1 - 1 / (p : ℝ))⁻¹ else 1) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hp2 : 2 ≤ p := (Nat.mem_primesLE.1 hp).2.two_le
    have hne : (1 - 1 / (p : ℝ)) ≠ 0 := by
      have := one_le_f hp2
      intro h0; rw [h0, inv_zero] at this; linarith
    by_cases h : p ∣ d
    · have hn : nu d p = 0 := by simp [nu, h]
      rw [hn, if_pos h, Nat.cast_zero, zero_div, sub_zero, mul_inv_cancel₀ hne]
    · simp [nu, h]
  have h2 : ∏ p ∈ Nat.primesLE z, (if p ∣ d then (1 - 1 / (p : ℝ))⁻¹ else 1) ≤
      ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ))⁻¹ := by
    rw [← Finset.prod_filter]
    apply Finset.prod_le_prod_of_subset_of_one_le
    · intro p hp
      simp only [Finset.mem_filter] at hp
      exact Nat.mem_primeFactors.2 ⟨(Nat.mem_primesLE.1 hp.1).2, hp.2, hd⟩
    · intro p hp
      have hp2 := (Nat.mem_primesLE.1 (Finset.mem_filter.1 hp).1).2.two_le
      have := one_le_f hp2
      linarith
    · intro p hp _
      exact one_le_f (Nat.prime_of_mem_primeFactors hp).two_le
  have h3 : ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ))⁻¹ ≤
      2 * ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), (1 - 2 / (p : ℝ))⁻¹ := by
    rw [← Finset.prod_filter_not_mul_prod_filter d.primeFactors (fun p => 2 < p)]
    have hA : ∏ p ∈ d.primeFactors.filter (fun p => ¬ 2 < p), (1 - 1 / (p : ℝ))⁻¹ ≤ 2 := by
      have : ∏ p ∈ d.primeFactors.filter (fun p => ¬ 2 < p), (1 - 1 / (p : ℝ))⁻¹ ≤
          ∏ p ∈ ({2} : Finset ℕ), (1 - 1 / (p : ℝ))⁻¹ := by
        apply Finset.prod_le_prod_of_subset_of_one_le
        · intro p hp
          have hp' := Finset.mem_filter.1 hp
          have := (Nat.prime_of_mem_primeFactors hp'.1).two_le
          simp only [Finset.mem_singleton]; omega
        · intro p hp
          exact le_trans zero_le_one (one_le_f (Nat.prime_of_mem_primeFactors
            (Finset.mem_filter.1 hp).1).two_le)
        · intro p hp _
          have : p = 2 := by simpa using hp
          subst this; exact one_le_f le_rfl
      refine this.trans ?_
      norm_num
    have hB : ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), (1 - 1 / (p : ℝ))⁻¹ ≤
        ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), (1 - 2 / (p : ℝ))⁻¹ := by
      apply Finset.prod_le_prod
      · intro p hp
        exact le_trans zero_le_one (one_le_f (Nat.prime_of_mem_primeFactors
          (Finset.mem_filter.1 hp).1).two_le)
      · intro p hp
        have hp' := Finset.mem_filter.1 hp
        have h3 : (3 : ℝ) ≤ p := by exact_mod_cast hp'.2
        have h4 : 0 < 1 - 2 / (p : ℝ) := by
          have : 2 / (p : ℝ) ≤ 2 / 3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h3
          linarith
        apply inv_anti₀ h4
        have : 1 / (p : ℝ) ≤ 2 / (p : ℝ) := by
          apply div_le_div_of_nonneg_right (by norm_num) (by positivity)
        linarith
    have hBnn : 0 ≤ ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), (1 - 1 / (p : ℝ))⁻¹ :=
      le_trans zero_le_one (Finset.one_le_prod (fun p hp => one_le_f (Nat.prime_of_mem_primeFactors
          (Finset.mem_filter.1 hp).1).two_le))
    calc _ ≤ 2 * ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), (1 - 1 / (p : ℝ))⁻¹ :=
          mul_le_mul hA le_rfl hBnn (by norm_num)
      _ ≤ _ := by gcongr
  have hprodnn : 0 ≤ ∏ p ∈ Nat.primesLE z, (1 - 1 / (p : ℝ)) := by
    apply Finset.prod_nonneg
    intro p hp
    have := one_le_f (Nat.mem_primesLE.1 hp).2.two_le
    have hp' : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.1 hp).2.two_le
    have : 1 / (p : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  rw [h1]
  exact mul_le_mul_of_nonneg_left (h2.trans h3) hprodnn

private lemma one_le_P (d : ℕ) :
    1 ≤ ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), (1 - 2 / (p : ℝ))⁻¹ := by
  apply Finset.one_le_prod
  intro p hp
  have hp' := Finset.mem_filter.1 hp
  have h3 : (3 : ℝ) ≤ p := by exact_mod_cast hp'.2
  have h4 : 0 < 1 - 2 / (p : ℝ) := by
    have : 2 / (p : ℝ) ≤ 2 / 3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h3
    linarith
  rw [one_le_inv₀ h4]
  have : 0 < 2 / (p : ℝ) := by positivity
  linarith

private lemma log_pow_bound {x : ℝ} (hx : 3 ≤ x) :
    (1 + Real.log x) ^ 6 * Real.log x ^ 2 ≤ 2 ^ 38 * x ^ (1 / 2 : ℝ) := by
  have hx0 : 0 < x := by linarith
  have hL1 : 1 ≤ Real.log x := by
    have : Real.exp 1 ≤ x := by
      have := Real.exp_one_lt_d9
      linarith
    simpa using Real.log_le_log (Real.exp_pos 1) this
  have hL : Real.log x ≤ 16 * x ^ (1 / 16 : ℝ) := by
    have := Real.log_le_rpow_div hx0.le (show (0:ℝ) < 1 / 16 by norm_num)
    have e : x ^ (1 / 16 : ℝ) / (1 / 16) = 16 * x ^ (1 / 16 : ℝ) := by ring
    linarith
  have h8 : Real.log x ^ 8 ≤ 16 ^ 8 * x ^ (1 / 2 : ℝ) := by
    calc Real.log x ^ 8 ≤ (16 * x ^ (1 / 16 : ℝ)) ^ 8 :=
          pow_le_pow_left₀ (by linarith) hL 8
      _ = 16 ^ 8 * x ^ (1 / 2 : ℝ) := by
          have e : (x ^ (1 / 16 : ℝ)) ^ 8 = x ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
            norm_num
          rw [mul_pow, e]
  calc (1 + Real.log x) ^ 6 * Real.log x ^ 2 ≤ (2 * Real.log x) ^ 6 * Real.log x ^ 2 := by
        gcongr; linarith
    _ = 64 * Real.log x ^ 8 := by ring
    _ ≤ 64 * (16 ^ 8 * x ^ (1 / 2 : ℝ)) := by gcongr
    _ = 2 ^ 38 * x ^ (1 / 2 : ℝ) := by norm_num; ring

private lemma err_bound {C₁ z x : ℝ} (hC₁ : 0 < C₁) (hz1 : 1 ≤ z) (hzx : z ≤ x)
    (hz2sq : z ^ 2 ≤ x ^ (1 / 2 : ℝ)) (hx3 : 3 ≤ x) :
    C₁ * z ^ 2 * (1 + Real.log z) ^ 6 + (z + 1) ≤ (C₁ + 2) * 2 ^ 38 * x / Real.log x ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hL1 : 1 ≤ Real.log x := by
    have : Real.exp 1 ≤ x := by
      have := Real.exp_one_lt_d9
      linarith
    simpa using Real.log_le_log (Real.exp_pos 1) this
  have hlogzx : Real.log z ≤ Real.log x := Real.log_le_log (by linarith) hzx
  have hlz0 : 0 ≤ Real.log z := Real.log_nonneg hz1
  have h1 : (1 + Real.log z) ^ 6 ≤ (1 + Real.log x) ^ 6 := by gcongr
  have h2 : (1 : ℝ) ≤ (1 + Real.log x) ^ 6 := one_le_pow₀ (by linarith)
  have h3 : z + 1 ≤ 2 * z ^ 2 := by nlinarith
  have hE1 : C₁ * z ^ 2 * (1 + Real.log z) ^ 6 + (z + 1) ≤
      (C₁ + 2) * x ^ (1 / 2 : ℝ) * (1 + Real.log x) ^ 6 := by
    calc C₁ * z ^ 2 * (1 + Real.log z) ^ 6 + (z + 1)
        ≤ C₁ * z ^ 2 * (1 + Real.log x) ^ 6 + 2 * z ^ 2 * (1 + Real.log x) ^ 6 := by
          gcongr
          calc z + 1 ≤ 2 * z ^ 2 := h3
            _ = 2 * z ^ 2 * 1 := by ring
            _ ≤ _ := by gcongr
      _ = (C₁ + 2) * z ^ 2 * (1 + Real.log x) ^ 6 := by ring
      _ ≤ (C₁ + 2) * x ^ (1 / 2 : ℝ) * (1 + Real.log x) ^ 6 := by gcongr
  have hE2 : x ^ (1 / 2 : ℝ) * (1 + Real.log x) ^ 6 ≤ 2 ^ 38 * x / Real.log x ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have hb := log_pow_bound hx3
    have hxx : x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x := by
      rw [← Real.rpow_add hx0]; norm_num
    calc x ^ (1 / 2 : ℝ) * (1 + Real.log x) ^ 6 * Real.log x ^ 2
        = x ^ (1 / 2 : ℝ) * ((1 + Real.log x) ^ 6 * Real.log x ^ 2) := by ring
      _ ≤ x ^ (1 / 2 : ℝ) * (2 ^ 38 * x ^ (1 / 2 : ℝ)) := by gcongr
      _ = 2 ^ 38 * (x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ)) := by ring
      _ = 2 ^ 38 * x := by rw [hxx]
  calc _ ≤ _ := hE1
    _ = (C₁ + 2) * (x ^ (1 / 2 : ℝ) * (1 + Real.log x) ^ 6) := by ring
    _ ≤ (C₁ + 2) * (2 ^ 38 * x / Real.log x ^ 2) := by gcongr
    _ = _ := by ring


private lemma large (ι : ℝ) (hι : 0 < ι) : ∃ C X0 : ℝ, 0 < C ∧ 3 ≤ X0 ∧ ∀ (d : ℕ) (x : ℝ), X0 ≤ x →
    ({k : ℕ | 1 ≤ k ∧ (k : ℝ) ≤ x ∧ (d * k - 1).Prime ∧ x ^ ι ≤ (k.minFac : ℝ)}.ncard : ℝ) ≤
      C * (∏ p ∈ d.primeFactors.filter (fun p => 2 < p), (1 - 2 / (p : ℝ))⁻¹) * x /
        Real.log x ^ 2 := by
  obtain ⟨C₁, Z0, hC₁, hZ0, hP⟩ := HughesCSP.Paper.pollack_brun_upper_corrected 1
  obtain ⟨C₂, hC₂, hM⟩ := prod_le_inv_log
  have hι'pos : 0 < min ι (1 / 4) := lt_min hι (by norm_num)
  set ι' := min ι (1 / 4) with hι'
  have hι'le : ι' ≤ ι := min_le_left _ _
  have hι'4 : ι' ≤ 1 / 4 := min_le_right _ _
  set c := ι' / 2 with hc
  have hcpos : 0 < c := by positivity
  refine ⟨2 * C₁ * C₂ / c ^ 2 + (C₁ + 2) * 2 ^ 38,
    max 3 ((4 * (Z0 + 1)) ^ (1 / c)), by positivity, le_max_left _ _, ?_⟩
  intro d x hx
  have hx3 : 3 ≤ x := le_trans (le_max_left _ _) hx
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hxu : 4 * (Z0 + 1) ≤ x ^ c := by
    have := Real.rpow_le_rpow (by positivity) (le_trans (le_max_right _ _) hx) hcpos.le
    rwa [← Real.rpow_mul (by positivity), one_div, inv_mul_cancel₀ hcpos.ne',
      Real.rpow_one] at this
  have hP1 := one_le_P d
  set P := ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), (1 - 2 / (p : ℝ))⁻¹ with hPdef
  have hCpos : 0 < 2 * C₁ * C₂ / c ^ 2 + (C₁ + 2) * 2 ^ 38 := by positivity
  by_cases hd : d = 0
  · subst hd
    have : {k : ℕ | 1 ≤ k ∧ (k : ℝ) ≤ x ∧ (0 * k - 1).Prime ∧ x ^ ι ≤ (k.minFac : ℝ)} = ∅ := by
      ext k; simp [Nat.not_prime_zero]
    rw [this, Set.ncard_empty, Nat.cast_zero]
    exact div_nonneg (mul_nonneg (mul_nonneg hCpos.le (by linarith)) hx0.le) (sq_nonneg _)
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.2 hd
  -- the sifting level
  set u := x ^ c with hu
  set w := x ^ ι' with hw
  have hww : w = u * u := by
    rw [hu, hw, ← Real.rpow_add hx0]; congr 1; rw [hc]; ring
  have hu12 : 12 ≤ u := by linarith
  have hupos : 0 < u := by linarith
  set z : ℕ := ⌊w / 2⌋₊ with hz
  have hz_le : (z : ℝ) ≤ w / 2 := Nat.floor_le (by positivity)
  have hz_gt : w / 2 < z + 1 := Nat.lt_floor_add_one _
  have hz_ge : u ≤ z := by nlinarith
  have hzZ : Z0 ≤ (z : ℝ) := by linarith
  have hz2 : 2 ≤ z := by
    have : (2 : ℝ) ≤ z := by linarith
    exact_mod_cast this
  have hz1 : (1 : ℝ) ≤ z := by linarith
  have hlogu : Real.log u = c * Real.log x := Real.log_rpow hx0 _
  have hL1 : 1 ≤ Real.log x := by
    have : Real.exp 1 ≤ x := by
      have := Real.exp_one_lt_d9
      linarith
    simpa using Real.log_le_log (Real.exp_pos 1) this
  have hlogz : c * Real.log x ≤ Real.log z := by
    rw [← hlogu]; exact Real.log_le_log hupos hz_ge
  have hlzpos : 0 < c * Real.log x := by positivity
  have hwx : w ≤ x := by
    have := Real.rpow_le_rpow_of_exponent_le hx1 (show ι' ≤ 1 by linarith)
    rwa [Real.rpow_one] at this
  have hzx : (z : ℝ) ≤ x := by
    have : 0 < w := by rw [hww]; positivity
    linarith
  have hwsq : w * w ≤ x ^ (1 / 2 : ℝ) := by
    rw [hw, ← Real.rpow_add hx0]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hz2sq : (z : ℝ) ^ 2 ≤ x ^ (1 / 2 : ℝ) := by
    have h0 : (0 : ℝ) ≤ z := by linarith
    have hwpos : 0 < w := by rw [hww]; positivity
    nlinarith
  have hzsqrt : (z : ℝ) ≤ x ^ (1 / 2 : ℝ) := by nlinarith
  -- Pollack's sieve
  have hrange : ∀ p ∈ Nat.primesLE z, 0 ∈ Om d p ∧ Om d p ⊆ Finset.range p ∧ nu d p < p ∧
      nu d p ≤ 1 ∧ nu d p + 1 ≤ (Om d p).card ∧ (Om d p).card ≤ 1 + 1 :=
    fun p hp => pollack_hyp (Nat.mem_primesLE.1 hp).2
  have hpol := hP z hzZ 0 ⌊x⌋₊ (nu d) (Om d) hrange
  have e6 : 3 * (1 + 1) = 6 := rfl
  rw [e6] at hpol
  set T := (Finset.Ioc 0 ⌊x⌋₊).filter
    (fun n : ℕ => ∀ p ∈ Nat.primesLE z, n % p ∉ Om d p) with hT
  have hsub : {k : ℕ | 1 ≤ k ∧ (k : ℝ) ≤ x ∧ (d * k - 1).Prime ∧ x ^ ι ≤ (k.minFac : ℝ)} ⊆
      ↑(T ∪ Finset.Icc 1 (z + 1)) := by
    intro k hk
    obtain ⟨hk1, hkx, hkp, hkm⟩ := hk
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, hT, Finset.mem_filter,
      Finset.mem_Ioc, Finset.mem_Icc]
    by_cases hall : ∀ p ∈ Nat.primesLE z, k % p ∉ Om d p
    · left; exact ⟨⟨hk1, Nat.le_floor hkx⟩, hall⟩
    · right
      push Not at hall
      obtain ⟨p, hp, hkp'⟩ := hall
      have hpp := (Nat.mem_primesLE.1 hp)
      simp only [Om, Finset.mem_filter, Finset.mem_range] at hkp'
      rcases hkp'.2 with h0 | h1
      · exfalso
        have hdvd : p ∣ k := Nat.dvd_of_mod_eq_zero h0
        have hmin : k.minFac ≤ p := Nat.minFac_le_of_dvd hpp.2.two_le hdvd
        have hpz : (p : ℝ) ≤ z := by exact_mod_cast hpp.1
        have hwι : w ≤ x ^ ι := by rw [hw]; exact Real.rpow_le_rpow_of_exponent_le hx1 hι'le
        have hmin' : (k.minFac : ℝ) ≤ p := by exact_mod_cast hmin
        have hwpos : 0 < w := by rw [hww]; positivity
        linarith
      · have hmod : d * k + (p - 1) ≡ d * (k % p) + (p - 1) [MOD p] :=
          ((Nat.mod_modEq k p).symm.mul_left d).add_right (p - 1)
        have hdv0 : p ∣ d * k + (p - 1) := (hmod.dvd_iff dvd_rfl).2 h1
        have hdk : 1 ≤ d * k := Nat.mul_pos hd1 hk1
        have hpos := hpp.2.two_le
        have hdv : p ∣ d * k - 1 := by
          have e : d * k + (p - 1) = (d * k - 1) + p := by omega
          rw [e] at hdv0
          exact (Nat.dvd_add_left (dvd_refl p)).1 hdv0
        have heq := (Nat.prime_dvd_prime_iff_eq hpp.2 hkp).1 hdv
        have hpz : p ≤ z := hpp.1
        have : k ≤ d * k := Nat.le_mul_of_pos_left k hd1
        exact ⟨hk1, by omega⟩
  have hcard : ({k : ℕ | 1 ≤ k ∧ (k : ℝ) ≤ x ∧ (d * k - 1).Prime ∧
      x ^ ι ≤ (k.minFac : ℝ)}.ncard : ℝ) ≤ (T.card : ℝ) + (z + 1) := by
    have h1 : {k : ℕ | 1 ≤ k ∧ (k : ℝ) ≤ x ∧ (d * k - 1).Prime ∧
        x ^ ι ≤ (k.minFac : ℝ)}.ncard ≤ (T ∪ Finset.Icc 1 (z + 1)).card := by
      calc _ ≤ (↑(T ∪ Finset.Icc 1 (z + 1)) : Set ℕ).ncard :=
            Set.ncard_le_ncard hsub (Finset.finite_toSet _)
        _ = _ := Set.ncard_coe_finset _
    have h2 : (T ∪ Finset.Icc 1 (z + 1)).card ≤ T.card + (z + 1) :=
      (Finset.card_union_le _ _).trans (by simp)
    exact_mod_cast h1.trans h2
  -- the main term
  have hB : (((⌊x⌋₊ - 0 : ℕ)) : ℝ) ≤ x := by simpa using Nat.floor_le hx0.le
  have hprodnu := prod_nu_le z d hd
  have hMz := hM z hz2
  have hlz : 0 < Real.log z := lt_of_lt_of_le hlzpos hlogz
  have hnn : 0 ≤ ∏ p ∈ Nat.primesLE z, (1 - (nu d p : ℝ) / p) := by
    apply Finset.prod_nonneg
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.1 hp).2.two_le
    have hn : (nu d p : ℝ) ≤ 1 := by
      have : nu d p ≤ 1 := by unfold nu; split_ifs <;> omega
      exact_mod_cast this
    have : (nu d p : ℝ) / p ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  have hprodnu' : ∏ p ∈ Nat.primesLE z, (1 - (nu d p : ℝ) / p) ≤ C₂ / Real.log z * (2 * P) :=
    hprodnu.trans (mul_le_mul_of_nonneg_right hMz (by linarith))
  have hL0 : 0 < Real.log x := by linarith
  have hmain : C₁ * ((((⌊x⌋₊ - 0 : ℕ)) : ℝ) / Real.log z *
      ∏ p ∈ Nat.primesLE z, (1 - (nu d p : ℝ) / p)) ≤
      (2 * C₁ * C₂ / c ^ 2) * P * x / Real.log x ^ 2 := by
    have h1 : (((⌊x⌋₊ - 0 : ℕ)) : ℝ) / Real.log z *
        ∏ p ∈ Nat.primesLE z, (1 - (nu d p : ℝ) / p) ≤
        x / Real.log z * (C₂ / Real.log z * (2 * P)) :=
      mul_le_mul (div_le_div_of_nonneg_right hB hlz.le) hprodnu' hnn (by positivity)
    have h2 : x / Real.log z * (C₂ / Real.log z * (2 * P)) ≤
        2 * C₂ * P * x / (c * Real.log x) ^ 2 := by
      have e : x / Real.log z * (C₂ / Real.log z * (2 * P)) = 2 * C₂ * P * x / Real.log z ^ 2 := by
        field_simp
      rw [e]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact pow_le_pow_left₀ hlzpos.le hlogz 2
    calc C₁ * _ ≤ C₁ * (2 * C₂ * P * x / (c * Real.log x) ^ 2) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) hC₁.le
      _ = _ := by field_simp
  -- the error term
  have hE := err_bound hC₁ hz1 hzx hz2sq hx3
  have hE3 : (C₁ + 2) * 2 ^ 38 * x / Real.log x ^ 2 ≤
      (C₁ + 2) * 2 ^ 38 * P * x / Real.log x ^ 2 := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ (C₁ + 2) * 2 ^ 38) hP1) hx0.le
  calc _ ≤ (T.card : ℝ) + (z + 1) := hcard
    _ ≤ C₁ * (((⌊x⌋₊ - 0 : ℕ) : ℝ) / Real.log z *
          ∏ p ∈ Nat.primesLE z, (1 - (nu d p : ℝ) / p)) +
        C₁ * (z : ℝ) ^ 2 * (1 + Real.log z) ^ 6 + (z + 1) := by linarith
    _ ≤ (2 * C₁ * C₂ / c ^ 2) * P * x / Real.log x ^ 2 +
        (C₁ + 2) * 2 ^ 38 * P * x / Real.log x ^ 2 := by linarith [hmain, hE, hE3]
    _ = _ := by ring

private lemma ncard_le_x (ι : ℝ) (d : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    ({k : ℕ | 1 ≤ k ∧ (k : ℝ) ≤ x ∧ (d * k - 1).Prime ∧ x ^ ι ≤ (k.minFac : ℝ)}.ncard : ℝ) ≤ x := by
  have hsub : {k : ℕ | 1 ≤ k ∧ (k : ℝ) ≤ x ∧ (d * k - 1).Prime ∧ x ^ ι ≤ (k.minFac : ℝ)} ⊆
      ↑(Finset.Icc 1 ⌊x⌋₊) := by
    intro k hk
    exact Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨hk.1, Nat.le_floor hk.2.1⟩)
  have h1 := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset, Nat.card_Icc] at h1
  have h2 : ((⌊x⌋₊ + 1 - 1 : ℕ) : ℝ) ≤ x := by simpa using Nat.floor_le hx
  exact (by exact_mod_cast h1 : _ ≤ ((⌊x⌋₊ + 1 - 1 : ℕ) : ℝ)).trans h2

end Lemma3Aux

open Lemma3Aux in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_lemma_4_3_minus (ι : ℝ) (hι : 0 < ι) :
    ∃ C : ℝ, ∀ (d : ℕ) (x : ℝ), 2 ≤ x →
      ({k : ℕ | 1 ≤ k ∧ (k : ℝ) ≤ x ∧ (d * k - 1).Prime ∧ x ^ ι ≤ (k.minFac : ℝ)}.ncard : ℝ) ≤
        C * (∏ p ∈ d.primeFactors.filter (fun p => 2 < p), (1 - 2 / (p : ℝ))⁻¹) * x /
          Real.log x ^ 2 := by
  obtain ⟨C, X0, hC, hX0, h⟩ := large ι hι
  refine ⟨C + Real.log X0 ^ 2, fun d x hx => ?_⟩
  have hP1 := one_le_P d
  set P := ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), (1 - 2 / (p : ℝ))⁻¹ with hPdef
  have hx0 : 0 < x := by linarith
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogX : 0 ≤ Real.log X0 ^ 2 := sq_nonneg _
  by_cases hbig : X0 ≤ x
  · refine (h d x hbig).trans ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ hx0.le
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    linarith
  · push Not at hbig
    refine (ncard_le_x ι d x hx0.le).trans ?_
    rw [le_div_iff₀ (by positivity)]
    have hlx : Real.log x ≤ Real.log X0 := Real.log_le_log hx0 hbig.le
    have h1 : Real.log x ^ 2 ≤ Real.log X0 ^ 2 := pow_le_pow_left₀ hL.le hlx 2
    have h2 : Real.log X0 ^ 2 ≤ (C + Real.log X0 ^ 2) * P := by
      have h3 := le_mul_of_one_le_right hlogX hP1
      have h4 : 0 ≤ C * P := mul_nonneg hC.le (by linarith)
      nlinarith
    calc x * Real.log x ^ 2 ≤ x * ((C + Real.log X0 ^ 2) * P) := by gcongr; linarith
      _ = _ := by ring
