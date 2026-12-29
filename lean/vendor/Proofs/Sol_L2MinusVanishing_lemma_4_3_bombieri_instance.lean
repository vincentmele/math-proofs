/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `L2MinusVanishing.lemma_4_3_bombieri_instance`, Prove2Me theorem e6a868cd-9bd6-5d92-9df9-15b1ac0c56d0
  https://prove2.me/theorems/e6a868cd-9bd6-5d92-9df9-15b1ac0c56d0
Submission 96a79acc-6153-4cdb-8666-3e6f53b96a85 by vincentmele,
  submitted 2026-12-27 01:52 UTC, accepted 2026-12-27 01:59 UTC.
Statement by vincentmele, published 2026-12-26 20:34 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 01:59 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_L2MinusVanishing_lemma_4_3_bombieri_instance`;
  16 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import Theorems.Thm_ArtinPrimitiveRoots_mertens_product
import Theorems.Thm_ABCarmichael_bombieri_vinogradov

open L2MinusVanishing

namespace P245E43

private lemma li_nonneg {y : ℝ} (hy : 2 ≤ y) : 0 ≤ li y := by
  unfold li
  apply intervalIntegral.integral_nonneg hy
  intro s hs
  have : 0 ≤ Real.log s := Real.log_nonneg (by linarith [hs.1])
  positivity

private lemma li_le {y : ℝ} (hy : 2 ≤ y) : li y ≤ y / Real.log 2 := by
  unfold li
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  calc ∫ t in (2 : ℝ)..y, 1 / Real.log t ≤ ∫ t in (2 : ℝ)..y, 1 / Real.log 2 := by
        apply intervalIntegral.integral_mono_on hy
        · apply ContinuousOn.intervalIntegrable
          apply ContinuousOn.div continuousOn_const (Real.continuousOn_log.mono ?_)
          · intro t ht
            rw [Set.uIcc_of_le hy] at ht
            exact (Real.log_pos (by linarith [ht.1])).ne'
          · intro t ht
            rw [Set.uIcc_of_le hy] at ht
            simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
            linarith [ht.1]
        · exact intervalIntegrable_const
        · intro t ht
          apply one_div_le_one_div_of_le hl
          exact Real.log_le_log (by norm_num) ht.1
    _ = (y - 2) / Real.log 2 := by simp [div_eq_mul_inv]
    _ ≤ y / Real.log 2 := by
        apply div_le_div_of_nonneg_right _ hl.le
        linarith

private lemma two_le_inv_log : 1 / Real.log 2 ≤ 2 := by
  have := Real.log_two_gt_d9
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- trivial bound for primes in a progression -/
private lemma piAP_le_div {y : ℝ} (hy : 0 ≤ y) (q : ℕ) (hq : 0 < q) (a : ℤ) :
    (piAP y q a : ℝ) ≤ y / q + 1 := by
  unfold piAP
  set S := (Finset.Icc 1 ⌊y⌋₊).filter fun p : ℕ => p.Prime ∧ (p : ℤ) ≡ a [ZMOD q]
  have hinj : Set.InjOn (fun p : ℕ => p / q) (S : Set ℕ) := by
    intro p hp p' hp' h
    simp only [S, Finset.coe_filter, Finset.mem_Icc, Set.mem_setOf_eq] at hp hp'
    have h1 : (p : ℤ) ≡ (p' : ℤ) [ZMOD q] := hp.2.2.trans hp'.2.2.symm
    rw [Int.natCast_modEq_iff] at h1
    have := Nat.div_add_mod p q
    have := Nat.div_add_mod p' q
    simp only at h
    unfold Nat.ModEq at h1
    rw [h] at *
    nlinarith
  have hmaps : ∀ p ∈ S, p / q ∈ Finset.range (⌊y⌋₊ / q + 1) := by
    intro p hp
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hp
    simp only [Finset.mem_range]
    have := Nat.div_le_div_right (c := q) hp.1.2
    omega
  have hcard := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [Finset.card_range] at hcard
  have h2 : ((⌊y⌋₊ / q : ℕ) : ℝ) ≤ y / q := by
    calc ((⌊y⌋₊ / q : ℕ) : ℝ) ≤ (⌊y⌋₊ : ℝ) / q := Nat.cast_div_le
      _ ≤ y / q := div_le_div_of_nonneg_right (Nat.floor_le hy) (by positivity)
  calc (S.card : ℝ) ≤ ((⌊y⌋₊ / q + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
    _ ≤ y / q + 1 := by push_cast; linarith

private lemma Ebv_le (x : ℝ) (hx : 2 ≤ x) (q : ℕ) (hq : 0 < q) (hqx : (q : ℝ) ≤ x) :
    Ebv x q ≤ 4 * x / (Nat.totient q : ℝ) := by
  have hφ : (1 : ℝ) ≤ Nat.totient q := by exact_mod_cast Nat.totient_pos.2 hq
  have hφq : (Nat.totient q : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  unfold Ebv
  apply Real.sSup_le
  · rintro _ ⟨⟨y, l⟩, ⟨h1, h2, h3, h4⟩, rfl⟩
    simp only
    have hli0 := li_nonneg h1
    have hli := li_le h1
    have hp0 : (0 : ℝ) ≤ piAP y q l := Nat.cast_nonneg _
    have hp := piAP_le_div (by linarith : 0 ≤ y) q hq l
    have e1 : y / q ≤ x / (Nat.totient q : ℝ) := by
      calc y / q ≤ x / q := div_le_div_of_nonneg_right h2 hqpos.le
        _ ≤ x / (Nat.totient q : ℝ) := div_le_div_of_nonneg_left (by linarith) (by linarith) hφq
    have e2 : (1 : ℝ) ≤ x / (Nat.totient q : ℝ) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    have e3 : li y / (Nat.totient q : ℝ) ≤ 2 * x / (Nat.totient q : ℝ) := by
      apply div_le_div_of_nonneg_right _ (by linarith)
      calc li y ≤ y / Real.log 2 := hli
        _ = y * (1 / Real.log 2) := by ring
        _ ≤ y * 2 := mul_le_mul_of_nonneg_left two_le_inv_log (by linarith)
        _ ≤ 2 * x := by linarith
    have e4 : 0 ≤ li y / (Nat.totient q : ℝ) := by positivity
    rw [abs_le]
    have : 4 * x / (Nat.totient q : ℝ) = x / (Nat.totient q : ℝ) + x / (Nat.totient q : ℝ) +
        2 * x / (Nat.totient q : ℝ) := by ring
    constructor <;> linarith
  · positivity

private lemma prod_mono_of_one_le {α : Type*} [DecidableEq α] {s t : Finset α} (h : s ⊆ t) (f : α → ℝ)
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
private noncomputable def gp (y : ℝ) : ℝ := ∏ p ∈ (Finset.range (⌊y⌋₊ + 1)).filter Nat.Prime, (1 - 1 / (p : ℝ))⁻¹

private lemma factor_ge_one {p : ℕ} (hp : p.Prime) : 1 ≤ (1 - 1 / (p : ℝ))⁻¹ := by
  have : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h3 : 0 < 1 - 1 / (p : ℝ) := by
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) this
    linarith
  rw [one_le_inv₀ h3]
  have : 0 < 1 / (p : ℝ) := by positivity
  linarith

private lemma gp_ge_one (y : ℝ) : 1 ≤ gp y := by
  unfold gp
  calc (1 : ℝ) = ∏ p ∈ (Finset.range (⌊y⌋₊ + 1)).filter Nat.Prime, (1 : ℝ) := by simp
    _ ≤ _ := Finset.prod_le_prod (fun _ _ => zero_le_one) fun p hp =>
        factor_ge_one (Finset.mem_filter.1 hp).2

private lemma mertens_bound : ∃ CM : ℝ, 1 ≤ CM ∧ ∀ y : ℝ, 2 ≤ y → gp y ≤ CM * Real.log y := by
  have hT := ArtinPrimitiveRoots.mertens_product
  have hc : 0 < Real.exp (-Real.eulerMascheroniConstant) := Real.exp_pos _
  have hev := hT.eventually (lt_mem_nhds (show Real.exp (-Real.eulerMascheroniConstant) / 2 <
    Real.exp (-Real.eulerMascheroniConstant) by linarith))
  obtain ⟨y0, hy0⟩ := Filter.eventually_atTop.1 hev
  set c := Real.exp (-Real.eulerMascheroniConstant) / 2 with hcdef
  have hcpos : 0 < c := by positivity
  set y1 := max y0 2 with hy1
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hgp_mono : ∀ y y' : ℝ, y ≤ y' → gp y ≤ gp y' := by
    intro y y' h
    unfold gp
    apply prod_mono_of_one_le
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
      exact ⟨by have := Nat.floor_le_floor h; omega, hp.2⟩
    · intro p hp
      exact factor_ge_one (Finset.mem_filter.1 hp).2
  refine ⟨max (max 1 (1 / c)) (gp y1 / Real.log 2), le_trans (le_max_left _ _) (le_max_left _ _), ?_⟩
  intro y hy
  have hlogy : 0 < Real.log y := Real.log_pos (by linarith)
  by_cases hyy : y1 ≤ y
  · have h1 := hy0 y (le_trans (le_max_left _ _) hyy)
    have hmp : ArtinPrimitiveRoots.mertensProduct y * Real.log y > c := h1
    have hgp : gp y = (ArtinPrimitiveRoots.mertensProduct y)⁻¹ := by
      unfold gp ArtinPrimitiveRoots.mertensProduct
      rw [Finset.prod_inv_distrib]
    rw [hgp]
    have hmpos : 0 < ArtinPrimitiveRoots.mertensProduct y := by
      by_contra hneg
      push_neg at hneg
      have : ArtinPrimitiveRoots.mertensProduct y * Real.log y ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hneg hlogy.le
      linarith
    rw [inv_eq_one_div, div_le_iff₀ hmpos]
    have : 1 / c ≤ max (max 1 (1 / c)) (gp y1 / Real.log 2) := le_trans (le_max_right _ _) (le_max_left _ _)
    have h3 : 1 ≤ (1 / c) * c := by rw [one_div, inv_mul_cancel₀ hcpos.ne']
    calc (1 : ℝ) ≤ (1 / c) * c := h3
      _ ≤ (1 / c) * (ArtinPrimitiveRoots.mertensProduct y * Real.log y) :=
          mul_le_mul_of_nonneg_left hmp.le (by positivity)
      _ ≤ max (max 1 (1 / c)) (gp y1 / Real.log 2) * (ArtinPrimitiveRoots.mertensProduct y * Real.log y) :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = max (max 1 (1 / c)) (gp y1 / Real.log 2) * Real.log y * ArtinPrimitiveRoots.mertensProduct y := by ring
  · push_neg at hyy
    calc gp y ≤ gp y1 := hgp_mono y y1 hyy.le
      _ = (gp y1 / Real.log 2) * Real.log 2 := by field_simp
      _ ≤ (gp y1 / Real.log 2) * Real.log y := by
          apply mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) hy)
          have := gp_ge_one y1
          positivity
      _ ≤ max (max 1 (1 / c)) (gp y1 / Real.log 2) * Real.log y :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hlogy.le

private lemma totient_sqfree (d : ℕ) (hd : Squarefree d) :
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

private lemma factor_le_pow {p : ℕ} (hp : p.Prime) : 1 + 4 / ((p : ℝ) - 1) ≤ ((1 - 1 / (p : ℝ))⁻¹) ^ 4 := by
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
private lemma sum_sqfree_le (D : Finset ℕ) (y : ℝ) (hD : ∀ d ∈ D, Squarefree d ∧ (d : ℝ) ≤ y) :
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

private lemma Ebv_nonneg (x : ℝ) (q : ℕ) : 0 ≤ Ebv x q := by
  unfold Ebv
  apply Real.sSup_nonneg
  rintro _ ⟨_, _, rfl⟩
  exact abs_nonneg _

private lemma bv_term (y : ℝ) (q j : ℕ) :
    (((Finset.range (⌊y⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ p ≡ j [MOD q])).card : ℝ) -
        (∫ t in (2 : ℝ)..y, 1 / Real.log t) / (Nat.totient q : ℝ) =
      (piAP y q (j : ℤ) : ℝ) - li y / (Nat.totient q : ℝ) := by
  have : ((Finset.range (⌊y⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ p ≡ j [MOD q])) =
      (Finset.Icc 1 ⌊y⌋₊).filter fun p : ℕ => p.Prime ∧ (p : ℤ) ≡ (j : ℤ) [ZMOD q] := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, Int.natCast_modEq_iff]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h2.one_le, by omega⟩, h2, h3⟩
    · rintro ⟨⟨_, h1⟩, h2, h3⟩; exact ⟨by omega, h2, h3⟩
  rw [this]
  rfl

private lemma exists_near (x : ℝ) (hx : 2 ≤ x) (δ : ℝ) (hδ : 0 < δ) (q : ℕ) :
    ∃ (y : ℝ) (j : ℕ), 2 ≤ y ∧ y ≤ x ∧ Nat.Coprime j q ∧
      (0 < q → Ebv x q ≤ |(piAP y q (j : ℤ) : ℝ) - li y / (Nat.totient q : ℝ)| + δ) := by
  by_cases hq : q = 0
  · exact ⟨2, 1, le_rfl, hx, by simp [hq], fun h => absurd hq h.ne'⟩
  have hq0 : 0 < q := Nat.pos_of_ne_zero hq
  have hne : ((fun yl : ℝ × ℕ => |(piAP yl.1 q yl.2 : ℝ) - li yl.1 / (Nat.totient q : ℝ)|) ''
      {yl : ℝ × ℕ | 2 ≤ yl.1 ∧ yl.1 ≤ x ∧ yl.2 < q ∧ Nat.Coprime yl.2 q}).Nonempty := by
    refine ⟨_, ⟨(2, 1 % q), ⟨le_rfl, hx, Nat.mod_lt _ hq0, ?_⟩, rfl⟩⟩
    rcases Nat.lt_or_ge 1 q with h | h
    · rw [Nat.mod_eq_of_lt h]; exact Nat.coprime_one_left _
    · have : q = 1 := by omega
      subst this; simp
  have hlt : sSup ((fun yl : ℝ × ℕ => |(piAP yl.1 q yl.2 : ℝ) - li yl.1 / (Nat.totient q : ℝ)|) ''
      {yl : ℝ × ℕ | 2 ≤ yl.1 ∧ yl.1 ≤ x ∧ yl.2 < q ∧ Nat.Coprime yl.2 q}) - δ <
      sSup ((fun yl : ℝ × ℕ => |(piAP yl.1 q yl.2 : ℝ) - li yl.1 / (Nat.totient q : ℝ)|) ''
      {yl : ℝ × ℕ | 2 ≤ yl.1 ∧ yl.1 ≤ x ∧ yl.2 < q ∧ Nat.Coprime yl.2 q}) := by linarith
  obtain ⟨_, ⟨⟨y, l⟩, ⟨h1, h2, h3, h4⟩, rfl⟩, hv⟩ := exists_lt_of_lt_csSup hne hlt
  exact ⟨y, l, h1, h2, h4, fun _ => by unfold Ebv; simp only at hv; linarith⟩

end P245E43

open P245E43 in
theorem _root_.P2MRelease.sol_L2MinusVanishing_lemma_4_3_bombieri_instance (U₁ : ℝ) (hU₁ : 0 < U₁) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ K : ℝ, ∀ x : ℝ, 2 ≤ x → (4 : ℝ) ≤ Real.log x ^ 2 →
      ∑ d ∈ (Finset.range ⌈x ^ (1 / 2 : ℝ) / (4 * Real.log x ^ C₁)⌉₊).filter
          (fun d : ℕ => (d : ℝ) < x ^ (1 / 2 : ℝ) / (4 * Real.log x ^ C₁) ∧ Squarefree d),
          (2 : ℝ) ^ d.primeFactors.card * Ebv x (d * 4) ≤
        K * x / ((Nat.totient 4 : ℝ) * Real.log x ^ U₁) := by
  obtain ⟨B, C, hB, hBV⟩ := ABCarmichael.bombieri_vinogradov (2 * U₁ + 4) (by positivity)
  obtain ⟨CM, hCM1, hCM⟩ := mertens_bound
  set C' := max C 0 + 1 with hC'
  have hC'pos : 0 < C' := by have := le_max_right C 0; linarith
  refine ⟨B, hB, 4 * Real.sqrt C' * CM ^ 2, ?_⟩
  intro x hx hlog
  set L := Real.log x with hL
  have hLpos : 0 < L := Real.log_pos (by linarith)
  have hL2 : 2 ≤ L := by nlinarith
  have hφ4 : (Nat.totient 4 : ℝ) = 2 := by
    have : Nat.totient 4 = 2 := by decide
    rw [this]; norm_num
  rw [hφ4]
  set X := x ^ (1 / 2 : ℝ) / (4 * L ^ B) with hX
  set D := (Finset.range ⌈X⌉₊).filter (fun d : ℕ => (d : ℝ) < X ∧ Squarefree d) with hD
  have hLB : 1 ≤ L ^ B := Real.one_le_rpow (by linarith) hB.le
  have hLU : 0 < L ^ U₁ := Real.rpow_pos_of_pos hLpos _
  have hxs0 : 0 < x ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have hxsqrt : x ^ (1 / 2 : ℝ) ≤ x := by
    calc x ^ (1 / 2 : ℝ) ≤ x ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = x := Real.rpow_one x
  have hmem : ∀ d ∈ D, Squarefree d ∧ 0 < d ∧ (d : ℝ) < X := by
    intro d hd
    simp only [hD, Finset.mem_filter, Finset.mem_range] at hd
    exact ⟨hd.2.2, hd.2.2.ne_zero.bot_lt, hd.2.1⟩
  have h4d : ∀ d ∈ D, ((d * 4 : ℕ) : ℝ) ≤ x ^ (1 / 2 : ℝ) / L ^ B := by
    intro d hd
    have h := (hmem d hd).2.2
    rw [hX, lt_div_iff₀ (by positivity)] at h
    push_cast
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  have hRHSnn : 0 ≤ (4 * Real.sqrt C' * CM ^ 2) * x / (2 * L ^ U₁) := by positivity
  by_cases hDe : D = ∅
  · rw [hDe]; simpa using hRHSnn
  have hN : 0 < D.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hDe)
  set A := 2 * U₁ + 4 with hA
  have hLA : 0 < L ^ A := Real.rpow_pos_of_pos hLpos _
  set δ := x / (L ^ A * D.card) with hδ
  have hδpos : 0 < δ := by positivity
  choose y j hy2 hyx hjc hnear using exists_near x hx δ hδpos
  have hbv := hBV x hx y j (fun q => ⟨hy2 q, hyx q⟩) hjc
  set val : ℕ → ℝ := fun q => |(piAP (y q) q (j q : ℤ) : ℝ) - li (y q) / (Nat.totient q : ℝ)| with hval
  have hbv' : ∑ q ∈ Finset.Icc 1 ⌊x ^ (1 / 2 : ℝ) * L ^ (-B)⌋₊, val q ≤ C * x / L ^ A := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun q _ => ?_)) hbv
    simp only [hval]
    rw [← bv_term]
  have hSa : ∑ d ∈ D, Ebv x (d * 4) ≤ C' * x / L ^ A := by
    calc ∑ d ∈ D, Ebv x (d * 4) ≤ ∑ d ∈ D, (val (d * 4) + δ) := by
          apply Finset.sum_le_sum
          intro d hd
          have := hnear (d * 4) (by have := (hmem d hd).2.1; omega)
          simpa [hval] using this
      _ = ∑ d ∈ D, val (d * 4) + D.card * δ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ C * x / L ^ A + x / L ^ A := by
          have h1 : ∑ d ∈ D, val (d * 4) ≤ C * x / L ^ A := by
            refine le_trans ?_ hbv'
            have hinj : Set.InjOn (fun d : ℕ => d * 4) (D : Set ℕ) := by
              intro a _ b _ hab
              exact Nat.eq_of_mul_eq_mul_right (by norm_num) hab
            rw [← Finset.sum_image hinj (f := val)]
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro q hq
              obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hq
              have hd0 := (hmem d hd).2.1
              rw [Finset.mem_Icc]
              refine ⟨by omega, Nat.le_floor ?_⟩
              have := h4d d hd
              rw [Real.rpow_neg hLpos.le, ← div_eq_mul_inv]
              exact this
            · intro q _ _
              exact abs_nonneg _
          have h2 : (D.card : ℝ) * δ = x / L ^ A := by
            rw [hδ]; field_simp
          rw [h2]; linarith
      _ ≤ C' * x / L ^ A := by
          rw [← add_div]
          apply div_le_div_of_nonneg_right _ hLA.le
          have := le_max_left C 0
          nlinarith
  -- Cauchy-Schwarz
  set a : ℕ → ℝ := fun d => Ebv x (d * 4) with ha
  set w : ℕ → ℝ := fun d => (2 : ℝ) ^ d.primeFactors.card with hw
  have ha0 : ∀ d, 0 ≤ a d := fun d => Ebv_nonneg x _
  have hCS : (∑ d ∈ D, w d * a d) ^ 2 ≤ (∑ d ∈ D, a d) * ∑ d ∈ D, w d ^ 2 * a d := by
    have := Finset.sum_mul_sq_le_sq_mul_sq D (fun d => Real.sqrt (a d)) (fun d => w d * Real.sqrt (a d))
    have e1 : ∀ d, Real.sqrt (a d) * (w d * Real.sqrt (a d)) = w d * a d := by
      intro d
      have := Real.mul_self_sqrt (ha0 d)
      calc Real.sqrt (a d) * (w d * Real.sqrt (a d)) = w d * (Real.sqrt (a d) * Real.sqrt (a d)) := by ring
        _ = w d * a d := by rw [this]
    have e2 : ∀ d, Real.sqrt (a d) ^ 2 = a d := fun d => Real.sq_sqrt (ha0 d)
    have e3 : ∀ d, (w d * Real.sqrt (a d)) ^ 2 = w d ^ 2 * a d := by
      intro d; rw [mul_pow, e2]
    simp only [e1, e2, e3] at this
    exact this
  have hSw : ∑ d ∈ D, w d ^ 2 * a d ≤ 4 * x * (CM * L) ^ 4 := by
    have hgp : gp x ≤ CM * L := hCM x hx
    have hgp0 : 0 ≤ gp x := le_trans zero_le_one (gp_ge_one x)
    calc ∑ d ∈ D, w d ^ 2 * a d ≤ ∑ d ∈ D, 4 * x * ((4 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) := by
          apply Finset.sum_le_sum
          intro d hd
          obtain ⟨hsq, hd0, hdX⟩ := hmem d hd
          have hq0 : 0 < d * 4 := by omega
          have hqx : ((d * 4 : ℕ) : ℝ) ≤ x := by
            refine le_trans (h4d d hd) ?_
            calc x ^ (1 / 2 : ℝ) / L ^ B ≤ x ^ (1 / 2 : ℝ) := div_le_self hxs0.le hLB
              _ ≤ x := hxsqrt
          have h1 := Ebv_le x hx (d * 4) hq0 hqx
          have hφd : (0 : ℝ) < Nat.totient d := by exact_mod_cast Nat.totient_pos.2 hd0
          have hφle : (Nat.totient d : ℝ) ≤ Nat.totient (d * 4) := by
            exact_mod_cast Nat.le_of_dvd (Nat.totient_pos.2 hq0) (Nat.totient_dvd_of_dvd (dvd_mul_right d 4))
          have h2 : 4 * x / (Nat.totient (d * 4) : ℝ) ≤ 4 * x / (Nat.totient d : ℝ) :=
            div_le_div_of_nonneg_left (by linarith) hφd hφle
          have hw2 : w d ^ 2 = (4 : ℝ) ^ d.primeFactors.card := by
            simp only [hw]; rw [← pow_mul, mul_comm, pow_mul]; norm_num
          rw [hw2]
          have h4pos : (0 : ℝ) < (4 : ℝ) ^ d.primeFactors.card := by positivity
          calc (4 : ℝ) ^ d.primeFactors.card * a d ≤ (4 : ℝ) ^ d.primeFactors.card * (4 * x / (Nat.totient d : ℝ)) :=
                mul_le_mul_of_nonneg_left (le_trans h1 h2) h4pos.le
            _ = 4 * x * ((4 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) := by ring
      _ = 4 * x * ∑ d ∈ D, (4 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ) := by
          rw [Finset.mul_sum]
      _ ≤ 4 * x * gp x ^ 4 := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          apply sum_sqfree_le
          intro d hd
          refine ⟨(hmem d hd).1, ?_⟩
          have hdX := (hmem d hd).2.2
          have : X ≤ x := by
            rw [hX]
            calc x ^ (1 / 2 : ℝ) / (4 * L ^ B) ≤ x ^ (1 / 2 : ℝ) :=
                  div_le_self hxs0.le (by linarith)
              _ ≤ x := hxsqrt
          linarith
      _ ≤ 4 * x * (CM * L) ^ 4 := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          exact pow_le_pow_left₀ hgp0 hgp 4
  -- put together
  have hLA' : L ^ A = (L ^ U₁) ^ 2 * L ^ 4 := by
    rw [hA, Real.rpow_add hLpos]
    have e1 : L ^ (2 * U₁) = (L ^ U₁) ^ 2 := by
      rw [show 2 * U₁ = U₁ * 2 by ring, Real.rpow_mul hLpos.le, Real.rpow_two]
    have e2 : L ^ (4 : ℝ) = L ^ 4 := by
      simpa using Real.rpow_natCast L 4
    rw [e1, e2]
  set S := ∑ d ∈ D, w d * a d with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun d _ => mul_nonneg (by positivity) (ha0 d)
  have hSa0 : 0 ≤ ∑ d ∈ D, a d := Finset.sum_nonneg fun d _ => ha0 d
  have hsq : S ^ 2 ≤ (2 * Real.sqrt C' * CM ^ 2 * x / L ^ U₁) ^ 2 := by
    calc S ^ 2 ≤ (∑ d ∈ D, a d) * ∑ d ∈ D, w d ^ 2 * a d := hCS
      _ ≤ (C' * x / L ^ A) * (4 * x * (CM * L) ^ 4) :=
          mul_le_mul hSa hSw (Finset.sum_nonneg fun d _ => mul_nonneg (by positivity) (ha0 d)) (by positivity)
      _ = (2 * Real.sqrt C' * CM ^ 2 * x / L ^ U₁) ^ 2 := by
          have hs := Real.sq_sqrt hC'pos.le
          rw [hLA']
          simp only [div_pow, mul_pow]
          rw [hs]
          field_simp
          ring
  have hT0 : 0 ≤ 2 * Real.sqrt C' * CM ^ 2 * x / L ^ U₁ := by positivity
  have hSle : S ≤ 2 * Real.sqrt C' * CM ^ 2 * x / L ^ U₁ := by
    by_contra h
    push_neg at h
    nlinarith
  calc S ≤ 2 * Real.sqrt C' * CM ^ 2 * x / L ^ U₁ := hSle
    _ = 4 * Real.sqrt C' * CM ^ 2 * x / (2 * L ^ U₁) := by field_simp; ring
