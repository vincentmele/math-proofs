/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246q_plus_kills`, Prove2Me theorem e90baf7d-51a2-5cc7-b72e-202695590a0b
  https://prove2.me/theorems/e90baf7d-51a2-5cc7-b72e-202695590a0b
Submission bfb32bb9-191e-43e1-b643-ba5c9ab810a3 by vincentmele,
  submitted 2026-12-30 22:30 UTC, accepted 2026-12-30 22:33 UTC.
Statement by vincentmele, published 2026-12-30 22:24 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 22:33 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246q_plus_kills`;
  8 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_LarsenShiftedCarmichael_lemma_4_3_minus
import Theorems.Thm_LarsenShiftedCarmichael_p246q_hsum

open LarsenShiftedCarmichael

namespace QKP

/-- the `k ≤ 2Z/m` such that `m k - 1` is prime, with `minFac k ≥ (2Z/m)^(1/2)` -/
private def QS (Z m : ℕ) : Set ℕ := {k : ℕ | 1 ≤ k ∧ (k : ℝ) ≤ 2 * Z / m ∧ (m * k - 1).Prime ∧
      (2 * (Z : ℝ) / m) ^ (1 / 2 : ℝ) ≤ (k.minFac : ℝ)}

private noncomputable def QF (Z m : ℕ) : Finset ℕ := open Classical in (Finset.Icc 1 (2 * Z)).filter (fun k =>
      (k : ℝ) ≤ 2 * Z / m ∧ (m * k - 1).Prime ∧ (2 * (Z : ℝ) / m) ^ (1 / 2 : ℝ) ≤ (k.minFac : ℝ))

private def KS (Y Z : ℕ) : Set ℕ :=
  {p : ℕ | p.Prime ∧ Z < p ∧ p ≤ 2 * Z ∧ ∃ q : ℕ, q.Prime ∧ Y < q ∧ q ∣ p + 1}

private lemma QF_eq (Z m : ℕ) (hm1 : 1 ≤ m) : (↑(QF Z m) : Set ℕ) = QS Z m := by
  classical
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  ext k
  simp only [QF, QS, Finset.coe_filter, Finset.mem_Icc, Set.mem_setOf_eq]
  constructor
  · rintro ⟨⟨h1, _⟩, h2, h3, h4⟩; exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨⟨h1, ?_⟩, h2, h3, h4⟩
    have : (k : ℝ) ≤ 2 * Z := by
      refine h2.trans ?_
      rw [div_le_iff₀ (by linarith)]
      have : (0 : ℝ) ≤ 2 * Z := by positivity
      nlinarith
    exact_mod_cast this

private lemma cover_card (Y Z : ℕ) (hY4 : 4 ≤ Y) (hYZ : Y ≤ Z) (h2Z : 2 * (Z : ℝ) ≤ (Y : ℝ) ^ 2) :
    ((KS Y Z).ncard : ℝ) ≤ ∑ m ∈ Finset.Icc 1 (2 * Z / Y), ((QS Z m).ncard : ℝ) := by
  classical
  set Mn : ℕ := 2 * Z / Y with hMn
  have hMn_mul : Mn * Y ≤ 2 * Z := Nat.div_mul_le_self _ _
  have hYpos : (0 : ℝ) < Y := by exact_mod_cast (by omega : 0 < Y)
  have hcover : KS Y Z ⊆ ↑((Finset.Icc 1 Mn).biUnion (fun m => (QF Z m).image (fun k => m * k - 1))) := by
    intro p hp
    obtain ⟨hpp, hZp, hp2Z, q, hqp, hYq, hqd⟩ := hp
    obtain ⟨c, hc⟩ := hqd
    have hp2 := hpp.two_le
    have hc1 : 1 ≤ c := by
      rcases Nat.eq_zero_or_pos c with h0 | h0
      · exfalso; subst h0; rw [mul_zero] at hc; omega
      · exact h0
    have hc' : p + 1 = c * q := by rw [hc, mul_comm]
    have hpq : p = c * q - 1 := by omega
    -- `p` is odd (`p > Z ≥ 4`) and `2Z` is even, so `p + 1 ≤ 2Z`
    have hpodd := hpp.eq_two_or_odd
    have hcq : c * q ≤ 2 * Z := by omega
    have hcMn : c ≤ Mn := by
      rw [hMn, Nat.le_div_iff_mul_le (by omega)]
      calc c * Y ≤ c * q := Nat.mul_le_mul_left c hYq.le
        _ ≤ 2 * Z := hcq
    simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe, Finset.mem_image]
    refine ⟨c, Finset.mem_Icc.mpr ⟨hc1, hcMn⟩, q, ?_, hpq.symm⟩
    simp only [QF, Finset.mem_filter, Finset.mem_Icc]
    have hcR : (0 : ℝ) < c := by exact_mod_cast hc1
    have hq1 : 1 ≤ q := hqp.one_lt.le
    have hqle : (q : ℝ) ≤ 2 * Z / c := by
      rw [le_div_iff₀ hcR]
      have : ((c * q : ℕ) : ℝ) ≤ ((2 * Z : ℕ) : ℝ) := by exact_mod_cast hcq
      push_cast at this
      linarith
    have hq2Z : q ≤ 2 * Z := by
      have := Nat.le_mul_of_pos_left q hc1
      omega
    refine ⟨⟨hq1, hq2Z⟩, hqle, ?_, ?_⟩
    · rw [← hpq]; exact hpp
    · rw [hqp.minFac_eq]
      have hcge : (1 : ℝ) ≤ c := by exact_mod_cast hc1
      have h1 : 2 * (Z : ℝ) / c ≤ (Y : ℝ) ^ 2 := by
        refine (div_le_self (by positivity) hcge).trans h2Z
      rw [← Real.sqrt_eq_rpow]
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have hYq' : (Y : ℝ) ≤ q := by exact_mod_cast hYq.le
      nlinarith
  have h1 : (KS Y Z).ncard ≤ ((Finset.Icc 1 Mn).biUnion (fun m => (QF Z m).image (fun k => m * k - 1))).card := by
    calc (KS Y Z).ncard ≤ (↑((Finset.Icc 1 Mn).biUnion (fun m => (QF Z m).image (fun k => m * k - 1))) : Set ℕ).ncard :=
          Set.ncard_le_ncard hcover (Finset.finite_toSet _)
      _ = _ := Set.ncard_coe_finset _
  have h2 : ((Finset.Icc 1 Mn).biUnion (fun m => (QF Z m).image (fun k => m * k - 1))).card ≤
      ∑ m ∈ Finset.Icc 1 Mn, ((QF Z m).image (fun k => m * k - 1)).card := Finset.card_biUnion_le
  have h3 : ∑ m ∈ Finset.Icc 1 Mn, ((QF Z m).image (fun k => m * k - 1)).card ≤
      ∑ m ∈ Finset.Icc 1 Mn, (QS Z m).ncard := by
    apply Finset.sum_le_sum
    intro m hm
    calc ((QF Z m).image (fun k => m * k - 1)).card ≤ (QF Z m).card := Finset.card_image_le
      _ = (↑(QF Z m) : Set ℕ).ncard := (Set.ncard_coe_finset _).symm
      _ = (QS Z m).ncard := by rw [QF_eq Z m (Finset.mem_Icc.mp hm).1]
  have := h1.trans (h2.trans h3)
  exact_mod_cast this

private lemma h_nonneg (m : ℕ) : 0 ≤ ∏ p ∈ m.primeFactors.filter (fun p => 2 < p), (1 - 2 / (p : ℝ))⁻¹ := by
  apply Finset.prod_nonneg
  intro p hp
  have h3'' : (3 : ℝ) ≤ p := by
    have := (Finset.mem_filter.mp hp).2
    exact_mod_cast this
  have : 2 / (p : ℝ) ≤ 2 / 3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h3''
  have : 0 < 1 - 2 / (p : ℝ) := by linarith
  positivity

private lemma term_bound (C₃ C₃' : ℝ) (hC₃le : C₃ ≤ C₃') (hC₃'0 : 0 ≤ C₃')
    (hC₃ : ∀ (d : ℕ) (x : ℝ), 2 ≤ x →
      ({k : ℕ | 1 ≤ k ∧ (k : ℝ) ≤ x ∧ (d * k - 1).Prime ∧ x ^ (1 / 2 : ℝ) ≤ (k.minFac : ℝ)}.ncard : ℝ) ≤
        C₃ * (∏ p ∈ d.primeFactors.filter (fun p => 2 < p), (1 - 2 / (p : ℝ))⁻¹) * x / Real.log x ^ 2)
    (Y Z m : ℕ) (hY4 : 4 ≤ Y) (hYZ : Y ≤ Z) (hlogY_ge : (2 / 3) * Real.log Z ≤ Real.log Y)
    (hm1 : 1 ≤ m) (hmY : (m : ℝ) * Y ≤ 2 * Z) :
    ((QS Z m).ncard : ℝ) ≤ (9 / 2) * C₃' * (Z / Real.log Z ^ 2) *
        ((∏ p ∈ m.primeFactors.filter (fun p => 2 < p), (1 - 2 / (p : ℝ))⁻¹) / m) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm1
  have hY4R : (4 : ℝ) ≤ Y := by exact_mod_cast hY4
  have hYpos : (0 : ℝ) < Y := by linarith
  have hZR : (Y : ℝ) ≤ Z := by exact_mod_cast hYZ
  have hZpos : (0 : ℝ) < Z := by linarith
  have hlogZpos : 0 < Real.log Z := Real.log_pos (by linarith)
  have hx2 : (Y : ℝ) ≤ 2 * Z / m := by
    rw [le_div_iff₀ hmR]; linarith
  have hx : (2 : ℝ) ≤ 2 * Z / m := by linarith
  have h3 := hC₃ m (2 * Z / m) hx
  set h : ℝ := ∏ p ∈ m.primeFactors.filter (fun p => 2 < p), (1 - 2 / (p : ℝ))⁻¹ with hh
  have hh0 : 0 ≤ h := h_nonneg m
  have hlogx : (2 / 3) * Real.log Z ≤ Real.log (2 * Z / m) :=
    hlogY_ge.trans (Real.log_le_log hYpos hx2)
  have hlog2 : (4 / 9) * Real.log Z ^ 2 ≤ Real.log (2 * Z / m) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hlogx 2
    nlinarith
  have hQ : (QS Z m) = {k : ℕ | 1 ≤ k ∧ (k : ℝ) ≤ 2 * Z / m ∧ (m * k - 1).Prime ∧
      (2 * (Z : ℝ) / m) ^ (1 / 2 : ℝ) ≤ (k.minFac : ℝ)} := rfl
  rw [hQ]
  have hpos : 0 < (4 / 9) * Real.log Z ^ 2 := by positivity
  have hnum : C₃ * h * (2 * Z / m) ≤ C₃' * h * (2 * Z / m) := by
    have : 0 ≤ h * (2 * Z / m) := by positivity
    nlinarith
  calc _ ≤ C₃ * h * (2 * Z / m) / Real.log (2 * Z / m) ^ 2 := h3
    _ ≤ C₃' * h * (2 * Z / m) / Real.log (2 * Z / m) ^ 2 :=
        div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ C₃' * h * (2 * Z / m) / ((4 / 9) * Real.log Z ^ 2) :=
        div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg hC₃'0 hh0) (by positivity)) hpos hlog2
    _ = (9 / 2) * C₃' * (Z / Real.log Z ^ 2) * (h / m) := by
        field_simp
        ring

private lemma sq_bound (Y Z : ℕ) (η : ℝ) (hη2 : η ≤ 1 / 2) (hY4 : 4 ≤ Y)
    (hZY : (Z : ℝ) ≤ (Y : ℝ) ^ (1 + η)) : 2 * (Z : ℝ) ≤ (Y : ℝ) ^ 2 := by
  have hY4R : (4 : ℝ) ≤ Y := by exact_mod_cast hY4
  have hYpos : (0 : ℝ) < Y := by linarith
  have h2 : (Y : ℝ) ^ (1 + η) ≤ (Y : ℝ) ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have e : (Y : ℝ) ^ 2 = (Y : ℝ) ^ (3 / 2 : ℝ) * (Y : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hYpos, show (3 / 2 : ℝ) + 1 / 2 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h4 : (2 : ℝ) ≤ (Y : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) hYpos.le]
    linarith
  have : (Y : ℝ) ^ (3 / 2 : ℝ) * 2 ≤ (Y : ℝ) ^ 2 := by
    rw [e]; exact mul_le_mul_of_nonneg_left h4 (by positivity)
  linarith

end QKP

open QKP in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246q_plus_kills : ∃ C : ℝ, 0 < C ∧ ∀ η : ℝ, 0 < η → η ≤ 1 / 2 → ∃ Y₀ : ℕ, ∀ Y Z : ℕ, Y₀ ≤ Y → Y ≤ Z →
    (Z : ℝ) ≤ (Y : ℝ) ^ (1 + η) →
    ({p : ℕ | p.Prime ∧ Z < p ∧ p ≤ 2 * Z ∧ ∃ q : ℕ, q.Prime ∧ Y < q ∧ q ∣ p + 1}.ncard : ℝ) ≤
      C * η * Z / Real.log Z := by
  obtain ⟨C₃, hC₃⟩ := lemma_4_3_minus (1 / 2) (by norm_num)
  obtain ⟨Ch, hCh0, hCh⟩ := p246q_hsum
  set C₃' : ℝ := max C₃ 0 with hC₃'
  have hC₃'0 : 0 ≤ C₃' := le_max_right _ _
  have hC₃le : C₃ ≤ C₃' := le_max_left _ _
  refine ⟨14 * C₃' * Ch + 1, by positivity, fun η hη hη2 => ?_⟩
  refine ⟨⌈Real.exp (1 / η)⌉₊ + 4, fun Y Z hY hYZ hZY => ?_⟩
  have hY4 : 4 ≤ Y := by omega
  have hYR : Real.exp (1 / η) ≤ (Y : ℝ) := by
    have h1 : Real.exp (1 / η) ≤ ((⌈Real.exp (1 / η)⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
    have h2 : ((⌈Real.exp (1 / η)⌉₊ : ℕ) : ℝ) ≤ (Y : ℝ) := by
      exact_mod_cast (by omega : ⌈Real.exp (1 / η)⌉₊ ≤ Y)
    linarith
  have hY4R : (4 : ℝ) ≤ Y := by exact_mod_cast hY4
  have hYpos : (0 : ℝ) < Y := by linarith
  have hZR : (Y : ℝ) ≤ Z := by exact_mod_cast hYZ
  have hZpos : (0 : ℝ) < Z := by linarith
  have hlogY : 1 / η ≤ Real.log Y := by
    have := Real.log_le_log (Real.exp_pos _) hYR
    rwa [Real.log_exp] at this
  have hlogY_pos : 0 < Real.log Y := Real.log_pos (by linarith)
  have hlogYZ : Real.log Y ≤ Real.log Z := Real.log_le_log hYpos hZR
  have hlogZpos : 0 < Real.log Z := lt_of_lt_of_le hlogY_pos hlogYZ
  have hlogZ_le : Real.log Z ≤ (1 + η) * Real.log Y := by
    have := Real.log_le_log hZpos hZY
    rwa [Real.log_rpow hYpos] at this
  have hlogY_ge : (2 / 3) * Real.log Z ≤ Real.log Y := by nlinarith
  have h2Z := sq_bound Y Z η hη2 hY4 hZY
  have hMn_mul : (2 * Z / Y) * Y ≤ 2 * Z := Nat.div_mul_le_self _ _
  have hMn2 : 2 ≤ 2 * Z / Y := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    omega
  have hMnR : ((2 * Z / Y : ℕ) : ℝ) ≤ 2 * Z / Y := by
    rw [le_div_iff₀ hYpos]; exact_mod_cast hMn_mul
  have hterm : ∀ m ∈ Finset.Icc 1 (2 * Z / Y), ((QS Z m).ncard : ℝ) ≤
      (9 / 2) * C₃' * (Z / Real.log Z ^ 2) *
        ((∏ p ∈ m.primeFactors.filter (fun p => 2 < p), (1 - 2 / (p : ℝ))⁻¹) / m) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmMn : m ≤ 2 * Z / Y := (Finset.mem_Icc.mp hm).2
    have hmY : (m : ℝ) * Y ≤ 2 * Z := by
      have : ((m * Y : ℕ) : ℝ) ≤ ((2 * Z : ℕ) : ℝ) :=
        by exact_mod_cast (Nat.mul_le_mul_right Y hmMn).trans hMn_mul
      push_cast at this; linarith
    exact term_bound C₃ C₃' hC₃le hC₃'0 hC₃ Y Z m hY4 hYZ hlogY_ge hm1 hmY
  have hsum := hCh (2 * Z / Y) (by omega)
  have hlogMn : Real.log ((2 * Z / Y : ℕ) : ℝ) ≤ Real.log 2 + η * Real.log Z := by
    have h1 : Real.log ((2 * Z / Y : ℕ) : ℝ) ≤ Real.log (2 * Z / Y) :=
      Real.log_le_log (by positivity) hMnR
    rw [Real.log_div (by positivity) hYpos.ne', Real.log_mul (by norm_num) hZpos.ne'] at h1
    nlinarith
  have hlog2le : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hlogZ_ge : 1 / η ≤ Real.log Z := hlogY.trans hlogYZ
  have h2le : 2 ≤ 2 * η * Real.log Z := by
    have := (div_le_iff₀ hη).mp hlogZ_ge
    nlinarith
  have hfin : (1 + Real.log ((2 * Z / Y : ℕ) : ℝ)) ≤ 3 * η * Real.log Z := by nlinarith
  have hcov := cover_card Y Z hY4 hYZ h2Z
  calc ((KS Y Z).ncard : ℝ) ≤ ∑ m ∈ Finset.Icc 1 (2 * Z / Y), ((QS Z m).ncard : ℝ) := hcov
    _ ≤ ∑ m ∈ Finset.Icc 1 (2 * Z / Y), (9 / 2) * C₃' * (Z / Real.log Z ^ 2) *
        ((∏ p ∈ m.primeFactors.filter (fun p => 2 < p), (1 - 2 / (p : ℝ))⁻¹) / m) :=
        Finset.sum_le_sum hterm
    _ = (9 / 2) * C₃' * (Z / Real.log Z ^ 2) *
        ∑ m ∈ Finset.Icc 1 (2 * Z / Y), (∏ p ∈ m.primeFactors.filter (fun p => 2 < p), (1 - 2 / (p : ℝ))⁻¹) / m := by
        rw [← Finset.mul_sum]
    _ ≤ (9 / 2) * C₃' * (Z / Real.log Z ^ 2) * (Ch * (1 + Real.log ((2 * Z / Y : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ (9 / 2) * C₃' * (Z / Real.log Z ^ 2) * (Ch * (3 * η * Real.log Z)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left hfin hCh0.le
    _ = (27 / 2) * C₃' * Ch * η * Z / Real.log Z := by
        field_simp
        ring
    _ ≤ (14 * C₃' * Ch + 1) * η * Z / Real.log Z := by
        apply div_le_div_of_nonneg_right _ hlogZpos.le
        have : 0 ≤ C₃' * Ch * η * Z := by positivity
        nlinarith [mul_pos hη hZpos]
