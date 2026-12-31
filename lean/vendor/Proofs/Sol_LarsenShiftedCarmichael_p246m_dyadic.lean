/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246m_dyadic`, Prove2Me theorem 6edd2dd7-5235-53fd-a63e-d1696d95a758
  https://prove2.me/theorems/6edd2dd7-5235-53fd-a63e-d1696d95a758
Submission 34bab1eb-a37d-468c-8212-ca4915322a8b by vincentmele,
  submitted 2026-12-29 17:54 UTC, accepted 2026-12-29 17:55 UTC.
Statement by vincentmele, published 2026-12-29 17:45 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-29 17:55 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246m_dyadic`;
  3 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Theorems.Thm_LarsenShiftedCarmichael_p246m_pnt

open Filter Topology

namespace M32c

private lemma int_ii (a b : ℝ) (ha : 1 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ => 1 / Real.log t) MeasureTheory.volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hab]
  apply ContinuousOn.div continuousOn_const
  · apply Real.continuousOn_log.mono
    intro t ht; simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    have := ht.1; intro h; linarith
  · intro t ht
    have : 1 < t := lt_of_lt_of_le ha ht.1
    exact (Real.log_pos this).ne'

private lemma li_diff (z : ℝ) (hz : 4 ≤ z) :
    (z / 2) / Real.log z ≤
      (∫ t in (2 : ℝ)..z, 1 / Real.log t) - ∫ t in (2 : ℝ)..(z / 2), 1 / Real.log t := by
  have h2 : (2 : ℝ) ≤ z / 2 := by linarith
  rw [intervalIntegral.integral_interval_sub_left (int_ii 2 z (by norm_num) (by linarith))
    (int_ii 2 (z / 2) (by norm_num) h2)]
  have hmono : ∫ t in (z / 2)..z, (1 / Real.log z) ≤ ∫ t in (z / 2)..z, 1 / Real.log t := by
    apply intervalIntegral.integral_mono_on (by linarith)
    · exact intervalIntegrable_const
    · exact int_ii (z / 2) z (by linarith) (by linarith)
    · intro t ht
      have h1 : 1 < t := by linarith [ht.1]
      have h3 : 0 < Real.log t := Real.log_pos h1
      exact one_div_le_one_div_of_le h3 (Real.log_le_log (by linarith) ht.2)
  refine le_trans ?_ hmono
  rw [intervalIntegral.integral_const, smul_eq_mul]
  have : z - z / 2 = z / 2 := by ring
  rw [this, mul_one_div]

private lemma count_ge (z : ℝ) (hz : 0 ≤ z) :
    (Nat.primeCounting ⌊z⌋₊ : ℝ) - (Nat.primeCounting ⌊z / 2⌋₊ : ℝ) ≤
      ({p : ℕ | p.Prime ∧ z / 2 ≤ (p : ℝ) ∧ (p : ℝ) ≤ z}.ncard : ℝ) := by
  have hfin : {p : ℕ | p.Prime ∧ z / 2 ≤ (p : ℝ) ∧ (p : ℝ) ≤ z}.Finite := by
    apply (Set.finite_Iic ⌊z⌋₊).subset
    intro p hp
    exact Nat.le_floor hp.2.2
  have hsub : (((Finset.range (⌊z⌋₊ + 1)).filter Nat.Prime : Finset ℕ)) ⊆
      ((Finset.range (⌊z / 2⌋₊ + 1)).filter Nat.Prime) ∪
        ((Finset.Ioc ⌊z / 2⌋₊ ⌊z⌋₊).filter Nat.Prime) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ioc] at hp ⊢
    by_cases h : p ≤ ⌊z / 2⌋₊
    · left; exact ⟨by omega, hp.2⟩
    · right; exact ⟨⟨by omega, by omega⟩, hp.2⟩
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hset : ((Finset.Ioc ⌊z / 2⌋₊ ⌊z⌋₊).filter Nat.Prime : Finset ℕ).card ≤
      {p : ℕ | p.Prime ∧ z / 2 ≤ (p : ℝ) ∧ (p : ℝ) ≤ z}.ncard := by
    rw [← Set.ncard_coe_finset]
    apply Set.ncard_le_ncard _ hfin
    intro p hp
    simp only [Finset.coe_filter, Finset.mem_Ioc, Set.mem_setOf_eq] at hp
    refine ⟨hp.2, ?_, ?_⟩
    · have : z / 2 < (p : ℝ) := by
        have := (Nat.lt_floor_add_one (z / 2))
        have h2 : ⌊z / 2⌋₊ + 1 ≤ p := hp.1.1
        have h3 : ((⌊z / 2⌋₊ + 1 : ℕ) : ℝ) ≤ p := by exact_mod_cast h2
        push_cast at h3; linarith
      linarith
    · exact (Nat.le_floor_iff hz).1 hp.1.2
  have e1 : Nat.primeCounting ⌊z⌋₊ = ((Finset.range (⌊z⌋₊ + 1)).filter Nat.Prime).card := by
    simp [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  have e2 : Nat.primeCounting ⌊z / 2⌋₊ =
      ((Finset.range (⌊z / 2⌋₊ + 1)).filter Nat.Prime).card := by
    simp [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  have : Nat.primeCounting ⌊z⌋₊ ≤ Nat.primeCounting ⌊z / 2⌋₊ +
      {p : ℕ | p.Prime ∧ z / 2 ≤ (p : ℝ) ∧ (p : ℝ) ≤ z}.ncard := by omega
  have : (Nat.primeCounting ⌊z⌋₊ : ℝ) ≤ (Nat.primeCounting ⌊z / 2⌋₊ : ℝ) +
      ({p : ℕ | p.Prime ∧ z / 2 ≤ (p : ℝ) ∧ (p : ℝ) ≤ z}.ncard : ℝ) := by exact_mod_cast this
  linarith

end M32c

open M32c in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246m_dyadic :
    ∃ c z₀ : ℝ, 0 < c ∧ ∀ z : ℝ, z₀ ≤ z →
      c * z / Real.log z ≤ ({p : ℕ | p.Prime ∧ z / 2 ≤ (p : ℝ) ∧ (p : ℝ) ≤ z}.ncard : ℝ) := by
  obtain ⟨C, W, hCW⟩ := LarsenShiftedCarmichael.p246m_pnt 2
  set C' := max C 0 with hC'
  have hC'0 : 0 ≤ C' := le_max_right _ _
  have hev : ∀ᶠ z : ℝ in atTop, max (2 * W) 4 ≤ z ∧ 12 * C' + 1 ≤ Real.log z := by
    refine (eventually_ge_atTop _).and ?_
    exact Real.tendsto_log_atTop.eventually_ge_atTop _
  obtain ⟨z₀, hz₀⟩ := eventually_atTop.1 hev
  refine ⟨1 / 4, max z₀ 4, by norm_num, fun z hz => ?_⟩
  obtain ⟨hz1, hz2⟩ := hz₀ z ((le_max_left _ _).trans hz)
  have hz4 : 4 ≤ z := (le_max_right _ _).trans hz1
  have hzW : 2 * W ≤ z := (le_max_left _ _).trans hz1
  have hzpos : 0 < z := by linarith
  have hL : 0 < Real.log z := by linarith [hC'0]
  have hL1 : 1 ≤ Real.log z := by linarith
  have hp1 := hCW z (by linarith)
  have hp2 := hCW (z / 2) (by linarith)
  have hli := li_diff z hz4
  have hcnt := count_ge z hzpos.le
  -- log (z/2) ≥ (log z)/2
  have hlog2 : Real.log z / 2 ≤ Real.log (z / 2) := by
    rw [Real.log_div hzpos.ne' (by norm_num)]
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have : Real.log 4 ≤ Real.log z := Real.log_le_log (by norm_num) hz4
    linarith
  have hLh : 0 < Real.log (z / 2) := by linarith
  have e1 : C * z / Real.log z ^ 2 ≤ C' * z / Real.log z ^ 2 := by gcongr; exact le_max_left _ _
  have e2 : C * (z / 2) / Real.log (z / 2) ^ 2 ≤ C' * z / Real.log z ^ 2 * 2 := by
    have h4 : Real.log z ^ 2 / 4 ≤ Real.log (z / 2) ^ 2 := by nlinarith
    calc C * (z / 2) / Real.log (z / 2) ^ 2 ≤ C' * (z / 2) / (Real.log z ^ 2 / 4) := by
          apply div_le_div₀ (by positivity) _ (by positivity) h4
          gcongr; exact le_max_left _ _
      _ = C' * z / Real.log z ^ 2 * 2 := by field_simp; ring
  have habs1 := (abs_le.1 hp1).1
  have habs2 := (abs_le.1 hp2).2
  have h12 : 12 * C' ≤ Real.log z := by linarith
  have key : 3 * (C' * z / Real.log z ^ 2) ≤ z / (4 * Real.log z) := by
    rw [show 3 * (C' * z / Real.log z ^ 2) = (3 * C' * z) / Real.log z ^ 2 by ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg hzpos.le hL.le) (sub_nonneg.2 h12)]
  have e3 : (z / 2) / Real.log z = 2 * (z / (4 * Real.log z)) := by field_simp; ring
  have e4 : 1 / 4 * z / Real.log z = z / (4 * Real.log z) := by field_simp
  rw [e4]
  linarith
