/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246p_wprod`, Prove2Me theorem 1fbb4109-3a70-5461-93a3-a3f29e978e97
  https://prove2.me/theorems/1fbb4109-3a70-5461-93a3-a3f29e978e97
Submission 54d0f0f8-312e-4c8c-adad-e01c01937ac8 by vincentmele,
  submitted 2026-12-29 18:26 UTC, accepted 2026-12-29 18:27 UTC.
Statement by vincentmele, published 2026-12-29 18:24 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-29 18:27 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246p_wprod`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Theorems.Thm_MertensTheorems_mertens_second

/-!
Two consequences of Mertens' second theorem (`MertensTheorems.mertens_second`): an upper bound
`∏_{p < z, p ∉ E} (1 - 2/p) ≪ exp(2 ∑_{p ∈ E} 1/p) / log² z`, and `∑_{y^{1/100} ≤ p ≤ y} 1/p ≤ 6` for large `y`.
-/

open Finset Real

namespace LarsenShiftedCarmichael.P246pW

private theorem filter_lt_eq (z : ℝ) (hz : 0 < z) :
    (Finset.range ⌈z⌉₊).filter (fun p : ℕ => p.Prime ∧ (p : ℝ) < z) =
      (Finset.range (⌈z⌉₊ - 1 + 1)).filter Nat.Prime := by
  have hc : 0 < ⌈z⌉₊ := Nat.ceil_pos.2 hz
  ext p
  simp only [mem_filter, mem_range]
  constructor
  · rintro ⟨h1, h2, _⟩
    exact ⟨by omega, h2⟩
  · rintro ⟨h1, h2⟩
    have h3 : p < ⌈z⌉₊ := by omega
    exact ⟨h3, h2, Nat.lt_ceil.1 h3⟩

end LarsenShiftedCarmichael.P246pW

open LarsenShiftedCarmichael.P246pW

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246p_wprod :
    ∃ C : ℝ, 0 < C ∧
      (∀ (z : ℝ) (E : Finset ℕ), 3 ≤ z →
        ∏ p ∈ (Finset.range ⌈z⌉₊).filter (fun p : ℕ => p.Prime ∧ (p : ℝ) < z ∧ p ∉ E),
            (1 - 2 / (p : ℝ)) ≤
          C * Real.exp (2 * ∑ p ∈ E.filter Nat.Prime, (1 : ℝ) / p) / Real.log z ^ 2) ∧
      (∃ Y₁ : ℝ, ∀ y : ℝ, Y₁ ≤ y →
        ∑ p ∈ (Finset.range (⌊y⌋₊ + 1)).filter
            (fun p : ℕ => p.Prime ∧ y ^ ((1 : ℝ) / 100) ≤ (p : ℝ)), (1 : ℝ) / p ≤ 7) := by
  obtain ⟨M, C, hC, hM⟩ := MertensTheorems.mertens_second
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨4 * Real.exp (-2 * M + 2 * C / Real.log 2), by positivity, ?_, ?_⟩
  · intro z E hz
    set n := ⌈z⌉₊ - 1 with hn
    have hcz : z ≤ (⌈z⌉₊ : ℝ) := Nat.le_ceil z
    have hcz' : (⌈z⌉₊ : ℝ) < z + 1 := Nat.ceil_lt_add_one (by linarith)
    have hc3 : 3 ≤ ⌈z⌉₊ := by
      have : (3 : ℝ) ≤ ⌈z⌉₊ := le_trans hz hcz
      exact_mod_cast this
    have hn2 : 2 ≤ n := by omega
    have hnz : z - 1 ≤ (n : ℝ) := by
      rw [hn, Nat.cast_sub (by omega)]; push_cast; linarith
    have hlz : 0 < Real.log z := Real.log_pos (by linarith)
    have hsq : Real.sqrt z ≤ n := by
      have h1 : Real.sqrt z ≤ z - 1 := by
        rw [Real.sqrt_le_left (by linarith)]
        nlinarith
      linarith
    have hlogn : Real.log z / 2 ≤ Real.log n := by
      have h1 : Real.log (Real.sqrt z) = Real.log z / 2 := by
        rw [Real.log_sqrt (by linarith)]
      rw [← h1]
      exact Real.log_le_log (Real.sqrt_pos.2 (by linarith)) hsq
    have hlogn2 : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn2)
    -- product ≤ exp(-2 ∑ 1/p)
    set Q := (Finset.range ⌈z⌉₊).filter (fun p : ℕ => p.Prime ∧ (p : ℝ) < z ∧ p ∉ E) with hQ
    have hprod : ∏ p ∈ Q, (1 - 2 / (p : ℝ)) ≤ Real.exp (-2 * ∑ p ∈ Q, (1 : ℝ) / p) := by
      rw [mul_sum, Real.exp_sum]
      apply prod_le_prod
      · intro p hp
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_filter.1 hp).2.1.two_le
        rw [sub_nonneg, div_le_one (by linarith)]; exact hp2
      · intro p _
        have := Real.add_one_le_exp (-2 * (1 / (p : ℝ)))
        have e : -2 * (1 / (p : ℝ)) + 1 = 1 - 2 / (p : ℝ) := by ring
        linarith
    -- ∑_{p<z} 1/p ≤ ∑_{Q} 1/p + ∑_{E} 1/p
    have hsplit : ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, (1 : ℝ) / p ≤
        ∑ p ∈ Q, (1 : ℝ) / p + ∑ p ∈ E.filter Nat.Prime, (1 : ℝ) / p := by
      rw [← filter_lt_eq z (by linarith)]
      calc ∑ p ∈ (Finset.range ⌈z⌉₊).filter (fun p : ℕ => p.Prime ∧ (p : ℝ) < z), (1 : ℝ) / p
          ≤ ∑ p ∈ Q ∪ E.filter Nat.Prime, (1 : ℝ) / p := by
            apply sum_le_sum_of_subset_of_nonneg
            · intro p hp
              rw [mem_filter] at hp
              rw [mem_union, hQ, mem_filter, mem_filter]
              by_cases hpE : p ∈ E
              · exact Or.inr ⟨hpE, hp.2.1⟩
              · exact Or.inl ⟨hp.1, hp.2.1, hp.2.2, hpE⟩
            · intro i _ _; positivity
        _ ≤ ∑ p ∈ Q, (1 : ℝ) / p + ∑ p ∈ E.filter Nat.Prime, (1 : ℝ) / p := by
            have h1 := Finset.sum_union_inter (s₁ := Q) (s₂ := E.filter Nat.Prime)
              (f := fun p : ℕ => (1 : ℝ) / p)
            have h2 : 0 ≤ ∑ p ∈ Q ∩ E.filter Nat.Prime, (1 : ℝ) / p :=
              sum_nonneg (fun i _ => by positivity)
            linarith
    have hMn := hM n hn2
    rw [abs_le] at hMn
    have hCn : C / Real.log n ≤ C / Real.log 2 := div_le_div_of_nonneg_left hC hlog2 hlogn2
    have hll : Real.log (Real.log z) - Real.log 2 ≤ Real.log (Real.log n) := by
      have h1 : Real.log (Real.log z / 2) ≤ Real.log (Real.log n) :=
        Real.log_le_log (by positivity) hlogn
      rw [Real.log_div hlz.ne' (by norm_num)] at h1
      exact h1
    have hlow : Real.log (Real.log z) - Real.log 2 + M - C / Real.log 2 - ∑ p ∈ E.filter Nat.Prime, (1 : ℝ) / p ≤
        ∑ p ∈ Q, (1 : ℝ) / p := by linarith
    calc ∏ p ∈ Q, (1 - 2 / (p : ℝ)) ≤ Real.exp (-2 * ∑ p ∈ Q, (1 : ℝ) / p) := hprod
      _ ≤ Real.exp (-2 * (Real.log (Real.log z) - Real.log 2 + M - C / Real.log 2 -
            ∑ p ∈ E.filter Nat.Prime, (1 : ℝ) / p)) := by
          apply Real.exp_le_exp.2; linarith
      _ = 4 * Real.exp (-2 * M + 2 * C / Real.log 2) *
            Real.exp (2 * ∑ p ∈ E.filter Nat.Prime, (1 : ℝ) / p) / Real.log z ^ 2 := by
          have e1 : -2 * (Real.log (Real.log z) - Real.log 2 + M - C / Real.log 2 -
              ∑ p ∈ E.filter Nat.Prime, (1 : ℝ) / p) =
              (-2 * M + 2 * C / Real.log 2) + 2 * ∑ p ∈ E.filter Nat.Prime, (1 : ℝ) / p +
                (2 * Real.log 2 - 2 * Real.log (Real.log z)) := by ring
          rw [e1, Real.exp_add, Real.exp_add]
          have e2 : Real.exp (2 * Real.log 2 - 2 * Real.log (Real.log z)) = 4 / Real.log z ^ 2 := by
            rw [Real.exp_sub, show 2 * Real.log 2 = Real.log (2 ^ 2) by rw [Real.log_pow]; norm_num,
              show 2 * Real.log (Real.log z) = Real.log (Real.log z ^ 2) by rw [Real.log_pow]; norm_num,
              Real.exp_log (by norm_num), Real.exp_log (by positivity)]
            norm_num
          rw [e2]
          field_simp
  · -- the window `[y^{1/100}, y]`
    -- for large y: log 100 + (2C + ...)/log(y^{1/100}) + y^{-1/100} ≤ 6
    have hT1 : Filter.Tendsto (fun y : ℝ => y ^ ((1 : ℝ) / 100)) Filter.atTop Filter.atTop :=
      tendsto_rpow_atTop (by norm_num)
    have hT2 : Filter.Tendsto (fun y : ℝ => Real.log (y ^ ((1 : ℝ) / 100))) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp hT1
    obtain ⟨Y₁, hY₁⟩ := Filter.eventually_atTop.1
      ((hT1.eventually_ge_atTop 3).and (hT2.eventually_ge_atTop (2 * C + 2)))
    refine ⟨max Y₁ 3, fun y hy => ?_⟩
    obtain ⟨hw3, hwl⟩ := hY₁ y (le_trans (le_max_left _ _) hy)
    have hy3 : 3 ≤ y := le_trans (le_max_right _ _) hy
    set w := y ^ ((1 : ℝ) / 100) with hw
    set m₁ := ⌈w⌉₊ with hm₁
    set m₂ := ⌊y⌋₊ with hm₂
    have hwz : w ≤ (m₁ : ℝ) := Nat.le_ceil w
    have hm₁2 : 2 ≤ m₁ := by
      have : (2 : ℝ) ≤ m₁ := by linarith
      exact_mod_cast this
    have hwy : w ≤ y := by
      rw [hw]
      calc y ^ ((1 : ℝ) / 100) ≤ y ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = y := Real.rpow_one y
    have hlw : 0 < Real.log w := Real.log_pos (by linarith)
    have hlwy : Real.log w = Real.log y / 100 := by
      rw [hw, Real.log_rpow (by linarith)]; ring
    have hly : 0 < Real.log y := Real.log_pos (by linarith)
    by_cases hmm : m₁ ≤ m₂
    · have hm₂2 : 2 ≤ m₂ := le_trans hm₁2 hmm
      have hsub : (Finset.range (m₂ + 1)).filter
            (fun p : ℕ => p.Prime ∧ w ≤ (p : ℝ)) ⊆ (Finset.Icc m₁ m₂).filter Nat.Prime := by
        intro p hp
        simp only [mem_filter, mem_range, mem_Icc] at hp ⊢
        exact ⟨⟨Nat.ceil_le.2 hp.2.2, by omega⟩, hp.2.1⟩
      have hsplit : ∑ p ∈ (Finset.range (m₂ + 1)).filter Nat.Prime, (1 : ℝ) / p =
          ∑ p ∈ (Finset.range m₁).filter Nat.Prime, (1 : ℝ) / p +
            ∑ p ∈ (Finset.Icc m₁ m₂).filter Nat.Prime, (1 : ℝ) / p := by
        rw [← sum_union]
        · congr 1
          ext p
          simp only [mem_filter, mem_range, mem_union, mem_Icc]
          constructor
          · rintro ⟨h1, h2⟩
            by_cases h : p < m₁
            · exact Or.inl ⟨h, h2⟩
            · exact Or.inr ⟨⟨by omega, by omega⟩, h2⟩
          · rintro (⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h3⟩)
            · exact ⟨by omega, h2⟩
            · exact ⟨by omega, h3⟩
        · rw [disjoint_left]
          intro p h1 h2
          simp only [mem_filter, mem_range, mem_Icc] at h1 h2
          omega
      have hm1 : ∑ p ∈ (Finset.range (m₁ + 1)).filter Nat.Prime, (1 : ℝ) / p ≤
          ∑ p ∈ (Finset.range m₁).filter Nat.Prime, (1 : ℝ) / p + 1 / (m₁ : ℝ) := by
        rw [Finset.range_add_one, filter_insert]
        split_ifs with hpr
        · rw [sum_insert (by simp)]
          linarith
        · have : (0 : ℝ) ≤ 1 / (m₁ : ℝ) := by positivity
          linarith
      have hA := hM m₂ hm₂2
      have hB := hM m₁ hm₁2
      rw [abs_le] at hA hB
      have hlm₁ : Real.log w ≤ Real.log m₁ := Real.log_le_log (by linarith) hwz
      have hm₂y : (m₂ : ℝ) ≤ y := Nat.floor_le (by linarith)
      have hlm₂ : Real.log m₁ ≤ Real.log m₂ :=
        Real.log_le_log (by positivity) (by exact_mod_cast hmm)
      have hlm₂y : Real.log m₂ ≤ Real.log y := Real.log_le_log (by positivity) hm₂y
      have hll₁ : Real.log (Real.log w) ≤ Real.log (Real.log m₁) := Real.log_le_log hlw hlm₁
      have hll₂ : Real.log (Real.log m₂) ≤ Real.log (Real.log y) :=
        Real.log_le_log (by linarith) hlm₂y
      have hC1 : C / Real.log m₁ ≤ C / Real.log w := div_le_div_of_nonneg_left hC hlw hlm₁
      have hC2 : C / Real.log m₂ ≤ C / Real.log w :=
        div_le_div_of_nonneg_left hC hlw (le_trans hlm₁ hlm₂)
      have h1m : 1 / (m₁ : ℝ) ≤ 1 / 3 := by
        apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
        linarith
      have hratio : Real.log (Real.log y) - Real.log (Real.log w) = Real.log 100 := by
        rw [← Real.log_div (by linarith) hlw.ne', hlwy]
        congr 1
        field_simp
      have hl100 : Real.log 100 < 5 := by
        rw [Real.log_lt_iff_lt_exp (by norm_num)]
        have h1 := Real.exp_one_gt_d9
        have h2 : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h2]
        calc (100 : ℝ) < 2.7182818283 ^ 5 := by norm_num
          _ < Real.exp 1 ^ 5 := by gcongr
      have hCw : 2 * C / Real.log w ≤ 1 := by
        rw [div_le_one hlw]; linarith
      calc ∑ p ∈ (Finset.range (m₂ + 1)).filter (fun p : ℕ => p.Prime ∧ w ≤ (p : ℝ)), (1 : ℝ) / p
          ≤ ∑ p ∈ (Finset.Icc m₁ m₂).filter Nat.Prime, (1 : ℝ) / p :=
            sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)
        _ ≤ 7 := by
            have e : 2 * C / Real.log w = C / Real.log w + C / Real.log w := by ring
            linarith
    · have he : (Finset.range (m₂ + 1)).filter (fun p : ℕ => p.Prime ∧ w ≤ (p : ℝ)) = ∅ := by
        apply filter_eq_empty_iff.2
        intro p hp hp2
        rw [mem_range] at hp
        have : m₁ ≤ p := Nat.ceil_le.2 hp2.2
        omega
      rw [he, sum_empty]; norm_num
