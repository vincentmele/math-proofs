/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `L2MinusVanishing.p245h_rankin_split`, Prove2Me theorem cc7e0a00-7998-57b1-bc02-b76f4124bc12
  https://prove2.me/theorems/cc7e0a00-7998-57b1-bc02-b76f4124bc12
Submission 42c50093-468d-49f4-8743-c6a235ac68ee by vincentmele,
  submitted 2026-12-27 03:19 UTC, accepted 2026-12-27 03:20 UTC.
Statement by vincentmele, published 2026-12-27 03:06 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 03:20 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_L2MinusVanishing_p245h_rankin_split`;
  4 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing

namespace L2MinusVanishing

/-- `m ↦ m ^ t` as a monoid homomorphism `ℕ →* ℝ`. -/
private noncomputable def rpowHomH (t : ℝ) : ℕ →* ℝ where
  toFun m := (m : ℝ) ^ t
  map_one' := by simp
  map_mul' a b := by
    push_cast
    exact Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b)

/-- Euler product over the `s`-factored numbers, for `m ↦ m ^ t`, `t < 0`. -/
private lemma rankin_euler_hasSum (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) {t : ℝ} (ht : t < 0) :
    HasSum ((Nat.factoredNumbers s : Set ℕ).indicator (fun m : ℕ => (m : ℝ) ^ t))
      (∏ p ∈ s, (1 - (p : ℝ) ^ t)⁻¹) := by
  have h : ∀ {p : ℕ}, p.Prime → ‖rpowHomH t p‖ < 1 := by
    intro p hp
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have : rpowHomH t p = (p : ℝ) ^ t := rfl
    rw [this, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    exact Real.rpow_lt_one_of_one_lt_of_neg hp1 ht
  have key := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric h s).2
  have hfilt : (∏ p ∈ s with p.Prime, (1 - rpowHomH t p)⁻¹) = ∏ p ∈ s, (1 - (p : ℝ) ^ t)⁻¹ := by
    rw [Finset.filter_true_of_mem hs]
    rfl
  rw [hfilt] at key
  exact (hasSum_subtype_iff_indicator (f := fun m : ℕ => (m : ℝ) ^ t)).1 key

private lemma rankin_euler_nonneg (s : Finset ℕ) (t : ℝ) (m : ℕ) :
    0 ≤ (Nat.factoredNumbers s : Set ℕ).indicator (fun m : ℕ => (m : ℝ) ^ t) m := by
  unfold Set.indicator
  split_ifs
  · exact Real.rpow_nonneg (by positivity) _
  · exact le_refl _

/-- For `m > y`, in the factored numbers: `1/m ≤ y^{-σ} m^{σ-1}`. -/
private lemma rankin_term_le {y σ : ℝ} (hy : 0 < y) (hσ : 0 < σ) {m : ℕ} (hm : y < m) :
    (m : ℝ) ^ (-1 : ℝ) ≤ y ^ (-σ) * (m : ℝ) ^ (σ - 1) := by
  have hm0 : (0 : ℝ) < m := hy.trans hm
  have h1 : (1 : ℝ) ≤ (m / y) ^ σ := Real.one_le_rpow ((one_le_div hy).2 hm.le) hσ.le
  have : y ^ (-σ) * (m : ℝ) ^ (σ - 1) = (m / y) ^ σ * (m : ℝ) ^ (-1 : ℝ) := by
    rw [Real.div_rpow hm0.le hy.le, Real.rpow_sub hm0, Real.rpow_neg hy.le, Real.rpow_neg_one,
      Real.rpow_one]
    field_simp
  rw [this]
  have : (0 : ℝ) ≤ (m : ℝ) ^ (-1 : ℝ) := Real.rpow_nonneg hm0.le _
  nlinarith

end L2MinusVanishing

open L2MinusVanishing

theorem _root_.P2MRelease.sol_L2MinusVanishing_p245h_rankin_split (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (σ y : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hy : 0 < y) :
    (∏ p ∈ s, (1 - 1 / (p : ℝ))⁻¹ ≤
      ∑ m ∈ (Finset.Icc 1 ⌊y⌋₊).filter (fun m : ℕ => m.primeFactors ⊆ s), (1 : ℝ) / m +
        y ^ (-σ) * ∏ p ∈ s, (1 - (p : ℝ) ^ (σ - 1))⁻¹) ∧
    ∀ N : ℕ, ∑ m ∈ (Finset.Icc 1 N).filter (fun m : ℕ => m.primeFactors ⊆ s ∧ y < (m : ℝ)), (1 : ℝ) / m ≤
      y ^ (-σ) * ∏ p ∈ s, (1 - (p : ℝ) ^ (σ - 1))⁻¹ := by
  set S : Set ℕ := Nat.factoredNumbers s with hS
  set F : ℕ → ℝ := S.indicator (fun m : ℕ => (m : ℝ) ^ (-1 : ℝ)) with hF
  set G : ℕ → ℝ := S.indicator (fun m : ℕ => (m : ℝ) ^ (σ - 1)) with hG
  have hFs : HasSum F (∏ p ∈ s, (1 - 1 / (p : ℝ))⁻¹) := by
    have := rankin_euler_hasSum s hs (t := -1) (by norm_num)
    rwa [Finset.prod_congr rfl (fun p _ => by rw [Real.rpow_neg_one, one_div] :
      ∀ p ∈ s, (1 - (p : ℝ) ^ (-1 : ℝ))⁻¹ = (1 - 1 / (p : ℝ))⁻¹)] at this
  have hGs : HasSum G (∏ p ∈ s, (1 - (p : ℝ) ^ (σ - 1))⁻¹) :=
    rankin_euler_hasSum s hs (t := σ - 1) (by linarith)
  have hG0 : ∀ m, 0 ≤ G m := rankin_euler_nonneg s _
  refine ⟨?_, ?_⟩
  swap
  · intro N
    have h1 : ∑ m ∈ (Finset.Icc 1 N).filter (fun m : ℕ => m.primeFactors ⊆ s ∧ y < (m : ℝ)), (1 : ℝ) / m ≤
        ∑ m ∈ (Finset.Icc 1 N).filter (fun m : ℕ => m.primeFactors ⊆ s ∧ y < (m : ℝ)), y ^ (-σ) * G m := by
      refine Finset.sum_le_sum (fun m hm => ?_)
      rw [Finset.mem_filter, Finset.mem_Icc] at hm
      have hm1 : m ≠ 0 := by omega
      have hmem : m ∈ S := Nat.mem_factoredNumbers_iff_primeFactors_subset.2 ⟨hm1, hm.2.1⟩
      simp only [hG, Set.indicator_of_mem hmem]
      have := rankin_term_le hy hσ0 hm.2.2
      rwa [Real.rpow_neg_one, ← one_div] at this
    rw [← Finset.mul_sum] at h1
    have h2 : ∑ m ∈ (Finset.Icc 1 N).filter (fun m : ℕ => m.primeFactors ⊆ s ∧ y < (m : ℝ)), G m ≤
        ∏ p ∈ s, (1 - (p : ℝ) ^ (σ - 1))⁻¹ :=
      sum_le_hasSum _ (fun i _ => hG0 i) hGs
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hy.le _))
  set k := ⌊y⌋₊ + 1 with hk
  have hsplitF := hFs.summable.sum_add_tsum_nat_add k
  have hsplitG := hGs.summable.sum_add_tsum_nat_add k
  have hGsum : ∑' i, G (i + k) ≤ ∏ p ∈ s, (1 - (p : ℝ) ^ (σ - 1))⁻¹ := by
    rw [← hGs.tsum_eq]
    have : 0 ≤ ∑ i ∈ Finset.range k, G i := Finset.sum_nonneg (fun i _ => hG0 i)
    linarith
  have htail : ∑' i, F (i + k) ≤ y ^ (-σ) * ∑' i, G (i + k) := by
    rw [← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun i => ?_) ((hFs.summable).comp_injective
      (add_left_injective k)) ((hGs.summable.comp_injective (add_left_injective k)).mul_left _)
    have hm : y < ((i + k : ℕ) : ℝ) := by
      have : (⌊y⌋₊ : ℝ) + 1 ≤ ((i + k : ℕ) : ℝ) := by
        rw [hk]; push_cast; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
      linarith [Nat.lt_floor_add_one y]
    by_cases hmem : (i + k) ∈ S
    · simp only [hF, hG, Set.indicator_of_mem hmem]
      exact rankin_term_le hy hσ0 hm
    · simp only [hF, hG, Set.indicator_of_notMem hmem, mul_zero, le_refl]
  have hhead : ∑ i ∈ Finset.range k, F i =
      ∑ m ∈ (Finset.Icc 1 ⌊y⌋₊).filter (fun m : ℕ => m.primeFactors ⊆ s), (1 : ℝ) / m := by
    have hrange : Finset.range k = insert 0 (Finset.Icc 1 ⌊y⌋₊) := by
      ext i; simp [hk, Finset.mem_range, Finset.mem_Icc]; omega
    rw [hrange, Finset.sum_insert (by simp)]
    have h0 : F 0 = 0 := by
      have : (0 : ℕ) ∉ S := fun h => (Nat.ne_zero_of_mem_factoredNumbers h) rfl
      simp [hF, Set.indicator_of_notMem this]
    rw [h0, zero_add, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    have hm1 : m ≠ 0 := by simp [Finset.mem_Icc] at hm; omega
    by_cases h : m.primeFactors ⊆ s
    · have hmem : m ∈ S := Nat.mem_factoredNumbers_iff_primeFactors_subset.2 ⟨hm1, h⟩
      simp [hF, Set.indicator_of_mem hmem, h, Real.rpow_neg_one]
    · have hmem : m ∉ S := fun hh =>
        h (Nat.mem_factoredNumbers_iff_primeFactors_subset.1 hh).2
      simp [hF, Set.indicator_of_notMem hmem, h]
  rw [← hFs.tsum_eq, ← hsplitF, hhead]
  have := mul_le_mul_of_nonneg_left hGsum (Real.rpow_nonneg hy.le (-σ))
  linarith
