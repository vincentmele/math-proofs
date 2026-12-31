/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246s_class_count`, Prove2Me theorem 326e213c-3390-5261-bd50-3cea01458146
  https://prove2.me/theorems/326e213c-3390-5261-bd50-3cea01458146
Submission df7c8085-59de-47ed-825b-44636d0af5ea by vincentmele,
  submitted 2026-12-29 23:18 UTC, accepted 2026-12-29 23:18 UTC.
Statement by vincentmele, published 2026-12-29 23:11 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-29 23:18 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246s_class_count`;
  2 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Theorems.Thm_ABCarmichael_bombieri_vinogradov

open Filter

namespace S6CC

private lemma li_le (t : ℝ) (ht : 2 ≤ t) : (∫ s in (2 : ℝ)..t, 1 / Real.log s) ≤ 2 * t := by
  have hcont : ContinuousOn (fun s : ℝ => 1 / Real.log s) (Set.uIcc 2 t) := by
    rw [Set.uIcc_of_le ht]
    apply ContinuousOn.div continuousOn_const
    · exact Real.continuousOn_log.mono (fun s hs => by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith [hs.1])
    · intro s hs; exact (Real.log_pos (by linarith [hs.1])).ne'
  have h1 : (∫ s in (2 : ℝ)..t, 1 / Real.log s) ≤ ∫ s in (2 : ℝ)..t, (2 : ℝ) := by
    apply intervalIntegral.integral_mono_on ht hcont.intervalIntegrable intervalIntegrable_const
    intro s hs
    have hl : 1 / 2 < Real.log s := by
      have := Real.log_two_gt_d9
      have : Real.log 2 ≤ Real.log s := Real.log_le_log (by norm_num) hs.1
      linarith
    rw [div_le_iff₀ (by linarith)]; linarith
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1
  linarith

private lemma li_nonneg (t : ℝ) (ht : 2 ≤ t) : 0 ≤ ∫ s in (2 : ℝ)..t, 1 / Real.log s := by
  apply intervalIntegral.integral_nonneg ht
  intro s hs
  exact (one_div_pos.mpr (Real.log_pos (by linarith [hs.1]))).le

end S6CC

open S6CC in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246s_class_count (W : ℕ) (hW : 0 < W) :
    ∃ C : ℝ, ∀ a : ℕ, Nat.Coprime a W → ∀ t : ℝ, 2 ≤ t →
      |((((Finset.range (⌊t⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ p ≡ a [MOD W])).card : ℕ) : ℝ) -
        (∫ s in (2 : ℝ)..t, 1 / Real.log s) / (Nat.totient W : ℝ)| ≤ C * t / Real.log t ^ 2 := by
  obtain ⟨B, C, hB, hBV⟩ := ABCarmichael.bombieri_vinogradov 2 two_pos
  have hW0 : (0 : ℝ) < W := by exact_mod_cast hW
  -- for large t, W is below the Bombieri-Vinogradov level
  have hev : ∀ᶠ t : ℝ in atTop, 2 ≤ t ∧ (W : ℝ) ≤ t ^ (1 / 2 : ℝ) * Real.log t ^ (-B) := by
    have t1 := (isLittleO_log_rpow_rpow_atTop B (show (0 : ℝ) < 1 / 4 by norm_num)).def
      (show (0 : ℝ) < 1 by norm_num)
    have t2 := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).eventually_ge_atTop (W : ℝ)
    filter_upwards [t1, t2, eventually_ge_atTop (2 : ℝ)] with t h1 h2 h3
    refine ⟨h3, ?_⟩
    have ht0 : 0 < t := by linarith
    have hlt : 0 < Real.log t := Real.log_pos (by linarith)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hlt.le _), Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _),
      one_mul] at h1
    have hlB : 0 < Real.log t ^ B := Real.rpow_pos_of_pos hlt _
    rw [Real.rpow_neg hlt.le, ← div_eq_mul_inv, le_div_iff₀ hlB]
    have hsplit : t ^ (1 / 2 : ℝ) = t ^ (1 / 4 : ℝ) * t ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add ht0]; norm_num
    rw [hsplit]
    exact mul_le_mul h2 h1 hlB.le (Real.rpow_nonneg ht0.le _)
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hev
  set T : ℝ := max T₀ 2 with hT
  have hT2 : (2 : ℝ) ≤ T := le_max_right _ _
  have hlT : 0 < Real.log T := Real.log_pos (by linarith)
  refine ⟨max C (4 * Real.log T ^ 2), ?_⟩
  intro a ha t ht
  have ht0 : 0 < t := by linarith
  have hlt : 0 < Real.log t := Real.log_pos (by linarith)
  have hfrac : 0 ≤ t / Real.log t ^ 2 := by positivity
  by_cases htT : T ≤ t
  · obtain ⟨_, hWt⟩ := hT₀ t (le_trans (le_max_left _ _) htT)
    set j : ℕ → ℕ := fun q => if q = W then a else 1 with hj
    have hjc : ∀ q, Nat.Coprime (j q) q := by
      intro q
      simp only [hj]
      split_ifs with h
      · rw [h]; exact ha
      · exact Nat.coprime_one_left q
    have hsum := hBV t ht (fun _ => t) j (fun _ => ⟨ht, le_refl _⟩) hjc
    have hWmem : W ∈ Finset.Icc 1 ⌊t ^ (1 / 2 : ℝ) * Real.log t ^ (-B)⌋₊ :=
      Finset.mem_Icc.mpr ⟨hW, Nat.le_floor hWt⟩
    have hsingle := Finset.single_le_sum
      (f := fun q => |(((Finset.range (⌊t⌋₊ + 1)).filter
        (fun p : ℕ => p.Prime ∧ p ≡ j q [MOD q])).card : ℝ) -
          (∫ s in (2 : ℝ)..t, 1 / Real.log s) / (Nat.totient q : ℝ)|)
      (fun q _ => abs_nonneg _) hWmem
    simp only [hj, if_pos rfl] at hsingle
    rw [Real.rpow_two] at hsum
    calc _ ≤ C * t / Real.log t ^ 2 := hsingle.trans (by simpa [hj] using hsum)
      _ ≤ max C (4 * Real.log T ^ 2) * t / Real.log t ^ 2 := by
          rw [mul_div_assoc, mul_div_assoc]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) hfrac
  · push_neg at htT
    have hcard : ((((Finset.range (⌊t⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ p ≡ a [MOD W])).card : ℕ) : ℝ)
        ≤ 2 * t := by
      have h1 : ((Finset.range (⌊t⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ p ≡ a [MOD W])).card ≤
          ⌊t⌋₊ + 1 := by
        calc _ ≤ (Finset.range (⌊t⌋₊ + 1)).card := Finset.card_filter_le _ _
          _ = ⌊t⌋₊ + 1 := Finset.card_range _
      have h2 : ((⌊t⌋₊ : ℕ) : ℝ) ≤ t := Nat.floor_le ht0.le
      calc ((((Finset.range (⌊t⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ p ≡ a [MOD W])).card : ℕ) : ℝ)
          ≤ ((⌊t⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast h1
        _ ≤ 2 * t := by push_cast; linarith
    have hφ : (1 : ℝ) ≤ (Nat.totient W : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.totient_pos.mpr hW).ne'
    have hli := li_le t ht
    have hli0 := li_nonneg t ht
    have hdiv : (∫ s in (2 : ℝ)..t, 1 / Real.log s) / (Nat.totient W : ℝ) ≤ 2 * t := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have hdiv0 : 0 ≤ (∫ s in (2 : ℝ)..t, 1 / Real.log s) / (Nat.totient W : ℝ) :=
      div_nonneg hli0 (by linarith)
    have hcard0 : (0 : ℝ) ≤ ((((Finset.range (⌊t⌋₊ + 1)).filter
        (fun p : ℕ => p.Prime ∧ p ≡ a [MOD W])).card : ℕ) : ℝ) := Nat.cast_nonneg _
    have habs : |((((Finset.range (⌊t⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ p ≡ a [MOD W])).card : ℕ) : ℝ) -
        (∫ s in (2 : ℝ)..t, 1 / Real.log s) / (Nat.totient W : ℝ)| ≤ 4 * t := by
      rw [abs_le]; constructor <;> linarith
    have hlog : Real.log t ^ 2 ≤ Real.log T ^ 2 := by
      have := Real.log_le_log ht0 htT.le
      exact pow_le_pow_left₀ hlt.le this 2
    calc _ ≤ 4 * t := habs
      _ = 4 * t * Real.log t ^ 2 / Real.log t ^ 2 := by field_simp
      _ ≤ 4 * t * Real.log T ^ 2 / Real.log t ^ 2 := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left hlog (by linarith)
      _ = 4 * Real.log T ^ 2 * t / Real.log t ^ 2 := by ring
      _ ≤ max C (4 * Real.log T ^ 2) * t / Real.log t ^ 2 := by
          rw [mul_div_assoc, mul_div_assoc]
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) hfrac
