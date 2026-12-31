/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246s_split_recip`, Prove2Me theorem c7369ab0-756e-51ad-8e3a-990c4d7067a0
  https://prove2.me/theorems/c7369ab0-756e-51ad-8e3a-990c4d7067a0
Submission 63151bae-0b6d-4231-a230-fb8e50160fd9 by vincentmele,
  submitted 2026-12-29 23:26 UTC, accepted 2026-12-29 23:27 UTC.
Statement by vincentmele, published 2026-12-29 23:13 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-29 23:27 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246s_split_recip`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Theorems.Thm_MertensTheorems_mertens_second
import Theorems.Thm_LarsenShiftedCarmichael_p246s_chi_count
import Theorems.Thm_LarsenShiftedCarmichael_p246s_abel

open LarsenShiftedCarmichael

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246s_split_recip (v : ℤ) (hv : Squarefree v) (hv1 : v ≠ 1) (W : ℕ) (hW : 0 < W)
    (hWv : 8 * v ∣ (W : ℤ)) :
    ∃ E : ℝ, ∀ T : ℕ, 3 ≤ T →
      ∑ p ∈ (Finset.range (T + 1)).filter (fun p => p.Prime ∧ ¬ p ∣ W ∧ jacobiSym v p = 1), (1 : ℝ) / p ≤
        Real.log (Real.log T) / 2 + E := by
  classical
  have hW2 : 2 ∣ W := by
    have h : (2 : ℤ) ∣ (W : ℤ) := (Dvd.intro (4 * v) (by ring)).trans hWv
    exact_mod_cast h
  obtain ⟨Cχ, hCχ⟩ := p246s_chi_count v hv hv1 W hW hWv
  set c : ℕ → ℝ := fun k => if k.Prime ∧ Nat.Coprime k W then (jacobiSym v k : ℝ) else 0 with hc
  obtain ⟨KA, hKA0, hKA⟩ := p246s_abel c Cχ hCχ
  obtain ⟨M, C, hC, hmert⟩ := MertensTheorems.mertens_second
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcabs : ∀ k, |c k| ≤ 1 := by
    intro k; simp only [hc]
    split_ifs
    · rcases jacobiSym.trichotomy v k with h | h | h <;> rw [h] <;> norm_num
    · simp
  refine ⟨(M + C / Real.log 2 + KA / Real.log 2) / 2, ?_⟩
  intro T hT
  set F := (Finset.range (T + 1)).filter (fun p => p.Prime ∧ ¬ p ∣ W ∧ jacobiSym v p = 1) with hF
  set P := (Finset.range (T + 1)).filter Nat.Prime with hP
  have hFP : F ⊆ P := by
    intro p hp
    simp only [hF, hP, Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, hp.2.1⟩
  have hcF : ∀ p ∈ F, c p = 1 := by
    intro p hp
    obtain ⟨-, hpp, hpW, hpJ⟩ := Finset.mem_filter.mp hp
    have hcop : Nat.Coprime p W := (Nat.Prime.coprime_iff_not_dvd hpp).mpr hpW
    simp only [hc, if_pos (And.intro hpp hcop), hpJ]; norm_num
  have h1 : ∑ p ∈ F, (1 : ℝ) / p = ∑ p ∈ F, ((1 + c p) / 2) / p := by
    apply Finset.sum_congr rfl; intro p hp; rw [hcF p hp]; ring
  have h2 : ∑ p ∈ F, ((1 + c p) / 2) / p ≤ ∑ p ∈ P, ((1 + c p) / 2) / p := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hFP
    intro p _ _
    have : -1 ≤ c p := (abs_le.mp (hcabs p)).1
    apply div_nonneg (by linarith) (Nat.cast_nonneg _)
  have h3 : ∑ p ∈ P, ((1 + c p) / 2) / p =
      (1 / 2) * ∑ p ∈ P, (1 : ℝ) / p + (1 / 2) * ∑ p ∈ P, c p / p := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro p _; ring
  have h4 : ∑ p ∈ P, c p / p = ∑ k ∈ Finset.Ioc ⌊(2 : ℝ)⌋₊ ⌊(T : ℝ)⌋₊, c k / k := by
    rw [Nat.floor_natCast]
    have h2' : ⌊(2 : ℝ)⌋₊ = 2 := by norm_num
    rw [h2']
    have hP' : ∑ p ∈ P, c p / p = ∑ k ∈ Finset.range (T + 1), c k / k := by
      rw [hP, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k _
      split_ifs with hk
      · rfl
      · simp [hc, hk]
    rw [hP']
    symm
    apply Finset.sum_subset
    · intro k hk
      simp only [Finset.mem_Ioc, Finset.mem_range] at hk ⊢
      omega
    · intro k hk hk'
      simp only [Finset.mem_Ioc, Finset.mem_range, not_and, not_le] at hk hk'
      have hk2 : k ≤ 2 := by
        by_contra h; push_neg at h; exact absurd (hk' h) (by omega)
      have : c k = 0 := by
        simp only [hc]
        rw [if_neg]
        rintro ⟨hkp, hkc⟩
        have := hkp.two_le
        have hk2' : k = 2 := by omega
        rw [hk2'] at hkc
        have := Nat.Coprime.coprime_dvd_right hW2 hkc
        norm_num at this
      rw [this, zero_div]
  have hT3 : (3 : ℝ) ≤ T := by exact_mod_cast hT
  have hlT : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) (by linarith)
  have h5 := hKA 2 T le_rfl (by linarith)
  have h6 := hmert T (by omega)
  have hP2 : ∑ p ∈ P, (1 : ℝ) / p = ∑ p ∈ (Finset.range (T + 1)).filter Nat.Prime, (1 : ℝ) / p := rfl
  have hCT : C / Real.log T ≤ C / Real.log 2 := div_le_div_of_nonneg_left hC hl2 hlT
  rw [h1]
  refine h2.trans ?_
  rw [h3, h4]
  have := (abs_le.mp h5).2
  have := (abs_le.mp h6).2
  rw [hP2]
  linarith
