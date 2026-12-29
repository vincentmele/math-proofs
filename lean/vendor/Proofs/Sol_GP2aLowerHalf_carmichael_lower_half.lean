/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `GP2aLowerHalf.carmichael_lower_half`, Prove2Me theorem 180bc7fc-0804-54ba-bc74-1169de3b73ce
  https://prove2.me/theorems/180bc7fc-0804-54ba-bc74-1169de3b73ce
Submission d35501b2-4d6f-4439-8fe5-a17c4b5dd74c by vincentmele,
  submitted 2026-12-27 02:24 UTC, accepted 2026-12-27 02:26 UTC.
Statement by vincentmele, published 2026-12-26 21:17 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 02:26 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_GP2aLowerHalf_carmichael_lower_half`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Theorems.Thm_GP2aLowerHalf_carmichael_one_supply
import Theorems.Thm_GP2aLowerHalf_hypothesisU_VS

open GP2aLowerHalf

theorem _root_.P2MRelease.sol_GP2aLowerHalf_carmichael_lower_half (hGRH : ABCarmichael.GRHStatement) (hU : HypothesisU)
    (I : Set ℝ) (hI : IsCompact I) (hIsub : I ⊆ Set.Ioo (1 / 2) 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x → ∀ k : ℕ, nu k x ∈ I →
      x ^ (nu k x - ε) ≤ carmichaelCount k x := by
  by_cases hne : I.Nonempty
  swap
  · exact ⟨0, fun x _ k hk => absurd ⟨_, hk⟩ hne⟩
  set νm := sInf I with hνm
  set νp := sSup I with hνp
  have hνmI : νm ∈ I := hI.sInf_mem hne
  have hνpI : νp ∈ I := hI.sSup_mem hne
  have hlow : ∀ ν ∈ I, νm ≤ ν := fun ν hν => csInf_le hI.bddBelow hν
  have hup : ∀ ν ∈ I, ν ≤ νp := fun ν hν => le_csSup hI.bddAbove hν
  have hνm1 : 1 / 2 < νm := (hIsub hνmI).1
  have hνp1 : νp < 1 := (hIsub hνpI).2
  have hmp : νm ≤ νp := hlow νp hνpI
  set h : ℝ := min (ε / 2) (νm - 1 / 2) with hh
  have hh0 : 0 < h := lt_min (by linarith) (by linarith)
  have hh1 : h ≤ ε / 2 := min_le_left _ _
  have hh2 : h ≤ νm - 1 / 2 := min_le_right _ _
  -- the pieces `J i = I ∩ [νm + i h, νm + (i+1) h]` and their exponents `b i`
  set b : ℕ → ℝ := fun i => νm + i * h - h / 2 with hb
  set J : ℕ → Set ℝ := fun i => I ∩ Set.Icc (νm + i * h) (νm + (i + 1) * h) with hJ
  have hpiece : ∀ i : ℕ, ∃ xi : ℝ, ∀ x : ℝ, xi ≤ x → ∀ k : ℕ, nu k x ∈ J i →
      x ^ (b i - ε / 4) ≤ carmichaelCount k x := by
    intro i
    by_cases hJne : (J i).Nonempty
    swap
    · exact ⟨0, fun x _ k hk => absurd ⟨_, hk⟩ hJne⟩
    obtain ⟨ν₀, hν₀⟩ := hJne
    have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have hbi1 : 1 / 2 < b i := by simp only [hb]; nlinarith
    have hbi2 : b i < 1 := by
      have h1 : νm + i * h ≤ ν₀ := hν₀.2.1
      have h2 : ν₀ ≤ νp := hup ν₀ hν₀.1
      simp only [hb]; linarith
    set Bi : ℝ := 1 / (1 - b i) with hBi
    have h1b : 0 < 1 - b i := by linarith
    have hB2 : 2 < Bi := by
      rw [hBi, lt_div_iff₀ h1b]; linarith
    have hBinv : 1 - 1 / Bi = b i := by
      rw [hBi, one_div_one_div]; ring
    have hVS : VS Bi := hypothesisU_VS hU Bi hB2
    have hJc : IsCompact (J i) := hI.inter_right isClosed_Icc
    have hJsub : J i ⊆ Set.Ioo (1 - 1 / Bi) 1 := by
      intro ν hν
      rw [hBinv]
      refine ⟨?_, (hIsub hν.1).2⟩
      have h1 : νm + i * h ≤ ν := hν.2.1
      simp only [hb]; linarith
    obtain ⟨xi, hxi⟩ := carmichael_one_supply hGRH Bi hB2 hVS (J i) hJc hJsub (ε / 4) (by linarith)
    refine ⟨xi, fun x hx k hk => ?_⟩
    have := hxi x hx k hk
    rwa [hBinv] at this
  choose f hf using hpiece
  set N : ℕ := ⌈(νp - νm) / h⌉₊ + 1 with hN
  refine ⟨1 + ∑ i ∈ Finset.range N, |f i|, fun x hx k hk => ?_⟩
  set ν : ℝ := nu k x with hν
  have hνm' : νm ≤ ν := hlow ν hk
  have hνp' : ν ≤ νp := hup ν hk
  -- the index of the piece containing `ν`
  set i : ℕ := ⌊(ν - νm) / h⌋₊ with hi
  have hi1 : (i : ℝ) ≤ (ν - νm) / h := Nat.floor_le (div_nonneg (by linarith) hh0.le)
  have hi2 : (ν - νm) / h < i + 1 := Nat.lt_floor_add_one _
  have hiN : i < N := by
    have h3 : (i : ℝ) ≤ ⌈(νp - νm) / h⌉₊ := by
      refine hi1.trans (le_trans ?_ (Nat.le_ceil _))
      exact div_le_div_of_nonneg_right (by linarith) hh0.le
    have h4 : i ≤ ⌈(νp - νm) / h⌉₊ := by exact_mod_cast h3
    omega
  have hν1 : νm + i * h ≤ ν := by
    rw [le_div_iff₀ hh0] at hi1; linarith
  have hν2 : ν ≤ νm + (i + 1) * h := by
    rw [div_lt_iff₀ hh0] at hi2; linarith
  have hνJ : ν ∈ J i := ⟨hk, hν1, hν2⟩
  have hfi : f i ≤ 1 + ∑ j ∈ Finset.range N, |f j| := by
    have h5 : |f i| ≤ ∑ j ∈ Finset.range N, |f j| :=
      Finset.single_le_sum (f := fun j => |f j|) (fun j _ => abs_nonneg _) (Finset.mem_range.2 hiN)
    linarith [le_abs_self (f i)]
  have hsum : 0 ≤ ∑ j ∈ Finset.range N, |f j| := Finset.sum_nonneg (fun j _ => abs_nonneg _)
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have key := hf i x (hfi.trans hx) k hνJ
  refine le_trans ?_ key
  apply Real.rpow_le_rpow_of_exponent_le hx1
  have hbi : b i - ε / 4 ≥ ν - ε := by
    simp only [hb]
    nlinarith
  linarith
