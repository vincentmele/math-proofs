/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246l_l6region`, Prove2Me theorem af265366-ae2d-5b43-b736-922a0f9f3e2f
  https://prove2.me/theorems/af265366-ae2d-5b43-b736-922a0f9f3e2f
Submission 25ae7c6d-5023-49d8-b972-f583ce1899ca by vincentmele,
  submitted 2026-12-29 16:48 UTC, accepted 2026-12-29 16:49 UTC.
Statement by vincentmele, published 2026-12-29 16:47 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-29 16:49 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246l_l6region`;
  4 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_SWPort_001
import Theorems.Thm_SWPort_Davenport_zero_free_region
import Theorems.Thm_SWPort_Davenport_psi_char_of_region

namespace L6aAux

open SWPort SWPort.Davenport

private lemma one_le_q (q : ℕ) [NeZero q] : (1 : ℝ) ≤ q := by
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)

private lemma log_pos_of (q : ℕ) [NeZero q] (t : ℝ) : 0 < Real.log ((q : ℝ) * (|t| + 2)) := by
  apply Real.log_pos
  have := one_le_q q
  nlinarith [abs_nonneg t]

private lemma inRegion_mono {q : ℕ} [NeZero q] {c c' : ℝ} (hcc : c' ≤ c) {s : ℂ}
    (h : InRegion c' q s) : InRegion c q s := by
  unfold InRegion regionBoundary at *
  have hl := log_pos_of q s.im
  have : c' / Real.log ((q : ℝ) * (|s.im| + 2)) ≤ c / Real.log ((q : ℝ) * (|s.im| + 2)) :=
    div_le_div_of_nonneg_right hcc hl.le
  linarith

private lemma isExc_mono {q : ℕ} [NeZero q] {c c' : ℝ} (hcc : c' ≤ c) (χ : DirichletCharacter ℂ q)
    {E : Set ℂ} (h : IsExceptionalSet c χ E) :
    IsExceptionalSet c' χ {z | z ∈ E ∧ InRegion c' q z} := by
  obtain ⟨hsub, hel, hnz⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro a ha b hb; exact hsub ha.1 hb.1
  · intro z hz
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hel z hz.1
    exact ⟨a1, a2, a3, hz.2, a5, a6, a7⟩
  · intro s hs hreg hsE
    by_cases hmem : s ∈ E
    · exact absurd ⟨hmem, hreg⟩ hsE
    · exact hnz s hs (inRegion_mono hcc hreg) hmem

end L6aAux

open SWPort SWPort.Davenport L6aAux

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246l_l6region :
    ∃ c' c₁ c₂ C : ℝ, 0 < c' ∧ 0 < c₁ ∧ 0 < c₂ ∧ 0 < C ∧
      (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (β : ℝ),
        1 - c' / Real.log ((q : ℝ) * 2) ≤ β → β < 1 →
          DirichletCharacter.LFunction χ (β : ℂ) = 0 → χ ≠ 1 ∧ χ.IsQuadratic) ∧
      (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (N : ℕ), 2 ≤ N →
        (q : ℝ) ≤ Real.exp (c₂ * Real.sqrt (Real.log N)) → ∀ T : ℝ,
        (∀ β : ℝ, 1 - c' / Real.log ((q : ℝ) * 2) ≤ β → β < 1 →
          DirichletCharacter.LFunction χ (β : ℂ) = 0 → β ≤ T) →
          ‖(∑ n ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod q)) -
              (if χ = 1 then (N : ℂ) else 0)‖
            ≤ C * N * Real.exp (-c₁ * Real.sqrt (Real.log N)) + 4 * (N : ℝ) ^ T) := by
  classical
  obtain ⟨c0, hc0, hE⟩ := SWPort.Davenport.zero_free_region
  set c' : ℝ := min c0 (1 / 2) with hc'def
  have hc'pos : 0 < c' := lt_min hc0 (by norm_num)
  have hc'le : c' ≤ c0 := min_le_left _ _
  have hc'half : c' ≤ 1 / 2 := min_le_right _ _
  obtain ⟨c₁, c₂, C, h1, h2, h3, hpsi⟩ := SWPort.Davenport.psi_char_of_region c' hc'pos
  -- the exceptional set for the smaller constant
  have hE' : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      IsExceptionalSet c' χ {z : ℂ | z ≠ 1 ∧ InRegion c' q z ∧
        DirichletCharacter.LFunction χ z = 0} := by
    intro q _ χ
    obtain ⟨E, hE1, _⟩ := hE q χ
    have : {z : ℂ | z ≠ 1 ∧ InRegion c' q z ∧ DirichletCharacter.LFunction χ z = 0} =
        {z | z ∈ E ∧ InRegion c' q z} := by
      ext z
      simp only [Set.mem_setOf_eq]
      constructor
      · rintro ⟨hz1, hreg, hL⟩
        refine ⟨?_, hreg⟩
        by_contra hzE
        exact (hE1.2.2 z hz1 (inRegion_mono hc'le hreg) hzE) hL
      · rintro ⟨hzE, hreg⟩
        obtain ⟨_, _, a3, _, a5, _, _⟩ := hE1.2.1 z hzE
        refine ⟨?_, hreg, a5⟩
        intro h1; rw [h1] at a3; simp at a3
    rw [this]
    exact isExc_mono hc'le χ hE1
  have hmemE' : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (β : ℝ),
      1 - c' / Real.log ((q : ℝ) * 2) ≤ β → β < 1 →
      DirichletCharacter.LFunction χ (β : ℂ) = 0 →
      (β : ℂ) ∈ {z : ℂ | z ≠ 1 ∧ InRegion c' q z ∧ DirichletCharacter.LFunction χ z = 0} := by
    intro q _ χ β hβ hβ1 hL
    refine ⟨?_, ?_, hL⟩
    · intro h; have := congrArg Complex.re h; simp at this; linarith
    · unfold InRegion regionBoundary; simpa using hβ
  refine ⟨c', c₁, c₂, C, hc'pos, h1, h2, h3, ?_, ?_⟩
  · intro q _ χ β hβ hβ1 hL
    have := (hE' q χ).2.1 _ (hmemE' q χ β hβ hβ1 hL)
    exact ⟨this.2.2.2.2.2.2, this.2.2.2.2.2.1⟩
  · intro q _ χ N hN hq T hT
    have hexc := hE' q χ
    have hb := hpsi q χ _ hexc N hN hq
    set E' : Set ℂ := {z : ℂ | z ≠ 1 ∧ InRegion c' q z ∧
        DirichletCharacter.LFunction χ z = 0} with hE'def
    set A : ℂ := (∑ n ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
        χ (n : ZMod q)) - (if χ = 1 then (N : ℂ) else 0) with hA
    set F : ℂ := ∑ᶠ z ∈ E', (N : ℂ) ^ z / z with hF
    have hbA : ‖A + F‖ ≤ C * N * Real.exp (-c₁ * Real.sqrt (Real.log N)) := by
      have : A + F = SWPort.Vino.vmSumChar q χ N - (if χ = 1 then (N : ℂ) else 0)
          + ∑ᶠ z ∈ E', (N : ℂ) ^ z / z := rfl
      rw [this]; exact hb
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    have hFb : ‖F‖ ≤ 4 * (N : ℝ) ^ T := by
      rcases hexc.1.eq_empty_or_singleton with h0 | ⟨z0, hz0⟩
      · rw [hF, h0]; simp only [Set.mem_empty_iff_false, finsum_false, finsum_zero, norm_zero]
        positivity
      · have hz0mem : z0 ∈ E' := by rw [hz0]; exact Set.mem_singleton _
        obtain ⟨him, hre0, hre1, hreg, hL0, _, _⟩ := hexc.2.1 z0 hz0mem
        have hzeq : z0 = ((z0.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [him])
        have hbd : 1 - c' / Real.log ((q : ℝ) * 2) ≤ z0.re := by
          have := hreg; unfold InRegion regionBoundary at this; rw [him] at this; simpa using this
        have hTz : z0.re ≤ T := by
          apply hT z0.re hbd hre1
          rw [← hzeq]; exact hL0
        have hrelow : (1 : ℝ) / 4 ≤ z0.re := by
          have hq1 := one_le_q q
          have hlog2 : (2 : ℝ) / 3 < Real.log 2 := by
            have := Real.log_two_gt_d9; linarith
          have hlogq : Real.log 2 ≤ Real.log ((q : ℝ) * 2) :=
            Real.log_le_log (by norm_num) (by nlinarith)
          have hlpos : 0 < Real.log ((q : ℝ) * 2) := by linarith
          have : c' / Real.log ((q : ℝ) * 2) ≤ 3 / 4 := by
            rw [div_le_iff₀ hlpos]; nlinarith
          linarith
        rw [hF, hz0]; rw [finsum_mem_singleton]
        rw [norm_div]
        have hn1 : ‖(N : ℂ) ^ z0‖ = (N : ℝ) ^ z0.re := Complex.norm_natCast_cpow_of_pos (by omega) _
        have hz0n : (1 : ℝ) / 4 ≤ ‖z0‖ := le_trans hrelow (Complex.re_le_norm z0)
        rw [hn1]
        have hpow : (N : ℝ) ^ z0.re ≤ (N : ℝ) ^ T :=
          Real.rpow_le_rpow_of_exponent_le hN1 hTz
        have hpp : 0 < (N : ℝ) ^ z0.re := Real.rpow_pos_of_pos hNpos _
        rw [div_le_iff₀ (by linarith)]
        nlinarith
    calc ‖A‖ = ‖(A + F) - F‖ := by ring_nf
      _ ≤ ‖A + F‖ + ‖F‖ := norm_sub_le _ _
      _ ≤ _ := by linarith
