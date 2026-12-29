/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichael.p186cq_window`, Prove2Me theorem 33884a50-dff5-5f38-96b5-e706bf76a760
  https://prove2.me/theorems/33884a50-dff5-5f38-96b5-e706bf76a760
Submission 16b092d5-d04c-492f-94f8-d7ba1f66ad02 by vincentmele,
  submitted 2026-12-23 05:18 UTC, accepted 2026-12-23 05:19 UTC.
Statement by vincentmele, published 2026-12-23 05:15 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 05:19 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichael_p186cq_window`;
  8 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
open Real Filter
open scoped Topology

namespace ABCarmichael

private lemma p186_dyadic (Θ G : ℝ → ℂ) (C L x₁ : ℝ) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hbase : ∀ x, 4 ≤ x → x < 8 → ‖Θ x - G x‖ ≤ 16)
    (hstep : ∀ x, 8 ≤ x → x ≤ x₁ → ‖(Θ x - G x) - (Θ (x / 2) - G (x / 2))‖ ≤ C * Real.sqrt x * L) :
    ∀ x, 4 ≤ x → x ≤ x₁ → ‖Θ x - G x‖ ≤ 16 + 4 * C * Real.sqrt x * L := by
  have key : ∀ n : ℕ, ∀ x, 4 ≤ x → x ≤ x₁ → x < 8 * 2 ^ n →
      ‖Θ x - G x‖ ≤ 16 + 4 * C * Real.sqrt x * L := by
    intro n
    induction n with
    | zero =>
      intro x hx4 hx1 hx8
      have := hbase x hx4 (by simpa using hx8)
      have h0 : 0 ≤ 4 * C * Real.sqrt x * L := by positivity
      linarith
    | succ n ih =>
      intro x hx4 hx1 hx8
      by_cases hx : x < 8
      · have := hbase x hx4 hx
        have h0 : 0 ≤ 4 * C * Real.sqrt x * L := by positivity
        linarith
      · have hx' : 8 ≤ x := not_lt.mp hx
        have hy := ih (x / 2) (by linarith) (by linarith) (by rw [pow_succ] at hx8; linarith)
        have hs := hstep x hx' hx1
        have hsx : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
        have hsq : Real.sqrt (x / 2) ≤ 0.71 * Real.sqrt x := by
          rw [Real.sqrt_le_iff]
          refine ⟨by positivity, ?_⟩
          have := Real.sq_sqrt (show (0:ℝ) ≤ x by linarith)
          nlinarith
        have h1 : ‖Θ x - G x‖ ≤ ‖Θ (x / 2) - G (x / 2)‖ + ‖(Θ x - G x) - (Θ (x / 2) - G (x / 2))‖ := by
          have : Θ x - G x = (Θ (x / 2) - G (x / 2)) + ((Θ x - G x) - (Θ (x / 2) - G (x / 2))) := by ring
          calc ‖Θ x - G x‖ = ‖(Θ (x / 2) - G (x / 2)) + ((Θ x - G x) - (Θ (x / 2) - G (x / 2)))‖ := by
                rw [← this]
            _ ≤ _ := norm_add_le _ _
        have h2 : 4 * C * Real.sqrt (x / 2) * L ≤ 4 * C * (0.71 * Real.sqrt x) * L := by
          have : 0 ≤ 4 * C := by positivity
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq this) hL
        have h3 : 0 ≤ C * Real.sqrt x * L := by positivity
        nlinarith
  intro x hx4 hx1
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (x / 8) (by norm_num : (1:ℝ) < 2)
  exact key n x hx4 hx1 (by linarith)

private noncomputable def p186Th {M : ℕ} (ξ : DirichletCharacter ℂ M) (x : ℝ) : ℂ :=
  ∑ r ∈ (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime, ξ (r : ZMod M)

private lemma p186_th_diff {M : ℕ} (ξ : DirichletCharacter ℂ M) (a b : ℝ) (hb : 0 ≤ b) (hba : b ≤ a) :
    p186Th ξ a - p186Th ξ b =
      ∑ r ∈ (Finset.range (⌊a⌋₊ + 1)).filter
        (fun r : ℕ => Nat.Prime r ∧ b < (r : ℝ) ∧ (r : ℝ) ≤ a), ξ (r : ZMod M) := by
  have ha : 0 ≤ a := hb.trans hba
  have hsub : (Finset.range (⌊b⌋₊ + 1)).filter Nat.Prime ⊆ (Finset.range (⌊a⌋₊ + 1)).filter Nat.Prime := by
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢
    exact ⟨by have := Nat.floor_le_floor hba; omega, hr.2⟩
  have hd : (Finset.range (⌊a⌋₊ + 1)).filter Nat.Prime \ (Finset.range (⌊b⌋₊ + 1)).filter Nat.Prime =
      (Finset.range (⌊a⌋₊ + 1)).filter (fun r : ℕ => Nat.Prime r ∧ b < (r : ℝ) ∧ (r : ℝ) ≤ a) := by
    ext r
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, Nat.lt_add_one_iff,
      Nat.le_floor_iff ha, Nat.le_floor_iff hb]
    have hnc : ¬ ((r : ℝ) ≤ b) ↔ b < (r : ℝ) := not_le
    tauto
  have := Finset.sum_sdiff (f := fun r : ℕ => ξ (r : ZMod M)) hsub
  rw [hd] at this
  unfold p186Th
  linear_combination (-1 : ℂ) * this

private lemma p186_ii (a b : ℝ) (ha : 4 ≤ a) (hb : 4 ≤ b) :
    IntervalIntegrable (fun v : ℝ => (Real.log v)⁻¹) MeasureTheory.volume a b := by
  apply ContinuousOn.intervalIntegrable
  apply ContinuousOn.inv₀
  · refine Real.continuousOn_log.mono ?_
    intro v hv
    have : 4 ≤ v := by
      rcases Set.mem_uIcc.mp hv with h | h <;> linarith [h.1]
    exact (show (0:ℝ) < v by linarith).ne'
  · intro v hv
    have : 4 ≤ v := by
      rcases Set.mem_uIcc.mp hv with h | h <;> linarith [h.1]
    exact (Real.log_pos (by linarith)).ne'

private lemma p186_log4 : (1 : ℝ) ≤ Real.log 4 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have := Real.exp_one_lt_d9
  linarith

private lemma p186_th_base {M : ℕ} (ξ : DirichletCharacter ℂ M) (x : ℝ) (hx4 : 4 ≤ x) (hx8 : x < 8) :
    ‖p186Th ξ x‖ ≤ 8 := by
  unfold p186Th
  have hfl : ⌊x⌋₊ < 8 := by rw [Nat.floor_lt (by linarith)]; exact_mod_cast hx8
  calc _ ≤ ∑ r ∈ (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime, ‖ξ (r : ZMod M)‖ := norm_sum_le _ _
    _ ≤ ∑ r ∈ (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime, (1 : ℝ) :=
        Finset.sum_le_sum (fun r _ => DirichletCharacter.norm_le_one _ _)
    _ = (((Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime).card : ℝ) := by simp
    _ ≤ 8 := by
        have h1 : ((Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime).card ≤ ⌊x⌋₊ + 1 :=
          (Finset.card_filter_le _ _).trans (by simp)
        have : ((Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime).card ≤ 8 := by omega
        exact_mod_cast this

private lemma p186_int_base (x : ℝ) (hx4 : 4 ≤ x) (hx8 : x < 8) :
    ‖((∫ v in (4:ℝ)..x, (Real.log v)⁻¹ : ℝ) : ℂ)‖ ≤ 4 := by
  rw [Complex.norm_real]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (4:ℝ)) (b := x)
    (f := fun v : ℝ => (Real.log v)⁻¹) (C := 1) (by
      intro v hv
      rw [Set.uIoc_of_le hx4] at hv
      have h1 : 1 ≤ Real.log v := by
        refine p186_log4.trans (Real.log_le_log (by norm_num) hv.1.le)
      rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (by linarith))]
      exact inv_le_one_of_one_le₀ h1)
  rw [abs_of_nonneg (by linarith)] at h
  linarith

/-- the window lemma -/

private theorem p186_window (C : ℝ) (hC : 0 ≤ C) {M : ℕ} [NeZero M] (ξ : DirichletCharacter ℂ M)
    (hdy : ∀ x : ℝ, 4 ≤ x →
      ‖∑ r ∈ (Finset.range (⌊x⌋₊ + 1)).filter
          (fun r : ℕ => Nat.Prime r ∧ x / 2 < (r : ℝ) ∧ (r : ℝ) ≤ x), ξ (r : ZMod M) -
        (if ξ = 1 then ((∫ v in x / 2..x, (Real.log v)⁻¹ : ℝ) : ℂ) else 0)‖ ≤
        C * Real.sqrt x * Real.log ((M : ℝ) * x))
    (X : ℝ) (hX : 10 ≤ X) :
    ‖∑ q ∈ (Finset.range (⌊X⌋₊ + 1)).filter
          (fun q : ℕ => Nat.Prime q ∧ 0.55 * X < (q : ℝ) ∧ (q : ℝ) < 0.95 * X), ξ (q : ZMod M) -
        (if ξ = 1 then ((∫ v in 0.55 * X..0.95 * X, (Real.log v)⁻¹ : ℝ) : ℂ) else 0)‖ ≤
      (40 + 8 * C) * Real.sqrt X * Real.log ((M : ℝ) * X) := by
  classical
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne M)
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = Real.log ((M : ℝ) * X) := ⟨_, rfl⟩
  have hL1 : 1 ≤ L := by
    have h1 : Real.log 10 ≤ L := by
      rw [hLdef]; exact Real.log_le_log (by norm_num) (by nlinarith)
    have h2 : (1 : ℝ) ≤ Real.log 10 := p186_log4.trans (Real.log_le_log (by norm_num) (by norm_num))
    linarith
  have hL0 : 0 ≤ L := by linarith
  set G : ℝ → ℂ := fun x => if ξ = 1 then ((∫ v in (4:ℝ)..x, (Real.log v)⁻¹ : ℝ) : ℂ) else 0 with hG
  have hbase : ∀ x, 4 ≤ x → x < 8 → ‖p186Th ξ x - G x‖ ≤ 16 := by
    intro x hx4 hx8
    have h1 := p186_th_base ξ x hx4 hx8
    have h2 : ‖G x‖ ≤ 4 := by
      simp only [hG]
      split_ifs
      · exact p186_int_base x hx4 hx8
      · simp
    calc _ ≤ ‖p186Th ξ x‖ + ‖G x‖ := norm_sub_le _ _
      _ ≤ 16 := by linarith
  have hstep : ∀ x, 8 ≤ x → x ≤ X → ‖(p186Th ξ x - G x) - (p186Th ξ (x / 2) - G (x / 2))‖ ≤
      C * Real.sqrt x * L := by
    intro x hx8 hxX
    have h1 := hdy x (by linarith)
    have h2 := p186_th_diff ξ x (x / 2) (by linarith) (by linarith)
    have h3 : (p186Th ξ x - G x) - (p186Th ξ (x / 2) - G (x / 2)) =
        ∑ r ∈ (Finset.range (⌊x⌋₊ + 1)).filter
          (fun r : ℕ => Nat.Prime r ∧ x / 2 < (r : ℝ) ∧ (r : ℝ) ≤ x), ξ (r : ZMod M) -
        (if ξ = 1 then ((∫ v in x / 2..x, (Real.log v)⁻¹ : ℝ) : ℂ) else 0) := by
      rw [← h2]
      simp only [hG]
      split_ifs
      · have := intervalIntegral.integral_interval_sub_left (f := fun v : ℝ => (Real.log v)⁻¹)
          (μ := MeasureTheory.volume) (p186_ii 4 x (le_refl _) (by linarith))
          (p186_ii 4 (x / 2) (le_refl _) (by linarith))
        rw [← this]
        push_cast
        ring
      · ring
    rw [h3]
    refine h1.trans ?_
    have hlog : Real.log ((M : ℝ) * x) ≤ L := by
      rw [hLdef]; exact Real.log_le_log (by positivity) (by nlinarith)
    exact mul_le_mul_of_nonneg_left hlog (by positivity)
  have hD := p186_dyadic (p186Th ξ) G C L X hC hL0 hbase hstep
  have hA := hD (0.95 * X) (by linarith) (by linarith)
  have hB := hD (0.55 * X) (by linarith) (by linarith)
  have hsA : Real.sqrt (0.95 * X) ≤ Real.sqrt X := Real.sqrt_le_sqrt (by linarith)
  have hsB : Real.sqrt (0.55 * X) ≤ Real.sqrt X := Real.sqrt_le_sqrt (by linarith)
  have hsX : 1 ≤ Real.sqrt X := by rw [Real.one_le_sqrt]; linarith
  -- the window with non-strict upper end
  set Wle := (Finset.range (⌊0.95 * X⌋₊ + 1)).filter
    (fun r : ℕ => Nat.Prime r ∧ 0.55 * X < (r : ℝ) ∧ (r : ℝ) ≤ 0.95 * X) with hWle
  set W := (Finset.range (⌊X⌋₊ + 1)).filter
    (fun q : ℕ => Nat.Prime q ∧ 0.55 * X < (q : ℝ) ∧ (q : ℝ) < 0.95 * X) with hW
  have hWsub : W ⊆ Wle := by
    intro r hr
    simp only [hW, hWle, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, Nat.lt_add_one_iff] at hr ⊢
    obtain ⟨-, h1, h2, h3⟩ := hr
    exact ⟨(Nat.le_floor_iff (by linarith)).2 h3.le, h1, h2, h3.le⟩
  have hdiffcard : (Wle \ W).card ≤ 1 := by
    rw [Finset.card_le_one]
    have key : ∀ a ∈ Wle \ W, (a : ℝ) = 0.95 * X := by
      intro a ha
      simp only [hW, hWle, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, Nat.lt_add_one_iff,
        Nat.le_floor_iff (show (0:ℝ) ≤ 0.95 * X by linarith), Nat.le_floor_iff (show (0:ℝ) ≤ X by linarith)] at ha
      obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := ha
      by_contra hne
      exact h5 ⟨by linarith, h2, h3, lt_of_le_of_ne h4 hne⟩
    intro a ha b hb
    have := (key a ha).trans (key b hb).symm
    exact_mod_cast this
  have hsplit := Finset.sum_sdiff (f := fun r : ℕ => ξ (r : ZMod M)) hWsub
  have hdiff := p186_th_diff ξ (0.95 * X) (0.55 * X) (by linarith) (by linarith)
  have hextra : ‖∑ r ∈ Wle \ W, ξ (r : ZMod M)‖ ≤ 1 := by
    calc _ ≤ ∑ r ∈ Wle \ W, ‖ξ (r : ZMod M)‖ := norm_sum_le _ _
      _ ≤ ∑ r ∈ Wle \ W, (1 : ℝ) := Finset.sum_le_sum (fun r _ => DirichletCharacter.norm_le_one _ _)
      _ = ((Wle \ W).card : ℝ) := by simp
      _ ≤ 1 := by exact_mod_cast hdiffcard
  have hmain : (if ξ = 1 then ((∫ v in 0.55 * X..0.95 * X, (Real.log v)⁻¹ : ℝ) : ℂ) else 0) =
      G (0.95 * X) - G (0.55 * X) := by
    simp only [hG]
    split_ifs
    · have := intervalIntegral.integral_interval_sub_left (f := fun v : ℝ => (Real.log v)⁻¹)
        (μ := MeasureTheory.volume) (p186_ii 4 (0.95 * X) (le_refl _) (by linarith))
        (p186_ii 4 (0.55 * X) (le_refl _) (by linarith))
      rw [← this]
      push_cast
      ring
    · ring
  rw [hmain, ← hLdef]
  have hexp : ∑ q ∈ W, ξ (q : ZMod M) - (G (0.95 * X) - G (0.55 * X)) =
      ((p186Th ξ (0.95 * X) - G (0.95 * X)) - (p186Th ξ (0.55 * X) - G (0.55 * X))) -
        ∑ r ∈ Wle \ W, ξ (r : ZMod M) := by
    have : p186Th ξ (0.95 * X) - p186Th ξ (0.55 * X) = ∑ r ∈ Wle, ξ (r : ZMod M) := hdiff
    have h2 : ∑ r ∈ Wle \ W, ξ (r : ZMod M) + ∑ r ∈ W, ξ (r : ZMod M) = ∑ r ∈ Wle, ξ (r : ZMod M) := hsplit
    linear_combination (-1 : ℂ) * this + h2
  rw [hexp]
  have hC4 : 0 ≤ C * Real.sqrt X * L := by positivity
  have e1 : 4 * C * Real.sqrt (0.95 * X) * L ≤ 4 * C * Real.sqrt X * L := by
    have : 0 ≤ 4 * C := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsA this) hL0
  have e2 : 4 * C * Real.sqrt (0.55 * X) * L ≤ 4 * C * Real.sqrt X * L := by
    have : 0 ≤ 4 * C := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsB this) hL0
  have hsL : 1 ≤ Real.sqrt X * L := by nlinarith
  have f1 := norm_sub_le ((p186Th ξ (0.95 * X) - G (0.95 * X))) ((p186Th ξ (0.55 * X) - G (0.55 * X)))
  have f2 := norm_sub_le ((p186Th ξ (0.95 * X) - G (0.95 * X)) - (p186Th ξ (0.55 * X) - G (0.55 * X)))
    (∑ r ∈ Wle \ W, ξ (r : ZMod M))
  have f3 : 40 ≤ 40 * (Real.sqrt X * L) := by nlinarith
  nlinarith [f1, f2, hextra, hA, hB, e1, e2, hsL, f3]

end ABCarmichael

theorem _root_.P2MRelease.sol_ABCarmichael_p186cq_window  (C : ℝ) (hC : 0 ≤ C) {M : ℕ} [NeZero M] (ξ : DirichletCharacter ℂ M)
    (hdy : ∀ x : ℝ, 4 ≤ x →
      ‖∑ r ∈ (Finset.range (⌊x⌋₊ + 1)).filter
          (fun r : ℕ => Nat.Prime r ∧ x / 2 < (r : ℝ) ∧ (r : ℝ) ≤ x), ξ (r : ZMod M) -
        (if ξ = 1 then ((∫ v in x / 2..x, (Real.log v)⁻¹ : ℝ) : ℂ) else 0)‖ ≤
        C * Real.sqrt x * Real.log ((M : ℝ) * x))
    (X : ℝ) (hX : 10 ≤ X) :
    ‖∑ q ∈ (Finset.range (⌊X⌋₊ + 1)).filter
          (fun q : ℕ => Nat.Prime q ∧ 0.55 * X < (q : ℝ) ∧ (q : ℝ) < 0.95 * X), ξ (q : ZMod M) -
        (if ξ = 1 then ((∫ v in 0.55 * X..0.95 * X, (Real.log v)⁻¹ : ℝ) : ℂ) else 0)‖ ≤
      (40 + 8 * C) * Real.sqrt X * Real.log ((M : ℝ) * X) := ABCarmichael.p186_window C hC ξ hdy X hX
