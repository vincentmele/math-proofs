/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `CarmichaelShort.spread_lemma`, Prove2Me theorem 6eb28791-ef1e-58ed-82b4-db8b1701af12
  https://prove2.me/theorems/6eb28791-ef1e-58ed-82b4-db8b1701af12
Submission fd87f8c1-2761-425f-b618-a1814e8ab111 by vincentmele,
  submitted 2026-12-23 10:28 UTC, accepted 2026-12-23 10:29 UTC.
Statement by vincentmele, published 2026-12-22 21:24 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 10:29 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_CarmichaelShort_spread_lemma`;
  9 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_FCG_NumberTheory_Carmichael
import Definitions.Def_CarmichaelShort
import Theorems.Thm_ABCarmichael_brun_titchmarsh_mv
set_option autoImplicit false

open Real Filter
open scoped Topology
open CarmichaelShort



namespace CarmichaelShort

/-- The statement of the item `brun_titchmarsh_interval` (display (4.1)), as a hypothesis. -/
private def BrunTitchmarshIntervalStatement : Prop :=
  ∀ (y z : ℝ), 0 < y → 1 < z →
    ({p : ℕ | p.Prime ∧ y < p ∧ (p : ℝ) ≤ y + z}.ncard : ℝ) ≤ 2 * z / Real.log z

private noncomputable def tt (ω : ℝ) (p : ℕ) : ℝ := ω * Real.log p / (2 * Real.pi)

private lemma distNearestInt_neg (t : ℝ) : distNearestInt (-t) = distNearestInt t := by
  have h1 : ∀ s : ℝ, distNearestInt (-s) ≤ distNearestInt s := by
    intro s
    unfold distNearestInt
    have := round_le (-s) (-(round s))
    calc |-s - (round (-s) : ℝ)| ≤ |-s - ((-(round s) : ℤ) : ℝ)| := this
      _ = |s - round s| := by
        rw [← abs_neg]; congr 1; push_cast; ring
  exact le_antisymm (h1 t) (by simpa using h1 (-t))

private lemma finset_bt (hBT : BrunTitchmarshIntervalStatement) (S : Finset ℕ) (y z : ℝ) (hy : 0 < y)
    (hz : 1 < z) (hS : ∀ p ∈ S, p.Prime ∧ y < p ∧ (p : ℝ) ≤ y + z) :
    (S.card : ℝ) ≤ 2 * z / Real.log z := by
  refine le_trans ?_ (hBT y z hy hz)
  have hfin : {p : ℕ | p.Prime ∧ y < p ∧ (p : ℝ) ≤ y + z}.Finite := by
    apply (Set.finite_Iic (⌈y + z⌉₊)).subset
    intro p hp
    have h : (p : ℝ) ≤ (⌈y + z⌉₊ : ℝ) := hp.2.2.trans (Nat.le_ceil _)
    exact_mod_cast h
  have h : S.card ≤ {p : ℕ | p.Prime ∧ y < p ∧ (p : ℝ) ≤ y + z}.ncard := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (fun p hp => hS p hp) hfin
  exact_mod_cast h

private lemma spread_Sj (hBT : BrunTitchmarshIntervalStatement) (X : ℝ) (hX : 16 ≤ X) (P' : Finset ℕ)
    (hP' : ∀ p ∈ P', p.Prime ∧ X / 2 < p ∧ (p : ℝ) ≤ X) (ω : ℝ) (hω0 : 0 < ω)
    (L R z η : ℝ) (hL : 0 < L) (hRpos : 0 < R) (hzpos : 0 < z) (hz1 : 1 < z) (hz36 : z < X / 2)
    (hlogz : L / 2 ≤ Real.log z) (hηdef : η = ω / (384 * Real.pi * R))
    (hXlam : X * (1 / (96 * R)) = z / 2) :
    ∀ j : ℤ, ((P'.filter (fun p => |tt ω p - j| ≤ η)).card : ℝ) ≤ 4 * z / L := by
  have hpipos : 0 < Real.pi := Real.pi_pos
  have hlogzpos : 0 < Real.log z := Real.log_pos hz1
  have hX0 : 0 < X := by linarith
  intro j
  by_cases hne : (P'.filter (fun p => |tt ω p - j| ≤ η)).Nonempty
  · obtain ⟨p0, hp0S, hmax⟩ :=
      (P'.filter (fun p => |tt ω p - j| ≤ η)).exists_max_image (fun p : ℕ => p) hne
    have hp0P : p0 ∈ P' := (Finset.mem_filter.1 hp0S).1
    have hp0t : |tt ω p0 - j| ≤ η := (Finset.mem_filter.1 hp0S).2
    obtain ⟨hp0pr, hp0lo, hp0hi⟩ := hP' p0 hp0P
    have hp0pos : (0:ℝ) < p0 := by linarith
    have hlam : ∀ p ∈ P'.filter (fun p => |tt ω p - j| ≤ η), (p:ℝ) ≥ p0 - z / 2 := by
      intro p hpS
      have hpP : p ∈ P' := (Finset.mem_filter.1 hpS).1
      have hpt : |tt ω p - j| ≤ η := (Finset.mem_filter.1 hpS).2
      obtain ⟨hppr, hplo, hphi⟩ := hP' p hpP
      have hppos : (0:ℝ) < p := by linarith
      have h1 : tt ω p0 - tt ω p ≤ 2 * η := by
        have := abs_le.1 hp0t
        have := abs_le.1 hpt
        linarith
      have h2 : ω * (Real.log p0 - Real.log p) ≤ ω * (1 / (96 * R)) := by
        have e : tt ω p0 - tt ω p = ω * (Real.log p0 - Real.log p) / (2 * Real.pi) := by
          unfold tt; ring
        rw [e, div_le_iff₀ (by positivity), hηdef] at h1
        have e2 : 2 * (ω / (384 * Real.pi * R)) * (2 * Real.pi) = ω * (1 / (96 * R)) := by
          field_simp; ring
        linarith
      have h3 : Real.log p0 - Real.log p ≤ 1 / (96 * R) := le_of_mul_le_mul_left h2 hω0
      have hlam0 : 0 ≤ 1 / (96 * R) := by positivity
      have e1 : 1 - 1 / (96 * R) ≤ Real.exp (-(1 / (96 * R))) := by
        linarith [Real.add_one_le_exp (-(1 / (96 * R)))]
      have h4 : (p0:ℝ) * (1 - 1 / (96 * R)) ≤ p := by
        calc (p0:ℝ) * (1 - 1 / (96 * R)) ≤ p0 * Real.exp (-(1 / (96 * R))) :=
              mul_le_mul_of_nonneg_left e1 hp0pos.le
          _ = Real.exp (Real.log p0 + -(1 / (96 * R))) := by
              rw [Real.exp_add, Real.exp_log hp0pos]
          _ ≤ Real.exp (Real.log p) := Real.exp_le_exp.2 (by linarith)
          _ = p := Real.exp_log hppos
      have h5 : (p0:ℝ) * (1 / (96 * R)) ≤ z / 2 := by
        rw [← hXlam]; exact mul_le_mul_of_nonneg_right hp0hi hlam0
      nlinarith
    have hcard : ((P'.filter (fun p => |tt ω p - j| ≤ η)).card : ℝ) ≤ 2 * z / Real.log z := by
      apply finset_bt hBT _ (p0 - z) z (by linarith) hz1
      intro p hp
      refine ⟨(hP' p (Finset.mem_filter.1 hp).1).1, ?_, ?_⟩
      · have := hlam p hp; linarith
      · have : (p:ℝ) ≤ p0 := Nat.cast_le.2 (hmax p hp)
        linarith
    have h6 : 2 * z / Real.log z ≤ 4 * z / L := by
      rw [div_le_div_iff₀ hlogzpos hL]
      nlinarith [mul_le_mul_of_nonneg_left hlogz hzpos.le]
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne]
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity

private lemma spread_pos (hBT : BrunTitchmarshIntervalStatement) (X : ℝ) (hX : 16 ≤ X) (P' : Finset ℕ)
    (hP' : ∀ p ∈ P', p.Prime ∧ X / 2 < p ∧ (p : ℝ) ≤ X)
    (hR : X / (P'.card * Real.log X) ≤ Real.sqrt X / 48) (ω : ℝ) (hω0 : 0 < ω) (hω : ω ≤ 40) :
    1 / (2 * (384 * Real.pi) ^ 2) * P'.card * ω ^ 2 / (X / (P'.card * Real.log X)) ^ 2 ≤
      ∑ p ∈ P', distNearestInt (tt ω p) ^ 2 := by
  by_cases hN0 : P'.card = 0
  · have h0 : P' = ∅ := Finset.card_eq_zero.1 hN0
    subst h0
    simp
  have hNpos : (0:ℝ) < P'.card := by exact_mod_cast Nat.pos_of_ne_zero hN0
  have hX0 : 0 < X := by linarith
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  have hpi : (3.14:ℝ) < Real.pi := Real.pi_gt_d2
  have hpipos : 0 < Real.pi := Real.pi_pos
  obtain ⟨N, hNdef⟩ : ∃ N : ℝ, N = P'.card := ⟨_, rfl⟩
  rw [← hNdef] at hNpos hR ⊢
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = Real.log X := ⟨_, rfl⟩
  rw [← hLdef] at hL hR ⊢
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = X / (N * L) := ⟨_, rfl⟩
  rw [← hRdef] at hR ⊢
  have hN' : N ≠ 0 := hNpos.ne'
  have hL' : L ≠ 0 := hL.ne'
  have hX' : X ≠ 0 := hX0.ne'
  have hRpos : 0 < R := by rw [hRdef]; positivity
  have hR' : R ≠ 0 := hRpos.ne'
  have hlog2 : Real.log (X / 2) = L - Real.log 2 := by
    rw [hLdef, Real.log_div hX0.ne' two_ne_zero]
  -- R > 3/4
  have hR34 : 3 / 4 ≤ R := by
    have hl2 : 0 < Real.log (X / 2) := Real.log_pos (by linarith)
    have h1 : (P'.card : ℝ) ≤ 2 * (X / 2) / Real.log (X / 2) :=
      finset_bt hBT P' (X / 2) (X / 2) (by linarith) (by linarith) (by
        intro p hp
        obtain ⟨a, b, c⟩ := hP' p hp
        exact ⟨a, b, by linarith⟩)
    rw [← hNdef, le_div_iff₀ hl2] at h1
    have h16 : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16:ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
    have h16' : Real.log 16 ≤ L := by rw [hLdef]; exact Real.log_le_log (by norm_num) hX
    have h3 : 3 / 4 * L ≤ Real.log (X / 2) := by rw [hlog2]; linarith
    rw [hRdef, le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left h3 hNpos.le
    linarith
  have hs : 0 < Real.sqrt X := Real.sqrt_pos.2 hX0
  have hsq : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt hX0.le
  have hs4 : 4 ≤ Real.sqrt X := by
    by_contra h
    push_neg at h
    nlinarith
  obtain ⟨z, hzdef⟩ : ∃ z : ℝ, z = X / (48 * R) := ⟨_, rfl⟩
  have hzpos : 0 < z := by rw [hzdef]; positivity
  have hzR : z * (48 * R) = X := by rw [hzdef]; field_simp
  have hzs : Real.sqrt X ≤ z := by
    have h48 : 48 * R ≤ Real.sqrt X := by linarith
    rw [hzdef, le_div_iff₀ (by positivity)]
    calc Real.sqrt X * (48 * R) ≤ Real.sqrt X * Real.sqrt X :=
          mul_le_mul_of_nonneg_left h48 hs.le
      _ = X := hsq
  have hz1 : 1 < z := by linarith
  have hzN : z = N * L / 48 := by rw [hzdef, hRdef]; field_simp
  have hlogz : L / 2 ≤ Real.log z := by
    have := Real.log_le_log hs hzs
    rw [Real.log_sqrt hX0.le, ← hLdef] at this
    exact this
  have hlogzpos : 0 < Real.log z := Real.log_pos hz1
  have hz36 : z < X / 2 := by nlinarith [mul_le_mul_of_nonneg_left hR34 hzpos.le]
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = ω / (384 * Real.pi * R) := ⟨_, rfl⟩
  have hηpos : 0 < η := by rw [hηdef]; positivity
  have hη : η ≤ 1 / 20 := by
    rw [hηdef, div_le_iff₀ (by positivity)]
    have : 3.14 * (3 / 4) < Real.pi * R := lt_of_lt_of_le (mul_lt_mul_of_pos_right hpi (by norm_num)) (mul_le_mul_of_nonneg_left hR34 Real.pi_pos.le)
    nlinarith
  have hXlam : X * (1 / (96 * R)) = z / 2 := by
    rw [hzdef]; field_simp; ring
  have hSj := spread_Sj hBT X hX P' hP' ω hω0 L R z η hL hRpos hzpos hz1 hz36 hlogz hηdef hXlam
  -- the bad primes
  have hB : ((P'.filter (fun p => distNearestInt (tt ω p) ≤ η)).card : ℝ) ≤ N / 2 := by
    obtain ⟨m, hm⟩ : ∃ m : ℤ, m = ⌈ω * Real.log (X / 2) / (2 * Real.pi) - η⌉ := ⟨_, rfl⟩
    have hl2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    have hl2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h92 : ω * Real.log 2 / (2 * Real.pi) ≤ 9 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [mul_le_mul hω hl2.le hl2pos.le (by norm_num)]
    have hsub : P'.filter (fun p => distNearestInt (tt ω p) ≤ η) ⊆
        (Finset.Icc m (m + 5)).biUnion
          (fun j : ℤ => P'.filter (fun p => |tt ω p - j| ≤ η)) := by
      intro p hp
      obtain ⟨hpP, hpd⟩ := Finset.mem_filter.1 hp
      obtain ⟨j, hjdef⟩ : ∃ j : ℤ, j = round (tt ω p) := ⟨_, rfl⟩
      have hpd' : |tt ω p - (j : ℝ)| ≤ η := by rw [hjdef]; exact hpd
      rw [Finset.mem_biUnion]
      refine ⟨j, ?_, Finset.mem_filter.2 ⟨hpP, hpd'⟩⟩
      obtain ⟨hpr, hplo, hphi⟩ := hP' p hpP
      have hppos : (0:ℝ) < p := by linarith
      have hj := abs_le.1 hpd'
      have ha : ω * Real.log (X / 2) / (2 * Real.pi) ≤ tt ω p := by
        unfold tt
        have : Real.log (X / 2) ≤ Real.log p := Real.log_le_log (by linarith) hplo.le
        have := mul_le_mul_of_nonneg_left this hω0.le
        exact div_le_div_of_nonneg_right this (by positivity)
      have hb : tt ω p ≤ ω * Real.log (X / 2) / (2 * Real.pi) + 9 / 2 := by
        have hlp : Real.log p ≤ Real.log (X / 2) + Real.log 2 := by
          have := Real.log_le_log hppos hphi
          rw [← hLdef] at this
          linarith
        have h7 : tt ω p ≤ ω * (Real.log (X / 2) + Real.log 2) / (2 * Real.pi) := by
          unfold tt
          have := mul_le_mul_of_nonneg_left hlp hω0.le
          exact div_le_div_of_nonneg_right this (by positivity)
        have e : ω * (Real.log (X / 2) + Real.log 2) / (2 * Real.pi)
            = ω * Real.log (X / 2) / (2 * Real.pi) + ω * Real.log 2 / (2 * Real.pi) := by ring
        linarith
      have hm1 : ω * Real.log (X / 2) / (2 * Real.pi) - η ≤ (m : ℝ) := by
        rw [hm]; exact Int.le_ceil _
      rw [Finset.mem_Icc]
      constructor
      · rw [hm]
        apply Int.ceil_le.2
        linarith
      · have hjle : (j : ℝ) ≤ (m : ℝ) + 5 := by linarith
        have : j ≤ m + 5 := by exact_mod_cast hjle
        exact this
    have hcardI : (Finset.Icc m (m + 5)).card = 6 := by rw [Int.card_Icc]; omega
    have h1 : ((P'.filter (fun p => distNearestInt (tt ω p) ≤ η)).card : ℝ) ≤
        ∑ j ∈ Finset.Icc m (m + 5), ((P'.filter (fun p => |tt ω p - j| ≤ η)).card : ℝ) := by
      have := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      exact_mod_cast this
    calc ((P'.filter (fun p => distNearestInt (tt ω p) ≤ η)).card : ℝ)
        ≤ ∑ j ∈ Finset.Icc m (m + 5), ((P'.filter (fun p => |tt ω p - j| ≤ η)).card : ℝ) := h1
      _ ≤ ∑ j ∈ Finset.Icc m (m + 5), 4 * z / L := Finset.sum_le_sum (fun j _ => hSj j)
      _ = 6 * (4 * z / L) := by rw [Finset.sum_const, hcardI]; simp
      _ = N / 2 := by rw [hzN]; field_simp; ring
  -- assembly
  have hsum : N / 2 * η ^ 2 ≤ ∑ p ∈ P', distNearestInt (tt ω p) ^ 2 := by
    have hpart := Finset.card_filter_add_card_filter_not (s := P')
      (fun p => distNearestInt (tt ω p) ≤ η)
    have hGcard : N / 2 ≤
        ((P'.filter (fun p => ¬ distNearestInt (tt ω p) ≤ η)).card : ℝ) := by
      have : (((P'.filter (fun p => distNearestInt (tt ω p) ≤ η)).card +
          (P'.filter (fun p => ¬ distNearestInt (tt ω p) ≤ η)).card : ℕ) : ℝ) = N := by
        rw [hpart, hNdef]
      push_cast at this
      linarith
    calc N / 2 * η ^ 2
        ≤ ((P'.filter (fun p => ¬ distNearestInt (tt ω p) ≤ η)).card : ℝ) * η ^ 2 :=
          mul_le_mul_of_nonneg_right hGcard (sq_nonneg η)
      _ = ∑ p ∈ P'.filter (fun p => ¬ distNearestInt (tt ω p) ≤ η), η ^ 2 := by simp
      _ ≤ ∑ p ∈ P'.filter (fun p => ¬ distNearestInt (tt ω p) ≤ η), distNearestInt (tt ω p) ^ 2 :=
          Finset.sum_le_sum (fun p hp =>
            pow_le_pow_left₀ hηpos.le (not_le.1 (Finset.mem_filter.1 hp).2).le 2)
      _ ≤ ∑ p ∈ P', distNearestInt (tt ω p) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => sq_nonneg _)
  have hEq : 1 / (2 * (384 * Real.pi) ^ 2) * N * ω ^ 2 / R ^ 2 = N / 2 * η ^ 2 := by
    rw [hηdef]; field_simp
  rw [hEq]
  exact hsum

private theorem spread_lemma_of (hBT : BrunTitchmarshIntervalStatement)
    (X : ℝ) (hX : 16 ≤ X) (P' : Finset ℕ)
    (hP' : ∀ p ∈ P', p.Prime ∧ X / 2 < p ∧ (p : ℝ) ≤ X)
    (hR : X / (P'.card * Real.log X) ≤ Real.sqrt X / 48) (ω : ℝ) (hω0 : ω ≠ 0) (hω : |ω| ≤ 40) :
    1 / (2 * (384 * Real.pi) ^ 2) * P'.card * ω ^ 2 / (X / (P'.card * Real.log X)) ^ 2 ≤
      ∑ p ∈ P', distNearestInt (ω * Real.log p / (2 * Real.pi)) ^ 2 := by
  rcases lt_or_gt_of_ne hω0 with hneg | hpos
  · have h := spread_pos hBT X hX P' hP' hR (-ω) (by linarith)
      (by rw [abs_of_neg hneg] at hω; linarith)
    have e : ∑ p ∈ P', distNearestInt (tt (-ω) p) ^ 2 =
        ∑ p ∈ P', distNearestInt (ω * Real.log p / (2 * Real.pi)) ^ 2 := by
      apply Finset.sum_congr rfl
      intro p _
      unfold tt
      rw [show -ω * Real.log p / (2 * Real.pi) = -(ω * Real.log p / (2 * Real.pi)) by ring,
        distNearestInt_neg]
    have e2 : (-ω) ^ 2 = ω ^ 2 := by ring
    rw [e, e2] at h
    exact h
  · exact spread_pos hBT X hX P' hP' hR ω hpos (by rwa [abs_of_pos hpos] at hω)

end CarmichaelShort

private theorem solution_local (hBT : CarmichaelShort.BrunTitchmarshIntervalStatement)
    (X : ℝ) (hX : 16 ≤ X) (P' : Finset ℕ)
    (hP' : ∀ p ∈ P', p.Prime ∧ X / 2 < p ∧ (p : ℝ) ≤ X)
    (hR : X / (P'.card * Real.log X) ≤ Real.sqrt X / 48) (ω : ℝ) (hω0 : ω ≠ 0) (hω : |ω| ≤ 40) :
    1 / (2 * (384 * Real.pi) ^ 2) * P'.card * ω ^ 2 / (X / (P'.card * Real.log X)) ^ 2 ≤
      ∑ p ∈ P', distNearestInt (ω * Real.log p / (2 * Real.pi)) ^ 2 :=
  CarmichaelShort.spread_lemma_of hBT X hX P' hP' hR ω hω0 hω


private theorem bt_le_of_mv (y z : ℝ) (hy : 0 < y) (hz : 1 < z) :
    ({p : ℕ | p.Prime ∧ y < p ∧ (p : ℝ) ≤ y + z}.ncard : ℝ) ≤ 2 * z / Real.log z := by
  have h := ABCarmichael.brun_titchmarsh_mv 1 1 y z le_rfl (by simpa using hz) isCoprime_one_left hy.le
  have hs : {p : ℕ | p.Prime ∧ y < p ∧ (p : ℝ) ≤ y + z ∧ (p : ℤ) ≡ 1 [ZMOD ((1 : ℕ) : ℤ)]} =
      {p : ℕ | p.Prime ∧ y < p ∧ (p : ℝ) ≤ y + z} := by
    ext p; simp [Int.modEq_one]
  rw [hs] at h
  simpa using h

theorem _root_.P2MRelease.sol_CarmichaelShort_spread_lemma (X : ℝ) (hX : 16 ≤ X) (P' : Finset ℕ)
    (hP' : ∀ p ∈ P', p.Prime ∧ X / 2 < p ∧ (p : ℝ) ≤ X)
    (hR : X / (P'.card * Real.log X) ≤ Real.sqrt X / 48) (ω : ℝ) (hω0 : ω ≠ 0) (hω : |ω| ≤ 40) :
    1 / (2 * (384 * Real.pi) ^ 2) * P'.card * ω ^ 2 / (X / (P'.card * Real.log X)) ^ 2 ≤
      ∑ p ∈ P', distNearestInt (ω * Real.log p / (2 * Real.pi)) ^ 2 := by
  exact CarmichaelShort.spread_lemma_of (fun y z hy hz => bt_le_of_mv y z hy hz)
    X hX P' hP' hR ω hω0 hω
