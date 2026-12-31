/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246b_transfer`, Prove2Me theorem e6ef4c1f-f98c-5bf2-8cc7-b514f187752b
  https://prove2.me/theorems/e6ef4c1f-f98c-5bf2-8cc7-b514f187752b
Submission 4932ba75-0ff6-4425-86ad-f1670d5c3fa6 by vincentmele,
  submitted 2026-12-28 01:10 UTC, accepted 2026-12-28 01:11 UTC.
Statement by vincentmele, published 2026-12-28 01:06 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-28 01:11 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246b_transfer`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246b_transfer (P : ℕ) (hP : 0 < P) (S T : ℝ → Set ℕ)
    (hS : ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ y : ℝ, x₀ ≤ y →
      y ^ ((1 : ℝ) / 108 - ε) < ((S y).ncard : ℝ))
    (hSb : ∀ y : ℝ, ∀ N ∈ S y, (N : ℝ) ≤ y)
    (hTb : ∀ x : ℝ, ∀ n ∈ T x, (n : ℝ) ≤ x)
    (hmap : ∀ y : ℝ, ∀ N ∈ S y, N ≠ 1 → P * N ∈ T (P * y)) (ε : ℝ) (hε : 0 < ε) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → x ^ ((1 : ℝ) / 108 - ε) < ((T x).ncard : ℝ) := by
  set ε' : ℝ := min ε (1 / 216) with hε'
  have hε'pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'le : ε' ≤ 1 / 216 := min_le_right _ _
  have hε'le' : ε' ≤ ε := min_le_left _ _
  obtain ⟨x₁, hx₁⟩ := hS (ε' / 2) (by positivity)
  have hPR : (1 : ℝ) ≤ P := by exact_mod_cast hP
  refine ⟨max (max (P * x₁) ((2 * P : ℝ) ^ (2 / ε'))) 1, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  have hxP : P * x₁ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxbig : (2 * P : ℝ) ^ (2 / ε') ≤ x :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hP0 : (0 : ℝ) < P := by linarith
  set y : ℝ := x / P with hy
  have hyx : (P : ℝ) * y = x := by rw [hy]; field_simp
  have hy1 : x₁ ≤ y := by
    rw [hy, le_div_iff₀ hP0]; linarith
  -- finiteness
  have hSfin : (S y).Finite :=
    (Set.finite_Iic ⌊y⌋₊).subset fun N hN => Nat.le_floor (hSb y N hN)
  have hTfin : (T x).Finite :=
    (Set.finite_Iic ⌊x⌋₊).subset fun n hn => Nat.le_floor (hTb x n hn)
  -- the counting step
  have hinj : Function.Injective (fun N : ℕ => P * N) := fun N N' h =>
    Nat.eq_of_mul_eq_mul_left hP h
  have hsub : (fun N : ℕ => P * N) '' (S y \ {1}) ⊆ T x := by
    rintro _ ⟨N, ⟨hN, hN1⟩, rfl⟩
    have := hmap y N hN hN1
    rwa [hyx] at this
  have h1 : ((fun N : ℕ => P * N) '' (S y \ {1})).ncard ≤ (T x).ncard :=
    Set.ncard_le_ncard hsub hTfin
  rw [Set.ncard_image_of_injective _ hinj] at h1
  have h2 : (S y).ncard ≤ (S y \ {1}).ncard + 1 := by
    have h3 : S y ⊆ insert 1 (S y \ {1}) := by
      intro N hN
      by_cases h : N = 1
      · exact Or.inl h
      · exact Or.inr ⟨hN, h⟩
    calc (S y).ncard ≤ (insert 1 (S y \ {1})).ncard :=
          Set.ncard_le_ncard h3 ((hSfin.diff).insert 1)
      _ ≤ (S y \ {1}).ncard + 1 := Set.ncard_insert_le _ _
  have h4 : ((S y).ncard : ℝ) ≤ ((T x).ncard : ℝ) + 1 := by
    exact_mod_cast le_trans h2 (Nat.add_le_add_right h1 1)
  -- the real-analytic step
  have hs := hx₁ y hy1
  set s : ℝ := 1 / 108 - ε' / 2 with hs_def
  set t : ℝ := 1 / 108 - ε' with ht_def
  have ht0 : 0 ≤ t := by rw [ht_def]; linarith
  have hs1 : s ≤ 1 := by rw [hs_def]; linarith
  have hst : s = t + ε' / 2 := by rw [hs_def, ht_def]; ring
  have hxt1 : 1 ≤ x ^ t := Real.one_le_rpow hx1 ht0
  have hxe : 2 * (P : ℝ) ≤ x ^ (ε' / 2) := by
    calc 2 * (P : ℝ) = ((2 * P : ℝ) ^ (2 / ε')) ^ (ε' / 2) := by
          rw [← Real.rpow_mul (by positivity)]
          have : 2 / ε' * (ε' / 2) = 1 := by field_simp
          rw [this, Real.rpow_one]
      _ ≤ x ^ (ε' / 2) := Real.rpow_le_rpow (by positivity) hxbig (by positivity)
  have hPs : (P : ℝ) ^ s ≤ P := by
    calc (P : ℝ) ^ s ≤ (P : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hPR hs1
      _ = P := Real.rpow_one _
  have hys : y ^ s = x ^ s / (P : ℝ) ^ s := by
    rw [hy]; exact Real.div_rpow (by linarith) hP0.le _
  have hxs : x ^ s = x ^ t * x ^ (ε' / 2) := by
    rw [hst, Real.rpow_add (by linarith)]
  have hPspos : 0 < (P : ℝ) ^ s := Real.rpow_pos_of_pos hP0 _
  have hmain : x ^ t + 1 ≤ y ^ s := by
    rw [hys, le_div_iff₀ hPspos, hxs]
    have : 2 * (P : ℝ) * x ^ t ≤ x ^ (ε' / 2) * x ^ t := by
      exact mul_le_mul_of_nonneg_right hxe (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hPs (by linarith : (0 : ℝ) ≤ x ^ t + 1)]
  have hmono : x ^ ((1 : ℝ) / 108 - ε) ≤ x ^ t :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by rw [ht_def]; linarith)
  have : y ^ s < ((S y).ncard : ℝ) := hs
  linarith
