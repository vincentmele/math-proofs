/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `HigherCarmichael.p210s_asymptotics`, Prove2Me theorem ae315037-c0da-582d-9150-e576e0114cb8
  https://prove2.me/theorems/ae315037-c0da-582d-9150-e576e0114cb8
Submission a879ab52-75b2-440c-9155-02dc3c0cb1e1 by vincentmele,
  submitted 2026-12-24 17:08 UTC, accepted 2026-12-24 17:08 UTC.
Statement by vincentmele, published 2026-12-24 17:07 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-24 17:08 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_HigherCarmichael_p210s_asymptotics`;
  6 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
open Real Filter
open scoped Topology

namespace HigherCarmichael

private lemma p210s_const_mul_rpow_le (C a b : ℝ) (h : a < b) :
    ∀ᶠ y : ℝ in atTop, C * y ^ a ≤ y ^ b := by
  have h1 : ∀ᶠ y : ℝ in atTop, C ≤ y ^ (b - a) :=
    (tendsto_rpow_atTop (sub_pos.2 h)).eventually_ge_atTop C
  filter_upwards [h1, eventually_gt_atTop (0 : ℝ)] with y hy hy0
  have : y ^ b = y ^ (b - a) * y ^ a := by
    rw [← Real.rpow_add hy0]; ring_nf
  rw [this]
  exact mul_le_mul_of_nonneg_right hy (Real.rpow_nonneg hy0.le _)

private lemma p210s_log_small (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ y : ℝ in atTop, 1 ≤ y ∧ Real.log y ≤ y ^ ε := by
  have h := (isLittleO_log_rpow_atTop hε).bound one_pos
  filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with y hy hy1
  refine ⟨hy1, ?_⟩
  have h0 : 0 ≤ Real.log y := Real.log_nonneg hy1
  have h1 : 0 ≤ y ^ ε := Real.rpow_nonneg (by linarith) _
  rw [Real.norm_of_nonneg h0, Real.norm_of_nonneg h1] at hy
  linarith

private lemma p210s_asy_facts (u y t : ℝ) (hu : 0 < u) (hy1 : 1 ≤ y) (ht1 : 1 ≤ t)
    (hly : Real.log y ≤ t) :
    (y + 1) * (Real.log 3 + 4 * u * Real.log y) ≤ 2 * (2 + 4 * u) * (y * t) ∧
    (y + 1) * (Real.log 3 + 4 * u * Real.log y) + Real.log (2 * y ^ u) ≤ (5 + 9 * u) * (y * t) ∧
    4 * ((⌈u * Real.logb 2 y⌉₊ : ℝ) + 1) ≤ (8 * u + 8) * t := by
  have hy0 : 0 < y := by linarith
  have ht0 : 0 < t := by linarith
  have hl0 : 0 ≤ Real.log y := Real.log_nonneg hy1
  have hlog3 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 3 by norm_num); linarith
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num); linarith
  have hlog3' : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hlog2' : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog2h : 1 / 2 ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hW : (y + 1) * (Real.log 3 + 4 * u * Real.log y) ≤ 2 * (2 + 4 * u) * (y * t) := by
    have a1 : y + 1 ≤ 2 * y := by linarith
    have a2 : Real.log 3 + 4 * u * Real.log y ≤ (2 + 4 * u) * t := by nlinarith
    calc (y + 1) * (Real.log 3 + 4 * u * Real.log y) ≤ (2 * y) * ((2 + 4 * u) * t) :=
          mul_le_mul a1 a2 (by positivity) (by positivity)
      _ = 2 * (2 + 4 * u) * (y * t) := by ring
  have hlogx : Real.log (2 * y ^ u) ≤ (1 + u) * (y * t) := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hy0]
    have : y * t ≥ t := by nlinarith
    nlinarith
  refine ⟨hW, ?_, ?_⟩
  · have : 0 ≤ y * t := by positivity
    nlinarith
  · have hlb : 0 ≤ u * Real.logb 2 y := mul_nonneg hu.le (Real.logb_nonneg (by norm_num) hy1)
    have c := Nat.ceil_lt_add_one hlb
    have hb : Real.logb 2 y ≤ 2 * t := by
      rw [Real.logb, div_le_iff₀ (by linarith)]; nlinarith
    have : u * Real.logb 2 y ≤ u * (2 * t) := mul_le_mul_of_nonneg_left hb hu.le
    nlinarith

private lemma p210s_asy_A (u η ε y : ℝ) (hu : 0 < u) (hy1 : 1 ≤ y) (hε : 0 < ε)
    (hly : Real.log y ≤ y ^ ε) :
    (2 * y ^ u) ^ (1 / 2 + η) * ((y + 1) * (Real.log 3 + 4 * u * Real.log y) + Real.log (2 * y ^ u))
        * (4 * ((⌈u * Real.logb 2 y⌉₊ : ℝ) + 1)) ≤
      (2 ^ (1 / 2 + η) * ((5 + 9 * u) * (8 * u + 8))) * y ^ (u * (1 / 2 + η) + 1 + 2 * ε) := by
  have hy0 : 0 < y := by linarith
  have ht1 : 1 ≤ y ^ ε := Real.one_le_rpow hy1 hε.le
  obtain ⟨-, hW', hK⟩ := p210s_asy_facts u y (y ^ ε) hu hy1 ht1 hly
  set t : ℝ := y ^ ε with ht
  have hK0 : 0 ≤ 4 * ((⌈u * Real.logb 2 y⌉₊ : ℝ) + 1) := by positivity
  have hA1 : (2 * y ^ u) ^ (1 / 2 + η) = 2 ^ (1 / 2 + η) * y ^ (u * (1 / 2 + η)) := by
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hy0.le]
  have htt : t * t = y ^ (2 * ε) := by
    rw [ht, ← Real.rpow_add hy0]; ring_nf
  calc (2 * y ^ u) ^ (1 / 2 + η) * ((y + 1) * (Real.log 3 + 4 * u * Real.log y) + Real.log (2 * y ^ u))
          * (4 * ((⌈u * Real.logb 2 y⌉₊ : ℝ) + 1))
        ≤ (2 ^ (1 / 2 + η) * y ^ (u * (1 / 2 + η))) * ((5 + 9 * u) * (y * t)) * ((8 * u + 8) * t) := by
          rw [hA1]
          refine mul_le_mul (mul_le_mul_of_nonneg_left hW' (by positivity)) hK hK0 (by positivity)
      _ = _ := by
          have : y ^ (u * (1 / 2 + η) + 1 + 2 * ε)
              = y ^ (u * (1 / 2 + η)) * y ^ (1:ℝ) * (t * t) := by
            rw [htt, Real.rpow_add hy0, Real.rpow_add hy0]
          rw [this, Real.rpow_one]; ring

private lemma p210s_asy_B (u η ε y : ℝ) (hu : 0 < u) (hy1 : 1 ≤ y) (hε : 0 < ε)
    (hly : Real.log y ≤ y ^ ε) :
    (2 * y ^ u) ^ (2 + η) * ((y + 1) * (Real.log 3 + 4 * u * Real.log y))
        * (4 * ((⌈u * Real.logb 2 y⌉₊ : ℝ) + 1)) ^ 3 ≤
      (2 ^ (2 + η) * (2 * (2 + 4 * u) * (8 * u + 8) ^ 3)) * y ^ (u * (2 + η) + 1 + 4 * ε) := by
  have hy0 : 0 < y := by linarith
  have ht1 : 1 ≤ y ^ ε := Real.one_le_rpow hy1 hε.le
  obtain ⟨hW, -, hK⟩ := p210s_asy_facts u y (y ^ ε) hu hy1 ht1 hly
  set t : ℝ := y ^ ε with ht
  have hK0 : 0 ≤ 4 * ((⌈u * Real.logb 2 y⌉₊ : ℝ) + 1) := by positivity
  have hB1 : (2 * y ^ u) ^ (2 + η) = 2 ^ (2 + η) * y ^ (u * (2 + η)) := by
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hy0.le]
  have ht4 : t ^ 4 = y ^ (4 * ε) := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hy0.le]; norm_num; ring_nf
  have hKc : (4 * ((⌈u * Real.logb 2 y⌉₊ : ℝ) + 1)) ^ 3 ≤ ((8 * u + 8) * t) ^ 3 :=
    pow_le_pow_left₀ hK0 hK 3
  calc (2 * y ^ u) ^ (2 + η) * ((y + 1) * (Real.log 3 + 4 * u * Real.log y))
          * (4 * ((⌈u * Real.logb 2 y⌉₊ : ℝ) + 1)) ^ 3
        ≤ (2 ^ (2 + η) * y ^ (u * (2 + η))) * (2 * (2 + 4 * u) * (y * t)) * ((8 * u + 8) * t) ^ 3 := by
          rw [hB1]
          refine mul_le_mul (mul_le_mul_of_nonneg_left hW (by positivity)) hKc (by positivity) (by positivity)
      _ = _ := by
          have : y ^ (u * (2 + η) + 1 + 4 * ε)
              = y ^ (u * (2 + η)) * y ^ (1:ℝ) * (t * t ^ 3) := by
            have : t * t ^ 3 = y ^ (4 * ε) := by rw [← ht4]; ring
            rw [this, Real.rpow_add hy0, Real.rpow_add hy0]
          rw [this, Real.rpow_one]; ring

private theorem p210s_asymptotics_main (u v : ℝ) (hv : 1 < v) (hvu : v < u) (h1 : 1 / 2 < v / u - 1 / v)
    (h2 : 2 < 3 * v / u - 1 / v) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ y : ℝ in atTop,
      (2 * y ^ u) ^ (1 / 2 + η) * ((y + 1) * (Real.log 3 + 4 * u * Real.log y) + Real.log (2 * y ^ u))
        * (4 * ((⌈u * Real.logb 2 y⌉₊ : ℝ) + 1)) ≤ y ^ v ∧
      (2 * y ^ u) ^ (2 + η) * ((y + 1) * (Real.log 3 + 4 * u * Real.log y))
        * (4 * ((⌈u * Real.logb 2 y⌉₊ : ℝ) + 1)) ^ 3 ≤ y ^ (3 * v) := by
  have hu : 0 < u := by linarith
  have hv0 : 0 < v := by linarith
  have hr : 1 < u / v := by rw [lt_div_iff₀ hv0]; linarith
  have e1 : u / 2 + 1 < v := by
    have h := mul_lt_mul_of_pos_left h1 hu
    have : u * (v / u - 1 / v) = v - u / v := by field_simp
    rw [this] at h; linarith
  have e2 : 2 * u + 1 < 3 * v := by
    have h := mul_lt_mul_of_pos_left h2 hu
    have : u * (3 * v / u - 1 / v) = 3 * v - u / v := by field_simp
    rw [this] at h; linarith
  set ε₀ : ℝ := min (v - u / 2 - 1) (3 * v - 2 * u - 1) with hε₀
  have hε₀pos : 0 < ε₀ := lt_min (by linarith) (by linarith)
  have hε₀1 : ε₀ ≤ v - u / 2 - 1 := min_le_left _ _
  have hε₀2 : ε₀ ≤ 3 * v - 2 * u - 1 := min_le_right _ _
  refine ⟨ε₀ / (4 * u), by positivity, ?_⟩
  set ε : ℝ := ε₀ / 16 with hε
  have hεpos : 0 < ε := by positivity
  set η : ℝ := ε₀ / (4 * u) with hη
  have hηu : u * η = ε₀ / 4 := by rw [hη]; field_simp
  set CA : ℝ := 2 ^ (1 / 2 + η) * ((5 + 9 * u) * (8 * u + 8)) with hCA
  set CB : ℝ := 2 ^ (2 + η) * (2 * (2 + 4 * u) * (8 * u + 8) ^ 3) with hCB
  have hA := p210s_const_mul_rpow_le CA (u * (1 / 2 + η) + 1 + 2 * ε) v (by
    have : u * (1 / 2 + η) = u / 2 + ε₀ / 4 := by rw [mul_add, hηu]; ring
    rw [this]; rw [hε]; linarith)
  have hB := p210s_const_mul_rpow_le CB (u * (2 + η) + 1 + 4 * ε) (3 * v) (by
    have : u * (2 + η) = 2 * u + ε₀ / 4 := by rw [mul_add, hηu]; ring
    rw [this]; rw [hε]; linarith)
  filter_upwards [hA, hB, p210s_log_small ε hεpos] with y hyA hyB hyl
  obtain ⟨hy1, hly⟩ := hyl
  exact ⟨(p210s_asy_A u η ε y hu hy1 hεpos hly).trans hyA, (p210s_asy_B u η ε y hu hy1 hεpos hly).trans hyB⟩

end HigherCarmichael

theorem _root_.P2MRelease.sol_HigherCarmichael_p210s_asymptotics (u v : ℝ) (hv : 1 < v) (hvu : v < u) (h1 : 1 / 2 < v / u - 1 / v)
    (h2 : 2 < 3 * v / u - 1 / v) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ y : ℝ in atTop,
      (2 * y ^ u) ^ (1 / 2 + η) * ((y + 1) * (Real.log 3 + 4 * u * Real.log y) + Real.log (2 * y ^ u))
        * (4 * ((⌈u * Real.logb 2 y⌉₊ : ℝ) + 1)) ≤ y ^ v ∧
      (2 * y ^ u) ^ (2 + η) * ((y + 1) * (Real.log 3 + 4 * u * Real.log y))
        * (4 * ((⌈u * Real.logb 2 y⌉₊ : ℝ) + 1)) ^ 3 ≤ y ^ (3 * v) :=
  HigherCarmichael.p210s_asymptotics_main u v hv hvu h1 h2
