/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichael.p186ct_bt`, Prove2Me theorem 6b7d84b1-8dc3-5c64-9ae7-fac9288ea1ac
  https://prove2.me/theorems/6b7d84b1-8dc3-5c64-9ae7-fac9288ea1ac
Submission 3b6a470f-f3e0-448a-9a7f-426e2d15e5b0 by vincentmele,
  submitted 2026-12-23 07:13 UTC, accepted 2026-12-23 07:14 UTC.
Statement by vincentmele, published 2026-12-23 07:07 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 07:14 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichael_p186ct_bt`;
  2 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Theorems.Thm_ABCarmichael_p186ct_sieve
open Real Filter
open scoped Topology

namespace ABCarmichael

private lemma p186ct_bt_eventually (η ε : ℝ) (hη : 0 < η) (hε : 0 < ε) :
    ∃ K0 : ℝ, ∀ u : ℝ, K0 ≤ u → (1 < u ∧ 1 ≤ Real.log u ∧ Real.log u ^ (4 : ℝ) ≤ (ε / 72) * u ^ η) := by
  have h1 : ∀ᶠ u : ℝ in atTop, 1 < u := eventually_gt_atTop 1
  have h2 : ∀ᶠ u : ℝ in atTop, 1 ≤ Real.log u := Real.tendsto_log_atTop.eventually_ge_atTop 1
  have h3 : ∀ᶠ u : ℝ in atTop, Real.log u ^ (4 : ℝ) ≤ (ε / 72) * u ^ η := by
    have := (isLittleO_log_rpow_rpow_atTop (4 : ℝ) hη).def (by positivity : 0 < ε / 72)
    filter_upwards [this, eventually_gt_atTop 1, h2] with u hu hu1 hu2
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hu
    exact hu
  obtain ⟨K0, hK0⟩ := eventually_atTop.mp (h1.and (h2.and h3))
  exact ⟨K0, fun u hu => ⟨(hK0 u hu).1, (hK0 u hu).2.1, (hK0 u hu).2.2⟩⟩

private theorem p186ct_bt_aux (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, ∀ (q : ℕ) (j : ℤ) (t z : ℝ), 1 ≤ q → IsCoprime j (q : ℤ) → 0 ≤ t → K * q ≤ z →
      ({p : ℕ | p.Prime ∧ t < p ∧ (p : ℝ) ≤ t + z ∧ (p : ℤ) ≡ j [ZMOD q]}.ncard : ℝ) ≤
        (2 + ε) * z / ((Nat.totient q : ℝ) * Real.log (z / q)) := by
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = min (1 / 2) (ε / 12) := ⟨_, rfl⟩
  have hηpos : 0 < η := by rw [hη]; exact lt_min (by norm_num) (by positivity)
  have hη1 : η ≤ 1 / 2 := by rw [hη]; exact min_le_left _ _
  have hη2 : η ≤ ε / 12 := by rw [hη]; exact min_le_right _ _
  obtain ⟨K0, hK0⟩ := p186ct_bt_eventually η ε hηpos hε
  refine ⟨max K0 1, fun q j t z hq _ ht hKz => ?_⟩
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hu : max K0 1 ≤ z / q := by rw [le_div_iff₀ hqpos]; exact hKz
  obtain ⟨hu1, hL1, hL4⟩ := hK0 (z / q) ((le_max_left _ _).trans hu)
  obtain ⟨u, hu_def⟩ : ∃ u : ℝ, u = z / (q : ℝ) := ⟨_, rfl⟩
  rw [← hu_def] at hu1 hL1 hL4 ⊢
  have hupos : 0 < u := by linarith
  have hzpos : 0 < z := by
    rw [hu_def, lt_div_iff₀ hqpos] at hupos; linarith
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log u := ⟨_, rfl⟩
  rw [← hL] at hL1 hL4 ⊢
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = u ^ (1 - η) := ⟨_, rfl⟩
  have hy1 : 1 < y := by rw [hy]; exact Real.one_lt_rpow hu1 (by linarith)
  have hlogy : Real.log y = (1 - η) * L := by rw [hy, Real.log_rpow hupos, hL]
  have hsv := p186ct_sieve q j t z y hq ht hzpos.le hy1
  have hphipos : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.mpr hq
  have hphile : (Nat.totient q : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
  have hLpos : 0 < L := by linarith
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = z / ((Nat.totient q : ℝ) * L) := ⟨_, rfl⟩
  have hWpos : 0 < W := by rw [hW]; positivity
  -- term A
  have hA : 2 * z / ((Nat.totient q : ℝ) * Real.log y) ≤ (2 + ε / 3) * W := by
    rw [hlogy, hW]
    have h1η : 0 < 1 - η := by linarith
    have : 2 * z / ((Nat.totient q : ℝ) * ((1 - η) * L)) =
        (2 / (1 - η)) * (z / ((Nat.totient q : ℝ) * L)) := by
      field_simp
    rw [this]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [div_le_iff₀ h1η]
    nlinarith [mul_le_mul_of_nonneg_left hη1 hε.le]
  -- term B
  have huW : u / L ≤ W := by
    rw [hW, hu_def]
    have : z / (q : ℝ) ≤ z / (Nat.totient q : ℝ) := div_le_div_of_nonneg_left hzpos.le hphipos hphile
    calc z / (q : ℝ) / L ≤ z / (Nat.totient q : ℝ) / L := div_le_div_of_nonneg_right this hLpos.le
      _ = _ := by rw [div_div]
  have hlogy_nonneg : 0 ≤ Real.log y := Real.log_nonneg hy1.le
  have hlogy_le : Real.log y ≤ L := by rw [hlogy]; nlinarith
  have hsqrt : Real.sqrt y ≤ y := by
    have h1 : 1 ≤ Real.sqrt y := by rw [Real.one_le_sqrt]; exact hy1.le
    nlinarith [Real.mul_self_sqrt (by linarith : (0 : ℝ) ≤ y)]
  have hcube : (1 + Real.log y) ^ 3 ≤ 8 * L ^ 3 := by
    have : 1 + Real.log y ≤ 2 * L := by linarith
    calc (1 + Real.log y) ^ 3 ≤ (2 * L) ^ 3 := pow_le_pow_left₀ (by linarith) this 3
      _ = 8 * L ^ 3 := by ring
  have hyu : y * u ^ η = u := by
    rw [hy, ← Real.rpow_add hupos]; simp
  have hL4' : L ^ 4 ≤ (ε / 72) * u ^ η := by
    have : L ^ (4 : ℝ) = L ^ 4 := by norm_cast
    rw [← this]; exact hL4
  have hypos : 0 < y := by linarith
  have hyL : y * L ^ 4 ≤ (ε / 72) * u := by
    calc y * L ^ 4 ≤ y * ((ε / 72) * u ^ η) := mul_le_mul_of_nonneg_left hL4' hypos.le
      _ = (ε / 72) * (y * u ^ η) := by ring
      _ = _ := by rw [hyu]
  have hB : 2 * y * (1 + Real.log y) ^ 3 + Real.sqrt y ≤ (ε / 3) * W := by
    have h8 : 1 ≤ L ^ 3 := one_le_pow₀ hL1
    have ha : 2 * y * (1 + Real.log y) ^ 3 ≤ 2 * y * (8 * L ^ 3) :=
      mul_le_mul_of_nonneg_left hcube (by linarith)
    have hb : y ≤ y * L ^ 3 := by nlinarith
    have h1 : 2 * y * (1 + Real.log y) ^ 3 + Real.sqrt y ≤ 24 * y * L ^ 3 := by nlinarith
    have h2 : 24 * y * L ^ 3 ≤ (ε / 3) * (u / L) := by
      rw [mul_div_assoc', le_div_iff₀ hLpos]
      have : 24 * y * L ^ 3 * L = 24 * (y * L ^ 4) := by ring
      rw [this]
      linarith
    calc _ ≤ 24 * y * L ^ 3 := h1
      _ ≤ (ε / 3) * (u / L) := h2
      _ ≤ (ε / 3) * W := mul_le_mul_of_nonneg_left huW (by positivity)
  have hfin : (2 + ε / 3) * W + (ε / 3) * W ≤ (2 + ε) * W := by
    linarith [mul_pos hε hWpos]
  have hWeq : (2 + ε) * W = (2 + ε) * z / ((Nat.totient q : ℝ) * L) := by rw [hW]; ring
  rw [← hWeq]
  linarith

end ABCarmichael

open ABCarmichael

theorem _root_.P2MRelease.sol_ABCarmichael_p186ct_bt (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, ∀ (q : ℕ) (j : ℤ) (t z : ℝ), 1 ≤ q → IsCoprime j (q : ℤ) → 0 ≤ t → K * q ≤ z →
      ({p : ℕ | p.Prime ∧ t < p ∧ (p : ℝ) ≤ t + z ∧ (p : ℤ) ≡ j [ZMOD q]}.ncard : ℝ) ≤
        (2 + ε) * z / ((Nat.totient q : ℝ) * Real.log (z / q)) :=
  p186ct_bt_aux ε hε
