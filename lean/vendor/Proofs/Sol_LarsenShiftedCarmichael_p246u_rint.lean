/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246u_rint`, Prove2Me theorem 9ffb913f-4151-5e85-bc92-797ae9563545
  https://prove2.me/theorems/9ffb913f-4151-5e85-bc92-797ae9563545
Submission f64953b2-479f-4d15-bdd1-d26335c0e527 by vincentmele,
  submitted 2026-12-30 02:23 UTC, accepted 2026-12-30 02:26 UTC.
Statement by vincentmele, published 2026-12-30 02:12 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 02:26 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246u_rint`;
  2 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_MertensTheorems_mertens_second

/-!
# The primes in `[R₁, R₂]` with `log x/(log log x)³ ≤ R₁`, `R₂ ≤ log x (log log x)³`

`1/(r − 1) ≤ 2/r`, and by Mertens' second theorem `Σ_{a < r ≤ b} 1/r ≤ log(log b / log a) + 2C/log a` with
`log b ≤ u + 3 log u`, `log a ≥ u − 3 log u − log 2` (`u = log log x`), which tends to `0`.
-/

namespace P246uRint

open Finset

private lemma split (a b : ℕ) (hab : a ≤ b) :
    ∑ p ∈ (Finset.range (b + 1)).filter Nat.Prime, (1 : ℝ) / p =
      ∑ p ∈ (Finset.range (a + 1)).filter Nat.Prime, (1 : ℝ) / p +
        ∑ p ∈ (Finset.range (b + 1)).filter (fun p => p.Prime ∧ a < p), (1 : ℝ) / p := by
  rw [← Finset.sum_filter_add_sum_filter_not ((Finset.range (b + 1)).filter Nat.Prime) (fun p => p ≤ a)]
  congr 1
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    ext p; simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨by omega, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨by omega, h2⟩, by omega⟩
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    ext p; simp only [Finset.mem_filter, Finset.mem_range, not_le]; tauto

private lemma log_small (u : ℝ) (hu : 1 ≤ u) : Real.log u ≤ 2 * Real.sqrt u := by
  have h := Real.log_le_rpow_div (show (0 : ℝ) ≤ u by linarith) (show (0 : ℝ) < 1 / 2 by norm_num)
  rw [← Real.sqrt_eq_rpow] at h
  linarith

end P246uRint

open P246uRint in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246u_rint (η : ℝ) (hη : 0 < η) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ R₁ R₂ : ℝ,
      Real.log x / Real.log (Real.log x) ^ 3 ≤ R₁ → R₂ ≤ Real.log x * Real.log (Real.log x) ^ 3 →
      ∑ r ∈ (Finset.Icc 1 ⌊R₂⌋₊).filter (fun r : ℕ => r.Prime ∧ R₁ ≤ (r : ℝ)), (1 : ℝ) / ((r : ℝ) - 1) ≤ η := by
  obtain ⟨M, C, hC, hmert⟩ := MertensTheorems.mertens_second
  -- the threshold for `u = log log x`
  set U : ℝ := 400 + (200 / η) ^ 2 + 100 * C / η with hU
  have hUpos : 0 < U := by positivity
  refine ⟨Real.exp (Real.exp U), fun x hx R₁ R₂ hR₁ hR₂ => ?_⟩
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hL : Real.exp U ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos _) hx; rwa [Real.log_exp] at this
  set L := Real.log x with hLdef
  have hLpos : 0 < L := lt_of_lt_of_le (Real.exp_pos _) hL
  have hu : U ≤ Real.log L := by
    have := Real.log_le_log (Real.exp_pos _) hL; rwa [Real.log_exp] at this
  set u := Real.log L with hudef
  have hu400 : 400 ≤ u := by
    have : 0 ≤ (200 / η) ^ 2 + 100 * C / η := by positivity
    linarith
  have hu1 : 1 ≤ u := by linarith
  have hsq : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt (by linarith)
  have hsq0 : 0 ≤ Real.sqrt u := Real.sqrt_nonneg u
  have hsq20 : 20 ≤ Real.sqrt u := by
    rw [show (20 : ℝ) = Real.sqrt 400 by rw [show (400 : ℝ) = 20 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hu400
  have hlogu := log_small u hu1
  have hLexp : L = Real.exp u := (Real.exp_log hLpos).symm
  have hupos : 0 < u := by linarith
  have hu3 : 0 < u ^ 3 := by positivity
  -- the sum is bounded by `2 Σ_{a < r ≤ b} 1/r`
  set b := ⌊R₂⌋₊ with hb
  set a := ⌊R₁⌋₊ - 1 with ha
  -- `R₁` is large
  have hR₁big : L / u ^ 3 ≤ R₁ := hR₁
  have hlogLu : Real.log (L / u ^ 3) = u - 3 * Real.log u := by
    rw [Real.log_div hLpos.ne' hu3.ne', Real.log_pow]; push_cast; ring
  have hLu3 : 4 ≤ L / u ^ 3 := by
    have h1 : Real.log 4 ≤ Real.log (L / u ^ 3) := by
      rw [hlogLu]
      have : Real.log 4 < 2 := by
        have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)
        have h2 : Real.log 4 = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
        have := Real.log_two_lt_d9
        linarith
      nlinarith
    exact (Real.log_le_log_iff (by norm_num) (by positivity)).1 h1
  have hR₁4 : 4 ≤ R₁ := le_trans hLu3 hR₁big
  have ha_ge : R₁ / 2 ≤ (a : ℝ) := by
    have h1 := Nat.lt_floor_add_one R₁
    have h2 : 1 ≤ ⌊R₁⌋₊ := Nat.le_floor (by norm_num; linarith)
    rw [ha, Nat.cast_sub h2]
    push_cast
    linarith
  have ha2 : 2 ≤ a := by
    have : (2 : ℝ) ≤ a := by linarith
    exact_mod_cast this
  have hapos : (0 : ℝ) < a := by linarith
  -- the set is contained in the primes in `(a, b]`
  have hsub : ∀ r ∈ (Finset.Icc 1 b).filter (fun r : ℕ => r.Prime ∧ R₁ ≤ (r : ℝ)),
      r ∈ (Finset.range (b + 1)).filter (fun p => p.Prime ∧ a < p) := by
    intro r hr
    rw [Finset.mem_filter, Finset.mem_Icc] at hr
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, hr.2.1, ?_⟩
    have h1 : (⌊R₁⌋₊ : ℝ) ≤ r := le_trans (Nat.floor_le (by linarith)) hr.2.2
    have h2 : ⌊R₁⌋₊ ≤ r := by exact_mod_cast h1
    have h3 : 1 ≤ ⌊R₁⌋₊ := Nat.le_floor (by norm_num; linarith)
    omega
  have hterm : ∀ r ∈ (Finset.Icc 1 b).filter (fun r : ℕ => r.Prime ∧ R₁ ≤ (r : ℝ)),
      (1 : ℝ) / ((r : ℝ) - 1) ≤ 2 * ((1 : ℝ) / r) := by
    intro r hr
    have h2 : (2 : ℝ) ≤ r := by exact_mod_cast (Finset.mem_filter.1 hr).2.1.two_le
    rw [div_le_iff₀ (by linarith)]
    field_simp
    linarith
  have hsum1 : ∑ r ∈ (Finset.Icc 1 b).filter (fun r : ℕ => r.Prime ∧ R₁ ≤ (r : ℝ)),
      (1 : ℝ) / ((r : ℝ) - 1) ≤
      2 * ∑ p ∈ (Finset.range (b + 1)).filter (fun p => p.Prime ∧ a < p), (1 : ℝ) / p := by
    rw [Finset.mul_sum]
    calc _ ≤ ∑ r ∈ (Finset.Icc 1 b).filter (fun r : ℕ => r.Prime ∧ R₁ ≤ (r : ℝ)), 2 * ((1 : ℝ) / r) :=
          Finset.sum_le_sum hterm
      _ ≤ _ := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro r hr; exact hsub r hr
          · intro p _ _; positivity
  by_cases hab : b ≤ a
  · -- empty range
    have hempty : (Finset.range (b + 1)).filter (fun p => p.Prime ∧ a < p) = ∅ := by
      ext p; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]; omega
    rw [hempty, Finset.sum_empty, mul_zero] at hsum1
    linarith
  push Not at hab
  have hb2 : 2 ≤ b := by omega
  have hspl := split a b hab.le
  have hmb := (abs_le.1 (hmert b hb2)).2
  have hma := (abs_le.1 (hmert a ha2)).1
  -- logarithms of `a` and `b`
  have hbpos : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hlogb : Real.log b ≤ u + 3 * Real.log u := by
    have h1 : (b : ℝ) ≤ R₂ := Nat.floor_le (by linarith [show (0:ℝ) < b from hbpos, Nat.floor_le (show (0:ℝ) ≤ R₂ by
      by_contra h; push Not at h; have : b = 0 := Nat.floor_of_nonpos h.le; omega)])
    have h2 : (b : ℝ) ≤ L * u ^ 3 := le_trans h1 hR₂
    have h3 := Real.log_le_log hbpos h2
    rw [Real.log_mul hLpos.ne' hu3.ne', Real.log_pow] at h3
    push_cast at h3
    linarith
  have hloga : u - 3 * Real.log u - Real.log 2 ≤ Real.log a := by
    have h1 : L / u ^ 3 / 2 ≤ (a : ℝ) := le_trans (by linarith) ha_ge
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_div (by positivity) (by norm_num), hlogLu] at h2
    linarith
  have hl2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hloga_big : u / 2 ≤ Real.log a := by nlinarith
  have hloga_pos : 0 < Real.log a := by linarith
  have hlogb_pos : 0 < Real.log b := by
    have := Real.log_le_log hapos (show (a : ℝ) ≤ b by exact_mod_cast hab.le); linarith
  -- `log(log b / log a) ≤ log b / log a − 1 ≤ (6 log u + 1)/(u/2)`
  have hll : Real.log (Real.log b) - Real.log (Real.log a) ≤ η / 4 := by
    rw [← Real.log_div hlogb_pos.ne' hloga_pos.ne']
    have h1 := Real.log_le_sub_one_of_pos (show 0 < Real.log b / Real.log a by positivity)
    have h2 : Real.log b / Real.log a - 1 ≤ (6 * Real.log u + 1) / (u / 2) := by
      rw [div_sub_one hloga_pos.ne']
      calc (Real.log b - Real.log a) / Real.log a ≤ (6 * Real.log u + 1) / Real.log a := by
            apply div_le_div_of_nonneg_right _ hloga_pos.le; linarith
        _ ≤ (6 * Real.log u + 1) / (u / 2) := by
            apply div_le_div_of_nonneg_left _ (by positivity) hloga_big
            have : 0 ≤ Real.log u := Real.log_nonneg hu1
            linarith
    have h3 : (6 * Real.log u + 1) / (u / 2) ≤ η / 4 := by
      rw [div_le_iff₀ (by positivity)]
      have hη2 : 200 / η ≤ Real.sqrt u := by
        have : (200 / η) ^ 2 ≤ u := by
          have : 0 ≤ 100 * C / η := by positivity
          linarith
        calc 200 / η = Real.sqrt ((200 / η) ^ 2) := (Real.sqrt_sq (by positivity)).symm
          _ ≤ Real.sqrt u := Real.sqrt_le_sqrt this
      have h4 : 200 ≤ η * Real.sqrt u := by
        rw [div_le_iff₀ hη] at hη2; linarith
      have h7 : 200 * Real.sqrt u ≤ η * u := by
        calc 200 * Real.sqrt u ≤ (η * Real.sqrt u) * Real.sqrt u := mul_le_mul_of_nonneg_right h4 hsq0
          _ = η * (Real.sqrt u * Real.sqrt u) := by ring
          _ = η * u := by rw [hsq]
      linarith only [h7, hlogu, hsq20]
    exact le_trans h1 (h2.trans h3)
  have herr : C / Real.log b + C / Real.log a ≤ η / 4 := by
    have h1 : C / Real.log a ≤ η / 8 := by
      rw [div_le_iff₀ hloga_pos]
      have : 100 * C / η ≤ u := by
        have : 0 ≤ (200 / η) ^ 2 := by positivity
        linarith
      rw [div_le_iff₀ hη] at this
      have h5 : η * (u / 2) ≤ η * Real.log a := mul_le_mul_of_nonneg_left hloga_big hη.le
      linarith only [h5, this, hC]
    have h2 : C / Real.log b ≤ C / Real.log a := by
      apply div_le_div_of_nonneg_left hC hloga_pos
      exact Real.log_le_log hapos (by exact_mod_cast hab.le)
    linarith only [h1, h2]
  have hfin : ∑ p ∈ (Finset.range (b + 1)).filter (fun p => p.Prime ∧ a < p), (1 : ℝ) / p ≤ η / 2 := by
    linarith only [hspl, hmb, hma, hll, herr]
  linarith only [hsum1, hfin]
