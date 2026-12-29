/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichaelOmega.p217d_carmichael_family`, Prove2Me theorem 46bb409f-ec0c-53bc-8e82-a566834b8f8c
  https://prove2.me/theorems/46bb409f-ec0c-53bc-8e82-a566834b8f8c
Submission 8d119677-a2c1-4e41-84e2-48efc972544b by vincentmele,
  submitted 2026-12-25 04:40 UTC, accepted 2026-12-25 04:47 UTC.
Statement by vincentmele, published 2026-12-25 04:37 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-25 04:47 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichaelOmega_p217d_carmichael_family`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Theorems.Thm_ABCarmichaelOmega_scale_count_wide
import Theorems.Thm_ABCarmichael_supply_corollary
open ABCarmichael

namespace ABCarmichaelOmega

private lemma p217d_range_aux (η : ℝ) (hη : 0 < η) (hη2 : η ≤ 1 / 2) :
    ∀ᶠ k : ℕ in Filter.atTop, ((k : ℝ) ^ (1 / (1 - η))) ^ ((9 : ℝ) / 20) *
      Real.log ((k : ℝ) ^ (1 / (1 - η))) ≤ k := by
  have h1η : 0 < 1 - η := by linarith
  have hinv : 1 / (1 - η) ≤ 2 := by
    rw [div_le_iff₀ h1η]; linarith
  have hinv0 : 0 < 1 / (1 - η) := by positivity
  set b : ℝ := 1 / (1 - η) * ((9 : ℝ) / 20) with hb
  have hb0 : 0 < b := by positivity
  have hb1 : b ≤ 2 * ((9 : ℝ) / 20) := by
    rw [hb]; exact mul_le_mul_of_nonneg_right hinv (by norm_num)
  set γ : ℝ := (1 - b) / 2 with hγ
  have hγ0 : 0 < γ := by rw [hγ]; norm_num at hb1; linarith
  have hlim : Filter.Tendsto (fun k : ℕ => (k : ℝ) ^ γ) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hγ0).comp tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually_ge_atTop (2 / γ), Filter.eventually_ge_atTop 1] with k hk hk1
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hkpos : (0 : ℝ) < k := by linarith
  have hlogk : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg hk1'
  rw [← Real.rpow_mul hkpos.le, Real.log_rpow hkpos]
  rw [← hb]
  have h2 : Real.log (k : ℝ) ≤ (k : ℝ) ^ γ / γ := Real.log_le_rpow_div hkpos.le hγ0
  have h3 : 1 / (1 - η) * Real.log (k : ℝ) ≤ 2 * ((k : ℝ) ^ γ / γ) := by
    calc 1 / (1 - η) * Real.log (k : ℝ) ≤ 2 * Real.log (k : ℝ) :=
          mul_le_mul_of_nonneg_right hinv hlogk
      _ ≤ 2 * ((k : ℝ) ^ γ / γ) := by gcongr
  have hkb : (0 : ℝ) < (k : ℝ) ^ b := Real.rpow_pos_of_pos hkpos b
  have hkγ : (0 : ℝ) < (k : ℝ) ^ γ := Real.rpow_pos_of_pos hkpos γ
  have hsum : (k : ℝ) = (k : ℝ) ^ b * (k : ℝ) ^ γ * (k : ℝ) ^ γ := by
    rw [← Real.rpow_add hkpos, ← Real.rpow_add hkpos]
    have : b + γ + γ = 1 := by rw [hγ]; ring
    rw [this, Real.rpow_one]
  have h4 : 2 * ((k : ℝ) ^ γ / γ) = (k : ℝ) ^ γ * (2 / γ) := by ring
  calc (k : ℝ) ^ b * (1 / (1 - η) * Real.log (k : ℝ)) ≤ (k : ℝ) ^ b * ((k : ℝ) ^ γ * (2 / γ)) := by
        rw [← h4]; exact mul_le_mul_of_nonneg_left h3 hkb.le
    _ ≤ (k : ℝ) ^ b * ((k : ℝ) ^ γ * (k : ℝ) ^ γ) := by gcongr
    _ = k := by rw [← mul_assoc]; exact hsum.symm

end ABCarmichaelOmega

open ABCarmichaelOmega

theorem _root_.P2MRelease.sol_ABCarmichaelOmega_p217d_carmichael_family (hGRH : GRHStatement) (η : ℝ) (hη : 0 < η) (hη2 : η ≤ 1 / 2) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∃ n : ℕ, IsABCarmichael 1 1 n ∧ n.primeFactors.card = k ∧
      (k : ℝ) ≤ Real.log n ∧ Real.log n ≤ k * Real.log k / (1 - η) ∧
      Real.log ((n.primeFactors.sup id : ℕ) : ℝ) ≤ Real.log k / (1 - η) := by
  have h1η : 0 < 1 - η := by linarith
  have hbeta : beta0 < (9 : ℝ) / 20 := by
    have h1 : (6 : ℝ) / 5 ≤ Real.exp (1 / 5) := by
      have := Real.add_one_le_exp ((1 : ℝ) / 5)
      linarith
    have h2 : Real.exp (-(1 / 5 : ℝ)) ≤ 5 / 6 := by
      rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
      nlinarith
    unfold beta0
    linarith
  have hsup : Supply 1 1 ((1 : ℤ) * 1).natAbs ((9 : ℝ) / 20) := by
    have := (supply_corollary ((9 : ℝ) / 20) hbeta (by norm_num)).1 1 1 one_ne_zero le_rfl
      (Or.inr odd_one)
    simpa using this
  obtain ⟨x₀, hx₀⟩ := scale_count_wide hGRH 1 le_rfl 1 1 1 one_ne_zero one_ne_zero one_ne_zero 1 le_rfl
    (by simp) ((9 : ℝ) / 20) (by norm_num) (by norm_num) hsup (1 / 2) (by norm_num) η hη
  have hxlim : Filter.Tendsto (fun k : ℕ => (k : ℝ) ^ (1 / (1 - η))) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 ((p217d_range_aux η hη hη2).and
    ((hxlim.eventually_ge_atTop (max x₀ 16)).and (Filter.eventually_ge_atTop 3)))
  refine ⟨K, fun k hk => ?_⟩
  obtain ⟨hr, hxx, hk3⟩ := hK k hk
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  set x : ℝ := (k : ℝ) ^ (1 / (1 - η)) with hxdef
  have hx0 : x₀ ≤ x := le_trans (le_max_left _ _) hxx
  have hx16 : 16 ≤ x := le_trans (le_max_right _ _) hxx
  have hxk : x ^ (1 - η) = k := by
    rw [hxdef, ← Real.rpow_mul hkpos.le, one_div, inv_mul_cancel₀ h1η.ne', Real.rpow_one]
  have hlogx : Real.log x = Real.log k / (1 - η) := by
    rw [hxdef, Real.log_rpow hkpos]; ring
  have hcount := hx₀ x hx0 k hr (le_of_eq hxk.symm)
  have hne : (exactOmegaSet 1 1 1 1 1 x k).Nonempty := by
    apply Set.nonempty_of_ncard_ne_zero
    intro h0
    rw [h0] at hcount
    have := Real.exp_pos ((1 - 1 / 2) * (k : ℝ) * Real.log (x / k))
    simp at hcount
    linarith
  obtain ⟨n, hsq, hcard, hp⟩ := hne
  have hk0 : n.primeFactors.Nonempty := by
    rw [← Finset.card_pos]; omega
  have hpe : ∀ p ∈ n.primeFactors, 1 ≤ Real.log (p : ℝ) ∧ Real.log (p : ℝ) ≤ Real.log x := by
    intro p hpm
    obtain ⟨h1, h2, -, -⟩ := hp p hpm
    have hp0 : (0 : ℝ) < p := by
      have := (Nat.prime_of_mem_primeFactors hpm).pos
      exact_mod_cast this
    have h4 : (4 : ℝ) ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by nlinarith)
    refine ⟨?_, Real.log_le_log hp0 h2⟩
    rw [Real.le_log_iff_exp_le hp0]
    have := Real.exp_one_lt_d9
    linarith
  have hprod : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) := by
    have := congrArg (Nat.cast : ℕ → ℝ) (Nat.prod_primeFactors_of_squarefree hsq)
    rw [Nat.cast_prod] at this
    exact this.symm
  have hlogn : Real.log n = ∑ p ∈ n.primeFactors, Real.log (p : ℝ) := by
    rw [hprod, Real.log_prod]
    intro p hpm
    have := (Nat.prime_of_mem_primeFactors hpm).pos
    exact_mod_cast this.ne'
  have hlow : (k : ℝ) ≤ Real.log n := by
    rw [hlogn]
    calc (k : ℝ) = ∑ p ∈ n.primeFactors, (1 : ℝ) := by simp [hcard]
      _ ≤ _ := Finset.sum_le_sum fun p hpm => (hpe p hpm).1
  have hup : Real.log n ≤ k * Real.log k / (1 - η) := by
    rw [hlogn]
    calc ∑ p ∈ n.primeFactors, Real.log (p : ℝ) ≤ ∑ p ∈ n.primeFactors, Real.log x :=
          Finset.sum_le_sum fun p hpm => (hpe p hpm).2
      _ = k * Real.log k / (1 - η) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul, hlogx]; ring
  obtain ⟨q, hq, hPq⟩ := Finset.exists_mem_eq_sup n.primeFactors hk0 id
  have hPlog : Real.log ((n.primeFactors.sup id : ℕ) : ℝ) ≤ Real.log k / (1 - η) := by
    rw [hPq, id]
    rw [← hlogx]
    exact (hpe q hq).2
  have hn1 : 1 < n := by
    have hpos : 0 < Real.log n := lt_of_lt_of_le (by exact_mod_cast (show 0 < k by omega)) hlow
    have := (Real.log_pos_iff (Nat.cast_nonneg n)).1 hpos
    exact_mod_cast this
  refine ⟨n, ⟨hn1, ?_, hsq, ?_, ?_⟩, hcard, hlow, hup, hPlog⟩
  · intro hpr
    rw [hpr.primeFactors] at hcard
    simp at hcard; omega
  · have : (1 : ℤ) < n := by exact_mod_cast hn1
    omega
  · intro p hpm
    have := (hp p hpm).2.2.2
    simpa [Nat.lcm_one_left, Int.natCast_natAbs, abs_dvd] using this
