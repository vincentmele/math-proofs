/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichael.p186cs_tau`, Prove2Me theorem 6dc6d001-dda2-544d-bda5-b4c3a9f2bf98
  https://prove2.me/theorems/6dc6d001-dda2-544d-bda5-b4c3a9f2bf98
Submission 3bdb3c0a-aa6d-4653-93a2-9d7673816f85 by vincentmele,
  submitted 2026-12-23 06:33 UTC, accepted 2026-12-23 06:35 UTC.
Statement by vincentmele, published 2026-12-23 06:30 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 06:35 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichael_p186cs_tau`;
  3 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Theorems.Thm_ABCarmichael_divisor_bound
open Real Filter
open scoped Topology

namespace ABCarmichael

private lemma p186cs_tau_pt (c : ℕ) (hc : 1 ≤ c) (a : ℤ) (Cp : ℝ) (hCp : 0 ≤ Cp)
    (hdiv : ∀ n : ℕ, 3 ≤ n →
      (n.divisors.card : ℝ) ≤ Real.exp (Cp * Real.log n / Real.log (Real.log n)))
    (x : ℝ) (hx : 2 * |(a : ℝ)| + 2 * c + 10 ≤ x) (hu : 6 ≤ Real.log x)
    (p : ℕ) (hp1 : x < p) (hp2 : (p : ℝ) ≤ 2 * x) (Ms : Finset ℕ) :
    ((Ms.filter (fun m : ℕ => (m : ℤ) ∣ (c : ℤ) * p - a)).card : ℝ) ≤
      Real.exp (2 * Cp * Real.log x / Real.log (Real.log x / 2)) := by
  set n : ℕ := ((c : ℤ) * p - a).natAbs with hn
  have hcR : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have ha0 : 0 ≤ |(a : ℝ)| := abs_nonneg _
  have hx0 : 0 < x := by linarith
  have hnR : (n : ℝ) = |(c : ℝ) * p - a| := by
    rw [hn]; push_cast [Nat.cast_natAbs]; simp
  have hlow : x / 2 ≤ (n : ℝ) := by
    rw [hnR]
    have h1 : (p : ℝ) - |(a : ℝ)| ≤ (c : ℝ) * p - a := by
      have : (p : ℝ) ≤ c * p := by nlinarith [(Nat.cast_nonneg p : (0:ℝ) ≤ p)]
      have := le_abs_self (a : ℝ)
      linarith
    have := le_abs_self ((c : ℝ) * p - a)
    linarith
  have hup : (n : ℝ) ≤ x ^ 2 := by
    rw [hnR]
    have h1 : |(c : ℝ) * p - a| ≤ c * p + |(a : ℝ)| := by
      calc |(c : ℝ) * p - a| ≤ |(c : ℝ) * p| + |(a : ℝ)| := abs_sub _ _
        _ = c * p + |(a : ℝ)| := by rw [abs_of_nonneg (by positivity)]
    have h2 : (c : ℝ) * p ≤ 2 * c * x := by nlinarith
    have h3 : x ^ 2 ≥ x * (2 * c + |(a : ℝ)| + 1) := by nlinarith
    nlinarith
  have hn3 : 3 ≤ n := by
    have : (3 : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have hn0 : n ≠ 0 := by omega
  have hsub : (Ms.filter (fun m : ℕ => (m : ℤ) ∣ (c : ℤ) * p - a)) ⊆ n.divisors := by
    intro m hm
    rw [Finset.mem_filter] at hm
    exact Nat.mem_divisors.mpr ⟨Int.natCast_dvd.mp hm.2, hn0⟩
  have hcard : ((Ms.filter (fun m : ℕ => (m : ℤ) ∣ (c : ℤ) * p - a)).card : ℝ) ≤
      (n.divisors.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
  refine hcard.trans ((hdiv n hn3).trans (Real.exp_le_exp.mpr ?_))
  set lam := Real.log x with hlam
  have hl2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have hnpos : (0 : ℝ) < n := by linarith
  have hlogup : Real.log n ≤ 2 * lam := by
    calc Real.log n ≤ Real.log (x ^ 2) := Real.log_le_log hnpos hup
      _ = 2 * lam := by rw [Real.log_pow]; push_cast; ring
  have hloglow : lam / 2 ≤ Real.log n := by
    have h1 : Real.log (x / 2) ≤ Real.log n := Real.log_le_log (by linarith) hlow
    rw [Real.log_div hx0.ne' (by norm_num)] at h1
    linarith
  have hlpos : 0 < Real.log (lam / 2) := Real.log_pos (by linarith)
  have hll : Real.log (lam / 2) ≤ Real.log (Real.log n) :=
    Real.log_le_log (by linarith) hloglow
  have hnum : Cp * Real.log n ≤ 2 * Cp * lam := by nlinarith
  have hll0 : 0 ≤ Real.log (Real.log n) := hlpos.le.trans hll
  calc Cp * Real.log n / Real.log (Real.log n) ≤ 2 * Cp * lam / Real.log (Real.log n) := by
        gcongr
    _ ≤ 2 * Cp * lam / Real.log (lam / 2) := by
        apply div_le_div_of_nonneg_left (by positivity) hlpos hll

private lemma p186cs_tau_asym (Cp δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) (hCp : 0 ≤ Cp) :
    ∀ᶠ u : ℝ in atTop, 6 ≤ u ∧
      Real.log u + 2 * Cp * u / Real.log (u / 2) ≤ ε * u + Real.log δ := by
  have h1 : ∀ᶠ u : ℝ in atTop, Real.log u ≤ (ε / 3) * u := by
    have := Real.isLittleO_log_id_atTop.def (by positivity : 0 < ε / 3)
    filter_upwards [this, eventually_gt_atTop 0] with u hu hu0
    have h := le_trans (le_abs_self _) hu
    simpa [Real.norm_eq_abs, abs_of_pos hu0] using h
  have h2 : ∀ᶠ u : ℝ in atTop, 3 * |Real.log δ| / ε ≤ u := eventually_ge_atTop _
  have h3 : ∀ᶠ u : ℝ in atTop, max (6 * Cp / ε) 1 ≤ Real.log (u / 2) := by
    have ht : Tendsto (fun u : ℝ => Real.log (u / 2)) atTop atTop :=
      Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))
    exact ht.eventually_ge_atTop _
  filter_upwards [h1, h2, h3, eventually_ge_atTop (6 : ℝ)] with u hu1 hu2 hu3 hu6
  refine ⟨hu6, ?_⟩
  have hL1 : 1 ≤ Real.log (u / 2) := le_trans (le_max_right _ _) hu3
  have hL2 : 6 * Cp / ε ≤ Real.log (u / 2) := le_trans (le_max_left _ _) hu3
  have hLpos : 0 < Real.log (u / 2) := by linarith
  have h4 : 2 * Cp * u / Real.log (u / 2) ≤ (ε / 3) * u := by
    rw [div_le_iff₀ hLpos]
    have h5 : 2 * Cp ≤ (ε / 3) * Real.log (u / 2) := by
      have := (div_le_iff₀ hε).mp hL2
      nlinarith
    nlinarith
  have h6 : -(ε / 3) * u ≤ Real.log δ := by
    have := (div_le_iff₀ hε).mp hu2
    have h7 : |Real.log δ| ≤ (ε / 3) * u := by
      have : 3 * |Real.log δ| ≤ u * ε := by
        have := (div_le_iff₀ hε).mp hu2; linarith
      nlinarith
    have := neg_abs_le (Real.log δ)
    linarith
  linarith

private lemma p186cs_tau_aux (c : ℕ) (hc : 1 ≤ c) (a : ℤ) (r : ℤ) (k₁ : ℕ) (M : ℝ → ℝ) (β δ ε : ℝ)
    (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop,
      δ * x / Real.log x ≤ ∑ p ∈ ((Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ (p : ℤ) ≡ r [ZMOD k₁])).filter
            (fun p : ℕ => ∀ q ∈ ((c : ℤ) * p - a).natAbs.primeFactors, (q : ℝ) ≤ x ^ β),
          (((Finset.Ioc ⌊M x⌋₊ ⌊2 * M x⌋₊).filter
            (fun m : ℕ => (m : ℤ) ∣ (c : ℤ) * p - a)).card : ℝ) →
        x ^ (1 - ε) ≤ (((((Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ (p : ℤ) ≡ r [ZMOD k₁])).filter
            (fun p : ℕ => ∀ q ∈ ((c : ℤ) * p - a).natAbs.primeFactors, (q : ℝ) ≤ x ^ β)).card : ℕ) : ℝ) := by
  obtain ⟨C, hC⟩ := divisor_bound
  set Cp : ℝ := max C 0 with hCpdef
  have hCp : 0 ≤ Cp := le_max_right _ _
  have hdiv : ∀ n : ℕ, 3 ≤ n →
      (n.divisors.card : ℝ) ≤ Real.exp (Cp * Real.log n / Real.log (Real.log n)) := by
    intro n hn
    refine (hC n hn).trans (Real.exp_le_exp.mpr ?_)
    have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hl1 : 1 < Real.log n := by
      have : Real.log (3 : ℝ) ≤ Real.log n := Real.log_le_log (by norm_num) h3
      have h2 : (1 : ℝ) < Real.log 3 := by
        rw [Real.lt_log_iff_exp_lt (by norm_num)]
        have := Real.exp_one_lt_d9; linarith
      linarith
    have hll : 0 < Real.log (Real.log n) := Real.log_pos hl1
    have : 0 ≤ Real.log n / Real.log (Real.log n) := by positivity
    have h5 : C * Real.log n / Real.log (Real.log n) = C * (Real.log n / Real.log (Real.log n)) := by ring
    have h6 : Cp * Real.log n / Real.log (Real.log n) = Cp * (Real.log n / Real.log (Real.log n)) := by ring
    rw [h5, h6]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) this
  have hasym := (Real.tendsto_log_atTop.eventually (p186cs_tau_asym Cp δ ε hδ hε hCp))
  filter_upwards [hasym, eventually_ge_atTop (2 * |(a : ℝ)| + 2 * c + 10)] with x hx hxb
  obtain ⟨hu6, hineq⟩ := hx
  intro hsum
  set lam := Real.log x with hlam
  have hx0 : 0 < x := by
    have : (0 : ℝ) ≤ 2 * |(a : ℝ)| + 2 * c := by positivity
    linarith
  have hlam0 : 0 < lam := by linarith
  set T : ℝ := Real.exp (2 * Cp * lam / Real.log (lam / 2)) with hT
  have hTpos : 0 < T := Real.exp_pos _
  set S := ((Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ (p : ℤ) ≡ r [ZMOD k₁])).filter
            (fun p : ℕ => ∀ q ∈ ((c : ℤ) * p - a).natAbs.primeFactors, (q : ℝ) ≤ x ^ β) with hS
  have hpt : ∀ p ∈ S, (((Finset.Ioc ⌊M x⌋₊ ⌊2 * M x⌋₊).filter
            (fun m : ℕ => (m : ℤ) ∣ (c : ℤ) * p - a)).card : ℝ) ≤ T := by
    intro p hp
    rw [hS, Finset.mem_filter, Finset.mem_filter, Finset.mem_Ioc] at hp
    obtain ⟨⟨⟨hp1, hp2⟩, _⟩, _⟩ := hp
    have hp1' : x < p := by
      have := (Nat.floor_lt hx0.le).mp hp1; exact this
    have hp2' : (p : ℝ) ≤ 2 * x := (Nat.le_floor_iff (by positivity)).mp hp2
    exact p186cs_tau_pt c hc a Cp hCp hdiv x hxb hu6 p hp1' hp2' _
  have hsumle : ∑ p ∈ S, (((Finset.Ioc ⌊M x⌋₊ ⌊2 * M x⌋₊).filter
            (fun m : ℕ => (m : ℤ) ∣ (c : ℤ) * p - a)).card : ℝ) ≤ (S.card : ℝ) * T := by
    calc _ ≤ ∑ p ∈ S, T := Finset.sum_le_sum hpt
      _ = (S.card : ℝ) * T := by rw [Finset.sum_const, nsmul_eq_mul]
  have h1 : δ * x / lam ≤ (S.card : ℝ) * T := hsum.trans hsumle
  have h2 : δ * x ≤ (S.card : ℝ) * (lam * T) := by
    rw [div_le_iff₀ hlam0] at h1; linarith
  have h3 : lam * T ≤ δ * x ^ ε := by
    have : lam * T = Real.exp (Real.log lam + 2 * Cp * lam / Real.log (lam / 2)) := by
      rw [Real.exp_add, Real.exp_log hlam0]
    rw [this]
    have h4 : Real.exp (Real.log lam + 2 * Cp * lam / Real.log (lam / 2)) ≤
        Real.exp (ε * lam + Real.log δ) := Real.exp_le_exp.mpr hineq
    refine h4.trans (le_of_eq ?_)
    rw [Real.exp_add, Real.exp_log hδ, Real.rpow_def_of_pos hx0, mul_comm ε, ← hlam]
    ring
  have h5 : x ^ (1 - ε) * (lam * T) ≤ δ * x := by
    calc x ^ (1 - ε) * (lam * T) ≤ x ^ (1 - ε) * (δ * x ^ ε) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = δ * x ^ ((1 - ε) + ε) := by rw [Real.rpow_add hx0]; ring
      _ = δ * x := by rw [sub_add_cancel, Real.rpow_one]
  have hlT : 0 < lam * T := mul_pos hlam0 hTpos
  by_contra hcon
  push_neg at hcon
  have := mul_lt_mul_of_pos_right hcon hlT
  linarith

end ABCarmichael

open ABCarmichael

theorem _root_.P2MRelease.sol_ABCarmichael_p186cs_tau (c : ℕ) (hc : 1 ≤ c) (a : ℤ) (r : ℤ) (k₁ : ℕ) (M : ℝ → ℝ) (β δ ε : ℝ)
    (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop,
      δ * x / Real.log x ≤ ∑ p ∈ ((Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ (p : ℤ) ≡ r [ZMOD k₁])).filter
            (fun p : ℕ => ∀ q ∈ ((c : ℤ) * p - a).natAbs.primeFactors, (q : ℝ) ≤ x ^ β),
          (((Finset.Ioc ⌊M x⌋₊ ⌊2 * M x⌋₊).filter
            (fun m : ℕ => (m : ℤ) ∣ (c : ℤ) * p - a)).card : ℝ) →
        x ^ (1 - ε) ≤ (((((Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ (p : ℤ) ≡ r [ZMOD k₁])).filter
            (fun p : ℕ => ∀ q ∈ ((c : ℤ) * p - a).natAbs.primeFactors, (q : ℝ) ≤ x ^ β)).card : ℕ) : ℝ) :=
  p186cs_tau_aux c hc a r k₁ M β δ ε hδ hε
