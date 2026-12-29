/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichaelOmega.least_exact_omega_log_loss`, Prove2Me theorem cd9fd931-1d4f-5729-a1b6-08c8caaa1a6c
  https://prove2.me/theorems/cd9fd931-1d4f-5729-a1b6-08c8caaa1a6c
Submission 4093597a-f921-4b64-ae29-d52c422b1f5b by vincentmele,
  submitted 2026-12-25 04:48 UTC, accepted 2026-12-25 04:49 UTC.
Statement by vincentmele, published 2026-12-25 04:34 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-25 04:49 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichaelOmega_least_exact_omega_log_loss`;
  4 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Theorems.Thm_ABCarmichaelOmega_p217e_far
import Theorems.Thm_ABCarmichaelOmega_p217e_kbound
import Theorems.Thm_ABCarmichaelOmega_p217e_scale
import Theorems.Thm_ABCarmichaelOmega_p217e_theta_ge
import Theorems.Thm_ABCarmichaelOmega_p217b_member
import Theorems.Thm_ABCarmichaelOmega_p217b_lower
open ABCarmichael
open Filter

namespace ABCarmichaelOmega

private theorem p217e_top_ev_poly (β : ℝ) (hβ : 0 < β) (j C : ℝ) :
    ∀ᶠ x : ℝ in atTop, C * (Real.log x) ^ j ≤ x ^ β := by
  have h := (isLittleO_log_rpow_rpow_atTop j hβ).bound
    (show (0 : ℝ) < 1 / (|C| + 1) by positivity)
  filter_upwards [h, eventually_gt_atTop (1 : ℝ)] with x hx hx1
  have hl : 0 < Real.log x := Real.log_pos hx1
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hl.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hx
  have h1 : C * Real.log x ^ j ≤ |C| * Real.log x ^ j :=
    mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg hl.le _)
  have h2 : |C| * Real.log x ^ j ≤ |C| * (1 / (|C| + 1) * x ^ β) :=
    mul_le_mul_of_nonneg_left hx (abs_nonneg C)
  have hxb : 0 ≤ x ^ β := Real.rpow_nonneg (by linarith) _
  have h3 : |C| * (1 / (|C| + 1) * x ^ β) ≤ x ^ β := by
    have h4 : |C| / (|C| + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    calc |C| * (1 / (|C| + 1) * x ^ β) = (|C| / (|C| + 1)) * x ^ β := by ring
      _ ≤ 1 * x ^ β := mul_le_mul_of_nonneg_right h4 hxb
      _ = x ^ β := one_mul _
  linarith

private theorem p217e_top_log40500 : Real.log 40500 ≤ 12 := by
  have h1 : Real.log 40500 ≤ Real.log (2 ^ 16) :=
    Real.log_le_log (by norm_num) (by norm_num)
  have h2 : Real.log ((2 : ℝ) ^ 16) = 16 * Real.log 2 := by
    rw [Real.log_pow]; norm_num
  have := Real.log_two_lt_d9
  rw [h2] at h1
  linarith

/-- `98 + 8 (C - 1) log u ≤ u` for large `u`. -/
private theorem p217e_top_kt (C : ℝ) (hC : 1 ≤ C) (u : ℝ) (hu : max 400 ((32 * C) ^ 2) ≤ u) :
    98 + 8 * (C - 1) * Real.log u ≤ u := by
  have hu1 : 400 ≤ u := (le_max_left _ _).trans hu
  have hu2 : (32 * C) ^ 2 ≤ u := (le_max_right _ _).trans hu
  have hu0 : 0 < u := by linarith
  set s : ℝ := Real.sqrt u with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hu0
  have hss : s * s = u := Real.mul_self_sqrt hu0.le
  have hs32 : 32 * C ≤ s := by
    rw [hs]; exact Real.le_sqrt_of_sq_le hu2
  have hlog : Real.log u ≤ 2 * s := by
    have h1 : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos hs0
    have h2 : Real.log u = 2 * Real.log s := by
      rw [← hss, Real.log_mul hs0.ne' hs0.ne']; ring
    linarith
  have hC1 : 0 ≤ C - 1 := by linarith
  have h3 : 8 * (C - 1) * Real.log u ≤ 8 * (C - 1) * (2 * s) :=
    mul_le_mul_of_nonneg_left hlog (by positivity)
  have h4 : 16 * (C - 1) * s ≤ s * s / 2 := by nlinarith
  nlinarith

private theorem p217e_top_supply (a b : ℤ) (α C : ℝ)
    (hSplus : ∀ᶠ x : ℝ in atTop,
      x / (Real.log x) ^ C ≤ (supplyCount 1 a b.natAbs α x : ℝ)) :
    Supply 1 a b.natAbs α := by
  intro ε hε
  have hev := p217e_top_ev_poly ε hε C 1
  filter_upwards [hSplus, hev, eventually_gt_atTop (1 : ℝ)] with x h1 h2 hx1
  have hx0 : 0 < x := by linarith
  have hl : 0 < Real.log x := Real.log_pos hx1
  have hlC : 0 < (Real.log x) ^ C := Real.rpow_pos_of_pos hl _
  have hxe : 0 < x ^ ε := Real.rpow_pos_of_pos hx0 _
  have h2' : (Real.log x) ^ C ≤ x ^ ε := by simpa using h2
  have h3 : x ^ (1 - ε) = x / x ^ ε := by
    rw [Real.rpow_sub hx0, Real.rpow_one]
  rw [h3]
  refine le_trans ?_ h1
  exact div_le_div_of_nonneg_left hx0.le hlC h2'

end ABCarmichaelOmega

open ABCarmichaelOmega

set_option maxHeartbeats 1000000 in
theorem _root_.P2MRelease.sol_ABCarmichaelOmega_least_exact_omega_log_loss (hGRH : GRHStatement) (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0)
    (α : ℝ) (hα₀ : 0 < α) (hα₁ : α < 1 / 2) (C : ℝ) (hC : 1 ≤ C)
    (hSplus : ∀ᶠ x : ℝ in Filter.atTop,
      x / (Real.log x) ^ C ≤ (supplyCount 1 a b.natAbs α x : ℝ))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      ∃ S : ℕ, IsLeast {n : ℕ | IsABCarmichael a b n ∧ Nat.Coprime n (2 * a * b).natAbs ∧
          n.primeFactors.card = k} S ∧
        ∑ i ∈ Finset.range k, Real.log ((Nat.nth Nat.Prime i : ℕ) : ℝ) ≤ Real.log (S : ℝ) ∧
        Real.log (S : ℝ) ≤ ∑ i ∈ Finset.range k, Real.log ((Nat.nth Nat.Prime i : ℕ) : ℝ) +
          (C - 1 + ε) * (k : ℝ) * Real.log (Real.log (k : ℝ)) := by

  have hSup := p217e_top_supply a b α C hSplus
  have hSup' : Supply 1 a (b * 1).natAbs α := by simpa using hSup
  obtain ⟨x₀, hx₀⟩ := p217e_far hGRH 1 le_rfl a b 1 ha hb one_ne_zero 1 le_rfl
    (Nat.coprime_one_left _) α hα₀ hα₁ hSup'
  obtain ⟨δ, hδd⟩ : ∃ δ : ℝ, δ = ε / 2 := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδd]; linarith
  obtain ⟨R₁, hR₁⟩ := p217e_theta_ge δ hδ
  set t₀ : ℝ := (((2 * a * b).natAbs : ℕ) : ℝ) with ht₀d
  have ht₀ : 0 ≤ t₀ := Nat.cast_nonneg _
  have E1 : ∀ᶠ x : ℝ in atTop, x₀ ≤ x := eventually_ge_atTop _
  have E2 : ∀ᶠ x : ℝ in atTop, max 400 ((32 * C) ^ 2) ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually_ge_atTop _
  have E3 : ∀ᶠ x : ℝ in atTop, 8 * (Real.log x) ^ (C + 1) ≤ x ^ (1 : ℝ) :=
    p217e_top_ev_poly 1 one_pos (C + 1) 8
  have E4 : ∀ᶠ x : ℝ in atTop, t₀ ^ 2 + 1 ≤ x := eventually_ge_atTop _
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.1 (E1.and (E2.and (E3.and (E4.and hSplus))))
  obtain ⟨R₀, hR₀⟩ := p217e_scale C hC α hα₀ (by linarith) X δ hδ
  refine ⟨max (max R₀ R₁) 3, fun R hR => ?_⟩
  have hRR₀ : R₀ ≤ R := (le_max_left _ _).trans ((le_max_left _ _).trans hR)
  have hRR₁ : R₁ ≤ R := (le_max_right _ _).trans ((le_max_left _ _).trans hR)
  have hR3 : 3 ≤ R := (le_max_right _ _).trans hR
  obtain ⟨x, hxX, hRa, hRb, hRc⟩ := hR₀ R hRR₀
  obtain ⟨hxx₀, hlam400, hpoly, hxt, hN⟩ := hX x hxX
  set lam : ℝ := Real.log x with hlam
  have hlam1 : 400 ≤ lam := (le_max_left _ _).trans hlam400
  have hlam0 : 0 < lam := by linarith
  have hx0 : 0 < x := by
    have := sq_nonneg t₀
    have h2 : t₀ ^ 2 + 1 ≤ x := hxt
    linarith
  have hx1 : 1 < x := by
    by_contra hcon
    have := Real.log_nonpos hx0.le (not_lt.1 hcon)
    linarith
  -- the number k of correction primes
  set k : ℕ := ⌈8 * (Real.log 40500 + (C - 1) * Real.log lam)⌉₊ + 1 with hkd
  have hk1 : 1 ≤ k := by omega
  have hloglam : 0 ≤ Real.log lam := Real.log_nonneg (by linarith)
  have hC1 : 0 ≤ C - 1 := by linarith
  have hlog40 : 0 ≤ Real.log 40500 := Real.log_nonneg (by norm_num)
  have hnn : 0 ≤ 8 * (Real.log 40500 + (C - 1) * Real.log lam) := by positivity
  have hkt : (k : ℝ) ≤ 98 + 8 * (C - 1) * Real.log lam := by
    have h1 := Nat.ceil_lt_add_one hnn
    have h2 := p217e_top_log40500
    have h3 : (k : ℝ) = (⌈8 * (Real.log 40500 + (C - 1) * Real.log lam)⌉₊ : ℝ) + 1 := by
      rw [hkd]; push_cast; ring
    linarith
  have hkl : (k : ℝ) ≤ lam := hkt.trans (p217e_top_kt C hC lam hlam400)
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  -- K bound
  set N : ℝ := (supplyCount 1 a b.natAbs α x : ℝ) with hNd
  have hlC : 0 < lam ^ C := Real.rpow_pos_of_pos hlam0 _
  have hN0 : 0 < N := by
    have : 0 < x / lam ^ C := div_pos hx0 hlC
    linarith
  have hxN : x ≤ lam ^ C * N := by
    have := (div_le_iff₀ hlC).1 hN
    linarith
  have hlamC : lam ^ C = lam ^ (C - 1) * lam := by
    rw [← Real.rpow_add_one hlam0.ne']; congr 1; ring
  have hT1 : 1 ≤ lam ^ (C - 1) := Real.one_le_rpow (by linarith) hC1
  have hKT : 135 * x / (N * lam) ≤ 135 * lam ^ (C - 1) := by
    rw [div_le_iff₀ (by positivity)]
    have : x ≤ lam ^ (C - 1) * lam * N := by rw [← hlamC]; exact hxN
    nlinarith
  have hkk : 8 * Real.log (300 * (135 * lam ^ (C - 1))) + 1 ≤ k := by
    have hlogT : Real.log (300 * (135 * lam ^ (C - 1))) =
        Real.log 40500 + (C - 1) * Real.log lam := by
      have h1 : (300 : ℝ) * (135 * lam ^ (C - 1)) = 40500 * lam ^ (C - 1) := by ring
      rw [h1, Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hlam0 _).ne',
        Real.log_rpow hlam0]
    rw [hlogT]
    have := Nat.le_ceil (8 * (Real.log 40500 + (C - 1) * Real.log lam))
    have h3 : (k : ℝ) = (⌈8 * (Real.log 40500 + (C - 1) * Real.log lam)⌉₊ : ℝ) + 1 := by
      rw [hkd]; push_cast; ring
    linarith
  have hKb : 60 * ((k : ℝ) + 1) * (135 * x / (N * lam)) * (0.71 : ℝ) ^ k ≤ 1 :=
    p217e_kbound (135 * lam ^ (C - 1)) (135 * x / (N * lam)) (by linarith)
      (by positivity) hKT k hkk
  -- R k ≤ 0.015 (N - 4k)
  have hRk : (R : ℝ) * k ≤ 0.015 * (N - 4 * k) := by
    have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
    have hD2 : 0 < 2 * lam ^ C := by positivity
    have h1 : (R : ℝ) * k * (2 * lam ^ C) ≤ 0.015 * x := by
      have h2 : (R : ℝ) * k * (2 * lam ^ C) ≤ (R : ℝ) * (98 + 8 * (C - 1) * Real.log lam) * (2 * lam ^ C) := by
        apply mul_le_mul_of_nonneg_right _ hD2.le
        exact mul_le_mul_of_nonneg_left hkt hR0
      exact h2.trans hRb
    have hpoly' : 8 * (lam ^ C * lam) ≤ x := by
      have h3 : lam ^ (C + 1) = lam ^ C * lam := Real.rpow_add_one hlam0.ne' C
      have h4 : 8 * lam ^ (C + 1) ≤ x := by
        have := hpoly
        rwa [Real.rpow_one] at this
      rw [← h3]; exact h4
    have h5 : x ≤ 2 * lam ^ C * (N - 4 * k) := by
      have h6 : lam ^ C * k ≤ lam ^ C * lam := mul_le_mul_of_nonneg_left hkl hlC.le
      have e : 2 * lam ^ C * (N - 4 * k) = 2 * (lam ^ C * N) - 8 * (lam ^ C * k) := by ring
      rw [e]
      linarith
    have h7 : (R : ℝ) * k * (2 * lam ^ C) ≤ (0.015 * (N - 4 * k)) * (2 * lam ^ C) := by
      have e2 : (0.015 * (N - 4 * k)) * (2 * lam ^ C) = 0.015 * (2 * lam ^ C * (N - 4 * k)) := by
        ring
      rw [e2]
      linarith
    exact le_of_mul_le_mul_right h7 hD2
  have hR1 : x ^ α * Real.log x ≤ R := hRa
  have hxfar := hx₀ x hxx₀
  simp only [mul_one] at hxfar
  have hne := hxfar k R hk1 hkl hKb hR1 hRk
  obtain ⟨n, hn⟩ := hne
  have hR2 : 2 ≤ R := by omega
  have hxsq : t₀ < Real.sqrt x := by
    rw [ht₀d]
    apply (Real.lt_sqrt ht₀).2
    have : t₀ ^ 2 + 1 ≤ x := hxt
    linarith
  obtain ⟨hcarm, hcop, hcard, hnx⟩ := p217b_member a b ha hb x R hR2 hxsq n hn
  set A : Set ℕ := {n : ℕ | IsABCarmichael a b n ∧ Nat.Coprime n (2 * a * b).natAbs ∧
          n.primeFactors.card = R} with hAd
  have hAne : A.Nonempty := ⟨n, hcarm, hcop, hcard⟩
  have hSmem : sInf A ∈ A := Nat.sInf_mem hAne
  have hSle : sInf A ≤ n := Nat.sInf_le ⟨hcarm, hcop, hcard⟩
  have hSmem' : IsABCarmichael a b (sInf A) ∧ Nat.Coprime (sInf A) (2 * a * b).natAbs ∧
      (sInf A).primeFactors.card = R := hSmem
  refine ⟨sInf A, ⟨hSmem, fun m hm => Nat.sInf_le hm⟩, ?_, ?_⟩
  · exact p217b_lower (sInf A) R hSmem'.1.2.2.1 hSmem'.2.2
  · have hS1 : 1 < sInf A := hSmem'.1.1
    have hSpos : (0 : ℝ) < (sInf A : ℕ) := by exact_mod_cast (by omega : 0 < sInf A)
    have hSn : ((sInf A : ℕ) : ℝ) ≤ x ^ R := (Nat.cast_le.2 hSle).trans hnx
    have hlogS : Real.log ((sInf A : ℕ) : ℝ) ≤ R * Real.log x := by
      calc Real.log ((sInf A : ℕ) : ℝ) ≤ Real.log (x ^ R) := Real.log_le_log hSpos hSn
        _ = R * Real.log x := by rw [Real.log_pow]
    have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
    have h1 : (R : ℝ) * Real.log x ≤ R * (Real.log R + (C + δ) * Real.log (Real.log R)) :=
      mul_le_mul_of_nonneg_left hRc hR0
    have h2 := hR₁ R hRR₁
    have hε' : ε = 2 * δ := by linarith
    rw [hε']
    have e1 : (R : ℝ) * (Real.log R + (C + δ) * Real.log (Real.log R)) =
        R * Real.log R + C * (R * Real.log (Real.log R)) + δ * (R * Real.log (Real.log R)) := by
      ring
    have e2 : (1 - δ) * R * Real.log (Real.log R) =
        R * Real.log (Real.log R) - δ * (R * Real.log (Real.log R)) := by ring
    have e3 : (C - 1 + 2 * δ) * (R : ℝ) * Real.log (Real.log R) =
        C * (R * Real.log (Real.log R)) - R * Real.log (Real.log R) +
          2 * (δ * (R * Real.log (Real.log R))) := by ring
    rw [e1] at h1
    rw [e2] at h2
    rw [e3]
    linarith
