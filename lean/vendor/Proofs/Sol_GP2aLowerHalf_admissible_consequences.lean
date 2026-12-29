/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `GP2aLowerHalf.admissible_consequences`, Prove2Me theorem b859d8a8-34ca-5c65-8530-ceb43d8b3e96
  https://prove2.me/theorems/b859d8a8-34ca-5c65-8530-ceb43d8b3e96
Submission a6e5eed1-9532-4efb-a4aa-994977c81d2b by vincentmele,
  submitted 2026-12-27 01:52 UTC, accepted 2026-12-27 01:58 UTC.
Statement by vincentmele, published 2026-12-26 21:11 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 01:58 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_GP2aLowerHalf_admissible_consequences`;
  10 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Theorems.Thm_GP2aLowerHalf_lcmUpTo_facts

namespace GP2aLowerHalf

private theorem p244c_mem_pool {B Y : ℝ} {p : ℕ} (h : p ∈ pool B Y) :
    p.Prime ∧ Real.sqrt Y < p ∧ (p : ℝ) ≤ Y ∧ (p - 1) ∣ lcmUpTo (smoothY B Y) := by
  unfold pool supply at h
  simp only [Finset.mem_filter] at h
  exact h.2

private theorem p244c_L_dvd (B Y : ℝ) : Lpool B Y ∣ lcmUpTo (smoothY B Y) :=
  Finset.lcm_dvd fun _ hp => (p244c_mem_pool hp).2.2.2

private theorem p244c_L_pos (B Y : ℝ) : 0 < Lpool B Y :=
  Nat.pos_of_dvd_of_pos (p244c_L_dvd B Y) (Nat.lcmUpto_pos _)

private theorem p244c_ppp_prime (ℓ : ℕ) (h : ℓ.Prime) : primePowerPart ℓ = ℓ := by
  unfold primePowerPart
  rw [Nat.Prime.primeFactors h, Finset.sup_singleton, Nat.Prime.factorization_self h, pow_one]
  exact max_eq_right h.one_lt.le

private theorem p244c_gamma_pos (B : ℝ) (hB : 2 < B) : 0 < gammaB B := by
  unfold gammaB
  have : 1 / B < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) hB
  linarith

private theorem p244c_eta (B Y : ℝ) (hY : 0 < Y) :
    etaY B Y = Real.exp (-(gammaB B * Real.log Y)) := by
  unfold etaY
  rw [Real.rpow_def_of_pos hY]
  congr 1
  ring

private theorem p244c_kappa_ge (B Y : ℝ) : 35 ≤ kappa B Y := by
  have hK : 1 ≤ Kplus B Y := le_max_right _ _
  have h300 : (17 : ℝ) / 3 < Real.log 300 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have h1 : Real.exp 17 < 27000000 := by
      have := Real.exp_one_lt_d9
      have h2 : Real.exp 17 = Real.exp 1 ^ 17 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [h2]
      calc Real.exp 1 ^ 17 < (2.7182818286 : ℝ) ^ 17 :=
            pow_lt_pow_left₀ this (Real.exp_pos 1).le (by norm_num)
        _ < 27000000 := by norm_num
    have h3 : Real.exp (17 / 3) ^ 3 = Real.exp 17 := by
      rw [← Real.exp_nat_mul]; norm_num
    have h4 : Real.exp (17 / 3) ^ 3 < (300 : ℝ) ^ 3 := by rw [h3]; norm_num; linarith
    exact lt_of_pow_lt_pow_left₀ 3 (by norm_num) h4
  have hlog : Real.log 300 ≤ Real.log (300 * Kplus B Y) :=
    Real.log_le_log (by norm_num) (by linarith)
  unfold kappa
  have : 34 < ⌈6 * Real.log (300 * Kplus B Y)⌉₊ := by
    rw [Nat.lt_ceil]; push_cast; linarith
  omega

private theorem p244c_poly_bound (n : ℕ) (hn : 35 ≤ n) : ((n : ℝ) + 1) * (0.852 : ℝ) ^ n ≤ 3 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hn' : (35 : ℝ) ≤ n := by exact_mod_cast hn
    rw [pow_succ]; push_cast
    nlinarith [pow_pos (show (0 : ℝ) < 0.852 by norm_num) n]

private theorem p244c_d (B Y : ℝ) :
    ((kappa B Y : ℝ) + 1) * Kexc B Y * (0.71 : ℝ) ^ kappa B Y ≤ 1 / 100 := by
  have hk := p244c_kappa_ge B Y
  have hK1 : 1 ≤ Kplus B Y := le_max_right _ _
  have hKK : Kexc B Y ≤ Kplus B Y := le_max_left _ _
  have hceil : 6 * Real.log (300 * Kplus B Y) ≤ (kappa B Y : ℝ) := Nat.le_ceil _
  have hlog : Real.log (300 * Kplus B Y) ≤ (kappa B Y : ℝ) / 6 := by linarith
  have h1 : 300 * Kplus B Y ≤ Real.exp ((kappa B Y : ℝ) / 6) :=
    (Real.log_le_iff_le_exp (by positivity)).1 hlog
  have h2 : Real.exp (1 / 6) ≤ 6 / 5 := by
    have := Real.exp_bound_div_one_sub_of_interval' (x := 1 / 6) (by norm_num) (by norm_num)
    norm_num at this
    linarith
  have h3 : Real.exp ((kappa B Y : ℝ) / 6) = Real.exp (1 / 6) ^ kappa B Y := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have h4 : Real.exp (1 / 6) ^ kappa B Y ≤ (6 / 5 : ℝ) ^ kappa B Y :=
    pow_le_pow_left₀ (Real.exp_pos _).le h2 _
  have hpow := p244c_poly_bound (kappa B Y) hk
  have hK : Kexc B Y ≤ (6 / 5 : ℝ) ^ kappa B Y / 300 := by linarith
  have hq : (0 : ℝ) ≤ 0.71 ^ kappa B Y := by positivity
  have hk0 : (0 : ℝ) ≤ (kappa B Y : ℝ) + 1 := by positivity
  calc ((kappa B Y : ℝ) + 1) * Kexc B Y * (0.71 : ℝ) ^ kappa B Y
      ≤ ((kappa B Y : ℝ) + 1) * ((6 / 5 : ℝ) ^ kappa B Y / 300) * (0.71 : ℝ) ^ kappa B Y := by
        gcongr
    _ = ((kappa B Y : ℝ) + 1) * (0.852 : ℝ) ^ kappa B Y / 300 := by
        rw [show (0.852 : ℝ) = 6 / 5 * 0.71 by norm_num, mul_pow]; ring
    _ ≤ 1 / 100 := by linarith


private theorem p244c_e (C₁ X₀ B τ ε Y : ℝ) (hB : 2 < B) (hτ : 0 < τ)
    (hY : Admissible C₁ X₀ B τ ε Y) :
    ∀ m : ℕ, 3 / 4 * Rminus B τ Y ≤ (m : ℝ) → (m : ℝ) ≤ Rplus τ Y →
      40 * Real.exp 2 * ((kappa B Y : ℝ) + 1) * Real.sqrt m * Dmod B Y *
        (3 * etaY B Y) ^ ((m : ℤ) - ⌈(kappa B Y : ℝ) / 2⌉) ≤ 1 := by
  obtain ⟨⟨hX, hγ, hy2, hy⟩, ⟨hN1, hκη⟩, ⟨hU3, hU3b⟩, ⟨hU4a, hU4b, hU4c, hU4d⟩, hU5, hU6⟩ := hY
  have hY16 : 16 ≤ Y := (le_max_right _ _).trans hX
  have hYpos : 0 < Y := by linarith
  have hlpos : 0 < Real.log Y := Real.log_pos (by linarith)
  have hkap35 : (35 : ℝ) ≤ kappa B Y := by exact_mod_cast p244c_kappa_ge B Y
  have hη : etaY B Y = Real.exp (-(gammaB B * Real.log Y)) := p244c_eta B Y hYpos
  have hlog3 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
  have hs : 0 < gammaB B * Real.log Y - Real.log 3 := by linarith
  have h3η : 3 * etaY B Y = Real.exp (-(gammaB B * Real.log Y - Real.log 3)) := by
    rw [hη, show -(gammaB B * Real.log Y - Real.log 3) = Real.log 3 + -(gammaB B * Real.log Y)
      by ring, Real.exp_add, Real.exp_log (by norm_num)]
  have hL1 : (1 : ℝ) ≤ Lpool B Y := by exact_mod_cast p244c_L_pos B Y
  have hDpos : 0 < Dmod B Y := by
    unfold Dmod; have : 0 < Y ^ kappa B Y := pow_pos hYpos _; positivity
  have hRp : 0 < Rplus τ Y := Real.rpow_pos_of_pos hlpos _
  intro m hm1 hm2
  have hwpos : 0 < 3 / 4 * Rminus B τ Y - (kappa B Y : ℝ) / 2 - 1 := by linarith
  have hceil : ((⌈(kappa B Y : ℝ) / 2⌉ : ℤ) : ℝ) < (kappa B Y : ℝ) / 2 + 1 := Int.ceil_lt_add_one _
  have hz : 3 / 4 * Rminus B τ Y - (kappa B Y : ℝ) / 2 - 1 <
      (((m : ℤ) - ⌈(kappa B Y : ℝ) / 2⌉ : ℤ) : ℝ) := by push_cast; linarith
  have hz0 : (0 : ℤ) ≤ (m : ℤ) - ⌈(kappa B Y : ℝ) / 2⌉ := by
    have : (0 : ℝ) < (((m : ℤ) - ⌈(kappa B Y : ℝ) / 2⌉ : ℤ) : ℝ) := by linarith
    exact_mod_cast this.le
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hz0
  have hnR : 3 / 4 * Rminus B τ Y - (kappa B Y : ℝ) / 2 - 1 < (n : ℝ) := by
    rw [hn] at hz; exact_mod_cast hz
  rw [hn, zpow_natCast, h3η, ← Real.exp_nat_mul]
  have hA : 0 < 40 * Real.exp 2 * ((kappa B Y : ℝ) + 1) := by positivity
  have hsq : 0 < Real.sqrt (Rplus τ Y) := Real.sqrt_pos.2 hRp
  have hP : 40 * Real.exp 2 * ((kappa B Y : ℝ) + 1) * Real.sqrt (Rplus τ Y) * Dmod B Y ≤
      Real.exp ((3 / 4 * Rminus B τ Y - (kappa B Y : ℝ) / 2 - 1) *
        (gammaB B * Real.log Y - Real.log 3)) := by
    rw [← Real.log_le_iff_le_exp (by positivity)]
    rw [Real.log_mul (by positivity) hDpos.ne', Real.log_mul hA.ne' hsq.ne',
      Real.log_sqrt hRp.le]
    linarith
  have hexp : Real.exp ((n : ℝ) * -(gammaB B * Real.log Y - Real.log 3)) ≤
      Real.exp (-((3 / 4 * Rminus B τ Y - (kappa B Y : ℝ) / 2 - 1) *
        (gammaB B * Real.log Y - Real.log 3))) := by
    apply Real.exp_le_exp.2
    nlinarith
  have hsqm : Real.sqrt (m : ℝ) ≤ Real.sqrt (Rplus τ Y) := Real.sqrt_le_sqrt hm2
  calc 40 * Real.exp 2 * ((kappa B Y : ℝ) + 1) * Real.sqrt m * Dmod B Y *
        Real.exp ((n : ℝ) * -(gammaB B * Real.log Y - Real.log 3))
      ≤ (40 * Real.exp 2 * ((kappa B Y : ℝ) + 1) * Real.sqrt (Rplus τ Y) * Dmod B Y) *
        Real.exp (-((3 / 4 * Rminus B τ Y - (kappa B Y : ℝ) / 2 - 1) *
          (gammaB B * Real.log Y - Real.log 3))) := by
        gcongr
    _ ≤ Real.exp ((3 / 4 * Rminus B τ Y - (kappa B Y : ℝ) / 2 - 1) *
          (gammaB B * Real.log Y - Real.log 3)) *
        Real.exp (-((3 / 4 * Rminus B τ Y - (kappa B Y : ℝ) / 2 - 1) *
          (gammaB B * Real.log Y - Real.log 3))) := by
        gcongr
    _ = 1 := by rw [← Real.exp_add]; simp

end GP2aLowerHalf

open GP2aLowerHalf

theorem _root_.P2MRelease.sol_GP2aLowerHalf_admissible_consequences (C₁ X₀ B τ ε Y : ℝ) (hB : 2 < B) (hτ : 0 < τ) (hε₀ : 0 < ε)
    (hε₁ : ε < 1 / 2) (Cπ : ℝ) (hCπ : 1 ≤ Cπ)
    (hCheb : ∀ t : ℝ, 2 ≤ t → (Nat.primeCounting ⌊t⌋₊ : ℝ) ≤ Cπ * t / Real.log t)
    (hY : Admissible C₁ X₀ B τ ε Y) :
    ((∀ r : ℕ, r.Prime → Real.sqrt Y < r → smoothY B Y < r) ∧
      ∀ ℓ ∈ (Lpool B Y).primeFactors, (ℓ : ℝ) ≤ smoothY B Y) ∧
    (35 ≤ kappa B Y ∧ etaY B Y ≤ 1 / 4 ∧ Y ≤ Dmod B Y ∧
      Real.log (Dmod B Y) ≤ Cπ * smoothY B Y + (kappa B Y : ℝ) * Real.log Y ∧
      3 / 4 * (Npool B Y : ℝ) ≤ (nPrime B Y : ℝ) ∧ 9 * (kappa B Y : ℝ) ≤ 3 / 4 * (Npool B Y : ℝ)) ∧
    ((∀ p ∈ pool B Y, ABCarmichael.IsAdmissible 1 Set.univ p ∧ Real.sqrt Y < p ∧ (p : ℝ) ≤ Y) ∧
      X₀ ≤ Y ∧ Y ≤ Dmod B Y ∧ 0 < etaY B Y ∧ etaY B Y ≤ 1 / 3 ∧
      10 ^ 4 * C₁ * (Nat.totient 1 : ℝ) *
          (Real.sqrt Y * Real.log Y ^ 2 * Real.log (3 * Dmod B Y * 1)) ≤ etaY B Y ^ 2 * (Npool B Y : ℝ)) ∧
    (((kappa B Y : ℝ) + 1) * Kexc B Y * (0.71 : ℝ) ^ kappa B Y ≤ 1 / 100) ∧
    (∀ m : ℕ, 3 / 4 * Rminus B τ Y ≤ (m : ℝ) → (m : ℝ) ≤ Rplus τ Y →
      40 * Real.exp 2 * ((kappa B Y : ℝ) + 1) * Real.sqrt m * Dmod B Y *
        (3 * etaY B Y) ^ ((m : ℤ) - ⌈(kappa B Y : ℝ) / 2⌉) ≤ 1) := by
  have hE := p244c_e C₁ X₀ B τ ε Y hB hτ hY
  obtain ⟨⟨hX, hγ, hy2, hy⟩, ⟨hN1, hκη⟩, ⟨hU3, hU3b⟩, ⟨hU4a, hU4b, hU4c, hU4d⟩, hU5, hU6⟩ := hY
  have hY16 : 16 ≤ Y := (le_max_right _ _).trans hX
  have hX0 : X₀ ≤ Y := (le_max_left _ _).trans hX
  have hYpos : 0 < Y := by linarith
  have hlpos : 0 < Real.log Y := Real.log_pos (by linarith)
  have hkap35 := p244c_kappa_ge B Y
  have hkapR : (35 : ℝ) ≤ kappa B Y := by exact_mod_cast hkap35
  have hη : etaY B Y = Real.exp (-(gammaB B * Real.log Y)) := p244c_eta B Y hYpos
  have hη_pos : 0 < etaY B Y := by rw [hη]; exact Real.exp_pos _
  have hη_le : etaY B Y ≤ 1 / 4 := by
    rw [hη]
    have h4 : (4 : ℝ) ≤ Real.exp 3 := by have := Real.add_one_le_exp (3 : ℝ); linarith
    calc Real.exp (-(gammaB B * Real.log Y)) ≤ Real.exp (-3) := Real.exp_le_exp.2 (by linarith)
      _ = (Real.exp 3)⁻¹ := Real.exp_neg 3
      _ ≤ 4⁻¹ := inv_anti₀ (by norm_num) h4
      _ = 1 / 4 := by norm_num
  have hN1R : (1 : ℝ) ≤ Npool B Y := by exact_mod_cast hN1
  have hN0 : (0 : ℝ) ≤ Npool B Y := by linarith
  have h3κ : 4 * (3 * (kappa B Y : ℝ)) ≤ Npool B Y := by
    nlinarith [mul_le_mul_of_nonneg_right hη_le hN0]
  have h3κN : 3 * kappa B Y ≤ Npool B Y := by
    have : ((3 * kappa B Y : ℕ) : ℝ) ≤ Npool B Y := by push_cast; linarith
    exact_mod_cast this
  have hnP : (nPrime B Y : ℝ) = (Npool B Y : ℝ) - 3 * (kappa B Y : ℝ) := by
    unfold nPrime; rw [Nat.cast_sub h3κN]; push_cast; ring
  have hL1 : (1 : ℝ) ≤ Lpool B Y := by exact_mod_cast p244c_L_pos B Y
  have hYD : Y ≤ Dmod B Y := by
    unfold Dmod
    have hYk : Y ≤ Y ^ kappa B Y := le_self_pow₀ (by linarith) (by omega)
    have : 0 ≤ Y ^ kappa B Y := by positivity
    nlinarith
  refine ⟨⟨fun r _ hr => lt_trans hy hr, ?_⟩, ⟨hkap35, hη_le, hYD, ?_, ?_, ?_⟩, ⟨?_, hX0, hYD, hη_pos, ?_, ?_⟩,
    p244c_d B Y, hE⟩
  · intro ℓ hℓ
    have hprime := Nat.prime_of_mem_primeFactors hℓ
    have hdvd : ℓ ∣ lcmUpTo (smoothY B Y) := (Nat.dvd_of_mem_primeFactors hℓ).trans (p244c_L_dvd B Y)
    have := (lcmUpTo_facts.1 (smoothY B Y) (by linarith) ℓ hprime.one_lt.le).1 hdvd
    rwa [p244c_ppp_prime ℓ hprime] at this
  · unfold Dmod
    have hYk : (0 : ℝ) < Y ^ kappa B Y := pow_pos hYpos _
    rw [Real.log_mul (by linarith) hYk.ne', Real.log_pow]
    have h1 := lcmUpTo_facts.2.2 Cπ hCπ hCheb (smoothY B Y) hy2
    have h2 : Real.log (Lpool B Y : ℝ) ≤ Real.log (lcmUpTo (smoothY B Y) : ℝ) :=
      Real.log_le_log (by linarith)
        (Nat.cast_le.2 (Nat.le_of_dvd (Nat.lcmUpto_pos _) (p244c_L_dvd B Y)))
    linarith [h1.1, h1.2]
  · rw [hnP]; linarith
  · linarith
  · intro p hp
    obtain ⟨hpp, hs, hle, _⟩ := p244c_mem_pool hp
    exact ⟨⟨hpp, fun h => hpp.one_lt.ne' (Nat.dvd_one.1 h), Set.mem_univ _⟩, hs, hle⟩
  · linarith
  · simp only [Nat.totient_one, Nat.cast_one, mul_one]
    linarith
