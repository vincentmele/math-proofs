/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `GP2aLowerHalf.one_scale_level`, Prove2Me theorem 19c94f41-dfef-549a-bec1-c2ddb503c490
  https://prove2.me/theorems/19c94f41-dfef-549a-bec1-c2ddb503c490
Submission 06ff263f-c802-40a8-9d09-848137751664 by vincentmele,
  submitted 2026-12-27 13:55 UTC, accepted 2026-12-27 13:59 UTC.
Statement by vincentmele, published 2026-12-27 02:24 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 13:59 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_GP2aLowerHalf_one_scale_level`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2
import Theorems.Thm_GP2aLowerHalf_p244f_scale_count

namespace GP2aLowerHalf

/-- An element of `𝒩_k(Y)` with `k ≥ 2` is a Carmichael number with exactly `k` prime factors, at most `Y^k`. -/
private theorem p244d_omega_le_count (Y x : ℝ) (k : ℕ) (hk : 2 ≤ k) (hx : Y ^ k ≤ x) :
    ((ABCarmichaelOmega.exactOmegaSet 1 1 1 1 1 Y k).ncard : ℝ) ≤ carmichaelCount k x := by
  unfold carmichaelCount
  have hfin : {n : ℕ | ABCarmichael.IsABCarmichael 1 1 n ∧ n.primeFactors.card = k ∧ (n : ℝ) ≤ x}.Finite := by
    refine (Finset.Iic ⌊x⌋₊).finite_toSet.subset ?_
    intro n hn
    simp only [Finset.coe_Iic, Set.mem_Iic]
    exact Nat.le_floor hn.2.2
  have hsub : ABCarmichaelOmega.exactOmegaSet 1 1 1 1 1 Y k ⊆
      {n : ℕ | ABCarmichael.IsABCarmichael 1 1 n ∧ n.primeFactors.card = k ∧ (n : ℝ) ≤ x} := by
    intro n hn
    obtain ⟨hsq, hcard, hp⟩ := hn
    have hn0 : n ≠ 0 := hsq.ne_zero
    have hn1 : n ≠ 1 := by
      rintro rfl
      simp at hcard
      omega
    refine ⟨⟨Nat.one_lt_iff_ne_zero_and_ne_one.2 ⟨hn0, hn1⟩, ?_, hsq, ?_, ?_⟩, hcard, ?_⟩
    · intro h
      rw [h.primeFactors] at hcard
      simp at hcard
      omega
    · exact_mod_cast hn1
    · intro p hpm
      have h := (hp p hpm).2.2.2
      simp only [Nat.lcm_one_left, one_mul, Nat.cast_one] at h
      exact Int.natAbs_dvd.mp h
    · have hprod : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) := by
        conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq]
        push_cast; rfl
      rw [hprod]
      calc ∏ p ∈ n.primeFactors, (p : ℝ) ≤ ∏ _p ∈ n.primeFactors, Y :=
            Finset.prod_le_prod (fun p _ => Nat.cast_nonneg p) (fun p hpm => (hp p hpm).2.1)
        _ = Y ^ k := by rw [Finset.prod_const, hcard]
        _ ≤ x := hx
  exact_mod_cast Set.ncard_le_ncard hsub hfin

end GP2aLowerHalf

open GP2aLowerHalf

theorem _root_.P2MRelease.sol_GP2aLowerHalf_one_scale_level (hGRH : ABCarmichael.GRHStatement) (θ B : ℝ) (hθ₀ : 1 / 2 < θ) (hθ₁ : θ < 1)
    (hB : 1 < B) (hθB : 1 / 2 < θ * (1 - 1 / B)) (hAP : APStarB θ B)
    (I : Set ℝ) (hI : IsCompact I) (hIsub : I ⊆ Set.Ioo (1 - 1 / B) 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x → ∀ k : ℕ, nu k x ∈ I →
      x ^ (θ * (1 - 1 / B) - ε) ≤ carmichaelCount k x := by
  by_cases hne : I.Nonempty
  swap
  · exact ⟨0, fun x _ k hk => absurd ⟨_, hk⟩ hne⟩
  have hB0 : 0 < B := by linarith
  have hB1 : 1 / B < 1 := by rw [div_lt_one hB0]; exact hB
  set νm := sInf I with hνm
  set νp := sSup I with hνp
  have hνmI : νm ∈ I := hI.sInf_mem hne
  have hνpI : νp ∈ I := hI.sSup_mem hne
  have hlow : ∀ ν ∈ I, νm ≤ ν := fun ν hν => csInf_le hI.bddBelow hν
  have hup : ∀ ν ∈ I, ν ≤ νp := fun ν hν => le_csSup hI.bddAbove hν
  have hνm1 : 1 - 1 / B < νm := (hIsub hνmI).1
  have hνp1 : νp < 1 := (hIsub hνpI).2
  have hmp : νm ≤ νp := hlow νp hνpI
  have hνm0 : 0 < νm := by linarith
  have hνp0 : 0 < νp := by linarith
  have h1m : 0 < 1 - νm := by linarith
  have h1p : 0 < 1 - νp := by linarith
  -- the exponents of the range of `k`
  set a : ℝ := νm / (1 - νm) with ha
  set a' : ℝ := νp / (1 - νp) with ha'
  have haB : B - 1 < a := by
    rw [ha, lt_div_iff₀ h1m]
    have : 1 - νm < 1 / B := by linarith
    rw [lt_div_iff₀ hB0] at this
    linarith only [this]
  have haa' : a ≤ a' := by
    rw [ha, ha', div_le_div_iff₀ h1m h1p]
    linarith only [hmp]
  have hamul : a * (1 - νm) = νm := by rw [ha]; field_simp
  have ha'mul : a' * (1 - νp) = νp := by rw [ha']; field_simp
  have ha0 : 0 ≤ a := div_nonneg hνm0.le h1m.le
  have ha'0 : 0 ≤ a' := div_nonneg hνp0.le h1p.le
  obtain ⟨Ys, hYs⟩ := p244f_scale_count hGRH θ B hθ₀ hθ₁ hB hθB hAP a a' haB haa' ε hε
  set c : ℝ := max (Real.log (max Ys 1)) 1 with hc
  have hc1 : 1 ≤ c := le_max_right _ _
  have hc0 : 0 < c := by linarith
  have hcl : Real.log (max Ys 1) ≤ c := le_max_left _ _
  set s1 : ℝ := max (max (Real.log c / (1 - νp)) (Real.log 2 / νm)) 1 with hs1
  have hs1a : Real.log c / (1 - νp) ≤ s1 := le_trans (le_max_left _ _) (le_max_left _ _)
  have hs1b : Real.log 2 / νm ≤ s1 := le_trans (le_max_right _ _) (le_max_left _ _)
  have hs1c : 1 ≤ s1 := le_max_right _ _
  refine ⟨Real.exp (Real.exp s1), fun x hx k hk => ?_⟩
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  set t : ℝ := Real.log x with ht
  have htl : Real.exp s1 ≤ t := (Real.le_log_iff_exp_le hxpos).2 hx
  have htpos : 0 < t := lt_of_lt_of_le (Real.exp_pos _) htl
  set s : ℝ := Real.log t with hs
  have hsl : s1 ≤ s := (Real.le_log_iff_exp_le htpos).2 htl
  have hspos : 0 < s := by linarith
  set ν : ℝ := nu k x with hν
  have hνI : ν ∈ I := hk
  have hνm' : νm ≤ ν := hlow ν hνI
  have hνp' : ν ≤ νp := hup ν hνI
  have hν0 : 0 < ν := by linarith
  have hlogk : Real.log (k : ℝ) = ν * s := by
    have : ν = Real.log (k : ℝ) / s := rfl
    rw [this]; field_simp
  have hk0 : (k : ℝ) ≠ 0 := by
    intro h
    rw [h, Real.log_zero] at hlogk
    have : 0 < ν * s := mul_pos hν0 hspos
    linarith
  have hkpos : 0 < (k : ℝ) := lt_of_le_of_ne (Nat.cast_nonneg k) (Ne.symm hk0)
  have hkexp : (k : ℝ) = Real.exp (ν * s) := by rw [← hlogk, Real.exp_log hkpos]
  have hk2R : (2 : ℝ) ≤ k := by
    rw [hkexp]
    have h : Real.log 2 ≤ ν * s := by
      have h1 : Real.log 2 ≤ νm * s := by
        have := hs1b.trans hsl
        rwa [div_le_iff₀ hνm0, mul_comm] at this
      nlinarith
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (ν * s) := Real.exp_le_exp.2 h
  have hk2 : 2 ≤ k := by exact_mod_cast hk2R
  -- the scale `Y := x ^ (1/k)`
  set Y : ℝ := Real.exp (t / k) with hY
  have hlogY : Real.log Y = t / k := Real.log_exp _
  have hlamexp : t / k = Real.exp ((1 - ν) * s) := by
    have ht' : t = Real.exp s := (Real.exp_log htpos).symm
    rw [hkexp]
    conv_lhs => rw [ht']
    rw [← Real.exp_sub]; congr 1; ring
  have hlampos : 0 < t / k := div_pos htpos hkpos
  have hloglam : Real.log (t / k) = (1 - ν) * s := by rw [hlamexp, Real.log_exp]
  have hlamc : c ≤ t / k := by
    have h : Real.log c ≤ (1 - ν) * s := by
      have h1 : Real.log c ≤ (1 - νp) * s := by
        have := hs1a.trans hsl
        rwa [div_le_iff₀ h1p, mul_comm] at this
      nlinarith
    calc c = Real.exp (Real.log c) := (Real.exp_log hc0).symm
      _ ≤ Real.exp ((1 - ν) * s) := Real.exp_le_exp.2 h
      _ = t / k := hlamexp.symm
  have hYYs : Ys ≤ Y := by
    have hpos : 0 < max Ys 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    calc Ys ≤ max Ys 1 := le_max_left _ _
      _ = Real.exp (Real.log (max Ys 1)) := (Real.exp_log hpos).symm
      _ ≤ Real.exp (t / k) := Real.exp_le_exp.2 (hcl.trans hlamc)
  have hR1 : Real.log Y ^ a ≤ (k : ℝ) := by
    rw [hlogY, Real.rpow_def_of_pos hlampos, hloglam, hkexp]
    apply Real.exp_le_exp.2
    have h : (1 - ν) * a ≤ ν := by
      have h2 : (1 - ν) ≤ (1 - νm) := by linarith
      have h4 := mul_le_mul_of_nonneg_right h2 ha0
      linarith only [h4, hamul, hνm']
    have h6 := mul_le_mul_of_nonneg_right h hspos.le
    linarith
  have hR2 : (k : ℝ) ≤ Real.log Y ^ a' := by
    rw [hlogY, Real.rpow_def_of_pos hlampos, hloglam, hkexp]
    apply Real.exp_le_exp.2
    have h : ν ≤ (1 - ν) * a' := by
      have h2 : (1 - νp) ≤ (1 - ν) := by linarith
      have h4 := mul_le_mul_of_nonneg_right h2 ha'0
      linarith only [h4, ha'mul, hνp']
    have h6 := mul_le_mul_of_nonneg_right h hspos.le
    linarith
  have hcount := hYs Y hYYs k hR1 hR2
  have hYk : Y ^ k = x := by
    rw [hY, ← Real.exp_nat_mul]
    have : (k : ℝ) * (t / k) = t := by field_simp
    rw [this, ht, Real.exp_log hxpos]
  have hpow : Y ^ ((θ * (1 - 1 / B) - ε) * (k : ℝ)) = x ^ (θ * (1 - 1 / B) - ε) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.rpow_def_of_pos hxpos, hlogY, ← ht]
    congr 1; field_simp
  rw [hpow] at hcount
  exact hcount.trans (p244d_omega_le_count Y x k hk2 hYk.le)
