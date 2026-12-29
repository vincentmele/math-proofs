/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `GP2aLowerHalf.carmichael_upper_bound`, Prove2Me theorem 3cf7118f-53e0-5c51-87a1-34bb5b20cd75
  https://prove2.me/theorems/3cf7118f-53e0-5c51-87a1-34bb5b20cd75
Submission 074b594e-fb93-43bd-b6f1-738915d7002b by vincentmele,
  submitted 2026-12-27 13:42 UTC, accepted 2026-12-27 13:48 UTC.
Statement by vincentmele, published 2026-12-27 02:20 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 13:48 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_GP2aLowerHalf_carmichael_upper_bound`;
  3 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Theorems.Thm_GP2aLowerHalf_upper_bound_three_classes

open GP2aLowerHalf

namespace P244I

/-- For `a > 0`, `C ≥ 0` and `0 < δ < 1`: `4 + 2L(1 + L)e^{CL^{1−δ}} ≤ e^{aL}` for all large `L`. -/
private theorem eventually_small (a C δ : ℝ) (ha : 0 < a) (hC : 0 ≤ C) (hδ₀ : 0 < δ) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
      4 + 2 * L * (1 + L) * Real.exp (C * L ^ (1 - δ)) ≤ Real.exp (a * L) := by
  set b : ℝ := 2 * C / a + 1 with hbdef
  have hb1 : 1 ≤ b := by
    have : 0 ≤ 2 * C / a := div_nonneg (by linarith) ha.le
    linarith
  refine ⟨max (max (b ^ δ⁻¹) 1) (max (384 / a ^ 3) (3 / a)), le_trans (le_max_right _ _) (le_max_left _ _),
    fun L hL => ?_⟩
  have hL1 : 1 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hLpos : 0 < L := by linarith
  have hLb : b ^ δ⁻¹ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hL384 : 384 / a ^ 3 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hL3 : 3 / a ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  -- (i) `C L^{1−δ} ≤ aL/2`
  have hLδ : b ≤ L ^ δ := by
    have h1 : (b ^ δ⁻¹) ^ δ ≤ L ^ δ := Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) hLb hδ₀.le
    rwa [Real.rpow_inv_rpow (by linarith) hδ₀.ne'] at h1
  have hLδpos : 0 < L ^ δ := Real.rpow_pos_of_pos hLpos δ
  have hsplit : L ^ (1 - δ) = L / L ^ δ := by rw [Real.rpow_sub hLpos, Real.rpow_one]
  have hi : C * L ^ (1 - δ) ≤ a / 2 * L := by
    rw [hsplit]
    have h2 : C * (L / L ^ δ) ≤ C * (L / b) := by
      apply mul_le_mul_of_nonneg_left _ hC
      exact div_le_div_of_nonneg_left hLpos.le (by linarith) hLδ
    refine h2.trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    have : a / 2 * L * b = C * L + a / 2 * L := by
      rw [hbdef]; field_simp
    rw [this]; nlinarith
  -- (ii) `4L(1 + L) ≤ e^{aL/2}`
  have hii : 4 * L * (1 + L) ≤ Real.exp (a / 2 * L) := by
    have h3 := Real.pow_div_factorial_le_exp (x := a / 2 * L) (by positivity) 3
    have h4 : (384 : ℝ) ≤ a ^ 3 * L := by
      rw [div_le_iff₀ (by positivity)] at hL384; linarith
    have h5 : 4 * L * (1 + L) ≤ (a / 2 * L) ^ 3 / (Nat.factorial 3 : ℝ) := by
      norm_num [Nat.factorial]
      nlinarith [mul_le_mul_of_nonneg_left h4 (sq_nonneg L), sq_nonneg L]
    linarith
  -- (iii) `8 ≤ e^{aL}`
  have hiii : 8 ≤ Real.exp (a * L) := by
    have h6 : 3 ≤ a * L := by rw [div_le_iff₀ ha] at hL3; linarith
    have h7 := Real.quadratic_le_exp_of_nonneg (show 0 ≤ a * L by positivity)
    nlinarith
  have hexp : Real.exp (a / 2 * L) * Real.exp (a / 2 * L) = Real.exp (a * L) := by
    rw [← Real.exp_add]; ring_nf
  have hE : Real.exp (C * L ^ (1 - δ)) ≤ Real.exp (a / 2 * L) := Real.exp_le_exp.2 hi
  have hE0 : 0 ≤ Real.exp (C * L ^ (1 - δ)) := (Real.exp_pos _).le
  have hP : 0 ≤ 2 * L * (1 + L) := by positivity
  calc 4 + 2 * L * (1 + L) * Real.exp (C * L ^ (1 - δ))
      ≤ 4 + 2 * L * (1 + L) * Real.exp (a / 2 * L) := by gcongr
    _ ≤ Real.exp (a * L) / 2 + Real.exp (a / 2 * L) / 2 * Real.exp (a / 2 * L) := by
        have : 2 * L * (1 + L) ≤ Real.exp (a / 2 * L) / 2 := by linarith
        have hpos := (Real.exp_pos (a / 2 * L)).le
        nlinarith
    _ = Real.exp (a * L) := by rw [← hexp]; ring

/-- `ν_k(x) > 0` forces `k ≥ 1`. -/
private theorem one_le_of_nu_pos {k : ℕ} {x : ℝ} (h : 0 < nu k x) : 1 ≤ k := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk; simp [nu] at h
  · exact hk

/-- `k = (log x)^{ν_k(x)}` once `log x > 1` and `k ≥ 1`. -/
private theorem k_eq_rpow {k : ℕ} {x : ℝ} (hk : 1 ≤ k) (hL : 1 < Real.log x) :
    (k : ℝ) = Real.log x ^ nu k x := by
  have hL0 : 0 < Real.log x := by linarith
  have hLL : 0 < Real.log (Real.log x) := Real.log_pos hL
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  rw [Real.rpow_def_of_pos hL0, nu, mul_div_cancel₀ _ hLL.ne', Real.exp_log hk0]

end P244I

open P244I in
theorem _root_.P2MRelease.sol_GP2aLowerHalf_carmichael_upper_bound :
    (∀ I : Set ℝ, IsCompact I → I ⊆ Set.Ioo 0 1 → ∀ ε : ℝ, 0 < ε →
      ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x → ∀ k : ℕ, nu k x ∈ I →
        carmichaelCount k x ≤ x ^ (2 / (3 - nu k x) + ε)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ c x₀ : ℝ, 0 < c ∧ ∀ x : ℝ, x₀ ≤ x → ∀ k : ℕ, 3 ≤ k →
      (k : ℝ) ≤ Real.log x ^ c → carmichaelCount k x ≤ x ^ (2 / 3 + ε)) := by
  obtain ⟨c, hcpos, hcbdd, hbound⟩ := GP2aLowerHalf.upper_bound_three_classes
  constructor
  · intro I hI hIsub ε hε
    rcases I.eq_empty_or_nonempty with hIe | hIne
    · exact ⟨0, fun x _ k hk => by rw [hIe] at hk; exact absurd hk (Set.notMem_empty _)⟩
    obtain ⟨νp, hνpI, hνp⟩ := hI.exists_isGreatest hIne
    obtain ⟨νm, hνmI, hνm⟩ := hI.exists_isLeast hIne
    have hνp1 : νp < 1 := (hIsub hνpI).2
    have hνm0 : 0 < νm := (hIsub hνmI).1
    obtain ⟨ε', hε'pos, hε'le, hε'lt⟩ : ∃ ε' : ℝ, 0 < ε' ∧ ε' ≤ ε / 2 ∧ νp + ε' < 1 :=
      ⟨min (ε / 2) ((1 - νp) / 2), lt_min (by linarith) (by linarith), min_le_left _ _,
        by have := min_le_right (ε / 2) ((1 - νp) / 2); linarith⟩
    have hK : Set.Icc (νm + ε') (νp + ε') ⊆ Set.Ioo 0 1 :=
      fun σ hσ => ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
    obtain ⟨Cm, hCm⟩ := hcbdd _ hK isCompact_Icc
    obtain ⟨L₀, hL₀1, hL₀⟩ :=
      eventually_small (ε / 2) (max Cm 0) ε' (by linarith) (le_max_right _ _) hε'pos
    refine ⟨max (max 3 (Real.exp (L₀ + 1))) ((2 : ℝ) ^ (3 / (1 - νp))), fun x hx k hk => ?_⟩
    have hx3 : 3 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
    have hx0 : 0 < x := by linarith
    have hx1 : 1 ≤ x := by linarith
    have hxe : Real.exp (L₀ + 1) ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
    have hx2 : (2 : ℝ) ^ (3 / (1 - νp)) ≤ x := le_trans (le_max_right _ _) hx
    obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = Real.log x := ⟨_, rfl⟩
    have hLL₀ : L₀ + 1 ≤ L := by rw [hLdef, Real.le_log_iff_exp_le hx0]; exact hxe
    have hL1 : 1 < L := by linarith
    have hLpos : 0 < L := by linarith
    obtain ⟨ν, hνdef⟩ : ∃ ν : ℝ, ν = nu k x := ⟨_, rfl⟩
    rw [← hνdef] at hk ⊢
    have hν0 : 0 < ν := (hIsub hk).1
    have hν1 : ν < 1 := (hIsub hk).2
    have hνle : ν ≤ νp := hνp hk
    have hνge : νm ≤ ν := hνm hk
    have hk1 : 1 ≤ k := one_le_of_nu_pos (hνdef ▸ hν0)
    have hkL : (k : ℝ) = L ^ ν := by rw [hLdef, hνdef]; exact k_eq_rpow hk1 (hLdef ▸ hL1)
    -- the parameters of the proof of Theorem 1.9
    have h3ν : 0 < 3 - ν := by linarith
    have h3ν' : 3 - ν ≠ 0 := h3ν.ne'
    have hνp1' : 1 - νp ≠ 0 := (sub_pos.2 hνp1).ne'
    obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = (1 - ν) / (3 - ν) := ⟨_, rfl⟩
    obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = (1 + ν) / (3 - ν) := ⟨_, rfl⟩
    obtain ⟨σ, hσdef⟩ : ∃ σ : ℝ, σ = ν + ε' := ⟨_, rfl⟩
    obtain ⟨E, hEdef⟩ : ∃ E : ℝ, E = 2 / (3 - ν) := ⟨_, rfl⟩
    have hs : 0 < s := by rw [hsdef]; exact div_pos (by linarith) h3ν
    have ht : 0 < t := by rw [htdef]; exact div_pos (by linarith) h3ν
    have hts : t + s = E := by rw [htdef, hsdef, hEdef]; field_simp; ring
    have hE1 : E ≤ 1 := by rw [hEdef, div_le_one h3ν]; linarith
    have hts1 : t + s ≤ 1 := by rw [hts]; exact hE1
    have h1s : 1 - s = E := by rw [hsdef, hEdef]; field_simp; ring
    have htE : t ≤ E := by rw [htdef, hEdef]; exact div_le_div_of_nonneg_right (by linarith) h3ν.le
    have hexp : 1 - t + σ * (t + s) = E + ε' * E := by
      rw [hts, hσdef, htdef, hEdef]; field_simp; ring
    have hσ : σ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by rw [hσdef]; linarith, by rw [hσdef]; linarith⟩
    have hσK : σ ∈ Set.Icc (νm + ε') (νp + ε') := ⟨by rw [hσdef]; linarith, by rw [hσdef]; linarith⟩
    have hcσ : c σ ≤ max Cm 0 := le_trans (hCm ⟨σ, hσK, rfl⟩) (le_max_left _ _)
    -- `2 ≤ x^s`
    have hs' : (1 - νp) / 3 ≤ s := by
      rw [hsdef, div_le_div_iff₀ (by norm_num) h3ν]
      nlinarith [mul_nonneg (sub_nonneg.2 hνle) (by linarith : (0 : ℝ) ≤ 2 + νp),
        mul_nonneg (by linarith : (0 : ℝ) ≤ νp) (sub_nonneg.2 hνp1.le)]
    have hxs : 2 ≤ x ^ s := by
      have h1 : ((2 : ℝ) ^ (3 / (1 - νp))) ^ ((1 - νp) / 3) = 2 := by
        rw [← Real.rpow_mul (by norm_num), show 3 / (1 - νp) * ((1 - νp) / 3) = 1 by field_simp]
        simp
      calc (2 : ℝ) = ((2 : ℝ) ^ (3 / (1 - νp))) ^ ((1 - νp) / 3) := h1.symm
        _ ≤ x ^ ((1 - νp) / 3) := Real.rpow_le_rpow (by positivity) hx2 (by linarith)
        _ ≤ x ^ s := Real.rpow_le_rpow_of_exponent_le hx1 hs'
    have hB := hbound σ hσ x hx3 k hk1 s t hs ht hts1 hxs
    rw [← hLdef] at hB
    -- `k L^{1−σ} = L^{1−ε'}`
    have hkL' : (k : ℝ) * L ^ (1 - σ) = L ^ (1 - ε') := by
      rw [hkL, ← Real.rpow_add hLpos, hσdef]; congr 1; ring
    have hexpo : c σ * k * L ^ (1 - σ) ≤ max Cm 0 * L ^ (1 - ε') := by
      rw [mul_assoc, hkL']
      exact mul_le_mul_of_nonneg_right hcσ (Real.rpow_nonneg hLpos.le _)
    have hk2 : (k : ℝ) + 1 ≤ 2 * L := by
      have : (k : ℝ) ≤ L := by
        rw [hkL]
        calc L ^ ν ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1.le hν1.le
          _ = L := Real.rpow_one L
      linarith
    have hxE : x ^ E ≤ x ^ (E + ε') := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have hxt : x ^ t ≤ x ^ (E + ε') := le_trans (Real.rpow_le_rpow_of_exponent_le hx1 htE) hxE
    have hx1s : x ^ (1 - s) ≤ x ^ (E + ε') := by rw [h1s]; exact hxE
    have hxts : x ^ (t + s) ≤ x ^ (E + ε') := by rw [hts]; exact hxE
    have hxlast : x ^ (1 - t + σ * (t + s)) ≤ x ^ (E + ε') := by
      rw [hexp]; apply Real.rpow_le_rpow_of_exponent_le hx1
      nlinarith [mul_nonneg hε'pos.le (sub_nonneg.2 hE1)]
    have hxEpos : 0 < x ^ (E + ε') := Real.rpow_pos_of_pos hx0 _
    have hfac : ((k : ℝ) + 1) * (1 + L) * x ^ (1 - t + σ * (t + s)) * Real.exp (c σ * k * L ^ (1 - σ)) ≤
        2 * L * (1 + L) * Real.exp (max Cm 0 * L ^ (1 - ε')) * x ^ (E + ε') := by
      have e1 : Real.exp (c σ * k * L ^ (1 - σ)) ≤ Real.exp (max Cm 0 * L ^ (1 - ε')) :=
        Real.exp_le_exp.2 hexpo
      have hL1' : 0 ≤ 1 + L := by linarith
      have h2L : 0 ≤ 2 * L := by linarith
      have hxa : 0 ≤ x ^ (1 - t + σ * (t + s)) := (Real.rpow_pos_of_pos hx0 _).le
      calc ((k : ℝ) + 1) * (1 + L) * x ^ (1 - t + σ * (t + s)) * Real.exp (c σ * k * L ^ (1 - σ))
          ≤ (2 * L) * (1 + L) * x ^ (E + ε') * Real.exp (max Cm 0 * L ^ (1 - ε')) :=
            mul_le_mul (mul_le_mul (mul_le_mul hk2 le_rfl hL1' h2L) hxlast hxa (mul_nonneg h2L hL1'))
              e1 (Real.exp_pos _).le (mul_nonneg (mul_nonneg h2L hL1') hxEpos.le)
        _ = 2 * L * (1 + L) * Real.exp (max Cm 0 * L ^ (1 - ε')) * x ^ (E + ε') := by ring
    have hsmall := hL₀ L (by linarith)
    have hxε2 : Real.exp (ε / 2 * L) = x ^ (ε / 2) := by
      rw [Real.rpow_def_of_pos hx0, hLdef]; ring_nf
    have hsum : carmichaelCount k x ≤
        (4 + 2 * L * (1 + L) * Real.exp (max Cm 0 * L ^ (1 - ε'))) * x ^ (E + ε') := by
      have hexpand : (4 + 2 * L * (1 + L) * Real.exp (max Cm 0 * L ^ (1 - ε'))) * x ^ (E + ε') =
          4 * x ^ (E + ε') + 2 * L * (1 + L) * Real.exp (max Cm 0 * L ^ (1 - ε')) * x ^ (E + ε') := by ring
      rw [hexpand]; linarith [hB, hxt, hx1s, hxts, hfac]
    calc carmichaelCount k x
        ≤ (4 + 2 * L * (1 + L) * Real.exp (max Cm 0 * L ^ (1 - ε'))) * x ^ (E + ε') := hsum
      _ ≤ Real.exp (ε / 2 * L) * x ^ (E + ε') := mul_le_mul_of_nonneg_right hsmall hxEpos.le
      _ = x ^ (E + ε' + ε / 2) := by rw [hxε2, ← Real.rpow_add hx0]; congr 1; ring
      _ ≤ x ^ (2 / (3 - ν) + ε) := by
          apply Real.rpow_le_rpow_of_exponent_le hx1
          rw [← hEdef]; linarith
  · intro ε hε
    obtain ⟨σ, hσ0, hσε, hσ1⟩ : ∃ σ : ℝ, 0 < σ ∧ σ ≤ ε ∧ σ < 1 :=
      ⟨min ε (1 / 2), lt_min hε (by norm_num), min_le_left _ _,
        lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
    have hσI : σ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hσ0, hσ1⟩
    obtain ⟨L₀, hL₀1, hL₀⟩ :=
      eventually_small (ε / 3) (max (c σ) 0) (σ / 2) (by linarith) (le_max_right _ _) (by linarith)
    refine ⟨σ / 2, max 8 (Real.exp (L₀ + 1)), by linarith, fun x hx k hk3 hkc => ?_⟩
    have hx8 : 8 ≤ x := le_trans (le_max_left _ _) hx
    have hx0 : 0 < x := by linarith
    have hx1 : 1 ≤ x := by linarith
    have hxe : Real.exp (L₀ + 1) ≤ x := le_trans (le_max_right _ _) hx
    obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = Real.log x := ⟨_, rfl⟩
    rw [← hLdef] at hkc
    have hLL₀ : L₀ + 1 ≤ L := by rw [hLdef, Real.le_log_iff_exp_le hx0]; exact hxe
    have hL1 : 1 < L := by linarith
    have hLpos : 0 < L := by linarith
    have hk1 : 1 ≤ k := by omega
    have hxs : 2 ≤ x ^ (1 / 3 : ℝ) := by
      have h8 : ((8 : ℝ) ^ (1 / 3 : ℝ)) = 2 := by
        rw [show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
      calc (2 : ℝ) = (8 : ℝ) ^ (1 / 3 : ℝ) := h8.symm
        _ ≤ x ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by norm_num) hx8 (by norm_num)
    have hB := hbound σ hσI x (by linarith) k hk1 (1 / 3) (1 / 3) (by norm_num) (by norm_num)
      (by norm_num) hxs
    rw [← hLdef] at hB
    have hkL : (k : ℝ) * L ^ (1 - σ) ≤ L ^ (1 - σ / 2) := by
      calc (k : ℝ) * L ^ (1 - σ) ≤ L ^ (σ / 2) * L ^ (1 - σ) :=
            mul_le_mul_of_nonneg_right hkc (Real.rpow_nonneg hLpos.le _)
        _ = L ^ (1 - σ / 2) := by rw [← Real.rpow_add hLpos]; congr 1; ring
    have hexpo : c σ * k * L ^ (1 - σ) ≤ max (c σ) 0 * L ^ (1 - σ / 2) := by
      rw [mul_assoc]
      calc c σ * ((k : ℝ) * L ^ (1 - σ)) ≤ c σ * L ^ (1 - σ / 2) :=
            mul_le_mul_of_nonneg_left hkL (hcpos σ hσI).le
        _ ≤ max (c σ) 0 * L ^ (1 - σ / 2) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hLpos.le _)
    have hk2 : (k : ℝ) + 1 ≤ 2 * L := by
      have : (k : ℝ) ≤ L := by
        calc (k : ℝ) ≤ L ^ (σ / 2) := hkc
          _ ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1.le (by linarith)
          _ = L := Real.rpow_one L
      linarith
    obtain ⟨F, hFdef⟩ : ∃ F : ℝ, F = 2 / 3 + 2 * σ / 3 := ⟨_, rfl⟩
    have hx13 : x ^ (1 / 3 : ℝ) ≤ x ^ F :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by rw [hFdef]; linarith)
    have hx23 : x ^ (1 - 1 / 3 : ℝ) ≤ x ^ F :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by rw [hFdef]; linarith)
    have hx23' : x ^ (1 / 3 + 1 / 3 : ℝ) ≤ x ^ F :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by rw [hFdef]; linarith)
    have hlast : x ^ (1 - 1 / 3 + σ * (1 / 3 + 1 / 3) : ℝ) = x ^ F := by rw [hFdef]; congr 1; ring
    have hsmall := hL₀ L (by linarith)
    have hxε3 : Real.exp (ε / 3 * L) = x ^ (ε / 3) := by
      rw [Real.rpow_def_of_pos hx0, hLdef]; ring_nf
    have e1 : Real.exp (c σ * k * L ^ (1 - σ)) ≤ Real.exp (max (c σ) 0 * L ^ (1 - σ / 2)) :=
      Real.exp_le_exp.2 hexpo
    have hxFpos : 0 < x ^ F := Real.rpow_pos_of_pos hx0 _
    have hfac : ((k : ℝ) + 1) * (1 + L) * x ^ (1 - 1 / 3 + σ * (1 / 3 + 1 / 3) : ℝ) *
          Real.exp (c σ * k * L ^ (1 - σ)) ≤
        2 * L * (1 + L) * Real.exp (max (c σ) 0 * L ^ (1 - σ / 2)) * x ^ F := by
      rw [hlast]
      have hL1' : 0 ≤ 1 + L := by linarith
      have h2L : 0 ≤ 2 * L := by linarith
      calc ((k : ℝ) + 1) * (1 + L) * x ^ F * Real.exp (c σ * k * L ^ (1 - σ))
          ≤ (2 * L) * (1 + L) * x ^ F * Real.exp (max (c σ) 0 * L ^ (1 - σ / 2)) :=
            mul_le_mul (mul_le_mul (mul_le_mul hk2 le_rfl hL1' h2L) le_rfl hxFpos.le (mul_nonneg h2L hL1'))
              e1 (Real.exp_pos _).le (mul_nonneg (mul_nonneg h2L hL1') hxFpos.le)
        _ = 2 * L * (1 + L) * Real.exp (max (c σ) 0 * L ^ (1 - σ / 2)) * x ^ F := by ring
    have hsum : carmichaelCount k x ≤
        (4 + 2 * L * (1 + L) * Real.exp (max (c σ) 0 * L ^ (1 - σ / 2))) * x ^ F := by
      have hexpand : (4 + 2 * L * (1 + L) * Real.exp (max (c σ) 0 * L ^ (1 - σ / 2))) * x ^ F =
          4 * x ^ F + 2 * L * (1 + L) * Real.exp (max (c σ) 0 * L ^ (1 - σ / 2)) * x ^ F := by ring
      rw [hexpand]; linarith [hB, hx13, hx23, hx23', hfac]
    calc carmichaelCount k x
        ≤ (4 + 2 * L * (1 + L) * Real.exp (max (c σ) 0 * L ^ (1 - σ / 2))) * x ^ F := hsum
      _ ≤ Real.exp (ε / 3 * L) * x ^ F := mul_le_mul_of_nonneg_right hsmall hxFpos.le
      _ = x ^ (F + ε / 3) := by rw [hxε3, ← Real.rpow_add hx0]; congr 1; ring
      _ ≤ x ^ (2 / 3 + ε) := by
          apply Real.rpow_le_rpow_of_exponent_le hx1
          rw [hFdef]; linarith
