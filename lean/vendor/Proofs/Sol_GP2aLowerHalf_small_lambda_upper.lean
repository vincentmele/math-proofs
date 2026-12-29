/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `GP2aLowerHalf.small_lambda_upper`, Prove2Me theorem e3cf9b60-ed7e-547d-964b-05ee68335ce5
  https://prove2.me/theorems/e3cf9b60-ed7e-547d-964b-05ee68335ce5
Submission b9ce84d5-33f8-4fd4-a987-7a18961a6ca4 by vincentmele,
  submitted 2026-12-27 13:35 UTC, accepted 2026-12-27 13:38 UTC.
Statement by vincentmele, published 2026-12-27 02:26 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 13:38 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_GP2aLowerHalf_small_lambda_upper`;
  4 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2
import Theorems.Thm_GP2aLowerHalf_rankin_lambda_sum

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

private lemma carmLambda_pos (m : ℕ) : 0 < carmLambda m := by
  unfold carmLambda
  apply Nat.pos_of_ne_zero
  intro h
  rw [Finset.lcm_eq_zero_iff] at h
  obtain ⟨p, hp, h0⟩ := h
  have h2 := (Nat.prime_of_mem_primeFactors (Finset.mem_coe.1 hp)).two_le
  have h0' : p - 1 = 0 := h0
  omega

end P244I

open P244I in
theorem _root_.P2MRelease.sol_GP2aLowerHalf_small_lambda_upper (β : ℝ) (hβ : 0 < β)
    (I : Set ℝ) (hI : IsCompact I) (hIsub : I ⊆ Set.Ioo 0 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x → ∀ k : ℕ, nu k x ∈ I →
      carmichaelCountFlat k x β ≤ x ^ (nu k x + β + ε) := by
  obtain ⟨c, hcpos, hcbdd, hrank⟩ := GP2aLowerHalf.rankin_lambda_sum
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
  refine ⟨max 3 (Real.exp (L₀ + 1)), fun x hx k hk => ?_⟩
  have hx3 : 3 ≤ x := le_trans (le_max_left _ _) hx
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hxe : Real.exp (L₀ + 1) ≤ x := le_trans (le_max_right _ _) hx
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
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℝ, σ = ν + ε' := ⟨_, rfl⟩
  have hσ : σ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by rw [hσdef]; linarith, by rw [hσdef]; linarith⟩
  have hσK : σ ∈ Set.Icc (νm + ε') (νp + ε') := ⟨by rw [hσdef]; linarith, by rw [hσdef]; linarith⟩
  have hcσ : c σ ≤ max Cm 0 := le_trans (hCm ⟨σ, hσK, rfl⟩) (le_max_left _ _)
  have hB := hrank σ hσ x hx3 x hx1 le_rfl k hk1
  rw [← hLdef] at hB
  -- the count is at most `x^β ∑ 1/λ(n)`
  set G : Finset ℕ := (Finset.Icc 1 ⌊x⌋₊).filter (fun m => Squarefree m ∧ m.primeFactors.card ≤ k) with hG
  set F : Finset ℕ := G.filter (fun n => (carmLambda n : ℝ) ≤ x ^ β) with hF
  have hsub : {n : ℕ | ABCarmichael.IsABCarmichael 1 1 n ∧ n.primeFactors.card = k ∧ (n : ℝ) ≤ x ∧
      (carmLambda n : ℝ) ≤ x ^ β} ⊆ ↑F := by
    intro n hn
    obtain ⟨hnC, hnk, hnx, hnl⟩ := hn
    rw [Finset.mem_coe, hF, Finset.mem_filter, hG, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨⟨by have := hnC.1; omega, Nat.le_floor hnx⟩, hnC.2.2.1, hnk.le⟩, hnl⟩
  have hcnt : carmichaelCountFlat k x β ≤ x ^ β *
      ∑ m ∈ G, (1 : ℝ) / (carmLambda m : ℝ) := by
    have h1 : carmichaelCountFlat k x β ≤ (F.card : ℝ) := by
      unfold carmichaelCountFlat
      exact_mod_cast (Set.ncard_le_ncard hsub (Finset.finite_toSet F)).trans
        (by rw [Set.ncard_coe_finset])
    refine h1.trans ?_
    have h2 : (F.card : ℝ) ≤ ∑ n ∈ F, x ^ β * ((1 : ℝ) / (carmLambda n : ℝ)) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum]
      refine Finset.sum_le_sum fun n hn => ?_
      have hnl : (carmLambda n : ℝ) ≤ x ^ β := (Finset.mem_filter.1 hn).2
      have hlam : (0 : ℝ) < carmLambda n := by exact_mod_cast carmLambda_pos n
      rw [Nat.cast_one, ← mul_div_assoc, mul_one]
      exact (one_le_div hlam).2 hnl
    refine h2.trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (fun m _ _ => ?_)) (Real.rpow_nonneg hx0.le _)
    have : (0 : ℝ) < carmLambda m := by exact_mod_cast carmLambda_pos m
    positivity
  -- the Rankin bound at `X' = x`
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
  have e1 : Real.exp (c σ * k * L ^ (1 - σ)) ≤ Real.exp (max Cm 0 * L ^ (1 - ε')) :=
    Real.exp_le_exp.2 hexpo
  have hxσ : x ^ β * x ^ σ = x ^ (β + σ) := (Real.rpow_add hx0 β σ).symm
  have hsmall := hL₀ L (by linarith)
  have hxε2 : Real.exp (ε / 2 * L) = x ^ (ε / 2) := by
    rw [Real.rpow_def_of_pos hx0, hLdef]; ring_nf
  have hL1' : 0 ≤ 1 + L := by linarith
  have h2L : 0 ≤ 2 * L := by linarith
  have hxa : 0 ≤ x ^ σ := (Real.rpow_pos_of_pos hx0 _).le
  have hfac : ((k : ℝ) + 1) * (1 + L) * x ^ σ * Real.exp (c σ * k * L ^ (1 - σ)) ≤
      2 * L * (1 + L) * Real.exp (max Cm 0 * L ^ (1 - ε')) * x ^ σ := by
    calc ((k : ℝ) + 1) * (1 + L) * x ^ σ * Real.exp (c σ * k * L ^ (1 - σ))
        ≤ (2 * L) * (1 + L) * x ^ σ * Real.exp (max Cm 0 * L ^ (1 - ε')) :=
          mul_le_mul (mul_le_mul (mul_le_mul hk2 le_rfl hL1' h2L) le_rfl hxa (mul_nonneg h2L hL1'))
            e1 (Real.exp_pos _).le (mul_nonneg (mul_nonneg h2L hL1') hxa)
      _ = 2 * L * (1 + L) * Real.exp (max Cm 0 * L ^ (1 - ε')) * x ^ σ := by ring
  have hxβ : 0 ≤ x ^ β := (Real.rpow_pos_of_pos hx0 _).le
  have hlast : x ^ (β + σ) * Real.exp (ε / 2 * L) ≤ x ^ (ν + β + ε) := by
    rw [hxε2, ← Real.rpow_add hx0]
    apply Real.rpow_le_rpow_of_exponent_le hx1
    rw [hσdef]; linarith
  calc carmichaelCountFlat k x β ≤ x ^ β * ∑ m ∈ G, (1 : ℝ) / (carmLambda m : ℝ) := hcnt
    _ ≤ x ^ β * (((k : ℝ) + 1) * (1 + L) * x ^ σ * Real.exp (c σ * k * L ^ (1 - σ))) :=
        mul_le_mul_of_nonneg_left hB hxβ
    _ ≤ x ^ β * (2 * L * (1 + L) * Real.exp (max Cm 0 * L ^ (1 - ε')) * x ^ σ) :=
        mul_le_mul_of_nonneg_left hfac hxβ
    _ = (2 * L * (1 + L) * Real.exp (max Cm 0 * L ^ (1 - ε'))) * x ^ (β + σ) := by
        rw [← hxσ]; ring
    _ ≤ Real.exp (ε / 2 * L) * x ^ (β + σ) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_pos_of_pos hx0 _).le
        have := hsmall
        have h4 : (0 : ℝ) ≤ 4 := by norm_num
        linarith
    _ = x ^ (β + σ) * Real.exp (ε / 2 * L) := by ring
    _ ≤ x ^ (ν + β + ε) := hlast
