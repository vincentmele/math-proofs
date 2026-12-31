/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246d_products`, Prove2Me theorem 95b69511-ef34-54b2-8562-a71fc423187a
  https://prove2.me/theorems/95b69511-ef34-54b2-8562-a71fc423187a
Submission 26364cf7-c42e-46e0-8b1c-e5a732526810 by vincentmele,
  submitted 2026-12-30 01:47 UTC, accepted 2026-12-30 01:50 UTC.
Statement by vincentmele, published 2026-12-30 01:43 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 01:50 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246d_products`;
  36 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3
import Theorems.Thm_HigherCarmichael_davenport_bound
import Theorems.Thm_LarsenShiftedCarmichael_p246e_agp_count
namespace P246dProd
open Finset
open scoped Classical


private abbrev Dual (Γ : Type) [CommGroup Γ] : Type := AddChar (Additive Γ) ℂ

private noncomputable def ev {Γ : Type} [CommGroup Γ] (ψ : Dual Γ) (x : Γ) : ℂ := ψ (Additive.ofMul x)

private lemma ev_mul {Γ : Type} [CommGroup Γ] (ψ : Dual Γ) (x y : Γ) : ev ψ (x * y) = ev ψ x * ev ψ y :=
  AddChar.map_add_eq_mul ψ (Additive.ofMul x) (Additive.ofMul y)

private lemma ev_one {Γ : Type} [CommGroup Γ] (ψ : Dual Γ) : ev ψ 1 = 1 :=
  AddChar.map_zero_eq_one ψ

private lemma norm_ev {Γ : Type} [CommGroup Γ] [Finite Γ] (ψ : Dual Γ) (x : Γ) : ‖ev ψ x‖ = 1 :=
  AddChar.norm_apply ψ _

private noncomputable def evHom {Γ : Type} [CommGroup Γ] (ψ : Dual Γ) : Γ →* ℂ where
  toFun := ev ψ
  map_one' := ev_one ψ
  map_mul' := ev_mul ψ

private lemma sum_ev {Γ : Type} [CommGroup Γ] [Fintype Γ] (w : Γ) :
    ∑ ψ : Dual Γ, ev ψ w = if w = 1 then (Fintype.card Γ : ℂ) else 0 := by
  have := AddChar.sum_apply_eq_ite (α := Additive Γ) (Additive.ofMul w)
  simpa [ev] using this

private lemma card_dual (Γ : Type) [CommGroup Γ] [Fintype Γ] : Fintype.card (Dual Γ) = Fintype.card Γ :=
  (AddChar.card_eq (α := Additive Γ)).trans (Fintype.card_congr Additive.toMul)

private lemma fourier_abs {Ψ Γ ι : Type} [Fintype Ψ] [CommGroup Γ] (χ : Ψ → Γ →* ℂ) (c : ℂ)
    (horth : ∀ w : Γ, ∑ ψ, χ ψ w = c * if w = 1 then 1 else 0) (Ps : Finset ι) (e : ι → Γ) (g : Γ) :
    c * (((Ps.powerset.filter fun T => ∏ p ∈ T, e p = g).card : ℕ) : ℂ) =
      ∑ ψ, χ ψ g⁻¹ * ∏ p ∈ Ps, (1 + χ ψ (e p)) := by
  simp only [Finset.prod_one_add, Finset.mul_sum]
  have h1 : ∀ ψ, ∀ T ∈ Ps.powerset, χ ψ g⁻¹ * ∏ p ∈ T, χ ψ (e p) = χ ψ (g⁻¹ * ∏ p ∈ T, e p) := by
    intro ψ T _
    rw [map_mul, map_prod]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun T hT => Finset.sum_congr rfl (fun ψ _ => h1 ψ T hT))]
  have h2 : ∀ T ∈ Ps.powerset, ∑ ψ, χ ψ (g⁻¹ * ∏ p ∈ T, e p) =
      c * if ∏ p ∈ T, e p = g then 1 else 0 := by
    intro T _
    rw [horth]
    congr 1
    simp only [inv_mul_eq_one]
    simp only [eq_comm]
  rw [Finset.sum_congr rfl h2, ← Finset.mul_sum, Finset.sum_boole]

/-- Number of subsets with product `g`. -/
private noncomputable def cnt {Γ ι : Type} [CommGroup Γ] (Ps : Finset ι) (e : ι → Γ) (g : Γ) : ℕ :=
  (Ps.powerset.filter fun T => ∏ p ∈ T, e p = g).card

/-- Number of subsets with product in `U`. -/
private noncomputable def cntU {Γ ι : Type} [CommGroup Γ] (Ps : Finset ι) (e : ι → Γ) (U : Subgroup Γ) : ℕ :=
  (Ps.powerset.filter fun T => ∏ p ∈ T, e p ∈ U).card

/-- The abstract equidistribution step. -/
private theorem count_lower {Γ ι : Type} [CommGroup Γ] [Fintype Γ] (Ps : Finset ι) (e : ι → Γ)
    (U : Subgroup Γ) (g : Γ) (hg : g ∈ U) (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε : ∀ χ : Γ →* ℂ, (∃ u ∈ U, χ u ≠ 1) → ‖∏ p ∈ Ps, (1 + χ (e p))‖ ≤ ε) :
    (cntU Ps e U : ℝ) / ((Finset.univ.filter (· ∈ U)).card : ℝ) - 2 * ε ≤ (cnt Ps e g : ℝ) := by
  set Uf : Finset Γ := Finset.univ.filter (· ∈ U) with hUf
  set G : ℝ := (Fintype.card Γ : ℝ) with hG
  have hGpos : 0 < G := by rw [hG]; exact_mod_cast Fintype.card_pos
  have hUfpos : 0 < (Uf.card : ℝ) := by
    have : (1 : Γ) ∈ Uf := by simp [hUf]
    exact_mod_cast Finset.card_pos.2 ⟨1, this⟩
  -- the set X of characters trivial on U
  set X : Finset (Dual Γ) := Finset.univ.filter (fun ψ => ∀ u ∈ U, ev ψ u = 1) with hX
  set R : ℂ := ∑ ψ ∈ X, ∏ p ∈ Ps, (1 + evHom ψ (e p)) with hR
  have horth : ∀ w : Γ, ∑ ψ : Dual Γ, evHom ψ w = (Fintype.card Γ : ℂ) * if w = 1 then 1 else 0 := by
    intro w
    have h0 : ∑ ψ : Dual Γ, evHom ψ w = ∑ ψ : Dual Γ, ev ψ w := rfl
    rw [h0, sum_ev]
    split_ifs <;> simp
  have hfour := fun u => fourier_abs (fun ψ : Dual Γ => evHom ψ) (Fintype.card Γ : ℂ) horth Ps e u
  -- the error term for u in U
  have hE : ∀ u ∈ U, ‖(G : ℂ) * (cnt Ps e u : ℂ) - R‖ ≤ G * ε := by
    intro u hu
    have h1 := hfour u
    have h2 : (G : ℂ) * (cnt Ps e u : ℂ) = ∑ ψ : Dual Γ, evHom ψ u⁻¹ * ∏ p ∈ Ps, (1 + evHom ψ (e p)) := by
      rw [hG]; exact_mod_cast h1
    rw [h2, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun ψ : Dual Γ => ∀ u ∈ U, ev ψ u = 1)]
    have h3 : ∑ ψ ∈ Finset.univ.filter (fun ψ : Dual Γ => ∀ u ∈ U, ev ψ u = 1),
        evHom ψ u⁻¹ * ∏ p ∈ Ps, (1 + evHom ψ (e p)) = R := by
      rw [hR, hX]
      apply Finset.sum_congr rfl
      intro ψ hψ
      have : evHom ψ u⁻¹ = 1 := by
        have := (Finset.mem_filter.1 hψ).2 u⁻¹ (U.inv_mem hu)
        simpa [evHom] using this
      rw [this, one_mul]
    rw [h3, add_sub_cancel_left]
    calc ‖∑ ψ ∈ Finset.univ.filter (fun ψ : Dual Γ => ¬ ∀ u ∈ U, ev ψ u = 1),
          evHom ψ u⁻¹ * ∏ p ∈ Ps, (1 + evHom ψ (e p))‖
        ≤ ∑ ψ ∈ Finset.univ.filter (fun ψ : Dual Γ => ¬ ∀ u ∈ U, ev ψ u = 1), ε := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
          intro ψ hψ
          have hψ' : ¬ ∀ u ∈ U, ev ψ u = 1 := (Finset.mem_filter.1 hψ).2
          push_neg at hψ'
          obtain ⟨u0, hu0, hne⟩ := hψ'
          rw [norm_mul]
          have : ‖evHom ψ u⁻¹‖ = 1 := norm_ev ψ _
          rw [this, one_mul]
          exact hε (evHom ψ) ⟨u0, hu0, hne⟩
      _ ≤ G * ε := by
          rw [Finset.sum_const, nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ hε0
          rw [hG]
          exact_mod_cast (Finset.card_le_univ _).trans (card_dual Γ).le
  -- sum over u in Uf
  have hsum : ∑ u ∈ Uf, (cnt Ps e u : ℕ) = cntU Ps e U := by
    unfold cnt cntU
    rw [← Finset.card_biUnion]
    · congr 1
      ext T
      simp [hUf]
      exact and_comm
    · intro u _ v _ huv
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro T hT hT'
      simp only [Finset.mem_filter] at hT hT'
      exact huv (hT.2.symm.trans hT'.2)
  have hE2 : ‖(G : ℂ) * (cntU Ps e U : ℂ) - (Uf.card : ℂ) * R‖ ≤ (Uf.card : ℝ) * (G * ε) := by
    have : (G : ℂ) * (cntU Ps e U : ℂ) - (Uf.card : ℂ) * R = ∑ u ∈ Uf, ((G : ℂ) * (cnt Ps e u : ℂ) - R) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, ← hsum]
      push_cast; ring
    rw [this]
    calc ‖∑ u ∈ Uf, ((G : ℂ) * (cnt Ps e u : ℂ) - R)‖ ≤ ∑ u ∈ Uf, (G * ε) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
          intro u hu
          exact hE u (by simpa [hUf] using hu)
      _ = (Uf.card : ℝ) * (G * ε) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hEg := hE g hg
  -- combine
  have key : ‖(G : ℂ) * (cnt Ps e g : ℂ) - (G : ℂ) * (cntU Ps e U : ℂ) / (Uf.card : ℂ)‖ ≤ 2 * (G * ε) := by
    have hUc : (Uf.card : ℂ) ≠ 0 := by exact_mod_cast hUfpos.ne'
    have e1 : (G : ℂ) * (cnt Ps e g : ℂ) - (G : ℂ) * (cntU Ps e U : ℂ) / (Uf.card : ℂ) =
        ((G : ℂ) * (cnt Ps e g : ℂ) - R) + (R - (G : ℂ) * (cntU Ps e U : ℂ) / (Uf.card : ℂ)) := by ring
    have e2 : R - (G : ℂ) * (cntU Ps e U : ℂ) / (Uf.card : ℂ) =
        -(((G : ℂ) * (cntU Ps e U : ℂ) - (Uf.card : ℂ) * R) / (Uf.card : ℂ)) := by
      field_simp
      ring
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    rw [e2, norm_neg, norm_div]
    have hn : ‖(Uf.card : ℂ)‖ = (Uf.card : ℝ) := by simp
    rw [hn]
    have : ‖(G : ℂ) * (cntU Ps e U : ℂ) - (Uf.card : ℂ) * R‖ / (Uf.card : ℝ) ≤ G * ε := by
      rw [div_le_iff₀ hUfpos]; nlinarith [hE2]
    linarith
  have hreal : ((G : ℂ) * (cnt Ps e g : ℂ) - (G : ℂ) * (cntU Ps e U : ℂ) / (Uf.card : ℂ)) =
      ((G * ((cnt Ps e g : ℝ) - (cntU Ps e U : ℝ) / (Uf.card : ℝ)) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hreal, Complex.norm_real, Real.norm_eq_abs] at key
  have habs := (abs_le.1 key).1
  have : G * (-(2 * ε)) ≤ G * ((cnt Ps e g : ℝ) - (cntU Ps e U : ℝ) / (Uf.card : ℝ)) := by nlinarith
  have := le_of_mul_le_mul_left this hGpos
  linarith




private lemma sin_lower (N : ℕ) (hN : 0 < N) (θ : ℝ) (hθ : |θ| ≤ Real.pi) (hθ2 : 2 * Real.pi / N ≤ |θ|) :
    2 / (N : ℝ) ≤ |Real.sin (θ / 2)| := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set t : ℝ := |θ| / 2 with ht
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ Real.pi / 2 := by rw [ht]; linarith
  have h1 : 2 / Real.pi * t ≤ Real.sin t := Real.mul_le_sin ht0 ht1
  have h2 : 2 / (N : ℝ) ≤ 2 / Real.pi * t := by
    have : Real.pi / N ≤ t := by
      rw [ht]
      have : Real.pi / N = (2 * Real.pi / N) / 2 := by field_simp
      rw [this]; linarith
    calc 2 / (N : ℝ) = 2 / Real.pi * (Real.pi / N) := by field_simp
      _ ≤ 2 / Real.pi * t := by
        apply mul_le_mul_of_nonneg_left this (by positivity)
  have h3 : |Real.sin (θ / 2)| = Real.sin t := by
    rcases abs_cases θ with ⟨h, h'⟩ | ⟨h, h'⟩
    · have : t = θ / 2 := by rw [ht, h]
      rw [← this]; exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht0 (by linarith [Real.pi_pos]))
    · have : t = -θ / 2 := by rw [ht, h]
      have e : θ / 2 = -t := by rw [this]; ring
      rw [e, Real.sin_neg, abs_neg]
      exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht0 (by linarith [Real.pi_pos]))
  rw [h3]; linarith

private lemma sub_one_lower (N : ℕ) (hN : 0 < N) (z : ℂ) (hz : ‖z‖ = 1) (hzN : z ^ N = 1) (hz1 : z ≠ 1) :
    4 / (N : ℝ) ≤ ‖z - 1‖ := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set θ := Complex.arg z with hθ
  have hzθ : z = Complex.exp (Complex.I * (θ : ℂ)) := by
    have := Complex.norm_mul_exp_arg_mul_I z
    rw [hz] at this
    rw [mul_comm]; simpa using this.symm
  have hexp : Complex.exp (((N * θ : ℝ) : ℂ) * Complex.I) = 1 := by
    have : z ^ N = Complex.exp (N * (Complex.I * (θ : ℂ))) := by
      rw [hzθ, ← Complex.exp_nat_mul]
    rw [hzN] at this
    push_cast
    rw [show (N : ℂ) * (θ : ℂ) * Complex.I = N * (Complex.I * (θ : ℂ)) by ring]
    exact this.symm
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 hexp
  have hk' : N * θ = 2 * Real.pi * k := by
    have h := congrArg Complex.im hk
    simp at h
    linarith
  have hθne : θ ≠ 0 := by
    intro h0
    apply hz1
    rw [hzθ, h0]; simp
  have hk0 : k ≠ 0 := by
    intro h0
    apply hθne
    rw [h0] at hk'
    simp at hk'
    rcases hk' with h | h
    · exact absurd h hN.ne'
    · exact h
  have habsθ : |θ| = 2 * Real.pi * |(k : ℝ)| / N := by
    have : θ = 2 * Real.pi * k / N := by field_simp; linarith
    rw [this, abs_div, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi), abs_of_pos hNr]
  have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
    have : 1 ≤ |k| := Int.one_le_abs hk0
    exact_mod_cast this
  have hθ2 : 2 * Real.pi / N ≤ |θ| := by
    rw [habsθ]
    apply div_le_div_of_nonneg_right _ hNr.le
    nlinarith [Real.pi_pos]
  have hθπ : |θ| ≤ Real.pi := Complex.abs_arg_le_pi z
  have hs := sin_lower N hN θ hθπ hθ2
  have : ‖z - 1‖ = ‖2 * Real.sin (θ / 2)‖ := by
    rw [hzθ, Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [this, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_two]
  calc 4 / (N : ℝ) = 2 * (2 / N) := by ring
    _ ≤ 2 * |Real.sin (θ / 2)| := by linarith

private lemma norm_one_add_le (N : ℕ) (hN : 0 < N) (z : ℂ) (hz : ‖z‖ = 1) (hzN : z ^ N = 1) (hz1 : z ≠ 1) :
    ‖1 + z‖ ≤ 2 * Real.exp (-(2 / (N : ℝ) ^ 2)) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 := sub_one_lower N hN z hz hzN hz1
  have hpar := parallelogram_law_with_norm ℂ 1 z
  have hpar' : ‖1 + z‖ ^ 2 + ‖1 - z‖ ^ 2 = 4 := by
    rw [norm_one, hz] at hpar
    nlinarith [hpar]
  have h2 : ‖1 - z‖ = ‖z - 1‖ := norm_sub_rev _ _
  have h4 : (4 / (N : ℝ)) ^ 2 ≤ ‖z - 1‖ ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  have h5 : ‖1 + z‖ ^ 2 ≤ 4 - (4 / (N : ℝ)) ^ 2 := by
    rw [h2] at hpar'; linarith
  have h6 : (1 : ℝ) - 4 / (N : ℝ) ^ 2 ≤ Real.exp (-(4 / (N : ℝ) ^ 2)) := by
    have := Real.add_one_le_exp (-(4 / (N : ℝ) ^ 2))
    linarith
  have h7 : (2 * Real.exp (-(2 / (N : ℝ) ^ 2))) ^ 2 = 4 * Real.exp (-(4 / (N : ℝ) ^ 2)) := by
    have e : ((2:ℕ):ℝ) * (-(2 / (N:ℝ)^2)) = -(4/(N:ℝ)^2) := by push_cast; ring
    rw [mul_pow, ← Real.exp_nat_mul, e]; norm_num
  have h8 : ‖1 + z‖ ^ 2 ≤ (2 * Real.exp (-(2 / (N : ℝ) ^ 2))) ^ 2 := by
    rw [h7]
    have : (4 / (N : ℝ)) ^ 2 = 4 * (4 / (N : ℝ) ^ 2) := by rw [div_pow]; ring
    linarith [h5, h6, this]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (two_ne_zero)).1 h8

private lemma prod_bound {Γ ι : Type} [CommGroup Γ] (Ps : Finset ι) (e : ι → Γ) (N : ℕ) (hN : 0 < N)
    (hΓ : ∀ x : Γ, x ^ N = 1) (χ : Γ →* ℂ)
    (hcount : ((Ps.filter fun p => χ (e p) = 1).card : ℝ) ≤ (Ps.card : ℝ) / 2) :
    ‖∏ p ∈ Ps, (1 + χ (e p))‖ ≤ 2 ^ Ps.card * Real.exp (-((Ps.card : ℝ) / (N : ℝ) ^ 2)) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set a : ℝ := Real.exp (-(2 / (N : ℝ) ^ 2)) with ha
  have ha0 : 0 < a := Real.exp_pos _
  have hχN : ∀ p, (χ (e p)) ^ N = 1 := fun p => by rw [← map_pow, hΓ, map_one]
  have hχ1 : ∀ p, ‖χ (e p)‖ = 1 := fun p => Complex.norm_eq_one_of_pow_eq_one (hχN p) hN.ne'
  have hfac : ∀ p ∈ Ps, ‖1 + χ (e p)‖ ≤ 2 * (if χ (e p) = 1 then 1 else a) := by
    intro p _
    by_cases h : χ (e p) = 1
    · rw [if_pos h, h]; norm_num
    · rw [if_neg h]; exact norm_one_add_le N hN _ (hχ1 p) (hχN p) h
  rw [norm_prod]
  calc ∏ p ∈ Ps, ‖1 + χ (e p)‖ ≤ ∏ p ∈ Ps, (2 * (if χ (e p) = 1 then 1 else a)) :=
        Finset.prod_le_prod (fun p _ => norm_nonneg _) hfac
    _ = 2 ^ Ps.card * a ^ (Ps.filter fun p => ¬ χ (e p) = 1).card := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_ite, Finset.prod_const_one, one_mul,
          Finset.prod_const]
    _ ≤ 2 ^ Ps.card * Real.exp (-((Ps.card : ℝ) / (N : ℝ) ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hm : (Ps.card : ℝ) / 2 ≤ ((Ps.filter fun p => ¬ χ (e p) = 1).card : ℝ) := by
          have := Finset.card_filter_add_card_filter_not (s := Ps) (fun p => χ (e p) = 1)
          have h2 : ((Ps.filter fun p => χ (e p) = 1).card : ℝ) +
              ((Ps.filter fun p => ¬ χ (e p) = 1).card : ℝ) = (Ps.card : ℝ) := by exact_mod_cast this
          linarith
        rw [ha, ← Real.exp_nat_mul]
        apply Real.exp_le_exp.2
        have : (0 : ℝ) < 2 / (N : ℝ) ^ 2 := by positivity
        have h3 : (Ps.card : ℝ) / (N : ℝ) ^ 2 = (Ps.card : ℝ) / 2 * (2 / (N : ℝ) ^ 2) := by
          field_simp
        rw [h3]
        nlinarith




private abbrev Gam (L₁ L₂ ℓ₀ : ℕ) : Type := (ZMod L₁)ˣ × (ZMod L₂)ˣ × Multiplicative (ZMod ℓ₀)

/-- The subgroup `{1} × (squares) × (twice the additive group)`. -/
private def Usub (L₁ L₂ ℓ₀ : ℕ) : Subgroup (Gam L₁ L₂ ℓ₀) :=
  (⊥ : Subgroup (ZMod L₁)ˣ).prod
    ((powMonoidHom 2 : (ZMod L₂)ˣ →* (ZMod L₂)ˣ).range.prod
      (powMonoidHom 2 : Multiplicative (ZMod ℓ₀) →* Multiplicative (ZMod ℓ₀)).range)

private lemma mem_Usub {L₁ L₂ ℓ₀ : ℕ} (x : Gam L₁ L₂ ℓ₀) :
    x ∈ Usub L₁ L₂ ℓ₀ ↔ x.1 = 1 ∧ (∃ y : (ZMod L₂)ˣ, y ^ 2 = x.2.1) ∧
      ∃ s : Multiplicative (ZMod ℓ₀), s ^ 2 = x.2.2 := by
  simp [Usub, Subgroup.mem_prod, MonoidHom.mem_range]

private theorem char_count_le (L₁ L₂ ℓ₀ : ℕ) [NeZero L₁] [NeZero L₂] [NeZero ℓ₀] (M₁ M₂ : ℕ)
    (hM₂ : Odd M₂)
    (h1 : ∀ u : (ZMod L₁)ˣ, u ^ (2 * M₁) = 1) (h2 : ∀ u : (ZMod L₂)ˣ, u ^ (2 * M₂) = 1)
    (hc12 : Nat.Coprime M₁ M₂) (hcl : Nat.Coprime (M₁ * M₂) ℓ₀)
    (Ps : Finset ℕ) (e : ℕ → Gam L₁ L₂ ℓ₀)
    (he2 : ∀ p ∈ Ps, (((e p).2.1 : (ZMod L₂)ˣ) : ZMod L₂) = (p : ZMod L₂))
    (he3 : ∀ p ∈ Ps, (e p).2.2 = Multiplicative.ofAdd (1 : ZMod ℓ₀))
    (hP : ∀ χ : DirichletCharacter ℂ L₂, χ ≠ 1 → Odd (orderOf χ) →
      ((Ps.filter fun p : ℕ => χ (p : ZMod L₂) = 1).card : ℝ) ≤ (Ps.card : ℝ) / 2)
    (χ : Gam L₁ L₂ ℓ₀ →* ℂ) (hχ : ∃ u ∈ Usub L₁ L₂ ℓ₀, χ u ≠ 1) :
    ((Ps.filter fun p => χ (e p) = 1).card : ℝ) ≤ (Ps.card : ℝ) / 2 := by
  by_cases hex : ∃ p ∈ Ps, χ (e p) = 1
  swap
  · have : Ps.filter (fun p => χ (e p) = 1) = ∅ := by
      apply Finset.filter_eq_empty_iff.2
      intro p hp h; exact hex ⟨p, hp, h⟩
    rw [this, Finset.card_empty, Nat.cast_zero]; positivity
  obtain ⟨p0, hp0, hχp0⟩ := hex
  have hone : χ (1, 1, 1) = 1 := map_one χ
  have hdec : ∀ (a : (ZMod L₁)ˣ) (b : (ZMod L₂)ˣ) (t : Multiplicative (ZMod ℓ₀)),
      χ (a, b, t) = χ (a, 1, 1) * χ (1, b, 1) * χ (1, 1, t) := by
    intro a b t
    rw [← map_mul, ← map_mul]; congr 1; simp [Prod.ext_iff]
  set ζ : ℂ := χ (1, 1, Multiplicative.ofAdd (1 : ZMod ℓ₀)) with hζ
  have hpow3 : ∀ (x : Multiplicative (ZMod ℓ₀)) (k : ℕ),
      ((1 : (ZMod L₁)ˣ), (1 : (ZMod L₂)ˣ), x) ^ k = (1, 1, x ^ k) := by
    intro x k; simp [Prod.ext_iff]
  have hζℓ : ζ ^ ℓ₀ = 1 := by
    rw [hζ, ← map_pow, hpow3, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_self]
    exact hone
  have hpow1 : ∀ a : (ZMod L₁)ˣ, χ (a, 1, 1) ^ (2 * M₁) = 1 := by
    intro a
    rw [← map_pow]
    have : ((a, 1, 1) : Gam L₁ L₂ ℓ₀) ^ (2 * M₁) = 1 := by simp [Prod.ext_iff, h1 a]
    rw [this, map_one]
  have hpow2 : ∀ b : (ZMod L₂)ˣ, χ (1, b, 1) ^ (2 * M₂) = 1 := by
    intro b
    rw [← map_pow]
    have : ((1, b, 1) : Gam L₁ L₂ ℓ₀) ^ (2 * M₂) = 1 := by simp [h2 b]
    rw [this, map_one]
  -- step 1: ζ ^ 2 = 1
  set a := (e p0).1 with ha
  set b := (e p0).2.1 with hb
  have he : e p0 = (a, b, Multiplicative.ofAdd (1 : ZMod ℓ₀)) :=
    Prod.ext rfl (Prod.ext rfl (he3 p0 hp0))
  have hmul : χ (a, 1, 1) * χ (1, b, 1) * ζ = 1 := by
    rw [← hdec, ← he]; exact hχp0
  have hζ2 : ζ ^ 2 = 1 := by
    have hn : (χ (a, 1, 1) * χ (1, b, 1) * ζ) ^ (2 * M₁ * M₂) = 1 := by rw [hmul, one_pow]
    rw [mul_pow, mul_pow] at hn
    have hx : χ (a, 1, 1) ^ (2 * M₁ * M₂) = 1 := by rw [pow_mul, hpow1 a, one_pow]
    have hy : χ (1, b, 1) ^ (2 * M₁ * M₂) = 1 := by
      rw [show 2 * M₁ * M₂ = (2 * M₂) * M₁ by ring, pow_mul, hpow2 b, one_pow]
    rw [hx, hy, one_mul, one_mul] at hn
    have h3 : (ζ ^ 2) ^ (M₁ * M₂) = 1 := by
      rw [← pow_mul, show 2 * (M₁ * M₂) = 2 * M₁ * M₂ by ring]; exact hn
    have h4 : (ζ ^ 2) ^ ℓ₀ = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζℓ, one_pow]
    have := (pow_gcd_eq_one (a := ζ ^ 2) (m := M₁ * M₂) (n := ℓ₀)).2 ⟨h3, h4⟩
    rwa [hcl, pow_one] at this
  -- the character on twice an element of the third factor
  have hψ3 : ∀ t : Multiplicative (ZMod ℓ₀), χ (1, 1, t ^ 2) = 1 := by
    intro t
    have ht : t = Multiplicative.ofAdd (1 : ZMod ℓ₀) ^ (Multiplicative.toAdd t).val := by
      rw [← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val]; rfl
    have h5 : χ (1, 1, t) = ζ ^ (Multiplicative.toAdd t).val := by
      have h7 : ((1 : (ZMod L₁)ˣ), (1 : (ZMod L₂)ˣ), t) =
          ((1, 1, Multiplicative.ofAdd (1 : ZMod ℓ₀)) : Gam L₁ L₂ ℓ₀) ^ (Multiplicative.toAdd t).val := by
        rw [hpow3, ← ht]
      rw [h7, map_pow]
    have h6 : (1, 1, t ^ 2) = ((1, 1, t) : Gam L₁ L₂ ℓ₀) ^ 2 := by rw [hpow3]
    rw [h6, map_pow, h5, ← pow_mul, mul_comm, pow_mul, hζ2, one_pow]
  -- step 2: the nontrivial value on U
  obtain ⟨u, hu, hne⟩ := hχ
  rw [mem_Usub] at hu
  obtain ⟨hu1, ⟨y, hy⟩, ⟨s, hs⟩⟩ := hu
  have hχu : χ u = χ (1, u.2.1, 1) := by
    have hu' : u = (1, u.2.1, s ^ 2) := Prod.ext hu1 (Prod.ext rfl hs.symm)
    conv_lhs => rw [hu']
    rw [hdec, hψ3, hone, one_mul, mul_one]
  rw [hχu] at hne
  -- the character mod L₂
  let ψ₂ : (ZMod L₂)ˣ →* ℂ :=
    { toFun := fun b => χ (1, b, 1)
      map_one' := hone
      map_mul' := fun b b' => by
        show χ (1, b * b', 1) = χ (1, b, 1) * χ (1, b', 1)
        rw [← map_mul]; congr 1; simp }
  have hψ₂ : ∀ b, ψ₂ b = χ (1, b, 1) := fun b => rfl
  let φ' : (ZMod L₂)ˣ →* ℂˣ := (powMonoidHom (2 * M₁) : ℂˣ →* ℂˣ).comp ψ₂.toHomUnits
  let χ' : DirichletCharacter ℂ L₂ := MulChar.ofUnitHom φ'
  have hχ'val : ∀ b : (ZMod L₂)ˣ, χ' (b : ZMod L₂) = ψ₂ b ^ (2 * M₁) := by
    intro b
    show MulChar.ofUnitHom φ' (b : ZMod L₂) = _
    rw [MulChar.ofUnitHom_coe]
    simp [φ']
  have hcop2 : Nat.Coprime (2 * M₁) M₂ := Nat.Coprime.mul_left (Nat.coprime_two_left.2 hM₂) hc12
  -- χ' ≠ 1
  have hχ'ne : χ' ≠ 1 := by
    intro h
    have h5 : χ' (u.2.1 : ZMod L₂) = 1 := by rw [h]; exact MulChar.one_apply_coe _
    rw [hχ'val] at h5
    have h6 : ψ₂ u.2.1 ^ M₂ = 1 := by
      rw [← hy, ← map_pow, ← pow_mul, h2 y, map_one]
    have := (pow_gcd_eq_one (a := ψ₂ u.2.1) (m := 2 * M₁) (n := M₂)).2 ⟨h5, h6⟩
    rw [hcop2, pow_one] at this
    exact hne this
  have hχ'ord : Odd (orderOf χ') := by
    have hpow : χ' ^ M₂ = 1 := by
      apply MulChar.ext'
      intro x
      by_cases hx : IsUnit x
      · obtain ⟨b, rfl⟩ := hx
        rw [MulChar.pow_apply_coe, hχ'val, MulChar.one_apply_coe, ← pow_mul,
          show 2 * M₁ * M₂ = (2 * M₂) * M₁ by ring, pow_mul, hψ₂, hpow2 b, one_pow]
      · exact (MulChar.map_nonunit _ hx).trans (MulChar.map_nonunit _ hx).symm
    exact Odd.of_dvd_nat hM₂ (orderOf_dvd_of_pow_eq_one hpow)
  have hsub : Ps.filter (fun p => χ (e p) = 1) ⊆ Ps.filter (fun p : ℕ => χ' (p : ZMod L₂) = 1) := by
    intro p hp
    simp only [Finset.mem_filter] at hp ⊢
    refine ⟨hp.1, ?_⟩
    have hep : e p = ((e p).1, (e p).2.1, Multiplicative.ofAdd (1 : ZMod ℓ₀)) :=
      Prod.ext rfl (Prod.ext rfl (he3 p hp.1))
    have hm : χ ((e p).1, 1, 1) * χ (1, (e p).2.1, 1) * ζ = 1 := by
      rw [← hdec, ← hep]; exact hp.2
    have hn : (χ ((e p).1, 1, 1) * χ (1, (e p).2.1, 1) * ζ) ^ (2 * M₁) = 1 := by rw [hm, one_pow]
    rw [mul_pow, mul_pow, hpow1, one_mul, show ζ ^ (2 * M₁) = 1 by rw [pow_mul, hζ2, one_pow], mul_one] at hn
    rw [← he2 p hp.1, hχ'val]
    exact hn
  have := hP χ' hχ'ne hχ'ord
  exact le_trans (by exact_mod_cast Finset.card_le_card hsub) this




private lemma card_filter_fin {ι Γ : Type} [CommGroup Γ] (Ps : Finset ι) (e : ι → Γ) (g : Γ) :
    ((Ps.powerset.filter fun T => ∏ p ∈ T, e p = g).card) =
      (((Finset.univ : Finset (Fin Ps.card)).powerset.filter fun T =>
        ∏ i ∈ T, e (Ps.equivFin.symm i : ι) = g).card) := by
  set f : Fin Ps.card → ι := fun i => (Ps.equivFin.symm i : ι) with hf
  have hinj : Function.Injective f := Subtype.val_injective.comp Ps.equivFin.symm.injective
  have hmem : ∀ i, f i ∈ Ps := fun i => (Ps.equivFin.symm i).2
  have himg : ∀ S ⊆ Ps, (Finset.univ.filter fun i => f i ∈ S).image f = S := by
    intro S hS
    ext p
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hp
      refine ⟨Ps.equivFin ⟨p, hS hp⟩, ?_, ?_⟩
      · simpa [hf] using hp
      · simp [hf]
  symm
  apply Finset.card_nbij' (fun T => T.image f) (fun S => Finset.univ.filter fun i => f i ∈ S)
  · intro T hT
    simp only [Finset.coe_filter, Finset.mem_powerset, Set.mem_ofPred_eq] at hT ⊢
    refine ⟨Finset.image_subset_iff.2 (fun i _ => hmem i), ?_⟩
    rw [Finset.prod_image (fun x _ y _ h => hinj h)]
    exact hT.2
  · intro S hS
    simp only [Finset.coe_filter, Finset.mem_powerset, Set.mem_ofPred_eq, Finset.mem_coe] at hS ⊢
    refine ⟨Finset.subset_univ _, ?_⟩
    have := himg S hS.1
    rw [← Finset.prod_image (f := e) (g := f) (fun x _ y _ h => hinj h), this]
    exact hS.2
  · intro T _
    ext i
    simp [hinj.eq_iff]
  · intro S hS
    simp only [Finset.coe_filter, Finset.mem_powerset, Set.mem_ofPred_eq, Finset.mem_coe] at hS
    exact himg S hS.1

private theorem cntU_lower {Γ ι : Type} [CommGroup Γ] [Fintype Γ] (Ps : Finset ι) (e : ι → Γ)
    (U : Subgroup Γ) (D : ℕ)
    (hD : (Monoid.exponent (Γ ⧸ U) : ℝ) * (1 + Real.log (Fintype.card (Γ ⧸ U))) ≤ (D : ℝ))
    (hPs : 2 * D ≤ Ps.card) :
    (2 : ℝ) ^ Ps.card / (Ps.card : ℝ) ^ (D + 1) ≤ (cntU Ps e U : ℝ) := by
  have hzs : ∀ (n : ℕ), D ≤ n → ∀ s : Fin n → (Γ ⧸ U),
      ∃ I : Finset (Fin n), I.Nonempty ∧ ∏ i ∈ I, s i = 1 := by
    intro n hn s
    apply HigherCarmichael.davenport_bound n _ s
    have : (D : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have h := LarsenShiftedCarmichael.p246e_agp_count D hzs Ps.card hPs
    (fun i => ((e (Ps.equivFin.symm i : ι) : Γ) : Γ ⧸ U))
  have hf := card_filter_fin Ps (fun p => ((e p : Γ) : Γ ⧸ U)) 1
  have hcard : cntU Ps e U = (((Finset.univ : Finset (Fin Ps.card)).powerset.filter fun I =>
      ∏ i ∈ I, ((e (Ps.equivFin.symm i : ι) : Γ) : Γ ⧸ U) = 1).card) := by
    have h1 : cntU Ps e U = (Ps.powerset.filter fun T => ∏ p ∈ T, ((e p : Γ) : Γ ⧸ U) = 1).card := by
      unfold cntU
      congr 1
      apply Finset.filter_congr
      intro T _
      rw [← QuotientGroup.mk_prod, QuotientGroup.eq_one_iff]
    rw [h1]
    convert hf
  rw [hcard]
  convert h




private lemma final_num (lam ℓ₀ : ℕ) (hℓ : 0 < ℓ₀) (hlam : 4 * ℓ₀ ^ 2 + 4 ≤ lam) (φ : ℝ) (hφ0 : 0 ≤ φ)
    (hφ : φ ≤ Real.exp (lam : ℝ)) :
    4 * (ℓ₀ : ℝ) * φ * (((lam : ℝ) ^ 10) ^ (lam ^ 2)) ≤
      Real.exp ((lam : ℝ) ^ 10 / ((lam : ℝ) * ℓ₀) ^ 2) := by
  have hl8 : (8 : ℝ) ≤ lam := by
    have : 8 ≤ lam := by nlinarith [Nat.one_le_iff_ne_zero.2 hℓ.ne']
    exact_mod_cast this
  have hlpos : (0 : ℝ) < lam := by linarith
  have hℓr : (1 : ℝ) ≤ ℓ₀ := by exact_mod_cast hℓ
  have hℓlam : (ℓ₀ : ℝ) ^ 2 ≤ lam := by
    have : ℓ₀ ^ 2 ≤ lam := by omega
    exact_mod_cast this
  have hℓle : (ℓ₀ : ℝ) ≤ lam := by nlinarith
  -- the three factors
  have hJ : (((lam : ℝ) ^ 10) ^ (lam ^ 2)) ≤ Real.exp (10 * (lam : ℝ) ^ 3) := by
    have h1 : ((lam : ℝ) ^ 10) = Real.exp (10 * Real.log lam) := by
      rw [show (10 : ℝ) * Real.log lam = ((10 : ℕ) : ℝ) * Real.log lam by norm_num, Real.exp_nat_mul,
        Real.exp_log hlpos]
    rw [h1, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.2
    have h2 : Real.log lam ≤ lam := by
      have := Real.log_le_sub_one_of_pos hlpos
      linarith
    push_cast
    have : (lam : ℝ) ^ 2 * (10 * Real.log lam) ≤ (lam : ℝ) ^ 2 * (10 * lam) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith
  have h4ℓ : 4 * (ℓ₀ : ℝ) ≤ Real.exp (4 * lam) := by
    have := Real.add_one_le_exp (4 * (ℓ₀ : ℝ))
    have h2 : Real.exp (4 * (ℓ₀ : ℝ)) ≤ Real.exp (4 * lam) := Real.exp_le_exp.2 (by linarith)
    linarith
  have hprod : 4 * (ℓ₀ : ℝ) * φ * (((lam : ℝ) ^ 10) ^ (lam ^ 2)) ≤
      Real.exp (4 * lam) * Real.exp (lam : ℝ) * Real.exp (10 * (lam : ℝ) ^ 3) := by
    have hJ0 : 0 ≤ (((lam : ℝ) ^ 10) ^ (lam ^ 2)) := by positivity
    have e1 : 4 * (ℓ₀ : ℝ) * φ ≤ Real.exp (4 * lam) * Real.exp (lam : ℝ) :=
      mul_le_mul h4ℓ hφ hφ0 (Real.exp_pos _).le
    exact mul_le_mul e1 hJ hJ0 (by positivity)
  rw [← Real.exp_add, ← Real.exp_add] at hprod
  refine hprod.trans (Real.exp_le_exp.2 ?_)
  -- 5 lam + 10 lam^3 ≤ lam^10 / (lam ℓ₀)^2
  have hl2 : (64 : ℝ) ≤ (lam : ℝ) ^ 2 := by nlinarith
  have hl3 : (15 : ℝ) ≤ (lam : ℝ) ^ 3 := by nlinarith
  have hl5 : (15 : ℝ) * ℓ₀ ^ 2 ≤ (lam : ℝ) ^ 5 := by
    have h4 : (15 : ℝ) ≤ (lam : ℝ) ^ 4 := by nlinarith
    calc (15 : ℝ) * ℓ₀ ^ 2 ≤ (lam : ℝ) ^ 4 * lam := by nlinarith
      _ = (lam : ℝ) ^ 5 := by ring
  have hden : (0 : ℝ) < ((lam : ℝ) * ℓ₀) ^ 2 := by positivity
  rw [le_div_iff₀ hden]
  have hll : (lam : ℝ) ≤ (lam : ℝ) ^ 3 := by nlinarith
  have : (4 * (lam : ℝ) + lam + 10 * (lam : ℝ) ^ 3) ≤ 15 * (lam : ℝ) ^ 3 := by nlinarith
  calc (4 * (lam : ℝ) + lam + 10 * (lam : ℝ) ^ 3) * ((lam : ℝ) * ℓ₀) ^ 2
      ≤ 15 * (lam : ℝ) ^ 3 * ((lam : ℝ) * ℓ₀) ^ 2 := by
        apply mul_le_mul_of_nonneg_right this hden.le
    _ = (15 * (ℓ₀ : ℝ) ^ 2) * (lam : ℝ) ^ 5 := by ring
    _ ≤ (lam : ℝ) ^ 5 * (lam : ℝ) ^ 5 := by
        apply mul_le_mul_of_nonneg_right hl5 (by positivity)
    _ = (lam : ℝ) ^ 10 := by ring




private lemma num_tail (A B φ ℓ Fc c1 cg x : ℝ) (hA : 0 < A) (hB : 0 < B) (hφ : 0 < φ) (hℓ : 1 ≤ ℓ)
    (hFpos : 0 < Fc) (hFle : Fc ≤ φ * ℓ) (hc1 : A / B ≤ c1) (hnum : 4 * ℓ * φ * B ≤ Real.exp x)
    (hcl : c1 / Fc - 2 * (A * Real.exp (-x)) ≤ cg) :
    A / (2 * ℓ ^ 2 * φ * B) ≤ cg := by
  have hℓ0 : 0 < ℓ := by linarith
  have hT1 : 4 * A * Real.exp (-x) ≤ A / (B * (φ * ℓ)) := by
    rw [le_div_iff₀ (by positivity), Real.exp_neg]
    have h4 : 4 * (B * (φ * ℓ)) ≤ Real.exp x := by linarith [hnum]
    have h8 : 4 * A * (Real.exp x)⁻¹ * (B * (φ * ℓ)) = A * (4 * (B * (φ * ℓ)) / Real.exp x) := by
      field_simp
    rw [h8]
    have h9 : 4 * (B * (φ * ℓ)) / Real.exp x ≤ 1 := by
      rw [div_le_one (Real.exp_pos _)]; exact h4
    calc A * (4 * (B * (φ * ℓ)) / Real.exp x) ≤ A * 1 := mul_le_mul_of_nonneg_left h9 hA.le
      _ = A := mul_one A
  have hlow : A / B / (φ * ℓ) ≤ c1 / Fc := by
    calc A / B / (φ * ℓ) ≤ A / B / Fc := div_le_div_of_nonneg_left (by positivity) hFpos hFle
      _ ≤ c1 / Fc := div_le_div_of_nonneg_right hc1 hFpos.le
  have hT : A / B / (φ * ℓ) = A / (B * (φ * ℓ)) := by field_simp
  have hT0 : 0 ≤ A / (B * (φ * ℓ)) := by positivity
  have hgoal : A / (2 * ℓ ^ 2 * φ * B) ≤ A / (B * (φ * ℓ)) / 2 := by
    have e1 : A / (2 * ℓ ^ 2 * φ * B) = (A / (B * (φ * ℓ))) / (2 * ℓ) := by field_simp
    rw [e1]
    apply div_le_div_of_nonneg_left hT0 (by norm_num) (by linarith)
  linarith [hT1, hlow, hT, hgoal, hcl]

private lemma gam_exp (L₁ L₂ ℓ₀ lam : ℕ) [NeZero ℓ₀]
    (hlam1 : ∀ u : (ZMod L₁)ˣ, u ^ lam = 1) (hlam2 : ∀ u : (ZMod L₂)ˣ, u ^ lam = 1) :
    ∀ x : Gam L₁ L₂ ℓ₀, x ^ (lam * ℓ₀) = 1 := by
  intro x
  have h3 : ∀ t : Multiplicative (ZMod ℓ₀), t ^ ℓ₀ = 1 := fun t => by
    rw [← ofAdd_toAdd t, ← ofAdd_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]; rfl
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [Prod.pow_fst, Prod.fst_one]; rw [pow_mul, hlam1 x.1, one_pow]
  · simp only [Prod.pow_snd, Prod.pow_fst, Prod.snd_one, Prod.fst_one]; rw [pow_mul, hlam2 x.2.1, one_pow]
  · simp only [Prod.pow_snd, Prod.snd_one]; rw [mul_comm, pow_mul, h3, one_pow]

private lemma gam_card (L₁ L₂ ℓ₀ : ℕ) [NeZero L₁] [NeZero L₂] [NeZero ℓ₀] :
    Fintype.card (Gam L₁ L₂ ℓ₀) = Nat.totient L₁ * (Nat.totient L₂ * ℓ₀) := by
  simp [Gam, Fintype.card_prod, ZMod.card_units_eq_totient, Fintype.card_multiplicative, ZMod.card]

private lemma usub_card (L₁ L₂ ℓ₀ : ℕ) [NeZero L₁] [NeZero L₂] [NeZero ℓ₀] :
    (Finset.univ.filter (· ∈ Usub L₁ L₂ ℓ₀)).card ≤ Nat.totient L₂ * ℓ₀ := by
  have hinj : Set.InjOn (fun x : Gam L₁ L₂ ℓ₀ => (x.2.1, x.2.2))
      ↑(Finset.univ.filter (· ∈ Usub L₁ L₂ ℓ₀)) := by
    intro x hx y hy hxy
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hx hy
    rw [mem_Usub] at hx hy
    have h3 : x.2.1 = y.2.1 := congrArg Prod.fst hxy
    have h4 : x.2.2 = y.2.2 := congrArg Prod.snd hxy
    exact Prod.ext (hx.1.trans hy.1.symm) (Prod.ext h3 h4)
  have := Finset.card_le_card_of_injOn (s := Finset.univ.filter (· ∈ Usub L₁ L₂ ℓ₀))
    (t := (Finset.univ : Finset ((ZMod L₂)ˣ × Multiplicative (ZMod ℓ₀))))
    (fun x : Gam L₁ L₂ ℓ₀ => (x.2.1, x.2.2)) (fun x _ => Finset.mem_univ _) hinj
  refine this.trans ?_
  simp [Fintype.card_prod, ZMod.card_units_eq_totient, Fintype.card_multiplicative, ZMod.card]

private lemma davenport_num (lam ℓ₀ expA cardA L : ℕ) (hℓ : 0 < ℓ₀) (hlam : 4 * ℓ₀ ^ 2 + 4 ≤ lam)
    (hexp : expA ≤ lam * ℓ₀) (hL : 0 < L) (hcard : cardA ≤ L * ℓ₀) (hcardpos : 0 < cardA)
    (hlog : Real.log (L : ℝ) ≤ (lam : ℝ) / (4 * ℓ₀)) :
    (expA : ℝ) * (1 + Real.log cardA) ≤ ((lam ^ 2 - 1 : ℕ) : ℝ) := by
  have hℓr : (1 : ℝ) ≤ ℓ₀ := by exact_mod_cast hℓ
  have hlr : (4 * (ℓ₀ : ℝ) ^ 2 + 4) ≤ lam := by exact_mod_cast hlam
  have hlpos : (0 : ℝ) < lam := by linarith [sq_nonneg (ℓ₀ : ℝ)]
  have hDr : ((lam ^ 2 - 1 : ℕ) : ℝ) = (lam : ℝ) ^ 2 - 1 := by
    have : 1 ≤ lam ^ 2 := Nat.one_le_pow _ _ (by nlinarith)
    rw [Nat.cast_sub this]; push_cast; ring
  have hexpr : (expA : ℝ) ≤ (lam : ℝ) * ℓ₀ := by exact_mod_cast hexp
  have hlogA : Real.log (cardA : ℝ) ≤ (lam : ℝ) / (4 * ℓ₀) + ℓ₀ := by
    have h4 : (cardA : ℝ) ≤ (L : ℝ) * ℓ₀ := by exact_mod_cast hcard
    have hApos : (0 : ℝ) < (cardA : ℝ) := by exact_mod_cast hcardpos
    have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
    calc Real.log (cardA : ℝ) ≤ Real.log ((L : ℝ) * ℓ₀) := Real.log_le_log hApos h4
      _ = Real.log (L : ℝ) + Real.log ℓ₀ := Real.log_mul hLpos.ne' (by linarith)
      _ ≤ (lam : ℝ) / (4 * ℓ₀) + ℓ₀ := by
          have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ℓ₀ by linarith)
          linarith
  have hlog0 : 0 ≤ Real.log (cardA : ℝ) := Real.log_nonneg (by exact_mod_cast hcardpos)
  have hexp0 : (0 : ℝ) ≤ (expA : ℝ) := Nat.cast_nonneg _
  calc (expA : ℝ) * (1 + Real.log cardA)
      ≤ ((lam : ℝ) * ℓ₀) * (1 + ((lam : ℝ) / (4 * ℓ₀) + ℓ₀)) :=
        mul_le_mul hexpr (by linarith) (by linarith) (by positivity)
    _ = lam * ℓ₀ + (lam : ℝ) ^ 2 / 4 + lam * (ℓ₀ : ℝ) ^ 2 := by field_simp; ring
    _ ≤ ((lam ^ 2 - 1 : ℕ) : ℝ) := by
        rw [hDr]
        have h5 : (ℓ₀ : ℝ) ≤ (ℓ₀ : ℝ) ^ 2 := by nlinarith
        have h6 : (lam : ℝ) * ℓ₀ ≤ lam * (ℓ₀ : ℝ) ^ 2 := mul_le_mul_of_nonneg_left h5 hlpos.le
        have h7 : (lam : ℝ) * (ℓ₀ : ℝ) ^ 2 ≤ lam * ((lam - 4) / 4) :=
          mul_le_mul_of_nonneg_left (by linarith) hlpos.le
        nlinarith

private lemma phi_exp (L₁ L₂ lam ℓ₀ : ℕ) (hL₁ : 0 < L₁) (hℓ : 0 < ℓ₀)
    (hlog : Real.log ((L₁ * L₂ : ℕ) : ℝ) ≤ (lam : ℝ) / (4 * ℓ₀)) (hL₂ : 0 < L₂) :
    (Nat.totient L₂ : ℝ) ≤ Real.exp (lam : ℝ) := by
  have hℓr : (1 : ℝ) ≤ ℓ₀ := by exact_mod_cast hℓ
  have hLpos : (0 : ℝ) < ((L₁ * L₂ : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hL₁ hL₂
  have h1' : (Nat.totient L₂ : ℝ) ≤ ((L₁ * L₂ : ℕ) : ℝ) := by
    exact_mod_cast (Nat.totient_le L₂).trans (Nat.le_mul_of_pos_left _ hL₁)
  have h2' : ((L₁ * L₂ : ℕ) : ℝ) ≤ Real.exp ((lam : ℝ) / (4 * ℓ₀)) := by
    calc ((L₁ * L₂ : ℕ) : ℝ) = Real.exp (Real.log ((L₁ * L₂ : ℕ) : ℝ)) := (Real.exp_log hLpos).symm
      _ ≤ Real.exp ((lam : ℝ) / (4 * ℓ₀)) := Real.exp_le_exp.2 hlog
  refine h1'.trans (h2'.trans (Real.exp_le_exp.2 ?_))
  have hl0 : (0 : ℝ) ≤ lam := Nat.cast_nonneg _
  rw [div_le_iff₀ (by positivity)]
  nlinarith

private theorem main_abstract (L₁ L₂ ℓ₀ M₁ M₂ lam : ℕ) [NeZero L₁] [NeZero L₂] [NeZero ℓ₀]
    (hM₂ : Odd M₂)
    (h1 : ∀ u : (ZMod L₁)ˣ, u ^ (2 * M₁) = 1) (h2 : ∀ u : (ZMod L₂)ˣ, u ^ (2 * M₂) = 1)
    (hc12 : Nat.Coprime M₁ M₂) (hcl : Nat.Coprime (M₁ * M₂) ℓ₀)
    (hlam1 : ∀ u : (ZMod L₁)ˣ, u ^ lam = 1) (hlam2 : ∀ u : (ZMod L₂)ˣ, u ^ lam = 1)
    (hlam : 4 * ℓ₀ ^ 2 + 4 ≤ lam)
    (hlog : Real.log ((L₁ * L₂ : ℕ) : ℝ) ≤ (lam : ℝ) / (4 * ℓ₀))
    (Ps : Finset ℕ) (hPs : Ps.card = lam ^ 10)
    (e : ℕ → Gam L₁ L₂ ℓ₀)
    (he2 : ∀ p ∈ Ps, (((e p).2.1 : (ZMod L₂)ˣ) : ZMod L₂) = (p : ZMod L₂))
    (he3 : ∀ p ∈ Ps, (e p).2.2 = Multiplicative.ofAdd (1 : ZMod ℓ₀))
    (hP : ∀ χ : DirichletCharacter ℂ L₂, χ ≠ 1 → Odd (orderOf χ) →
      ((Ps.filter fun p : ℕ => χ (p : ZMod L₂) = 1).card : ℝ) ≤ (Ps.card : ℝ) / 2)
    (g : Gam L₁ L₂ ℓ₀) (hg : g ∈ Usub L₁ L₂ ℓ₀) :
    (2 : ℝ) ^ Ps.card / (2 * (ℓ₀ : ℝ) ^ 2 * (Nat.totient L₂ : ℝ) * (Ps.card : ℝ) ^ (lam ^ 2)) ≤
      (cnt Ps e g : ℝ) := by
  have hℓ : 0 < ℓ₀ := Nat.pos_of_ne_zero (NeZero.ne ℓ₀)
  have hL₁ : 0 < L₁ := Nat.pos_of_ne_zero (NeZero.ne L₁)
  have hL₂ : 0 < L₂ := Nat.pos_of_ne_zero (NeZero.ne L₂)
  have hℓr : (1 : ℝ) ≤ ℓ₀ := by exact_mod_cast hℓ
  have hl2 : 2 ≤ lam := by nlinarith
  have hN := gam_exp L₁ L₂ ℓ₀ lam hlam1 hlam2
  have hNA : ∀ a : Gam L₁ L₂ ℓ₀ ⧸ Usub L₁ L₂ ℓ₀, a ^ (lam * ℓ₀) = 1 := by
    intro a
    induction a using QuotientGroup.induction_on with
    | H x => rw [← QuotientGroup.mk_pow, hN, QuotientGroup.mk_one]
  have hexp : Monoid.exponent (Gam L₁ L₂ ℓ₀ ⧸ Usub L₁ L₂ ℓ₀) ≤ lam * ℓ₀ := by
    have hdvd : Monoid.exponent (Gam L₁ L₂ ℓ₀ ⧸ Usub L₁ L₂ ℓ₀) ∣ lam * ℓ₀ :=
      Monoid.exponent_dvd.2 (fun a => orderOf_dvd_of_pow_eq_one (hNA a))
    exact Nat.le_of_dvd (Nat.mul_pos (by omega) hℓ) hdvd
  have hcardA : Fintype.card (Gam L₁ L₂ ℓ₀ ⧸ Usub L₁ L₂ ℓ₀) ≤ (L₁ * L₂) * ℓ₀ := by
    refine le_trans (Fintype.card_le_of_surjective QuotientGroup.mk QuotientGroup.mk_surjective) ?_
    rw [gam_card]
    calc Nat.totient L₁ * (Nat.totient L₂ * ℓ₀) ≤ L₁ * (L₂ * ℓ₀) :=
          Nat.mul_le_mul (Nat.totient_le _) (Nat.mul_le_mul_right _ (Nat.totient_le _))
      _ = L₁ * L₂ * ℓ₀ := by ring
  have hD := davenport_num lam ℓ₀ _ _ (L₁ * L₂) hℓ hlam hexp (Nat.mul_pos hL₁ hL₂) hcardA
    Fintype.card_pos hlog
  have h2D : 2 * (lam ^ 2 - 1) ≤ Ps.card := by
    rw [hPs]
    have : 2 * lam ^ 2 ≤ lam ^ 10 := by
      calc 2 * lam ^ 2 ≤ lam * lam ^ 2 := Nat.mul_le_mul_right _ hl2
        _ = lam ^ 3 := by ring
        _ ≤ lam ^ 10 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hcU := cntU_lower Ps e (Usub L₁ L₂ ℓ₀) (lam ^ 2 - 1) hD h2D
  have hD1 : lam ^ 2 - 1 + 1 = lam ^ 2 := by
    have := Nat.one_le_pow 2 lam (by omega); omega
  rw [hD1] at hcU
  have hNpos : 0 < lam * ℓ₀ := Nat.mul_pos (by omega) hℓ
  have hε : ∀ χ : Gam L₁ L₂ ℓ₀ →* ℂ, (∃ u ∈ Usub L₁ L₂ ℓ₀, χ u ≠ 1) →
      ‖∏ p ∈ Ps, (1 + χ (e p))‖ ≤
        2 ^ Ps.card * Real.exp (-((Ps.card : ℝ) / ((lam * ℓ₀ : ℕ) : ℝ) ^ 2)) := by
    intro χ hχ
    exact prod_bound Ps e (lam * ℓ₀) hNpos hN χ
      (char_count_le L₁ L₂ ℓ₀ M₁ M₂ hM₂ h1 h2 hc12 hcl Ps e he2 he3 hP χ hχ)
  have hε0 : (0 : ℝ) ≤ 2 ^ Ps.card * Real.exp (-((Ps.card : ℝ) / ((lam * ℓ₀ : ℕ) : ℝ) ^ 2)) := by
    positivity
  have hcl' := count_lower Ps e (Usub L₁ L₂ ℓ₀) g hg _ hε0 hε
  have hUf := usub_card L₁ L₂ ℓ₀
  have hUfpos : 0 < (Finset.univ.filter (· ∈ Usub L₁ L₂ ℓ₀)).card := by
    apply Finset.card_pos.2; exact ⟨1, by simp⟩
  have hJr : (Ps.card : ℝ) = (lam : ℝ) ^ 10 := by rw [hPs]; push_cast; ring
  have hlpos : (0 : ℝ) < lam := by
    have : 0 < lam := by omega
    exact_mod_cast this
  have hnum := final_num lam ℓ₀ hℓ hlam (Nat.totient L₂ : ℝ) (Nat.cast_nonneg _)
    (phi_exp L₁ L₂ lam ℓ₀ hL₁ hℓ hlog hL₂)
  have hx' : (Ps.card : ℝ) / ((lam * ℓ₀ : ℕ) : ℝ) ^ 2 = (lam : ℝ) ^ 10 / ((lam : ℝ) * ℓ₀) ^ 2 := by
    rw [hJr]; push_cast; ring
  have hB : (Ps.card : ℝ) ^ (lam ^ 2) = (((lam : ℝ) ^ 10) ^ (lam ^ 2)) := by rw [hJr]
  rw [← hx', ← hB] at hnum
  refine num_tail ((2 : ℝ) ^ Ps.card) ((Ps.card : ℝ) ^ (lam ^ 2)) (Nat.totient L₂ : ℝ) (ℓ₀ : ℝ)
    ((Finset.univ.filter (· ∈ Usub L₁ L₂ ℓ₀)).card : ℝ) (cntU Ps e (Usub L₁ L₂ ℓ₀) : ℝ)
    (cnt Ps e g : ℝ) ((Ps.card : ℝ) / ((lam * ℓ₀ : ℕ) : ℝ) ^ 2) (by positivity)
    (by rw [hJr]; positivity) (by exact_mod_cast Nat.totient_pos.2 hL₂) hℓr
    (by exact_mod_cast hUfpos) (by exact_mod_cast hUf) hcU hnum hcl'




private lemma eq_one_of_cast (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime) [NeZero (∏ q ∈ Q, q)]
    (z : ZMod (∏ q ∈ Q, q))
    (h : ∀ q ∈ Q, ∀ hq : q ∣ ∏ q ∈ Q, q, (ZMod.castHom hq (ZMod q)) z = 1) : z = 1 := by
  have hn : (((z - 1).val : ℕ) : ZMod (∏ q ∈ Q, q)) = z - 1 := ZMod.natCast_zmod_val _
  have hdvd : ∏ q ∈ Q, q ∣ (z - 1).val := by
    apply Finset.prod_primes_dvd (z - 1).val (fun q hq => (hQ q hq).prime)
    intro q hq
    have hqL : q ∣ ∏ q ∈ Q, q := Finset.dvd_prod_of_mem _ hq
    have h1 := h q hq hqL
    rw [← ZMod.natCast_eq_zero_iff ((z - 1).val) q]
    have h2 : (((z - 1).val : ℕ) : ZMod q) =
        ZMod.castHom hqL (ZMod q) (((z - 1).val : ℕ) : ZMod (∏ q ∈ Q, q)) := by rw [map_natCast]
    rw [h2, hn, map_sub, h1, map_one, sub_self]
  have h3 : (((z - 1).val : ℕ) : ZMod (∏ q ∈ Q, q)) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hdvd
  rw [hn] at h3
  exact sub_eq_zero.1 h3

private lemma units_exp (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ Odd ((q - 1) / 2))
    [NeZero (∏ q ∈ Q, q)] (u : (ZMod (∏ q ∈ Q, q))ˣ) :
    u ^ (2 * ∏ q ∈ Q, (q - 1) / 2) = 1 := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, Units.val_one]
  apply eq_one_of_cast Q (fun q hq => (hQ q hq).1)
  intro q hq hqL
  haveI : Fact q.Prime := ⟨(hQ q hq).1⟩
  have hu := ZMod.units_pow_card_sub_one_eq_one q (ZMod.unitsMap hqL u)
  have hq2 : q ≠ 2 := by
    rintro rfl
    have := (hQ 2 hq).2
    norm_num at this
  have hqodd : Odd q := (hQ q hq).1.odd_of_ne_two hq2
  have hdvd : q - 1 ∣ 2 * ∏ q ∈ Q, (q - 1) / 2 := by
    have h2 : q - 1 = 2 * ((q - 1) / 2) := (Nat.two_mul_div_two_of_even (Nat.Odd.sub_odd hqodd odd_one)).symm
    rw [h2]
    exact Nat.mul_dvd_mul_left 2 (Finset.dvd_prod_of_mem (fun q => (q - 1) / 2) hq)
  have hu2 : (ZMod.unitsMap hqL u) ^ (2 * ∏ q ∈ Q, (q - 1) / 2) = 1 := by
    obtain ⟨c, hc⟩ := hdvd
    rw [hc, pow_mul, hu, one_pow]
  have h3 : (ZMod.castHom hqL (ZMod q)) (u : ZMod (∏ q ∈ Q, q)) = ((ZMod.unitsMap hqL u : (ZMod q)ˣ) : ZMod q) :=
    (ZMod.unitsMap_val hqL u).symm
  rw [map_pow, h3, ← Units.val_pow_eq_pow_val, hu2, Units.val_one]

open LarsenShiftedCarmichael in
private lemma units_carLam (L₁ L : ℕ) [NeZero L₁] [NeZero L] (h : L₁ ∣ L) (u : (ZMod L₁)ˣ) :
    u ^ carLam L = 1 := by
  obtain ⟨v, rfl⟩ := ZMod.unitsMap_surjective h u
  rw [← map_pow]
  unfold carLam
  rw [Monoid.pow_exponent_eq_one, map_one]

private lemma odd_prod_half (Q : Finset ℕ) (hQ : ∀ q ∈ Q, Odd ((q - 1) / 2)) : Odd (∏ q ∈ Q, (q - 1) / 2) :=
  Finset.prod_induction _ Odd (fun a b ha hb => ha.mul hb) odd_one hQ

/-- The pool element attached to a natural number. -/
private noncomputable def pe (L₁ L₂ ℓ₀ : ℕ) (p : ℕ) : Gam L₁ L₂ ℓ₀ :=
  if h : Nat.Coprime p L₁ ∧ Nat.Coprime p L₂ then
    (ZMod.unitOfCoprime p h.1, ZMod.unitOfCoprime p h.2, Multiplicative.ofAdd (1 : ZMod ℓ₀))
  else 1

private lemma prod_pe_eq_iff (L₁ L₂ ℓ₀ : ℕ) [NeZero ℓ₀] (S : Finset ℕ)
    (hS : ∀ p ∈ S, Nat.Coprime p L₁ ∧ Nat.Coprime p L₂) (sq w : ℕ) (hsq : Nat.Coprime sq L₂) :
    (∏ p ∈ S, pe L₁ L₂ ℓ₀ p = ((1 : (ZMod L₁)ˣ), ZMod.unitOfCoprime sq hsq,
        Multiplicative.ofAdd (w : ZMod ℓ₀))) ↔
      (S.card ≡ w [MOD ℓ₀] ∧ (∏ p ∈ S, p) ≡ 1 [MOD L₁] ∧ (∏ p ∈ S, p) ≡ sq [MOD L₂]) := by
  have h1 : ∀ p ∈ S, (((pe L₁ L₂ ℓ₀ p).1 : (ZMod L₁)ˣ) : ZMod L₁) = (p : ZMod L₁) := by
    intro p hp; simp [pe, dif_pos (hS p hp)]
  have h2 : ∀ p ∈ S, (((pe L₁ L₂ ℓ₀ p).2.1 : (ZMod L₂)ˣ) : ZMod L₂) = (p : ZMod L₂) := by
    intro p hp; simp [pe, dif_pos (hS p hp)]
  have h3 : ∀ p ∈ S, (pe L₁ L₂ ℓ₀ p).2.2 = Multiplicative.ofAdd (1 : ZMod ℓ₀) := by
    intro p hp; simp [pe, dif_pos (hS p hp)]
  have e1 : ((((∏ p ∈ S, pe L₁ L₂ ℓ₀ p).1 : (ZMod L₁)ˣ)) : ZMod L₁) = ((∏ p ∈ S, p : ℕ) : ZMod L₁) := by
    rw [Prod.fst_prod, Units.coe_prod, Nat.cast_prod]
    exact Finset.prod_congr rfl h1
  have e2 : ((((∏ p ∈ S, pe L₁ L₂ ℓ₀ p).2.1 : (ZMod L₂)ˣ)) : ZMod L₂) = ((∏ p ∈ S, p : ℕ) : ZMod L₂) := by
    rw [Prod.snd_prod, Prod.fst_prod, Units.coe_prod, Nat.cast_prod]
    exact Finset.prod_congr rfl h2
  have e3 : (∏ p ∈ S, pe L₁ L₂ ℓ₀ p).2.2 = Multiplicative.ofAdd (S.card : ZMod ℓ₀) := by
    rw [Prod.snd_prod, Prod.snd_prod, Finset.prod_congr rfl h3, Finset.prod_const, ← ofAdd_nsmul,
      nsmul_one]
  have c1 : (∏ p ∈ S, pe L₁ L₂ ℓ₀ p).1 = 1 ↔ (∏ p ∈ S, p) ≡ 1 [MOD L₁] := by
    rw [Units.ext_iff, e1, Units.val_one, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
  have c2 : (∏ p ∈ S, pe L₁ L₂ ℓ₀ p).2.1 = ZMod.unitOfCoprime sq hsq ↔ (∏ p ∈ S, p) ≡ sq [MOD L₂] := by
    rw [Units.ext_iff, e2, ZMod.coe_unitOfCoprime, ZMod.natCast_eq_natCast_iff]
  have c3 : (∏ p ∈ S, pe L₁ L₂ ℓ₀ p).2.2 = Multiplicative.ofAdd (w : ZMod ℓ₀) ↔ S.card ≡ w [MOD ℓ₀] := by
    rw [e3, Multiplicative.ofAdd.injective.eq_iff, ZMod.natCast_eq_natCast_iff]
  rw [Prod.ext_iff, Prod.ext_iff]
  show (∏ p ∈ S, pe L₁ L₂ ℓ₀ p).1 = 1 ∧ ((∏ p ∈ S, pe L₁ L₂ ℓ₀ p).2.1 = ZMod.unitOfCoprime sq hsq ∧
    (∏ p ∈ S, pe L₁ L₂ ℓ₀ p).2.2 = Multiplicative.ofAdd (w : ZMod ℓ₀)) ↔ _
  rw [c1, c2, c3]
  tauto





end P246dProd


open LarsenShiftedCarmichael in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246d_products (ℓ₀ : ℕ) (hℓ₀ : 0 < ℓ₀) (w : ℕ) (hw : ∃ u : ℕ, w ≡ 2 * u [MOD ℓ₀]) :
    ∃ l₀ : ℕ, ∀ (Q₁ Q₂ P : Finset ℕ),
      (∀ q ∈ Q₁ ∪ Q₂, q.Prime ∧ Odd ((q - 1) / 2) ∧ Nat.Coprime ((q - 1) / 2) ℓ₀) →
      Disjoint Q₁ Q₂ → (∀ q₁ ∈ Q₁, ∀ q₂ ∈ Q₂, Nat.Coprime ((q₁ - 1) / 2) ((q₂ - 1) / 2)) →
      l₀ ≤ carLam (∏ q ∈ Q₁ ∪ Q₂, q) →
      Real.log ((∏ q ∈ Q₁ ∪ Q₂, q : ℕ) : ℝ) ≤ (carLam (∏ q ∈ Q₁ ∪ Q₂, q) : ℝ) / (4 * ℓ₀) →
      P.card = carLam (∏ q ∈ Q₁ ∪ Q₂, q) ^ 10 → (∀ p ∈ P, p.Prime ∧ Nat.Coprime p (∏ q ∈ Q₁ ∪ Q₂, q)) →
      (∀ χ : DirichletCharacter ℂ (∏ q ∈ Q₂, q), χ ≠ 1 → Odd (orderOf χ) →
          (((P.filter fun p : ℕ => χ (p : ZMod (∏ q ∈ Q₂, q)) = 1).card : ℕ) : ℝ) ≤ (P.card : ℝ) / 2) →
      ∀ sq : ℕ, IsSquare (sq : ZMod (∏ q ∈ Q₂, q)) → Nat.Coprime sq (∏ q ∈ Q₂, q) →
        (2 : ℝ) ^ P.card / (2 * (ℓ₀ : ℝ) ^ 2 * (Nat.totient (∏ q ∈ Q₂, q) : ℝ) *
            (P.card : ℝ) ^ (carLam (∏ q ∈ Q₁ ∪ Q₂, q) ^ 2)) ≤
          (((P.powerset.filter fun S => S.card ≡ w [MOD ℓ₀] ∧ (∏ p ∈ S, p) ≡ 1 [MOD ∏ q ∈ Q₁, q] ∧
              (∏ p ∈ S, p) ≡ sq [MOD ∏ q ∈ Q₂, q]).card : ℕ) : ℝ) := by
  classical
  refine ⟨4 * ℓ₀ ^ 2 + 4, ?_⟩
  intro Q₁ Q₂ P hQ hdisj hcross hl hlog hPc hPp hχ sq hsq hcop
  haveI : NeZero ℓ₀ := ⟨hℓ₀.ne'⟩
  have hQ1 : ∀ q ∈ Q₁, q.Prime ∧ Odd ((q - 1) / 2) := fun q hq =>
    ⟨(hQ q (Finset.mem_union_left _ hq)).1, (hQ q (Finset.mem_union_left _ hq)).2.1⟩
  have hQ2 : ∀ q ∈ Q₂, q.Prime ∧ Odd ((q - 1) / 2) := fun q hq =>
    ⟨(hQ q (Finset.mem_union_right _ hq)).1, (hQ q (Finset.mem_union_right _ hq)).2.1⟩
  have hL₁ : 0 < ∏ q ∈ Q₁, q := Finset.prod_pos (fun q hq => (hQ1 q hq).1.pos)
  have hL₂ : 0 < ∏ q ∈ Q₂, q := Finset.prod_pos (fun q hq => (hQ2 q hq).1.pos)
  haveI : NeZero (∏ q ∈ Q₁, q) := ⟨hL₁.ne'⟩
  haveI : NeZero (∏ q ∈ Q₂, q) := ⟨hL₂.ne'⟩
  have hLeq : ∏ q ∈ Q₁ ∪ Q₂, q = (∏ q ∈ Q₁, q) * ∏ q ∈ Q₂, q := Finset.prod_union hdisj
  haveI : NeZero (∏ q ∈ Q₁ ∪ Q₂, q) := ⟨by rw [hLeq]; exact (Nat.mul_pos hL₁ hL₂).ne'⟩
  have hlam1 : ∀ u : (ZMod (∏ q ∈ Q₁, q))ˣ, u ^ carLam (∏ q ∈ Q₁ ∪ Q₂, q) = 1 :=
    fun u => P246dProd.units_carLam _ _ (by rw [hLeq]; exact Dvd.intro _ rfl) u
  have hlam2 : ∀ u : (ZMod (∏ q ∈ Q₂, q))ˣ, u ^ carLam (∏ q ∈ Q₁ ∪ Q₂, q) = 1 :=
    fun u => P246dProd.units_carLam _ _ (by rw [hLeq]; exact Dvd.intro_left _ rfl) u
  have hM₂ : Odd (∏ q ∈ Q₂, (q - 1) / 2) := P246dProd.odd_prod_half Q₂ (fun q hq => (hQ2 q hq).2)
  have hc12 : Nat.Coprime (∏ q ∈ Q₁, (q - 1) / 2) (∏ q ∈ Q₂, (q - 1) / 2) :=
    Nat.Coprime.prod_left (fun q₁ hq₁ => Nat.Coprime.prod_right (fun q₂ hq₂ => hcross q₁ hq₁ q₂ hq₂))
  have hcl : Nat.Coprime ((∏ q ∈ Q₁, (q - 1) / 2) * ∏ q ∈ Q₂, (q - 1) / 2) ℓ₀ :=
    Nat.Coprime.mul_left
      (Nat.Coprime.prod_left (fun q hq => (hQ q (Finset.mem_union_left _ hq)).2.2))
      (Nat.Coprime.prod_left (fun q hq => (hQ q (Finset.mem_union_right _ hq)).2.2))
  have hcopP : ∀ p ∈ P, Nat.Coprime p (∏ q ∈ Q₁, q) ∧ Nat.Coprime p (∏ q ∈ Q₂, q) := by
    intro p hp
    have := (hPp p hp).2
    rw [hLeq] at this
    exact Nat.coprime_mul_iff_right.1 this
  have hlog' : Real.log (((∏ q ∈ Q₁, q) * ∏ q ∈ Q₂, q : ℕ) : ℝ) ≤
      (carLam (∏ q ∈ Q₁ ∪ Q₂, q) : ℝ) / (4 * ℓ₀) := by rw [← hLeq]; exact hlog
  -- the target class
  have hg : ((1 : (ZMod (∏ q ∈ Q₁, q))ˣ), ZMod.unitOfCoprime sq hcop,
      Multiplicative.ofAdd (w : ZMod ℓ₀)) ∈ P246dProd.Usub (∏ q ∈ Q₁, q) (∏ q ∈ Q₂, q) ℓ₀ := by
    rw [P246dProd.mem_Usub]
    refine ⟨rfl, ?_, ?_⟩
    · obtain ⟨r, hr⟩ := hsq
      have hun : IsUnit (r * r) := hr ▸ (ZMod.unitOfCoprime sq hcop).isUnit
      have hr' : IsUnit r := isUnit_of_mul_isUnit_left hun
      refine ⟨hr'.unit, ?_⟩
      apply Units.ext
      simp [pow_two, ← hr]
    · obtain ⟨u, hu⟩ := hw
      refine ⟨Multiplicative.ofAdd (u : ZMod ℓ₀), ?_⟩
      show Multiplicative.ofAdd (u : ZMod ℓ₀) ^ 2 = Multiplicative.ofAdd (w : ZMod ℓ₀)
      rw [← ofAdd_nsmul]
      congr 1
      have := (ZMod.natCast_eq_natCast_iff w (2 * u) ℓ₀).2 hu
      rw [this]; push_cast; simp [two_nsmul, two_mul]
  generalize hlam : carLam (∏ q ∈ Q₁ ∪ Q₂, q) = lam at hl hlog' hPc hlam1 hlam2 ⊢
  have hmain := P246dProd.main_abstract (∏ q ∈ Q₁, q) (∏ q ∈ Q₂, q) ℓ₀ _ _ lam hM₂
    (P246dProd.units_exp Q₁ hQ1) (P246dProd.units_exp Q₂ hQ2) hc12 hcl hlam1 hlam2 hl hlog' P hPc
    (P246dProd.pe (∏ q ∈ Q₁, q) (∏ q ∈ Q₂, q) ℓ₀)
    (fun p hp => by simp [P246dProd.pe, dif_pos (hcopP p hp)])
    (fun p hp => by simp [P246dProd.pe, dif_pos (hcopP p hp)])
    hχ _ hg
  have hcnt : P246dProd.cnt P (P246dProd.pe (∏ q ∈ Q₁, q) (∏ q ∈ Q₂, q) ℓ₀)
      ((1 : (ZMod (∏ q ∈ Q₁, q))ˣ), ZMod.unitOfCoprime sq hcop, Multiplicative.ofAdd (w : ZMod ℓ₀)) =
      (P.powerset.filter fun S => S.card ≡ w [MOD ℓ₀] ∧ (∏ p ∈ S, p) ≡ 1 [MOD ∏ q ∈ Q₁, q] ∧
        (∏ p ∈ S, p) ≡ sq [MOD ∏ q ∈ Q₂, q]).card := by
    unfold P246dProd.cnt
    congr 1
    ext S
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hS, h⟩
      exact ⟨hS, (P246dProd.prod_pe_eq_iff _ _ _ S
        (fun p hp => hcopP p (Finset.mem_powerset.1 hS hp)) sq w hcop).1 h⟩
    · rintro ⟨hS, h⟩
      exact ⟨hS, (P246dProd.prod_pe_eq_iff _ _ _ S
        (fun p hp => hcopP p (Finset.mem_powerset.1 hS hp)) sq w hcop).2 h⟩
  rw [hcnt] at hmain
  exact hmain
