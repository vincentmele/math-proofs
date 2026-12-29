/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `L2MinusVanishing.p245e_fl_polylog`, Prove2Me theorem 3faa7dea-1e34-58ac-bf21-55ce67f1de7d
  https://prove2.me/theorems/3faa7dea-1e34-58ac-bf21-55ce67f1de7d
Submission ccd736d8-e84f-4cfb-ab86-cf6666c67d7a by vincentmele,
  submitted 2026-12-27 01:52 UTC, accepted 2026-12-27 01:55 UTC.
Statement by vincentmele, published 2026-12-27 01:38 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 01:55 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_L2MinusVanishing_p245e_fl_polylog`;
  7 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import Theorems.Thm_ArtinPrimitiveRoots_mertens_product

open L2MinusVanishing

namespace P245Epl

private lemma prod_mono_of_one_le {α : Type*} [DecidableEq α] {s t : Finset α} (h : s ⊆ t) (f : α → ℝ)
    (hf : ∀ a ∈ t, 1 ≤ f a) : ∏ a ∈ s, f a ≤ ∏ a ∈ t, f a := by
  rw [← Finset.prod_sdiff h]
  have h1 : 1 ≤ ∏ a ∈ t \ s, f a := by
    calc (1 : ℝ) = ∏ a ∈ t \ s, (1 : ℝ) := by simp
      _ ≤ ∏ a ∈ t \ s, f a :=
        Finset.prod_le_prod (fun _ _ => zero_le_one) fun a ha => hf a (Finset.mem_sdiff.1 ha).1
  have h0 : 0 ≤ ∏ a ∈ s, f a :=
    Finset.prod_nonneg fun a ha => (zero_le_one.trans (hf a (h ha)))
  nlinarith

/-- `∏_{p ≤ y} (1 - 1/p)⁻¹` -/
private noncomputable def gp (y : ℝ) : ℝ := ∏ p ∈ (Finset.range (⌊y⌋₊ + 1)).filter Nat.Prime, (1 - 1 / (p : ℝ))⁻¹

private lemma factor_ge_one {p : ℕ} (hp : p.Prime) : 1 ≤ (1 - 1 / (p : ℝ))⁻¹ := by
  have : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h3 : 0 < 1 - 1 / (p : ℝ) := by
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) this
    linarith
  rw [one_le_inv₀ h3]
  have : 0 < 1 / (p : ℝ) := by positivity
  linarith

private lemma gp_ge_one (y : ℝ) : 1 ≤ gp y := by
  unfold gp
  calc (1 : ℝ) = ∏ p ∈ (Finset.range (⌊y⌋₊ + 1)).filter Nat.Prime, (1 : ℝ) := by simp
    _ ≤ _ := Finset.prod_le_prod (fun _ _ => zero_le_one) fun p hp =>
        factor_ge_one (Finset.mem_filter.1 hp).2

private lemma mertens_bound : ∃ CM : ℝ, 1 ≤ CM ∧ ∀ y : ℝ, 2 ≤ y → gp y ≤ CM * Real.log y := by
  have hT := ArtinPrimitiveRoots.mertens_product
  have hc : 0 < Real.exp (-Real.eulerMascheroniConstant) := Real.exp_pos _
  have hev := hT.eventually (lt_mem_nhds (show Real.exp (-Real.eulerMascheroniConstant) / 2 <
    Real.exp (-Real.eulerMascheroniConstant) by linarith))
  obtain ⟨y0, hy0⟩ := Filter.eventually_atTop.1 hev
  set c := Real.exp (-Real.eulerMascheroniConstant) / 2 with hcdef
  have hcpos : 0 < c := by positivity
  set y1 := max y0 2 with hy1
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hgp_mono : ∀ y y' : ℝ, y ≤ y' → gp y ≤ gp y' := by
    intro y y' h
    unfold gp
    apply prod_mono_of_one_le
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
      exact ⟨by have := Nat.floor_le_floor h; omega, hp.2⟩
    · intro p hp
      exact factor_ge_one (Finset.mem_filter.1 hp).2
  refine ⟨max (max 1 (1 / c)) (gp y1 / Real.log 2), le_trans (le_max_left _ _) (le_max_left _ _), ?_⟩
  intro y hy
  have hlogy : 0 < Real.log y := Real.log_pos (by linarith)
  by_cases hyy : y1 ≤ y
  · have h1 := hy0 y (le_trans (le_max_left _ _) hyy)
    have hmp : ArtinPrimitiveRoots.mertensProduct y * Real.log y > c := h1
    have hgp : gp y = (ArtinPrimitiveRoots.mertensProduct y)⁻¹ := by
      unfold gp ArtinPrimitiveRoots.mertensProduct
      rw [Finset.prod_inv_distrib]
    rw [hgp]
    have hmpos : 0 < ArtinPrimitiveRoots.mertensProduct y := by
      by_contra hneg
      push_neg at hneg
      have : ArtinPrimitiveRoots.mertensProduct y * Real.log y ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hneg hlogy.le
      linarith
    rw [inv_eq_one_div, div_le_iff₀ hmpos]
    have : 1 / c ≤ max (max 1 (1 / c)) (gp y1 / Real.log 2) := le_trans (le_max_right _ _) (le_max_left _ _)
    have h3 : 1 ≤ (1 / c) * c := by rw [one_div, inv_mul_cancel₀ hcpos.ne']
    calc (1 : ℝ) ≤ (1 / c) * c := h3
      _ ≤ (1 / c) * (ArtinPrimitiveRoots.mertensProduct y * Real.log y) :=
          mul_le_mul_of_nonneg_left hmp.le (by positivity)
      _ ≤ max (max 1 (1 / c)) (gp y1 / Real.log 2) * (ArtinPrimitiveRoots.mertensProduct y * Real.log y) :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = max (max 1 (1 / c)) (gp y1 / Real.log 2) * Real.log y * ArtinPrimitiveRoots.mertensProduct y := by ring
  · push_neg at hyy
    calc gp y ≤ gp y1 := hgp_mono y y1 hyy.le
      _ = (gp y1 / Real.log 2) * Real.log 2 := by field_simp
      _ ≤ (gp y1 / Real.log 2) * Real.log y := by
          apply mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) hy)
          have := gp_ge_one y1
          positivity
      _ ≤ max (max 1 (1 / c)) (gp y1 / Real.log 2) * Real.log y :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hlogy.le


private lemma factor_le_pow_m (m : ℕ) {p : ℕ} (hp : p.Prime) :
    1 + (m : ℝ) / p ≤ ((1 - 1 / (p : ℝ))⁻¹) ^ m := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hp0 : (0 : ℝ) < p := by linarith
  have e : (1 - 1 / (p : ℝ))⁻¹ = 1 + 1 / ((p : ℝ) - 1) := by
    field_simp
    ring
  rw [e]
  have := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / ((p : ℝ) - 1) by
    have : 0 < 1 / ((p : ℝ) - 1) := by positivity
    linarith) m
  have h3 : (m : ℝ) / p ≤ (m : ℝ) * (1 / ((p : ℝ) - 1)) := by
    rw [mul_one_div]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg m) hp1 (by linarith)
  linarith

private lemma sum_sqfree_m (m : ℕ) (D : Finset ℕ) (y : ℝ) (hD : ∀ d ∈ D, Squarefree d ∧ (d : ℝ) ≤ y) :
    ∑ d ∈ D, (m : ℝ) ^ d.primeFactors.card / d ≤ gp y ^ m := by
  classical
  set P := (Finset.range (⌊y⌋₊ + 1)).filter Nat.Prime with hP
  set h : ℕ → ℝ := fun p => (m : ℝ) / p with hh
  have hnn : ∀ p ∈ P, 0 ≤ h p := fun p hp => by
    simp only [hh]; positivity
  have e1 : ∀ d ∈ D, (m : ℝ) ^ d.primeFactors.card / d = ∏ p ∈ d.primeFactors, h p := by
    intro d hd
    have hdR : (d : ℝ) = ∏ ℓ ∈ d.primeFactors, (ℓ : ℝ) := by
      conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree (hD d hd).1]
      push_cast; rfl
    have : (m : ℝ) ^ d.primeFactors.card = ∏ p ∈ d.primeFactors, (m : ℝ) := by simp
    rw [this, hdR, ← Finset.prod_div_distrib]
  have hsub : ∀ d ∈ D, d.primeFactors ∈ P.powerset := by
    intro d hd
    rw [Finset.mem_powerset]
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.le_of_dvd (hD d hd).1.ne_zero.bot_lt (Nat.dvd_of_mem_primeFactors hp)
    simp only [hP, Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, hpp⟩
    have : p ≤ ⌊y⌋₊ := Nat.le_floor (le_trans (by exact_mod_cast hpd) (hD d hd).2)
    omega
  calc ∑ d ∈ D, (m : ℝ) ^ d.primeFactors.card / d
      = ∑ d ∈ D, ∏ p ∈ d.primeFactors, h p := Finset.sum_congr rfl e1
    _ = ∑ t ∈ D.image Nat.primeFactors, ∏ p ∈ t, h p := by
        rw [Finset.sum_image]
        intro d1 hd1 d2 hd2 hEq
        rw [← Nat.prod_primeFactors_of_squarefree (hD d1 hd1).1,
          ← Nat.prod_primeFactors_of_squarefree (hD d2 hd2).1]
        rw [hEq]
    _ ≤ ∑ t ∈ P.powerset, ∏ p ∈ t, h p := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro t ht
          obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 ht
          exact hsub d hd
        · intro t ht _
          exact Finset.prod_nonneg fun p hp => hnn p (Finset.mem_powerset.1 ht hp)
    _ = ∏ p ∈ P, (1 + h p) := (Finset.prod_one_add P).symm
    _ ≤ ∏ p ∈ P, ((1 - 1 / (p : ℝ))⁻¹) ^ m := by
        apply Finset.prod_le_prod
        · intro p hp
          have := hnn p hp
          linarith
        · intro p hp
          exact factor_le_pow_m m (Finset.mem_filter.1 hp).2
    _ = gp y ^ m := by
        unfold gp
        rw [Finset.prod_pow]

end P245Epl

open P245Epl in
theorem _root_.P2MRelease.sol_L2MinusVanishing_p245e_fl_polylog (m : ℕ) : ∃ M : ℝ, 0 < M ∧ ∀ y : ℝ, 2 ≤ y → ∀ D : Finset ℕ,
    (∀ d ∈ D, Squarefree d ∧ (d : ℝ) ≤ y) →
      ∑ d ∈ D, (m : ℝ) ^ d.primeFactors.card / d ≤ M * Real.log y ^ m := by
  obtain ⟨CM, hCM1, hCM⟩ := mertens_bound
  refine ⟨CM ^ m, by positivity, ?_⟩
  intro y hy D hD
  refine (sum_sqfree_m m D y hD).trans ?_
  have h := hCM y hy
  have h0 : 0 ≤ gp y := le_trans zero_le_one (gp_ge_one y)
  calc gp y ^ m ≤ (CM * Real.log y) ^ m := pow_le_pow_left₀ h0 h m
    _ = CM ^ m * Real.log y ^ m := mul_pow _ _ _
