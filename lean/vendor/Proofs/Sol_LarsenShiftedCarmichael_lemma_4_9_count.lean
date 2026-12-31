/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.lemma_4_9_count`, Prove2Me theorem d9621c19-2251-5251-ae61-0fc154899a46
  https://prove2.me/theorems/d9621c19-2251-5251-ae61-0fc154899a46
Submission 0026a156-80e9-4e46-948a-2cea77182b67 by vincentmele,
  submitted 2026-12-29 19:44 UTC, accepted 2026-12-29 19:46 UTC.
Statement by vincentmele, published 2026-12-29 18:20 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-29 19:46 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_lemma_4_9_count`;
  20 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace P257E6
open Finset
open scoped Classical

/-! ### Characters of a finite commutative group, as additive characters of the additive copy -/

private abbrev Dual (Γ : Type) [CommGroup Γ] : Type := AddChar (Additive Γ) ℂ

private noncomputable def ev {Γ : Type} [CommGroup Γ] (ψ : Dual Γ) (x : Γ) : ℂ := ψ (Additive.ofMul x)

private lemma ev_mul {Γ : Type} [CommGroup Γ] (ψ : Dual Γ) (x y : Γ) : ev ψ (x * y) = ev ψ x * ev ψ y :=
  AddChar.map_add_eq_mul ψ (Additive.ofMul x) (Additive.ofMul y)

private lemma ev_one {Γ : Type} [CommGroup Γ] (ψ : Dual Γ) : ev ψ 1 = 1 :=
  AddChar.map_zero_eq_one ψ

private lemma norm_ev {Γ : Type} [CommGroup Γ] [Finite Γ] (ψ : Dual Γ) (x : Γ) : ‖ev ψ x‖ = 1 :=
  AddChar.norm_apply ψ _

/-- The character as a monoid homomorphism. -/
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

/-! ### The Fourier expansion of a count -/

/-- Abstract Fourier expansion: a finite family of characters `χ ψ` with the orthogonality
relation `∑ χ ψ w = c [w = 1]`. -/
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

/-! ### Characters of `G₁ × G₂ × G₃ × H` built from `G₁ × H`, `G₂`, `G₃` -/

section Triple
variable {G₁ G₂ G₃ H : Type} [CommGroup G₁] [CommGroup G₂] [CommGroup G₃] [CommGroup H]
  [Fintype G₁] [Fintype G₂] [Fintype G₃] [Fintype H]

/-- The character `z ↦ ψ₁(z₁, z₄) ψ₂(z₂) ψ₃(z₃)`. -/
private noncomputable def chiHom (ψ : Dual (G₁ × H) × Dual G₂ × Dual G₃) : (G₁ × G₂ × G₃ × H) →* ℂ where
  toFun z := ev ψ.1 (z.1, z.2.2.2) * ev ψ.2.1 z.2.1 * ev ψ.2.2 z.2.2.1
  map_one' := by
    have h : ((1 : G₁), (1 : H)) = 1 := rfl
    simp [h, ev_one]
  map_mul' x y := by
    simp only [Prod.fst_mul, Prod.snd_mul, ← Prod.mk_mul_mk, ev_mul]
    ring

private lemma chiHom_apply (ψ : Dual (G₁ × H) × Dual G₂ × Dual G₃) (z : G₁ × G₂ × G₃ × H) :
    chiHom ψ z = ev ψ.1 (z.1, z.2.2.2) * ev ψ.2.1 z.2.1 * ev ψ.2.2 z.2.2.1 := rfl

private lemma norm_chiHom (ψ : Dual (G₁ × H) × Dual G₂ × Dual G₃) (z : G₁ × G₂ × G₃ × H) :
    ‖chiHom ψ z‖ = 1 := by
  rw [chiHom_apply, norm_mul, norm_mul, norm_ev, norm_ev, norm_ev]; norm_num

private lemma sum_chiHom (w : G₁ × G₂ × G₃ × H) :
    ∑ ψ : Dual (G₁ × H) × Dual G₂ × Dual G₃, chiHom ψ w =
      ((Fintype.card (G₁ × H) * Fintype.card G₂ * Fintype.card G₃ : ℕ) : ℂ) *
        if w = 1 then 1 else 0 := by
  obtain ⟨w1, w2, w3, w4⟩ := w
  have e : ∀ ψ : Dual (G₁ × H) × Dual G₂ × Dual G₃, chiHom ψ (w1, w2, w3, w4) =
      ev ψ.1 (w1, w4) * ev ψ.2.1 w2 * ev ψ.2.2 w3 := fun ψ => rfl
  simp only [e]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  have h1 : ∀ x : Dual (G₁ × H), ∑ y : Dual G₂, ∑ z : Dual G₃,
      ev x (w1, w4) * ev y w2 * ev z w3 = ev x (w1, w4) * (∑ y : Dual G₂, ev y w2) * ∑ z : Dual G₃, ev z w3 := by
    intro x
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
  simp only [h1, ← Finset.sum_mul]
  rw [sum_ev (w1, w4), sum_ev w2, sum_ev w3]
  by_cases h1' : w1 = 1 <;> by_cases h2' : w2 = 1 <;> by_cases h3' : w3 = 1 <;>
    by_cases h4' : w4 = 1 <;> simp [h1', h2', h3', h4', Prod.mk_eq_one] <;> push_cast <;> ring

end Triple

/-! ### Transport of the count to `Fin` -/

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

/-! ### The lower bound for a good `J'`-subset -/

section Good
variable {ι G₁ G₂ G₃ H : Type} [CommGroup G₁] [CommGroup G₂] [CommGroup G₃] [CommGroup H]
  [Fintype G₁] [Fintype G₂] [Fintype G₃] [Fintype H]

private lemma cos_pos_aux (lam : ℝ) (hlam : 2 ≤ lam) : 0 < Real.cos (1 / (2 * lam ^ 2)) := by
  apply Real.cos_pos_of_mem_Ioo
  have h4 : (4 : ℝ) ≤ lam ^ 2 := by nlinarith
  constructor
  · have : 0 < 1 / (2 * lam ^ 2) := by positivity
    linarith [Real.pi_pos]
  · have : 1 / (2 * lam ^ 2) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith [Real.pi_gt_three]

private lemma two_lam_sq_le (lam : ℝ) (hlam : 2 ≤ lam) : 2 * lam ^ 2 ≤ lam ^ 10 := by
  have h8 : (2 : ℝ) ^ 8 ≤ lam ^ 8 := pow_le_pow_left₀ (by norm_num) hlam 8
  have h10 : lam ^ 10 = lam ^ 2 * lam ^ 8 := by ring
  rw [h10]
  nlinarith [sq_nonneg lam]

private lemma term_bound (a : ι → G₁ × G₂ × G₃ × H) (lam : ℝ) (hlam : 2 ≤ lam) (J' : ℕ)
    (P₀ Ps : Finset ι) (hsub : P₀ ⊆ Ps) (hPs : Ps.card = J')
    (hL15 : ∀ χ : (G₁ × G₂ × G₃ × H) →* ℂ, (∃ x : G₂, χ (1, x, 1, 1) ≠ 1) →
      ∏ p ∈ P₀, ‖1 + χ (a p)‖ / 2 ≤ Real.exp (-lam ^ 5))
    (hF : ∀ χ : (G₁ × G₂ × G₃ × H) →* ℂ, (∀ x : G₂, χ (1, x, 1, 1) = 1) →
      (∃ x : G₃, χ (1, 1, x, 1) ≠ 1) → ∀ p ∈ Ps, ‖1 + χ (a p)‖ / 2 ≤ Real.cos (1 / (2 * lam ^ 2)))
    (g : G₁ × G₂ × G₃ × H) (ψ : Dual (G₁ × H) × Dual G₂ × Dual G₃)
    (hψ : ¬ (ψ.2.1 = 0 ∧ ψ.2.2 = 0)) :
    ‖chiHom ψ g⁻¹ * ∏ p ∈ Ps, (1 + chiHom ψ (a p))‖ ≤
      (2 : ℝ) ^ J' * (Real.exp (-lam ^ 5) + Real.cos (1 / (2 * lam ^ 2)) ^ J') := by
  have hcos : 0 < Real.cos (1 / (2 * lam ^ 2)) := cos_pos_aux lam hlam
  have hexp : 0 < Real.exp (-lam ^ 5) := Real.exp_pos _
  rw [norm_mul, norm_chiHom, one_mul, norm_prod]
  have hfac : ∀ p ∈ Ps, ‖1 + chiHom ψ (a p)‖ = 2 * (‖1 + chiHom ψ (a p)‖ / 2) := by
    intro p _; ring
  have hle2 : ∀ p, ‖1 + chiHom ψ (a p)‖ / 2 ≤ 1 := by
    intro p
    have := norm_add_le (1 : ℂ) (chiHom ψ (a p))
    rw [norm_one, norm_chiHom] at this
    linarith
  have hnn : ∀ p, 0 ≤ ‖1 + chiHom ψ (a p)‖ / 2 := fun p => by positivity
  have hprod : ∏ p ∈ Ps, ‖1 + chiHom ψ (a p)‖ = (2 : ℝ) ^ J' * ∏ p ∈ Ps, (‖1 + chiHom ψ (a p)‖ / 2) := by
    rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_const, hPs]
  rw [hprod]
  have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ J' := by positivity
  apply mul_le_mul_of_nonneg_left _ h2
  by_cases hA : ψ.2.1 = 0
  · -- type B
    have hB : ψ.2.2 ≠ 0 := fun h => hψ ⟨hA, h⟩
    obtain ⟨x, hx⟩ := AddChar.ne_zero_iff.1 hB
    have hχ2 : ∀ y : G₂, chiHom ψ (1, y, 1, 1) = 1 := by
      intro y
      have h1 : ((1 : G₁), (1 : H)) = 1 := rfl
      simp [chiHom_apply, hA, ev_one, h1]
      rfl
    have hχ3 : chiHom ψ (1, 1, Additive.toMul x, 1) ≠ 1 := by
      have h1 : ((1 : G₁), (1 : H)) = 1 := rfl
      simpa [chiHom_apply, hA, ev_one, h1, ev] using hx
    have hbd : ∀ p ∈ Ps, ‖1 + chiHom ψ (a p)‖ / 2 ≤ Real.cos (1 / (2 * lam ^ 2)) :=
      hF (chiHom ψ) hχ2 ⟨_, hχ3⟩
    calc ∏ p ∈ Ps, ‖1 + chiHom ψ (a p)‖ / 2 ≤ ∏ p ∈ Ps, Real.cos (1 / (2 * lam ^ 2)) :=
          Finset.prod_le_prod (fun p _ => hnn p) hbd
      _ = Real.cos (1 / (2 * lam ^ 2)) ^ J' := by rw [Finset.prod_const, hPs]
      _ ≤ Real.exp (-lam ^ 5) + Real.cos (1 / (2 * lam ^ 2)) ^ J' := by linarith
  · -- type A
    obtain ⟨x, hx⟩ := AddChar.ne_zero_iff.1 hA
    have hχ : chiHom ψ (1, Additive.toMul x, 1, 1) ≠ 1 := by
      have h1 : ((1 : G₁), (1 : H)) = 1 := rfl
      simpa [chiHom_apply, ev_one, h1, ev] using hx
    have hbd := hL15 (chiHom ψ) ⟨_, hχ⟩
    have hsplit : ∏ p ∈ Ps, ‖1 + chiHom ψ (a p)‖ / 2 =
        (∏ p ∈ Ps \ P₀, ‖1 + chiHom ψ (a p)‖ / 2) * ∏ p ∈ P₀, ‖1 + chiHom ψ (a p)‖ / 2 :=
      (Finset.prod_sdiff hsub).symm
    have hrest : ∏ p ∈ Ps \ P₀, ‖1 + chiHom ψ (a p)‖ / 2 ≤ 1 :=
      Finset.prod_le_one (fun p _ => hnn p) (fun p _ => hle2 p)
    have hP0 : 0 ≤ ∏ p ∈ P₀, ‖1 + chiHom ψ (a p)‖ / 2 := Finset.prod_nonneg (fun p _ => hnn p)
    have hcosJ : 0 ≤ Real.cos (1 / (2 * lam ^ 2)) ^ J' := by positivity
    calc ∏ p ∈ Ps, ‖1 + chiHom ψ (a p)‖ / 2
        = (∏ p ∈ Ps \ P₀, ‖1 + chiHom ψ (a p)‖ / 2) * ∏ p ∈ P₀, ‖1 + chiHom ψ (a p)‖ / 2 := hsplit
      _ ≤ 1 * ∏ p ∈ P₀, ‖1 + chiHom ψ (a p)‖ / 2 := mul_le_mul_of_nonneg_right hrest hP0
      _ ≤ Real.exp (-lam ^ 5) := by rw [one_mul]; exact hbd
      _ ≤ Real.exp (-lam ^ 5) + Real.cos (1 / (2 * lam ^ 2)) ^ J' := by linarith

end Good

section Good2
variable {ι G₁ G₂ G₃ H : Type} [CommGroup G₁] [CommGroup G₂] [CommGroup G₃] [CommGroup H]
  [Fintype G₁] [Fintype G₂] [Fintype G₃] [Fintype H]

private lemma good_lower (a : ι → G₁ × G₂ × G₃ × H) (lam : ℝ) (hlam : 2 ≤ lam) (J' : ℕ)
    (hJ' : lam ^ 10 ≤ (J' : ℝ))
    (g : G₁ × G₂ × G₃ × H) (hg : g.1 = 1 ∧ g.2.2.2 = 1) (P₀ Ps : Finset ι) (hsub : P₀ ⊆ Ps)
    (hPs : Ps.card = J')
    (hL15 : ∀ χ : (G₁ × G₂ × G₃ × H) →* ℂ, (∃ x : G₂, χ (1, x, 1, 1) ≠ 1) →
      ∏ p ∈ P₀, ‖1 + χ (a p)‖ / 2 ≤ Real.exp (-lam ^ 5))
    (hF : ∀ χ : (G₁ × G₂ × G₃ × H) →* ℂ, (∀ x : G₂, χ (1, x, 1, 1) = 1) →
      (∃ x : G₃, χ (1, 1, x, 1) ≠ 1) → ∀ p ∈ Ps, ‖1 + χ (a p)‖ / 2 ≤ Real.cos (1 / (2 * lam ^ 2)))
    (hM2 : ∀ (m : ℕ) (b : Fin m → G₁ × H), 2 * lam ^ 2 ≤ (m : ℝ) →
      (2 : ℝ) ^ m / (m : ℝ) ^ (lam ^ 2 + 1) ≤
        (((Finset.univ : Finset (Fin m)).powerset.filter fun T => ∏ i ∈ T, b i = 1).card : ℝ)) :
    (Finset.card (Finset.univ : Finset G₂) * Finset.card (Finset.univ : Finset G₃) : ℝ)⁻¹ *
        ((2 : ℝ) ^ J' / (J' : ℝ) ^ (lam ^ 2 + 1)) -
      (2 : ℝ) ^ J' * (Real.exp (-lam ^ 5) + Real.cos (1 / (2 * lam ^ 2)) ^ J') ≤
    (((Ps.powerset.filter fun T => ∏ p ∈ T, a p = g).card : ℕ) : ℝ) := by
  set e' : ι → G₁ × H := fun p => ((a p).1, (a p).2.2.2) with he'
  set N : ℕ := (Ps.powerset.filter fun T => ∏ p ∈ T, a p = g).card with hN
  set N' : ℕ := (Ps.powerset.filter fun T => ∏ p ∈ T, e' p = 1).card with hN'
  have hcK0 : 0 < Fintype.card (G₁ × H) := Fintype.card_pos
  have hc20 : 0 < Fintype.card G₂ := Fintype.card_pos
  have hc30 : 0 < Fintype.card G₃ := Fintype.card_pos
  have hcos := cos_pos_aux lam hlam
  have hB0nn : 0 ≤ (2 : ℝ) ^ J' * (Real.exp (-lam ^ 5) + Real.cos (1 / (2 * lam ^ 2)) ^ J') := by
    have := Real.exp_pos (-lam ^ 5)
    positivity
  -- Fourier expansions
  have hfour : ((Fintype.card (G₁ × H) * Fintype.card G₂ * Fintype.card G₃ : ℕ) : ℂ) * (N : ℂ) =
      ∑ ψ : Dual (G₁ × H) × Dual G₂ × Dual G₃, chiHom ψ g⁻¹ * ∏ p ∈ Ps, (1 + chiHom ψ (a p)) :=
    by
      convert fourier_abs (Ψ := Dual (G₁ × H) × Dual G₂ × Dual G₃) (chiHom (G₁ := G₁) (G₂ := G₂)
        (G₃ := G₃) (H := H)) ((Fintype.card (G₁ × H) * Fintype.card G₂ * Fintype.card G₃ : ℕ) : ℂ)
        (fun w => by convert sum_chiHom w) Ps a g
  have hfourK : ((Fintype.card (G₁ × H) : ℕ) : ℂ) * (N' : ℂ) =
      ∑ ψ : Dual (G₁ × H), evHom ψ (1 : G₁ × H)⁻¹ * ∏ p ∈ Ps, (1 + evHom ψ (e' p)) :=
    by
      convert fourier_abs (Ψ := Dual (G₁ × H)) (fun ψ => evHom ψ)
        ((Fintype.card (G₁ × H) : ℕ) : ℂ)
        (fun w => by
          have h1 : (∑ ψ : Dual (G₁ × H), evHom ψ w) = ∑ ψ : Dual (G₁ × H), ev ψ w := rfl
          rw [h1, sum_ev]
          split_ifs <;> simp) Ps e' 1
  set F : Dual (G₁ × H) × Dual G₂ × Dual G₃ → ℂ :=
    fun ψ => chiHom ψ g⁻¹ * ∏ p ∈ Ps, (1 + chiHom ψ (a p)) with hF'
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset (Dual (G₁ × H) × Dual G₂ × Dual G₃)) (fun ψ => ψ.2.1 = 0 ∧ ψ.2.2 = 0) F
  -- the trivial part
  have hCimg : (Finset.univ.filter fun ψ : Dual (G₁ × H) × Dual G₂ × Dual G₃ => ψ.2.1 = 0 ∧ ψ.2.2 = 0) =
      Finset.univ.image (fun ψ₁ : Dual (G₁ × H) => (ψ₁, (0 : Dual G₂), (0 : Dual G₃))) := by
    ext ψ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨h2, h3⟩
      exact ⟨ψ.1, by ext <;> simp [h2, h3]⟩
    · rintro ⟨ψ₁, rfl⟩
      simp
  have hCsum : ∑ ψ ∈ Finset.univ.filter (fun ψ : Dual (G₁ × H) × Dual G₂ × Dual G₃ =>
      ψ.2.1 = 0 ∧ ψ.2.2 = 0), F ψ = ((Fintype.card (G₁ × H) : ℕ) : ℂ) * (N' : ℂ) := by
    rw [hCimg, Finset.sum_image (fun x _ y _ h => by simpa using h), hfourK]
    apply Finset.sum_congr rfl
    intro ψ₁ _
    have hz : ∀ z : G₁ × G₂ × G₃ × H,
        chiHom (ψ₁, (0 : Dual G₂), (0 : Dual G₃)) z = evHom ψ₁ (z.1, z.2.2.2) := by
      intro z
      simp [chiHom_apply, evHom, ev, AddChar.zero_apply]
    have h1 : (g⁻¹).1 = 1 := by simp [hg.1]
    have h2 : (g⁻¹).2.2.2 = 1 := by simp [hg.2]
    have h3 : ((1 : G₁), (1 : H)) = 1 := rfl
    show chiHom (ψ₁, (0 : Dual G₂), (0 : Dual G₃)) g⁻¹ *
        ∏ p ∈ Ps, (1 + chiHom (ψ₁, (0 : Dual G₂), (0 : Dual G₃)) (a p)) = _
    simp only [hz, inv_one, map_one, one_mul, h1, h2, h3]
    rfl
  -- the bound on the rest
  have hRest : ‖∑ ψ ∈ Finset.univ.filter (fun ψ : Dual (G₁ × H) × Dual G₂ × Dual G₃ =>
      ¬(ψ.2.1 = 0 ∧ ψ.2.2 = 0)), F ψ‖ ≤
      ((Fintype.card (G₁ × H) * Fintype.card G₂ * Fintype.card G₃ : ℕ) : ℝ) *
        ((2 : ℝ) ^ J' * (Real.exp (-lam ^ 5) + Real.cos (1 / (2 * lam ^ 2)) ^ J')) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ ψ ∈ Finset.univ.filter (fun ψ : Dual (G₁ × H) × Dual G₂ × Dual G₃ =>
          ¬(ψ.2.1 = 0 ∧ ψ.2.2 = 0)), ‖F ψ‖
        ≤ ∑ ψ ∈ Finset.univ.filter (fun ψ : Dual (G₁ × H) × Dual G₂ × Dual G₃ =>
          ¬(ψ.2.1 = 0 ∧ ψ.2.2 = 0)),
          ((2 : ℝ) ^ J' * (Real.exp (-lam ^ 5) + Real.cos (1 / (2 * lam ^ 2)) ^ J')) := by
          apply Finset.sum_le_sum
          intro ψ hψ
          exact term_bound a lam hlam J' P₀ Ps hsub hPs hL15 hF g ψ (Finset.mem_filter.1 hψ).2
      _ ≤ ∑ ψ : Dual (G₁ × H) × Dual G₂ × Dual G₃,
          ((2 : ℝ) ^ J' * (Real.exp (-lam ^ 5) + Real.cos (1 / (2 * lam ^ 2)) ^ J')) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro _ _ _; exact hB0nn
      _ = ((Fintype.card (G₁ × H) * Fintype.card G₂ * Fintype.card G₃ : ℕ) : ℝ) *
          ((2 : ℝ) ^ J' * (Real.exp (-lam ^ 5) + Real.cos (1 / (2 * lam ^ 2)) ^ J')) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_prod, card_dual,
            card_dual, card_dual, nsmul_eq_mul]
          push_cast; ring
  -- the main term of the zero-sum subsets in `G₁ × H`
  have hN'ge : (2 : ℝ) ^ J' / (J' : ℝ) ^ (lam ^ 2 + 1) ≤ (N' : ℝ) := by
    have h2lam : 2 * lam ^ 2 ≤ (Ps.card : ℝ) := by
      rw [hPs]; exact (two_lam_sq_le lam hlam).trans hJ'
    have key := hM2 Ps.card (fun i => e' (Ps.equivFin.symm i : ι)) h2lam
    have hc : N' = ((Finset.univ : Finset (Fin Ps.card)).powerset.filter fun T =>
        ∏ i ∈ T, e' (Ps.equivFin.symm i : ι) = 1).card := by
      convert card_filter_fin Ps e' 1
    have key2 : (2 : ℝ) ^ Ps.card / (Ps.card : ℝ) ^ (lam ^ 2 + 1) ≤ (N' : ℝ) := by
      rw [hc]
      convert key using 3
    rw [hPs] at key2
    exact key2
  -- assemble
  have hmain : ((Fintype.card (G₁ × H) * Fintype.card G₂ * Fintype.card G₃ : ℕ) : ℂ) * (N : ℂ) =
      ((Fintype.card (G₁ × H) : ℕ) : ℂ) * (N' : ℂ) +
      ∑ ψ ∈ Finset.univ.filter (fun ψ : Dual (G₁ × H) × Dual G₂ × Dual G₃ =>
        ¬(ψ.2.1 = 0 ∧ ψ.2.2 = 0)), F ψ := by
    rw [hfour, ← hsplit, hCsum]
  set R : ℂ := ∑ ψ ∈ Finset.univ.filter (fun ψ : Dual (G₁ × H) × Dual G₂ × Dual G₃ =>
        ¬(ψ.2.1 = 0 ∧ ψ.2.2 = 0)), F ψ with hR
  have hre := congrArg Complex.re hmain
  have hre' : ((Fintype.card (G₁ × H) * Fintype.card G₂ * Fintype.card G₃ : ℕ) : ℝ) * (N : ℝ) =
      (Fintype.card (G₁ × H) : ℝ) * (N' : ℝ) + R.re := by
    simpa [Complex.mul_re, Complex.add_re] using hre
  have hlow : -‖R‖ ≤ R.re := by
    have h1 := Complex.abs_re_le_norm R
    have h2 := neg_abs_le R.re
    linarith
  simp only [Finset.card_univ]
  set B0 : ℝ := (2 : ℝ) ^ J' * (Real.exp (-lam ^ 5) + Real.cos (1 / (2 * lam ^ 2)) ^ J') with hB0
  set cK : ℝ := (Fintype.card (G₁ × H) : ℝ) with hcK
  set c2 : ℝ := (Fintype.card G₂ : ℝ) with hc2
  set c3 : ℝ := (Fintype.card G₃ : ℝ) with hc3
  have hcK' : 0 < cK := Nat.cast_pos.2 hcK0
  have hc2' : 0 < c2 := Nat.cast_pos.2 hc20
  have hc3' : 0 < c3 := Nat.cast_pos.2 hc30
  have hRn : ‖R‖ ≤ (cK * c2 * c3) * B0 := by
    have := hRest
    push_cast at this
    exact this
  have hre'' : (cK * c2 * c3) * (N : ℝ) = cK * (N' : ℝ) + R.re := by
    push_cast at hre'
    exact hre'
  have h23 : 0 < c2 * c3 := mul_pos hc2' hc3'
  have hN'le : (N' : ℝ) ≤ c2 * c3 * ((N : ℝ) + B0) := by
    have : cK * (N' : ℝ) ≤ cK * (c2 * c3 * ((N : ℝ) + B0)) := by nlinarith
    exact le_of_mul_le_mul_left this hcK'
  have h1 : (c2 * c3)⁻¹ * ((2 : ℝ) ^ J' / (J' : ℝ) ^ (lam ^ 2 + 1)) ≤ (c2 * c3)⁻¹ * (N' : ℝ) :=
    mul_le_mul_of_nonneg_left hN'ge (inv_nonneg.2 h23.le)
  have h2 : (c2 * c3)⁻¹ * (N' : ℝ) ≤ (N : ℝ) + B0 := by
    rw [inv_mul_le_iff₀ h23]; exact hN'le
  linarith

end Good2

/-! ### The double count: most `J'`-subsets contain a member of the family -/

/-- The number of `J`-subsets of `U` that contain a given `T ⊆ U` with `|T| ≤ J`. -/
private theorem card_supersets {α : Type} [DecidableEq α] (U T : Finset α) (J : ℕ) (hT : T ⊆ U)
    (hTJ : T.card ≤ J) :
    ((U.powersetCard J).filter fun Ps => T ⊆ Ps).card = (U.card - T.card).choose (J - T.card) := by
  have h : ((U.powersetCard J).filter fun Ps => T ⊆ Ps).card =
      ((U \ T).powersetCard (J - T.card)).card := by
    apply Finset.card_nbij' (fun Ps => Ps \ T) (fun R => R ∪ T)
    · intro Ps hPs
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_powersetCard] at hPs
      obtain ⟨⟨hPU, hPJ⟩, hTP⟩ := hPs
      simp only [Finset.mem_coe, Finset.mem_powersetCard]
      exact ⟨Finset.sdiff_subset_sdiff hPU (Finset.Subset.refl _),
        by rw [Finset.card_sdiff_of_subset hTP, hPJ]⟩
    · intro R hR
      simp only [Finset.mem_coe, Finset.mem_powersetCard] at hR
      obtain ⟨hRU, hRJ⟩ := hR
      have hdisj : Disjoint R T := by
        rw [Finset.disjoint_left]
        intro x hxR hxT
        exact (Finset.mem_sdiff.1 (hRU hxR)).2 hxT
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_powersetCard]
      refine ⟨⟨Finset.union_subset (hRU.trans Finset.sdiff_subset) hT, ?_⟩, Finset.subset_union_right⟩
      rw [Finset.card_union_of_disjoint hdisj, hRJ]
      omega
    · intro Ps hPs
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hPs
      exact Finset.sdiff_union_of_subset hPs.2
    · intro R hR
      simp only [Finset.mem_coe, Finset.mem_powersetCard] at hR
      obtain ⟨hRU, _⟩ := hR
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hx | hx, hxT⟩
        · exact hx
        · exact absurd hx hxT
      · intro hx
        exact ⟨Or.inl hx, (Finset.mem_sdiff.1 (hRU hx)).2⟩
  rw [h, Finset.card_powersetCard, Finset.card_sdiff_of_subset hT]


private lemma good_count {ι : Type} (P : Finset ι) (𝔊 : Finset (Finset ι)) (J J' : ℕ) (hJJ' : J ≤ J')
    (hJ'P : J' ≤ P.card) (hsub : ∀ P₀ ∈ 𝔊, P₀ ⊆ P ∧ P₀.card = J) (δ : ℝ)
    (hcard : (1 - δ) * ((P.powersetCard J).card : ℝ) ≤ (𝔊.card : ℝ)) :
    (1 - δ) * ((P.powersetCard J').card : ℝ) ≤
      (((P.powersetCard J').filter fun Ps => ∃ P₀ ∈ 𝔊, P₀ ⊆ Ps).card : ℝ) := by
  set n := P.card with hn
  have hbip := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := 𝔊) (t := P.powersetCard J') (fun P₀ Ps => P₀ ⊆ Ps)
  -- the left side
  have hL : ∑ P₀ ∈ 𝔊, ((P.powersetCard J').bipartiteAbove (fun P₀ Ps => P₀ ⊆ Ps) P₀).card =
      𝔊.card * (n - J).choose (J' - J) := by
    rw [Finset.sum_congr rfl (g := fun _ => (n - J).choose (J' - J))]
    · simp
    · intro P₀ hP₀
      obtain ⟨h1, h2⟩ := hsub P₀ hP₀
      have := card_supersets P P₀ J' h1 (by omega)
      rw [h2] at this
      simpa [Finset.bipartiteAbove, hn] using this
  -- the right side
  have hR : ∑ Ps ∈ P.powersetCard J', (𝔊.bipartiteBelow (fun P₀ Ps => P₀ ⊆ Ps) Ps).card ≤
      ((P.powersetCard J').filter fun Ps => ∃ P₀ ∈ 𝔊, P₀ ⊆ Ps).card * J'.choose J := by
    rw [← Finset.sum_filter_add_sum_filter_not (P.powersetCard J') (fun Ps => ∃ P₀ ∈ 𝔊, P₀ ⊆ Ps)]
    have h0 : ∑ Ps ∈ (P.powersetCard J').filter (fun Ps => ¬ ∃ P₀ ∈ 𝔊, P₀ ⊆ Ps),
        (𝔊.bipartiteBelow (fun P₀ Ps => P₀ ⊆ Ps) Ps).card = 0 := by
      apply Finset.sum_eq_zero
      intro Ps hPs
      simp only [Finset.mem_filter] at hPs
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro P₀ hP₀
      simp only [Finset.bipartiteBelow, Finset.mem_filter] at hP₀
      exact hPs.2 ⟨P₀, hP₀.1, hP₀.2⟩
    rw [h0, add_zero]
    calc ∑ Ps ∈ (P.powersetCard J').filter (fun Ps => ∃ P₀ ∈ 𝔊, P₀ ⊆ Ps),
          (𝔊.bipartiteBelow (fun P₀ Ps => P₀ ⊆ Ps) Ps).card
        ≤ ∑ Ps ∈ (P.powersetCard J').filter (fun Ps => ∃ P₀ ∈ 𝔊, P₀ ⊆ Ps), J'.choose J := by
          apply Finset.sum_le_sum
          intro Ps hPs
          simp only [Finset.mem_filter, Finset.mem_powersetCard] at hPs
          have : 𝔊.bipartiteBelow (fun P₀ Ps => P₀ ⊆ Ps) Ps ⊆ Ps.powersetCard J := by
            intro P₀ hP₀
            simp only [Finset.bipartiteBelow, Finset.mem_filter] at hP₀
            exact Finset.mem_powersetCard.2 ⟨hP₀.2, (hsub P₀ hP₀.1).2⟩
          calc _ ≤ (Ps.powersetCard J).card := Finset.card_le_card this
            _ = J'.choose J := by rw [Finset.card_powersetCard, hPs.1.2]
      _ = _ := by rw [Finset.sum_const, smul_eq_mul]
  rw [hbip.symm] at hR
  rw [hL] at hR
  -- arithmetic
  have hid : ((n.choose J' * J'.choose J : ℕ) : ℝ) = ((n.choose J * (n - J).choose (J' - J) : ℕ) : ℝ) := by
    congr 1
    exact Nat.choose_mul hJJ'
  have hC : 0 < (J'.choose J : ℝ) := by exact_mod_cast Nat.choose_pos hJJ'
  have hC2 : 0 ≤ ((n - J).choose (J' - J) : ℝ) := Nat.cast_nonneg _
  have hR' : (𝔊.card : ℝ) * ((n - J).choose (J' - J) : ℝ) ≤
      (((P.powersetCard J').filter fun Ps => ∃ P₀ ∈ 𝔊, P₀ ⊆ Ps).card : ℝ) * (J'.choose J : ℝ) := by
    exact_mod_cast hR
  have hcard' : (1 - δ) * (n.choose J : ℝ) ≤ (𝔊.card : ℝ) := by
    simpa [Finset.card_powersetCard] using hcard
  rw [Finset.card_powersetCard]
  have hid' : (n.choose J' : ℝ) * (J'.choose J : ℝ) = (n.choose J : ℝ) * ((n - J).choose (J' - J) : ℝ) := by
    exact_mod_cast hid
  refine le_of_mul_le_mul_right ?_ hC
  calc (1 - δ) * (n.choose J' : ℝ) * (J'.choose J : ℝ)
      = (1 - δ) * ((n.choose J : ℝ) * ((n - J).choose (J' - J) : ℝ)) := by rw [mul_assoc, hid']
    _ = ((1 - δ) * (n.choose J : ℝ)) * ((n - J).choose (J' - J) : ℝ) := by ring
    _ ≤ (𝔊.card : ℝ) * ((n - J).choose (J' - J) : ℝ) := mul_le_mul_of_nonneg_right hcard' hC2
    _ ≤ _ := hR'

end P257E6

open Classical in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_lemma_4_9_count {G₁ G₂ G₃ H : Type} [CommGroup G₁] [CommGroup G₂] [CommGroup G₃] [CommGroup H]
    [Fintype G₁] [Fintype G₂] [Fintype G₃] [Fintype H] {ι : Type} (P : Finset ι)
    (a : ι → G₁ × G₂ × G₃ × H) (lam : ℝ) (hlam : 2 ≤ lam) (J J' : ℕ) (hJ : (J : ℝ) = lam ^ 10)
    (hJJ' : J ≤ J') (hJ'P : J' ≤ P.card) (g : G₁ × G₂ × G₃ × H) (hg : g.1 = 1 ∧ g.2.2.2 = 1)
    (𝔊 : Finset (Finset ι)) (hsub : ∀ P₀ ∈ 𝔊, P₀ ⊆ P ∧ P₀.card = J) (δ : ℝ)
    (hcard : (1 - δ) * ((P.powersetCard J).card : ℝ) ≤ (𝔊.card : ℝ))
    (hL15 : ∀ P₀ ∈ 𝔊, ∀ χ : (G₁ × G₂ × G₃ × H) →* ℂ, (∃ x : G₂, χ (1, x, 1, 1) ≠ 1) →
      ∏ p ∈ P₀, ‖1 + χ (a p)‖ / 2 ≤ Real.exp (-lam ^ 5))
    (hF : ∀ χ : (G₁ × G₂ × G₃ × H) →* ℂ, (∀ x : G₂, χ (1, x, 1, 1) = 1) → (∃ x : G₃, χ (1, 1, x, 1) ≠ 1) →
      ∀ p ∈ P, ‖1 + χ (a p)‖ / 2 ≤ Real.cos (1 / (2 * lam ^ 2)))
    (hM2 : ∀ (m : ℕ) (b : Fin m → G₁ × H), 2 * lam ^ 2 ≤ (m : ℝ) →
      (2 : ℝ) ^ m / (m : ℝ) ^ (lam ^ 2 + 1) ≤
        (((Finset.univ : Finset (Fin m)).powerset.filter fun T => ∏ i ∈ T, b i = 1).card : ℝ)) :
    (((P.powersetCard J').filter fun Ps =>
        (Finset.card (Finset.univ : Finset G₂) * Finset.card (Finset.univ : Finset G₃) : ℝ)⁻¹ *
            ((2 : ℝ) ^ J' / (J' : ℝ) ^ (lam ^ 2 + 1)) -
          (2 : ℝ) ^ J' * (Real.exp (-lam ^ 5) + Real.cos (1 / (2 * lam ^ 2)) ^ J') >
        (((Ps.powerset.filter fun T => ∏ p ∈ T, a p = g).card : ℕ) : ℝ)).card : ℝ) ≤
      δ * ((P.powersetCard J').card : ℝ) := by
  have hJ'ge : lam ^ 10 ≤ (J' : ℝ) := by
    rw [← hJ]; exact_mod_cast hJJ'
  have hgood := P257E6.good_count P 𝔊 J J' hJJ' hJ'P hsub δ hcard
  set Good := (P.powersetCard J').filter fun Ps => ∃ P₀ ∈ 𝔊, P₀ ⊆ Ps with hGood
  have hbad : ((P.powersetCard J').filter fun Ps =>
        (Finset.card (Finset.univ : Finset G₂) * Finset.card (Finset.univ : Finset G₃) : ℝ)⁻¹ *
            ((2 : ℝ) ^ J' / (J' : ℝ) ^ (lam ^ 2 + 1)) -
          (2 : ℝ) ^ J' * (Real.exp (-lam ^ 5) + Real.cos (1 / (2 * lam ^ 2)) ^ J') >
        (((Ps.powerset.filter fun T => ∏ p ∈ T, a p = g).card : ℕ) : ℝ)) ⊆
      (P.powersetCard J') \ Good := by
    intro Ps hPs
    simp only [Finset.mem_filter, Finset.mem_sdiff] at hPs ⊢
    refine ⟨hPs.1, fun hG => ?_⟩
    obtain ⟨hPsm, P₀, hP₀, hsubP⟩ := (Finset.mem_filter.1 hG)
    rw [Finset.mem_powersetCard] at hPsm
    have := P257E6.good_lower a lam hlam J' hJ'ge g hg P₀ Ps hsubP hPsm.2
      (hL15 P₀ hP₀) (fun χ h1 h2 p hp => hF χ h1 h2 p (hPsm.1 hp)) hM2
    have h2 := hPs.2
    simp only [Finset.card_univ] at h2
    linarith
  have hsubG : Good ⊆ P.powersetCard J' := Finset.filter_subset _ _
  have hcardle := Finset.card_le_card hbad
  rw [Finset.card_sdiff_of_subset hsubG] at hcardle
  have hr : (((P.powersetCard J').filter fun Ps =>
        (Finset.card (Finset.univ : Finset G₂) * Finset.card (Finset.univ : Finset G₃) : ℝ)⁻¹ *
            ((2 : ℝ) ^ J' / (J' : ℝ) ^ (lam ^ 2 + 1)) -
          (2 : ℝ) ^ J' * (Real.exp (-lam ^ 5) + Real.cos (1 / (2 * lam ^ 2)) ^ J') >
        (((Ps.powerset.filter fun T => ∏ p ∈ T, a p = g).card : ℕ) : ℝ)).card : ℝ) ≤
      ((P.powersetCard J').card : ℝ) - (Good.card : ℝ) := by
    have h3 : (Good.card : ℝ) ≤ ((P.powersetCard J').card : ℝ) := by exact_mod_cast Finset.card_le_card hsubG
    have : ((P.powersetCard J').card : ℝ) - (Good.card : ℝ) =
        (((P.powersetCard J').card - Good.card : ℕ) : ℝ) := by
      rw [Nat.cast_sub (Finset.card_le_card hsubG)]
    rw [this]
    exact_mod_cast hcardle
  linarith
