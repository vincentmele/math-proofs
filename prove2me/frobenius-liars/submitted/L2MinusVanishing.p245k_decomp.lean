import Mathlib
import Definitions.Def_L2MinusVanishing
import Definitions.Def_L2MinusVanishingV2
import Theorems.Thm_L2MinusVanishing_sec6_step1_exceptional
import Theorems.Thm_L2MinusVanishing_p245k_type_bound
import Theorems.Thm_L2MinusVanishing_p245k_sum_types
import Theorems.Thm_L2MinusVanishing_p245k_type_exists

open L2MinusVanishing Filter Topology

namespace P245KDecomp

lemma rho_nonneg (Y : ℝ) (R : Finset ℕ) : 0 ≤ rhoR Y R := by
  unfold rhoR
  apply mul_nonneg
  · exact Finset.prod_nonneg (fun ℓ _ => by positivity)
  · apply Finset.prod_nonneg
    intro ℓ hℓ
    have hmem := (Finset.mem_sdiff.1 hℓ).1
    unfold primesIcc5 at hmem
    rw [Finset.mem_filter, Finset.mem_Icc] at hmem
    have h5 : (5 : ℝ) ≤ ℓ := by exact_mod_cast hmem.1.1
    have : 1 / (ℓ : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith

open Classical in
lemma Pi_nonneg (x : ℝ) (R : Finset ℕ) :
    0 ≤ ∏ p ∈ (Finset.Icc 1 ⌊T1 x⌋₊).filter (fun p : ℕ => p ∈ Sprime x R), (1 - 1 / (p : ℝ)) := by
  apply Finset.prod_nonneg
  intro p hp
  rw [Finset.mem_filter] at hp
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.2.1.two_le
  have : 1 / (p : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  linarith

end P245KDecomp

open P245KDecomp in
open Classical in
theorem solution : ∃ B x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    (V1count x : ℝ) ≤ x * Real.exp (-(Lx x ^ 3) / 5) +
      B * x * ∑ R ∈ (primesIcc5 (y1 x)).powerset, rhoR (y1 x) R *
        ∏ p ∈ (Finset.Icc 1 ⌊T1 x⌋₊).filter (fun p : ℕ => p ∈ Sprime x R), (1 - 1 / (p : ℝ)) := by
  obtain ⟨xa, ha⟩ := sec6_step1_exceptional
  obtain ⟨B2, xb, hb⟩ := p245k_type_bound
  obtain ⟨xc, hc⟩ := p245k_sum_types
  obtain ⟨xd, hd⟩ := p245k_type_exists
  refine ⟨|B2| * Real.exp 1, max (max (max xa xb) (max xc xd)) 1, fun x hx => ?_⟩
  have hx' : max (max xa xb) (max xc xd) ≤ x := le_trans (le_max_left _ _) hx
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 ≤ x := by linarith
  have hxa : xa ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx'
  have hxb : xb ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx'
  have hxc : xc ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx'
  have hxd : xd ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx'
  have hexc := ha x hxa
  set V := (Finset.Icc 1 ⌊x⌋₊).filter
    (fun n : ℕ => 1 < n ∧ ¬ n.Prime ∧ n % 12 = 1 ∧ L2minus n ≠ 0) with hV
  have hV1 : (V1count x : ℝ) = (V.card : ℝ) := by
    unfold V1count; rfl
  set E : ℕ → Prop := fun n => ∃ d : ℕ, (d ∣ n ∨ d ∣ n + 1) ∧ x ^ (1 / 4 : ℝ) < d ∧ (Pplus d : ℝ) ≤ T1 x with hE
  have hsplit := Finset.card_filter_add_card_filter_not (s := V) E
  set V' := V.filter (fun n => ¬ E n) with hV'
  have hexc' : ((V.filter E).card : ℝ) ≤ x * Real.exp (-(Lx x ^ 3) / 5) := by
    refine le_trans ?_ hexc
    apply Nat.cast_le.2
    apply Finset.card_le_card
    intro n hn
    rw [Finset.mem_filter] at hn ⊢
    refine ⟨(Finset.mem_filter.1 hn.1).1, hn.2⟩
  have hVsplit : (V.card : ℝ) = ((V.filter E).card : ℝ) + (V'.card : ℝ) := by
    rw [← Nat.cast_add]; exact_mod_cast hsplit.symm
  -- types
  have hex : ∀ n ∈ V', ∃ τ : Finset ℕ × ℕ × Finset ℕ,
      τ.1 ⊆ primesIcc5 (y1 x) ∧ 1 ≤ τ.2.1 ∧ (τ.2.1 : ℝ) ≤ x ^ (1 / 4 : ℝ) ∧
      ((∏ ℓ ∈ τ.2.2, ℓ : ℕ) : ℝ) ≤ x ^ (1 / 4 : ℝ) ∧
      (∀ ℓ ∈ τ.2.2, ℓ.Prime ∧ y1 x < ℓ ∧ (ℓ : ℝ) ≤ T1 x) ∧
      (∀ p : ℕ, p.Prime → p ∣ τ.2.1 →
        t0 x < p ∧ (p : ℝ) ≤ T1 x ∧ p ∉ τ.2.2 ∧ ∃ ℓ ∈ τ.2.2, p % ℓ = 1 ∨ p % ℓ = ℓ - 1) ∧
      (∃ f : ℕ → ℕ, Set.InjOn f (τ.2.2 : Set ℕ) ∧
        ∀ ℓ ∈ τ.2.2, (f ℓ).Prime ∧ f ℓ ∣ τ.2.1 ∧ (f ℓ % ℓ = 1 ∨ f ℓ % ℓ = ℓ - 1)) ∧
      (∀ ℓ ∈ primesIcc5 (y1 x), (ℓ ∣ n + 1 ↔ ℓ ∈ τ.1)) ∧ (∀ ℓ ∈ τ.2.2, ℓ ∣ n + 1) ∧ τ.2.1 ∣ n ∧
      ∀ p : ℕ, p ∈ Sprime x τ.1 → p ∉ τ.2.2 → ¬ p ∣ n / τ.2.1 := by
    intro n hn
    rw [hV', Finset.mem_filter, hV, Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨_, h1, h2, h3, h4⟩, h5⟩ := hn
    obtain ⟨R, Λ, n1, hrest⟩ := hd x hxd n h1 h2 h3 h4 h5
    exact ⟨(R, n1, Λ), hrest⟩
  choose! τ hτ using hex
  set Nset : Finset ℕ × ℕ × Finset ℕ → Finset ℕ := fun τ' => (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ =>
    n % 12 = 1 ∧ (∀ ℓ ∈ primesIcc5 (y1 x), (ℓ ∣ n + 1 ↔ ℓ ∈ τ'.1)) ∧ (∀ ℓ ∈ τ'.2.2, ℓ ∣ n + 1) ∧
      τ'.2.1 ∣ n ∧ ∀ p : ℕ, p ∈ Sprime x τ'.1 → p ∉ τ'.2.2 → ¬ p ∣ n / τ'.2.1) with hNset
  set G := V'.image τ with hG
  have hcover : V' ⊆ G.biUnion Nset := by
    intro n hn
    rw [Finset.mem_biUnion]
    refine ⟨τ n, Finset.mem_image_of_mem _ hn, ?_⟩
    have h := hτ n hn
    have hn' := hn
    rw [hV', Finset.mem_filter, hV, Finset.mem_filter, Finset.mem_Icc] at hn'
    rw [hNset, Finset.mem_filter, Finset.mem_Icc]
    obtain ⟨⟨hIcc, _, _, h12, _⟩, _⟩ := hn'
    obtain ⟨_, _, _, _, _, _, _, hiff, hdv, hn1d, hlast⟩ := h
    exact ⟨hIcc, h12, hiff, hdv, hn1d, hlast⟩
  have hGprops : ∀ τ' ∈ G, ∃ n ∈ V', τ n = τ' := by
    intro τ' hτ'
    obtain ⟨n, hn, h⟩ := Finset.mem_image.1 hτ'
    exact ⟨n, hn, h⟩
  have hbound : ∀ τ' ∈ G, ((Nset τ').card : ℝ) ≤
      |B2| * x * rhoR (y1 x) τ'.1 * 2 ^ τ'.2.2.card *
        (∏ p ∈ (Finset.Icc 1 ⌊T1 x⌋₊).filter (fun p : ℕ => p ∈ Sprime x τ'.1), (1 - 1 / (p : ℝ))) /
        ((τ'.2.1 : ℝ) * ((∏ ℓ ∈ τ'.2.2, ℓ : ℕ) : ℝ)) := by
    intro τ' hτ'
    obtain ⟨n, hn, rfl⟩ := hGprops τ' hτ'
    obtain ⟨h1, h2, h3, h4, h5, h6, _, _, _, _, _⟩ := hτ n hn
    have hh := hb x hxb (τ n).1 (τ n).2.2 (τ n).2.1 h1 h2 h3 h4 (fun ℓ hℓ => ⟨(h5 ℓ hℓ).1, (h5 ℓ hℓ).2.1⟩)
      (fun p hp hd => ⟨(h6 p hp hd).1, (h6 p hp hd).2.1, (h6 p hp hd).2.2.1⟩)
    refine le_trans hh ?_
    have hρ := rho_nonneg (y1 x) (τ n).1
    have hPi := Pi_nonneg x (τ n).1
    have hD : 0 ≤ ((τ n).2.1 : ℝ) * (((∏ ℓ ∈ (τ n).2.2, ℓ : ℕ)) : ℝ) := by positivity
    apply div_le_div_of_nonneg_right _ hD
    have h2k : (0 : ℝ) ≤ 2 ^ (τ n).2.2.card := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self B2) hx0) hρ) h2k) hPi
  -- sum over G by fibres
  have hmaps : ∀ τ' ∈ G, τ'.1 ∈ (primesIcc5 (y1 x)).powerset := by
    intro τ' hτ'
    obtain ⟨n, hn, rfl⟩ := hGprops τ' hτ'
    exact Finset.mem_powerset.2 (hτ n hn).1
  have hfibre : ∀ R ∈ (primesIcc5 (y1 x)).powerset,
      ∑ τ' ∈ G.filter (fun τ' => τ'.1 = R),
        (|B2| * x * rhoR (y1 x) τ'.1 * 2 ^ τ'.2.2.card *
          (∏ p ∈ (Finset.Icc 1 ⌊T1 x⌋₊).filter (fun p : ℕ => p ∈ Sprime x τ'.1), (1 - 1 / (p : ℝ))) /
          ((τ'.2.1 : ℝ) * ((∏ ℓ ∈ τ'.2.2, ℓ : ℕ) : ℝ))) ≤
      |B2| * Real.exp 1 * x * (rhoR (y1 x) R *
        ∏ p ∈ (Finset.Icc 1 ⌊T1 x⌋₊).filter (fun p : ℕ => p ∈ Sprime x R), (1 - 1 / (p : ℝ))) := by
    intro R hR
    set GR := G.filter (fun τ' => τ'.1 = R) with hGR
    have hinj : Set.InjOn Prod.snd (GR : Set (Finset ℕ × ℕ × Finset ℕ)) := by
      intro a ha b hb h
      simp only [hGR, Finset.coe_filter, Set.mem_ofPred_eq] at ha hb
      exact Prod.ext (ha.2.trans hb.2.symm) h
    have hrw : ∑ τ' ∈ GR,
        (|B2| * x * rhoR (y1 x) τ'.1 * 2 ^ τ'.2.2.card *
          (∏ p ∈ (Finset.Icc 1 ⌊T1 x⌋₊).filter (fun p : ℕ => p ∈ Sprime x τ'.1), (1 - 1 / (p : ℝ))) /
          ((τ'.2.1 : ℝ) * ((∏ ℓ ∈ τ'.2.2, ℓ : ℕ) : ℝ))) =
        (|B2| * x * rhoR (y1 x) R *
          ∏ p ∈ (Finset.Icc 1 ⌊T1 x⌋₊).filter (fun p : ℕ => p ∈ Sprime x R), (1 - 1 / (p : ℝ))) *
        ∑ σ ∈ GR.image Prod.snd, (2 : ℝ) ^ σ.2.card / ((σ.1 : ℝ) * ((∏ ℓ ∈ σ.2, ℓ : ℕ) : ℝ)) := by
      rw [Finset.sum_image hinj, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun τ' hτ' => ?_)
      have : τ'.1 = R := (Finset.mem_filter.1 hτ').2
      rw [this]
      ring
    have hsumT : ∑ σ ∈ GR.image Prod.snd, (2 : ℝ) ^ σ.2.card / ((σ.1 : ℝ) * ((∏ ℓ ∈ σ.2, ℓ : ℕ) : ℝ))
        ≤ Real.exp 1 := by
      apply hc x hxc
      intro σ hσ
      obtain ⟨τ', hτ'GR, rfl⟩ := Finset.mem_image.1 hσ
      obtain ⟨n, hn, rfl⟩ := hGprops τ' (Finset.mem_filter.1 hτ'GR).1
      obtain ⟨_, h2, _, _, h5, h6, h7, _⟩ := hτ n hn
      exact ⟨h2, h5, fun p hp hd => ⟨(h6 p hp hd).1, (h6 p hp hd).2.1, (h6 p hp hd).2.2.2⟩, h7⟩
    rw [hrw]
    have hρ := rho_nonneg (y1 x) R
    have hPi := Pi_nonneg x R
    have hcoef : 0 ≤ |B2| * x * rhoR (y1 x) R *
        ∏ p ∈ (Finset.Icc 1 ⌊T1 x⌋₊).filter (fun p : ℕ => p ∈ Sprime x R), (1 - 1 / (p : ℝ)) := by
      positivity
    calc _ ≤ (|B2| * x * rhoR (y1 x) R *
          ∏ p ∈ (Finset.Icc 1 ⌊T1 x⌋₊).filter (fun p : ℕ => p ∈ Sprime x R), (1 - 1 / (p : ℝ))) * Real.exp 1 :=
          mul_le_mul_of_nonneg_left hsumT hcoef
      _ = _ := by ring
  have hcardV' : (V'.card : ℝ) ≤ ∑ τ' ∈ G,
      (|B2| * x * rhoR (y1 x) τ'.1 * 2 ^ τ'.2.2.card *
        (∏ p ∈ (Finset.Icc 1 ⌊T1 x⌋₊).filter (fun p : ℕ => p ∈ Sprime x τ'.1), (1 - 1 / (p : ℝ))) /
        ((τ'.2.1 : ℝ) * ((∏ ℓ ∈ τ'.2.2, ℓ : ℕ) : ℝ))) := by
    calc (V'.card : ℝ) ≤ ((G.biUnion Nset).card : ℝ) := Nat.cast_le.2 (Finset.card_le_card hcover)
      _ ≤ ((∑ τ' ∈ G, (Nset τ').card : ℕ) : ℝ) := Nat.cast_le.2 Finset.card_biUnion_le
      _ = ∑ τ' ∈ G, ((Nset τ').card : ℝ) := by push_cast; rfl
      _ ≤ _ := Finset.sum_le_sum hbound
  have hfs := Finset.sum_fiberwise_of_maps_to (s := G) (t := (primesIcc5 (y1 x)).powerset)
    (g := Prod.fst) hmaps
    (fun τ' => |B2| * x * rhoR (y1 x) τ'.1 * 2 ^ τ'.2.2.card *
        (∏ p ∈ (Finset.Icc 1 ⌊T1 x⌋₊).filter (fun p : ℕ => p ∈ Sprime x τ'.1), (1 - 1 / (p : ℝ))) /
        ((τ'.2.1 : ℝ) * ((∏ ℓ ∈ τ'.2.2, ℓ : ℕ) : ℝ)))
  have hsumR : ∑ τ' ∈ G,
      (|B2| * x * rhoR (y1 x) τ'.1 * 2 ^ τ'.2.2.card *
        (∏ p ∈ (Finset.Icc 1 ⌊T1 x⌋₊).filter (fun p : ℕ => p ∈ Sprime x τ'.1), (1 - 1 / (p : ℝ))) /
        ((τ'.2.1 : ℝ) * ((∏ ℓ ∈ τ'.2.2, ℓ : ℕ) : ℝ))) ≤
      |B2| * Real.exp 1 * x * ∑ R ∈ (primesIcc5 (y1 x)).powerset, (rhoR (y1 x) R *
        ∏ p ∈ (Finset.Icc 1 ⌊T1 x⌋₊).filter (fun p : ℕ => p ∈ Sprime x R), (1 - 1 / (p : ℝ))) := by
    rw [← hfs, Finset.mul_sum]
    exact Finset.sum_le_sum hfibre
  rw [hV1, hVsplit]
  have : (∑ R ∈ (primesIcc5 (y1 x)).powerset, (rhoR (y1 x) R *
        ∏ p ∈ (Finset.Icc 1 ⌊T1 x⌋₊).filter (fun p : ℕ => p ∈ Sprime x R), (1 - 1 / (p : ℝ)))) =
      ∑ R ∈ (primesIcc5 (y1 x)).powerset, rhoR (y1 x) R *
        ∏ p ∈ (Finset.Icc 1 ⌊T1 x⌋₊).filter (fun p : ℕ => p ∈ Sprime x R), (1 - 1 / (p : ℝ)) := rfl
  linarith [hexc', hcardV', hsumR]
