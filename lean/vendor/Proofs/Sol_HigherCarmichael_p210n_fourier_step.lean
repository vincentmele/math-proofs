/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `HigherCarmichael.p210n_fourier_step`, Prove2Me theorem 35279c1b-f3b5-53a9-ab84-6b4a1c27d72a
  https://prove2.me/theorems/35279c1b-f3b5-53a9-ab84-6b4a1c27d72a
Submission 259936c9-f101-4bdb-abbe-8a073b1361dd by vincentmele,
  submitted 2026-12-24 17:28 UTC, accepted 2026-12-24 17:28 UTC.
Statement by vincentmele, published 2026-12-24 17:22 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-24 17:28 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_HigherCarmichael_p210n_fourier_step`;
  2 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Theorems.Thm_ACarmichael_fourier_subset_count
open Real Filter
open scoped Topology

namespace HigherCarmichael

private theorem p210n_one_sub_cos (θ : ℝ) (h : |θ| ≤ π) : 2 * θ ^ 2 / π ^ 2 ≤ 1 - Real.cos θ := by
  have hpi := Real.pi_pos
  have ht0 : 0 ≤ |θ| / 2 := by positivity
  have ht1 : |θ| / 2 ≤ π / 2 := by linarith
  have hs := Real.mul_le_sin ht0 ht1
  have h2 : |θ| / π ≤ Real.sin (|θ| / 2) := by
    have : 2 / π * (|θ| / 2) = |θ| / π := by field_simp
    linarith
  have h3 : 0 ≤ |θ| / π := by positivity
  have h4 : (|θ| / π) ^ 2 ≤ Real.sin (|θ| / 2) ^ 2 := pow_le_pow_left₀ h3 h2 2
  have h5 : Real.cos θ = 1 - 2 * Real.sin (|θ| / 2) ^ 2 := by
    rw [← Real.cos_abs θ]
    have : |θ| = 2 * (|θ| / 2) := by ring
    conv_lhs => rw [this]
    rw [Real.cos_two_mul]
    have := Real.sin_sq_add_cos_sq (|θ| / 2)
    nlinarith
  have h6 : (|θ| / π) ^ 2 = θ ^ 2 / π ^ 2 := by rw [div_pow, sq_abs]
  rw [h5]
  have : 2 * θ ^ 2 / π ^ 2 = 2 * (θ ^ 2 / π ^ 2) := by ring
  rw [this]
  nlinarith

private theorem p210n_norm_one {G : Type*} [CommGroup G] [Fintype G] (χ : G →* ℂ) (x : G) : ‖χ x‖ = 1 := by
  have h1 : χ x ^ Fintype.card G = 1 := by
    rw [← map_pow, pow_card_eq_one, map_one]
  have h2 : ‖χ x‖ ^ Fintype.card G = 1 := by
    rw [← norm_pow, h1, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_ne_zero).1 h2

end HigherCarmichael

open HigherCarmichael

open Classical in
theorem _root_.P2MRelease.sol_HigherCarmichael_p210n_fourier_step (M : ℕ) (hM : 2 ≤ M) (S : Finset ℕ)
    (hS : ∀ p ∈ S, Nat.Coprime p M) (γ : ℝ) (hγ : 0 < γ) (m : ℕ) (δ : ℝ)
    (hm : 0 < m) (h2m : 2 * m ≤ S.card) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hbig : Real.log (8 * M) ≤ 4 * γ ^ 2 * m)
    (hchern : Real.log (8 * M) ≤ δ ^ 2 * m / 3)
    (hgap :
        let toUnit : ℕ → (ZMod M)ˣ :=
          fun p => if h : Nat.Coprime p M then ZMod.unitOfCoprime p h else 1
        let D : Subgroup (ZMod M)ˣ := Subgroup.closure (toUnit '' (S : Set ℕ))
        ∀ ψ : D →* ℂˣ, ψ ≠ 1 →
          (S.card : ℝ) * γ ≤
            ∑ p : S, |Complex.arg (((ψ (⟨toUnit p.1,
              Subgroup.subset_closure ⟨p.1, p.2, rfl⟩⟩ : D)) : ℂˣ) : ℂ)| / (2 * Real.pi)) :
    ∃ F : Finset (Finset ℕ), (∀ B ∈ F, B ⊆ S ∧ ∏ p ∈ B, p ≡ 1 [MOD M] ∧
        (1 - δ) * m ≤ (B.card : ℝ) ∧ (B.card : ℝ) ≤ (1 + δ) * m) ∧
      ((S.card : ℝ) / m) ^ ((1 - δ) * m) / (2 * M) ≤ (F.card : ℝ) := by
  haveI : NeZero M := ⟨by omega⟩
  set toUnit : ℕ → (ZMod M)ˣ :=
    fun p => if h : Nat.Coprime p M then ZMod.unitOfCoprime p h else 1 with htU
  set D : Subgroup (ZMod M)ˣ := Subgroup.closure (toUnit '' (S : Set ℕ)) with hD
  simp only [] at hgap
  have hSpos : (0 : ℝ) < S.card := by
    have : 0 < S.card := by omega
    exact_mod_cast this
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  haveI : Fintype D := Fintype.ofFinite D
  have hcardD : (Fintype.card D : ℝ) ≤ M := by
    have h1 : Fintype.card D ≤ Fintype.card (ZMod M)ˣ :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    rw [ZMod.card_units_eq_totient] at h1
    have h2 := Nat.totient_le M
    exact_mod_cast h1.trans h2
  have hDpos : (0 : ℝ) < Fintype.card D := by exact_mod_cast Fintype.card_pos
  let g : ℕ → D := fun p =>
    if h : p ∈ S then ⟨toUnit p, Subgroup.subset_closure ⟨p, h, rfl⟩⟩ else 1
  have hc : (0 : ℝ) < 8 * γ ^ 2 := by positivity
  have h8 : (8 : ℝ) * Fintype.card D ≤ 8 * M := by linarith
  have h8M : (0 : ℝ) < 8 * M := by
    have : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
    linarith
  have hbig' : 8 * (Fintype.card D : ℝ) ≤ Real.exp (8 * γ ^ 2 * m / 2) := by
    refine h8.trans ?_
    calc (8 : ℝ) * M = Real.exp (Real.log (8 * M)) := (Real.exp_log h8M).symm
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  have hchern' : 8 * (Fintype.card D : ℝ) * Real.exp (-(δ ^ 2 * m / 3)) ≤ 1 := by
    have : 8 * (Fintype.card D : ℝ) ≤ Real.exp (δ ^ 2 * m / 3) := by
      refine h8.trans ?_
      calc (8 : ℝ) * M = Real.exp (Real.log (8 * M)) := (Real.exp_log h8M).symm
        _ ≤ _ := Real.exp_le_exp.2 hchern
    calc 8 * (Fintype.card D : ℝ) * Real.exp (-(δ ^ 2 * m / 3))
        ≤ Real.exp (δ ^ 2 * m / 3) * Real.exp (-(δ ^ 2 * m / 3)) :=
          mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have hchar : ∀ χ : D →* ℂ, χ ≠ 1 →
      χ ∈ (∅ : Finset (D →* ℂ)) ∨
        8 * γ ^ 2 * (S.card : ℝ) ≤ ∑ i ∈ S, (1 - (χ (g i)).re) := by
    intro χ hχ
    right
    have hψ : χ.toHomUnits ≠ 1 := by
      intro h
      apply hχ
      ext y
      have := congrArg (fun ψ : D →* ℂˣ => ((ψ y : ℂˣ) : ℂ)) h
      simpa using this
    have hg := hgap χ.toHomUnits hψ
    have hterm : ∀ i ∈ S, 2 * (Complex.arg (χ (g i))) ^ 2 / π ^ 2 ≤ 1 - (χ (g i)).re := by
      intro i hi
      have hn := p210n_norm_one χ (g i)
      have hne : χ (g i) ≠ 0 := by
        intro h0; rw [h0] at hn; simp at hn
      have hcos := Complex.cos_arg hne
      rw [hn, div_one] at hcos
      rw [← hcos]
      exact p210n_one_sub_cos _ (Complex.abs_arg_le_pi _)
    have hsumeq : ∑ p : S, |Complex.arg (((χ.toHomUnits (⟨toUnit p.1,
        Subgroup.subset_closure ⟨p.1, p.2, rfl⟩⟩ : D)) : ℂˣ) : ℂ)| / (2 * Real.pi) =
        ∑ i ∈ S, |Complex.arg (χ (g i))| / (2 * Real.pi) := by
      rw [← Finset.sum_coe_sort S]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      have : g p.1 = ⟨toUnit p.1, Subgroup.subset_closure ⟨p.1, p.2, rfl⟩⟩ := by
        simp [g, p.2]
      rw [this]
      rfl
    rw [hsumeq, ← Finset.sum_div] at hg
    have hpi := Real.pi_pos
    have hg2 : 2 * π * (S.card * γ) ≤ ∑ i ∈ S, |Complex.arg (χ (g i))| := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * π)).1 hg
      linarith
    have hcs := sq_sum_le_card_mul_sum_sq (s := S) (f := fun i => |Complex.arg (χ (g i))|)
    simp only [sq_abs] at hcs
    have hlow : (2 * π * (S.card * γ)) ^ 2 ≤ S.card * ∑ i ∈ S, (Complex.arg (χ (g i))) ^ 2 := by
      have hnn : 0 ≤ 2 * π * (S.card * γ) := by positivity
      exact (pow_le_pow_left₀ hnn hg2 2).trans hcs
    have hsum : ∑ i ∈ S, 2 * (Complex.arg (χ (g i))) ^ 2 / π ^ 2 ≤ ∑ i ∈ S, (1 - (χ (g i)).re) :=
      Finset.sum_le_sum hterm
    have hsum2 : ∑ i ∈ S, 2 * (Complex.arg (χ (g i))) ^ 2 / π ^ 2 =
        2 / π ^ 2 * ∑ i ∈ S, (Complex.arg (χ (g i))) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      ring
    rw [hsum2] at hsum
    refine le_trans ?_ hsum
    have hpi2 : (0 : ℝ) < π ^ 2 := by positivity
    rw [show (8 : ℝ) * γ ^ 2 * S.card = 2 / π ^ 2 * ((2 * π * (S.card * γ)) ^ 2 / S.card) by
      field_simp; ring]
    have : (2 * π * (S.card * γ)) ^ 2 / S.card ≤ ∑ i ∈ S, (Complex.arg (χ (g i))) ^ 2 := by
      rw [div_le_iff₀ hSpos]; linarith
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have hT : ∑ χ ∈ (∅ : Finset (D →* ℂ)), ∏ j ∈ (∅ : Finset Empty), ‖(1 + χ ((fun e : Empty => e.elim) j)) / 2‖ ≤ 1 / 8 := by
    simp
  have hfs := ACarmichael.fourier_subset_count (G := D) (ι := ℕ) (κ := Empty) S (∅ : Finset Empty) g
    (fun e : Empty => e.elim) m (8 * γ ^ 2) δ hm h2m hc hδ0 hδ1 hbig' hchern' ∅ hT hchar
  have hcoe : ∀ i ∈ S, (((g i : D) : (ZMod M)ˣ) : ZMod M) = (i : ZMod M) := by
    intro i hi
    have hc : Nat.Coprime i M := hS i hi
    simp only [g, dif_pos hi, htU, dif_pos hc]
    exact ZMod.coe_unitOfCoprime i hc
  have hpairs : ∀ BK ∈ (S.powerset ×ˢ (∅ : Finset Empty).powerset), BK.2 = ∅ := by
    intro BK hBK
    rw [Finset.mem_product] at hBK
    simpa using hBK.2
  refine ⟨S.powerset.filter (fun B => (∏ i ∈ B, g i) = 1 ∧ (1 - δ) * m ≤ (B.card : ℝ) ∧
      (B.card : ℝ) ≤ (1 + δ) * m), ?_, ?_⟩
  · intro B hB
    rw [Finset.mem_filter, Finset.mem_powerset] at hB
    obtain ⟨hBS, hprod, h1, h2⟩ := hB
    refine ⟨hBS, ?_, h1, h2⟩
    have e1 := congrArg (fun y : D => (((y : D) : (ZMod M)ˣ) : ZMod M)) hprod
    have e2 : (((∏ i ∈ B, g i : D) : (ZMod M)ˣ) : ZMod M) =
        ∏ i ∈ B, (((g i : D) : (ZMod M)ˣ) : ZMod M) := by
      have := map_prod ((Units.coeHom (ZMod M)).comp D.subtype) g B
      simpa using this
    rw [e2] at e1
    have e3 : ∏ i ∈ B, (((g i : D) : (ZMod M)ˣ) : ZMod M) = ((∏ i ∈ B, i : ℕ) : ZMod M) := by
      rw [Nat.cast_prod]
      exact Finset.prod_congr rfl (fun i hi => hcoe i (hBS hi))
    rw [e3] at e1
    have e4 : ((∏ i ∈ B, i : ℕ) : ZMod M) = ((1 : ℕ) : ZMod M) := by
      rw [e1]; simp
    exact (ZMod.natCast_eq_natCast_iff _ _ _).1 e4
  · set Fam : Finset (Finset ℕ) := S.powerset.filter (fun B => (∏ i ∈ B, g i) = 1 ∧
      (1 - δ) * m ≤ (B.card : ℝ) ∧ (B.card : ℝ) ≤ (1 + δ) * m) with hFam
    set Pairs : Finset (Finset ℕ × Finset Empty) := ((S.powerset ×ˢ (∅ : Finset Empty).powerset).filter
        (fun BK : Finset ℕ × Finset Empty =>
          (∏ i ∈ BK.1, g i) * (∏ j ∈ BK.2, (fun e : Empty => e.elim) j) = 1 ∧
            (1 - δ) * m ≤ (BK.1.card : ℝ) ∧ (BK.1.card : ℝ) ≤ (1 + δ) * m)) with hPairs
    have hle : Pairs.card ≤ Fam.card := by
      refine Finset.card_le_card_of_injOn Prod.fst (fun BK hBK => ?_) ?_
      · rw [hPairs, Finset.mem_coe, Finset.mem_filter] at hBK
        obtain ⟨hmem, hpr, h1, h2⟩ := hBK
        have hb2 := hpairs BK hmem
        rw [Finset.mem_product, Finset.mem_powerset] at hmem
        rw [hFam, Finset.mem_coe, Finset.mem_filter]
        refine ⟨Finset.mem_powerset.2 hmem.1, ?_, h1, h2⟩
        rw [hb2] at hpr
        simpa using hpr
      · intro BK₁ h₁ BK₂ h₂ he
        rw [hPairs, Finset.mem_coe, Finset.mem_filter] at h₁ h₂
        have e1 := hpairs BK₁ h₁.1
        have e2 := hpairs BK₂ h₂.1
        exact Prod.ext he (by rw [e1, e2])
    refine le_trans ?_ (Nat.cast_le.2 hle)
    refine le_trans ?_ hfs
    simp only [Finset.card_empty, pow_zero, one_mul]
    have hnum : 0 ≤ ((S.card : ℝ) / m) ^ ((1 - δ) * m) :=
      Real.rpow_nonneg (by positivity) _
    exact div_le_div_of_nonneg_left hnum (by positivity) (by linarith)
