/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `L2MinusVanishing.lemma_4_5_kappa_limit`, Prove2Me theorem f9e4fade-a022-59b0-a6c5-d3291c148639
  https://prove2.me/theorems/f9e4fade-a022-59b0-a6c5-d3291c148639
Submission 2c3ba70f-56f7-46f8-a11a-7882471369ec by vincentmele,
  submitted 2026-12-27 02:05 UTC, accepted 2026-12-27 02:08 UTC.
Statement by vincentmele, published 2026-12-26 20:40 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 02:08 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_L2MinusVanishing_lemma_4_5_kappa_limit`;
  10 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import Theorems.Thm_ArtinPrimitiveRoots_mertens_product
import Theorems.Thm_L2MinusVanishing_p245d_kappa_multipliable

open L2MinusVanishing Filter Topology

namespace P245DL

/-- The factors of the product defining `κ₀`. -/
private noncomputable def Fk (ℓ : ℕ) : ℝ :=
  if ℓ.Prime ∧ 5 ≤ ℓ then (ℓ : ℝ) ^ 2 * ((ℓ : ℝ) - 3) / ((ℓ : ℝ) - 1) ^ 3 else 1

private lemma hmult : Multipliable Fk := p245d_kappa_multipliable

/-- The index `n` with `ℓ < z ↔ ℓ ≤ n`. -/
private noncomputable def nz (z : ℝ) : ℕ := ⌈z⌉₊ - 1

private lemma vprod_eq (z : ℝ) (hz : 0 < z) :
    Vprod z = ∏ ℓ ∈ (Finset.range (nz z + 1)).filter (fun ℓ : ℕ => ℓ.Prime ∧ 5 ≤ ℓ),
      (1 - 2 / ((ℓ : ℝ) - 1)) := by
  unfold Vprod
  apply Finset.prod_congr _ (fun _ _ => rfl)
  ext ℓ
  simp only [Finset.mem_filter, Finset.mem_range, nz]
  have hc : 1 ≤ ⌈z⌉₊ := Nat.one_le_iff_ne_zero.2 (by simpa using hz)
  have h1 : (ℓ : ℝ) < z ↔ ℓ < ⌈z⌉₊ := (Nat.lt_ceil).symm
  constructor
  · rintro ⟨h, hp, h5, hz'⟩; exact ⟨by omega, hp, h5⟩
  · rintro ⟨h, hp, h5⟩; exact ⟨by omega, hp, h5, h1.2 (by omega)⟩

private lemma split (n : ℕ) (hn : 3 ≤ n) :
    ∏ ℓ ∈ (Finset.range (n + 1)).filter (fun ℓ : ℕ => ℓ.Prime ∧ 5 ≤ ℓ), (1 - 2 / ((ℓ : ℝ) - 1)) =
      9 * (ArtinPrimitiveRoots.mertensProduct n) ^ 2 * ∏ ℓ ∈ Finset.range (n + 1), Fk ℓ := by
  classical
  set A5 := (Finset.range (n + 1)).filter (fun ℓ : ℕ => ℓ.Prime ∧ 5 ≤ ℓ) with hA5
  have hA : (Finset.range (n + 1)).filter Nat.Prime = insert 2 (insert 3 A5) := by
    ext ℓ
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, hA5]
    constructor
    · rintro ⟨h, hp⟩
      by_cases h5 : 5 ≤ ℓ
      · exact Or.inr (Or.inr ⟨h, hp, h5⟩)
      · have : ℓ = 2 ∨ ℓ = 3 := by
          interval_cases ℓ <;> first | omega | (exfalso; revert hp; decide)
        omega
    · rintro (h | h | ⟨h, hp, _⟩)
      · subst h; exact ⟨by omega, Nat.prime_two⟩
      · subst h; exact ⟨by omega, Nat.prime_three⟩
      · exact ⟨h, hp⟩
  have hmp : ArtinPrimitiveRoots.mertensProduct n = (1 / 3) * ∏ ℓ ∈ A5, (1 - 1 / (ℓ : ℝ)) := by
    unfold ArtinPrimitiveRoots.mertensProduct
    rw [Nat.floor_natCast, hA, Finset.prod_insert, Finset.prod_insert]
    · push_cast; ring
    · simp [hA5]
    · simp [hA5]
  have hF : ∏ ℓ ∈ Finset.range (n + 1), Fk ℓ =
      ∏ ℓ ∈ A5, (ℓ : ℝ) ^ 2 * ((ℓ : ℝ) - 3) / ((ℓ : ℝ) - 1) ^ 3 := by
    rw [hA5, Finset.prod_filter]
    rfl
  have hprod : ∏ ℓ ∈ A5, (1 - 2 / ((ℓ : ℝ) - 1)) =
      (∏ ℓ ∈ A5, (1 - 1 / (ℓ : ℝ))) ^ 2 * ∏ ℓ ∈ A5, (ℓ : ℝ) ^ 2 * ((ℓ : ℝ) - 3) / ((ℓ : ℝ) - 1) ^ 3 := by
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro ℓ hℓ
    have h5 : (5 : ℝ) ≤ ℓ := by
      have := (Finset.mem_filter.1 hℓ).2.2
      exact_mod_cast this
    have h1 : (ℓ : ℝ) - 1 ≠ 0 := by linarith
    have h2 : (ℓ : ℝ) ≠ 0 := by linarith
    field_simp
    ring
  rw [hF, hmp, hprod]
  ring


private lemma nz_ge (z : ℝ) (hz : 0 < z) : z - 1 ≤ (nz z : ℝ) := by
  have hc : 1 ≤ ⌈z⌉₊ := Nat.one_le_iff_ne_zero.2 (by simpa using hz)
  unfold nz
  rw [Nat.cast_sub hc]
  have := Nat.le_ceil z
  simp only [Nat.cast_one]
  linarith

private lemma nz_lt (z : ℝ) (hz : 0 < z) : (nz z : ℝ) < z := by
  have hc : 1 ≤ ⌈z⌉₊ := Nat.one_le_iff_ne_zero.2 (by simpa using hz)
  unfold nz
  rw [Nat.cast_sub hc]
  have := Nat.ceil_lt_add_one hz.le
  simp only [Nat.cast_one]
  linarith

private lemma tendsto_nz : Tendsto (fun z : ℝ => (nz z : ℝ)) atTop atTop := by
  apply tendsto_atTop_mono' (f₁ := fun z : ℝ => z - 1)
  · filter_upwards [eventually_gt_atTop 0] with z hz using nz_ge z hz
  · exact tendsto_atTop_add_const_right _ _ tendsto_id

private lemma tendsto_ratio_upper :
    Tendsto (fun z : ℝ => Real.log z / Real.log (z - 1)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun z : ℝ => 1 - 1 / z) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_atTop_zero
  have h2 : Tendsto (fun z : ℝ => Real.log (1 - 1 / z)) atTop (𝓝 0) := by
    simpa using h1.log one_ne_zero
  have h3 : Tendsto (fun z : ℝ => Real.log (z - 1)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_id)
  have h4 : Tendsto (fun z : ℝ => -Real.log (1 - 1 / z) / Real.log (z - 1)) atTop (𝓝 0) :=
    (h2.neg.congr' (by simp) |>.div_atTop h3 : _) 
  have h5 : Tendsto (fun z : ℝ => 1 + (-Real.log (1 - 1 / z)) / Real.log (z - 1)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h4
  refine h5.congr' ?_
  filter_upwards [eventually_gt_atTop 2] with z hz
  have hz1 : 0 < z - 1 := by linarith
  have hlog : 0 < Real.log (z - 1) := Real.log_pos (by linarith)
  have : Real.log (z - 1) = Real.log z + Real.log (1 - 1 / z) := by
    rw [← Real.log_mul (by linarith) (by
      have : 1 / z < 1 := by rw [div_lt_one (by linarith)]; linarith
      linarith)]
    congr 1
    field_simp
  rw [this] at hlog ⊢
  generalize Real.log (1 - 1 / z) = b at *
  generalize Real.log z = a at *
  have hne : a + b ≠ 0 := hlog.ne'
  field_simp
  ring

private lemma tendsto_ratio :
    Tendsto (fun z : ℝ => Real.log z / Real.log (nz z)) atTop (𝓝 1) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_ratio_upper
  · filter_upwards [eventually_gt_atTop 3] with z hz
    have h1 := nz_ge z (by linarith)
    have h2 := nz_lt z (by linarith)
    have hn : (1 : ℝ) < nz z := by linarith
    have hl : 0 < Real.log (nz z) := Real.log_pos hn
    rw [le_div_iff₀ hl, one_mul]
    exact Real.log_le_log (by linarith) h2.le
  · filter_upwards [eventually_gt_atTop 3] with z hz
    have h1 := nz_ge z (by linarith)
    have h2 := nz_lt z (by linarith)
    have hl : 0 < Real.log (z - 1) := Real.log_pos (by linarith)
    have hlz : 0 ≤ Real.log z := Real.log_nonneg (by linarith)
    exact div_le_div_of_nonneg_left hlz hl (Real.log_le_log (by linarith) h1)

end P245DL

open P245DL in
theorem _root_.P2MRelease.sol_L2MinusVanishing_lemma_4_5_kappa_limit :
    Tendsto (fun z : ℝ => Real.log z ^ 2 * Vprod z) atTop (𝓝 kappa0) := by
  have hnzn : Tendsto nz atTop atTop := by
    have := tendsto_nz
    exact tendsto_natCast_atTop_iff.1 this
  have hmp : Tendsto (fun z : ℝ => ArtinPrimitiveRoots.mertensProduct (nz z : ℝ) * Real.log (nz z : ℝ))
      atTop (𝓝 (Real.exp (-Real.eulerMascheroniConstant))) :=
    ArtinPrimitiveRoots.mertens_product.comp tendsto_nz
  have hpn : Tendsto (fun z : ℝ => ∏ ℓ ∈ Finset.range (nz z + 1), Fk ℓ) atTop
      (𝓝 (∏' ℓ, Fk ℓ)) :=
    hmult.hasProd.tendsto_prod_nat.comp (tendsto_add_atTop_nat 1 |>.comp hnzn)
  have hlim := ((hmp.mul tendsto_ratio).pow 2).const_mul 9 |>.mul hpn
  have hval : 9 * (Real.exp (-Real.eulerMascheroniConstant) * 1) ^ 2 * ∏' ℓ, Fk ℓ = kappa0 := by
    show _ = 9 * Real.exp (-2 * Real.eulerMascheroniConstant) * ∏' ℓ, Fk ℓ
    rw [mul_one, ← Real.exp_nat_mul]
    congr 3
    push_cast; ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 4] with z hz
  have h1 := nz_ge z (by linarith)
  have h2 : (3 : ℝ) ≤ nz z := by linarith
  have hn3 : 3 ≤ nz z := by exact_mod_cast h2
  have hl : 0 < Real.log (nz z) := Real.log_pos (by linarith)
  rw [vprod_eq z (by linarith), split (nz z) hn3]
  field_simp
