-- Clean-room: written from the paper's mathematics only; the author's Lean (autoresearch@c4f129171efb) was not read.
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_WilliamsVariants
import Definitions.Def_ShuniaAssembly
import Theorems.Thm_ShuniaWilliams_assembly_inputs
import Theorems.Thm_WilliamsVariants_p211r_discard
import Theorems.Thm_WilliamsVariants_p211r_rows
import Theorems.Thm_WilliamsVariants_p211r_shape

theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
      ∃ pool : Finset ℕ, pool.card = ⌊X ^ 6⌋₊ ∧
        ∀ H ⊆ pool, H.card = ⌊X ^ 3⌋₊ →
          ∃ w : ℕ, WilliamsVariants.IsRigidOrderTwo w ∧ (∀ p ∈ w.primeFactors, p % 24 = 11) ∧
            Real.log w ≤ C * X ^ 3 * Real.log X ∧
            w.primeFactors ∩ pool ⊆ H ∧
            (H.card : ℝ) < ((w.primeFactors ∩ pool).card : ℝ) + X ^ (0.6 : ℝ) := by
  classical
  obtain ⟨C0, hC0pos, X0, hX0⟩ := ShuniaWilliams.assembly_inputs
  refine ⟨2 * C0, by positivity, max X0 2, ?_⟩
  intro X hX
  have hX0le : X0 ≤ X := le_trans (le_max_left X0 2) hX
  have hX2 : (2 : ℝ) ≤ X := le_trans (le_max_right X0 2) hX
  let d : ShuniaWilliams.AssemblyData C0 X := Classical.choice (hX0 X hX0le)
  refine ⟨d.pool, d.pool_card, ?_⟩
  intro H hHsub hHcard
  obtain ⟨Rfree, R, Tcorr, hRfH, hR, hTc, hmiss, hrowmiss, hprod⟩ :=
    WilliamsVariants.p211r_discard d H hHsub
  obtain ⟨T, hT⟩ := WilliamsVariants.p211r_rows d Rfree R Tcorr (hRfH.trans hHsub) hR hTc
    (fun j hj => (hrowmiss j hj).le) hprod
  obtain ⟨w, hw⟩ : ∃ w : ℕ, w = (∏ r ∈ Tcorr, r) * (∏ f ∈ Rfree, f) *
      ∏ j ∈ Finset.range d.corr.length, ∏ uv ∈ R j,
        ∏ r ∈ (if uv ∈ T j then uv.1 else uv.2), r := ⟨_, rfl⟩
  obtain ⟨hM, hq⟩ := hT w hw
  have hX1 : (1 : ℝ) ≤ X := by linarith
  have hrp : X ^ (0.6 : ℝ) ≤ X := by
    calc X ^ (0.6 : ℝ) ≤ X ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
      _ = X := Real.rpow_one X
  have hX2sq : 4 ≤ X ^ 2 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ X - 2) (by linarith : (0 : ℝ) ≤ X + 2)]
  have hX3 : 4 * X ≤ X ^ 3 := by
    calc 4 * X ≤ X ^ 2 * X := mul_le_mul_of_nonneg_right hX2sq (by linarith)
      _ = X ^ 3 := by ring
  have hfl : X ^ 3 - 1 < (⌊X ^ 3⌋₊ : ℝ) := by
    have := Nat.lt_floor_add_one (X ^ 3)
    linarith
  have hHc : (H.card : ℝ) = (⌊X ^ 3⌋₊ : ℝ) := by exact_mod_cast hHcard
  have hHle : (H.card : ℝ) ≤ X ^ 3 := by
    rw [hHc]
    exact Nat.floor_le (pow_nonneg (by linarith) 3)
  have hcardR : ((H \ Rfree).card : ℝ) + (Rfree.card : ℝ) = (H.card : ℝ) := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hRfH
  have h2 : 2 ≤ Rfree.card := by
    have h1 : (1 : ℝ) < Rfree.card := by linarith
    have h1' : 1 < Rfree.card := by exact_mod_cast h1
    omega
  obtain ⟨hrig, hmod, hlog, hinter⟩ := WilliamsVariants.p211r_shape hC0pos d H Rfree Tcorr R T
    hHsub hHle hRfH hR hTc h2 w hw hM hq
  refine ⟨w, hrig, hmod, hlog, ?_, ?_⟩
  · rw [hinter]
    exact hRfH
  · rw [hinter]
    linarith
