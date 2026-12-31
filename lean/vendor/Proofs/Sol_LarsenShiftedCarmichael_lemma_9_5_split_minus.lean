/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.lemma_9_5_split_minus`, Prove2Me theorem fdcbbda4-56f9-5011-a5e2-dbda91645880
  https://prove2.me/theorems/fdcbbda4-56f9-5011-a5e2-dbda91645880
Submission 7d21703e-b118-44d5-9f90-7bc70e0e41ab by vincentmele,
  submitted 2026-12-30 18:23 UTC, accepted 2026-12-30 18:26 UTC.
Statement by vincentmele, published 2026-12-30 17:58 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 18:26 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_lemma_9_5_split_minus`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_LarsenShiftedCarmichael_p246j_sifted_lower
import Theorems.Thm_LarsenShiftedCarmichael_p246j_parity
import Theorems.Thm_LarsenShiftedCarmichael_p246j_square_count
import Theorems.Thm_LarsenShiftedCarmichael_p246j_two_inert

open LarsenShiftedCarmichael

namespace SQ1Main

/-- For large `x`, `x / x^(1/2-η) + 1 ≤ k x / (log x)^(3/2)`. -/
private lemma eventually_small (η k : ℝ) (hη0 : 0 < η) (hη6 : η ≤ 1 / 6) (hk : 0 < k) :
    ∀ᶠ x : ℝ in Filter.atTop, 2 ≤ x ∧
      x / x ^ (1 / 2 - η) + 1 ≤ k * x / Real.log x ^ ((3 : ℝ) / 2) := by
  have h1 := (isLittleO_log_rpow_rpow_atTop ((3 : ℝ) / 2) (show (0 : ℝ) < 1 / 3 by norm_num)).def
    (show (0 : ℝ) < k / 2 by positivity)
  filter_upwards [h1, Filter.eventually_ge_atTop (2 : ℝ)] with x hx hx2
  refine ⟨hx2, ?_⟩
  have hx0 : 0 < x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  have hL : 0 < Real.log x ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hlog _
  rw [Real.norm_of_nonneg hL.le, Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)] at hx
  -- x / x^(1/2-η) = x^(1/2+η) ≤ x^(2/3)
  have hdiv : x / x ^ (1 / 2 - η) = x ^ (1 / 2 + η) := by
    rw [div_eq_iff (Real.rpow_pos_of_pos hx0 _).ne', ← Real.rpow_add hx0]
    norm_num
  have h23 : x ^ (1 / 2 + η) ≤ x ^ ((2 : ℝ) / 3) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have h1le : (1 : ℝ) ≤ x ^ ((2 : ℝ) / 3) := Real.one_le_rpow hx1 (by norm_num)
  have hsplit : x ^ ((1 : ℝ) / 3) * x ^ ((2 : ℝ) / 3) = x := by
    rw [← Real.rpow_add hx0]; norm_num
  rw [hdiv, le_div_iff₀ hL]
  calc (x ^ (1 / 2 + η) + 1) * Real.log x ^ ((3 : ℝ) / 2)
      ≤ (2 * x ^ ((2 : ℝ) / 3)) * Real.log x ^ ((3 : ℝ) / 2) := by
        apply mul_le_mul_of_nonneg_right _ hL.le; linarith
    _ ≤ (2 * x ^ ((2 : ℝ) / 3)) * (k / 2 * x ^ ((1 : ℝ) / 3)) := by
        apply mul_le_mul_of_nonneg_left hx; positivity
    _ = k * (x ^ ((1 : ℝ) / 3) * x ^ ((2 : ℝ) / 3)) := by ring
    _ = k * x := by rw [hsplit]

end SQ1Main

open SQ1Main in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_lemma_9_5_split_minus (v : ℤ) (hv : Squarefree v) (hv1 : v ≠ 1) (W : ℕ) (hW : 0 < W)
    (hWv : 8 * v ∣ (W : ℤ)) :
    ∃ η₀ x₀ : ℝ, 0 < η₀ ∧ ∀ c : ℕ, Nat.Coprime c W → c % 4 = 1 → Nat.Coprime ((c + 1) / 2) (W / 2) →
      jacobiSym v ((c + 1) / 2) = 1 → ∀ x : ℝ, x₀ ≤ x →
        η₀ * x / Real.log x ^ ((3 : ℝ) / 2) ≤
          ({p : ℕ | p.Prime ∧ (p : ℝ) ≤ x ∧ p ≡ c [MOD W] ∧
            ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ (p + 1) / 2 → jacobiSym v ℓ = 1}.ncard : ℝ) := by
  obtain ⟨c₁, hc₁, hsl⟩ := p246j_sifted_lower v hv hv1 W hW hWv
  obtain ⟨C₂, htwo⟩ := p246j_two_inert v hv hv1 W hW hWv
  set C₂' : ℝ := max C₂ 1 with hC₂'
  have hC₂'1 : (1 : ℝ) ≤ C₂' := le_max_right _ _
  set η : ℝ := min (1 / 6) (c₁ / (2 * C₂')) with hηdef
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hη6 : η ≤ 1 / 6 := min_le_left _ _
  have hηC : C₂ * η ≤ c₁ / 2 := by
    have h1 : η ≤ c₁ / (2 * C₂') := min_le_right _ _
    have h2 : C₂' * η ≤ c₁ / 2 := by
      have := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ C₂')
      calc C₂' * η ≤ C₂' * (c₁ / (2 * C₂')) := this
        _ = c₁ / 2 := by field_simp
    have h3 : C₂ * η ≤ C₂' * η := mul_le_mul_of_nonneg_right (le_max_left _ _) hη0.le
    linarith
  obtain ⟨x₁, hx₁⟩ := hsl η hη0 hη6
  obtain ⟨x₂, hx₂⟩ := htwo η hη0 hη6
  have hsq : 0 < Real.sqrt η := Real.sqrt_pos.mpr hη0
  obtain ⟨x₃, hx₃⟩ := Filter.eventually_atTop.mp
    (eventually_small η (c₁ * Real.sqrt η / 4) hη0 hη6 (by positivity))
  refine ⟨c₁ * Real.sqrt η / 4, max (max x₁ x₂) x₃, by positivity, ?_⟩
  intro c hc hc4 hcW hJ x hx
  have hxx₁ : x₁ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxx₂ : x₂ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxx₃ : x₃ ≤ x := le_trans (le_max_right _ _) hx
  obtain ⟨hx2, hsmall⟩ := hx₃ x hxx₃
  have hx0 : 0 < x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  set z : ℝ := x ^ (1 / 2 - η) with hz
  have hz1 : 1 ≤ z := Real.one_le_rpow hx1 (by linarith)
  have hz3 : x ≤ z ^ 3 := by
    rw [hz, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ ≤ x ^ ((1 / 2 - η) * ((3 : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
  set L : ℝ := Real.log x ^ ((3 : ℝ) / 2) with hL
  -- the sets
  set Sift : Set ℕ := {p : ℕ | p.Prime ∧ (p : ℝ) ≤ x ∧ p ≡ c [MOD W] ∧ ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ (p + 1) / 2 →
    ¬ ℓ ∣ W → jacobiSym v ℓ = -1 → z ≤ (ℓ : ℝ)} with hSift
  set Good : Set ℕ := {p : ℕ | p.Prime ∧ (p : ℝ) ≤ x ∧ p ≡ c [MOD W] ∧
    ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ (p + 1) / 2 → jacobiSym v ℓ = 1} with hGood
  set Bad₁ : Set ℕ := {p : ℕ | p.Prime ∧ (p : ℝ) ≤ x ∧
    ∃ ℓ : ℕ, ℓ.Prime ∧ z ≤ (ℓ : ℝ) ∧ ℓ ^ 2 ∣ (p + 1) / 2} with hBad₁
  set Bad₂ : Set ℕ := {p : ℕ | p.Prime ∧ (p : ℝ) ≤ x ∧ ∃ s ℓ₁ ℓ₂ : ℕ,
    (∀ q ∈ s.primeFactors, ¬ q ∣ W ∧ jacobiSym v q = 1) ∧
    ℓ₁.Prime ∧ ℓ₂.Prime ∧ z ≤ (ℓ₁ : ℝ) ∧ ℓ₁ < ℓ₂ ∧ (p + 1) / 2 = s * ℓ₁ * ℓ₂} with hBad₂
  have hfin : ∀ A : Set ℕ, (∀ p ∈ A, (p : ℝ) ≤ x) → A.Finite := by
    intro A hA
    apply (Set.finite_Iic ⌊x⌋₊).subset
    intro p hp
    exact Nat.le_floor (hA p hp)
  have hsub : Sift ⊆ Good ∪ Bad₁ ∪ Bad₂ := by
    intro p hp
    obtain ⟨hpp, hpx, hpc, hps⟩ := hp
    have hn : (((p + 1) / 2 : ℕ) : ℝ) < z ^ 3 := by
      have h1 : (((p + 1) / 2 : ℕ) : ℝ) ≤ ((p : ℝ) + 1) / 2 := by
        calc (((p + 1) / 2 : ℕ) : ℝ) ≤ (((p + 1 : ℕ) : ℝ)) / 2 := by
              exact_mod_cast Nat.cast_div_le
          _ = ((p : ℝ) + 1) / 2 := by push_cast; ring
      linarith
    rcases p246j_parity v W c hW hWv hc4 hcW hJ z p hpp hpc hn hps with h | h | h
    · exact Or.inl (Or.inl ⟨hpp, hpx, hpc, h⟩)
    · exact Or.inl (Or.inr ⟨hpp, hpx, h⟩)
    · exact Or.inr ⟨hpp, hpx, h⟩
  have hGf : Good.Finite := hfin Good (fun p hp => hp.2.1)
  have hB1f : Bad₁.Finite := hfin Bad₁ (fun p hp => hp.2.1)
  have hB2f : Bad₂.Finite := hfin Bad₂ (fun p hp => hp.2.1)
  have hcard : (Sift.ncard : ℝ) ≤ (Good.ncard : ℝ) + (Bad₁.ncard : ℝ) + (Bad₂.ncard : ℝ) := by
    have h1 : Sift.ncard ≤ (Good ∪ Bad₁ ∪ Bad₂).ncard :=
      Set.ncard_le_ncard hsub ((hGf.union hB1f).union hB2f)
    have h2 : (Good ∪ Bad₁ ∪ Bad₂).ncard ≤ (Good ∪ Bad₁).ncard + Bad₂.ncard := Set.ncard_union_le _ _
    have h3 : (Good ∪ Bad₁).ncard ≤ Good.ncard + Bad₁.ncard := Set.ncard_union_le _ _
    exact_mod_cast (h1.trans (h2.trans (by omega)))
  have hS : c₁ * Real.sqrt η * x / L ≤ (Sift.ncard : ℝ) := hx₁ c hc x hxx₁
  have hB1 : (Bad₁.ncard : ℝ) ≤ x / z + 1 := by
    refine (p246j_square_count x z hx0.le hz1).trans ?_
    have hz0 : 0 < z := by linarith
    rw [add_div]
    have : 1 / z ≤ 1 := by rw [div_le_one hz0]; exact hz1
    linarith
  have hB2 : (Bad₂.ncard : ℝ) ≤ C₂ * η ^ ((3 : ℝ) / 2) * x / L := hx₂ x hxx₂
  have hL0 : 0 < L := Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _
  have hη32 : η ^ ((3 : ℝ) / 2) = η * Real.sqrt η := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hη0.le (by norm_num)]
    norm_num
  have hB2' : (Bad₂.ncard : ℝ) ≤ (c₁ / 2) * Real.sqrt η * x / L := by
    refine hB2.trans ?_
    rw [hη32]
    apply div_le_div_of_nonneg_right _ hL0.le
    have : C₂ * (η * Real.sqrt η) * x = (C₂ * η) * (Real.sqrt η * x) := by ring
    rw [this]
    have : c₁ / 2 * Real.sqrt η * x = (c₁ / 2) * (Real.sqrt η * x) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hηC (by positivity)
  have hsm : x / z + 1 ≤ c₁ * Real.sqrt η / 4 * x / L := hsmall
  have e1 : c₁ * Real.sqrt η * x / L = 4 * (c₁ * Real.sqrt η / 4 * x / L) := by ring
  have e2 : (c₁ / 2) * Real.sqrt η * x / L = 2 * (c₁ * Real.sqrt η / 4 * x / L) := by ring
  rw [e1] at hS
  rw [e2] at hB2'
  linarith
