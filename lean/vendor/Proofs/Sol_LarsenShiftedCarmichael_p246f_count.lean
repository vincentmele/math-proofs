/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246f_count`, Prove2Me theorem 81e4e724-4e55-59af-b67c-4cb7808f67ee
  https://prove2.me/theorems/81e4e724-4e55-59af-b67c-4cb7808f67ee
Submission 9b5de2aa-8359-41b0-ad9e-766e1780795d by vincentmele,
  submitted 2026-12-30 05:45 UTC, accepted 2026-12-30 11:02 UTC.
Statement by vincentmele, published 2026-12-30 04:42 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 11:02 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246f_count`;
  2 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3
import Theorems.Thm_LarsenShiftedCarmichael_p246f_at_scale
import Theorems.Thm_LarsenShiftedCarmichael_p246f_dense
import Theorems.Thm_LarsenShiftedCarmichael_lemma_4_11_scales

/-! The count of seeds for every large `X`, for one `ι`. `p246f_at_scale` gives the scales
`s(y, J') = P(y)^{2HJ(y) + (1 + 2ι)J'}` (`y ≥ y₁`, `J(y)² ≤ J' ≤ N(y)^ι`) and the count at each scale with
`y ≥ max y₁ y₂(η)`. Apply `lemma_4_11_scales` with `c = E(ι) > 0`, the set `S` of the scales and
`cnt X = seedCount X`:
* `cnt` is monotone: the seed set grows with `X` and is finite (it lies in `{N ≤ ⌊X⌋₊}`);
* `S` is dense on a logarithmic scale by `p246f_dense` at `θ = 1/6 − 2ι`, `θ' = θ + ι(1/18 − 3ι)`;
* for `ε > 0`, `p246f_at_scale` gives `y₂`; a scale with `y < y₂` satisfies
  `log s ≤ 7Y^{θ'} log Y · (2H e^{400 Y^θ log Y} + 3e^{ιY})` with `Y = max y₁ y₂`, because
  `log P ≤ 7y^{θ'} log y`, `J ≤ e^{400 y^θ log y}` and `J' ≤ N^ι ≤ e^{ι log N} ≤ e^{ιy}`; so every scale above
  `s₁ = e^{that} + 1` has `y ≥ y₂`. -/

open LarsenShiftedCarmichael

namespace P246fCount

/-- The seed count is monotone in `x`. -/
private lemma seedCount_mono (a b : ℤ) (m q₀ : ℕ) (a₀ : ℤ) (ℓ₀ : ℕ) :
    Monotone (fun X : ℝ => (seedCount a b m q₀ a₀ ℓ₀ X : ℝ)) := by
  intro X X' hXX'
  have hfin : Set.Finite {N : ℕ | Squarefree N ∧ (N : ℝ) ≤ X' ∧ Nat.Coprime N (2 * b.natAbs * m * q₀) ∧
      N.primeFactors.card ≡ 2 [MOD ℓ₀] ∧
      ∀ p ∈ N.primeFactors, (p : ℤ) ≡ a₀ [ZMOD q₀] ∧ ((p : ℤ) - a) ∣ ((m : ℤ) * N - b)} := by
    apply (Set.finite_Iic ⌊X'⌋₊).subset
    intro N hN
    simp only [Set.mem_ofPred_eq] at hN
    exact Set.mem_Iic.mpr (Nat.le_floor hN.2.1)
  have hle : seedCount a b m q₀ a₀ ℓ₀ X ≤ seedCount a b m q₀ a₀ ℓ₀ X' := by
    unfold seedCount
    apply Set.ncard_le_ncard _ hfin
    intro N hN
    simp only [Set.mem_ofPred_eq] at hN ⊢
    exact ⟨hN.1, le_trans hN.2.1 hXX', hN.2.2⟩
  simp only
  exact_mod_cast hle

/-- A bound for the value of a scale `s(y, J')` with `y ≤ Y`. -/
private lemma scale_bound (θ θ' ι : ℝ) (hθ : 0 ≤ θ) (hθ' : 0 ≤ θ') (hι : 0 < ι) (hι1 : ι ≤ 1)
    (H : ℕ) (Jf Pf : ℝ → ℕ) (Nf : ℝ → ℝ) (y Y : ℝ) (hy2 : 2 ≤ y) (hyY : y ≤ Y)
    (hJy : y ≤ (Jf y : ℝ)) (hP : 2 ≤ Pf y) (hlP : Real.log (Pf y) ≤ 7 * y ^ θ' * Real.log y)
    (hlJ : Real.log (Jf y) ≤ 400 * y ^ θ * Real.log y) (hlN : Real.log (Nf y) ≤ y)
    (J' : ℕ) (hJ' : (J' : ℝ) ≤ Nf y ^ ι) :
    (Pf y : ℝ) ^ ((2 * H * Jf y + (1 + 2 * ι) * J' : ℝ)) ≤
      Real.exp (7 * Y ^ θ' * Real.log Y *
        (2 * H * Real.exp (400 * Y ^ θ * Real.log Y) + 3 * Real.exp (ι * Y))) := by
  have hy0 : 0 < y := by linarith
  have hY0 : 0 < Y := by linarith
  have hP2 : (2 : ℝ) ≤ Pf y := by exact_mod_cast hP
  have hPpos : (0 : ℝ) < Pf y := by linarith
  rw [Real.rpow_def_of_pos hPpos]
  apply Real.exp_le_exp.mpr
  have hlogy : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  have hlogyY : Real.log y ≤ Real.log Y := Real.log_le_log hy0 hyY
  have hθ'yY : y ^ θ' ≤ Y ^ θ' := Real.rpow_le_rpow hy0.le hyY hθ'
  have hθyY : y ^ θ ≤ Y ^ θ := Real.rpow_le_rpow hy0.le hyY hθ
  have hYθ'0 : 0 ≤ Y ^ θ' := Real.rpow_nonneg hY0.le _
  have hYθ0 : 0 ≤ Y ^ θ := Real.rpow_nonneg hY0.le _
  have hlP0 : 0 ≤ Real.log (Pf y) := Real.log_nonneg (by linarith)
  have hA : Real.log (Pf y) ≤ 7 * Y ^ θ' * Real.log Y := by
    calc Real.log (Pf y) ≤ 7 * y ^ θ' * Real.log y := hlP
      _ ≤ 7 * Y ^ θ' * Real.log Y := mul_le_mul (by linarith) hlogyY hlogy (by linarith)
  have hJpos : (0 : ℝ) < Jf y := by linarith
  have hJ : (Jf y : ℝ) ≤ Real.exp (400 * Y ^ θ * Real.log Y) := by
    calc (Jf y : ℝ) = Real.exp (Real.log (Jf y)) := (Real.exp_log hJpos).symm
      _ ≤ Real.exp (400 * Y ^ θ * Real.log Y) := by
        apply Real.exp_le_exp.mpr
        calc Real.log (Jf y) ≤ 400 * y ^ θ * Real.log y := hlJ
          _ ≤ 400 * Y ^ θ * Real.log Y := mul_le_mul (by linarith) hlogyY hlogy (by linarith)
  have hJ'b : (J' : ℝ) ≤ Real.exp (ι * Y) := by
    calc (J' : ℝ) ≤ Nf y ^ ι := hJ'
      _ ≤ |Nf y ^ ι| := le_abs_self _
      _ ≤ Real.exp (Real.log (Nf y) * ι) := Real.abs_rpow_le_exp_log_mul _ _
      _ ≤ Real.exp (ι * Y) := by
        apply Real.exp_le_exp.mpr
        have := mul_le_mul_of_nonneg_right (hlN.trans hyY) hι.le
        linarith
  have he0 : 0 ≤ (2 * H * Jf y + (1 + 2 * ι) * J' : ℝ) :=
    add_nonneg (by positivity) (mul_nonneg (by linarith) (Nat.cast_nonneg _))
  have he : (2 * H * Jf y + (1 + 2 * ι) * J' : ℝ) ≤
      2 * H * Real.exp (400 * Y ^ θ * Real.log Y) + 3 * Real.exp (ι * Y) := by
    have h1 : (2 * H * Jf y : ℝ) ≤ 2 * H * Real.exp (400 * Y ^ θ * Real.log Y) :=
      mul_le_mul_of_nonneg_left hJ (by positivity)
    have h2 : ((1 + 2 * ι) * J' : ℝ) ≤ 3 * Real.exp (ι * Y) :=
      mul_le_mul (by linarith) hJ'b (Nat.cast_nonneg _) (by norm_num)
    linarith
  exact mul_le_mul hA he he0 (le_trans hlP0 hA)

end P246fCount

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246f_count (a b : ℤ) (m q₀ : ℕ) (a₀ : ℤ) (ℓ₀ : ℕ) (ha : a = 1 ∨ a = -1) (hb : Odd b)
    (hm : 0 < m) (hmo : Odd m) (hms : Squarefree m) (hbm : Int.gcd b m = 1) (hE : ¬ InE (b * m))
    (hq₀ : 0 < q₀) (hq₀e : Even q₀) (ha₀ : Int.gcd a₀ q₀ = 1) (ha₀' : Int.gcd (a₀ - a) q₀ = 2)
    (hℓ₀ : 0 < ℓ₀) (hpar : a = -1 → Even ℓ₀)
    (ι : ℝ) (hι : 0 < ι) (hι' : ι ≤ 1 / 1000) (η : ℝ) (hη : 0 < η) :
    ∃ X₁ : ℝ, ∀ X : ℝ, X₁ ≤ X →
      X ^ ((1 - 2 * ι) / (1 + 2 * ι) * (1 - ι) * ((1 / 18 - 3 * ι) * (1 - ι) * (1 / 5 - 5 * ι) / (6 / 5 - 5 * ι)) - η) < (seedCount a b m q₀ a₀ ℓ₀ X : ℝ) := by
  obtain ⟨H, y₁, Jf, Pf, Nf, hH, hy₁, hbd, hsc⟩ := LarsenShiftedCarmichael.p246f_at_scale a b m q₀ a₀ ℓ₀
    ha hb hm hmo hms hbm hE hq₀ hq₀e ha₀ ha₀' hℓ₀ hpar ι hι hι'
  set c : ℝ := (1 - 2 * ι) / (1 + 2 * ι) * (1 - ι) *
    ((1 / 18 - 3 * ι) * (1 - ι) * (1 / 5 - 5 * ι) / (6 / 5 - 5 * ι)) with hcdef
  have hc : 0 < c := by
    have h1 : 0 < (1 - 2 * ι) / (1 + 2 * ι) := div_pos (by linarith) (by linarith)
    have h2 : 0 < (1 / 18 - 3 * ι) * (1 - ι) * (1 / 5 - 5 * ι) / (6 / 5 - 5 * ι) :=
      div_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)
    exact mul_pos (mul_pos h1 (by linarith)) h2
  have hθ0 : 0 < 1 / 6 - 2 * ι := by linarith
  have hgap : 0 < ι * (1 / 18 - 3 * ι) := mul_pos hι (by linarith)
  have hθ'1 : 1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι) ≤ 1 := by nlinarith
  set S : Set ℝ := {s | ∃ y, y₁ ≤ y ∧ ∃ J' : ℕ, Jf y ^ 2 ≤ J' ∧ (J' : ℝ) ≤ Nf y ^ ι ∧
      s = (Pf y : ℝ) ^ ((2 * H * Jf y + (1 + 2 * ι) * J' : ℝ))} with hSdef
  have hdense := LarsenShiftedCarmichael.p246f_dense (1 / 6 - 2 * ι) (1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι)) ι
    hθ0 (by linarith) hθ'1 hι (by linarith) H hH y₁ hy₁ Jf Pf Nf hbd
  have hdS : ∀ η : ℝ, 0 < η → ∃ X₁ : ℝ, ∀ X : ℝ, X₁ ≤ X →
      ∃ s ∈ S, 1 < s ∧ s ≤ X ∧ Real.log X ≤ (1 + η) * Real.log s := by
    intro η hη
    obtain ⟨X₁, hX₁⟩ := hdense η hη
    refine ⟨X₁, fun X hX => ?_⟩
    obtain ⟨y, hy, J', hJ1, hJ2, h1, h2, h3⟩ := hX₁ X hX
    exact ⟨_, ⟨y, hy, J', hJ1, hJ2, rfl⟩, h1, h2, h3⟩
  have hcS : ∀ ε : ℝ, 0 < ε → ∃ s₁ : ℝ, ∀ s ∈ S, s₁ ≤ s →
      s ^ (c - ε) < (fun X : ℝ => (seedCount a b m q₀ a₀ ℓ₀ X : ℝ)) s := by
    intro ε hε
    obtain ⟨y₂, hy₂⟩ := hsc ε hε
    refine ⟨Real.exp (7 * (max y₁ y₂) ^ (1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι)) * Real.log (max y₁ y₂) *
        (2 * H * Real.exp (400 * (max y₁ y₂) ^ (1 / 6 - 2 * ι) * Real.log (max y₁ y₂)) +
          3 * Real.exp (ι * (max y₁ y₂)))) + 1, ?_⟩
    rintro s ⟨y, hy, J', hJ1, hJ2, rfl⟩ hs
    by_cases hyy : y₂ ≤ y
    · exact hy₂ y hyy hy J' hJ1 hJ2
    · exfalso
      obtain ⟨hJy, hP, hlP, hlJ, _, hlN⟩ := hbd y hy
      have hbound := P246fCount.scale_bound (1 / 6 - 2 * ι) (1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι)) ι
        hθ0.le (by linarith) hι (by linarith) H Jf Pf Nf y (max y₁ y₂) (by linarith)
        (le_trans (le_of_lt (not_le.mp hyy)) (le_max_right _ _)) hJy hP hlP hlJ hlN J' hJ2
      linarith
  exact LarsenShiftedCarmichael.lemma_4_11_scales c hc S _ (P246fCount.seedCount_mono a b m q₀ a₀ ℓ₀)
    hdS hcS η hη
