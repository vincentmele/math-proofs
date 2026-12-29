/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichael.p186cu_sumell`, Prove2Me theorem 33205782-eced-55ec-a2c0-ecd3f1a09d68
  https://prove2.me/theorems/33205782-eced-55ec-a2c0-ecd3f1a09d68
Submission 4c8e488d-8b7d-48a0-b73d-1935033ffdc0 by vincentmele,
  submitted 2026-12-23 07:56 UTC, accepted 2026-12-23 07:57 UTC.
Statement by vincentmele, published 2026-12-23 07:50 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 07:57 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichael_p186cu_sumell`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
open Real Filter
open scoped Topology

namespace ABCarmichael

private theorem p186cu_sumell_aux (Ls : Finset ℕ) (x β e₀ A σ Cd C₁ ζ lam : ℝ) (W : ℕ → ℝ)
    (hLs : ∀ ℓ ∈ Ls, ℓ.Prime ∧ x ^ β < ℓ) (hβ1 : 0 < x ^ β - 1)
    (hAσ : 0 ≤ A + σ) (hCd : 0 ≤ Cd) (hζ : 0 ≤ ζ) (hC₁ : 0 ≤ C₁) (hlam : 0 ≤ lam) (hx : 0 ≤ x)
    (hW : ∀ ℓ ∈ Ls, W ℓ ≤ 1 / ((ℓ : ℝ) - 1) *
      ((x + 1) * (if (ℓ : ℝ) ≤ x ^ e₀ then A + σ else Cd) + ζ * (C₁ * lam))) :
    ∑ ℓ ∈ Ls, W ℓ ≤ (1 + 1 / (x ^ β - 1)) *
      (((x + 1) * (A + σ) + ζ * (C₁ * lam)) * (∑ ℓ ∈ Ls, (1 : ℝ) / ℓ) +
        (x + 1) * Cd * (∑ ℓ ∈ Ls.filter (fun ℓ : ℕ => x ^ e₀ < ℓ), (1 : ℝ) / ℓ)) := by
  set Eps : ℝ := 1 + 1 / (x ^ β - 1) with hEps
  have hEpsnn : 0 ≤ Eps := by
    rw [hEps]; have : 0 < 1 / (x ^ β - 1) := by positivity
    linarith
  set K₀ : ℝ := (x + 1) * (A + σ) + ζ * (C₁ * lam) with hK₀
  have hK₀nn : 0 ≤ K₀ := by rw [hK₀]; positivity
  have hper : ∀ ℓ ∈ Ls, W ℓ ≤ K₀ * Eps * (1 / (ℓ : ℝ)) +
      (if x ^ e₀ < ℓ then (x + 1) * Cd * Eps * (1 / (ℓ : ℝ)) else 0) := by
    intro ℓ hℓ
    have h1 := hLs ℓ hℓ
    have hℓpos : (0 : ℝ) < ℓ := by exact_mod_cast h1.1.pos
    have hℓx := h1.2
    have hℓ1 : 0 < (ℓ : ℝ) - 1 := by
      have : (1 : ℝ) < ℓ := by exact_mod_cast h1.1.one_lt
      linarith
    have hinv : 1 / ((ℓ : ℝ) - 1) ≤ Eps * (1 / (ℓ : ℝ)) := by
      have e : 1 / ((ℓ : ℝ) - 1) = 1 / (ℓ : ℝ) * (1 + 1 / ((ℓ : ℝ) - 1)) := by field_simp; ring
      rw [e, mul_comm Eps, hEps]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact add_le_add le_rfl (one_div_le_one_div_of_le hβ1 (sub_le_sub_right hℓx.le 1))
    have hw := hW ℓ hℓ
    have hpos1 : 0 ≤ 1 / ((ℓ : ℝ) - 1) := one_div_nonneg.mpr hℓ1.le
    by_cases hc : x ^ e₀ < ℓ
    · rw [if_pos hc]
      have hnle : ¬ (ℓ : ℝ) ≤ x ^ e₀ := not_le.mpr hc
      rw [if_neg hnle] at hw
      have h2 : 1 / ((ℓ : ℝ) - 1) * ((x + 1) * Cd + ζ * (C₁ * lam)) ≤
          Eps * (1 / (ℓ : ℝ)) * ((x + 1) * Cd + ζ * (C₁ * lam)) :=
        mul_le_mul_of_nonneg_right hinv (by positivity)
      have h3 : 0 ≤ ζ * (C₁ * lam) := by positivity
      have h4 : Eps * (1 / (ℓ : ℝ)) * (ζ * (C₁ * lam)) ≤ K₀ * Eps * (1 / (ℓ : ℝ)) := by
        rw [hK₀]
        have : 0 ≤ (x + 1) * (A + σ) := by positivity
        have h5 : 0 ≤ Eps * (1 / (ℓ : ℝ)) := by positivity
        nlinarith
      nlinarith
    · rw [if_neg hc]
      push Not at hc
      rw [if_pos hc] at hw
      have h2 : 1 / ((ℓ : ℝ) - 1) * ((x + 1) * (A + σ) + ζ * (C₁ * lam)) ≤
          Eps * (1 / (ℓ : ℝ)) * ((x + 1) * (A + σ) + ζ * (C₁ * lam)) :=
        mul_le_mul_of_nonneg_right hinv (by positivity)
      have : Eps * (1 / (ℓ : ℝ)) * ((x + 1) * (A + σ) + ζ * (C₁ * lam)) = K₀ * Eps * (1 / (ℓ : ℝ)) := by
        rw [hK₀]; ring
      linarith
  calc ∑ ℓ ∈ Ls, W ℓ ≤ ∑ ℓ ∈ Ls, (K₀ * Eps * (1 / (ℓ : ℝ)) +
        (if x ^ e₀ < ℓ then (x + 1) * Cd * Eps * (1 / (ℓ : ℝ)) else 0)) := Finset.sum_le_sum hper
    _ = K₀ * Eps * (∑ ℓ ∈ Ls, (1 : ℝ) / ℓ) +
        (x + 1) * Cd * Eps * (∑ ℓ ∈ Ls.filter (fun ℓ : ℕ => x ^ e₀ < ℓ), (1 : ℝ) / ℓ) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_filter, Finset.mul_sum]
    _ = _ := by ring

end ABCarmichael

open ABCarmichael

theorem _root_.P2MRelease.sol_ABCarmichael_p186cu_sumell (Ls : Finset ℕ) (x β e₀ A σ Cd C₁ ζ lam : ℝ) (W : ℕ → ℝ)
    (hLs : ∀ ℓ ∈ Ls, ℓ.Prime ∧ x ^ β < ℓ) (hβ1 : 0 < x ^ β - 1)
    (hAσ : 0 ≤ A + σ) (hCd : 0 ≤ Cd) (hζ : 0 ≤ ζ) (hC₁ : 0 ≤ C₁) (hlam : 0 ≤ lam) (hx : 0 ≤ x)
    (hW : ∀ ℓ ∈ Ls, W ℓ ≤ 1 / ((ℓ : ℝ) - 1) *
      ((x + 1) * (if (ℓ : ℝ) ≤ x ^ e₀ then A + σ else Cd) + ζ * (C₁ * lam))) :
    ∑ ℓ ∈ Ls, W ℓ ≤ (1 + 1 / (x ^ β - 1)) *
      (((x + 1) * (A + σ) + ζ * (C₁ * lam)) * (∑ ℓ ∈ Ls, (1 : ℝ) / ℓ) +
        (x + 1) * Cd * (∑ ℓ ∈ Ls.filter (fun ℓ : ℕ => x ^ e₀ < ℓ), (1 : ℝ) / ℓ)) :=
  p186cu_sumell_aux Ls x β e₀ A σ Cd C₁ ζ lam W hLs hβ1 hAσ hCd hζ hC₁ hlam hx hW
