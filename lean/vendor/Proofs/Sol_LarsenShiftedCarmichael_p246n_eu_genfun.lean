/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246n_eu_genfun`, Prove2Me theorem 3b15dd37-24d5-55aa-bb38-15c89e48242a
  https://prove2.me/theorems/3b15dd37-24d5-55aa-bb38-15c89e48242a
Submission a0799a56-b5ea-4975-8390-850e61c2ed9d by vincentmele,
  submitted 2026-12-30 05:25 UTC, accepted 2026-12-30 05:27 UTC.
Statement by vincentmele, published 2026-12-30 05:24 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 05:27 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246n_eu_genfun`;
  3 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

/-! The generating function of `#{e ∈ ℕ^g : Σ e_i d_i = k}` is `∏_i (1 − T^{d_i})⁻¹`. -/

namespace LarsenShiftedCarmichael.P246nEU

open PowerSeries Finset

/-- The series `Σ_n T^{n d}`. -/
private noncomputable def eu_geo (d : ℕ) : PowerSeries ℝ := PowerSeries.mk fun n => if d ∣ n then 1 else 0

private lemma eu_geo_mul (d : ℕ) (hd : 1 ≤ d) : eu_geo d * (1 - X ^ d) = 1 := by
  ext n
  rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow', eu_geo, coeff_mk, coeff_one]
  by_cases hdn : d ≤ n
  · rw [if_pos hdn, coeff_mk, if_neg (show n ≠ 0 by omega)]
    have key : d ∣ n ↔ d ∣ n - d := by
      constructor
      · intro h
        exact Nat.dvd_sub h (dvd_refl d)
      · intro h
        have := Nat.dvd_add h (dvd_refl d)
        rwa [Nat.sub_add_cancel hdn] at this
    by_cases h : d ∣ n
    · rw [if_pos h, if_pos (key.mp h)]
      simp
    · rw [if_neg h, if_neg (fun h' => h (key.mpr h'))]
      simp
  · rw [if_neg hdn]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [if_neg (fun h => hdn (Nat.le_of_dvd hn h)), if_neg (show n ≠ 0 by omega)]
      simp

private lemma eu_card_eq (g : ℕ) (d : Fin g → ℕ) (hd : ∀ i, 1 ≤ d i) (k : ℕ) :
    (Nat.card {e : Fin g → ℕ // ∑ i, e i * d i = k} : ℝ) = coeff k (∏ i, eu_geo (d i)) := by
  classical
  rw [coeff_prod]
  simp only [eu_geo, coeff_mk]
  have h1 : (∑ l ∈ finsuppAntidiag (univ : Finset (Fin g)) k, ∏ i, (if d i ∣ l i then (1 : ℝ) else 0)) =
      (((finsuppAntidiag (univ : Finset (Fin g)) k).filter (fun l => ∀ i, d i ∣ l i)).card : ℝ) := by
    rw [Finset.card_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro l _
    by_cases h : ∀ i, d i ∣ l i
    · rw [if_pos h]
      exact Finset.prod_eq_one (fun i _ => if_pos (h i))
    · rw [if_neg h]
      push_neg at h
      obtain ⟨i, hi⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  rw [h1]
  congr 1
  rw [← Nat.card_eq_finsetCard]
  apply Nat.card_congr
  exact {
    toFun := fun e => ⟨Finsupp.equivFunOnFinite.symm (fun i => e.1 i * d i), by
      rw [Finset.mem_filter, mem_finsuppAntidiag]
      refine ⟨⟨?_, Finset.subset_univ _⟩, fun i => ?_⟩
      · simpa using e.2
      · simp⟩
    invFun := fun l => ⟨fun i => l.1 i / d i, by
      have hl := l.2
      rw [Finset.mem_filter, mem_finsuppAntidiag] at hl
      obtain ⟨⟨hsum, -⟩, hdvd⟩ := hl
      calc ∑ i, l.1 i / d i * d i = ∑ i, l.1 i :=
            Finset.sum_congr rfl fun i _ => Nat.div_mul_cancel (hdvd i)
        _ = k := hsum⟩
    left_inv := fun e => by
      apply Subtype.ext
      funext i
      simp [Nat.mul_div_cancel _ (hd i)]
    right_inv := fun l => by
      apply Subtype.ext
      ext i
      have hl := l.2
      rw [Finset.mem_filter] at hl
      simp [Nat.div_mul_cancel (hl.2 i)] }

end LarsenShiftedCarmichael.P246nEU

open LarsenShiftedCarmichael.P246nEU in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246n_eu_genfun (g : ℕ) (d : Fin g → ℕ) (hd : ∀ i, 1 ≤ d i) :
    PowerSeries.mk (fun k => (Nat.card {e : Fin g → ℕ // ∑ i, e i * d i = k} : ℝ)) *
      ∏ i, (1 - PowerSeries.X ^ d i) = 1 := by
  have h1 : PowerSeries.mk (fun k => (Nat.card {e : Fin g → ℕ // ∑ i, e i * d i = k} : ℝ)) =
      ∏ i, eu_geo (d i) := by
    ext k
    rw [PowerSeries.coeff_mk, eu_card_eq g d hd k]
  rw [h1, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ => eu_geo_mul (d i) (hd i)
