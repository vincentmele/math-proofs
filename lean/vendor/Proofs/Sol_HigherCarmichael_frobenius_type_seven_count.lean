/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `HigherCarmichael.frobenius_type_seven_count`, Prove2Me theorem 60c270f1-c8f2-5b77-998a-3928dd522412
  https://prove2.me/theorems/60c270f1-c8f2-5b77-998a-3928dd522412
Submission 461271c9-c6f7-4f8d-b685-f5a93d919789 by vincentmele,
  submitted 2026-12-24 17:35 UTC, accepted 2026-12-24 17:36 UTC.
Statement by vincentmele, published 2026-12-24 16:26 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-24 17:36 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_HigherCarmichael_frobenius_type_seven_count`;
  8 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ABCarmichael
import Definitions.Def_HigherCarmichael
import Theorems.Thm_HigherCarmichael_compatible_subfamily_quartic
import Theorems.Thm_HigherCarmichael_frobenius_type_properties
import Theorems.Thm_HigherCarmichael_counterexample_of_cubic_class
import Theorems.Thm_HigherCarmichael_p210n_root_count
open Real Filter
open scoped Topology

namespace HigherCarmichael

private theorem p210n_cubic_cop (p : ℕ) (hp : 1 ≤ p) : Nat.Coprime p (p ^ 3 - 1) := by
  have h : p ^ 3 - 1 + 1 = p ^ 3 := Nat.sub_add_cancel (Nat.one_le_pow _ _ hp)
  have h3 : Nat.Coprime (p ^ 3 - 1) p := by
    have : Nat.Coprime (p ^ 3 - 1) (p ^ 3 - 1 + 1) := by simp
    rw [h] at this
    exact Nat.Coprime.coprime_dvd_right (dvd_pow_self p (by norm_num)) this
  exact h3.symm

private theorem p210n_cubic_mod (a b : ℕ) (hb : 1 ≤ b) (h : a ≡ b [MOD b ^ 3 - 1]) :
    b ^ 3 - 1 ∣ a ^ 3 - 1 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  have h1 : a ^ 3 ≡ b ^ 3 [MOD b ^ 3 - 1] := h.pow 3
  have h2 : b ^ 3 ≡ 1 [MOD b ^ 3 - 1] := by
    have : b ^ 3 - 1 ∣ b ^ 3 - 1 := dvd_rfl
    exact ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hb)).2 this).symm
  exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ ha)).1 (h1.trans h2).symm

private theorem p210n_quartic_cop (p : ℕ) (hp : 1 ≤ p) : Nat.Coprime p ((p + 1) * (p ^ 3 - 1)) := by
  have h1 : Nat.Coprime p (p + 1) := by simp
  exact Nat.Coprime.mul_right h1 (p210n_cubic_cop p hp)

private theorem p210n_quartic_mod (a b : ℕ) (hb : 1 ≤ b) (h : a ≡ b [MOD (b + 1) * (b ^ 3 - 1)]) :
    (b + 1) * (b ^ 3 - 1) ∣ (a + 1) * (a ^ 3 - 1) := by
  have h1 : a ≡ b [MOD b + 1] := Nat.ModEq.of_dvd (dvd_mul_right _ _) h
  have h2 : a ≡ b [MOD b ^ 3 - 1] := Nat.ModEq.of_dvd (dvd_mul_left _ _) h
  have h3 : b + 1 ∣ a + 1 := by
    have : a + 1 ≡ b + 1 [MOD b + 1] := h1.add_right 1
    exact (Nat.modEq_zero_iff_dvd.1 (this.trans (Nat.modEq_zero_iff_dvd.2 dvd_rfl)))
  exact mul_dvd_mul h3 (p210n_cubic_mod a b hb h2)

private theorem p210n_quartic_le (p : ℕ) : (p + 1) * (p ^ 3 - 1) ≤ 2 * p ^ 4 := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  have h1 : p ^ 3 ≤ p ^ 4 := Nat.pow_le_pow_right hp (by norm_num)
  have h2 : (p + 1) * (p ^ 3 - 1) ≤ (p + 1) * p ^ 3 := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have h3 : (p + 1) * p ^ 3 = p ^ 4 + p ^ 3 := by ring
  omega

private theorem p210n_quartic_ge (p : ℕ) (hp : 3 ≤ p) : 2 ≤ (p + 1) * (p ^ 3 - 1) := by
  have h : 27 ≤ p ^ 3 := by
    calc 27 = 3 ^ 3 := by norm_num
      _ ≤ p ^ 3 := Nat.pow_le_pow_left hp 3
  calc 2 ≤ p ^ 3 - 1 := by omega
    _ ≤ (p + 1) * (p ^ 3 - 1) := Nat.le_mul_of_pos_left _ (by omega)

private theorem p210n_frob_of_root (n : ℕ) (h : Squarefree n ∧ 1 < n ∧ ¬ n.Prime ∧
    ∀ q ∈ n.primeFactors, (q + 1) * (q ^ 3 - 1) ∣ n - q ∧ q % 7 = 2) : IsFrobeniusType n := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun q hq => ?_⟩
  have hle : q ≤ n := Nat.le_of_dvd (by have := h.2.1; omega) (Nat.dvd_of_mem_primeFactors hq)
  exact ((Nat.modEq_iff_dvd' hle).2 (h.2.2.2 q hq).1).symm

private theorem p210n_seven_dvd (p : ℕ) (hp : p % 504 = 443) : 7 ∣ (p + 1) * (p ^ 3 - 1) := by
  have h7 : p % 7 = 2 := by omega
  have h1 : p ^ 3 % 7 = 1 := by rw [Nat.pow_mod, h7]
  have hp1 : 1 ≤ p ^ 3 := Nat.one_le_pow _ _ (by omega)
  have h2 : p ^ 3 ≡ 1 [MOD 7] := by unfold Nat.ModEq; rw [h1]
  exact Dvd.dvd.mul_left ((Nat.modEq_iff_dvd' hp1).1 h2.symm) _

end HigherCarmichael

open HigherCarmichael

theorem _root_.P2MRelease.sol_HigherCarmichael_frobenius_type_seven_count (hGRH : ABCarmichael.GRHStatement) (σ β : ℝ) (hσ : 0 < σ) (hβ : 0 ≤ β)
    (h1 : σ < 1 / 2 - β) (h2 : σ < 1 - 3 * β)
    (hS : SupplyQuartic504 σ β) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, T ^ (1 - σ - 3 * β - ε) ≤
      ({n : ℕ | IsFrobeniusType n ∧ ShuniaWilliams.IsCarmichaelOfOrder 3 n ∧
          ¬ IsRigidCarmichael 3 n ∧ ShuniaWilliams.IsWilliamsNumber n ∧
          (∀ p ∈ n.primeFactors, p % 7 = 2) ∧ n % 7 = 2 ∧ IsAgrawalCounterexample 7 n ∧
          (n : ℝ) ≤ T}.ncard : ℝ) := by
  have hmain := p210n_root_count hGRH (fun p => (p + 1) * (p ^ 3 - 1)) (fun p => p % 504 = 443) 7 2
    (fun p hp => p210n_quartic_ge p hp) p210n_quartic_le p210n_quartic_cop
    (fun a b hb h => p210n_quartic_mod a b hb h)
    (fun p hp => ⟨p210n_seven_dvd p hp, by omega⟩)
    (fun ε hε => by
      obtain ⟨X₀, hX₀⟩ := compatible_subfamily_quartic ε hε
      exact ⟨X₀, fun x hx P₀ hP₀ => hX₀ x hx P₀ (fun p hp =>
        ⟨(hP₀ p hp).1, (hP₀ p hp).2.1, by have := (hP₀ p hp).2.2; omega⟩)⟩)
    σ β hσ hβ h1 h2 hS ε hε
  filter_upwards [hmain] with T hT
  refine le_trans hT ?_
  have hfin : {n : ℕ | IsFrobeniusType n ∧ ShuniaWilliams.IsCarmichaelOfOrder 3 n ∧
      ¬ IsRigidCarmichael 3 n ∧ ShuniaWilliams.IsWilliamsNumber n ∧
      (∀ p ∈ n.primeFactors, p % 7 = 2) ∧ n % 7 = 2 ∧ IsAgrawalCounterexample 7 n ∧
      (n : ℝ) ≤ T}.Finite :=
    (Set.finite_Iic ⌊T⌋₊).subset (fun n hn => Nat.le_floor hn.2.2.2.2.2.2.2)
  refine Nat.cast_le.2 (Set.ncard_le_ncard ?_ hfin)
  rintro n ⟨⟨hsq, h1n, hnp, hq⟩, hle⟩
  have hF := p210n_frob_of_root n ⟨hsq, h1n, hnp, hq⟩
  obtain ⟨hc, hr, hw⟩ := frobenius_type_properties n hF
  obtain ⟨hn1, hn2⟩ := counterexample_of_cubic_class n 7 2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hsq h1n hnp
    (fun p hp => ⟨(hq p hp).2, (Dvd.intro_left _ rfl : p ^ 3 - 1 ∣ (p + 1) * (p ^ 3 - 1)).trans (hq p hp).1⟩)
  exact ⟨hF, hc, hr, hw, fun p hp => (hq p hp).2, hn1, hn2, hle⟩
