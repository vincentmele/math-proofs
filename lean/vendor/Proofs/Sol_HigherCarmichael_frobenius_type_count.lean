/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `HigherCarmichael.frobenius_type_count`, Prove2Me theorem dff55529-cb15-5b19-8241-ddbb194f5622
  https://prove2.me/theorems/dff55529-cb15-5b19-8241-ddbb194f5622
Submission 0770393a-08db-4c1b-b199-509001e85ea6 by vincentmele,
  submitted 2026-12-24 17:35 UTC, accepted 2026-12-24 17:36 UTC.
Statement by vincentmele, published 2026-12-24 16:26 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-24 17:36 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_HigherCarmichael_frobenius_type_count`;
  7 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ABCarmichael
import Definitions.Def_HigherCarmichael
import Theorems.Thm_HigherCarmichael_compatible_subfamily_quartic
import Theorems.Thm_HigherCarmichael_frobenius_type_properties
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
    ∀ q ∈ n.primeFactors, (q + 1) * (q ^ 3 - 1) ∣ n - q ∧ q % 1 = 0) : IsFrobeniusType n := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun q hq => ?_⟩
  have hle : q ≤ n := Nat.le_of_dvd (by have := h.2.1; omega) (Nat.dvd_of_mem_primeFactors hq)
  exact ((Nat.modEq_iff_dvd' hle).2 (h.2.2.2 q hq).1).symm

end HigherCarmichael

open HigherCarmichael

theorem _root_.P2MRelease.sol_HigherCarmichael_frobenius_type_count (hGRH : ABCarmichael.GRHStatement) (σ β : ℝ) (hσ : 0 < σ) (hβ : 0 ≤ β)
    (h1 : σ < 1 / 2 - β) (h2 : σ < 1 - 3 * β)
    (hS : SupplyQuartic72 σ β) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, T ^ (1 - σ - 3 * β - ε) ≤
      ({n : ℕ | IsFrobeniusType n ∧ ShuniaWilliams.IsCarmichaelOfOrder 3 n ∧
          ¬ IsRigidCarmichael 3 n ∧ ShuniaWilliams.IsWilliamsNumber n ∧ (n : ℝ) ≤ T}.ncard : ℝ) := by
  have hmain := p210n_root_count hGRH (fun p => (p + 1) * (p ^ 3 - 1)) (fun p => p % 72 = 11) 1 0
    (fun p hp => p210n_quartic_ge p hp) p210n_quartic_le p210n_quartic_cop
    (fun a b hb h => p210n_quartic_mod a b hb h)
    (fun p _ => ⟨one_dvd _, Nat.mod_one p⟩)
    (fun ε hε => by
      obtain ⟨X₀, hX₀⟩ := compatible_subfamily_quartic ε hε
      exact ⟨X₀, hX₀⟩)
    σ β hσ hβ h1 h2 hS ε hε
  filter_upwards [hmain] with T hT
  refine le_trans hT ?_
  have hfin : {n : ℕ | IsFrobeniusType n ∧ ShuniaWilliams.IsCarmichaelOfOrder 3 n ∧
      ¬ IsRigidCarmichael 3 n ∧ ShuniaWilliams.IsWilliamsNumber n ∧ (n : ℝ) ≤ T}.Finite :=
    (Set.finite_Iic ⌊T⌋₊).subset (fun n hn => Nat.le_floor hn.2.2.2.2)
  refine Nat.cast_le.2 (Set.ncard_le_ncard ?_ hfin)
  rintro n ⟨hn, hle⟩
  have hF := p210n_frob_of_root n hn
  obtain ⟨hc, hr, hw⟩ := frobenius_type_properties n hF
  exact ⟨hF, hc, hr, hw, hle⟩
