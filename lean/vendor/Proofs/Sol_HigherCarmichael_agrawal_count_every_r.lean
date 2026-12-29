/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `HigherCarmichael.agrawal_count_every_r`, Prove2Me theorem 4ef4f6ef-46f6-5e58-9286-2e741f29a89b
  https://prove2.me/theorems/4ef4f6ef-46f6-5e58-9286-2e741f29a89b
Submission e778d638-7f4c-43fa-9f90-1699cf3eed39 by vincentmele,
  submitted 2026-12-24 17:35 UTC, accepted 2026-12-24 17:36 UTC.
Statement by vincentmele, published 2026-12-24 16:25 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-24 17:36 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_HigherCarmichael_agrawal_count_every_r`;
  3 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ABCarmichael
import Definitions.Def_HigherCarmichael
import Theorems.Thm_HigherCarmichael_compatible_subfamily_cubic
import Theorems.Thm_HigherCarmichael_counterexample_of_cubic_class
import Theorems.Thm_HigherCarmichael_p210n_root_count
open Real Filter
open scoped Topology

namespace HigherCarmichael

private theorem p210n_cubic_cop (p : ℕ) (hp : 1 ≤ p) : Nat.Coprime p (p ^ 3 - 1) := by
  have h : p ^ 3 - 1 + 1 = p ^ 3 := Nat.sub_add_cancel (Nat.one_le_pow _ _ hp)
  have h2 : Nat.Coprime p (p ^ 3 - 1 + 1) ↔ _ := Iff.rfl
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

private theorem p210n_cubic_rc (r c : ℕ) (hr : r.Prime) (hc3 : c ^ 3 % r = 1) (p : ℕ)
    (hp : p % 12 = 11 ∧ p % r = c) : r ∣ p ^ 3 - 1 ∧ p % r = c := by
  refine ⟨?_, hp.2⟩
  have h1 : p ^ 3 ≡ 1 [MOD r] := by
    have : p ^ 3 % r = 1 := by rw [Nat.pow_mod, hp.2]; exact hc3
    have h1r : 1 % r = 1 := Nat.mod_eq_of_lt hr.one_lt
    unfold Nat.ModEq; rw [this, h1r]
  have hp1 : 1 ≤ p ^ 3 := by
    rcases Nat.eq_zero_or_pos p with rfl | h
    · simp at hp
    · exact Nat.one_le_pow _ _ h
  exact (Nat.modEq_iff_dvd' hp1).1 h1.symm

end HigherCarmichael

open HigherCarmichael

theorem _root_.P2MRelease.sol_HigherCarmichael_agrawal_count_every_r (r c : ℕ) (hr : r.Prime) (hcr : c < r) (hc3 : c ^ 3 % r = 1)
    (hc1 : c ≠ 1) (hGRH : ABCarmichael.GRHStatement) (σ β : ℝ) (hσ : 0 < σ) (hβ : 0 ≤ β)
    (h1 : σ < 1 / 2 - β) (h2 : σ < 1 - 3 * β)
    (hS : SupplyCubicClass r c σ β) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, T ^ (1 - σ - 3 * β - ε) ≤
      ({n : ℕ | Squarefree n ∧ (∀ p ∈ n.primeFactors, p % r = c) ∧ n % r = c ∧
          IsAgrawalCounterexample r n ∧ (n : ℝ) ≤ T}.ncard : ℝ) := by
  have hmain := p210n_root_count hGRH (fun p => p ^ 3 - 1) (fun p => p % 12 = 11 ∧ p % r = c) r c
    (fun p hp => by
      have : 27 ≤ p ^ 3 := by calc 27 = 3 ^ 3 := by norm_num
                                _ ≤ p ^ 3 := Nat.pow_le_pow_left hp 3
      show 2 ≤ p ^ 3 - 1
      omega)
    (fun p => by
      show p ^ 3 - 1 ≤ 2 * p ^ 4
      rcases Nat.eq_zero_or_pos p with rfl | hp
      · simp
      · have : p ^ 3 ≤ p ^ 4 := Nat.pow_le_pow_right hp (by norm_num)
        omega)
    p210n_cubic_cop (fun a b hb h => p210n_cubic_mod a b hb h)
    (fun p hp => p210n_cubic_rc r c hr hc3 p hp)
    (fun ε hε => by
      obtain ⟨X₀, hX₀⟩ := compatible_subfamily_cubic r c hr hcr hc3 hc1 ε hε
      exact ⟨X₀, hX₀⟩)
    σ β hσ hβ h1 h2 hS ε hε
  filter_upwards [hmain] with T hT
  refine le_trans hT ?_
  have hfin : {n : ℕ | Squarefree n ∧ (∀ p ∈ n.primeFactors, p % r = c) ∧ n % r = c ∧
      IsAgrawalCounterexample r n ∧ (n : ℝ) ≤ T}.Finite :=
    (Set.finite_Iic ⌊T⌋₊).subset (fun n hn => Nat.le_floor hn.2.2.2.2)
  refine Nat.cast_le.2 (Set.ncard_le_ncard ?_ hfin)
  rintro n ⟨⟨hsq, h1n, hnp, hq⟩, hle⟩
  obtain ⟨hn1, hn2⟩ := counterexample_of_cubic_class n r c hr hcr hc3 hc1 hsq h1n hnp
    (fun p hp => ⟨(hq p hp).2, (hq p hp).1⟩)
  exact ⟨hsq, fun p hp => (hq p hp).2, hn1, hn2, hle⟩
