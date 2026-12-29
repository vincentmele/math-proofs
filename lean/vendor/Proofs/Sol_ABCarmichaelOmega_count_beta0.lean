/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichaelOmega.count_beta0`, Prove2Me theorem 857e512f-4186-5672-b985-435c9bdbf451
  https://prove2.me/theorems/857e512f-4186-5672-b985-435c9bdbf451
Submission 8d972ae7-9abe-4f26-9372-0a279748339d by vincentmele,
  submitted 2026-12-25 01:12 UTC, accepted 2026-12-25 01:13 UTC.
Statement by vincentmele, published 2026-12-25 00:28 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-25 01:13 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichaelOmega_count_beta0`;
  3 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Theorems.Thm_ABCarmichaelOmega_count_of_supply
import Theorems.Thm_ABCarmichael_supply_corollary
open ABCarmichael

namespace ABCarmichaelOmega

private lemma p212f_beta0_pos : 0 < beta0 := by unfold beta0; positivity

private lemma p212f_beta0_lt : beta0 < 1 / 2 := by
  unfold beta0
  have : Real.exp (-(1 / 5 : ℝ)) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by norm_num)
  linarith

private theorem p212f_count_beta0_main :
    GRHStatement → ∀ a b : ℤ, a ≠ 0 → b ≠ 0 → (Even a ∨ Odd b) →
      (∀ α : ℝ, beta0 < α → α < 1 / 2 → ∀ ε : ℝ, 0 < ε →
        ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R →
          (R : ℝ) ^ ((1 / α - 1 - ε) * R) ≤ countExact a b ((R : ℝ) ^ ((R : ℝ) / α)) R) ∧
      (∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R →
        ∃ n : ℕ, IsABCarmichael a b n ∧ Nat.Coprime n (2 * a * b).natAbs ∧ n.primeFactors.card = R) := by
  intro hGRH a b ha hb hab
  have hb0 := p212f_beta0_pos
  have hb1 := p212f_beta0_lt
  have hSup : ∀ α : ℝ, beta0 < α → α < 1 / 2 → Supply 1 a b.natAbs α := fun α h0 h1 =>
    (supply_corollary α h0 (by linarith)).1 a b.natAbs ha (Int.natAbs_pos.mpr hb) (by
      rcases hab with h | h
      · exact Or.inl h
      · exact Or.inr (Int.natAbs_odd.mpr h))
  have h1 : ∀ α : ℝ, beta0 < α → α < 1 / 2 → ∀ ε : ℝ, 0 < ε →
        ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R →
          (R : ℝ) ^ ((1 / α - 1 - ε) * R) ≤ countExact a b ((R : ℝ) ^ ((R : ℝ) / α)) R :=
    fun α h0 h1 ε hε => count_of_supply hGRH a b ha hb α (by linarith) h1 (hSup α h0 h1) ε hε
  refine ⟨h1, ?_⟩
  set α : ℝ := (beta0 + 1 / 2) / 2 with hα
  have hα0 : beta0 < α := by rw [hα]; linarith
  have hα1 : α < 1 / 2 := by rw [hα]; linarith
  obtain ⟨R₀, hR₀⟩ := h1 α hα0 hα1 1 one_pos
  refine ⟨max R₀ 1, fun R hR => ?_⟩
  have hR1 : 1 ≤ R := le_trans (le_max_right _ _) hR
  have h := hR₀ R (le_trans (le_max_left _ _) hR)
  have hpos : (0 : ℝ) < (R : ℝ) ^ ((1 / α - 1 - 1) * R) :=
    Real.rpow_pos_of_pos (by exact_mod_cast hR1) _
  have hne : ({n : ℕ | IsABCarmichael a b n ∧ Nat.Coprime n (2 * a * b).natAbs ∧
      n.primeFactors.card = R ∧ (n : ℝ) ≤ (R : ℝ) ^ ((R : ℝ) / α)}.ncard) ≠ 0 := by
    intro h0
    unfold countExact at h
    rw [h0, Nat.cast_zero] at h
    exact absurd h (not_le.mpr hpos)
  obtain ⟨n, hn1, hn2, hn3, _⟩ := Set.nonempty_of_ncard_ne_zero hne
  exact ⟨n, hn1, hn2, hn3⟩

end ABCarmichaelOmega

theorem _root_.P2MRelease.sol_ABCarmichaelOmega_count_beta0 :
    ABCarmichael.GRHStatement → ∀ a b : ℤ, a ≠ 0 → b ≠ 0 → (Even a ∨ Odd b) →
      (∀ α : ℝ, ABCarmichael.beta0 < α → α < 1 / 2 → ∀ ε : ℝ, 0 < ε →
        ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R →
          (R : ℝ) ^ ((1 / α - 1 - ε) * R) ≤
            ABCarmichaelOmega.countExact a b ((R : ℝ) ^ ((R : ℝ) / α)) R) ∧
      (∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R →
        ∃ n : ℕ, ABCarmichael.IsABCarmichael a b n ∧ Nat.Coprime n (2 * a * b).natAbs ∧
          n.primeFactors.card = R) :=
  ABCarmichaelOmega.p212f_count_beta0_main
