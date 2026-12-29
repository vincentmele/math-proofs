/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `HigherCarmichael.p210n_root_count`, Prove2Me theorem ed7a1fd6-9690-505c-b6f9-cf8fce12a380
  https://prove2.me/theorems/ed7a1fd6-9690-505c-b6f9-cf8fce12a380
Submission 15e23a34-0216-4be3-b106-e678c22cc57e by vincentmele,
  submitted 2026-12-24 17:34 UTC, accepted 2026-12-24 17:35 UTC.
Statement by vincentmele, published 2026-12-24 17:23 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-24 17:35 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_HigherCarmichael_p210n_root_count`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ABCarmichael
import Definitions.Def_HigherCarmichael
import Theorems.Thm_HigherCarmichael_p210n_interp
import Theorems.Thm_HigherCarmichael_p210n_root_single
open Real Filter
open scoped Topology

namespace HigherCarmichael

end HigherCarmichael

open HigherCarmichael

theorem _root_.P2MRelease.sol_HigherCarmichael_p210n_root_count (hGRH : ABCarmichael.GRHStatement)
    (f : ℕ → ℕ) (C : ℕ → Prop) (r c : ℕ)
    (hf0 : ∀ p, 3 ≤ p → 2 ≤ f p) (hfle : ∀ p, f p ≤ 2 * p ^ 4)
    (hfcop : ∀ p, 1 ≤ p → Nat.Coprime p (f p))
    (hfmod : ∀ a b, 1 ≤ b → a ≡ b [MOD f b] → f b ∣ f a)
    (hrc : ∀ p, C p → r ∣ f p ∧ p % r = c)
    (hcompat : ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x → ∀ P₀ : Finset ℕ,
      (∀ p ∈ P₀, p.Prime ∧ (p : ℝ) ≤ x ∧ C p) → ∃ P₁ : Finset ℕ, P₁ ⊆ P₀ ∧
        x ^ (-ε) * (P₀.card : ℝ) ≤ (P₁.card : ℝ) ∧ ∃ g : ℕ, ∀ p ∈ P₁, g ≡ p [MOD f p])
    (σ β : ℝ) (hσ : 0 < σ) (hβ : 0 ≤ β) (h1 : σ < 1 / 2 - β) (h2 : σ < 1 - 3 * β)
    (hS : SmoothSupply C f σ β) (ε₀ : ℝ) (hε₀ : 0 < ε₀) :
    ∀ᶠ T : ℝ in atTop, T ^ (1 - σ - 3 * β - ε₀) ≤
      ({n : ℕ | (Squarefree n ∧ 1 < n ∧ ¬ n.Prime ∧
          ∀ q ∈ n.primeFactors, f q ∣ n - q ∧ q % r = c) ∧ (n : ℝ) ≤ T}.ncard : ℝ) := by
  set X : ℝ := 1 - σ - 3 * β with hX
  have hX0 : 0 < X := by rw [hX]; linarith
  set ε : ℝ := min (ε₀ / 32) (min ((1 / 2 - β - σ) / 4) (min (X / 16) (1 / 2))) with hε
  have hε0 : 0 < ε := lt_min (by linarith) (lt_min (by linarith) (lt_min (by linarith) (by norm_num)))
  have hεa : ε ≤ ε₀ / 32 := min_le_left _ _
  have hεb : ε ≤ (1 / 2 - β - σ) / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hεc : ε ≤ X / 16 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hεd : ε ≤ 1 / 2 :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hsingle := p210n_root_single hGRH f C r c hf0 hfle hfcop hfmod hrc hcompat σ β ε hσ hβ hε0
    hεd (by linarith) (by rw [hX] at hεc; linarith) hS
  set κ : ℝ := 1 - σ - 3 * (β + 3 * ε) - 5 * ε with hκ
  have hκ0 : 0 < κ := by rw [hκ]; rw [hX] at hεc; linarith
  have hκX : κ = X - 14 * ε := by rw [hκ, hX]; ring
  have hint := p210n_interp (fun n => Squarefree n ∧ 1 < n ∧ ¬ n.Prime ∧
      ∀ q ∈ n.primeFactors, f q ∣ n - q ∧ q % r = c)
    (σ + 2 * (β + 3 * ε) + 2 * ε) κ (1 + 2 * ε) (by positivity) hκ0 (by positivity)
    (hsingle.mono (fun x ⟨m, hm1, hm2, F, hF, hFc⟩ =>
      ⟨m, hm1, hm2, F, fun n hn => ⟨⟨(hF n hn).1, (hF n hn).2.1, (hF n hn).2.2.1,
        (hF n hn).2.2.2.1⟩, (hF n hn).2.2.2.2⟩, hFc⟩)) (ε₀ / 2) (by linarith)
  filter_upwards [hint, eventually_ge_atTop (1 : ℝ)] with T hT hT1
  refine le_trans ?_ hT
  apply Real.rpow_le_rpow_of_exponent_le hT1
  have he : 0 < 1 + 2 * ε := by positivity
  have h3 : X - ε₀ ≤ κ / (1 + 2 * ε) - ε₀ / 2 := by
    have : κ / (1 + 2 * ε) ≥ κ - 2 * ε := by
      rw [ge_iff_le, le_div_iff₀ he]
      nlinarith [mul_pos hε0 hκ0]
    linarith
  linarith
