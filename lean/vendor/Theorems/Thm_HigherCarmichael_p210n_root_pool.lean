/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `HigherCarmichael.p210n_root_pool`, Prove2Me theorem 69f80bf4-7fd3-5a8a-bca9-f0b3d69bdca5
  https://prove2.me/theorems/69f80bf4-7fd3-5a8a-bca9-f0b3d69bdca5
Statement by vincentmele, published 2026-12-24 17:23 UTC.
Proof used: accepted submission af09f563-94f0-4c6e-af30-a626fc982754 by vincentmele,
  submitted 2026-12-24 17:29 UTC, accepted 2026-12-24 17:30 UTC;
  its module is `vendor/Proofs/Sol_HigherCarmichael_p210n_root_pool.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-24 17:23 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_HigherCarmichael_p210n_root_pool`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ABCarmichael
import Definitions.Def_HigherCarmichael
import P2MRelease.Close
import Proofs.Sol_HigherCarmichael_p210n_root_pool
open Real Filter
open scoped Topology

namespace HigherCarmichael

theorem p210n_root_pool (hGRH : ABCarmichael.GRHStatement) (f : ℕ → ℕ) (C : ℕ → Prop) (r c : ℕ)
    (hf0 : ∀ p, 3 ≤ p → 2 ≤ f p) (hfle : ∀ p, f p ≤ 2 * p ^ 4)
    (hfcop : ∀ p, 1 ≤ p → Nat.Coprime p (f p))
    (hfmod : ∀ a b, 1 ≤ b → a ≡ b [MOD f b] → f b ∣ f a)
    (hrc : ∀ p, C p → r ∣ f p ∧ p % r = c)
    (hcompat : ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x → ∀ P₀ : Finset ℕ,
      (∀ p ∈ P₀, p.Prime ∧ (p : ℝ) ≤ x ∧ C p) → ∃ P₁ : Finset ℕ, P₁ ⊆ P₀ ∧
        x ^ (-ε) * (P₀.card : ℝ) ≤ (P₁.card : ℝ) ∧ ∃ g : ℕ, ∀ p ∈ P₁, g ≡ p [MOD f p])
    (σ β ε : ℝ) (hσ : 0 < σ) (hβ : 0 ≤ β) (hε : 0 < ε)
    (h1 : σ + β + 3 * ε < 1 / 2) (hS : SmoothSupply C f σ β) :
    ∃ K : ℝ, ∀ᶠ x : ℝ in atTop, ∃ (P : Finset ℕ) (p₀ : ℕ), p₀.Prime ∧ x < p₀ ∧
      Real.log p₀ ≤ K * x ^ σ ∧ 2 ≤ f p₀ ∧ Real.log (f p₀) ≤ K * x ^ σ ∧
      x ^ (1 - (β + 3 * ε)) ≤ (P.card : ℝ) ∧ p₀ % r = c ∧
      ∀ p ∈ P, p.Prime ∧ x / 2 < (p : ℝ) ∧ (p : ℝ) ≤ x ∧ Nat.Coprime p (f p₀) ∧
        f p ∣ f p₀ ∧ p₀ ≡ p [MOD f p] ∧ p % r = c := by
  p2m_close @P2MRelease.sol_HigherCarmichael_p210n_root_pool

end HigherCarmichael
