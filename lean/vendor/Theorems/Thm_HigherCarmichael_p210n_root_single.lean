/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `HigherCarmichael.p210n_root_single`, Prove2Me theorem c8a6b7f5-9ae5-54aa-a33f-be7c450fea3f
  https://prove2.me/theorems/c8a6b7f5-9ae5-54aa-a33f-be7c450fea3f
Statement by vincentmele, published 2026-12-24 17:23 UTC.
Proof used: accepted submission c3a239ed-4218-469f-8c5e-18bfc3771ea4 by vincentmele,
  submitted 2026-12-24 17:33 UTC, accepted 2026-12-24 17:34 UTC;
  its module is `vendor/Proofs/Sol_HigherCarmichael_p210n_root_single.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-24 17:23 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_HigherCarmichael_p210n_root_single`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ABCarmichael
import Definitions.Def_HigherCarmichael
import P2MRelease.Close
import Proofs.Sol_HigherCarmichael_p210n_root_single
open Real Filter
open scoped Topology

namespace HigherCarmichael

theorem p210n_root_single (hGRH : ABCarmichael.GRHStatement)
    (f : ℕ → ℕ) (C : ℕ → Prop) (r c : ℕ)
    (hf0 : ∀ p, 3 ≤ p → 2 ≤ f p) (hfle : ∀ p, f p ≤ 2 * p ^ 4)
    (hfcop : ∀ p, 1 ≤ p → Nat.Coprime p (f p))
    (hfmod : ∀ a b, 1 ≤ b → a ≡ b [MOD f b] → f b ∣ f a)
    (hrc : ∀ p, C p → r ∣ f p ∧ p % r = c)
    (hcompat : ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x → ∀ P₀ : Finset ℕ,
      (∀ p ∈ P₀, p.Prime ∧ (p : ℝ) ≤ x ∧ C p) → ∃ P₁ : Finset ℕ, P₁ ⊆ P₀ ∧
        x ^ (-ε) * (P₀.card : ℝ) ≤ (P₁.card : ℝ) ∧ ∃ g : ℕ, ∀ p ∈ P₁, g ≡ p [MOD f p])
    (σ β ε : ℝ) (hσ : 0 < σ) (hβ : 0 ≤ β) (hε : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (h1 : σ + β + 3 * ε < 1 / 2) (h2 : σ + 3 * β + 12 * ε < 1)
    (hS : SmoothSupply C f σ β) :
    ∀ᶠ x : ℝ in atTop, ∃ m : ℕ, x ^ (σ + 2 * (β + 3 * ε) + 2 * ε) ≤ (m : ℝ) ∧
      (m : ℝ) ≤ x ^ (σ + 2 * (β + 3 * ε) + 2 * ε) + 1 ∧
      ∃ F : Finset ℕ, (∀ n ∈ F, Squarefree n ∧ 1 < n ∧ ¬ n.Prime ∧
          (∀ q ∈ n.primeFactors, f q ∣ n - q ∧ q % r = c) ∧ (n : ℝ) ≤ x ^ ((1 + 2 * ε) * m)) ∧
        x ^ ((1 - σ - 3 * (β + 3 * ε) - 5 * ε) * m) ≤ (F.card : ℝ) := by
  p2m_close @P2MRelease.sol_HigherCarmichael_p210n_root_single

end HigherCarmichael
