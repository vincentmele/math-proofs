/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `HigherCarmichael.p210n_root_count`, Prove2Me theorem ed7a1fd6-9690-505c-b6f9-cf8fce12a380
  https://prove2.me/theorems/ed7a1fd6-9690-505c-b6f9-cf8fce12a380
Statement by vincentmele, published 2026-12-24 17:23 UTC.
Proof used: accepted submission 15e23a34-0216-4be3-b106-e678c22cc57e by vincentmele,
  submitted 2026-12-24 17:34 UTC, accepted 2026-12-24 17:35 UTC;
  its module is `vendor/Proofs/Sol_HigherCarmichael_p210n_root_count.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-24 17:23 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_HigherCarmichael_p210n_root_count`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ABCarmichael
import Definitions.Def_HigherCarmichael
import P2MRelease.Close
import Proofs.Sol_HigherCarmichael_p210n_root_count
open Real Filter
open scoped Topology

namespace HigherCarmichael

theorem p210n_root_count (hGRH : ABCarmichael.GRHStatement)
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
  p2m_close @P2MRelease.sol_HigherCarmichael_p210n_root_count

end HigherCarmichael
