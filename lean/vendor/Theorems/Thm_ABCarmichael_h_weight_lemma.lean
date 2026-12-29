/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichael.h_weight_lemma`, Prove2Me theorem 6818b84a-23c6-536b-bbab-a1eb92f1c873
  https://prove2.me/theorems/6818b84a-23c6-536b-bbab-a1eb92f1c873
Statement by vincentmele, published 2026-12-22 20:41 UTC.
Proof used: accepted submission 5899a1ba-aba8-4416-a000-9807b9f3edc9 by vincentmele,
  submitted 2026-12-23 06:17 UTC, accepted 2026-12-23 06:18 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichael_h_weight_lemma.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-22 20:41 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichael_h_weight_lemma`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_h_weight_lemma
open Real Filter
open scoped Topology

namespace ABCarmichael

theorem h_weight_lemma (c : ℕ) (hc : 1 ≤ c) (a : ℤ) (ha : a ≠ 0) (hca : IsCoprime (c : ℤ) a)
    (k₁ : ℕ) (hk₁ : 1 ≤ k₁) (r : ℤ) (hr : IsCoprime r (k₁ : ℤ)) :
    ∃ κ γ C : ℝ, 0 < κ ∧
      -- (a)
      (∀ d : ℕ, 1 ≤ d →
        (0 < hWeight c a k₁ r d → ∃ t : ℤ, IsCoprime t (Nat.lcm d k₁ : ℤ) ∧
          ∀ p : ℕ, p.Prime → (|a| + c + k₁ : ℤ) < p →
            (((p : ℤ) ≡ r [ZMOD k₁] ∧ (d : ℤ) ∣ (c : ℤ) * p - a) ↔
              (p : ℤ) ≡ t [ZMOD (Nat.lcm d k₁)])) ∧
        (hWeight c a k₁ r d = 0 →
          ∀ p : ℕ, p.Prime → (|a| + c + k₁ : ℤ) < p → (p : ℤ) ≡ r [ZMOD k₁] →
            ¬ (d : ℤ) ∣ (c : ℤ) * p - a)) ∧
      -- (b)
      (∀ t : ℝ, 1 ≤ t →
        |(∑ d ∈ Finset.Icc 1 ⌊t⌋₊, hWeight c a k₁ r d) - (κ * Real.log t + γ)| ≤
          C * t ^ (-(1 : ℝ) / 3)) ∧
      -- (c)
      (∀ d : ℕ, 1 ≤ d → ∀ ℓ : ℕ, ℓ.Prime → ¬ ℓ ∣ ((c : ℤ) * a).natAbs * k₁ →
        hWeight c a k₁ r (ℓ * d) ≤ hWeight c a k₁ r d / ((ℓ : ℝ) - 1)) ∧
      -- (d)
      (∀ t : ℝ, 0 < t →
        ∑ d ∈ (Finset.Icc 1 ⌊5 * t⌋₊).filter (fun d : ℕ => t < d), hWeight c a k₁ r d ≤ C) ∧
      -- (e)
      (∀ U U' : ℝ, 1 ≤ U → U < U' → ∀ z : ℝ → ℝ, ContinuousOn z (Set.Icc U U') →
        BoundedVariationOn z (Set.Icc U U') →
        |(∑ n ∈ (Finset.Icc 1 ⌊U'⌋₊).filter (fun n : ℕ => U < n), z n * hWeight c a k₁ r n) -
            κ * ∫ t in U..U', z t / t| ≤
          C * (sSup ((fun t => |z t|) '' Set.Icc U U') +
            (eVariationOn z (Set.Icc U U')).toReal) * U ^ (-(1 : ℝ) / 3)) := by
  p2m_close @P2MRelease.sol_ABCarmichael_h_weight_lemma

end ABCarmichael
