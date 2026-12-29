/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichael.p186cq_orth_sum`, Prove2Me theorem 7c603f87-15c6-5d9b-ac19-df83b496f286
  https://prove2.me/theorems/7c603f87-15c6-5d9b-ac19-df83b496f286
Submission 7af9dcea-e4c8-4587-a4cc-65160299006f by vincentmele,
  submitted 2026-12-23 05:17 UTC, accepted 2026-12-23 05:18 UTC.
Statement by vincentmele, published 2026-12-23 05:15 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 05:18 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichael_p186cq_orth_sum`;
  2 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
open Real Filter
open scoped Topology

namespace ABCarmichael

private lemma p186_orth_ind (k₀ : ℕ) [NeZero k₀] (A : Finset (ZMod k₀)) (hA : ∀ t ∈ A, IsUnit t)
    (b : ZMod k₀) :
    ∑ t ∈ A, ∑ ψ : DirichletCharacter ℂ k₀, ψ t⁻¹ * ψ b =
      if b ∈ A then (Nat.totient k₀ : ℂ) else 0 := by
  classical
  by_cases hb : IsUnit b
  · have h1 : ∀ t ∈ A, ∑ ψ : DirichletCharacter ℂ k₀, ψ t⁻¹ * ψ b =
        if t = b then (Nat.totient k₀ : ℂ) else 0 := by
      intro t ht
      exact DirichletCharacter.sum_char_inv_mul_char_eq ℂ (hA t ht) b
    rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq']
  · have h1 : ∀ ψ : DirichletCharacter ℂ k₀, ψ b = 0 := fun ψ => MulChar.map_nonunit ψ hb
    have hbA : b ∉ A := fun h => hb (hA b h)
    simp [h1, hbA]

private lemma p186_orth_sum (k₀ : ℕ) [NeZero k₀] (A : Finset (ZMod k₀)) (hA : ∀ t ∈ A, IsUnit t)
    (W : Finset ℕ) (F : ℕ → ℂ) :
    (Nat.totient k₀ : ℂ) * ∑ q ∈ W.filter (fun q : ℕ => (q : ZMod k₀) ∈ A), F q =
      ∑ t ∈ A, ∑ ψ : DirichletCharacter ℂ k₀, ψ t⁻¹ * ∑ q ∈ W, ψ (q : ZMod k₀) * F q := by
  classical
  rw [Finset.sum_filter, Finset.mul_sum]
  have h1 : ∀ q ∈ W, (Nat.totient k₀ : ℂ) * (if (q : ZMod k₀) ∈ A then F q else 0) =
      ∑ t ∈ A, ∑ ψ : DirichletCharacter ℂ k₀, ψ t⁻¹ * (ψ (q : ZMod k₀) * F q) := by
    intro q _
    have e := p186_orth_ind k₀ A hA (q : ZMod k₀)
    have e2 : (∑ t ∈ A, ∑ ψ : DirichletCharacter ℂ k₀, ψ t⁻¹ * ψ (q : ZMod k₀)) * F q =
        ∑ t ∈ A, ∑ ψ : DirichletCharacter ℂ k₀, ψ t⁻¹ * (ψ (q : ZMod k₀) * F q) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun ψ _ => ?_)
      ring
    rw [← e2, e]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun ψ _ => ?_)
  rw [Finset.mul_sum]

end ABCarmichael

theorem _root_.P2MRelease.sol_ABCarmichael_p186cq_orth_sum  (k₀ : ℕ) [NeZero k₀] (A : Finset (ZMod k₀)) (hA : ∀ t ∈ A, IsUnit t)
    (W : Finset ℕ) (F : ℕ → ℂ) :
    (Nat.totient k₀ : ℂ) * ∑ q ∈ W.filter (fun q : ℕ => (q : ZMod k₀) ∈ A), F q =
      ∑ t ∈ A, ∑ ψ : DirichletCharacter ℂ k₀, ψ t⁻¹ * ∑ q ∈ W, ψ (q : ZMod k₀) * F q := ABCarmichael.p186_orth_sum k₀ A hA W F
