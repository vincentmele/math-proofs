/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246v_regroup`, Prove2Me theorem e5a1653c-4e96-5343-b683-02999d0a3aac
  https://prove2.me/theorems/e5a1653c-4e96-5343-b683-02999d0a3aac
Submission 11819e29-8e1d-41ba-9346-4a7e02a36fd4 by vincentmele,
  submitted 2026-12-29 21:18 UTC, accepted 2026-12-29 21:19 UTC.
Statement by vincentmele, published 2026-12-29 21:18 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-29 21:19 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246v_regroup`;
  2 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

/-!
Grouping the characters of all moduli `q ∈ S` by the primitive characters that induce them:
`Σ_{q ∈ S} φ(q)⁻¹ Σ_{χ mod q} f(χ*) ≤ Σ_{q₁ ≤ Q} (Σ*_{ψ mod q₁} f(ψ)) Σ_{q ∈ S, q₁ ∣ q} φ(q)⁻¹` for `f ≥ 0`.

For each `q`, the map `χ ↦ (cond χ, χ*)` is injective (`χ` is recovered from `χ*` by changing the level), and its
image lies in the pairs `(q₁, ψ)` with `q₁ ∣ q` and `ψ` primitive modulo `q₁`; then exchange the two sums.
-/

open LarsenShiftedCarmichael Finset

namespace PaRegroup

private lemma changeLevel_eq_of_sigma_eq {q : ℕ} (n₁ n₂ : ℕ) (ψ₁ : DirichletCharacter ℂ n₁)
    (ψ₂ : DirichletCharacter ℂ n₂) (h₁ : n₁ ∣ q) (h₂ : n₂ ∣ q)
    (h : (⟨n₁, ψ₁⟩ : Σ n, DirichletCharacter ℂ n) = ⟨n₂, ψ₂⟩) :
    DirichletCharacter.changeLevel h₁ ψ₁ = DirichletCharacter.changeLevel h₂ ψ₂ := by
  obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 h
  cases h'
  rfl

open Classical in
private lemma one_modulus (q Q : ℕ) (hq : 1 ≤ q) (hqQ : q ≤ Q)
    (f : (n : ℕ) → DirichletCharacter ℂ n → ℝ) (hf : ∀ n χ, 0 ≤ f n χ) :
    ∑ χ : DirichletCharacter ℂ q, f χ.conductor χ.primitiveCharacter ≤
      ∑ q₁ ∈ (Finset.Icc 1 Q).filter (fun q₁ => q₁ ∣ q),
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q₁)).filter (fun χ => χ.IsPrimitive), f q₁ χ := by
  have : NeZero q := ⟨by omega⟩
  set T := ((Finset.Icc 1 Q).filter (fun q₁ => q₁ ∣ q)).sigma
    (fun q₁ => (Finset.univ : Finset (DirichletCharacter ℂ q₁)).filter (fun χ => χ.IsPrimitive)) with hT
  set F : (Σ n, DirichletCharacter ℂ n) → ℝ := fun y => f y.1 y.2 with hF
  set g : DirichletCharacter ℂ q → (Σ n, DirichletCharacter ℂ n) :=
    fun χ => ⟨χ.conductor, χ.primitiveCharacter⟩ with hg
  have hinj : Set.InjOn g (Finset.univ : Finset (DirichletCharacter ℂ q)) := by
    intro χ₁ _ χ₂ _ h
    have := changeLevel_eq_of_sigma_eq _ _ _ _ χ₁.conductor_dvd_level χ₂.conductor_dvd_level h
    rwa [DirichletCharacter.changeLevel_primitiveCharacter,
      DirichletCharacter.changeLevel_primitiveCharacter] at this
  have hsub : (Finset.univ : Finset (DirichletCharacter ℂ q)).image g ⊆ T := by
    intro y hy
    rw [Finset.mem_image] at hy
    obtain ⟨χ, _, rfl⟩ := hy
    show (⟨χ.conductor, χ.primitiveCharacter⟩ : Σ n, DirichletCharacter ℂ n) ∈ T
    rw [hT, Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, Finset.mem_filter]
    have hc0 : χ.conductor ≠ 0 := by
      intro h0
      rw [DirichletCharacter.conductor_eq_zero_iff_level_eq_zero] at h0
      omega
    have hcq : χ.conductor ≤ q := Nat.le_of_dvd (by omega) χ.conductor_dvd_level
    have h1 : 1 ≤ χ.conductor := Nat.one_le_iff_ne_zero.2 hc0
    exact ⟨⟨⟨h1, hcq.trans hqQ⟩, χ.conductor_dvd_level⟩, Finset.mem_univ _,
      χ.primitiveCharacter_isPrimitive⟩
  calc ∑ χ : DirichletCharacter ℂ q, f χ.conductor χ.primitiveCharacter
      = ∑ χ : DirichletCharacter ℂ q, F (g χ) := rfl
    _ = ∑ y ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).image g, F y := (Finset.sum_image hinj).symm
    _ ≤ ∑ y ∈ T, F y :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun y _ _ => hf _ _)
    _ = _ := by rw [hT, Finset.sum_sigma]

end PaRegroup

open Classical in
open PaRegroup in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246v_regroup (S : Finset ℕ) (Q : ℕ) (hS : ∀ q ∈ S, 1 ≤ q ∧ q ≤ Q)
    (f : (n : ℕ) → DirichletCharacter ℂ n → ℝ) (hf : ∀ n χ, 0 ≤ f n χ) :
    ∑ q ∈ S, (1 / (Nat.totient q : ℝ)) *
        ∑ χ : DirichletCharacter ℂ q, f χ.conductor χ.primitiveCharacter ≤
      ∑ q₁ ∈ Finset.Icc 1 Q,
        (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q₁)).filter (fun χ => χ.IsPrimitive), f q₁ χ) *
          ∑ q ∈ S.filter (fun q => q₁ ∣ q), (1 / (Nat.totient q : ℝ)) := by
  set G : ℕ → ℝ := fun q₁ =>
    ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q₁)).filter (fun χ => χ.IsPrimitive), f q₁ χ with hG
  calc ∑ q ∈ S, (1 / (Nat.totient q : ℝ)) * ∑ χ : DirichletCharacter ℂ q, f χ.conductor χ.primitiveCharacter
      ≤ ∑ q ∈ S, (1 / (Nat.totient q : ℝ)) * ∑ q₁ ∈ (Finset.Icc 1 Q).filter (fun q₁ => q₁ ∣ q), G q₁ := by
        refine Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact one_modulus q Q (hS q hq).1 (hS q hq).2 f hf
    _ = ∑ q ∈ S, ∑ q₁ ∈ Finset.Icc 1 Q, if q₁ ∣ q then (1 / (Nat.totient q : ℝ)) * G q₁ else 0 := by
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.mul_sum, Finset.sum_filter]
    _ = ∑ q₁ ∈ Finset.Icc 1 Q, ∑ q ∈ S, if q₁ ∣ q then (1 / (Nat.totient q : ℝ)) * G q₁ else 0 :=
        Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun q₁ _ => ?_
        rw [← Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        ring
