/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichael.p186cq_charsum_Q`, Prove2Me theorem b6e3003f-6bb5-54f6-ad99-ca57bac08dd8
  https://prove2.me/theorems/b6e3003f-6bb5-54f6-ad99-ca57bac08dd8
Submission a2b52bc1-558c-4ae5-9e8d-ba4aad1ced29 by vincentmele,
  submitted 2026-12-23 05:21 UTC, accepted 2026-12-23 05:21 UTC.
Statement by vincentmele, published 2026-12-23 05:16 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 05:21 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichael_p186cq_charsum_Q`;
  4 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Theorems.Thm_ABCarmichael_p186cq_orth_sum
open Real Filter
open scoped Topology

namespace ABCarmichael

private lemma p186_card_chars (k₀ : ℕ) [NeZero k₀] :
    (Fintype.card (DirichletCharacter ℂ k₀) : ℝ) = (Nat.totient k₀ : ℝ) := by
  have := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ k₀
  rw [Nat.card_eq_fintype_card] at this
  exact_mod_cast this

private lemma p186_prod_apply {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    (ψ₁ : DirichletCharacter ℂ q₁) (ψ₂ : DirichletCharacter ℂ q₂) (a : ℕ) :
    ψ₁ (a : ZMod q₁) * ψ₂ (a : ZMod q₂) =
    (DirichletCharacter.changeLevel (Nat.dvd_lcm_left q₁ q₂) ψ₁ *
      DirichletCharacter.changeLevel (Nat.dvd_lcm_right q₁ q₂) ψ₂)
        (a : ZMod (Nat.lcm q₁ q₂)) := by
  haveI : NeZero (Nat.lcm q₁ q₂) := ⟨Nat.lcm_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  by_cases hL : Nat.Coprime a (Nat.lcm q₁ q₂)
  · have hL' : IsCoprime (a : ℤ) (Nat.lcm q₁ q₂ : ℕ) := Nat.isCoprime_iff_coprime.2 hL
    have e1 := DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ₁ (Nat.dvd_lcm_left q₁ q₂) hL'
    have e2 := DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ₂ (Nat.dvd_lcm_right q₁ q₂) hL'
    simp only [Int.cast_natCast] at e1 e2
    rw [MulChar.coeToFun_mul, Pi.mul_apply, e1, e2]
  · have : ¬ (Nat.Coprime a q₁ ∧ Nat.Coprime a q₂) := by
      rintro ⟨h1, h2⟩
      exact hL (Nat.Coprime.coprime_dvd_right (Nat.lcm_dvd_mul q₁ q₂) (Nat.Coprime.mul_right h1 h2))
    have hz : (DirichletCharacter.changeLevel (Nat.dvd_lcm_left q₁ q₂) ψ₁ *
      DirichletCharacter.changeLevel (Nat.dvd_lcm_right q₁ q₂) ψ₂)
        (a : ZMod (Nat.lcm q₁ q₂)) = 0 := by
      apply MulChar.map_nonunit
      rwa [ZMod.isUnit_iff_coprime]
    rw [hz]
    by_cases h1 : Nat.Coprime a q₁
    · have h2 : ¬ Nat.Coprime a q₂ := fun h2 => this ⟨h1, h2⟩
      have : ψ₂ (a : ZMod q₂) = 0 := by
        apply MulChar.map_nonunit
        rwa [ZMod.isUnit_iff_coprime]
      simp [this]
    · have : ψ₁ (a : ZMod q₁) = 0 := by
        apply MulChar.map_nonunit
        rwa [ZMod.isUnit_iff_coprime]
      simp [this]

private lemma p186_prod_ne_one {f k₀ : ℕ} [NeZero f] [NeZero k₀] (χ : DirichletCharacter ℂ f)
    (hχ : χ.IsPrimitive) (ψ : DirichletCharacter ℂ k₀) (hf : ¬ f ∣ k₀) :
    DirichletCharacter.changeLevel (Nat.dvd_lcm_left f k₀) χ *
      DirichletCharacter.changeLevel (Nat.dvd_lcm_right f k₀) ψ ≠ 1 := by
  intro h
  haveI : NeZero (Nat.lcm f k₀) := ⟨Nat.lcm_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  have h1 : DirichletCharacter.changeLevel (Nat.dvd_lcm_left f k₀) χ =
      (DirichletCharacter.changeLevel (Nat.dvd_lcm_right f k₀) ψ)⁻¹ := eq_inv_of_mul_eq_one_left h
  have h2 : (DirichletCharacter.changeLevel (Nat.dvd_lcm_right f k₀) ψ)⁻¹ =
      DirichletCharacter.changeLevel (Nat.dvd_lcm_right f k₀) ψ⁻¹ :=
    (map_inv (DirichletCharacter.changeLevel (Nat.dvd_lcm_right f k₀)) ψ).symm
  have hc : χ.conductor = (ψ⁻¹).conductor := by
    rw [← DirichletCharacter.conductor_changeLevel χ (Nat.dvd_lcm_left f k₀),
      ← DirichletCharacter.conductor_changeLevel ψ⁻¹ (Nat.dvd_lcm_right f k₀), h1, h2]
  have hχ' : χ.conductor = f := hχ
  apply hf
  rw [← hχ', hc]
  exact DirichletCharacter.conductor_dvd_level _

private lemma p186_charsum_Q (k₀ f : ℕ) [NeZero k₀] [NeZero f] (A : Finset (ZMod k₀))
    (hA : ∀ t ∈ A, IsUnit t) (W : Finset ℕ) (χ : DirichletCharacter ℂ f) (hχ : χ.IsPrimitive)
    (hf : ¬ f ∣ k₀) (Mmax E : ℝ) (hM : (f : ℝ) * k₀ ≤ Mmax)
    (hW0 : ∀ (M : ℕ) [NeZero M] (ξ : DirichletCharacter ℂ M), ξ ≠ 1 → (M : ℝ) ≤ Mmax →
      ‖∑ q ∈ W, ξ (q : ZMod M)‖ ≤ E) :
    ‖∑ q ∈ W.filter (fun q : ℕ => (q : ZMod k₀) ∈ A), χ (q : ZMod f)‖ ≤ A.card * E := by
  classical
  have hφ : (0 : ℝ) < (Nat.totient k₀ : ℝ) := by exact_mod_cast Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne k₀))
  have hmain := p186cq_orth_sum k₀ A hA W (fun q => χ (q : ZMod f))
  have hψ : ∀ ψ : DirichletCharacter ℂ k₀, ‖∑ q ∈ W, ψ (q : ZMod k₀) * χ (q : ZMod f)‖ ≤ E := by
    intro ψ
    haveI : NeZero (Nat.lcm f k₀) := ⟨Nat.lcm_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
    have hsum : ∑ q ∈ W, ψ (q : ZMod k₀) * χ (q : ZMod f) =
        ∑ q ∈ W, (DirichletCharacter.changeLevel (Nat.dvd_lcm_left f k₀) χ *
          DirichletCharacter.changeLevel (Nat.dvd_lcm_right f k₀) ψ) (q : ZMod (Nat.lcm f k₀)) := by
      refine Finset.sum_congr rfl (fun q _ => ?_)
      rw [mul_comm, p186_prod_apply χ ψ q]
    rw [hsum]
    refine hW0 _ _ (p186_prod_ne_one χ hχ ψ hf) ?_
    have : Nat.lcm f k₀ ≤ f * k₀ := Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne f))
      (Nat.pos_of_ne_zero (NeZero.ne k₀))) (Nat.lcm_dvd_mul f k₀)
    have h2 : ((Nat.lcm f k₀ : ℕ) : ℝ) ≤ (f : ℝ) * k₀ := by exact_mod_cast this
    linarith
  have hnorm : ‖(Nat.totient k₀ : ℂ) * ∑ q ∈ W.filter (fun q : ℕ => (q : ZMod k₀) ∈ A), χ (q : ZMod f)‖ ≤
      (Nat.totient k₀ : ℝ) * (A.card * E) := by
    rw [hmain]
    calc _ ≤ ∑ t ∈ A, ‖∑ ψ : DirichletCharacter ℂ k₀, ψ t⁻¹ * ∑ q ∈ W, ψ (q : ZMod k₀) * χ (q : ZMod f)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ t ∈ A, ∑ ψ : DirichletCharacter ℂ k₀, ‖ψ t⁻¹ * ∑ q ∈ W, ψ (q : ZMod k₀) * χ (q : ZMod f)‖ :=
          Finset.sum_le_sum (fun t _ => norm_sum_le _ _)
      _ ≤ ∑ t ∈ A, ∑ ψ : DirichletCharacter ℂ k₀, E := by
          refine Finset.sum_le_sum (fun t _ => Finset.sum_le_sum (fun ψ _ => ?_))
          rw [norm_mul]
          have h1 := DirichletCharacter.norm_le_one ψ t⁻¹
          have h2 := hψ ψ
          calc _ ≤ 1 * ‖∑ q ∈ W, ψ (q : ZMod k₀) * χ (q : ZMod f)‖ :=
                mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
            _ ≤ E := by linarith
      _ = (Nat.totient k₀ : ℝ) * (A.card * E) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, p186_card_chars]
          ring
  rw [norm_mul] at hnorm
  have : ‖(Nat.totient k₀ : ℂ)‖ = (Nat.totient k₀ : ℝ) := by simp
  rw [this] at hnorm
  exact le_of_mul_le_mul_left hnorm hφ

end ABCarmichael

theorem _root_.P2MRelease.sol_ABCarmichael_p186cq_charsum_Q  (k₀ f : ℕ) [NeZero k₀] [NeZero f] (A : Finset (ZMod k₀))
    (hA : ∀ t ∈ A, IsUnit t) (W : Finset ℕ) (χ : DirichletCharacter ℂ f) (hχ : χ.IsPrimitive)
    (hf : ¬ f ∣ k₀) (Mmax E : ℝ) (hM : (f : ℝ) * k₀ ≤ Mmax)
    (hW0 : ∀ (M : ℕ) [NeZero M] (ξ : DirichletCharacter ℂ M), ξ ≠ 1 → (M : ℝ) ≤ Mmax →
      ‖∑ q ∈ W, ξ (q : ZMod M)‖ ≤ E) :
    ‖∑ q ∈ W.filter (fun q : ℕ => (q : ZMod k₀) ∈ A), χ (q : ZMod f)‖ ≤ A.card * E := ABCarmichael.p186_charsum_Q k₀ f A hA W χ hχ hf Mmax E hM hW0
