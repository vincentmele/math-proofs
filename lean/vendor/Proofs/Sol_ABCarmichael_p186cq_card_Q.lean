/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichael.p186cq_card_Q`, Prove2Me theorem c6b5ba27-0616-513a-acd6-46b71584cf32
  https://prove2.me/theorems/c6b5ba27-0616-513a-acd6-46b71584cf32
Submission 4d5697de-daf7-4a42-a0e6-6893614968b9 by vincentmele,
  submitted 2026-12-23 05:20 UTC, accepted 2026-12-23 05:21 UTC.
Statement by vincentmele, published 2026-12-23 05:16 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 05:21 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichael_p186cq_card_Q`;
  2 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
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

private lemma p186_card_Q (k₀ : ℕ) [NeZero k₀] (A : Finset (ZMod k₀)) (hA : ∀ t ∈ A, IsUnit t)
    (W : Finset ℕ) (E₁ R₁ : ℝ) (hE : 0 ≤ E₁)
    (hW0 : ∀ ψ : DirichletCharacter ℂ k₀, ψ ≠ 1 → ‖∑ q ∈ W, ψ (q : ZMod k₀)‖ ≤ E₁)
    (hW1 : R₁ ≤ (∑ q ∈ W, (1 : DirichletCharacter ℂ k₀) (q : ZMod k₀)).re) :
    (A.card : ℝ) * (R₁ - (Nat.totient k₀ : ℝ) * E₁) ≤
      (Nat.totient k₀ : ℝ) * ((W.filter (fun q : ℕ => (q : ZMod k₀) ∈ A)).card : ℝ) := by
  classical
  have hmain := p186cq_orth_sum k₀ A hA W (fun _ => (1 : ℂ))
  have e1 : ∑ q ∈ W.filter (fun q : ℕ => (q : ZMod k₀) ∈ A), (1 : ℂ) =
      (((W.filter (fun q : ℕ => (q : ZMod k₀) ∈ A)).card : ℕ) : ℂ) := by simp
  have e2 : ∀ ψ : DirichletCharacter ℂ k₀, ∑ q ∈ W, ψ (q : ZMod k₀) * (1 : ℂ) =
      ∑ q ∈ W, ψ (q : ZMod k₀) := by intro ψ; simp
  simp only [e1, e2] at hmain
  have hre := congrArg Complex.re hmain
  have hL : ((Nat.totient k₀ : ℂ) * (((W.filter (fun q : ℕ => (q : ZMod k₀) ∈ A)).card : ℕ) : ℂ)).re =
      (Nat.totient k₀ : ℝ) * ((W.filter (fun q : ℕ => (q : ZMod k₀) ∈ A)).card : ℝ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hL, Complex.re_sum] at hre
  rw [hre]
  have hcardA : (A.card : ℝ) * (R₁ - (Nat.totient k₀ : ℝ) * E₁) =
      ∑ t ∈ A, (R₁ - (Nat.totient k₀ : ℝ) * E₁) := by
    rw [Finset.sum_const, nsmul_eq_mul]
  rw [hcardA]
  refine Finset.sum_le_sum (fun t ht => ?_)
  have hU : IsUnit t⁻¹ := IsUnit.of_mul_eq_one t ((ZMod.inv_mul_eq_one_of_isUnit (hA t ht) t).2 rfl)
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset (DirichletCharacter ℂ k₀))
    (fun ψ => ψ t⁻¹ * ∑ q ∈ W, ψ (q : ZMod k₀)) (Finset.mem_univ 1)
  rw [← hsplit, Complex.add_re, Complex.re_sum]
  have h1 : (((1 : DirichletCharacter ℂ k₀) t⁻¹) *
      ∑ q ∈ W, (1 : DirichletCharacter ℂ k₀) (q : ZMod k₀)).re =
      (∑ q ∈ W, (1 : DirichletCharacter ℂ k₀) (q : ZMod k₀)).re := by
    rw [MulChar.one_apply hU, one_mul]
  have h2 : ∀ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ k₀)).erase 1,
      -E₁ ≤ (ψ t⁻¹ * ∑ q ∈ W, ψ (q : ZMod k₀)).re := by
    intro ψ hψ
    have hne : ψ ≠ 1 := Finset.ne_of_mem_erase hψ
    have h3 := Complex.abs_re_le_norm (ψ t⁻¹ * ∑ q ∈ W, ψ (q : ZMod k₀))
    rw [norm_mul] at h3
    have h4 := DirichletCharacter.norm_le_one ψ t⁻¹
    have h5 := hW0 ψ hne
    have h6 : ‖ψ t⁻¹‖ * ‖∑ q ∈ W, ψ (q : ZMod k₀)‖ ≤ E₁ := by
      calc _ ≤ 1 * ‖∑ q ∈ W, ψ (q : ZMod k₀)‖ := mul_le_mul_of_nonneg_right h4 (norm_nonneg _)
        _ ≤ E₁ := by linarith
    have h7 := neg_abs_le ((ψ t⁻¹ * ∑ q ∈ W, ψ (q : ZMod k₀)).re)
    linarith
  have h8 : ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ k₀)).erase 1, -E₁ ≤
      ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ k₀)).erase 1,
        (ψ t⁻¹ * ∑ q ∈ W, ψ (q : ZMod k₀)).re := Finset.sum_le_sum h2
  have h9 : ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ k₀)).erase 1, -E₁ ≥
      -((Nat.totient k₀ : ℝ) * E₁) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have hc : (((Finset.univ : Finset (DirichletCharacter ℂ k₀)).erase 1).card : ℝ) ≤
        (Nat.totient k₀ : ℝ) := by
      rw [← p186_card_chars]
      exact_mod_cast (Finset.card_erase_le).trans (by simp)
    nlinarith [mul_le_mul_of_nonneg_right hc hE]
  linarith

end ABCarmichael

theorem _root_.P2MRelease.sol_ABCarmichael_p186cq_card_Q  (k₀ : ℕ) [NeZero k₀] (A : Finset (ZMod k₀)) (hA : ∀ t ∈ A, IsUnit t)
    (W : Finset ℕ) (E₁ R₁ : ℝ) (hE : 0 ≤ E₁)
    (hW0 : ∀ ψ : DirichletCharacter ℂ k₀, ψ ≠ 1 → ‖∑ q ∈ W, ψ (q : ZMod k₀)‖ ≤ E₁)
    (hW1 : R₁ ≤ (∑ q ∈ W, (1 : DirichletCharacter ℂ k₀) (q : ZMod k₀)).re) :
    (A.card : ℝ) * (R₁ - (Nat.totient k₀ : ℝ) * E₁) ≤
      (Nat.totient k₀ : ℝ) * ((W.filter (fun q : ℕ => (q : ZMod k₀) ∈ A)).card : ℝ) := ABCarmichael.p186_card_Q k₀ A hA W E₁ R₁ hE hW0 hW1
