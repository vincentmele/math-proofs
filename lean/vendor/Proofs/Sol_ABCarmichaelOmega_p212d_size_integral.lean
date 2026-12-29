/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichaelOmega.p212d_size_integral`, Prove2Me theorem 9e516cda-fdb1-5c5a-bdc1-b95744fb1377
  https://prove2.me/theorems/9e516cda-fdb1-5c5a-bdc1-b95744fb1377
Submission 91f62644-7a7a-4a64-8a18-5d82629b7637 by vincentmele,
  submitted 2026-12-25 00:45 UTC, accepted 2026-12-25 00:45 UTC.
Statement by vincentmele, published 2026-12-25 00:33 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-25 00:45 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichaelOmega_p212d_size_integral`;
  7 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
open ABCarmichael

namespace ABCarmichaelOmega

private lemma p212d_Pexp {ι : Type*} (I : Finset ι) (ρ : ℝ) (z : ι → ℂ) :
    ∑ B ∈ I.powerset, ((ρ ^ B.card * (1 - ρ) ^ (I.card - B.card) : ℝ) : ℂ) * ∏ i ∈ B, z i
      = ∏ i ∈ I, ((ρ : ℂ) * z i + ((1 - ρ : ℝ) : ℂ)) := by
  classical
  rw [Finset.prod_add]
  refine Finset.sum_congr rfl fun B hB => ?_
  have hBI : B ⊆ I := Finset.mem_powerset.1 hB
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, Finset.card_sdiff_of_subset hBI]
  push_cast
  ring

private lemma p212d_Qexp {κ : Type*} (J : Finset κ) (z : κ → ℂ) :
    ∑ K ∈ J.powerset, ((((1 / 2 : ℝ)) ^ J.card : ℝ) : ℂ) * ∏ j ∈ K, z j
      = ∏ j ∈ J, ((1 + z j) / 2) := by
  classical
  have : ∀ j, (1 + z j) / 2 = z j * ((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) := by
    intro j; push_cast; ring
  simp_rw [this]
  rw [Finset.prod_add]
  refine Finset.sum_congr rfl fun K hK => ?_
  have hKJ : K ⊆ J := Finset.mem_powerset.1 hK
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, Finset.card_sdiff_of_subset hKJ]
  push_cast
  have : ((1 / 2 : ℂ)) ^ J.card = (1 / 2) ^ K.card * (1 / 2) ^ (J.card - K.card) := by
    rw [← pow_add, Nat.add_sub_cancel' (Finset.card_le_card hKJ)]
  rw [this]; ring

private lemma p212d_cont_phase : Continuous phase := by
  show Continuous fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ))
  exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

private lemma p212d_phase_mul (s R : ℕ) (θ : ℝ) :
    phase θ ^ s * phase (-(R : ℝ) * θ) =
      Complex.exp (((s : ℂ) - R) * (2 * Real.pi * Complex.I) * θ) := by
  unfold phase
  rw [← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma p212d_int_phase (s R : ℕ) :
    (∫ θ in (0 : ℝ)..1, phase θ ^ s * phase (-(R : ℝ) * θ)) = if s = R then 1 else 0 := by
  simp_rw [p212d_phase_mul]
  split_ifs with h
  · subst h
    simp
  · have hc : ((s : ℂ) - R) * (2 * Real.pi * Complex.I) ≠ 0 := by
      apply mul_ne_zero
      · exact sub_ne_zero.2 (by exact_mod_cast h)
      · simp [Real.pi_ne_zero, Complex.I_ne_zero]
    rw [integral_exp_mul_complex hc]
    have h1 : Complex.exp (((s : ℂ) - R) * (2 * Real.pi * Complex.I)) = 1 := by
      have := Complex.exp_int_mul_two_pi_mul_I ((s : ℤ) - R)
      push_cast at this
      exact this
    simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, h1,
      sub_self, zero_div]

private lemma p212d_integral_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ) (hf : ∀ i ∈ s, Continuous (f i)) :
    (∫ θ in (0 : ℝ)..1, ∑ i ∈ s, f i θ) = ∑ i ∈ s, ∫ θ in (0 : ℝ)..1, f i θ :=
  intervalIntegral.integral_finsetSum fun i hi => (hf i hi).intervalIntegrable _ _

private lemma p212d_expand {k : ℕ} (P' : Finset ℕ) (qs : Fin k → ℕ) (ρ : ℝ) {L : ℕ}
    (ϑ : DirichletCharacter ℂ L) (θ : ℝ) :
    (∏ p ∈ P', ((ρ : ℂ) * (ϑ (p : ZMod L) * phase θ) + ((1 - ρ : ℝ) : ℂ))) *
        ∏ j, ((1 + ϑ ((qs j : ℕ) : ZMod L) * phase θ) / 2) =
      ∑ B ∈ P'.powerset, ∑ K ∈ (Finset.univ : Finset (Fin k)).powerset,
        ((ρ ^ B.card * (1 - ρ) ^ (P'.card - B.card) * (1 / 2 : ℝ) ^ k : ℝ) : ℂ) *
          ϑ ((((∏ p ∈ B, p) * ∏ j ∈ K, qs j : ℕ)) : ZMod L) * phase θ ^ (B.card + K.card) := by
  classical
  rw [← p212d_Pexp P' ρ (fun p => ϑ (p : ZMod L) * phase θ),
    ← p212d_Qexp (Finset.univ : Finset (Fin k)) (fun j => ϑ ((qs j : ℕ) : ZMod L) * phase θ),
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun K _ => ?_
  have hc : ϑ ((((∏ p ∈ B, p) * ∏ j ∈ K, qs j : ℕ)) : ZMod L) =
      (∏ p ∈ B, ϑ (p : ZMod L)) * ∏ j ∈ K, ϑ ((qs j : ℕ) : ZMod L) := by
    rw [Nat.cast_mul, map_mul, Nat.cast_prod, Nat.cast_prod, map_prod, map_prod]
  have h1 : ∏ p ∈ B, (ϑ (p : ZMod L) * phase θ) = (∏ p ∈ B, ϑ (p : ZMod L)) * phase θ ^ B.card := by
    rw [Finset.prod_mul_distrib, Finset.prod_const]
  have h2 : ∏ j ∈ K, (ϑ ((qs j : ℕ) : ZMod L) * phase θ) =
      (∏ j ∈ K, ϑ ((qs j : ℕ) : ZMod L)) * phase θ ^ K.card := by
    rw [Finset.prod_mul_distrib, Finset.prod_const]
  rw [h1, h2, hc, Finset.card_univ, Fintype.card_fin, pow_add]
  push_cast
  ring

end ABCarmichaelOmega

theorem _root_.P2MRelease.sol_ABCarmichaelOmega_p212d_size_integral {k : ℕ} (P' : Finset ℕ) (qs : Fin k → ℕ) (ρ : ℝ) (L : ℕ)
    (ϑ : DirichletCharacter ℂ L) (R : ℕ) :
    (∫ θ in (0 : ℝ)..1, ABCarmichaelOmega.phase (-(R : ℝ) * θ) *
        ((∏ p ∈ P', ((ρ : ℂ) * (ϑ (p : ZMod L) * ABCarmichaelOmega.phase θ) + ((1 - ρ : ℝ) : ℂ))) *
          ∏ j, ((1 + ϑ ((qs j : ℕ) : ZMod L) * ABCarmichaelOmega.phase θ) / 2))) =
      ∑ B ∈ P'.powerset, ∑ K ∈ (Finset.univ : Finset (Fin k)).powerset,
        if B.card + K.card = R then
          ((ρ ^ B.card * (1 - ρ) ^ (P'.card - B.card) * (1 / 2 : ℝ) ^ k : ℝ) : ℂ) *
            ϑ ((((∏ p ∈ B, p) * ∏ j ∈ K, qs j : ℕ)) : ZMod L)
        else 0 := by
  classical
  have hq : Continuous fun θ : ℝ => ABCarmichaelOmega.phase (-(R : ℝ) * θ) :=
    ABCarmichaelOmega.p212d_cont_phase.comp (by fun_prop)
  have hc : ∀ (s : ℕ) (c : ℂ), Continuous fun θ : ℝ =>
      c * (ABCarmichaelOmega.phase θ ^ s * ABCarmichaelOmega.phase (-(R : ℝ) * θ)) := fun s c =>
    continuous_const.mul ((ABCarmichaelOmega.p212d_cont_phase.pow s).mul hq)
  have hint : ∀ θ : ℝ, ABCarmichaelOmega.phase (-(R : ℝ) * θ) *
      ((∏ p ∈ P', ((ρ : ℂ) * (ϑ (p : ZMod L) * ABCarmichaelOmega.phase θ) + ((1 - ρ : ℝ) : ℂ))) *
          ∏ j, ((1 + ϑ ((qs j : ℕ) : ZMod L) * ABCarmichaelOmega.phase θ) / 2)) =
      ∑ B ∈ P'.powerset, ∑ K ∈ (Finset.univ : Finset (Fin k)).powerset,
        ((ρ ^ B.card * (1 - ρ) ^ (P'.card - B.card) * (1 / 2 : ℝ) ^ k : ℝ) : ℂ) *
          ϑ ((((∏ p ∈ B, p) * ∏ j ∈ K, qs j : ℕ)) : ZMod L) *
          (ABCarmichaelOmega.phase θ ^ (B.card + K.card) *
            ABCarmichaelOmega.phase (-(R : ℝ) * θ)) := by
    intro θ
    rw [ABCarmichaelOmega.p212d_expand, Finset.mul_sum]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun K _ => ?_
    ring
  simp_rw [hint]
  rw [ABCarmichaelOmega.p212d_integral_sum]
  swap
  · intro B _
    exact continuous_finset_sum _ fun K _ => hc _ _
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [ABCarmichaelOmega.p212d_integral_sum]
  swap
  · intro K _
    exact hc _ _
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [intervalIntegral.integral_const_mul, ABCarmichaelOmega.p212d_int_phase]
  split_ifs <;> simp
