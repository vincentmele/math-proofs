/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246f_zerosum`, Prove2Me theorem f778e736-3add-537e-97a3-2bf34f1d8918
  https://prove2.me/theorems/f778e736-3add-537e-97a3-2bf34f1d8918
Submission 152bad85-89ef-4267-a869-c1eefbcaf948 by vincentmele,
  submitted 2026-12-30 05:15 UTC, accepted 2026-12-30 05:16 UTC.
Statement by vincentmele, published 2026-12-30 04:58 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 05:16 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246f_zerosum`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3
import Theorems.Thm_LarsenShiftedCarmichael_p246z_zero_sum_piece
import Theorems.Thm_LarsenShiftedCarmichael_lemma_4_8_davenport
/-! Zero-sum pieces in `Γ = (ℤ/L)^× × ℤ/ℓ₀` (written multiplicatively). The exponent of `Γ` divides
`λ(L)ℓ₀` and `|Γ| = φ(L)ℓ₀ ≤ Lℓ₀`, so `hnum` gives the hypothesis `exp(Γ)(2 + log|Γ|) ≤ λ²` of
`lemma_4_8_davenport`, whose first part says that every sequence of `λ²` elements of `Γ` has a nonempty
zero-sum subsequence. `p246z_zero_sum_piece` with `D = λ²`, `a = ⌈J/2⌉` and `g p = (p mod L, 1)` then gives the
pieces `B_T`; `∏_{B_T} g p = 1` says `∏_{B_T} p ≡ 1 (mod L)` (every `p ∈ B_T ⊆ C` is prime to `L`) and
`|B_T| ≡ 0 (mod ℓ₀)`. -/

open LarsenShiftedCarmichael

namespace P246fZerosum

/-- The exponent of `(ℤ/L)^× × ℤ/ℓ₀` divides `λ(L)ℓ₀`. -/
private lemma exponent_dvd (L ℓ₀ : ℕ) :
    Monoid.exponent ((ZMod L)ˣ × Multiplicative (ZMod ℓ₀)) ∣ carLam L * ℓ₀ := by
  apply Monoid.exponent_dvd_of_forall_pow_eq_one
  intro g
  refine Prod.ext ?_ ?_
  · rw [Prod.pow_fst, Prod.fst_one, pow_mul]
    have : g.1 ^ carLam L = 1 := Monoid.pow_exponent_eq_one g.1
    rw [this, one_pow]
  · rw [Prod.pow_snd, Prod.snd_one, mul_comm, pow_mul]
    have : g.2 ^ ℓ₀ = 1 := by
      rw [← ofAdd_toAdd g.2, ← ofAdd_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, ofAdd_zero]
    rw [this, one_pow]

end P246fZerosum

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246f_zerosum (L ℓ₀ : ℕ) (hL : 0 < L) (hℓ₀ : 0 < ℓ₀) (C : Finset ℕ) (hC : ∀ p ∈ C, Nat.Coprime p L)
    (J : ℕ) (hlam : 2 ≤ carLam L)
    (hnum : ((carLam L * ℓ₀ : ℕ) : ℝ) * (2 + Real.log ((L * ℓ₀ : ℕ) : ℝ)) ≤ (carLam L : ℝ) ^ 2)
    (hJ : ⌈(J : ℝ) / 2⌉₊ + carLam L ^ 2 ≤ J) :
    ∃ Bf : Finset ℕ → Finset ℕ, ∀ T ∈ C.powersetCard J, Bf T ⊆ T ∧ ⌈(J : ℝ) / 2⌉₊ ≤ (Bf T).card ∧
      (Bf T).card < ⌈(J : ℝ) / 2⌉₊ + carLam L ^ 2 ∧ (∏ p ∈ Bf T, p) ≡ 1 [MOD L] ∧
      (Bf T).card ≡ 0 [MOD ℓ₀] := by
  have : NeZero L := ⟨hL.ne'⟩
  have : NeZero ℓ₀ := ⟨hℓ₀.ne'⟩
  have hexp : Monoid.exponent ((ZMod L)ˣ × Multiplicative (ZMod ℓ₀)) ≤ carLam L * ℓ₀ :=
    Nat.le_of_dvd (Nat.mul_pos (by omega) hℓ₀) (P246fZerosum.exponent_dvd L ℓ₀)
  have hcard : Fintype.card ((ZMod L)ˣ × Multiplicative (ZMod ℓ₀)) ≤ L * ℓ₀ := by
    rw [Fintype.card_prod, ZMod.card_units_eq_totient, Fintype.card_multiplicative, ZMod.card]
    exact Nat.mul_le_mul_right _ (Nat.totient_le L)
  have hcard0 : 0 < Fintype.card ((ZMod L)ˣ × Multiplicative (ZMod ℓ₀)) := Fintype.card_pos
  have hA : (Monoid.exponent ((ZMod L)ˣ × Multiplicative (ZMod ℓ₀)) : ℝ) *
      (2 + Real.log (Fintype.card ((ZMod L)ˣ × Multiplicative (ZMod ℓ₀)))) ≤ (carLam L : ℝ) ^ 2 := by
    refine le_trans ?_ hnum
    have h1 : (1 : ℝ) ≤ Fintype.card ((ZMod L)ˣ × Multiplicative (ZMod ℓ₀)) := by exact_mod_cast hcard0
    have h2 : Real.log (Fintype.card ((ZMod L)ˣ × Multiplicative (ZMod ℓ₀))) ≤
        Real.log ((L * ℓ₀ : ℕ) : ℝ) :=
      Real.log_le_log (by linarith) (by exact_mod_cast hcard)
    have h3 := Real.log_nonneg h1
    exact mul_le_mul (by exact_mod_cast hexp) (by linarith) (by linarith) (by positivity)
  obtain ⟨Bf, hBf⟩ := LarsenShiftedCarmichael.p246z_zero_sum_piece (carLam L ^ 2)
    (LarsenShiftedCarmichael.lemma_4_8_davenport (A := (ZMod L)ˣ × Multiplicative (ZMod ℓ₀))
      (carLam L) hlam hA).1
    (fun p => (if h : Nat.Coprime p L then ZMod.unitOfCoprime p h else 1,
      Multiplicative.ofAdd (1 : ZMod ℓ₀)))
    J ⌈(J : ℝ) / 2⌉₊ hJ C
  refine ⟨Bf, fun T hT => ?_⟩
  obtain ⟨hsub, hlo, hhi, hprod⟩ := hBf T hT
  have hTC : T ⊆ C := (Finset.mem_powersetCard.1 hT).1
  refine ⟨hsub, hlo, hhi, ?_, ?_⟩
  · have h1 := congrArg (fun x : (ZMod L)ˣ × Multiplicative (ZMod ℓ₀) => ((x.1 : (ZMod L)ˣ) : ZMod L)) hprod
    simp only [Prod.fst_prod, Units.coe_prod, Prod.fst_one, Units.val_one] at h1
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_prod, Nat.cast_one]
    refine Eq.trans ?_ h1
    apply Finset.prod_congr rfl
    intro p hp
    have hcop : Nat.Coprime p L := hC p (hTC (hsub hp))
    rw [dif_pos hcop, ZMod.coe_unitOfCoprime]
  · have h1 := congrArg Prod.snd hprod
    simp only [Prod.snd_prod, Prod.snd_one, Finset.prod_const] at h1
    have h3 : ((Bf T).card : ZMod ℓ₀) = 0 := by
      rw [← ofAdd_eq_one, ← nsmul_one, ofAdd_nsmul]
      exact h1
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_zero]
    exact h3
