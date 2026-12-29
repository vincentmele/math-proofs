/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `HigherCarmichael.p210e_char_bound`, Prove2Me theorem a25236fc-a4f7-5f93-a2b8-83803a14ddcf
  https://prove2.me/theorems/a25236fc-a4f7-5f93-a2b8-83803a14ddcf
Submission f662f4e8-aaf9-43ad-aaa0-a9195337ed43 by vincentmele,
  submitted 2026-12-24 17:09 UTC, accepted 2026-12-24 17:11 UTC.
Statement by vincentmele, published 2026-12-24 17:08 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-24 17:11 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_HigherCarmichael_p210e_char_bound`;
  58 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
set_option autoImplicit false
open Classical
open scoped BigOperators

namespace ShuniaWilliams.G2c4
section CharacterSetup
variable {D : Type*} [CommGroup D]

/-- Multiplicative character as an additive character of `Additive D`. -/
private noncomputable def toAddChar (ψ : D →* ℂˣ) : AddChar (Additive D) ℂ where
  toFun a := ((ψ (Additive.toMul a)) : ℂ)
  map_zero_eq_one' := by simp
  map_add_eq_mul' := by
    intro a b
    simp [map_mul]

/-- Additive character of `Additive D` as a `ℂˣ`-valued multiplicative character of `D`. -/
private noncomputable def toMonoidChar (φ : AddChar (Additive D) ℂ) : D →* ℂˣ :=
  MonoidHom.toHomUnits {
    toFun := fun x => φ (Additive.ofMul x)
    map_one' := by simp
    map_mul' := by
      intro x y
      simp [AddChar.map_add_eq_mul]
  }

@[simp] private lemma toMonoidChar_apply (φ : AddChar (Additive D) ℂ) (x : D) :
    ((toMonoidChar φ x : ℂˣ) : ℂ) = φ (Additive.ofMul x) := rfl

@[simp] private lemma toAddChar_apply (ψ : D →* ℂˣ) (x : D) :
    toAddChar ψ (Additive.ofMul x) = ((ψ x : ℂˣ) : ℂ) := rfl

private noncomputable def charEquiv : (D →* ℂˣ) ≃ AddChar (Additive D) ℂ where
  toFun := toAddChar
  invFun := toMonoidChar
  left_inv := by
    intro ψ
    ext x
    simp
  right_inv := by
    intro φ
    ext a
    cases a with
    | ofMul x => simp

@[simp] private lemma charEquiv_apply (ψ : D →* ℂˣ) : charEquiv ψ = toAddChar ψ := rfl
@[simp] private lemma charEquiv_symm_apply (φ : AddChar (Additive D) ℂ) :
    charEquiv.symm φ = toMonoidChar φ := rfl

@[simp] private lemma charEquiv_one : charEquiv (1 : D →* ℂˣ) = 0 := by
  ext a
  cases a with
  | ofMul x => simp

@[simp] private lemma toAddChar_eq_zero_iff (ψ : D →* ℂˣ) :
    toAddChar ψ = 0 ↔ ψ = 1 := by
  change charEquiv ψ = charEquiv 1 ↔ ψ = 1
  rw [charEquiv.injective.eq_iff]

end CharacterSetup
section NormBounds

private lemma char_norm_eq_one {D : Type*} [CommGroup D] [Fintype D] (ψ : D →* ℂˣ) (x : D) :
    ‖((ψ x : ℂˣ) : ℂ)‖ = 1 := by
  have hx : x ^ (Fintype.card D) = 1 := pow_card_eq_one (x := x)
  have hpow : ((ψ x : ℂˣ) : ℂ) ^ (Fintype.card D) = 1 := by
    have h : (ψ x) ^ (Fintype.card D) = 1 := by rw [← map_pow, hx, map_one]
    have := congrArg (fun u : ℂˣ => (u : ℂ)) h
    simpa using this
  exact Complex.norm_eq_one_of_pow_eq_one hpow (Fintype.card_ne_zero)

private lemma exp_neg_two_le_one_sub {v : ℝ} (hv0 : 0 ≤ v) (hv : v ≤ 1 / 4) :
    Real.exp (-2 * v) ≤ 1 - v := by
  have hpos : 0 < 1 - v := by linarith
  have hlog : -2 * v ≤ Real.log (1 - v) := by
    have h1 := Real.one_sub_inv_le_log_of_pos hpos
    have hinv : ((1 - v)⁻¹) ≤ 2 := by
      rw [inv_le_comm₀ hpos (by norm_num)]
      norm_num
      linarith
    have hmul : v * (1 - v)⁻¹ ≤ v * 2 := mul_le_mul_of_nonneg_left hinv hv0
    have hineq : -2 * v ≤ 1 - (1 - v)⁻¹ := by
      have h_eq : 1 - (1 - v)⁻¹ = -(v * (1 - v)⁻¹) := by
        field_simp [hpos.ne']
        ring
      rw [h_eq]
      nlinarith [hmul]
    linarith
  have h := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log hpos] at h
  exact h

private lemma half_one_add_norm_le {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(1 + z) / 2‖ ≤ 1 - (|z.arg| / (2 * Real.pi)) ^ 2 := by
  let θ : ℝ := z.arg
  let t : ℝ := |θ| / (2 * Real.pi)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hθle : |θ| ≤ Real.pi := Complex.abs_arg_le_pi z
  have ht0 : 0 ≤ t := by positivity
  have htle : t ≤ 1 / 2 := by
    unfold t
    have : |θ| / (2 * Real.pi) ≤ Real.pi / (2 * Real.pi) := by
      apply div_le_div_of_nonneg_right hθle
      positivity
    calc |θ| / (2 * Real.pi) ≤ Real.pi / (2 * Real.pi) := this
      _ = 1 / 2 := by field_simp
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, norm_zero] at hz
    norm_num at hz
  have hzexp : z = Complex.exp (↑θ * Complex.I) := by
    rw [← Complex.norm_mul_exp_arg_mul_I z, hz]
    simp [θ]
  have hnorm1z : ‖(1 : ℂ) - z‖ = 2 * |Real.sin (θ / 2)| := by
    have hzexp' : z = Complex.exp (Complex.I * ↑θ) := by
      rw [hzexp, mul_comm]
    calc ‖(1 : ℂ) - z‖ = ‖z - 1‖ := norm_sub_rev _ _
      _ = ‖Complex.exp (Complex.I * ↑θ) - 1‖ := by rw [hzexp']
      _ = ‖(2 * Real.sin (θ / 2) : ℝ)‖ := Complex.norm_exp_I_mul_ofReal_sub_one θ
      _ = ‖(2 : ℂ) * (Real.sin (θ / 2) : ℂ)‖ := by norm_cast
      _ = |2 * Real.sin (θ / 2)| := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have h2norm : ‖(2 : ℂ)‖ = 2 := by norm_num
        rw [h2norm, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ = 2 * |Real.sin (θ / 2)| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hsin : |Real.sin (θ / 2)| = Real.sin (|θ / 2|) := by
    apply Real.abs_sin_eq_sin_abs_of_abs_le_pi
    rw [abs_div, abs_two]
    linarith
  have hu0 : 0 ≤ |θ / 2| := abs_nonneg _
  have hule : |θ / 2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_two]
    linarith
  have hj := Real.mul_le_sin hu0 hule
  have h2t : (2 / Real.pi) * |θ / 2| = 2 * t := by
    unfold t
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    field_simp [hpi.ne']
  have hge : 4 * t ≤ ‖(1 : ℂ) - z‖ := by
    rw [hnorm1z, hsin]
    have := mul_le_mul_of_nonneg_left hj zero_le_two
    rw [← mul_assoc] at this
    linarith
  have hge' : (4 * t) ^ 2 ≤ ‖(1 : ℂ) - z‖ ^ 2 := by
    apply pow_le_pow_left₀ (by positivity) hge
  have hpar := parallelogram_law_with_norm (𝕜 := ℂ) (1 : ℂ) z
  have hsum : ‖(1 : ℂ) + z‖ ^ 2 + ‖(1 : ℂ) - z‖ ^ 2 = 4 := by
    rw [hpar, hz]
    norm_num
  have hhalf : ‖(1 : ℂ) + z‖ / 2 = ‖((1 : ℂ) + z) / 2‖ := by
    rw [norm_div]
    norm_num
  -- from hsum and hge' we get 4 * ‖(1+z)/2‖^2 ≤ 4 - 16 t^2
  have hsq : ‖((1 : ℂ) + z) / 2‖ ^ 2 ≤ (1 - t ^ 2) ^ 2 := by
    have hh : (4 : ℝ) * ‖((1 : ℂ) + z) / 2‖ ^ 2 = ‖(1 : ℂ) + z‖ ^ 2 := by
      have hnorm : ‖((1 : ℂ) + z) / 2‖ = ‖(1 : ℂ) + z‖ / 2 := by rw [norm_div]; norm_num
      rw [hnorm]
      ring
    have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
    nlinarith [sq_nonneg t, hh, hsum, hge', ht2]
  have hR : 0 ≤ 1 - t ^ 2 := by nlinarith [sq_nonneg t, htle]
  exact le_of_sq_le_sq hsq hR

private lemma half_one_add_char_norm_le {D : Type*} [CommGroup D] [Fintype D]
    (ψ : D →* ℂˣ) (x : D) :
    ‖(1 + ((ψ x : ℂˣ) : ℂ)) / 2‖ ≤
      1 - (|Complex.arg (((ψ x : ℂˣ) : ℂ))| / (2 * Real.pi)) ^ 2 := by
  exact half_one_add_norm_le (char_norm_eq_one ψ x)

end NormBounds
end ShuniaWilliams.G2c4

namespace ShuniaWilliams.G2c4
section LabelGroup
variable {G : Type*} [CommGroup G] [Fintype G]
variable {P : Type*} [Fintype P] [DecidableEq P]
variable (a : P → G)

/-- Subgroup generated by the labels in `T`. -/
private noncomputable def DT (T : Finset P) : Subgroup G :=
  Subgroup.closure (a '' (T : Set P))

private lemma mem_DT_of_mem {T : Finset P} {p : P} (hp : p ∈ T) : a p ∈ DT a T := by
  apply Subgroup.subset_closure
  exact ⟨p, by simpa using hp, rfl⟩

/-- A character of `DT a T`, evaluated at a label, as an additive character on `Additive (DT a T)`. -/
private noncomputable def charTurn (T : Finset P) (φ : AddChar (Additive (DT a T)) ℂ)
    (p : P) : ℝ :=
  if hp : p ∈ T then
    |Complex.arg (φ (Additive.ofMul (⟨a p, mem_DT_of_mem a hp⟩ : DT a T)))| /
      (2 * Real.pi)
  else 0

private noncomputable def dT (T : Finset P) (φ : AddChar (Additive (DT a T)) ℂ) : ℝ :=
  (∑ p ∈ T, charTurn a T φ p) / (T.card : ℝ)

/-- Pointwise norm distance of a character value from `1`, zero outside `T`. -/
private noncomputable def charNorm (T : Finset P) (φ : AddChar (Additive (DT a T)) ℂ)
    (p : P) : ℝ :=
  if hp : p ∈ T then
    ‖(1 : ℂ) - φ (Additive.ofMul (⟨a p, mem_DT_of_mem a hp⟩ : DT a T))‖
  else 0

private noncomputable def dNorm (T : Finset P) (φ : AddChar (Additive (DT a T)) ℂ) : ℝ :=
  (∑ p ∈ T, charNorm a T φ p) / (T.card : ℝ)

private noncomputable def GoodSubgroup (r0 : ℝ) (T : Finset P)
    (J : Subgroup (AddChar (Additive (DT a T)) ℂ)) : Prop :=
  J ≠ ⊥ ∧ ∀ φ : AddChar (Additive (DT a T)) ℂ, φ ∈ J → dNorm a T φ ≤ r0

/-- Keep the labels at which every character in `J` is trivial. -/
private noncomputable def keepSet (T : Finset P)
    (J : Subgroup (AddChar (Additive (DT a T)) ℂ)) : Finset P :=
  T.filter fun p =>
    ∀ hp : p ∈ T, ∀ φ ∈ J,
      φ (Additive.ofMul (⟨a p, mem_DT_of_mem a hp⟩ : DT a T)) = 1

end LabelGroup
private lemma DT_le_of_mem
    {G : Type*} [CommGroup G] [Fintype G]
    {P : Type*} [Fintype P] [DecidableEq P]
    {a : P → G} {H : Subgroup G} (ha : ∀ p, a p ∈ H) (T : Finset P) :
    DT a T ≤ H := by
  rw [DT, Subgroup.closure_le]
  intro x hx
  obtain ⟨p, hp, rfl⟩ := hx
  exact ha p
section USetDef
variable {G : Type*} [CommGroup G] [Fintype G]
variable {P : Type*} [Fintype P] [DecidableEq P]
variable {a : P → G}
private noncomputable def Uset (r0 : ℝ) (T : Finset P) :
    Finset (AddChar (Additive (DT a T)) ℂ) :=
  Finset.univ.filter (fun φ : AddChar (Additive (DT a T)) ℂ => dNorm a T φ ≤ r0)
end USetDef
end ShuniaWilliams.G2c4
namespace ShuniaWilliams.G2c4

private lemma mulChar_norm_unit {n : ℕ} [NeZero n] (χ : DirichletCharacter ℂ n)
    (u : (ZMod n)ˣ) : ‖χ (u : ZMod n)‖ = 1 := by
  have h := char_norm_eq_one (D := (ZMod n)ˣ) χ.toUnitHom u
  have hval : χ (u : ZMod n) = ((χ.toUnitHom u : ℂˣ) : ℂ) :=
    (MulChar.coe_toUnitHom χ u).symm
  rw [hval]
  exact h

private lemma mulChar_norm_neg_one {n : ℕ} [NeZero n] (χ : DirichletCharacter ℂ n) :
    ‖χ (-1 : ZMod n)‖ = 1 := by
  let u : (ZMod n)ˣ := -1
  have hu : (u : ZMod n) = -1 := by
    simp [u]
  rw [← hu]
  exact mulChar_norm_unit χ u

private lemma sum_char_normSq_expand {n : ℕ} [NeZero n]
    (C : Finset (DirichletCharacter ℂ n)) (p : ℕ) :
    ((‖∑ χ ∈ C, χ (p : ZMod n)‖ ^ 2 : ℝ) : ℂ) =
      ∑ χ ∈ C, ∑ χ' ∈ C, (χ * χ'⁻¹) (p : ZMod n) := by
  classical
  have hstar : star (∑ χ ∈ C, χ (p : ZMod n)) =
      ∑ χ ∈ C, χ⁻¹ (p : ZMod n) := by
    rw [star_sum]
    apply Finset.sum_congr rfl
    intro χ hχ
    exact MulChar.star_apply' χ (p : ZMod n)
  have hnorm : ((‖∑ χ ∈ C, χ (p : ZMod n)‖ ^ 2 : ℝ) : ℂ) =
      (∑ χ ∈ C, χ (p : ZMod n)) * star (∑ χ ∈ C, χ (p : ZMod n)) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', Complex.star_def]
  rw [hnorm, hstar]
  rw [Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro χ hχ
  apply Finset.sum_congr rfl
  intro χ' hχ'
  rw [MulChar.mul_apply]


private lemma zmod_neg_one_eq_one_iff {A p : ℕ} (hA : 0 < A) :
    (-(p : ZMod A) = 1) ↔ p % A = A - 1 := by
  rw [neg_eq_iff_eq_neg]
  have hcast : ((A - 1 : ℕ) : ZMod A) = -1 := by
    have hsub : A - 1 + 1 = A := Nat.sub_add_cancel hA
    have hcastadd : ((A - 1 : ℕ) : ZMod A) + 1 = 0 := by
      have hcong := congrArg (fun n : ℕ => (n : ZMod A)) hsub
      simpa [Nat.cast_add, ZMod.natCast_self] using hcong
    rw [eq_neg_iff_add_eq_zero]
    exact hcastadd
  rw [← hcast, ZMod.natCast_eq_natCast_iff']
  rw [Nat.mod_eq_of_lt (Nat.sub_lt hA (by norm_num : 0 < 1))]

private lemma progression_indicator
    {A M : ℕ} [NeZero A] [NeZero M] (hAM : A ∣ M)
    (q : DirichletCharacter ℂ M) (p : ℕ) (hA : 0 < A) :
    q (p : ZMod M) * (if p % A = A - 1 then (1 : ℂ) else 0) =
      (A.totient : ℂ)⁻¹ *
        ∑ ψ : DirichletCharacter ℂ A,
          ψ (-1 : ZMod A) *
            (q * DirichletCharacter.changeLevel hAM ψ) (p : ZMod M) := by
  classical
  have hterm : ∀ ψ : DirichletCharacter ℂ A,
      ψ (-1 : ZMod A) * (q * DirichletCharacter.changeLevel hAM ψ) (p : ZMod M) =
        q (p : ZMod M) * ψ (-(p : ZMod A)) := by
    intro ψ
    rw [MulChar.mul_apply]
    by_cases hcop : Nat.Coprime p M
    · have hiso : IsCoprime (p : ℤ) (M : ℤ) :=
        Nat.isCoprime_iff_coprime.mpr hcop
      have hchange : (DirichletCharacter.changeLevel hAM ψ) (p : ZMod M) =
          ψ (p : ZMod A) := by
        have h := DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ hAM (a := (p : ℤ)) hiso
        simpa using h
      rw [hchange]
      have hneg : -(p : ZMod A) = (-1 : ZMod A) * (p : ZMod A) := by ring
      rw [hneg, map_mul]
      ring
    · have hunit : ¬ IsUnit (p : ZMod M) := by
        intro hu
        exact hcop ((ZMod.isUnit_iff_coprime p M).mp hu)
      have hq0 : q (p : ZMod M) = 0 := MulChar.map_nonunit q hunit
      rw [hq0]
      simp [MulChar.mul_apply]
  simp_rw [hterm]
  have hpull : (∑ ψ : DirichletCharacter ℂ A, q (p : ZMod M) * ψ (-(p : ZMod A))) =
      q (p : ZMod M) * ∑ ψ : DirichletCharacter ℂ A, ψ (-(p : ZMod A)) := by
    rw [Finset.mul_sum]
  rw [hpull]
  have horth := DirichletCharacter.sum_characters_eq ℂ (-(p : ZMod A))
  have hiff := zmod_neg_one_eq_one_iff (p := p) hA
  by_cases hp : p % A = A - 1
  · have hneg : (-(p : ZMod A)) = 1 := hiff.mpr hp
    rw [if_pos hp, horth, if_pos hneg]
    field_simp [show (A.totient : ℂ) ≠ 0 by
      have hpos : 0 < A.totient := Nat.totient_pos.mpr hA
      exact_mod_cast ne_of_gt hpos]
  · have hneg : (-(p : ZMod A)) ≠ 1 := by
      intro h; exact hp (hiff.mp h)
    rw [if_neg hp, horth, if_neg hneg]
    simp

end ShuniaWilliams.G2c4

namespace ShuniaWilliams.G2c4

private noncomputable def primeFinset (X : ℝ) : Finset ℕ :=
  (Finset.range (⌊X⌋₊ + 1)).filter Nat.Prime

private noncomputable def progFinset (X : ℝ) (A : ℕ) : Finset ℕ :=
  (primeFinset X).filter (fun p => p % A = A - 1)

private lemma primeFinset_card_le (X : ℝ) (hX : 0 ≤ X) :
    ((primeFinset X).card : ℝ) ≤ X + 1 := by
  have h1 : (primeFinset X).card ≤ (Finset.range (⌊X⌋₊ + 1)).card :=
    Finset.card_filter_le _ _
  have h2 : (Finset.range (⌊X⌋₊ + 1)).card = ⌊X⌋₊ + 1 := Finset.card_range _
  have hfloor : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le hX
  have hcast : ((primeFinset X).card : ℝ) ≤ ((⌊X⌋₊ + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : (primeFinset X).card ≤ ⌊X⌋₊ + 1)
  have hfloor1 : ((⌊X⌋₊ + 1 : ℕ) : ℝ) = (⌊X⌋₊ : ℝ) + 1 := by norm_num
  rw [hfloor1] at hcast
  linarith

private lemma dirichletCard_eq_totient (A : ℕ) [NeZero A] :
    Fintype.card (DirichletCharacter ℂ A) = A.totient := by
  have h := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity (R := ℂ) A
  simpa [Nat.card_eq_fintype_card] using h

private lemma progression_sum_identity
    {A M : ℕ} [NeZero A] [NeZero M] (hAM : A ∣ M)
    (q : DirichletCharacter ℂ M) (X : ℝ) (hA : 0 < A) :
    ∑ p ∈ progFinset X A, q (p : ZMod M) =
      (A.totient : ℂ)⁻¹ *
        ∑ ψ : DirichletCharacter ℂ A,
          ψ (-1 : ZMod A) *
            ∑ p ∈ primeFinset X,
              (q * DirichletCharacter.changeLevel hAM ψ) (p : ZMod M) := by
  classical
  rw [progFinset, Finset.sum_filter]
  -- LHS = ∑ p ∈ primeFinset X, if p%A=A-1 then q p else 0
  have hstep : (∑ p ∈ primeFinset X,
      (if p % A = A - 1 then q (p : ZMod M) else 0)) =
      ∑ p ∈ primeFinset X,
        (A.totient : ℂ)⁻¹ *
          ∑ ψ : DirichletCharacter ℂ A,
            ψ (-1 : ZMod A) *
              (q * DirichletCharacter.changeLevel hAM ψ) (p : ZMod M) := by
    apply Finset.sum_congr rfl
    intro p hp
    rw [← progression_indicator hAM q p hA]
    split_ifs <;> ring
  rw [hstep]
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ψ hψ
  rw [Finset.mul_sum]

private lemma progression_sum_bound
    {A M : ℕ} [NeZero A] [NeZero M] (hAM : A ∣ M)
    (hA : 0 < A) (Csum : ℝ) (hCsum_nonneg : 0 ≤ Csum)
    (hCsum : ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m), χ ≠ 1 → ∀ x : ℝ, 10 ≤ x →
      ‖∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime, χ p‖ ≤
        Csum * (Real.sqrt x * Real.log (m * x)))
    (q : DirichletCharacter ℂ M) (X : ℝ) (hX : 10 ≤ X) :
    ‖∑ p ∈ progFinset X A, q (p : ZMod M)‖ ≤
      (X + 1) / (A.totient : ℝ) +
        Csum * (Real.sqrt X * Real.log (M * X)) := by
  classical
  let E : ℝ := Real.sqrt X * Real.log (M * X)
  have hXpos : 0 < X := by linarith
  have hE_nonneg : 0 ≤ E := by
    unfold E
    have hlogX : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
    have hlogMX : 0 ≤ Real.log (M * X) := by
      apply Real.log_nonneg
      have hM : (1 : ℝ) ≤ (M : ℝ) := by
        exact_mod_cast (Nat.succ_le_of_lt (NeZero.pos M))
      nlinarith
    positivity
  have hCE_nonneg : 0 ≤ Csum * E := mul_nonneg hCsum_nonneg hE_nonneg
  have htot_pos_nat : 0 < A.totient := Nat.totient_pos.mpr hA
  have htot_pos : (0 : ℝ) < (A.totient : ℝ) := by exact_mod_cast htot_pos_nat
  let Q : DirichletCharacter ℂ A → ℂ := fun ψ =>
    ∑ p ∈ primeFinset X, (q * DirichletCharacter.changeLevel hAM ψ) (p : ZMod M)
  have hident := progression_sum_identity hAM q X hA
  let Pset : Finset (DirichletCharacter ℂ A) :=
    Finset.univ.filter (fun ψ => q * DirichletCharacter.changeLevel hAM ψ = 1)
  have hPcard : Pset.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro ψ1 hψ1 ψ2 hψ2
    have h1 : q * DirichletCharacter.changeLevel hAM ψ1 = 1 :=
      (Finset.mem_filter.mp hψ1).2
    have h2 : q * DirichletCharacter.changeLevel hAM ψ2 = 1 :=
      (Finset.mem_filter.mp hψ2).2
    have hchange : DirichletCharacter.changeLevel hAM ψ1 =
        DirichletCharacter.changeLevel hAM ψ2 := by
      apply mul_left_cancel (a := q)
      rw [h1, h2]
    exact DirichletCharacter.changeLevel_injective (R := ℂ) hAM hchange
  have hQbound : ∀ ψ : DirichletCharacter ℂ A,
      ‖Q ψ‖ ≤ Csum * E + (if ψ ∈ Pset then X + 1 else 0) := by
    intro ψ
    by_cases hpr : q * DirichletCharacter.changeLevel hAM ψ = 1
    · have hmem : ψ ∈ Pset := by simp [Pset, hpr]
      have hraw : ‖Q ψ‖ ≤ X + 1 := by
        unfold Q
        calc ‖∑ p ∈ primeFinset X, (q * DirichletCharacter.changeLevel hAM ψ) (p : ZMod M)‖
            ≤ ∑ p ∈ primeFinset X, ‖(q * DirichletCharacter.changeLevel hAM ψ) (p : ZMod M)‖ :=
              norm_sum_le _ _
          _ ≤ ∑ p ∈ primeFinset X, (1 : ℝ) := by
              apply Finset.sum_le_sum
              intro p hp
              rw [hpr]
              by_cases hunit : IsUnit (p : ZMod M)
              · simp [MulChar.one_apply hunit]
              · have hzero : (1 : DirichletCharacter ℂ M) (p : ZMod M) = 0 :=
                  MulChar.map_nonunit _ hunit
                simp [hzero]
          _ = (primeFinset X).card := by simp
          _ ≤ X + 1 := primeFinset_card_le X (by linarith)
      rw [if_pos hmem]
      linarith
    · have hnotmem : ψ ∉ Pset := by simp [Pset, hpr]
      rw [if_neg hnotmem]
      unfold Q
      have h := hCsum M (q * DirichletCharacter.changeLevel hAM ψ) hpr X hX
      simpa [E, primeFinset] using h
  have htri : ‖∑ ψ : DirichletCharacter ℂ A, ψ (-1 : ZMod A) * Q ψ‖ ≤
      ∑ ψ : DirichletCharacter ℂ A, ‖ψ (-1 : ZMod A) * Q ψ‖ := norm_sum_le _ _
  have hterms : ∀ ψ : DirichletCharacter ℂ A,
      ‖ψ (-1 : ZMod A) * Q ψ‖ = ‖Q ψ‖ := by
    intro ψ
    rw [norm_mul, mulChar_norm_neg_one ψ, one_mul]
  have hsumQ : (∑ ψ : DirichletCharacter ℂ A, ‖Q ψ‖) ≤
      ∑ ψ : DirichletCharacter ℂ A,
        (Csum * E + if ψ ∈ Pset then X + 1 else 0) :=
    Finset.sum_le_sum (fun ψ _ => hQbound ψ)
  have hsum_if : (∑ ψ : DirichletCharacter ℂ A,
      (if ψ ∈ Pset then X + 1 else 0)) = (Pset.card : ℝ) * (X + 1) := by
    have h1 : ∀ ψ : DirichletCharacter ℂ A,
        (if ψ ∈ Pset then X + 1 else 0) =
          (if ψ ∈ Pset then (1 : ℝ) else 0) * (X + 1) := by
      intro ψ; split_ifs <;> ring
    simp_rw [h1]
    rw [← Finset.sum_mul]
    have hind : (∑ ψ : DirichletCharacter ℂ A,
        (if ψ ∈ Pset then (1 : ℝ) else 0)) = (Pset.card : ℝ) := by
      have hf : (Finset.univ.filter (fun ψ : DirichletCharacter ℂ A => ψ ∈ Pset)) = Pset := by
        ext ψ
        simp
      rw [Finset.sum_boole, hf]
    rw [hind]
  have hsum_const : (∑ _ψ : DirichletCharacter ℂ A, Csum * E) =
      (A.totient : ℝ) * (Csum * E) := by
    rw [Finset.sum_const, Finset.card_univ, dirichletCard_eq_totient A, nsmul_eq_mul]
  have hsum_all : (∑ ψ : DirichletCharacter ℂ A,
      (Csum * E + if ψ ∈ Pset then X + 1 else 0)) =
      (A.totient : ℝ) * (Csum * E) + (Pset.card : ℝ) * (X + 1) := by
    rw [Finset.sum_add_distrib, hsum_const, hsum_if]
  have hsum_bound : ‖∑ ψ : DirichletCharacter ℂ A, ψ (-1 : ZMod A) * Q ψ‖ ≤
      (X + 1) + (A.totient : ℝ) * (Csum * E) := by
    have hPc : (Pset.card : ℝ) ≤ 1 := by exact_mod_cast hPcard
    have hX1 : 0 ≤ X + 1 := by linarith
    have hprod : (Pset.card : ℝ) * (X + 1) ≤ X + 1 := by
      calc (Pset.card : ℝ) * (X + 1) ≤ 1 * (X + 1) :=
            mul_le_mul_of_nonneg_right hPc hX1
        _ = X + 1 := one_mul _
    calc ‖∑ ψ, ψ (-1 : ZMod A) * Q ψ‖
        ≤ ∑ ψ, ‖ψ (-1 : ZMod A) * Q ψ‖ := htri
      _ = ∑ ψ, ‖Q ψ‖ := by
          apply Finset.sum_congr rfl
          intro ψ hψ
          exact hterms ψ
      _ ≤ ∑ ψ, (Csum * E + if ψ ∈ Pset then X + 1 else 0) := hsumQ
      _ = (A.totient : ℝ) * (Csum * E) + (Pset.card : ℝ) * (X + 1) := hsum_all
      _ ≤ (A.totient : ℝ) * (Csum * E) + (X + 1) := by linarith
      _ = (X + 1) + (A.totient : ℝ) * (Csum * E) := by ring
  rw [hident, norm_mul, norm_inv]
  have hnorm_tot : ‖(A.totient : ℂ)‖ = (A.totient : ℝ) := by
    rw [Complex.norm_natCast]
  rw [hnorm_tot]
  calc ((A.totient : ℝ)⁻¹) * ‖∑ ψ, ψ (-1 : ZMod A) * Q ψ‖
      ≤ ((A.totient : ℝ)⁻¹) * ((X + 1) + (A.totient : ℝ) * (Csum * E)) := by
        apply mul_le_mul_of_nonneg_left hsum_bound
        positivity
    _ = (X + 1) / (A.totient : ℝ) + Csum * E := by
        field_simp [ne_of_gt htot_pos]

end ShuniaWilliams.G2c4

namespace ShuniaWilliams.G2c4

private def TrivialOnKernel {A M : ℕ} (hAM : A ∣ M)
    (q : DirichletCharacter ℂ M) : Prop :=
  ∀ u : (ZMod M)ˣ, ZMod.unitsMap hAM u = 1 → q (u : ZMod M) = 1

private lemma trivialOnKernel_of_twist_eq_one
    {A M : ℕ} [NeZero A] [NeZero M] (hAM : A ∣ M)
    (q : DirichletCharacter ℂ M) (ψ : DirichletCharacter ℂ A)
    (h : q * DirichletCharacter.changeLevel hAM ψ = 1) :
    TrivialOnKernel hAM q := by
  intro u hu
  have hval := congrFun (congrArg DFunLike.coe h) (u : ZMod M)
  change (q * DirichletCharacter.changeLevel hAM ψ) (u : ZMod M) =
      (1 : DirichletCharacter ℂ M) (u : ZMod M) at hval
  rw [MulChar.mul_apply] at hval
  have hcl : (DirichletCharacter.changeLevel hAM ψ) (u : ZMod M) = 1 := by
    have h1 : ((DirichletCharacter.changeLevel hAM ψ).toUnitHom u : ℂˣ) =
        ψ.toUnitHom (ZMod.unitsMap hAM u) := by
      rw [DirichletCharacter.changeLevel_toUnitHom]
      rfl
    have h2 : ψ.toUnitHom (ZMod.unitsMap hAM u) = 1 := by rw [hu]; simp
    have hval2 : (DirichletCharacter.changeLevel hAM ψ) (u : ZMod M) =
        (((DirichletCharacter.changeLevel hAM ψ).toUnitHom u : ℂˣ) : ℂ) :=
      (MulChar.coe_toUnitHom _ u).symm
    rw [hval2, h1, h2]
    simp
  rw [hcl] at hval
  have hone : (1 : DirichletCharacter ℂ M) (u : ZMod M) = 1 :=
    MulChar.one_apply_coe u
  rw [hone] at hval
  simpa using hval

private lemma progression_sum_bound_nontrivial
    {A M : ℕ} [NeZero A] [NeZero M] (hAM : A ∣ M)
    (hA : 0 < A) (Csum : ℝ) (hCsum_nonneg : 0 ≤ Csum)
    (hCsum : ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m), χ ≠ 1 → ∀ x : ℝ, 10 ≤ x →
      ‖∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime, χ p‖ ≤
        Csum * (Real.sqrt x * Real.log (m * x)))
    (q : DirichletCharacter ℂ M) (hq : ¬ TrivialOnKernel hAM q)
    (X : ℝ) (hX : 10 ≤ X) :
    ‖∑ p ∈ progFinset X A, q (p : ZMod M)‖ ≤
      Csum * (Real.sqrt X * Real.log (M * X)) := by
  classical
  let E : ℝ := Real.sqrt X * Real.log (M * X)
  have htot_pos_nat : 0 < A.totient := Nat.totient_pos.mpr hA
  have htot_pos : (0 : ℝ) < (A.totient : ℝ) := by exact_mod_cast htot_pos_nat
  let Q : DirichletCharacter ℂ A → ℂ := fun ψ =>
    ∑ p ∈ primeFinset X, (q * DirichletCharacter.changeLevel hAM ψ) (p : ZMod M)
  have hident := progression_sum_identity hAM q X hA
  have hQbound : ∀ ψ : DirichletCharacter ℂ A, ‖Q ψ‖ ≤ Csum * E := by
    intro ψ
    have hne : q * DirichletCharacter.changeLevel hAM ψ ≠ 1 := by
      intro h
      exact hq (trivialOnKernel_of_twist_eq_one hAM q ψ h)
    unfold Q
    have h := hCsum M (q * DirichletCharacter.changeLevel hAM ψ) hne X hX
    simpa [E, primeFinset] using h
  have htri : ‖∑ ψ : DirichletCharacter ℂ A, ψ (-1 : ZMod A) * Q ψ‖ ≤
      ∑ ψ : DirichletCharacter ℂ A, ‖ψ (-1 : ZMod A) * Q ψ‖ := norm_sum_le _ _
  have hterms : ∀ ψ : DirichletCharacter ℂ A,
      ‖ψ (-1 : ZMod A) * Q ψ‖ = ‖Q ψ‖ := by
    intro ψ
    rw [norm_mul, mulChar_norm_neg_one ψ, one_mul]
  have hsumQ : (∑ ψ : DirichletCharacter ℂ A, ‖Q ψ‖) ≤
      (A.totient : ℝ) * (Csum * E) := by
    calc (∑ ψ : DirichletCharacter ℂ A, ‖Q ψ‖)
        ≤ ∑ _ψ : DirichletCharacter ℂ A, (Csum * E) :=
          Finset.sum_le_sum (fun ψ _ => hQbound ψ)
      _ = (A.totient : ℝ) * (Csum * E) := by
          rw [Finset.sum_const, Finset.card_univ, dirichletCard_eq_totient A, nsmul_eq_mul]
  have hbound : ‖∑ ψ : DirichletCharacter ℂ A, ψ (-1 : ZMod A) * Q ψ‖ ≤
      (A.totient : ℝ) * (Csum * E) := by
    calc ‖∑ ψ, ψ (-1 : ZMod A) * Q ψ‖
        ≤ ∑ ψ, ‖ψ (-1 : ZMod A) * Q ψ‖ := htri
      _ = ∑ ψ, ‖Q ψ‖ := by
          apply Finset.sum_congr rfl
          intro ψ hψ
          exact hterms ψ
      _ ≤ (A.totient : ℝ) * (Csum * E) := hsumQ
  rw [hident, norm_mul, norm_inv]
  have hnorm_tot : ‖(A.totient : ℂ)‖ = (A.totient : ℝ) := by
    rw [Complex.norm_natCast]
  rw [hnorm_tot]
  calc ((A.totient : ℝ)⁻¹) * ‖∑ ψ, ψ (-1 : ZMod A) * Q ψ‖
      ≤ ((A.totient : ℝ)⁻¹) * ((A.totient : ℝ) * (Csum * E)) := by
        apply mul_le_mul_of_nonneg_left hbound
        positivity
    _ = Csum * E := by
        field_simp [ne_of_gt htot_pos]

end ShuniaWilliams.G2c4

namespace ShuniaWilliams.G2c4

private noncomputable def extendHom {G : Type*} [CommGroup G] [Fintype G]
    (H : Subgroup G) (χ : H →* ℂˣ) : G →* ℂˣ :=
  Classical.choose (MonoidHom.domRestrict_surjective (G := G) (M := ℂ) (H := H) χ)

private lemma extendHom_restrict {G : Type*} [CommGroup G] [Fintype G]
    (H : Subgroup G) (χ : H →* ℂˣ) (h : H) :
    extendHom H χ h.1 = χ h := by
  have hspec := Classical.choose_spec
    (MonoidHom.domRestrict_surjective (G := G) (M := ℂ) (H := H) χ)
  have := congrFun (congrArg DFunLike.coe hspec) h
  simpa [extendHom, MonoidHom.domRestrictHom_apply] using this

private noncomputable def extDir (A M : ℕ) [NeZero M] (hAM : A ∣ M)
    (H : Subgroup (ZMod M)ˣ) (χ : H →* ℂˣ) : DirichletCharacter ℂ M :=
  MulChar.ofUnitHom (extendHom H χ)

private lemma extDir_apply_unit (A M : ℕ) [NeZero M] (hAM : A ∣ M)
    (H : Subgroup (ZMod M)ˣ) (χ : H →* ℂˣ) (h : H) :
    extDir A M hAM H χ (h.1 : ZMod M) = ((χ h : ℂˣ) : ℂ) := by
  unfold extDir
  rw [MulChar.ofUnitHom_coe]
  rw [extendHom_restrict]

end ShuniaWilliams.G2c4

namespace ShuniaWilliams.G2c4

private lemma kernel_relIndex_le_two
    {A M : ℕ} [NeZero A] [NeZero M] (hAM : A ∣ M) :
    ((⊥ : Subgroup (ZMod A)ˣ).comap (ZMod.unitsMap hAM)).relIndex
      ((Subgroup.closure ({(-1 : (ZMod A)ˣ)} : Set (ZMod A)ˣ)).comap
        (ZMod.unitsMap hAM)) ≤ 2 := by
  classical
  let f : (ZMod M)ˣ →* (ZMod A)ˣ := ZMod.unitsMap hAM
  let C : Subgroup (ZMod A)ˣ := Subgroup.closure ({(-1 : (ZMod A)ˣ)} : Set (ZMod A)ˣ)
  have hsurj : Function.Surjective f := ZMod.unitsMap_surjective hAM
  have hfr : f.range = ⊤ := MonoidHom.range_eq_top.mpr hsurj
  have hCrange : C ≤ f.range := by rw [hfr]; exact le_top
  have hmap : Subgroup.map f (Subgroup.comap f C) = C :=
    Subgroup.map_comap_eq_self hCrange
  calc ((⊥ : Subgroup (ZMod A)ˣ).comap f).relIndex (C.comap f)
      = (⊥ : Subgroup (ZMod A)ˣ).relIndex (Subgroup.map f (C.comap f)) := by
          rw [Subgroup.relIndex_comap]
    _ = (⊥ : Subgroup (ZMod A)ˣ).relIndex C := by rw [hmap]
    _ = Nat.card C := Subgroup.relIndex_bot_left C
    _ = orderOf (-1 : (ZMod A)ˣ) := by
          rw [show C = Subgroup.zpowers (-1 : (ZMod A)ˣ) from
            (Subgroup.zpowers_eq_closure (-1 : (ZMod A)ˣ)).symm, Nat.card_zpowers]
    _ ≤ 2 := by
          have hdvd : orderOf (-1 : (ZMod A)ˣ) ∣ 2 :=
            orderOf_dvd_iff_pow_eq_one.mpr (by simp)
          exact Nat.le_of_dvd (by norm_num) hdvd

private lemma trivK_subtype_card_le_two
    {A M : ℕ} [NeZero A] [NeZero M] (hAM : A ∣ M)
    (H : Subgroup (ZMod M)ˣ)
    (hHdef : H = (Subgroup.closure ({(-1 : (ZMod A)ˣ)} : Set (ZMod A)ˣ)).comap
      (ZMod.unitsMap hAM)) :
    let H0 : Subgroup (ZMod M)ˣ :=
      (⊥ : Subgroup (ZMod A)ˣ).comap (ZMod.unitsMap hAM)
    let K : Subgroup H := H0.subgroupOf H
    Nat.card {η : ↥H →* ℂˣ // ∀ k : K, η k.1 = 1} ≤ 2 := by
  classical
  let H0 : Subgroup (ZMod M)ˣ :=
    (⊥ : Subgroup (ZMod A)ˣ).comap (ZMod.unitsMap hAM)
  let K : Subgroup H := H0.subgroupOf H
  -- duality subgroup
  let Φ : Subgroup (↥H →* ℂˣ) :=
    OrderDual.ofDual ((CommGroup.subgroupOrderIsoSubgroupMonoidHom ↥H ℂ) K)
  have hcardΦ : Nat.card Φ = Nat.card (↥H ⧸ K) :=
    CommGroup.card_subgroupOrderIsoSubgroupMonoidHom ℂ K
  have hcardQ : Nat.card (↥H ⧸ K) = K.index := (Subgroup.index_eq_card K).symm
  have hKindex : K.index = H0.relIndex H := rfl
  have hrel := kernel_relIndex_le_two (A := A) (M := M) hAM
  have hHdef' : H = (Subgroup.closure ({(-1 : (ZMod A)ˣ)} : Set (ZMod A)ˣ)).comap
      (ZMod.unitsMap hAM) := hHdef
  have hrel' : H0.relIndex H ≤ 2 := by
    subst hHdef'
    exact hrel
  have hΦle : Nat.card Φ ≤ 2 := by
    rw [hcardΦ, hcardQ, hKindex]
    exact hrel'
  let e : {η : ↥H →* ℂˣ // ∀ k : K, η k.1 = 1} ≃ Φ := {
    toFun := fun η => ⟨η.1, by
      rw [CommGroup.mem_subgroupOrderIsoSubgroupMonoidHom_iff ℂ K]
      intro g hg
      exact η.2 ⟨g, hg⟩⟩
    invFun := fun η => ⟨η.1, by
      have hmem := (CommGroup.mem_subgroupOrderIsoSubgroupMonoidHom_iff ℂ K η.1).mp η.2
      intro k
      exact hmem k.1 k.2⟩
    left_inv := by intro η; rfl
    right_inv := by intro η; rfl }
  have hcard := Nat.card_congr e
  exact le_trans (le_of_eq hcard) hΦle

end ShuniaWilliams.G2c4

namespace ShuniaWilliams.G2c4

private lemma extDir_injective (A M : ℕ) [NeZero M] (hAM : A ∣ M)
    (H : Subgroup (ZMod M)ˣ) :
    Function.Injective (extDir A M hAM H) := by
  intro χ1 χ2 h
  ext h'
  have hval := congrFun (congrArg DFunLike.coe h) (h'.1 : ZMod M)
  change extDir A M hAM H χ1 (h'.1 : ZMod M) =
    extDir A M hAM H χ2 (h'.1 : ZMod M) at hval
  rw [extDir_apply_unit A M hAM H χ1 h', extDir_apply_unit A M hAM H χ2 h'] at hval
  exact hval

private lemma extDir_apply_nat_coprime (A M : ℕ) [NeZero M] (hAM : A ∣ M)
    (H : Subgroup (ZMod M)ˣ) (χ : H →* ℂˣ) (p : ℕ)
    (hcop : Nat.Coprime p M)
    (hpH : ZMod.unitOfCoprime p hcop ∈ H) :
    extDir A M hAM H χ (p : ZMod M) =
      ((χ ⟨ZMod.unitOfCoprime p hcop, hpH⟩ : ℂˣ) : ℂ) := by
  have hval : (p : ZMod M) = (ZMod.unitOfCoprime p hcop : ZMod M) := by
    rw [ZMod.coe_unitOfCoprime]
  rw [hval]
  exact extDir_apply_unit A M hAM H χ ⟨ZMod.unitOfCoprime p hcop, hpH⟩

private lemma agree_of_trivialOnKernel_twist
    {A M : ℕ} [NeZero A] [NeZero M] (hAM : A ∣ M)
    (H : Subgroup (ZMod M)ˣ) (hH0H : (⊥ : Subgroup (ZMod A)ˣ).comap
      (ZMod.unitsMap hAM) ≤ H)
    (χ χ' : H →* ℂˣ)
    (hq : TrivialOnKernel hAM
      (extDir A M hAM H χ * (extDir A M hAM H χ')⁻¹))
    (k : ((⊥ : Subgroup (ZMod A)ˣ).comap (ZMod.unitsMap hAM)).subgroupOf H) :
    χ k.1 = χ' k.1 := by
  have hval := hq k.1.1 k.2
  rw [MulChar.mul_apply, MulChar.inv_apply_eq_inv'] at hval
  rw [extDir_apply_unit A M hAM H χ k.1,
    extDir_apply_unit A M hAM H χ' k.1] at hval
  have hnz : (((χ' k.1 : ℂˣ) : ℂ)) ≠ 0 := Units.ne_zero (χ' k.1)
  have heq : (((χ k.1 : ℂˣ) : ℂ)) = (((χ' k.1 : ℂˣ) : ℂ)) :=
    (mul_inv_eq_one₀ hnz).mp hval
  exact Units.ext heq

private lemma trivialOnKernel_twist_of_agree
    {A M : ℕ} [NeZero A] [NeZero M] (hAM : A ∣ M)
    (H : Subgroup (ZMod M)ˣ) (hH0H : (⊥ : Subgroup (ZMod A)ˣ).comap
      (ZMod.unitsMap hAM) ≤ H)
    (χ χ' : H →* ℂˣ)
    (hagree : ∀ k : ((⊥ : Subgroup (ZMod A)ˣ).comap
      (ZMod.unitsMap hAM)).subgroupOf H, χ k.1 = χ' k.1) :
    TrivialOnKernel hAM
      (extDir A M hAM H χ * (extDir A M hAM H χ')⁻¹) := by
  intro u hu
  have huH0 : u ∈ (⊥ : Subgroup (ZMod A)ˣ).comap (ZMod.unitsMap hAM) := hu
  have huH : u ∈ H := hH0H huH0
  let h : H := ⟨u, huH⟩
  have hk : χ h = χ' h := hagree ⟨h, huH0⟩
  rw [MulChar.mul_apply, MulChar.inv_apply_eq_inv']
  rw [extDir_apply_unit A M hAM H χ h, extDir_apply_unit A M hAM H χ' h]
  have hkℂ : (((χ h : ℂˣ) : ℂ)) = (((χ' h : ℂˣ) : ℂ)) := by rw [hk]
  rw [hkℂ]
  exact mul_inv_cancel₀ (Units.ne_zero (χ' h))

end ShuniaWilliams.G2c4

namespace ShuniaWilliams.G2c4

private lemma kernel_twist_pairs_card_le
    {A M : ℕ} [NeZero A] [NeZero M] (hAM : A ∣ M)
    (H : Subgroup (ZMod M)ˣ)
    (hHdef : H = (Subgroup.closure ({(-1 : (ZMod A)ˣ)} : Set (ZMod A)ˣ)).comap
      (ZMod.unitsMap hAM))
    (C : Finset (H →* ℂˣ)) :
    ((C.product C).filter (fun pr : (H →* ℂˣ) × (H →* ℂˣ) =>
      TrivialOnKernel hAM
        (extDir A M hAM H pr.1 * (extDir A M hAM H pr.2)⁻¹))).card ≤
      2 * C.card := by
  classical
  let H0 : Subgroup (ZMod M)ˣ :=
    (⊥ : Subgroup (ZMod A)ˣ).comap (ZMod.unitsMap hAM)
  have hH0H : H0 ≤ H := by
    rw [hHdef]
    exact Subgroup.comap_mono bot_le
  let K : Subgroup H := H0.subgroupOf H
  let Pairs : Finset ((H →* ℂˣ) × (H →* ℂˣ)) :=
    (C.product C).filter (fun pr : (H →* ℂˣ) × (H →* ℂˣ) =>
      TrivialOnKernel hAM
        (extDir A M hAM H pr.1 * (extDir A M hAM H pr.2)⁻¹))
  -- Fintype for characters of H and for trivial-on-K characters
  haveI : Fintype (H →* ℂˣ) := Fintype.ofFinite _
  let TrivK := {η : H →* ℂˣ // ∀ k : K, η k.1 = 1}
  haveI : Fintype TrivK := Fintype.ofFinite _
  let Target : Finset ((H →* ℂˣ) × TrivK) :=
    C.product (Finset.univ : Finset TrivK)
  let f : ↥Pairs → ↥Target := fun pr =>
    let χ := pr.1.1
    let χ' := pr.1.2
    have hmem : pr.1 ∈ C.product C := (Finset.mem_filter.mp pr.2).1
    have hq : TrivialOnKernel hAM
        (extDir A M hAM H χ * (extDir A M hAM H χ')⁻¹) :=
      (Finset.mem_filter.mp pr.2).2
    have hχ : χ ∈ C := (Finset.mem_product.mp hmem).1
    have hχ' : χ' ∈ C := (Finset.mem_product.mp hmem).2
    have htriv : ∀ k : K, (χ * χ'⁻¹) k.1 = 1 := by
      intro k
      have hagree := agree_of_trivialOnKernel_twist (A := A) (M := M) hAM H hH0H
        χ χ' hq k
      have hmul : (χ * χ'⁻¹) k.1 = χ k.1 * (χ' k.1)⁻¹ := by
        change (χ * χ'⁻¹) k.1 = χ k.1 * (χ' k.1)⁻¹
        rfl
      rw [hmul, hagree]
      exact mul_inv_cancel (χ' k.1)
    ⟨(χ, ⟨χ * χ'⁻¹, htriv⟩), by
      apply Finset.mem_product.mpr
      exact ⟨hχ, Finset.mem_univ _⟩⟩
  have hfinj : Function.Injective f := by
    intro p1 p2 h
    apply Subtype.ext
    have hval := congrArg Subtype.val h
    have h1 : p1.1.1 = p2.1.1 := by
      have hh := congrArg (fun z : (H →* ℂˣ) × TrivK => z.1) hval
      simpa [f] using hh
    have h2sub := congrArg (fun z : (H →* ℂˣ) × TrivK => (z.2 : H →* ℂˣ)) hval
    have h2 : p1.1.1 * (p1.1.2)⁻¹ = p2.1.1 * (p2.1.2)⁻¹ := by
      simpa [f] using h2sub
    have h2' : p2.1.1 * (p1.1.2)⁻¹ = p2.1.1 * (p2.1.2)⁻¹ := by
      rwa [h1] at h2
    have hinv : (p1.1.2)⁻¹ = (p2.1.2)⁻¹ := mul_left_cancel h2'
    have h12 : p1.1.2 = p2.1.2 := inv_injective hinv
    exact Prod.ext h1 h12
  have hcardle : Pairs.card ≤ Target.card :=
    Finset.card_le_card_of_injective (f := f) hfinj
  have hTargetcard : Target.card = C.card * (Finset.univ : Finset TrivK).card :=
    Finset.card_product C Finset.univ
  have hTrivcard : (Finset.univ : Finset TrivK).card ≤ 2 := by
    rw [Finset.card_univ]
    have hnat : Nat.card TrivK ≤ 2 := by
      simpa [TrivK, K, H0] using trivK_subtype_card_le_two (A := A) (M := M) hAM H hHdef
    rwa [Nat.card_eq_fintype_card] at hnat
  calc Pairs.card ≤ Target.card := hcardle
    _ = C.card * (Finset.univ : Finset TrivK).card := hTargetcard
    _ ≤ C.card * 2 := Nat.mul_le_mul_left C.card hTrivcard
    _ = 2 * C.card := Nat.mul_comm _ _

end ShuniaWilliams.G2c4

namespace ShuniaWilliams.G2c4

private lemma re_ge_one_sub_norm_sub_one {z : ℂ} (hz : ‖z‖ = 1) :
    1 - ‖(1 : ℂ) - z‖ ≤ z.re := by
  have h1 : ‖(1 : ℂ) - z‖ ≤ 2 := by
    calc ‖(1 : ℂ) - z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_sub_le 1 z
      _ = 2 := by rw [norm_one, hz]; norm_num
  have hnn : 0 ≤ ‖(1 : ℂ) - z‖ := norm_nonneg _
  have hsq : ‖(1 : ℂ) - z‖ ^ 2 = 2 - 2 * z.re := by
    rw [← Complex.normSq_eq_norm_sq]
    have hzsq : Complex.normSq z = 1 := by
      rw [Complex.normSq_eq_norm_sq, hz]; norm_num
    have hcalc := Complex.normSq_sub (1 : ℂ) z
    rw [hcalc, hzsq]
    norm_num
  have hsq_le : ‖(1 : ℂ) - z‖ ^ 2 ≤ 2 * ‖(1 : ℂ) - z‖ := by nlinarith
  nlinarith

private lemma normSq_sum_extDir_expand
    {A M : ℕ} [NeZero A] [NeZero M] (hAM : A ∣ M)
    (H : Subgroup (ZMod M)ˣ) (C : Finset (H →* ℂˣ)) (p : ℕ) :
    ((‖∑ χ ∈ C, extDir A M hAM H χ (p : ZMod M)‖ ^ 2 : ℝ) : ℂ) =
      ∑ χ ∈ C, ∑ χ' ∈ C,
        (extDir A M hAM H χ * (extDir A M hAM H χ')⁻¹) (p : ZMod M) := by
  classical
  let Cdir : Finset (DirichletCharacter ℂ M) := C.image (extDir A M hAM H)
  have hinj : Function.Injective (extDir A M hAM H) := extDir_injective A M hAM H
  have hsum_eq : (∑ χ ∈ Cdir, χ (p : ZMod M)) =
      ∑ χ ∈ C, extDir A M hAM H χ (p : ZMod M) := by
    unfold Cdir
    rw [Finset.sum_image]
    intro a ha b hb h
    exact hinj h
  rw [← hsum_eq]
  rw [sum_char_normSq_expand Cdir p]
  change (∑ χ ∈ C.image (extDir A M hAM H), ∑ χ' ∈ C.image (extDir A M hAM H),
      (χ * χ'⁻¹) (p : ZMod M)) =
    ∑ χ ∈ C, ∑ χ' ∈ C,
      (extDir A M hAM H χ * (extDir A M hAM H χ')⁻¹) (p : ZMod M)
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro χ hχ
    rw [Finset.sum_image]
    · intro a ha b hb h
      exact hinj h
  · intro a ha b hb h
    exact hinj h

private theorem character_list_bound
    {A M : ℕ} [NeZero A] [NeZero M] (hAM : A ∣ M) (hA : 0 < A)
    (H : Subgroup (ZMod M)ˣ)
    (hHdef : H = (Subgroup.closure ({(-1 : (ZMod A)ˣ)} : Set (ZMod A)ˣ)).comap
      (ZMod.unitsMap hAM))
    (X r0 : ℝ) (hX : 10 ≤ X) (hr0nonneg : 0 ≤ r0) (hr0lt : r0 < 1)
    (Csum : ℝ) (hCsum_nonneg : 0 ≤ Csum)
    (hCsum : ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m), χ ≠ 1 → ∀ x : ℝ, 10 ≤ x →
      ‖∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime, χ p‖ ≤
        Csum * (Real.sqrt x * Real.log (m * x)))
    (T : Finset ℕ) (hTprog : T ⊆ progFinset X A)
    (N : ℕ) (hNpos_nat : 0 < N) (hTcard : 0 < T.card) (hTN : (N : ℝ) ≤ 2 * (T.card : ℝ))
    (hTcop : ∀ p ∈ T, Nat.Coprime p M)
    (hTH : ∀ p (hp : p ∈ T), ZMod.unitOfCoprime p (hTcop p hp) ∈ H)
    (C : Finset (H →* ℂˣ))
    (hCnorm : ∀ χ ∈ C, T.sum (fun p =>
      if h : p ∈ T then
        ‖(1 : ℂ) - ((χ (⟨ZMod.unitOfCoprime p (hTcop p h), hTH p h⟩ : H) : ℂˣ) : ℂ)‖
      else 0) ≤ (T.card : ℝ) * r0)
    (hsmallE : 3 * Csum * (Real.sqrt X * Real.log (M * X)) ≤
      (T.card : ℝ) * (1 - r0) ^ 2 / 2) :
    (C.card : ℝ) ≤
      (16 / (1 - r0) ^ 2) * X / ((A.totient : ℝ) * (N : ℝ)) := by
  classical
  let E : ℝ := Real.sqrt X * Real.log (M * X)
  let j : ℕ := C.card
  have hE_nonneg : 0 ≤ E := by
    unfold E
    have hlogX : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
    have hlogMX : 0 ≤ Real.log (M * X) := by
      apply Real.log_nonneg
      have hM : (1 : ℝ) ≤ (M : ℝ) := by
        exact_mod_cast (Nat.succ_le_of_lt (NeZero.pos M))
      nlinarith
    positivity
  have hCE_nonneg : 0 ≤ Csum * E := mul_nonneg hCsum_nonneg hE_nonneg
  by_cases hj0 : j = 0
  · have hzero : (C.card : ℝ) = 0 := by simp [j, hj0]
    rw [hzero]
    apply div_nonneg
    · apply mul_nonneg
      · apply div_nonneg
        · positivity
        · positivity
      · linarith
    · positivity
  have hjpos_nat : 0 < j := Nat.pos_of_ne_zero hj0
  have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hjpos_nat
  have hTpos : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast hTcard
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos_nat
  have h1rpos : 0 < 1 - r0 := by linarith
  have h1rsqpos : 0 < (1 - r0) ^ 2 := by positivity
  have hXpos : 0 < X := by linarith
  let ut : ∀ p, p ∈ T → (ZMod M)ˣ := fun p hp => ZMod.unitOfCoprime p (hTcop p hp)
  let χval : (H →* ℂˣ) → ∀ p, p ∈ T → ℂ := fun χ p hp =>
    ((χ (⟨ut p hp, hTH p hp⟩ : H) : ℂˣ) : ℂ)
  let nrm : (H →* ℂˣ) → ℕ → ℝ := fun χ p =>
    if h : p ∈ T then ‖(1 : ℂ) - χval χ p h‖ else 0
  let Zall : ℕ → ℂ := fun p =>
    ∑ χ ∈ C, extDir A M hAM H χ (p : ZMod M)
  have hZ_T : ∀ p (hp : p ∈ T), Zall p = ∑ χ ∈ C, χval χ p hp := by
    intro p hp
    unfold Zall
    apply Finset.sum_congr rfl
    intro χ hχ
    unfold χval ut
    rw [extDir_apply_nat_coprime A M hAM H χ p (hTcop p hp) (hTH p hp)]
  have hreal_each : ∀ χ ∈ C, (T.card : ℝ) * (1 - r0) ≤
      T.sum (fun p => if h : p ∈ T then (χval χ p h).re else 0) := by
    intro χ hχ
    have hpoint : ∀ p (hp : p ∈ T), 1 - nrm χ p ≤ (χval χ p hp).re := by
      intro p hp
      have hz : ‖χval χ p hp‖ = 1 := by
        unfold χval
        exact char_norm_eq_one (D := H) χ ⟨ut p hp, hTH p hp⟩
      have h := re_ge_one_sub_norm_sub_one hz
      simpa [nrm, hp] using h
    have hsum_le : T.sum (fun p => if h : p ∈ T then (1 - nrm χ p) else 0) ≤
        T.sum (fun p => if h : p ∈ T then (χval χ p h).re else 0) := by
      apply Finset.sum_le_sum
      intro p hp
      rw [dif_pos hp, dif_pos hp]
      exact hpoint p hp
    have hsum_left : T.sum (fun p => if h : p ∈ T then (1 - nrm χ p) else 0) =
        (T.card : ℝ) - T.sum (nrm χ) := by
      have h1 : ∀ p, (if h : p ∈ T then (1 - nrm χ p) else 0) =
          (if h : p ∈ T then (1 : ℝ) else 0) - nrm χ p := by
        intro p
        by_cases hp : p ∈ T <;> simp [hp, nrm]
      simp_rw [h1]
      rw [Finset.sum_sub_distrib]
      have hind : T.sum (fun p => if h : p ∈ T then (1 : ℝ) else 0) = (T.card : ℝ) := by
        have : T.sum (fun p => if h : p ∈ T then (1 : ℝ) else 0) =
            T.sum (fun _ : ℕ => (1 : ℝ)) := by
          apply Finset.sum_congr rfl
          intro p hp
          rw [dif_pos hp]
        rw [this, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hind]
    have hsum_nrm := hCnorm χ hχ
    have hfinal := hsum_le
    rw [hsum_left] at hfinal
    have : (T.card : ℝ) - (T.card : ℝ) * r0 = (T.card : ℝ) * (1 - r0) := by ring
    linarith
  have hReZ : T.sum (fun p => if h : p ∈ T then (Zall p).re else 0) =
      ∑ χ ∈ C, T.sum (fun p => if h : p ∈ T then (χval χ p h).re else 0) := by
    have hpoint : ∀ p (hp : p ∈ T),
        (if h : p ∈ T then (Zall p).re else 0) =
          ∑ χ ∈ C, (if h : p ∈ T then (χval χ p h).re else 0) := by
      intro p hp
      rw [dif_pos hp]
      rw [hZ_T p hp]
      have hre_sum : (∑ χ ∈ C, χval χ p hp).re =
          ∑ χ ∈ C, (χval χ p hp).re := by
        simpa using (Complex.re_sum C (fun χ => χval χ p hp))
      rw [hre_sum]
      apply Finset.sum_congr rfl
      intro χ hχ
      rw [dif_pos hp]
    calc T.sum (fun p => if h : p ∈ T then (Zall p).re else 0)
        = T.sum (fun p => ∑ χ ∈ C, (if h : p ∈ T then (χval χ p h).re else 0)) := by
          apply Finset.sum_congr rfl
          intro p hp
          exact hpoint p hp
      _ = ∑ χ ∈ C, T.sum (fun p => if h : p ∈ T then (χval χ p h).re else 0) := by
          rw [Finset.sum_comm]
  have hReZ_ge : (T.card : ℝ) * (j : ℝ) * (1 - r0) ≤
      T.sum (fun p => if h : p ∈ T then (Zall p).re else 0) := by
    rw [hReZ]
    calc (T.card : ℝ) * (j : ℝ) * (1 - r0)
        = ∑ _χ ∈ C, ((T.card : ℝ) * (1 - r0)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          simp [j]
          ring
      _ ≤ ∑ χ ∈ C, T.sum (fun p =>
            if h : p ∈ T then (χval χ p h).re else 0) :=
          Finset.sum_le_sum (fun χ hχ => hreal_each χ hχ)
  -- Cauchy-Schwarz and quadratic norm bound
  let Norm1 : ℝ := T.sum (fun p => if h : p ∈ T then ‖Zall p‖ else 0)
  let Q : ℝ := T.sum (fun p => if h : p ∈ T then ‖Zall p‖ ^ 2 else 0)
  have hRe_le_Norm1 : T.sum (fun p => if h : p ∈ T then (Zall p).re else 0) ≤ Norm1 := by
    apply Finset.sum_le_sum
    intro p hp
    by_cases hpT : p ∈ T
    · rw [dif_pos hpT, dif_pos hpT]
      exact Complex.re_le_norm (Zall p)
    · simp [hpT]
  have hQ_nonneg : 0 ≤ Q := by
    unfold Q
    apply Finset.sum_nonneg
    intro p hp
    split_ifs <;> positivity
  have hNorm1_sq : Norm1 ^ 2 ≤ (T.card : ℝ) * Q := by
    have hcs := sq_sum_le_card_mul_sum_sq (s := T)
      (f := fun p => if h : p ∈ T then ‖Zall p‖ else 0)
    have hls : (∑ x ∈ T, (if h : x ∈ T then ‖Zall x‖ else 0) ^ 2) =
        ∑ x ∈ T, ‖Zall x‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [dif_pos hx]
    have hQeq : (∑ x ∈ T, ‖Zall x‖ ^ 2) = Q := by
      unfold Q
      apply Finset.sum_congr rfl
      intro x hx
      rw [dif_pos hx]
    have hNorm1_eq : (∑ x ∈ T, (if h : x ∈ T then ‖Zall x‖ else 0)) = Norm1 := rfl
    rw [hls, hQeq, hNorm1_eq] at hcs
    exact hcs
  have hA_nonneg : 0 ≤ (T.card : ℝ) * (j : ℝ) * (1 - r0) := by
    have : 0 ≤ (1 - r0) := le_of_lt h1rpos
    positivity
  have hLower_sq : ((T.card : ℝ) * (j : ℝ) * (1 - r0)) ^ 2 ≤
      (T.card : ℝ) * Q := by
    have h1 : ((T.card : ℝ) * (j : ℝ) * (1 - r0)) ^ 2 ≤ Norm1 ^ 2 := by
      apply pow_le_pow_left₀ hA_nonneg
      exact le_trans hReZ_ge hRe_le_Norm1
    exact le_trans h1 hNorm1_sq
  have hQ_lower : (T.card : ℝ) * (j : ℝ) ^ 2 * (1 - r0) ^ 2 ≤ Q := by
    have hexp : ((T.card : ℝ) * (j : ℝ) * (1 - r0)) ^ 2 =
        (T.card : ℝ) * ((T.card : ℝ) * (j : ℝ) ^ 2 * (1 - r0) ^ 2) := by ring
    rw [hexp] at hLower_sq
    exact le_of_mul_le_mul_left hLower_sq hTpos
  -- Upper bound Q by progression norm sum
  have hQ_le_prog : Q ≤ ∑ p ∈ progFinset X A, ‖Zall p‖ ^ 2 := by
    have hQeq : Q = ∑ p ∈ T, ‖Zall p‖ ^ 2 := by
      unfold Q
      apply Finset.sum_congr rfl
      intro p hp
      rw [dif_pos hp]
    rw [hQeq]
    apply Finset.sum_le_sum_of_subset_of_nonneg hTprog
    intro p hp hnot
    positivity
  -- Expand the progression sum
  let Qprog : ℝ := ∑ p ∈ progFinset X A, ‖Zall p‖ ^ 2
  have hQprog_nonneg : 0 ≤ Qprog := by
    unfold Qprog; exact Finset.sum_nonneg (fun p hp => sq_nonneg _)
  have hcomplex_eq : ((Qprog : ℝ) : ℂ) =
      ∑ χ ∈ C, ∑ χ' ∈ C,
        ∑ p ∈ progFinset X A,
          (extDir A M hAM H χ * (extDir A M hAM H χ')⁻¹) (p : ZMod M) := by
    have h1 : ((Qprog : ℝ) : ℂ) =
        ∑ p ∈ progFinset X A,
          ((‖∑ χ ∈ C, extDir A M hAM H χ (p : ZMod M)‖ ^ 2 : ℝ) : ℂ) := by
      unfold Qprog Zall
      push_cast
      rfl
    rw [h1]
    have hstep : (∑ p ∈ progFinset X A,
        ((‖∑ χ ∈ C, extDir A M hAM H χ (p : ZMod M)‖ ^ 2 : ℝ) : ℂ)) =
        ∑ p ∈ progFinset X A, ∑ χ ∈ C, ∑ χ' ∈ C,
          (extDir A M hAM H χ * (extDir A M hAM H χ')⁻¹) (p : ZMod M) := by
      apply Finset.sum_congr rfl
      intro p hp
      exact normSq_sum_extDir_expand hAM H C p
    rw [hstep]
    calc ∑ p ∈ progFinset X A, ∑ χ ∈ C, ∑ χ' ∈ C,
            (extDir A M hAM H χ * (extDir A M hAM H χ')⁻¹) (p : ZMod M)
        = ∑ χ ∈ C, ∑ p ∈ progFinset X A, ∑ χ' ∈ C,
            (extDir A M hAM H χ * (extDir A M hAM H χ')⁻¹) (p : ZMod M) :=
          Finset.sum_comm
      _ = ∑ χ ∈ C, ∑ χ' ∈ C, ∑ p ∈ progFinset X A,
            (extDir A M hAM H χ * (extDir A M hAM H χ')⁻¹) (p : ZMod M) := by
          apply Finset.sum_congr rfl
          intro χ hχ
          rw [Finset.sum_comm]
  have hQprog_norm_le : Qprog ≤
      ∑ χ ∈ C, ∑ χ' ∈ C,
        ‖∑ p ∈ progFinset X A,
          (extDir A M hAM H χ * (extDir A M hAM H χ')⁻¹) (p : ZMod M)‖ := by
    have hnorm : Qprog = ‖((Qprog : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hQprog_nonneg]
    rw [hnorm, hcomplex_eq]
    calc ‖∑ χ ∈ C, ∑ χ' ∈ C, ∑ p ∈ progFinset X A,
          (extDir A M hAM H χ * (extDir A M hAM H χ')⁻¹) (p : ZMod M)‖
        ≤ ∑ χ ∈ C, ‖∑ χ' ∈ C, ∑ p ∈ progFinset X A,
          (extDir A M hAM H χ * (extDir A M hAM H χ')⁻¹) (p : ZMod M)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ χ ∈ C, ∑ χ' ∈ C, ‖∑ p ∈ progFinset X A,
          (extDir A M hAM H χ * (extDir A M hAM H χ')⁻¹) (p : ZMod M)‖ := by
          apply Finset.sum_le_sum
          intro χ hχ
          exact norm_sum_le _ _
  -- pair bounds
  let BadPairs : Finset ((H →* ℂˣ) × (H →* ℂˣ)) :=
    (C.product C).filter (fun pr =>
      TrivialOnKernel hAM
        (extDir A M hAM H pr.1 * (extDir A M hAM H pr.2)⁻¹))
  have hBad_card : (BadPairs.card : ℝ) ≤ 2 * (j : ℝ) := by
    have h := kernel_twist_pairs_card_le (A := A) (M := M) hAM H hHdef C
    have hnat : BadPairs.card ≤ 2 * C.card := by simpa [BadPairs] using h
    have hcast : (BadPairs.card : ℝ) ≤ (2 * C.card : ℕ) := by exact_mod_cast hnat
    simpa [j] using hcast
  have hpair_each : ∀ pr ∈ C.product C,
      ‖∑ p ∈ progFinset X A,
        (extDir A M hAM H pr.1 * (extDir A M hAM H pr.2)⁻¹) (p : ZMod M)‖ ≤
        (if pr ∈ BadPairs then (X + 1) / (A.totient : ℝ) else 0) + Csum * E := by
    intro pr hpr
    by_cases hbad : TrivialOnKernel hAM
        (extDir A M hAM H pr.1 * (extDir A M hAM H pr.2)⁻¹)
    · have hmem : pr ∈ BadPairs := by
        simp only [BadPairs, Finset.mem_filter, Finset.mem_product]
        exact ⟨hpr, hbad⟩
      rw [if_pos hmem]
      have hbound := progression_sum_bound (A := A) (M := M) hAM hA
        Csum hCsum_nonneg hCsum
        (extDir A M hAM H pr.1 * (extDir A M hAM H pr.2)⁻¹) X hX
      simpa [E] using hbound
    · have hnotmem : pr ∉ BadPairs := by
        simp only [BadPairs, Finset.mem_filter, Finset.mem_product]
        intro hcon
        exact hbad hcon.2
      rw [if_neg hnotmem, zero_add]
      have hbound := progression_sum_bound_nontrivial (A := A) (M := M) hAM hA
        Csum hCsum_nonneg hCsum
        (extDir A M hAM H pr.1 * (extDir A M hAM H pr.2)⁻¹) hbad X hX
      simpa [E] using hbound
  have hpair_sum_le : (∑ χ ∈ C, ∑ χ' ∈ C,
      ‖∑ p ∈ progFinset X A,
        (extDir A M hAM H χ * (extDir A M hAM H χ')⁻¹) (p : ZMod M)‖) ≤
      2 * (j : ℝ) * ((X + 1) / (A.totient : ℝ)) +
        (j : ℝ) ^ 2 * (Csum * E) := by
    have hsum_prod : (∑ χ ∈ C, ∑ χ' ∈ C,
        ‖∑ p ∈ progFinset X A,
          (extDir A M hAM H χ * (extDir A M hAM H χ')⁻¹) (p : ZMod M)‖) =
        ∑ pr ∈ C.product C, ‖∑ p ∈ progFinset X A,
          (extDir A M hAM H pr.1 * (extDir A M hAM H pr.2)⁻¹) (p : ZMod M)‖ :=
      (Finset.sum_product' C C (fun χ χ' =>
        ‖∑ p ∈ progFinset X A,
          (extDir A M hAM H χ * (extDir A M hAM H χ')⁻¹) (p : ZMod M)‖)).symm
    rw [hsum_prod]
    have h1 := Finset.sum_le_sum (fun pr hpr => hpair_each pr hpr)
    have hsum_if : (∑ pr ∈ C.product C,
        (if pr ∈ BadPairs then (X + 1) / (A.totient : ℝ) else 0)) =
        (BadPairs.card : ℝ) * ((X + 1) / (A.totient : ℝ)) := by
      have hfilter : (C.product C).filter (fun pr => pr ∈ BadPairs) = BadPairs := by
        ext pr
        simp only [Finset.mem_filter]
        constructor
        · intro h; exact h.2
        · intro h; exact ⟨Finset.filter_subset _ _ h, h⟩
      have h2 : ∀ pr : (H →* ℂˣ) × (H →* ℂˣ),
          (if pr ∈ BadPairs then (X + 1) / (A.totient : ℝ) else 0) =
          (if pr ∈ BadPairs then (1 : ℝ) else 0) * ((X + 1) / (A.totient : ℝ)) := by
        intro pr; split_ifs <;> ring
      calc (∑ pr ∈ C.product C,
            (if pr ∈ BadPairs then (X + 1) / (A.totient : ℝ) else 0))
          = ∑ pr ∈ C.product C,
            (if pr ∈ BadPairs then (1 : ℝ) else 0) * ((X + 1) / (A.totient : ℝ)) := by
              apply Finset.sum_congr rfl
              intro pr hpr
              exact h2 pr
        _ = (∑ pr ∈ C.product C,
              (if pr ∈ BadPairs then (1 : ℝ) else 0)) * ((X + 1) / (A.totient : ℝ)) := by
              rw [Finset.sum_mul]
        _ = (BadPairs.card : ℝ) * ((X + 1) / (A.totient : ℝ)) := by
              congr 1
              have hsum1 : (∑ pr ∈ C.product C,
                  (if pr ∈ BadPairs then (1 : ℝ) else 0)) =
                  (((C.product C).filter (fun pr => pr ∈ BadPairs)).card : ℝ) := by
                rw [← Finset.sum_filter]
                simp
              rw [hsum1, hfilter]
    have hsum_const : (∑ _pr ∈ C.product C, Csum * E) =
        (j : ℝ) ^ 2 * (Csum * E) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcardprod : ((C.product C).card : ℝ) = (j : ℝ) ^ 2 := by
        have hc : (C.product C).card = C.card * C.card := Finset.card_product C C
        rw [hc]
        norm_num [j, sq]
      rw [hcardprod]
    calc (∑ pr ∈ C.product C, ‖∑ p ∈ progFinset X A,
          (extDir A M hAM H pr.1 * (extDir A M hAM H pr.2)⁻¹) (p : ZMod M)‖)
        ≤ ∑ pr ∈ C.product C,
          ((if pr ∈ BadPairs then (X + 1) / (A.totient : ℝ) else 0) + Csum * E) := h1
      _ = (∑ pr ∈ C.product C,
            (if pr ∈ BadPairs then (X + 1) / (A.totient : ℝ) else 0)) +
          ∑ pr ∈ C.product C, Csum * E := Finset.sum_add_distrib
      _ = (BadPairs.card : ℝ) * ((X + 1) / (A.totient : ℝ)) +
          (j : ℝ) ^ 2 * (Csum * E) := by rw [hsum_if, hsum_const]
      _ ≤ 2 * (j : ℝ) * ((X + 1) / (A.totient : ℝ)) +
          (j : ℝ) ^ 2 * (Csum * E) := by
          have hτpos : 0 ≤ (X + 1) / (A.totient : ℝ) := by positivity
          have := mul_le_mul_of_nonneg_right hBad_card hτpos
          linarith
  -- combine and finish
  have hE_small' : Csum * E ≤ (T.card : ℝ) * (1 - r0) ^ 2 / 2 := by
    nlinarith
  have hquad : (T.card : ℝ) * (j : ℝ) ^ 2 * (1 - r0) ^ 2 ≤
      2 * (j : ℝ) * ((X + 1) / (A.totient : ℝ)) +
        (j : ℝ) ^ 2 * (Csum * E) :=
    le_trans (le_trans hQ_lower hQ_le_prog) (le_trans hQprog_norm_le hpair_sum_le)
  have hquad' : (T.card : ℝ) * (j : ℝ) ^ 2 * (1 - r0) ^ 2 / 2 ≤
      2 * (j : ℝ) * ((X + 1) / (A.totient : ℝ)) := by
    have hterm : (j : ℝ) ^ 2 * (Csum * E) ≤
        (T.card : ℝ) * (j : ℝ) ^ 2 * (1 - r0) ^ 2 / 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hE_small' (sq_nonneg (j : ℝ))]
    linarith
  have hcancel : (T.card : ℝ) * (j : ℝ) * (1 - r0) ^ 2 / 2 ≤
      2 * (X + 1) / (A.totient : ℝ) := by
    have hfactor1 : (T.card : ℝ) * (j : ℝ) ^ 2 * (1 - r0) ^ 2 / 2 =
        (j : ℝ) * ((T.card : ℝ) * (j : ℝ) * (1 - r0) ^ 2 / 2) := by ring
    have hfactor2 : 2 * (j : ℝ) * ((X + 1) / (A.totient : ℝ)) =
        (j : ℝ) * (2 * (X + 1) / (A.totient : ℝ)) := by ring
    rw [hfactor1, hfactor2] at hquad'
    exact le_of_mul_le_mul_left hquad' hjpos
  have hj_le : (j : ℝ) ≤
      4 * (X + 1) / ((A.totient : ℝ) * (T.card : ℝ) * (1 - r0) ^ 2) := by
    have hAt : 0 < (A.totient : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr hA
    have hhalfpos : 0 < (T.card : ℝ) * (1 - r0) ^ 2 / 2 := by positivity
    have hrhs : 4 * (X + 1) / ((A.totient : ℝ) * (T.card : ℝ) * (1 - r0) ^ 2) =
        (2 * (X + 1) / (A.totient : ℝ)) / ((T.card : ℝ) * (1 - r0) ^ 2 / 2) := by
      field_simp [ne_of_gt hAt, ne_of_gt hTpos, ne_of_gt h1rsqpos]
      ring
    rw [hrhs, le_div_iff₀ hhalfpos]
    rw [show (j : ℝ) * ((T.card : ℝ) * (1 - r0) ^ 2 / 2) =
      (T.card : ℝ) * (j : ℝ) * (1 - r0) ^ 2 / 2 by ring]
    exact hcancel
  have hX1_le : X + 1 ≤ 2 * X := by linarith
  have hbig : 4 * (X + 1) / ((A.totient : ℝ) * (T.card : ℝ) * (1 - r0) ^ 2) ≤
      (16 / (1 - r0) ^ 2) * X / ((A.totient : ℝ) * (N : ℝ)) := by
    have hAt : 0 < (A.totient : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr hA
    have hdenTpos : 0 < (A.totient : ℝ) * (T.card : ℝ) * (1 - r0) ^ 2 := by positivity
    have hdenNpos : 0 < (A.totient : ℝ) * (N : ℝ) := by positivity
    rw [div_le_div_iff₀ hdenTpos hdenNpos]
    have hsimpR : (16 / (1 - r0) ^ 2 * X) *
        ((A.totient : ℝ) * (T.card : ℝ) * (1 - r0) ^ 2) =
        16 * X * (A.totient : ℝ) * (T.card : ℝ) := by
      field_simp [ne_of_gt h1rsqpos]
    have hsimpL : 4 * (X + 1) * ((A.totient : ℝ) * (N : ℝ)) =
        4 * (A.totient : ℝ) * ((X + 1) * (N : ℝ)) := by ring
    rw [hsimpR, hsimpL]
    have hprod : (X + 1) * (N : ℝ) ≤ (2 * X) * (2 * (T.card : ℝ)) := by
      exact mul_le_mul hX1_le hTN (le_of_lt hNpos) (by linarith)
    have hApos : 0 < 4 * (A.totient : ℝ) := by positivity
    calc 4 * (A.totient : ℝ) * ((X + 1) * (N : ℝ))
        ≤ 4 * (A.totient : ℝ) * ((2 * X) * (2 * (T.card : ℝ))) :=
          mul_le_mul_of_nonneg_left hprod (le_of_lt hApos)
      _ = 16 * X * (A.totient : ℝ) * (T.card : ℝ) := by ring
  exact le_trans hj_le hbig

end ShuniaWilliams.G2c4


namespace ShuniaWilliams.G2c4

private lemma natCard_chars_trivial_on_subgroup
    {K : Type*} [CommGroup K] [Fintype K]
    (D0 : Subgroup K) :
    Nat.card {χ : K →* ℂˣ // ∀ d : D0, χ d.1 = 1} = D0.index := by
  classical
  let Φ : Subgroup (K →* ℂˣ) :=
    OrderDual.ofDual ((CommGroup.subgroupOrderIsoSubgroupMonoidHom K ℂ) D0)
  have hcardΦ : Nat.card Φ = Nat.card (K ⧸ D0) :=
    CommGroup.card_subgroupOrderIsoSubgroupMonoidHom ℂ D0
  have hcardQ : Nat.card (K ⧸ D0) = D0.index := (Subgroup.index_eq_card D0).symm
  let e : {χ : K →* ℂˣ // ∀ d : D0, χ d.1 = 1} ≃ Φ := {
    toFun := fun χ => ⟨χ.1, by
      rw [CommGroup.mem_subgroupOrderIsoSubgroupMonoidHom_iff ℂ D0]
      intro g hg
      exact χ.2 ⟨g, hg⟩⟩
    invFun := fun χ => ⟨χ.1, by
      have hmem := (CommGroup.mem_subgroupOrderIsoSubgroupMonoidHom_iff ℂ D0 χ.1).mp χ.2
      intro d
      exact hmem d.1 d.2⟩
    left_inv := by intro χ; rfl
    right_inv := by intro χ; rfl }
  exact (Nat.card_congr e).trans (hcardΦ.trans hcardQ)

end ShuniaWilliams.G2c4

namespace ShuniaWilliams.G2c4

private lemma unitsMap_unitOfCoprime_eq_neg_one
    {A M : ℕ} [NeZero A] [NeZero M] (hAM : A ∣ M) (hA : 0 < A) (p : ℕ)
    (hcop : Nat.Coprime p M) (hp : p % A = A - 1) :
    ZMod.unitsMap hAM (ZMod.unitOfCoprime p hcop) = -1 := by
  apply Units.ext
  -- compare underlying elements in ZMod A
  have hvalM : ((ZMod.unitOfCoprime p hcop : (ZMod M)ˣ) : ZMod M) = (p : ZMod M) := by
    rw [ZMod.coe_unitOfCoprime]
  have hcalc : ((ZMod.unitsMap hAM (ZMod.unitOfCoprime p hcop) : (ZMod A)ˣ) : ZMod A) =
      (p : ZMod A) := by
    rw [ZMod.unitsMap_val]
    rw [ZMod.coe_unitOfCoprime]
    rw [ZMod.cast_natCast hAM p]
  rw [hcalc]
  -- p cast to ZMod A equals -1
  have hneg : -((1 : ℕ) : ZMod A) = -1 := by norm_num
  -- use zmod_neg_one_eq_one_iff? p%A=A-1 => (p:ZMod A) = -1
  have hpcast : (p : ZMod A) = -1 := by
    have hiff := zmod_neg_one_eq_one_iff (p := p) hA
    have hnegp : -(p : ZMod A) = 1 := hiff.mpr hp
    exact neg_eq_iff_eq_neg.mp hnegp
  exact hpcast

end ShuniaWilliams.G2c4

namespace ShuniaWilliams.G2c4

private lemma analytic_index_bound_for_T
    {A M : ℕ} [NeZero A] [NeZero M] (hAM : A ∣ M) (hA : 0 < A)
    (H : Subgroup (ZMod M)ˣ)
    (hHdef : H = (Subgroup.closure ({(-1 : (ZMod A)ˣ)} : Set (ZMod A)ˣ)).comap
      (ZMod.unitsMap hAM))
    (X r0 : ℝ) (hX : 10 ≤ X) (hr0nonneg : 0 ≤ r0) (hr0lt : r0 < 1)
    (Csum : ℝ) (hCsum_nonneg : 0 ≤ Csum)
    (hCsum : ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m), χ ≠ 1 → ∀ x : ℝ, 10 ≤ x →
      ‖∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime, χ p‖ ≤
        Csum * (Real.sqrt x * Real.log (m * x)))
    (P : Finset ℕ) (hNpos_nat : 0 < P.card) (hPcop : ∀ p ∈ P, Nat.Coprime p M)
    (hPprog : ∀ p ∈ P, p ∈ progFinset X A) (hPH : ∀ p (hp : p ∈ P), ZMod.unitOfCoprime p (hPcop p hp) ∈ H)
    (T : Finset ↥P)
    (hTcard : (P.card : ℝ) / 2 ≤ (T.card : ℝ))
    (hsmallE : 3 * Csum * (Real.sqrt X * Real.log (M * X)) ≤
      ((T.image Subtype.val).card : ℝ) * (1 - r0) ^ 2 / 2) :
    let a : ↥P → (ZMod M)ˣ := fun p => ZMod.unitOfCoprime p.1 (hPcop p.1 p.2)
    ((DT a T).relIndex H : ℝ) ≤
      (16 / (1 - r0) ^ 2) * X / ((A.totient : ℝ) * (P.card : ℝ)) := by
  classical
  let a : ↥P → (ZMod M)ˣ := fun p => ZMod.unitOfCoprime p.1 (hPcop p.1 p.2)
  let Tℕ : Finset ℕ := T.image Subtype.val
  have hDH : DT a T ≤ H := by
    apply DT_le_of_mem (a := a) (H := H) ?_ T
    intro p
    exact hPH p.1 p.2
  have hinj_val : Function.Injective (fun p : ↥P => p.1) := Subtype.val_injective
  have hTℕ_card : Tℕ.card = T.card := Finset.card_image_of_injective T hinj_val
  have hTℕ_pos_nat : 0 < T.card := by
    have hPpos : (0 : ℝ) < (P.card : ℝ) := by exact_mod_cast hNpos_nat
    have : (0 : ℝ) < (P.card : ℝ) / 2 := by linarith
    have hle : (0 : ℝ) < (T.card : ℝ) := lt_of_lt_of_le this hTcard
    exact_mod_cast hle
  have hTℕ_pos : 0 < Tℕ.card := by rw [hTℕ_card]; exact hTℕ_pos_nat
  have hTℕ_prog : Tℕ ⊆ progFinset X A := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact hPprog q.1 q.2
  have hTℕ_cop : ∀ p ∈ Tℕ, Nat.Coprime p M := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact hPcop q.1 q.2
  have hTℕ_H : ∀ p (hp : p ∈ Tℕ), ZMod.unitOfCoprime p (hTℕ_cop p hp) ∈ H := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    have h1 := hPH q.1 q.2
    simpa using h1
  have hTℕ_card_le_N : (P.card : ℝ) ≤ 2 * (Tℕ.card : ℝ) := by
    rw [hTℕ_card]
    linarith
  have hTℕ_card_real : 0 < (Tℕ.card : ℝ) := by exact_mod_cast hTℕ_pos
  have hsmallE' : 3 * Csum * (Real.sqrt X * Real.log (M * X)) ≤
      (Tℕ.card : ℝ) * (1 - r0) ^ 2 / 2 := by simpa [Tℕ] using hsmallE
  -- the character set trivial on DT a T
  haveI : Fintype (H →* ℂˣ) := Fintype.ofFinite _
  let Dsub : Subgroup H := (DT a T).subgroupOf H
  let Cindex : Finset (H →* ℂˣ) :=
    Finset.univ.filter (fun χ => ∀ d : Dsub, χ d.1 = 1)
  have hCindex_norm : ∀ χ ∈ Cindex, Tℕ.sum (fun p =>
      if h : p ∈ Tℕ then
        ‖(1 : ℂ) - ((χ (⟨ZMod.unitOfCoprime p (hTℕ_cop p h), hTℕ_H p h⟩ : H) : ℂˣ) : ℂ)‖
      else 0) ≤ (Tℕ.card : ℝ) * r0 := by
    intro χ hχ
    have htriv : ∀ d : Dsub, χ d.1 = 1 := (Finset.mem_filter.mp hχ).2
    have hzero : Tℕ.sum (fun p =>
        if h : p ∈ Tℕ then
          ‖(1 : ℂ) - ((χ (⟨ZMod.unitOfCoprime p (hTℕ_cop p h), hTℕ_H p h⟩ : H) : ℂˣ) : ℂ)‖
        else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      rw [dif_pos hp]
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      have hd_mem : a q ∈ DT a T := mem_DT_of_mem a hq
      let d : Dsub := ⟨⟨a q, hDH hd_mem⟩, hd_mem⟩
      have hval : (⟨ZMod.unitOfCoprime q.1 (hTℕ_cop q.1 hp), hTℕ_H q.1 hp⟩ : H) = d.1 := by
        apply Subtype.ext
        rfl
      rw [hval, htriv d]
      simp
    rw [hzero]
    positivity
  have hlist := character_list_bound (A := A) (M := M) hAM hA H hHdef
    X r0 hX hr0nonneg hr0lt Csum hCsum_nonneg hCsum
    Tℕ hTℕ_prog P.card hNpos_nat hTℕ_pos hTℕ_card_le_N
    hTℕ_cop hTℕ_H Cindex hCindex_norm hsmallE'
  -- identify Cindex.card with relative index
  have hcard_eq : (Cindex.card : ℝ) = ((DT a T).relIndex H : ℝ) := by
    have hnat : Cindex.card = Dsub.index := by
      have h1 : Cindex.card = Nat.card {χ : H →* ℂˣ // ∀ d : Dsub, χ d.1 = 1} := by
        rw [Nat.card_eq_fintype_card]
        rw [Fintype.card_subtype]
      rw [h1]
      exact natCard_chars_trivial_on_subgroup Dsub
    have hrel : (DT a T).relIndex H = Dsub.index := rfl
    exact_mod_cast (hnat.trans hrel.symm)
  simpa [a] using hcard_eq ▸ hlist

end ShuniaWilliams.G2c4

namespace ShuniaWilliams.G2c4

private noncomputable def extendToH {A M : ℕ} [NeZero M] (hAM : A ∣ M)
    (H D : Subgroup (ZMod M)ˣ) (hDH : D ≤ H) (ψ : D →* ℂˣ) : H →* ℂˣ :=
  (extendHom D ψ).comp H.subtype

private lemma extendToH_apply_D {A M : ℕ} [NeZero M] (hAM : A ∣ M)
    (H D : Subgroup (ZMod M)ˣ) (hDH : D ≤ H) (ψ : D →* ℂˣ) (d : D) :
    extendToH hAM H D hDH ψ ⟨d.1, hDH d.2⟩ = ψ d := by
  unfold extendToH
  change extendHom D ψ d.1 = ψ d
  exact extendHom_restrict D ψ d

private lemma extendToH_injective {A M : ℕ} [NeZero M] (hAM : A ∣ M)
    (H D : Subgroup (ZMod M)ˣ) (hDH : D ≤ H) :
    Function.Injective (extendToH hAM H D hDH) := by
  intro ψ1 ψ2 h
  ext d
  have hval := congrFun (congrArg DFunLike.coe h) ⟨d.1, hDH d.2⟩
  change extendToH hAM H D hDH ψ1 ⟨d.1, hDH d.2⟩ =
    extendToH hAM H D hDH ψ2 ⟨d.1, hDH d.2⟩ at hval
  rw [extendToH_apply_D, extendToH_apply_D] at hval
  exact congrArg (fun u : ℂˣ => (u : ℂ)) hval

end ShuniaWilliams.G2c4

namespace ShuniaWilliams.G2c4

private lemma analytic_U_bound_for_T
    {A M : ℕ} [NeZero A] [NeZero M] (hAM : A ∣ M) (hA : 0 < A)
    (H : Subgroup (ZMod M)ˣ)
    (hHdef : H = (Subgroup.closure ({(-1 : (ZMod A)ˣ)} : Set (ZMod A)ˣ)).comap
      (ZMod.unitsMap hAM))
    (X r0 : ℝ) (hX : 10 ≤ X) (hr0nonneg : 0 ≤ r0) (hr0lt : r0 < 1)
    (Csum : ℝ) (hCsum_nonneg : 0 ≤ Csum)
    (hCsum : ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m), χ ≠ 1 → ∀ x : ℝ, 10 ≤ x →
      ‖∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime, χ p‖ ≤
        Csum * (Real.sqrt x * Real.log (m * x)))
    (P : Finset ℕ) (hNpos_nat : 0 < P.card) (hPcop : ∀ p ∈ P, Nat.Coprime p M)
    (hPprog : ∀ p ∈ P, p ∈ progFinset X A) (hPH : ∀ p (hp : p ∈ P), ZMod.unitOfCoprime p (hPcop p hp) ∈ H)
    (T : Finset ↥P)
    (hTcard : (P.card : ℝ) / 2 ≤ (T.card : ℝ))
    (hsmallE : 3 * Csum * (Real.sqrt X * Real.log (M * X)) ≤
      ((T.image Subtype.val).card : ℝ) * (1 - r0) ^ 2 / 2) :
    let a : ↥P → (ZMod M)ˣ := fun p => ZMod.unitOfCoprime p.1 (hPcop p.1 p.2)
    ((Uset (a := a) r0 T).card : ℝ) ≤
      (16 / (1 - r0) ^ 2) * X / ((A.totient : ℝ) * (P.card : ℝ)) := by
  classical
  let a : ↥P → (ZMod M)ˣ := fun p => ZMod.unitOfCoprime p.1 (hPcop p.1 p.2)
  let Tℕ : Finset ℕ := T.image Subtype.val
  have hDH : DT a T ≤ H := by
    apply DT_le_of_mem (a := a) (H := H) ?_ T
    intro p
    exact hPH p.1 p.2
  have hinj_val : Function.Injective (fun p : ↥P => p.1) := Subtype.val_injective
  have hTℕ_card : Tℕ.card = T.card := Finset.card_image_of_injective T hinj_val
  have hTℕ_pos_nat : 0 < T.card := by
    have hPpos : (0 : ℝ) < (P.card : ℝ) := by exact_mod_cast hNpos_nat
    have : (0 : ℝ) < (P.card : ℝ) / 2 := by linarith
    have hle : (0 : ℝ) < (T.card : ℝ) := lt_of_lt_of_le this hTcard
    exact_mod_cast hle
  have hTℕ_pos : 0 < Tℕ.card := by rw [hTℕ_card]; exact hTℕ_pos_nat
  have hTℕ_prog : Tℕ ⊆ progFinset X A := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact hPprog q.1 q.2
  have hTℕ_cop : ∀ p ∈ Tℕ, Nat.Coprime p M := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact hPcop q.1 q.2
  have hTℕ_H : ∀ p (hp : p ∈ Tℕ), ZMod.unitOfCoprime p (hTℕ_cop p hp) ∈ H := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    have h1 := hPH q.1 q.2
    simpa using h1
  have hTℕ_card_le_N : (P.card : ℝ) ≤ 2 * (Tℕ.card : ℝ) := by
    rw [hTℕ_card]; linarith
  have hsmallE' : 3 * Csum * (Real.sqrt X * Real.log (M * X)) ≤
      (Tℕ.card : ℝ) * (1 - r0) ^ 2 / 2 := by simpa [Tℕ] using hsmallE
  let D : Subgroup (ZMod M)ˣ := DT a T
  let imageMap : AddChar (Additive D) ℂ → H →* ℂˣ := fun φ =>
    extendToH hAM H D hDH (charEquiv.symm φ)
  have himg_inj : Function.Injective imageMap := by
    intro φ1 φ2 h
    apply charEquiv.symm.injective
    apply extendToH_injective hAM H D hDH
    exact h
  let CU : Finset (H →* ℂˣ) := (Uset (a := a) r0 T).image imageMap
  have hCU_card : CU.card = (Uset (a := a) r0 T).card := by
    unfold CU
    exact Finset.card_image_of_injective _ himg_inj
  have hturns : ∀ (φ : AddChar (Additive D) ℂ) (q : ↥P) (hq : q ∈ T),
      imageMap φ (⟨ZMod.unitOfCoprime q.1 (hPcop q.1 q.2), hPH q.1 q.2⟩ : H) =
        charEquiv.symm φ ⟨a q, mem_DT_of_mem a hq⟩ := by
    intro φ q hq
    unfold imageMap
    have hd : (⟨ZMod.unitOfCoprime q.1 (hPcop q.1 q.2), hPH q.1 q.2⟩ : H).1 =
        a q := rfl
    -- use extendToH on D element; need element in D has same underlying
    have hDmem : a q ∈ D := mem_DT_of_mem a hq
    have hext : extendToH hAM H D hDH (charEquiv.symm φ)
        ⟨a q, hDH hDmem⟩ = charEquiv.symm φ ⟨a q, hDmem⟩ := by
      exact extendToH_apply_D hAM H D hDH (charEquiv.symm φ) ⟨a q, hDmem⟩
    -- H elements equal by proof irrelevance/subtype since underlying a q
    have hHeq : (⟨ZMod.unitOfCoprime q.1 (hPcop q.1 q.2), hPH q.1 q.2⟩ : H) =
        ⟨a q, hDH hDmem⟩ := by
      apply Subtype.ext
      rfl
    rw [hHeq]
    exact hext
  have hCU_norm : ∀ χ ∈ CU, Tℕ.sum (fun p =>
      if h : p ∈ Tℕ then
        ‖(1 : ℂ) - ((χ (⟨ZMod.unitOfCoprime p (hTℕ_cop p h), hTℕ_H p h⟩ : H) : ℂˣ) : ℂ)‖
      else 0) ≤ (Tℕ.card : ℝ) * r0 := by
    intro χ hχ
    obtain ⟨φ, hφU, rfl⟩ := Finset.mem_image.mp hχ
    have hdNorm_le : dNorm a T φ ≤ r0 := by
      have := (Finset.mem_filter.mp hφU).2
      exact this
    have hsum_le : (∑ q ∈ T, charNorm a T φ q) ≤ (T.card : ℝ) * r0 := by
      unfold dNorm at hdNorm_le
      have hcardT : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast hTℕ_pos_nat
      have := (div_le_iff₀ hcardT).mp hdNorm_le
      simpa [mul_comm] using this
    -- show the Tℕ sum equals the charNorm sum over T
    have hsum_eq : Tℕ.sum (fun p =>
        if h : p ∈ Tℕ then
          ‖(1 : ℂ) - ((imageMap φ (⟨ZMod.unitOfCoprime p (hTℕ_cop p h),
            hTℕ_H p h⟩ : H) : ℂˣ) : ℂ)‖
        else 0) = ∑ q ∈ T, charNorm a T φ q := by
      have himg_sum : Tℕ.sum (fun p =>
          if h : p ∈ Tℕ then
            ‖(1 : ℂ) - ((imageMap φ (⟨ZMod.unitOfCoprime p (hTℕ_cop p h),
              hTℕ_H p h⟩ : H) : ℂˣ) : ℂ)‖
          else 0) = T.sum (fun q =>
            if hq : q ∈ T then
              ‖(1 : ℂ) - ((imageMap φ
                (⟨ZMod.unitOfCoprime q.1 (hTℕ_cop q.1 (by
                  simp [Tℕ, hq])),
                  hTℕ_H q.1 (by simp [Tℕ, hq])⟩ : H) : ℂˣ) : ℂ)‖
            else 0) := by
        unfold Tℕ
        rw [Finset.sum_image (fun a1 _ a2 _ h => Subtype.ext h)]
        apply Finset.sum_congr rfl
        intro q hq
        have hqTℕ : q.1 ∈ Tℕ := by simp [Tℕ, hq]
        rw [dif_pos hqTℕ, dif_pos hq]
      rw [himg_sum]
      apply Finset.sum_congr rfl
      intro q hq
      rw [dif_pos hq]
      have hqTℕ : q.1 ∈ Tℕ := by simp [Tℕ, hq]
      have hElem : (⟨ZMod.unitOfCoprime q.1 (hTℕ_cop q.1 (by simp [Tℕ, hq])),
          hTℕ_H q.1 (by simp [Tℕ, hq])⟩ : H) =
          ⟨ZMod.unitOfCoprime q.1 (hPcop q.1 q.2), hPH q.1 q.2⟩ := by
        apply Subtype.ext
        apply Units.ext
        simp
      rw [hElem, hturns φ q hq]
      unfold charNorm
      rw [dif_pos hq]
      congr 1
    rw [hsum_eq, hTℕ_card]
    exact hsum_le
  have hlist := character_list_bound (A := A) (M := M) hAM hA H hHdef
    X r0 hX hr0nonneg hr0lt Csum hCsum_nonneg hCsum
    Tℕ hTℕ_prog P.card hNpos_nat hTℕ_pos hTℕ_card_le_N
    hTℕ_cop hTℕ_H CU hCU_norm hsmallE'
  rw [hCU_card] at hlist
  simpa [a] using hlist

end ShuniaWilliams.G2c4

open ShuniaWilliams.G2c4 in
theorem _root_.P2MRelease.sol_HigherCarmichael_p210e_char_bound
    {A M : ℕ} [NeZero A] [NeZero M] (hAM : A ∣ M) (hA : 0 < A)
    (H : Subgroup (ZMod M)ˣ)
    (hHdef : H = (Subgroup.closure ({(-1 : (ZMod A)ˣ)} : Set (ZMod A)ˣ)).comap
      (ZMod.unitsMap hAM))
    (X r0 : ℝ) (hX : 10 ≤ X) (hr0nonneg : 0 ≤ r0) (hr0lt : r0 < 1)
    (Csum : ℝ) (hCsum_nonneg : 0 ≤ Csum)
    (hCsum : ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m), χ ≠ 1 → ∀ x : ℝ, 10 ≤ x →
      ‖∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime, χ p‖ ≤
        Csum * (Real.sqrt x * Real.log (m * x)))
    (P : Finset ℕ) (hNpos_nat : 0 < P.card) (hPcop : ∀ p ∈ P, Nat.Coprime p M)
    (hPprog : ∀ p ∈ P, p ∈ ((Finset.range (⌊X⌋₊ + 1)).filter Nat.Prime).filter
      (fun p => p % A = A - 1))
    (hPH : ∀ p (hp : p ∈ P), ZMod.unitOfCoprime p (hPcop p hp) ∈ H)
    (T : Finset ↥P)
    (hTcard : (P.card : ℝ) / 2 ≤ (T.card : ℝ))
    (hsmallE : 3 * Csum * (Real.sqrt X * Real.log (M * X)) ≤
      ((T.image Subtype.val).card : ℝ) * (1 - r0) ^ 2 / 2) :
    let a : ↥P → (ZMod M)ˣ := fun p => ZMod.unitOfCoprime p.1 (hPcop p.1 p.2)
    ((Subgroup.closure (a '' (T : Set ↥P))).relIndex H : ℝ) ≤
        (16 / (1 - r0) ^ 2) * X / ((A.totient : ℝ) * (P.card : ℝ)) ∧
    (Nat.card {φ : AddChar (Additive ↥(Subgroup.closure (a '' (T : Set ↥P)))) ℂ //
        (∑ p ∈ T, if hp : p ∈ T then
            ‖(1 : ℂ) - φ (Additive.ofMul
              (⟨a p, Subgroup.subset_closure ⟨p, hp, rfl⟩⟩ :
                ↥(Subgroup.closure (a '' (T : Set ↥P)))))‖
          else 0) / (T.card : ℝ) ≤ r0} : ℝ) ≤
        (16 / (1 - r0) ^ 2) * X / ((A.totient : ℝ) * (P.card : ℝ)) := by
  classical
  intro a
  refine ⟨analytic_index_bound_for_T (A := A) (M := M) hAM hA H hHdef X r0 hX hr0nonneg hr0lt Csum
    hCsum_nonneg hCsum P hNpos_nat hPcop (fun p hp => ?_) hPH T hTcard hsmallE, ?_⟩
  · exact hPprog p hp
  · have h := analytic_U_bound_for_T (A := A) (M := M) hAM hA H hHdef X r0 hX hr0nonneg hr0lt Csum
      hCsum_nonneg hCsum P hNpos_nat hPcop (fun p hp => hPprog p hp) hPH T hTcard hsmallE
    have hcard : (Uset (a := a) r0 T).card = Nat.card {φ : AddChar (Additive ↥(Subgroup.closure (a '' (T : Set ↥P)))) ℂ //
        (∑ p ∈ T, if hp : p ∈ T then
            ‖(1 : ℂ) - φ (Additive.ofMul
              (⟨a p, Subgroup.subset_closure ⟨p, hp, rfl⟩⟩ :
                ↥(Subgroup.closure (a '' (T : Set ↥P)))))‖
          else 0) / (T.card : ℝ) ≤ r0} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      rfl
    rw [← hcard]
    exact h
