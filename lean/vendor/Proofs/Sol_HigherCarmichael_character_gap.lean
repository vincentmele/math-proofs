/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `HigherCarmichael.character_gap`, Prove2Me theorem c1a6e844-6e3d-572a-bfa1-980529c69a4c
  https://prove2.me/theorems/c1a6e844-6e3d-572a-bfa1-980529c69a4c
Submission 8669f7a8-bc2e-4a30-b2a1-19a7f87ebd13 by vincentmele,
  submitted 2026-12-24 17:11 UTC, accepted 2026-12-24 17:13 UTC.
Statement by vincentmele, published 2026-12-24 16:24 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-24 17:13 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_HigherCarmichael_character_gap`;
  21 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ABCarmichael
import Definitions.Def_HigherCarmichael
import Theorems.Thm_CarmichaelShort_t12_prime_char_interval
import Theorems.Thm_HigherCarmichael_p210e_select
import Theorems.Thm_HigherCarmichael_p210e_char_bound
open Real Filter
open scoped Topology
open Classical
open scoped BigOperators

namespace CharGapAux

/-! ### The consequence of GRH used: a prime sum bound from `t12_prime_char_interval` -/

private lemma hCsum_of_t12 (Kt : ℝ) (hKt : 0 < Kt)
    (hK : ∀ (M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M), χ ≠ 1 →
      ∀ a b : ℝ, 2 ≤ a → a ≤ b →
        ‖∑ r ∈ (Finset.range (⌊b⌋₊+1)).filter (fun r : ℕ => Nat.Prime r ∧ a < (r:ℝ) ∧ (r:ℝ) ≤ b),
            χ (r : ZMod M)‖ ≤ Kt * Real.sqrt b * Real.log ((M:ℝ) * b)) :
    ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m), χ ≠ 1 → ∀ x : ℝ, 10 ≤ x →
      ‖∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime, χ p‖ ≤
        (Kt + 1) * (Real.sqrt x * Real.log (m * x)) := by
  intro m _ χ hχ x hx
  have h2 : (2:ℝ) ≤ x := by linarith
  have hint := hK m χ hχ 2 x le_rfl h2
  have hfl : 2 ≤ ⌊x⌋₊ := by
    have : ((2 : ℕ) : ℝ) ≤ x := by norm_num; linarith
    exact (Nat.le_floor_iff (by linarith)).mpr this
  have hsplit : ∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime, χ (p : ZMod m) =
      ∑ r ∈ (Finset.range (⌊x⌋₊+1)).filter (fun r : ℕ => Nat.Prime r ∧ (2:ℝ) < (r:ℝ) ∧ (r:ℝ) ≤ x),
            χ (r : ZMod m) + χ ((2 : ℕ) : ZMod m) := by
    have h1 := Finset.sum_filter_add_sum_filter_not ((Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime)
      (fun r : ℕ => (2:ℝ) < (r:ℝ)) (fun p => χ (p : ZMod m))
    rw [← h1]
    congr 1
    · apply Finset.sum_congr
      · ext r
        simp only [Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨⟨hr, hp⟩, h2r⟩
          refine ⟨hr, hp, h2r, ?_⟩
          have : r ≤ ⌊x⌋₊ := by omega
          exact (Nat.le_floor_iff (by linarith)).mp this
        · rintro ⟨hr, hp, h2r, _⟩
          exact ⟨⟨hr, hp⟩, h2r⟩
      · intros; rfl
    · have : ((Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime).filter (fun r : ℕ => ¬ (2:ℝ) < (r:ℝ)) = {2} := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hr, hp⟩, hn⟩
          have hr2 : r ≤ 2 := by
            have : (r : ℝ) ≤ 2 := not_lt.mp hn
            exact_mod_cast this
          have := hp.two_le
          omega
        · rintro rfl
          exact ⟨⟨by omega, Nat.prime_two⟩, by norm_num⟩
      rw [this, Finset.sum_singleton]
  have hnorm2 : ‖χ ((2 : ℕ) : ZMod m)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  have hsq1 : (1 : ℝ) ≤ Real.sqrt x := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by linarith)
  have hlog1 : (1 : ℝ) ≤ Real.log (m * x) := by
    have h10 : Real.log 10 ≤ Real.log (m * x) := Real.log_le_log (by norm_num) (by nlinarith)
    have : (1 : ℝ) < Real.log 10 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      linarith [Real.exp_one_lt_d9]
    linarith
  have hprod : (1 : ℝ) ≤ Real.sqrt x * Real.log (m * x) := by nlinarith
  rw [hsplit]
  calc ‖∑ r ∈ (Finset.range (⌊x⌋₊+1)).filter (fun r : ℕ => Nat.Prime r ∧ (2:ℝ) < (r:ℝ) ∧ (r:ℝ) ≤ x),
            χ (r : ZMod m) + χ ((2 : ℕ) : ZMod m)‖
      ≤ ‖∑ r ∈ (Finset.range (⌊x⌋₊+1)).filter (fun r : ℕ => Nat.Prime r ∧ (2:ℝ) < (r:ℝ) ∧ (r:ℝ) ≤ x),
            χ (r : ZMod m)‖ + ‖χ ((2 : ℕ) : ZMod m)‖ := norm_add_le _ _
    _ ≤ Kt * Real.sqrt x * Real.log (m * x) + 1 := add_le_add hint hnorm2
    _ ≤ (Kt + 1) * (Real.sqrt x * Real.log (m * x)) := by nlinarith

end CharGapAux

namespace CharGapAux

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
end LabelGroup

private lemma log_mul_gt_one {X : ℝ} {M : ℕ} (hX : 10 ≤ X) (hM : 2 ≤ M) :
    1 < Real.log ((M : ℝ) * X) := by
  have hMX : (20 : ℝ) ≤ (M : ℝ) * X := by
    have hMreal : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    nlinarith
  have hlog : Real.log 20 ≤ Real.log ((M : ℝ) * X) :=
    Real.log_le_log (by norm_num) hMX
  have hexp : Real.exp 1 < 20 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h1 : 1 < Real.log 20 :=
    (Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 20)).mpr hexp
  exact lt_of_lt_of_le h1 hlog

private lemma retention_bound_subset {X δ r0 : ℝ} (K : ℕ)
    (hX10 : 10 ≤ X) (hδpos : 0 < δ) (hδlt : δ < 1 / 2)
    (hr0def : r0 = 1 / (100 * Real.log X))
    (hKpos : 0 < K)
    (hKle : (K : ℝ) ≤ r0 * X ^ δ / (2 * Real.pi)) :
    (1 / 2 : ℝ) ≤ (1 - (Real.pi / 2) * r0) ^ (Nat.log2 K + 1) := by
  classical
  have hXpos : 0 < X := by linarith
  have hlog2gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2pos : 0 < Real.log 2 := by linarith
  have hlogXge : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by linarith)
  have hlogXpos : 0 < Real.log X := lt_of_lt_of_le hlog2pos hlogXge
  have hlogXge1 : 1 ≤ Real.log X := by
    have hexp : Real.exp 1 < X := by linarith [Real.exp_one_lt_d9, hX10]
    exact le_of_lt ((Real.lt_log_iff_exp_lt hXpos).mpr hexp)
  have hr0nonneg : 0 ≤ r0 := by rw [hr0def]; positivity
  have hq_eq : r0 * X ^ δ / (2 * Real.pi) =
      X ^ δ / (200 * Real.pi * Real.log X) := by
    rw [hr0def]
    field_simp [Real.pi_ne_zero, ne_of_gt hlogXpos]
    ring
  have hXδpos : 0 < X ^ δ := Real.rpow_pos_of_pos hXpos δ
  have hdenpos : 0 < 200 * Real.pi * Real.log X := by positivity
  have hden_gt_one : (1 : ℝ) < 200 * Real.pi * Real.log X := by
    nlinarith [Real.pi_gt_three, hlogXge1]
  have hquot_lt : X ^ δ / (200 * Real.pi * Real.log X) < X ^ δ := by
    rw [div_lt_iff₀ hdenpos]
    nlinarith [hXδpos, hden_gt_one]
  have hKlt_Xδ : (K : ℝ) < X ^ δ := by
    have h1 := hKle
    rw [hq_eq] at h1
    linarith
  let t : ℝ := δ * Real.log X / Real.log 2
  have ht_nonneg : 0 ≤ t := by
    dsimp [t]
    exact div_nonneg (mul_nonneg (le_of_lt hδpos) (le_of_lt hlogXpos)) (le_of_lt hlog2pos)
  let N0 : ℕ := Nat.ceil t
  have hKlt_pow : (K : ℝ) < (2 : ℝ) ^ N0 := by
    have ht_leN : t ≤ (N0 : ℝ) := Nat.le_ceil t
    have hpoweq : (2 : ℝ) ^ N0 = Real.exp ((N0 : ℝ) * Real.log 2) := by
      rw [← Real.rpow_natCast (2 : ℝ) N0, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring
    have hXδ_eq : X ^ δ = Real.exp (t * Real.log 2) := by
      rw [Real.rpow_def_of_pos hXpos δ]
      congr 1
      dsimp [t]
      field_simp [ne_of_gt hlog2pos]
    have hexple : Real.exp (t * Real.log 2) ≤ Real.exp ((N0 : ℝ) * Real.log 2) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht_leN (le_of_lt hlog2pos))
    calc (K : ℝ) < X ^ δ := hKlt_Xδ
      _ = Real.exp (t * Real.log 2) := hXδ_eq
      _ ≤ Real.exp ((N0 : ℝ) * Real.log 2) := hexple
      _ = (2 : ℝ) ^ N0 := hpoweq.symm
  have hKlt_pownat : K < 2 ^ N0 := by
    have hcastpow : (2 : ℝ) ^ N0 = ((2 ^ N0 : ℕ) : ℝ) := by
      rw [Nat.cast_pow]; norm_num
    have h' : (K : ℝ) < ((2 ^ N0 : ℕ) : ℝ) := by
      rw [← hcastpow]
      exact hKlt_pow
    exact_mod_cast h'
  have hlog2K_lt : Nat.log2 K < N0 :=
    (Nat.log2_lt (ne_of_gt hKpos)).mpr hKlt_pownat
  let n : ℕ := Nat.log2 K + 1
  have hn_le : n ≤ N0 := Nat.succ_le_of_lt hlog2K_lt
  have hn_lt : (n : ℝ) < t + 1 := by
    have h1 : (n : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast hn_le
    have h2 : (N0 : ℝ) < t + 1 := Nat.ceil_lt_add_one ht_nonneg
    linarith
  let u : ℝ := (Real.pi / 2) * r0
  have hu_nonneg : 0 ≤ u := by
    dsimp [u]
    exact mul_nonneg (by positivity) hr0nonneg
  have hu_le_half : u ≤ 1 / 2 := by
    dsimp [u]
    rw [hr0def]
    have hden : (100 : ℝ) ≤ 100 * Real.log X := by nlinarith
    have hle : (1 : ℝ) / (100 * Real.log X) ≤ 1 / 100 := by
      have hpos : 0 < 100 * Real.log X := by positivity
      exact one_div_le_one_div_of_le (by positivity) hden
    have hpi : Real.pi / 2 ≤ 2 := by linarith [Real.pi_lt_four]
    have hpi_nonneg : 0 ≤ Real.pi / 2 := by positivity
    calc (Real.pi / 2) * (1 / (100 * Real.log X))
        ≤ 2 * (1 / 100) := by
          exact mul_le_mul hpi hle (by positivity) (by norm_num)
      _ = 1 / 50 := by norm_num
      _ ≤ 1 / 2 := by norm_num
  have hnu_le : (n : ℝ) * u ≤ 1 / 2 := by
    have h1 : (n : ℝ) * u ≤ (t + 1) * u :=
      mul_le_mul_of_nonneg_right (le_of_lt hn_lt) hu_nonneg
    have h2 : (t + 1) * u ≤ 1 / 2 := by
      have hexpand : (t + 1) * u =
          δ * Real.pi / (200 * Real.log 2) + Real.pi / (200 * Real.log X) := by
        dsimp [t, u]
        rw [hr0def]
        field_simp [ne_of_gt hlogXpos, ne_of_gt hlog2pos]
        ring
      rw [hexpand]
      have hterm1 : δ * Real.pi / (200 * Real.log 2) ≤ Real.pi / 200 := by
        have hden1 : 0 < 200 * Real.log 2 := by positivity
        rw [div_le_div_iff₀ hden1 (by norm_num)]
        have hδltlog2 : δ ≤ Real.log 2 := by
          have : δ < 1 / 2 := hδlt
          linarith
        nlinarith [Real.pi_pos, hδpos, hδltlog2]
      have hterm2 : Real.pi / (200 * Real.log X) ≤ Real.pi / 200 := by
        have hden2 : 0 < 200 * Real.log X := by positivity
        rw [div_le_div_iff₀ hden2 (by norm_num)]
        nlinarith [Real.pi_pos, hlogXge1]
      have hpipos := Real.pi_pos
      have hpilt := Real.pi_lt_four
      linarith
    linarith
  have hbern := one_add_mul_le_pow (a := -u) (by linarith : (-2 : ℝ) ≤ -u) n
  have hleft : (1 / 2 : ℝ) ≤ 1 + (n : ℝ) * (-u) := by
    have := hnu_le
    linarith
  have hfinal := le_trans hleft hbern
  have hbase : (1 + -u) = (1 - (Real.pi / 2) * r0) := by
    dsimp [u]
    ring
  rw [hbase] at hfinal
  have hn_eq : n = Nat.log2 K + 1 := rfl
  rw [hn_eq] at hfinal
  exact hfinal

private lemma gap_target_of_DT
    {G : Type*} [CommGroup G] [Fintype G]
    {P : Finset ℕ} (a : ↥P → G) (toUnit : ℕ → G)
    (htoUnit : ∀ q : ↥P, toUnit q.1 = a q)
    (S : Finset ↥P) (X δ : ℝ)
    (hgap : ∀ φ : AddChar (Additive (DT a S)) ℂ, φ ≠ 0 →
      (S.card : ℝ) * X ^ (-δ) ≤ ∑ p ∈ S, charTurn a S φ p)
    (D : Subgroup G) (hD : DT a S = D)
    (hmem : ∀ q (hq : q ∈ S), toUnit q.1 ∈ D) :
    ∀ ψ : D →* ℂˣ, ψ ≠ 1 →
      (S.card : ℝ) * X ^ (-δ) ≤
        ∑ p : S, |Complex.arg (((ψ (⟨toUnit p.1.1, hmem p.1 p.2⟩ : D)) : ℂˣ) : ℂ)| /
          (2 * Real.pi) := by
  classical
  subst D
  intro ψ hψ
  let ψ' : DT a S →* ℂˣ := ψ
  have hψ' : ψ' ≠ 1 := by simpa [ψ'] using hψ
  let φ : AddChar (Additive (DT a S)) ℂ := charEquiv ψ'
  have hφ : φ ≠ 0 := by
    intro h0
    apply hψ'
    have hzero : charEquiv (D := ↥(DT a S)) ψ' = 0 := h0
    have h1 : charEquiv (D := ↥(DT a S)) (1 : ↥(DT a S) →* ℂˣ) = 0 :=
      charEquiv_one
    rw [← h1] at hzero
    exact charEquiv.injective hzero
  have hg := hgap φ hφ
  have hsum_eq : ∑ p ∈ S, charTurn a S φ p =
      ∑ p : S, |Complex.arg (((ψ (⟨toUnit p.1.1, hmem p.1 p.2⟩ : DT a S)) : ℂˣ) : ℂ)| /
        (2 * Real.pi) := by
    rw [← Finset.sum_coe_sort S (fun p : ↥P => charTurn a S φ p)]
    apply Finset.sum_congr rfl
    intro p hp
    unfold charTurn
    rw [dif_pos p.2]
    have hval : φ (Additive.ofMul (⟨a p.1, mem_DT_of_mem a p.2⟩ : DT a S)) =
        ((ψ (⟨toUnit p.1.1, hmem p.1 p.2⟩ : DT a S)) : ℂ) := by
      dsimp [φ, ψ']
      have helem : (⟨a p.1, mem_DT_of_mem a p.2⟩ : DT a S) =
          (⟨toUnit p.1.1, hmem p.1 p.2⟩ : DT a S) :=
        Subtype.ext (htoUnit p.1).symm
      rw [helem]
    rw [hval]
  rwa [hsum_eq] at hg

end CharGapAux

namespace CharGapAux

private lemma pY (C₁ x N L : ℝ) (hC300 : 300 ≤ C₁) (hx21 : (21 : ℝ) ≤ x)
    (hL20 : 20 ≤ L) (hN1 : 1 ≤ N) (hNx : N ≤ x)
    (hNlow3 : C₁ * Real.sqrt x * L ^ 3 ≤ N) :
    1 < 100 * C₁ * x * L / N ∧ 100 * C₁ * x * L / N < Real.sqrt x := by
  have hC1pos : 0 < C₁ := by linarith
  have hxpos : 0 < x := by linarith
  have hLpos : 0 < L := by linarith
  have hNpos : 0 < N := by linarith
  have hsqpos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hxpos
  have hsqsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hxpos.le
  set Y : ℝ := 100 * C₁ * x * L / N with hY
  have hYN : Y * N = 100 * C₁ * x * L := by rw [hY]; field_simp
  have hYpos : 0 < Y := by positivity
  have hxN : 1 ≤ x / N := by rw [le_div_iff₀ hNpos]; linarith
  refine ⟨?_, ?_⟩
  · have : Y = 100 * C₁ * L * (x / N) := by rw [hY]; ring
    rw [this]
    have h1 : (1 : ℝ) < 100 * C₁ * L := by nlinarith
    have h2 := mul_le_mul_of_nonneg_left hxN (by positivity : (0 : ℝ) ≤ 100 * C₁ * L)
    linarith
  · have h1 : Y * (C₁ * Real.sqrt x * L ^ 3) ≤ Y * N := mul_le_mul_of_nonneg_left hNlow3 hYpos.le
    rw [hYN] at h1
    have h2 : Y * Real.sqrt x * L ^ 2 * (C₁ * L) ≤ (100 * x) * (C₁ * L) := by nlinarith
    have h3 : Y * Real.sqrt x * L ^ 2 ≤ 100 * x := le_of_mul_le_mul_right h2 (by positivity)
    have h4 : Y * L ^ 2 ≤ 100 * Real.sqrt x := by
      have : (Y * L ^ 2) * Real.sqrt x ≤ (100 * Real.sqrt x) * Real.sqrt x := by nlinarith
      exact le_of_mul_le_mul_right this hsqpos
    have hL400 : (400 : ℝ) ≤ L ^ 2 := by nlinarith
    have h5 := mul_le_mul_of_nonneg_left hL400 hYpos.le
    linarith

private lemma pδ (x Y : ℝ) (hx21 : (21 : ℝ) ≤ x) (hL20 : 20 ≤ Real.log x) (hY1 : 1 < Y)
    (hYlt : Y < Real.sqrt x) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧ x ^ δ = Y := by
  have hxpos : 0 < x := by linarith
  have hLpos : 0 < Real.log x := by linarith
  have hYpos : 0 < Y := by linarith
  refine ⟨Real.log Y / Real.log x, div_pos (Real.log_pos hY1) hLpos, ?_, ?_⟩
  · have : Real.log Y < Real.log (Real.sqrt x) := Real.log_lt_log hYpos hYlt
    rw [Real.log_sqrt hxpos.le] at this
    rw [div_lt_iff₀ hLpos]
    linarith
  · rw [Real.rpow_def_of_pos hxpos]
    have : Real.log x * (Real.log Y / Real.log x) = Real.log Y := by field_simp
    rw [this, Real.exp_log hYpos]

private lemma pr0 (L : ℝ) (hL20 : 20 ≤ L) :
    0 < 1 / (100 * L) ∧ 1 / (100 * L) < 1 ∧ (0.99 : ℝ) ≤ (1 - 1 / (100 * L)) ^ 2 ∧
      0 < 1 - (Real.pi / 2) * (1 / (100 * L)) ∧ 1 / (100 * L) ≤ 1 / 2000 := by
  have hLpos : 0 < L := by linarith
  have hr0pos : 0 < 1 / (100 * L) := by positivity
  have hr0small : 1 / (100 * L) ≤ 1 / 2000 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hpi := Real.pi_lt_four
  refine ⟨hr0pos, by linarith, ?_, ?_, hr0small⟩
  · nlinarith
  · nlinarith

private lemma pK (C₁ x N r0 Y : ℝ) (hC300 : 300 ≤ C₁) (hN1 : 1 ≤ N) (hNx : N ≤ x)
    (hr0pos : 0 < r0) (hr1 : (0.99 : ℝ) ≤ (1 - r0) ^ 2)
    (hQY : r0 * Y / (2 * Real.pi) = C₁ / (2 * Real.pi) * (x / N)) :
    ∃ K' : ℕ, 0 < K' ∧ (K' : ℝ) ≤ r0 * Y / (2 * Real.pi) ∧
      (16 / (1 - r0) ^ 2) * x / (((1 : ℕ).totient : ℝ) * N) ≤ (K' : ℝ) := by
  have hNpos : 0 < N := by linarith
  have hxN : 1 ≤ x / N := by rw [le_div_iff₀ hNpos]; linarith
  have hpi4 := Real.pi_lt_four
  have hpi3 := Real.pi_gt_three
  have hR0 : 0 ≤ x / N := by positivity
  set Q : ℝ := r0 * Y / (2 * Real.pi) with hQ
  have hC34 : (34 : ℝ) ≤ C₁ / (2 * Real.pi) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hQge : C₁ / (2 * Real.pi) ≤ Q := by
    rw [hQY]
    have : 0 ≤ C₁ / (2 * Real.pi) := by positivity
    nlinarith
  have hQ2 : (2 : ℝ) ≤ Q := by linarith
  refine ⟨⌊Q⌋₊, ?_, Nat.floor_le (by linarith), ?_⟩
  · apply Nat.floor_pos.mpr
    linarith
  · have hK'pos : 0 < ⌊Q⌋₊ := by
      apply Nat.floor_pos.mpr
      linarith
    have hK'ge : Q / 2 ≤ (⌊Q⌋₊ : ℝ) := by
      have h1 : Q < (⌊Q⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one Q
      have h2 : (1 : ℝ) ≤ ⌊Q⌋₊ := by exact_mod_cast hK'pos
      linarith
    rw [Nat.totient_one, Nat.cast_one, one_mul, mul_div_assoc]
    have h16 : 16 / (1 - r0) ^ 2 ≤ 17 := by
      rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) hr1)]
      nlinarith
    have h1 : (16 / (1 - r0) ^ 2) * (x / N) ≤ 17 * (x / N) :=
      mul_le_mul_of_nonneg_right h16 hR0
    have h2 : 17 * (x / N) ≤ Q / 2 := by
      rw [hQY]
      nlinarith [mul_le_mul_of_nonneg_right hC34 hR0]
    linarith

private lemma params (C₁ x N : ℝ) (hC300 : 300 ≤ C₁) (hx21 : (21 : ℝ) ≤ x)
    (hL20 : 20 ≤ Real.log x) (hN1 : 1 ≤ N) (hNx : N ≤ x)
    (hNlow3 : C₁ * Real.sqrt x * Real.log x ^ 3 ≤ N) :
    ∃ (δ r0 : ℝ) (K' : ℕ), 0 < δ ∧ δ < 1 / 2 ∧ r0 = 1 / (100 * Real.log x) ∧ 0 < r0 ∧ r0 < 1 ∧
      (0.99 : ℝ) ≤ (1 - r0) ^ 2 ∧ 0 < 1 - (Real.pi / 2) * r0 ∧ 0 < K' ∧
      (K' : ℝ) ≤ r0 * x ^ δ / (2 * Real.pi) ∧
      x ^ (-δ) = N / (100 * C₁ * x * Real.log x) ∧
      (16 / (1 - r0) ^ 2) * x / (((1 : ℕ).totient : ℝ) * N) ≤ (K' : ℝ) := by
  have hxpos : 0 < x := by linarith
  have hNpos : 0 < N := by linarith
  have hC1pos : 0 < C₁ := by linarith
  have hLpos : 0 < Real.log x := by linarith
  obtain ⟨hY1, hYlt⟩ := pY C₁ x N (Real.log x) hC300 hx21 hL20 hN1 hNx hNlow3
  obtain ⟨δ, hδpos, hδhalf, hxδ⟩ := pδ x _ hx21 hL20 hY1 hYlt
  obtain ⟨hr0pos, hr0lt, hr1, hcpos, -⟩ := pr0 (Real.log x) hL20
  have hQY : 1 / (100 * Real.log x) * (100 * C₁ * x * Real.log x / N) / (2 * Real.pi) =
      C₁ / (2 * Real.pi) * (x / N) := by
    field_simp
  obtain ⟨K', hK'pos, hK'le, hB⟩ := pK C₁ x N (1 / (100 * Real.log x))
    (100 * C₁ * x * Real.log x / N) hC300 hN1 hNx hr0pos hr1 hQY
  refine ⟨δ, 1 / (100 * Real.log x), K', hδpos, hδhalf, rfl, hr0pos, hr0lt, hr1, hcpos, hK'pos,
    ?_, ?_, hB⟩
  · rw [hxδ]; exact hK'le
  · rw [Real.rpow_neg hxpos.le, hxδ, inv_div]

end CharGapAux

open CharGapAux in
open Classical in
theorem _root_.P2MRelease.sol_HigherCarmichael_character_gap (hGRH : ABCarmichael.GRHStatement) :
    ∃ C₁ X₁ : ℝ, 1 ≤ C₁ ∧ ∀ x : ℝ, X₁ ≤ x → ∀ M : ℕ, 2 ≤ M → ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ x / 2 < (p : ℝ) ∧ (p : ℝ) ≤ x ∧ Nat.Coprime p M) → 1 ≤ P.card →
      Real.sqrt x * (Real.log x) ^ 2 * Real.log (M * x) ≤ (P.card : ℝ) / C₁ →
      ∃ S ⊆ P, (P.card : ℝ) / 2 ≤ (S.card : ℝ) ∧
        let toUnit : ℕ → (ZMod M)ˣ :=
          fun p => if h : Nat.Coprime p M then ZMod.unitOfCoprime p h else 1
        let D : Subgroup (ZMod M)ˣ := Subgroup.closure (toUnit '' (S : Set ℕ))
        ∀ ψ : D →* ℂˣ, ψ ≠ 1 →
          (S.card : ℝ) * ((P.card : ℝ) / (100 * C₁ * x * Real.log x)) ≤
            ∑ p : S, |Complex.arg (((ψ (⟨toUnit p.1,
              Subgroup.subset_closure ⟨p.1, p.2, rfl⟩⟩ : D)) : ℂˣ) : ℂ)| / (2 * Real.pi) := by
  classical
  obtain ⟨Kt, hKt, hK⟩ := CarmichaelShort.t12_prime_char_interval hGRH
  have hCsum := hCsum_of_t12 Kt hKt hK
  set Cs : ℝ := Kt + 1 with hCs
  have hCs1 : 1 ≤ Cs := by linarith
  refine ⟨max 300 (14 * Cs), Real.exp 20, le_trans (by norm_num) (le_max_left _ _), ?_⟩
  intro x hx M hM P hP hPne hcond
  set C₁ : ℝ := max 300 (14 * Cs) with hC₁
  have hC300 : 300 ≤ C₁ := le_max_left _ _
  have hC14 : 14 * Cs ≤ C₁ := le_max_right _ _
  have hC1pos : 0 < C₁ := by linarith
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hx21 : (21 : ℝ) ≤ x := le_trans (by have := Real.add_one_le_exp 20; linarith) hx
  have hx10 : (10 : ℝ) ≤ x := by linarith
  have hL20 : 20 ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).mpr hx
  set L : ℝ := Real.log x with hLdef
  have hLpos : 0 < L := by linarith
  haveI : NeZero M := ⟨by omega⟩
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
  have hPcop : ∀ p ∈ P, Nat.Coprime p M := fun p hp => (hP p hp).2.2.2
  set N : ℝ := (P.card : ℝ) with hNdef
  have hN1 : 1 ≤ N := by rw [hNdef]; exact_mod_cast hPne
  have hNpos : 0 < N := by linarith
  have hNx : N ≤ x := by
    have hsub : P ⊆ Finset.Icc 1 ⌊x⌋₊ := by
      intro p hp
      have hpp := hP p hp
      rw [Finset.mem_Icc]
      exact ⟨hpp.1.one_le, (Nat.le_floor_iff (by linarith)).mpr hpp.2.2.1⟩
    have hc := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hc
    have h1 : (P.card : ℝ) ≤ ((⌊x⌋₊ + 1 - 1 : ℕ) : ℝ) := by exact_mod_cast hc
    have h2 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hxpos.le
    simp only [Nat.add_sub_cancel] at h1
    linarith
  have hlogMx : L ≤ Real.log (M * x) := Real.log_le_log hxpos (by nlinarith)
  have hlogMxpos : 0 < Real.log (M * x) := by linarith
  have hsqpos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hxpos
  have hsqsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hxpos.le
  set W : ℝ := Real.sqrt x * Real.log (M * x) with hW
  have hWpos : 0 < W := by positivity
  have hNlow : C₁ * (W * L ^ 2) ≤ N := by
    have h := (le_div_iff₀ hC1pos).mp hcond
    have : Real.sqrt x * L ^ 2 * Real.log (M * x) = W * L ^ 2 := by rw [hW]; ring
    rw [this] at h
    linarith
  have hL2 : (1 : ℝ) ≤ L ^ 2 := by nlinarith
  have hNlow1 : 14 * Cs * W ≤ N := by
    have : C₁ * W ≤ C₁ * (W * L ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ hC1pos.le
      nlinarith
    have h14 : 14 * Cs * W ≤ C₁ * W := mul_le_mul_of_nonneg_right hC14 hWpos.le
    linarith
  have hNlow3 : C₁ * Real.sqrt x * L ^ 3 ≤ N := by
    have : C₁ * Real.sqrt x * L ^ 3 ≤ C₁ * (W * L ^ 2) := by
      have h : L ^ 3 ≤ Real.log (M * x) * L ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_right hlogMx (sq_nonneg L)]
      have : Real.sqrt x * L ^ 3 ≤ W * L ^ 2 := by
        calc Real.sqrt x * L ^ 3 ≤ Real.sqrt x * (Real.log (M * x) * L ^ 2) :=
              mul_le_mul_of_nonneg_left h hsqpos.le
          _ = W * L ^ 2 := by rw [hW]; ring
      nlinarith
    linarith
  obtain ⟨δ, r0, K', hδpos, hδhalf, hr0, hr0pos, hr0lt, hr1, hcpos, hK'pos, hK'le, hxnδ, hB⟩ :=
    params C₁ x N hC300 hx21 hL20 hN1 hNx hNlow3
  set H : Subgroup (ZMod M)ˣ :=
    (Subgroup.closure ({(-1 : (ZMod 1)ˣ)} : Set (ZMod 1)ˣ)).comap (ZMod.unitsMap (one_dvd M)) with hH
  have hPH : ∀ p (hp : p ∈ P), ZMod.unitOfCoprime p (hPcop p hp) ∈ H := by
    intro p hp
    rw [hH, Subgroup.mem_comap]
    have : ZMod.unitsMap (one_dvd M) (ZMod.unitOfCoprime p (hPcop p hp)) = 1 :=
      Units.ext (Subsingleton.elim _ _)
    rw [this]
    exact one_mem _
  have hPprog : ∀ p ∈ P, p ∈ ((Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime).filter
      (fun p => p % 1 = 1 - 1) := by
    intro p hp
    have hpp := hP p hp
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨⟨?_, hpp.1⟩, by omega⟩
    have := (Nat.le_floor_iff (by linarith)).mpr hpp.2.2.1
    omega
  let a : ↥P → (ZMod M)ˣ := fun q => ZMod.unitOfCoprime q.1 (hPcop q.1 q.2)
  have hFcard : (Fintype.card ↥P : ℝ) = (P.card : ℝ) := by simp [Fintype.card_coe]
  have hCsW : 0 ≤ Cs * W := by positivity
  have hcb : ∀ T : Finset ↥P, (Fintype.card ↥P : ℝ) / 2 ≤ (T.card : ℝ) →
      ((Subgroup.closure (a '' (T : Set ↥P))).relIndex H : ℝ) ≤ (K' : ℝ) ∧
      (Nat.card {φ : AddChar (Additive ↥(Subgroup.closure (a '' (T : Set ↥P)))) ℂ //
        (∑ p ∈ T, if hp : p ∈ T then
            ‖(1 : ℂ) - φ (Additive.ofMul
              (⟨a p, Subgroup.subset_closure ⟨p, hp, rfl⟩⟩ :
                ↥(Subgroup.closure (a '' (T : Set ↥P)))))‖
          else 0) / (T.card : ℝ) ≤ r0} : ℝ) ≤ (K' : ℝ) := by
    intro T hT
    rw [hFcard] at hT
    have hTP : (P.card : ℝ) / 2 ≤ (T.card : ℝ) := hT
    have hcardimg : (T.image Subtype.val).card = T.card :=
      Finset.card_image_of_injective _ Subtype.val_injective
    have h7 : 7 * Cs * W ≤ (T.card : ℝ) := by linarith
    have hsmall : 3 * Cs * (Real.sqrt x * Real.log (M * x)) ≤
        ((T.image Subtype.val).card : ℝ) * (1 - r0) ^ 2 / 2 := by
      rw [hcardimg]
      have := mul_le_mul h7 hr1 (by norm_num) (by positivity)
      nlinarith
    have h := HigherCarmichael.p210e_char_bound (A := 1) (M := M) (one_dvd M) Nat.one_pos H hH x r0 hx10 hr0pos.le hr0lt
      Cs (by linarith) hCsum P hPne hPcop hPprog hPH T hTP hsmall
    exact ⟨le_trans h.1 hB, le_trans h.2 hB⟩
  have hret : (1 / 2 : ℝ) ≤ (1 - (Real.pi / 2) * r0) ^ (Nat.log2 K' + 1) :=
    retention_bound_subset K' hx10 hδpos hδhalf hr0 hK'pos hK'le
  obtain ⟨Ssub, hSsub_half, hgapDT⟩ := HigherCarmichael.p210e_select (G := (ZMod M)ˣ) (P := ↥P) a
    (H := H) (fun q => hPH q.1 q.2) x δ r0 hxpos hδpos hr0pos.le hcpos K' hK'pos hK'le
    (by rw [Fintype.card_coe]; omega) hret
    (fun T hT => by
      have := (hcb T hT).1
      exact_mod_cast this)
    (fun T hT => by
      have := (hcb T hT).2
      exact_mod_cast this)
  let toUnit : ℕ → (ZMod M)ˣ :=
    fun p => if h : Nat.Coprime p M then ZMod.unitOfCoprime p h else 1
  have htoUnit_a : ∀ q : ↥P, toUnit q.1 = a q := by
    intro q
    dsimp [toUnit, a]
    rw [dif_pos (hPcop q.1 q.2)]
  let S : Finset ℕ := Ssub.image Subtype.val
  have hcardS : S.card = Ssub.card :=
    Finset.card_image_of_injective Ssub Subtype.val_injective
  have hSP : S ⊆ P := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact q.2
  have hShalf : (P.card : ℝ) / 2 ≤ (S.card : ℝ) := by
    have hcR : (S.card : ℝ) = (Ssub.card : ℝ) := by exact_mod_cast hcardS
    rw [hcR, ← hFcard]
    exact hSsub_half
  refine ⟨S, hSP, hShalf, ?_⟩
  intro toUnit' D
  have hD_eq_S : DT a Ssub = D := by
    dsimp [DT, D, S]
    congr 1
    ext y
    constructor
    · rintro ⟨q, hq, rfl⟩
      refine ⟨q.1, ?_, htoUnit_a q⟩
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨q, hq, rfl⟩)
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
      exact ⟨q, hq, (htoUnit_a q).symm⟩
  have hmem_Ssub : ∀ q (hq : q ∈ Ssub), toUnit q.1 ∈ D := by
    intro q hq
    exact Subgroup.subset_closure ⟨q.1, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨q, hq, rfl⟩), rfl⟩
  have hgap_Ssub := gap_target_of_DT (a := a) (toUnit := toUnit) htoUnit_a
    Ssub x δ hgapDT D hD_eq_S hmem_Ssub
  intro ψ hψ
  have hg := hgap_Ssub ψ hψ
  rw [hxnδ] at hg
  have hcR : (S.card : ℝ) = (Ssub.card : ℝ) := by exact_mod_cast hcardS
  rw [hcR]
  refine le_trans hg (le_of_eq ?_)
  let g : ℕ → ℝ := fun n => if h : n ∈ S then
    |Complex.arg (((ψ (⟨toUnit n, Subgroup.subset_closure ⟨n, h, rfl⟩⟩ : D)) : ℂˣ) : ℂ)| /
      (2 * Real.pi) else 0
  have hSub : (∑ q : Ssub, |Complex.arg (((ψ (⟨toUnit q.1.1, hmem_Ssub q.1 q.2⟩ : D)) : ℂˣ) : ℂ)| /
      (2 * Real.pi)) = ∑ q ∈ Ssub, g q.1 := by
    rw [← Finset.sum_coe_sort Ssub (fun q : ↥P => g q.1)]
    apply Finset.sum_congr rfl
    intro q hq
    dsimp [g]
    rw [dif_pos (Finset.mem_image.mpr ⟨q.1, q.2, rfl⟩ : q.1.1 ∈ S)]
  have hImage : (∑ q ∈ Ssub, g q.1) = ∑ n ∈ S, g n := by
    dsimp [S]
    rw [Finset.sum_image (s := Ssub) (g := Subtype.val) (f := g)
      (by intro x _ y _ h; exact Subtype.ext h)]
  have hSsum : (∑ p : S, |Complex.arg (((ψ (⟨toUnit p.1,
      Subgroup.subset_closure ⟨p.1, p.2, rfl⟩⟩ : D)) : ℂˣ) : ℂ)| / (2 * Real.pi)) = ∑ n ∈ S, g n := by
    rw [← Finset.sum_coe_sort S g]
    apply Finset.sum_congr rfl
    intro p hp
    dsimp [g]
    rw [dif_pos p.2]
  rw [hSub, hImage, ← hSsum]
