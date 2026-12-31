/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246n_localize`, Prove2Me theorem ec80fae4-f4d8-547e-892c-7633572ca199
  https://prove2.me/theorems/ec80fae4-f4d8-547e-892c-7633572ca199
Submission 9b73f691-3c7d-414c-b417-a22a738a95a8 by vincentmele,
  submitted 2026-12-30 04:24 UTC, accepted 2026-12-30 04:26 UTC.
Statement by vincentmele, published 2026-12-30 04:18 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 04:26 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246n_localize`;
  3 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

/-! A character `χ` modulo `k` with `χ ^ r = 1`, `r` a prime not dividing `k`, is a product of characters modulo the
primes of `k`. The reduction `(ℤ/k)ˣ → (ℤ/rad k)ˣ` has kernel of order `k / rad k`, prime to `r`, so `χ` is trivial on it
and factors through `(ℤ/rad k)ˣ ≅ ∏_{ℓ ∣ k} (ℤ/ℓ)ˣ` (Chinese remainder theorem). -/

namespace LarsenShiftedCarmichael.P246nLZ

open Finset Function

private lemma lz_val_pow {k r : ℕ} (χ : DirichletCharacter ℂ k) (hχ : χ ^ r = 1) (u : (ZMod k)ˣ) :
    (χ.toUnitHom u) ^ r = 1 := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, MulChar.coe_toUnitHom, ← MulChar.pow_apply_coe, hχ, MulChar.one_apply_coe,
    Units.val_one]

/-- The radical `∏_{p ∣ k} p` and the order of the kernel of reduction modulo it. -/
private lemma lz_card_ker (k : ℕ) (hk : 0 < k) (R : ℕ) (hR : R = ∏ p ∈ k.primeFactors, p) (hRk : R ∣ k) :
    Nat.card (ZMod.unitsMap hRk).ker = k / R := by
  haveI : NeZero k := ⟨hk.ne'⟩
  have hR0 : 0 < R := by
    rw [hR]
    exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  haveI : NeZero R := ⟨hR0.ne'⟩
  have hπs : Function.Surjective (ZMod.unitsMap hRk) := ZMod.unitsMap_surjective hRk
  have h1 : Nat.card (ZMod k)ˣ = Nat.card ((ZMod k)ˣ ⧸ (ZMod.unitsMap hRk).ker) *
      Nat.card (ZMod.unitsMap hRk).ker := Subgroup.card_eq_card_quotient_mul_card_subgroup _
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _ hπs).toEquiv, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, ZMod.card_units_eq_totient] at h1
  have hpf : R.primeFactors = k.primeFactors := by
    rw [hR]
    exact Nat.primeFactors_prod fun p hp => Nat.prime_of_mem_primeFactors hp
  have h2 := Nat.totient_mul_prod_primeFactors k
  have h3 := Nat.totient_mul_prod_primeFactors R
  rw [hpf, ← hR] at h3
  -- h3 : φ R * R = R * T, so φ R = T; h2 : φ k * R = k * T
  rw [← hR] at h2
  have hT : Nat.totient R = ∏ p ∈ k.primeFactors, (p - 1) := by
    have := h3
    rw [mul_comm] at this
    exact Nat.eq_of_mul_eq_mul_left hR0 this
  have hTpos : 0 < ∏ p ∈ k.primeFactors, (p - 1) := Finset.prod_pos fun p hp =>
    Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt
  rw [h1, hT] at h2
  -- (T * |ker|) * R = k * T
  have h4 : Nat.card (ZMod.unitsMap hRk).ker * R = k := by
    have : (∏ p ∈ k.primeFactors, (p - 1)) * (Nat.card (ZMod.unitsMap hRk).ker * R) =
        (∏ p ∈ k.primeFactors, (p - 1)) * k := by
      rw [← mul_assoc, h2, mul_comm]
    exact Nat.eq_of_mul_eq_mul_left hTpos this
  exact (Nat.div_eq_of_eq_mul_left hR0 h4.symm).symm

private lemma lz_main (k r : ℕ) (hk : 0 < k) (hr : r.Prime) (hrk : ¬ r ∣ k)
    (χ : DirichletCharacter ℂ k) (hχ : χ ^ r = 1) :
    ∃ ψ : (ℓ : ℕ) → DirichletCharacter ℂ ℓ, (∀ ℓ, ψ ℓ ^ r = 1) ∧
      ∀ n : ℕ, n.Coprime k → χ (n : ZMod k) = ∏ ℓ ∈ k.primeFactors, ψ ℓ (n : ZMod ℓ) := by
  classical
  haveI : NeZero k := ⟨hk.ne'⟩
  let a : k.primeFactors → ℕ := fun i => (i : ℕ)
  have hcop : Pairwise (Nat.Coprime on a) := by
    intro i j hij
    exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors i.2) (Nat.prime_of_mem_primeFactors j.2)).mpr
      (fun h => hij (Subtype.ext h))
  have hRdef : ∏ i, a i = ∏ p ∈ k.primeFactors, p := Finset.prod_coe_sort k.primeFactors (fun p => p)
  have hRk : (∏ i, a i) ∣ k := hRdef ▸ Nat.prod_primeFactors_dvd k
  have hπs : Function.Surjective (ZMod.unitsMap hRk) := ZMod.unitsMap_surjective hRk
  have hker : (ZMod.unitsMap hRk).ker ≤ χ.toUnitHom.ker := by
    intro u hu
    rw [MonoidHom.mem_ker]
    have hcard := lz_card_ker k hk _ hRdef hRk
    have h1 : u ^ (k / ∏ i, a i) = 1 := by
      have := pow_card_eq_one' (G := (ZMod.unitsMap hRk).ker) (x := ⟨u, hu⟩)
      rw [hcard] at this
      exact congrArg Subtype.val this
    have h2 : (χ.toUnitHom u) ^ (k / ∏ i, a i) = 1 := by rw [← map_pow, h1, map_one]
    have hcop' : Nat.Coprime r (k / ∏ i, a i) :=
      (Nat.Prime.coprime_iff_not_dvd hr).mpr (fun h => hrk (h.trans (Nat.div_dvd_of_dvd hRk)))
    exact (pow_eq_one_iff_of_coprime hcop').mp ⟨lz_val_pow χ hχ u, h2⟩
  let φ₀ : (ZMod (∏ i, a i))ˣ →* ℂˣ := (ZMod.unitsMap hRk).liftOfSurjective hπs ⟨χ.toUnitHom, hker⟩
  have hφ₀ : ∀ u, φ₀ (ZMod.unitsMap hRk u) = χ.toUnitHom u := fun u =>
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ u
  have hφ₀r : ∀ v, (φ₀ v) ^ r = 1 := by
    intro v
    obtain ⟨u, rfl⟩ := hπs v
    rw [hφ₀]
    exact lz_val_pow χ hχ u
  let cu : (ZMod (∏ i, a i))ˣ ≃* Π i, (ZMod (a i))ˣ :=
    (Units.mapEquiv (ZMod.prodEquivPi a hcop).toMulEquiv).trans MulEquiv.piUnits
  let φ₁ : (Π i, (ZMod (a i))ˣ) →* ℂˣ := φ₀.comp cu.symm.toMonoidHom
  let ψ : (ℓ : ℕ) → DirichletCharacter ℂ ℓ := fun ℓ =>
    if h : ℓ ∈ k.primeFactors then
      MulChar.ofUnitHom (φ₁.comp (MonoidHom.mulSingle (fun i => (ZMod (a i))ˣ) ⟨ℓ, h⟩))
    else 1
  refine ⟨ψ, ?_, ?_⟩
  · intro ℓ
    by_cases h : ℓ ∈ k.primeFactors
    · rw [MulChar.eq_one_iff]
      intro v
      simp only [ψ, dif_pos h]
      rw [MulChar.pow_apply_coe, MulChar.ofUnitHom_coe, ← Units.val_pow_eq_pow_val]
      simp only [MonoidHom.coe_comp, Function.comp_apply, φ₁]
      rw [hφ₀r, Units.val_one]
    · simp only [ψ, dif_neg h, one_pow]
  · intro n hn
    let u := ZMod.unitOfCoprime n hn
    have hu : (u : ZMod k) = n := ZMod.coe_unitOfCoprime n hn
    have hcu : ∀ i, ((cu (ZMod.unitsMap hRk u)) i : ZMod (a i)) = (n : ZMod (a i)) := by
      intro i
      show (ZMod.prodEquivPi a hcop) ((ZMod.unitsMap hRk u : (ZMod (∏ i, a i))ˣ) : ZMod (∏ i, a i)) i =
        (n : ZMod (a i))
      rw [ZMod.prodEquivPi_apply, ZMod.unitsMap_def, Units.coe_map, MonoidHom.coe_coe, ZMod.castHom_apply,
        ZMod.castHom_apply, hu, ZMod.cast_natCast hRk,
        ZMod.cast_natCast (Finset.dvd_prod_of_mem a (Finset.mem_univ i))]
    rw [← hu, ← MulChar.coe_toUnitHom, ← hφ₀]
    have hφ₁ : φ₀ (ZMod.unitsMap hRk u) = φ₁ (cu (ZMod.unitsMap hRk u)) := by
      simp only [φ₁, MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom,
        MulEquiv.symm_apply_apply]
    rw [hφ₁, ← Finset.univ_prod_mulSingle (cu (ZMod.unitsMap hRk u)), map_prod, Units.coe_prod,
      ← Finset.prod_coe_sort k.primeFactors]
    apply Finset.prod_congr rfl
    intro i _
    have hcop_i : n.Coprime (i : ℕ) := Nat.Coprime.coprime_dvd_right
      (Nat.dvd_of_mem_primeFactors i.2) hn
    have hv : ((n : ZMod (i : ℕ))) = ((cu (ZMod.unitsMap hRk u)) i : ZMod (a i)) := (hcu i).symm
    simp only [ψ, dif_pos i.2]
    rw [hv, MulChar.ofUnitHom_coe]
    rfl

end LarsenShiftedCarmichael.P246nLZ

open LarsenShiftedCarmichael.P246nLZ in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246n_localize (k r : ℕ) (hk : 0 < k) (hr : r.Prime) (hrk : ¬ r ∣ k)
    (χ : DirichletCharacter ℂ k) (hχ : χ ^ r = 1) :
    ∃ (S : Finset ℕ) (ψ : (ℓ : ℕ) → DirichletCharacter ℂ ℓ), S ⊆ k.primeFactors ∧
      (∀ ℓ ∈ S, ψ ℓ ≠ 1 ∧ ψ ℓ ^ r = 1) ∧ (∀ ℓ ∉ S, ψ ℓ = 1) ∧
      ∀ n : ℕ, n.Coprime k → χ (n : ZMod k) = ∏ ℓ ∈ S, ψ ℓ (n : ZMod ℓ) := by
  classical
  obtain ⟨ψ, hψr, hψ⟩ := lz_main k r hk hr hrk χ hχ
  let S := k.primeFactors.filter (fun ℓ => ψ ℓ ≠ 1)
  refine ⟨S, fun ℓ => if ℓ ∈ S then ψ ℓ else 1, Finset.filter_subset _ _, ?_, ?_, ?_⟩
  · intro ℓ hℓ
    simp only [if_pos hℓ]
    exact ⟨(Finset.mem_filter.mp hℓ).2, hψr ℓ⟩
  · intro ℓ hℓ
    simp only [if_neg hℓ]
  · intro n hn
    rw [hψ n hn, ← Finset.prod_filter_mul_prod_filter_not k.primeFactors (fun ℓ => ψ ℓ ≠ 1)]
    have h1 : ∏ ℓ ∈ k.primeFactors.filter (fun ℓ => ¬ ψ ℓ ≠ 1), ψ ℓ (n : ZMod ℓ) = 1 := by
      apply Finset.prod_eq_one
      intro ℓ hℓ
      obtain ⟨hℓk, hℓ1⟩ := Finset.mem_filter.mp hℓ
      rw [not_not] at hℓ1
      rw [hℓ1]
      apply MulChar.one_apply
      exact (ZMod.isUnit_iff_coprime n ℓ).mpr
        (Nat.Coprime.coprime_dvd_right (Nat.dvd_of_mem_primeFactors hℓk) hn)
    rw [h1, mul_one]
    apply Finset.prod_congr rfl
    intro ℓ hℓ
    show ψ ℓ (n : ZMod ℓ) = (if ℓ ∈ S then ψ ℓ else 1) (n : ZMod ℓ)
    rw [if_pos (show ℓ ∈ S from hℓ)]
