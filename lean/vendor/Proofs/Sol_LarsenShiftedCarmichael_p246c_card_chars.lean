/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246c_card_chars`, Prove2Me theorem 91fa1698-c2af-5a20-9a00-9fd299eca6cc
  https://prove2.me/theorems/91fa1698-c2af-5a20-9a00-9fd299eca6cc
Submission 6a72927d-56b0-44d1-92ff-e3b555db09b9 by vincentmele,
  submitted 2026-12-28 01:11 UTC, accepted 2026-12-28 01:12 UTC.
Statement by vincentmele, published 2026-12-28 01:07 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-28 01:12 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246c_card_chars`;
  6 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

open LarsenShiftedCarmichael

/-- Homomorphisms `G → ℂˣ` all of whose values are `N`-th roots of unity. -/
private abbrev p246cHomN (G : Type) [CommGroup G] (N : ℕ) : Type := {φ : G →* ℂˣ // ∀ x, φ x ^ N = 1}

private lemma p246c_homN_finite (G : Type) [CommGroup G] [Finite G] (N : ℕ) (hN : 0 < N) : Finite (p246cHomN G N) := by
  have : NeZero N := ⟨hN.ne'⟩
  have : Finite (rootsOfUnity N ℂ) := inferInstance
  let f : p246cHomN G N → (G → rootsOfUnity N ℂ) := fun φ x => ⟨φ.1 x, (mem_rootsOfUnity _ _).2 (φ.2 x)⟩
  refine Finite.of_injective f fun φ ψ h => ?_
  refine Subtype.ext (MonoidHom.ext fun x => ?_)
  have := congrArg Subtype.val (congrFun h x)
  simpa [f] using this

private lemma p246c_homN_cyclic (G : Type) [CommGroup G] [Finite G] [IsCyclic G] (N : ℕ) (hN : 0 < N) :
    Nat.card (p246cHomN G N) ≤ N := by
  have : NeZero N := ⟨hN.ne'⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  let f : p246cHomN G N → rootsOfUnity N ℂ := fun φ => ⟨φ.1 g, (mem_rootsOfUnity _ _).2 (φ.2 g)⟩
  have hinj : Function.Injective f := by
    intro φ ψ h
    have h1 : φ.1 g = ψ.1 g := congrArg Subtype.val h
    refine Subtype.ext (MonoidHom.ext fun x => ?_)
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hg x)
    simp [h1]
  calc Nat.card (p246cHomN G N) ≤ Nat.card (rootsOfUnity N ℂ) := Nat.card_le_card_of_injective f hinj
    _ = N := Complex.card_rootsOfUnity N

private lemma p246c_homN_trivial (G : Type) [CommGroup G] [Subsingleton G] (N : ℕ) : Nat.card (p246cHomN G N) ≤ 1 := by
  have : Subsingleton (p246cHomN G N) := ⟨fun φ ψ => by
    refine Subtype.ext (MonoidHom.ext fun x => ?_)
    rw [Subsingleton.elim x 1, map_one, map_one]⟩
  exact Finite.card_le_one_iff_subsingleton.2 inferInstance

private lemma p246c_homN_prod (G H K : Type) [CommGroup G] [CommGroup H] [CommGroup K] [Finite H] [Finite K]
    (N : ℕ) (hN : 0 < N) (e : G ≃* H × K) :
    Nat.card (p246cHomN G N) ≤ Nat.card (p246cHomN H N) * Nat.card (p246cHomN K N) := by
  have := p246c_homN_finite H N hN
  have := p246c_homN_finite K N hN
  let f : p246cHomN G N → p246cHomN H N × p246cHomN K N := fun φ =>
    (⟨φ.1.comp (e.symm.toMonoidHom.comp (MonoidHom.inl H K)), fun x => φ.2 _⟩,
     ⟨φ.1.comp (e.symm.toMonoidHom.comp (MonoidHom.inr H K)), fun x => φ.2 _⟩)
  have hinj : Function.Injective f := by
    intro φ ψ h
    have a1 : ∀ u : H, φ.1 (e.symm (u, 1)) = ψ.1 (e.symm (u, 1)) := fun u => by
      have := congrArg (fun z => (z.1.1 : H →* ℂˣ) u) h
      simpa [f] using this
    have a2 : ∀ v : K, φ.1 (e.symm (1, v)) = ψ.1 (e.symm (1, v)) := fun v => by
      have := congrArg (fun z => (z.2.1 : K →* ℂˣ) v) h
      simpa [f] using this
    refine Subtype.ext (MonoidHom.ext fun x => ?_)
    obtain ⟨⟨u, v⟩, rfl⟩ := e.symm.surjective x
    have hx : e.symm (u, v) = e.symm (u, 1) * e.symm (1, v) := by
      rw [← map_mul]; simp
    rw [hx, map_mul, map_mul, a1, a2]
  have : Finite (p246cHomN H N × p246cHomN K N) := inferInstance
  calc Nat.card (p246cHomN G N) ≤ Nat.card (p246cHomN H N × p246cHomN K N) := Nat.card_le_card_of_injective f hinj
    _ = _ := Nat.card_prod _ _

private lemma p246c_homN_units (N : ℕ) (hN : 0 < N) (q : ℕ) (hq : Odd q) :
    Nat.card (p246cHomN (ZMod q)ˣ N) ≤ N ^ q.primeFactors.card := by
  induction q using Nat.recOnPosPrimePosCoprime with
  | zero => exact absurd hq (by simp)
  | one =>
    have : Subsingleton (ZMod 1)ˣ := inferInstance
    simpa using p246c_homN_trivial (ZMod 1)ˣ N
  | prime_pow p k hp hk =>
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.2 hq) (by simpa [Nat.even_pow] using hk.ne')
    have : NeZero (p ^ k) := ⟨(pow_pos hp.pos k).ne'⟩
    have := ZMod.isCyclic_units_of_prime_pow p hp hp2 k
    rw [Nat.primeFactors_prime_pow hk.ne' hp]
    simpa using p246c_homN_cyclic (ZMod (p ^ k))ˣ N hN
  | coprime a b ha hb hab iha ihb =>
    have hao : Odd a := (Nat.odd_mul.1 hq).1
    have hbo : Odd b := (Nat.odd_mul.1 hq).2
    have : NeZero a := ⟨by omega⟩
    have : NeZero b := ⟨by omega⟩
    have : NeZero (a * b) := ⟨by positivity⟩
    let e : (ZMod (a * b))ˣ ≃* (ZMod a)ˣ × (ZMod b)ˣ :=
      (Units.mapEquiv (ZMod.chineseRemainder hab).toMulEquiv).trans MulEquiv.prodUnits
    have h1 := p246c_homN_prod (ZMod (a * b))ˣ (ZMod a)ˣ (ZMod b)ˣ N hN e
    rw [Nat.Coprime.primeFactors_mul hab, Finset.card_union_of_disjoint hab.disjoint_primeFactors, pow_add]
    exact h1.trans (Nat.mul_le_mul (iha hao) (ihb hbo))

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246c_card_chars (T q : ℕ) (hq : Odd q) :
    (chars2T T q).card ≤ 2 ^ (T * q.primeFactors.card) := by
  have hN : 0 < 2 ^ T := by positivity
  have := p246c_homN_finite (ZMod q)ˣ (2 ^ T) hN
  let f : chars2T T q → p246cHomN (ZMod q)ˣ (2 ^ T) := fun χ =>
    ⟨MulChar.equivToUnitHom χ.1, fun x => by
      have h : χ.1 ^ (2 ^ T) = 1 := by
        classical
        have := χ.2
        simp only [chars2T, Finset.mem_filter] at this
        exact this.2.2
      apply Units.ext
      have := congrArg (fun ψ : DirichletCharacter ℂ q => ψ (x : ZMod q)) h
      simpa [MulChar.pow_apply_coe, MulChar.coe_equivToUnitHom] using this⟩
  have hinj : Function.Injective f := by
    intro χ ψ h
    exact Subtype.ext (MulChar.equivToUnitHom.injective (congrArg Subtype.val h))
  calc (chars2T T q).card = Nat.card (chars2T T q) := (Nat.card_eq_finsetCard _).symm
    _ ≤ Nat.card (p246cHomN (ZMod q)ˣ (2 ^ T)) := Nat.card_le_card_of_injective f hinj
    _ ≤ (2 ^ T) ^ q.primeFactors.card := p246c_homN_units _ hN q hq
    _ = 2 ^ (T * q.primeFactors.card) := by rw [← pow_mul]
