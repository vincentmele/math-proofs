/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `HigherCarmichael.p210h_necessity`, Prove2Me theorem c3a951fc-44bd-50cc-914c-5415bb9201d7
  https://prove2.me/theorems/c3a951fc-44bd-50cc-914c-5415bb9201d7
Submission 42310da2-604e-4846-b676-e922edf32726 by vincentmele,
  submitted 2026-12-24 16:59 UTC, accepted 2026-12-24 16:59 UTC.
Statement by vincentmele, published 2026-12-24 16:57 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-24 16:59 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_HigherCarmichael_p210h_necessity`;
  6 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ABCarmichael
import Definitions.Def_HigherCarmichael
open Real Filter
open scoped Topology

open Polynomial
open ShuniaWilliams

namespace A6b

private lemma zmod_ringHom_eq_id {n : ℕ} [NeZero n] (f : ZMod n →+* ZMod n) : f = RingHom.id (ZMod n) := by
  ext x
  change f x = x
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  rw [map_natCast]
  exact ZMod.natCast_zmod_val x

private lemma squarefree_of_zmod_pow_self {n : ℕ} (hn : 1 < n)
    (hpow : ∀ x : ZMod n, x ^ n = x) : Squarefree n := by
  by_contra h
  rw [Nat.squarefree_iff_prime_squarefree] at h
  push_neg at h
  obtain ⟨p, hp, hp2n⟩ := h
  have hp2pos : 0 < p ^ 2 := pow_pos hp.pos 2
  haveI : NeZero (p ^ 2) := ⟨Nat.ne_of_gt hp2pos⟩
  have hp2n' : p ^ 2 ∣ n := by simpa [pow_two] using hp2n
  let φ : ZMod n →+* ZMod (p ^ 2) := ZMod.castHom hp2n' (ZMod (p ^ 2))
  have h := congrArg φ (hpow (p : ZMod n))
  have hpcast : φ (p : ZMod n) = (p : ZMod (p ^ 2)) := by
    simp [φ]
  have h' : (p : ZMod (p ^ 2)) ^ n = (p : ZMod (p ^ 2)) := by
    simpa [φ, map_pow, hpcast] using h
  have hn2 : 2 ≤ n := by omega
  have hp2sq : (p : ZMod (p ^ 2)) ^ 2 = 0 := by
    rw [← Nat.cast_pow]
    exact (ZMod.natCast_eq_zero_iff (p ^ 2) (p ^ 2)).2 dvd_rfl
  have hzero : (p : ZMod (p ^ 2)) ^ n = 0 := by
    obtain ⟨k, hk⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    rw [hk, pow_add, hp2sq, mul_zero]
  rw [hzero] at h'
  have hpne : (p : ZMod (p ^ 2)) ≠ 0 := by
    intro hp0
    have hdiv : p ^ 2 ∣ p := (ZMod.natCast_eq_zero_iff p (p ^ 2)).1 hp0
    have hle : p ^ 2 ≤ p := Nat.le_of_dvd hp.pos hdiv
    nlinarith [hp.two_le]
  exact hpne h'.symm


private lemma castHom_eq_algebraMap_castHom {p n : ℕ} [Fact p.Prime] (hpdiv : p ∣ n)
    (A : Type*) [CommRing A] [CharP A p] [Algebra (ZMod p) A] [NeZero n]
    (a : ZMod n) :
    ZMod.castHom hpdiv A a =
      algebraMap (ZMod p) A (ZMod.castHom hpdiv (ZMod p) a) := by
  have ha : ((a.val : ℕ) : ZMod n) = a := ZMod.natCast_zmod_val a
  calc
    ZMod.castHom hpdiv A a =
        ZMod.castHom hpdiv A ((a.val : ℕ) : ZMod n) := by rw [ha]
    _ = (a.val : A) := by exact map_natCast (ZMod.castHom hpdiv A) a.val
    _ = algebraMap (ZMod p) A ((a.val : ℕ) : ZMod p) := by
      exact (map_natCast (algebraMap (ZMod p) A) a.val).symm
    _ = algebraMap (ZMod p) A
          (ZMod.castHom hpdiv (ZMod p) ((a.val : ℕ) : ZMod n)) := by
      rw [map_natCast (ZMod.castHom hpdiv (ZMod p)) a.val]
    _ = algebraMap (ZMod p) A (ZMod.castHom hpdiv (ZMod p) a) := by rw [ha]

private lemma span_top_of_scalar_eq {p n : ℕ} [Fact p.Prime] (hpdiv : p ∣ n)
    (A : Type*) [CommRing A] [Algebra (ZMod p) A] [Algebra (ZMod n) A] [NeZero n]
    (hmap : ∀ a : ZMod n, algebraMap (ZMod n) A a =
      algebraMap (ZMod p) A (ZMod.castHom hpdiv (ZMod p) a))
    (s : Set A) (h : Submodule.span (ZMod p) s = ⊤) :
    Submodule.span (ZMod n) s = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx' : x ∈ Submodule.span (ZMod p) s := by rw [h]; trivial
  refine Submodule.span_induction (p := fun y _ => y ∈ Submodule.span (ZMod n) s)
    ?_ ?_ ?_ ?_ hx'
  · intro y hy
    exact Submodule.subset_span hy
  · exact Submodule.zero_mem _
  · intro y z hy hz ihy ihz
    exact Submodule.add_mem _ ihy ihz
  · intro a y hy ihy
    obtain ⟨b, hb⟩ := ZMod.castHom_surjective hpdiv a
    have hscalar : b • y = a • y := by
      rw [Algebra.smul_def, Algebra.smul_def]
      rw [hmap b, hb]
    rw [← hscalar]
    exact Submodule.smul_mem _ b ihy

private lemma forward_squarefree {m n : ℕ} (hm : 1 ≤ m) (hn : 1 < n) (hc : IsCarmichaelOfOrder m n) :
    Squarefree n := by
  obtain ⟨h1, hnc, hadd⟩ := hc
  let s : Finset (ZMod n) := {1}
  have hs : s.card ≤ m := by simp [s]; omega
  have hspan : Submodule.span (ZMod n) (s : Set (ZMod n)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x = x • (1 : ZMod n) := by simp
    rw [hx]
    exact Submodule.smul_mem _ x (Submodule.subset_span (by simp [s]))
  have haddR : ∀ x y : ZMod n, (x + y) ^ n = x ^ n + y ^ n :=
    fun x y => hadd (ZMod n) ⟨s, hs, hspan⟩ x y
  haveI : NeZero n := ⟨by omega⟩
  let f : ZMod n →+* ZMod n :=
  { toFun := fun x => x ^ n
    map_one' := one_pow n
    map_mul' := fun x y => mul_pow x y n
    map_zero' := by
      have hn0 : n ≠ 0 := by omega
      exact zero_pow hn0
    map_add' := fun x y => haddR x y }
  have hfid : f = RingHom.id (ZMod n) := zmod_ringHom_eq_id f
  have hpow : ∀ x : ZMod n, x ^ n = x := by
    intro x
    have h := RingHom.congr_fun hfid x
    simpa [f, RingHom.id_apply] using h
  exact squarefree_of_zmod_pow_self hn hpow

private lemma forward_congruence {m n : ℕ} (hm : 1 ≤ m) (hn : 1 < n) (hc : IsCarmichaelOfOrder m n)
    {p : ℕ} (hp : p ∈ n.primeFactors) {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ m) :
    ∃ i : ℕ, n % (p ^ r - 1) = p ^ i % (p ^ r - 1) := by
  obtain ⟨h1, hnc, hadd⟩ := hc
  have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpdiv : p ∣ n := Nat.dvd_of_mem_primeFactors hp
  haveI : Fact p.Prime := ⟨hpprime⟩
  haveI : NeZero n := ⟨by omega⟩
  let F := GaloisField p r
  haveI : Fintype F := Fintype.ofFinite F
  haveI : Algebra (ZMod n) F := ZMod.algebra' F p hpdiv
  classical
  let b := Module.finBasis (ZMod p) F
  let s : Finset F := Finset.univ.image (fun i => b i)
  have hr0 : r ≠ 0 := by omega
  have hfr : Module.finrank (ZMod p) F = r := GaloisField.finrank p hr0
  have hcard : s.card ≤ m := by
    have h1 : s.card ≤ Fintype.card (Fin (Module.finrank (ZMod p) F)) := by
      simpa [s] using Finset.card_image_le (s := Finset.univ) (f := fun i => b i)
    rw [Fintype.card_fin, hfr] at h1
    omega
  have hspan_p : Submodule.span (ZMod p) (s : Set F) = ⊤ := by
    have hb : Submodule.span (ZMod p) (Set.range b) = ⊤ := b.span_eq
    have hsrange : (s : Set F) = Set.range b := by
      ext x
      simp [s]
    rwa [hsrange]
  have hspan : Submodule.span (ZMod n) (s : Set F) = ⊤ := by
    apply span_top_of_scalar_eq hpdiv F
    · have hmap_ring : algebraMap (ZMod n) F = ZMod.castHom hpdiv F := by
        ext a
        rw [← ZMod.natCast_zmod_val a, map_natCast, map_natCast]
      intro a
      rw [hmap_ring, castHom_eq_algebraMap_castHom hpdiv F a]
    · exact hspan_p
  have haddF : ∀ x y : F, (x + y) ^ n = x ^ n + y ^ n :=
    fun x y => hadd F ⟨s, hcard, hspan⟩ x y
  have h_alg_nat : ∀ c : ZMod p, algebraMap (ZMod p) F c = ((c.val : ℕ) : F) := by
    intro c
    conv_lhs => rw [← ZMod.natCast_zmod_val c]
    exact map_natCast (algebraMap (ZMod p) F) c.val
  let fR : F →+* F :=
  { toFun := fun x => x ^ n
    map_one' := one_pow n
    map_mul' := fun x y => mul_pow x y n
    map_zero' := by
      have hn0 : n ≠ 0 := by omega
      exact zero_pow hn0
    map_add' := fun x y => haddF x y }
  let f : F →ₐ[ZMod p] F :=
  { toRingHom := fR
    commutes' := fun c => by
      show (algebraMap (ZMod p) F c) ^ n = algebraMap (ZMod p) F c
      have hfix : (algebraMap (ZMod p) F c) ^ n = fR (algebraMap (ZMod p) F c) := rfl
      rw [hfix, h_alg_nat c]
      have h2 : fR ((c.val : ℕ) : F) = ((c.val : ℕ) : F) := map_natCast fR c.val
      exact h2 }
  obtain ⟨k, hk⟩ := (FiniteField.bijective_frobeniusAlgHom_pow (ZMod p) F).2 f
  have hfrob_pow : ∀ (m : ℕ) (y : F),
      (FiniteField.frobeniusAlgHom (ZMod p) F ^ m) y = y ^ p ^ m := by
    intro m y
    rw [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom]
    have hcardZ : Fintype.card (ZMod p) = p := ZMod.card p
    rw [hcardZ]
    exact congrFun (pow_iterate p m) y
  have hk' : (FiniteField.frobeniusAlgHom (ZMod p) F ^ (k : ℕ)) = f := hk
  have hfk : ∀ x : F, x ^ n = x ^ p ^ (k : ℕ) := by
    intro x
    have h1 : (FiniteField.frobeniusAlgHom (ZMod p) F ^ (k : ℕ)) x = f x := by
      rw [hk']
    rw [hfrob_pow] at h1
    simpa [f, fR] using h1.symm
  obtain ⟨ζ, hζ⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hcardF : Nat.card F = p ^ r := GaloisField.card p r hr0
  have hord : orderOf ζ = p ^ r - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hζ, Nat.card_units, hcardF]
  have huF : ((ζ : F) ^ n) = (ζ : F) ^ p ^ (k : ℕ) := hfk (ζ : F)
  have hu : ζ ^ n = ζ ^ p ^ (k : ℕ) := by
    apply Units.ext
    simpa using huF
  have hmod := (pow_eq_pow_iff_modEq (x := ζ) (n := n) (m := p ^ (k : ℕ))).1 hu
  rw [hord] at hmod
  refine ⟨k, ?_⟩
  simpa [Nat.ModEq] using hmod


end A6b

theorem _root_.P2MRelease.sol_HigherCarmichael_p210h_necessity (m n : ℕ) (hm : 1 ≤ m) (hn : 1 < n)
    (hc : ShuniaWilliams.IsCarmichaelOfOrder m n) : HigherCarmichael.HoweCriterion m n :=
  ⟨A6b.forward_squarefree hm hn hc, fun p hp r hr1 hr2 => A6b.forward_congruence hm hn hc hp hr1 hr2⟩
