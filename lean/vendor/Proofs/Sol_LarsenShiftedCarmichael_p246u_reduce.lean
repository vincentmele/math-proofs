/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246u_reduce`, Prove2Me theorem fdd00e25-565f-525b-935e-871404785448
  https://prove2.me/theorems/fdd00e25-565f-525b-935e-871404785448
Submission 07a2dfff-222d-4255-89f2-98665ca6f477 by vincentmele,
  submitted 2026-12-30 02:12 UTC, accepted 2026-12-30 02:13 UTC.
Statement by vincentmele, published 2026-12-30 02:09 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 02:13 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246u_reduce`;
  4 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

/-!
# Subgroups of index divisible by `p` come from the modulus `L(p)`

Let `L` be a product of distinct primes `q ∈ Q`, `p` a prime and `L(p) = ∏_{q ∈ Q, q ≡ 1 (p)} q`. Let
`π : (ℤ/L)ˣ → (ℤ/L(p))ˣ` be reduction. Every element of `ker π` has order dividing `m = ∏_{q ≢ 1 (p)} (q − 1)`,
which is prime to `p`; so `p ∤ |ker π|`. For a subgroup `H` with `p ∣ [U : H]`,
`[U : H] = [U : H ker π] · [H ker π : H]` and the second factor divides `|ker π|`, so `p` divides
`[U : H ker π] = [(ℤ/L(p))ˣ : π(H)]`. Membership of residues passes from `H` to `π(H)`.
-/

namespace P246uReduce

open Finset

/-- An element of `ℤ/L` that is `1` modulo every prime `q ∈ Q` is `1` (`L` the product of the distinct primes). -/
private lemma eq_one_of_cast (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime) [NeZero (∏ q ∈ Q, q)]
    (z : ZMod (∏ q ∈ Q, q))
    (hz : ∀ q ∈ Q, (ZMod.cast z : ZMod q) = 1) : z = 1 := by
  set v := z.val with hv
  have hdiv : ∀ q ∈ Q, (q : ℤ) ∣ 1 - (v : ℤ) := by
    intro q hq
    have h1 : ((v : ℕ) : ZMod q) = 1 := by
      rw [ZMod.natCast_val]; exact hz q hq
    have h2 : (((v : ℕ) : ℤ) : ZMod q) = ((1 : ℤ) : ZMod q) := by
      rw [Int.cast_natCast, h1, Int.cast_one]
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h2
  have hcop : (Q : Set ℕ).Pairwise (Function.onFun IsCoprime (fun q : ℕ => (q : ℤ))) := by
    intro q hq q' hq' hne
    simp only [Function.onFun]
    rw [Nat.isCoprime_iff_coprime]
    exact (Nat.coprime_primes (hQ q hq) (hQ q' hq')).2 hne
  have hL : ((∏ q ∈ Q, q : ℕ) : ℤ) ∣ 1 - (v : ℤ) := by
    rw [Nat.cast_prod]
    exact Finset.prod_dvd_of_coprime hcop hdiv
  have h3 : (((v : ℕ) : ℤ) : ZMod (∏ q ∈ Q, q)) = ((1 : ℤ) : ZMod (∏ q ∈ Q, q)) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 hL
  rw [Int.cast_natCast, Int.cast_one, hv, ZMod.natCast_zmod_val] at h3
  exact h3

private lemma Lp_dvd (Q : Finset ℕ) (p : ℕ) :
    (∏ q ∈ Q.filter (fun q => q ≡ 1 [MOD p]), q) ∣ ∏ q ∈ Q, q :=
  Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)

private lemma ker_pow (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime) (p : ℕ) [NeZero (∏ q ∈ Q, q)]
    (g : (ZMod (∏ q ∈ Q, q))ˣ) (hg : g ∈ (ZMod.unitsMap (Lp_dvd Q p)).ker) :
    g ^ (∏ q ∈ Q.filter (fun q => ¬ q ≡ 1 [MOD p]), (q - 1)) = 1 := by
  set m := ∏ q ∈ Q.filter (fun q => ¬ q ≡ 1 [MOD p]), (q - 1) with hm
  have hgval : (ZMod.cast (g : ZMod (∏ q ∈ Q, q)) :
      ZMod (∏ q ∈ Q.filter (fun q => q ≡ 1 [MOD p]), q)) = 1 := by
    have := congrArg (fun u : (ZMod (∏ q ∈ Q.filter (fun q => q ≡ 1 [MOD p]), q))ˣ =>
      (u : ZMod (∏ q ∈ Q.filter (fun q => q ≡ 1 [MOD p]), q))) (MonoidHom.mem_ker.1 hg)
    simpa [ZMod.unitsMap_val] using this
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, Units.val_one]
  apply eq_one_of_cast Q hQ
  intro q hq
  have hqd : q ∣ ∏ q ∈ Q, q := Finset.dvd_prod_of_mem _ hq
  rw [ZMod.cast_pow hqd]
  haveI : Fact q.Prime := ⟨hQ q hq⟩
  by_cases h1 : q ≡ 1 [MOD p]
  · -- `q ∣ L(p)`, where `g ≡ 1`
    have hqd' : q ∣ ∏ q ∈ Q.filter (fun q => q ≡ 1 [MOD p]), q :=
      Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨hq, h1⟩)
    have e : (ZMod.cast (g : ZMod (∏ q ∈ Q, q)) : ZMod q) =
        ZMod.cast (ZMod.cast (g : ZMod (∏ q ∈ Q, q)) :
          ZMod (∏ q ∈ Q.filter (fun q => q ≡ 1 [MOD p]), q)) := by
      have := congrArg (fun f => f (g : ZMod (∏ q ∈ Q, q))) (ZMod.castHom_comp hqd' (Lp_dvd Q p))
      simp only [RingHom.comp_apply, ZMod.castHom_apply] at this
      exact this.symm
    rw [e, hgval, ZMod.cast_one hqd', one_pow]
  · -- `q − 1 ∣ m` and Fermat
    have hdvd : q - 1 ∣ m := Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨hq, h1⟩)
    obtain ⟨j, hj⟩ := hdvd
    have hne : (ZMod.cast (g : ZMod (∏ q ∈ Q, q)) : ZMod q) ≠ 0 := by
      have hu := ZMod.isUnit_cast_of_dvd hqd g
      exact hu.ne_zero
    rw [hj, pow_mul, ZMod.pow_card_sub_one_eq_one hne, one_pow]

private lemma not_dvd_card_ker (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime) (p : ℕ) (hp : p.Prime)
    [NeZero (∏ q ∈ Q, q)] : ¬ p ∣ Nat.card (ZMod.unitsMap (Lp_dvd Q p)).ker := by
  intro h
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' p h
  have hpow := ker_pow Q hQ p (g : (ZMod (∏ q ∈ Q, q))ˣ) g.2
  have hord : orderOf (g : (ZMod (∏ q ∈ Q, q))ˣ) = p := (Subgroup.orderOf_coe g).trans hg
  have hdvd := orderOf_dvd_of_pow_eq_one hpow
  rw [hord] at hdvd
  rw [Prime.dvd_finsetProd_iff hp.prime] at hdvd
  obtain ⟨q, hq, hpq⟩ := hdvd
  rw [Finset.mem_filter] at hq
  apply hq.2
  have hq1 : 1 ≤ q := (hQ q hq.1).one_lt.le
  exact (Nat.modEq_iff_dvd' hq1).2 hpq |>.symm

end P246uReduce

open P246uReduce in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246u_reduce (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime) (p : ℕ) (hp : p.Prime)
    (H : Subgroup (ZMod (∏ q ∈ Q, q))ˣ) (hH : p ∣ H.index) :
    ∃ G : Subgroup (ZMod (∏ q ∈ Q.filter (fun q => q ≡ 1 [MOD p]), q))ˣ, p ∣ G.index ∧
      ∀ n : ℤ, (∃ u ∈ H, (u : ZMod (∏ q ∈ Q, q)) = (n : ZMod (∏ q ∈ Q, q))) →
        ∃ v ∈ G, (v : ZMod (∏ q ∈ Q.filter (fun q => q ≡ 1 [MOD p]), q)) =
          (n : ZMod (∏ q ∈ Q.filter (fun q => q ≡ 1 [MOD p]), q)) := by
  haveI : NeZero (∏ q ∈ Q, q) := ⟨(Finset.prod_pos fun q hq => (hQ q hq).pos).ne'⟩
  set π := ZMod.unitsMap (Lp_dvd Q p) with hπ
  refine ⟨H.map π, ?_, ?_⟩
  · have hsurj : Function.Surjective π := ZMod.unitsMap_surjective (Lp_dvd Q p)
    have e1 : (H.map π).index = (H ⊔ π.ker).index := by
      rw [Subgroup.index_map, π.range_eq_top_of_surjective hsurj, Subgroup.index_top, mul_one]
    have e2 : H.relIndex (H ⊔ π.ker) * (H ⊔ π.ker).index = H.index :=
      Subgroup.relIndex_mul_index le_sup_left
    haveI : H.Normal := Subgroup.normal_of_comm H
    have e3 : H.relIndex (H ⊔ π.ker) = H.relIndex π.ker := Subgroup.relIndex_sup_left π.ker H
    have e4 : H.relIndex π.ker ∣ Nat.card π.ker := Subgroup.relIndex_dvd_card H π.ker
    have hcop : Nat.Coprime p (H.relIndex π.ker) := by
      rw [Nat.Prime.coprime_iff_not_dvd hp]
      intro h
      exact not_dvd_card_ker Q hQ p hp (h.trans e4)
    rw [e1]
    rw [← e2, e3] at hH
    exact (Nat.Coprime.dvd_of_dvd_mul_left hcop hH)
  · rintro n ⟨u, hu, he⟩
    refine ⟨π u, Subgroup.mem_map_of_mem π hu, ?_⟩
    rw [hπ, ZMod.unitsMap_val, he, ZMod.cast_intCast (Lp_dvd Q p)]
