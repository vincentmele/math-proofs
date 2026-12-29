/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ShuniaWilliams.last_factor_of_two`, Prove2Me theorem 7c6e2d01-4e50-5eab-9155-301b854b4459
  https://prove2.me/theorems/7c6e2d01-4e50-5eab-9155-301b854b4459
Submission 6ef9c04d-8e47-4780-b519-823c63118b3e by vincentmele,
  submitted 2026-12-21 15:48 UTC, accepted 2026-12-21 15:49 UTC.
Statement by vincentmele, published 2026-12-21 12:25 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-21 15:49 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ShuniaWilliams_last_factor_of_two`;
  69 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
-- Clean-room: written from the paper's mathematics only; the author's Lean (autoresearch@c4f129171efb) was not read.
import Mathlib
import Definitions.Def_ShuniaWilliams

namespace LastFactorA4

private lemma odd_iff_not_two_dvd_int {z : ℤ} : Odd z ↔ ¬ (2 : ℤ) ∣ z := by
  constructor
  · intro h hdvd
    exact (Int.not_even_iff_odd.mpr h) (even_iff_two_dvd.mpr hdvd)
  · intro h
    exact Int.not_even_iff_odd.mp fun he => h (even_iff_two_dvd.mp he)

private lemma int_odd_iff_two_dvd_sub_one (k : ℤ) : Odd k ↔ (2 : ℤ) ∣ k - 1 := by
  constructor
  · rintro ⟨m, rfl⟩
    exact ⟨m, by ring⟩
  · rintro ⟨m, hm⟩
    exact ⟨m, by omega⟩

private lemma padicValInt_two_eq_zero_iff_odd {z : ℤ} (hz : z ≠ 0) :
    padicValInt 2 z = 0 ↔ Odd z := by
  rw [padicValInt.eq_zero_iff]
  constructor
  · rintro (h1 | hz0 | hnd)
    · norm_num at h1
    · exact absurd hz0 hz
    · exact odd_iff_not_two_dvd_int.mpr hnd
  · intro hodd
    exact Or.inr (Or.inr (odd_iff_not_two_dvd_int.mp hodd))

private lemma four_dvd_pred_of_mod4_eq_one {a : ℕ} (h : a % 4 = 1) : 4 ∣ a - 1 := by
  refine ⟨a / 4, ?_⟩
  have ha : a % 4 + 4 * (a / 4) = a := Nat.mod_add_div a 4
  rw [h] at ha
  omega

private lemma four_dvd_succ_of_mod4_eq_three {a : ℕ} (h : a % 4 = 3) : 4 ∣ a + 1 := by
  refine ⟨a / 4 + 1, ?_⟩
  have ha : a % 4 + 4 * (a / 4) = a := Nat.mod_add_div a 4
  rw [h] at ha
  omega

private lemma mod4_eq_one_of_four_dvd_pred {a : ℕ} (ha0 : 0 < a) (h : 4 ∣ a - 1) : a % 4 = 1 := by
  rcases h with ⟨q, hq⟩
  have ha : a = 4 * q + 1 := by omega
  rw [ha, Nat.mul_add_mod]

private lemma mod4_eq_three_of_four_dvd_succ {a : ℕ} (h : 4 ∣ a + 1) : a % 4 = 3 := by
  rcases h with ⟨q, hq⟩
  have hqpos : 0 < q := by
    by_contra hq0
    have hqeq : q = 0 := by omega
    rw [hqeq, mul_zero] at hq
    omega
  have ha : a = 4 * (q - 1) + 3 := by
    have hq1 : q = (q - 1) + 1 := (Nat.succ_pred_eq_of_pos hqpos).symm
    have hmul : 4 * q = 4 * (q - 1) + 4 := by
      rw [hq1, Nat.mul_add]
      norm_num
    omega
  rw [ha, Nat.mul_add_mod]

private lemma eq_three_of_leastNonDivisor {M r : ℕ} (h : ShuniaWilliams.IsLeastNonDivisor r M)
    (h2 : 2 ∣ M) (h3 : ¬ 3 ∣ M) : r = 3 := by
  rcases h with ⟨hr0, hrnot, hless⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · interval_cases r
    · exact hrnot (one_dvd M)
    · exact hrnot h2
  · exact h3 (hless 3 (by norm_num) hgt)

private lemma eq_four_of_leastNonDivisor {M r : ℕ} (h : ShuniaWilliams.IsLeastNonDivisor r M)
    (h2 : 2 ∣ M) (h3 : 3 ∣ M) (h4 : ¬ 4 ∣ M) : r = 4 := by
  rcases h with ⟨hr0, hrnot, hless⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · interval_cases r
    · exact hrnot (one_dvd M)
    · exact hrnot h2
    · exact hrnot h3
  · exact h4 (hless 4 (by norm_num) hgt)

end LastFactorA4


namespace ShuniaA4Aux
open Polynomial

private lemma mod_eq_one_of_dvd_pred {m a : ℕ} (hm : 1 < m) (ha : 0 < a) (h : m ∣ a - 1) : a % m = 1 := by
  rcases h with ⟨q, hq⟩
  have haeq : a = m * q + 1 := by omega
  rw [haeq, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt hm

private lemma mod_eq_sub_one_of_dvd_succ {m a : ℕ} (hm : 1 < m) (h : m ∣ a + 1) : a % m = m - 1 := by
  rcases h with ⟨q, hq⟩
  have hqpos : 0 < q := by
    by_contra hq0
    have hqeq : q = 0 := by omega
    rw [hqeq, mul_zero] at hq
    omega
  have haeq : a = m * (q - 1) + (m - 1) := by
    have hq1 : q = (q - 1) + 1 := (Nat.succ_pred_eq_of_pos hqpos).symm
    have hmul : m * q = m * (q - 1) + m := by rw [hq1, Nat.mul_add]; norm_num
    omega
  rw [haeq, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt (by omega)

private lemma galois2_isSquare_iff (p : ℕ) [Fact p.Prime] (hp3 : 3 < p)
    (z : GaloisField p 2) (hz : z ≠ 0) :
    IsSquare z ↔ z ^ ((p ^ 2 - 1) / 2) = 1 := by
  let K := GaloisField p 2
  letI : Fintype K := Fintype.ofFinite K
  have hcard : Fintype.card K = p ^ 2 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p 2 (by norm_num)
  have hchar : ringChar K = p := ringChar.eq K p
  have hF : ringChar K ≠ 2 := by rw [hchar]; omega
  have h := (FiniteField.isSquare_iff hF hz)
  rw [hcard] at h
  have hpodd : Odd p := by
    have hp : p.Prime := Fact.out
    exact hp.odd_of_ne_two (by omega)
  have hp2odd : Odd (p ^ 2) := by
    obtain ⟨m, hm⟩ := hpodd
    exact ⟨2 * m * m + 2 * m, by rw [hm]; ring⟩
  have hdiv : p ^ 2 / 2 = (p ^ 2 - 1) / 2 := by
    obtain ⟨m, hm⟩ := hp2odd
    rw [hm]
    omega
  rwa [hdiv] at h

private lemma natCast_ne_zero_of_lt {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [CharP K p]
    {c : ℕ} (hc0 : c ≠ 0) (hcp : c < p) : (c : K) ≠ 0 := by
  intro h
  have hdvd : p ∣ c := (CharP.cast_eq_zero_iff K p c).mp h
  have hle : p ≤ c := Nat.le_of_dvd (by omega) hdvd
  omega

private lemma exists_cube_root_unity_two (p : ℕ) [Fact p.Prime] (hpmod3 : p % 3 = 2) :
    ∃ ω : GaloisField p 2, ω ^ 3 = 1 ∧ ω ≠ 1 ∧ 1 + ω + ω ^ 2 = 0 := by
  let K := GaloisField p 2
  letI : Fintype K := Fintype.ofFinite K
  have hcard : Fintype.card K = p ^ 2 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p 2 (by norm_num)
  have hmod : p ≡ 2 [MOD 3] := by
    rw [Nat.ModEq, hpmod3]
  have hmod2 : p ^ 2 ≡ 1 [MOD 3] := by
    have h1 := hmod.pow 2
    have h4 : (4 : ℕ) ≡ 1 [MOD 3] := by
      rw [Nat.ModEq]
    exact h1.trans h4
  have hp2ge : 1 ≤ p ^ 2 := by
    have hpPrime : p.Prime := Fact.out
    have hp2 := hpPrime.two_le
    nlinarith
  have h3dvd : 3 ∣ p ^ 2 - 1 := (Nat.modEq_iff_dvd' hp2ge).mp hmod2.symm
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hcardu : Nat.card Kˣ = p ^ 2 - 1 := by
    rw [Nat.card_units, Nat.card_eq_fintype_card, hcard]
  have hordg : orderOf g = p ^ 2 - 1 := by
    rw [← hcardu]
    exact orderOf_eq_card_of_forall_mem_zpowers hg
  let ωu : Kˣ := g ^ ((p ^ 2 - 1) / 3)
  have hωu3 : ωu ^ 3 = 1 := by
    dsimp [ωu]
    rw [← pow_mul, Nat.div_mul_cancel h3dvd, ← hordg]
    exact pow_orderOf_eq_one g
  have hωu1 : ωu ≠ 1 := by
    intro h
    have hgpow : g ^ ((p ^ 2 - 1) / 3) = 1 := h
    have hdiv : orderOf g ∣ (p ^ 2 - 1) / 3 := orderOf_dvd_of_pow_eq_one hgpow
    have hDpos : 0 < p ^ 2 - 1 := by
      have hpPrime : p.Prime := Fact.out
      have hp2 := hpPrime.two_le
      exact Nat.sub_pos_of_lt (by nlinarith)
    have hD3pos : 0 < (p ^ 2 - 1) / 3 := Nat.div_pos (Nat.le_of_dvd (by omega) h3dvd) (by norm_num)
    have hdivD : p ^ 2 - 1 ∣ (p ^ 2 - 1) / 3 := by rwa [hordg] at hdiv
    have hle : p ^ 2 - 1 ≤ (p ^ 2 - 1) / 3 := Nat.le_of_dvd hD3pos hdivD
    have hmul : p ^ 2 - 1 = 3 * ((p ^ 2 - 1) / 3) := by
      rw [mul_comm]; exact (Nat.div_mul_cancel h3dvd).symm
    omega
  refine ⟨(ωu : K), ?_, ?_, ?_⟩
  · have := congr_arg (fun u : Kˣ => (u : K)) hωu3
    simpa using this
  · intro h
    apply hωu1
    apply Units.ext
    exact h
  · have h1 : (ωu : K) - 1 ≠ 0 := sub_ne_zero.mpr (by
      intro h
      apply hωu1
      apply Units.ext
      exact h)
    have hω3 : (ωu : K) ^ 3 = 1 := by
      have := congr_arg (fun u : Kˣ => (u : K)) hωu3
      simpa using this
    have hfac : ((ωu : K) - 1) * (1 + (ωu : K) + (ωu : K) ^ 2) = 0 := by
      calc ((ωu : K) - 1) * (1 + (ωu : K) + (ωu : K) ^ 2) = (ωu : K) ^ 3 - 1 := by ring
        _ = 0 := by rw [hω3]; ring
    exact (mul_eq_zero.mp hfac).resolve_left h1

private lemma exists_cube_eq_two_zmod (p : ℕ) [Fact p.Prime] (hp3 : 3 < p) (hpmod3 : p % 3 = 2) :
    ∃ a : ZMod p, a ^ 3 = 2 := by
  let K := ZMod p
  have h2ne0 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have hcardu : Nat.card (ZMod p)ˣ = p - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units]
  have hnot3 : ¬ 3 ∣ p - 1 := by
    intro h
    have hp3pos : 0 < p := by
      have hpPrime : p.Prime := Fact.out
      have := hpPrime.two_le; omega
    have hm := mod_eq_one_of_dvd_pred (m := 3) (a := p) (by norm_num) hp3pos h
    omega
  have hcop73 : (p - 1).Coprime 3 := by
    have hp3prime : Nat.Prime 3 := by norm_num
    exact (hp3prime.coprime_iff_not_dvd.mpr hnot3).symm
  have hcop : (Nat.card (ZMod p)ˣ).Coprime 3 := by
    rw [hcardu]; exact hcop73
  have hbij := Nat.Coprime.pow_left_bijective (G := (ZMod p)ˣ) hcop
  let u2 : (ZMod p)ˣ := Units.mk0 (2 : ZMod p) h2ne0
  obtain ⟨u, hu⟩ := hbij.surjective u2
  refine ⟨(u : ZMod p), ?_⟩
  have := congr_arg (fun x : (ZMod p)ˣ => (x : ZMod p)) hu
  simpa [u2] using this

end ShuniaA4Aux

namespace ShuniaA4Aux
open Polynomial

private lemma prod_dvd_of_roots_K {K : Type*} [Field K] {g : K[X]} {S : Finset K}
    (h : ∀ x ∈ S, g.eval x = 0) :
    (∏ x ∈ S, (X - C x)) ∣ g := by
  classical
  refine Finset.prod_dvd_of_coprime (s := fun x : K => (X : K[X]) - C x) ?_ ?_
  · intro a ha b hb hne
    exact isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne))
  · intro a ha
    rw [dvd_iff_isRoot]
    exact h a ha

private lemma cube_root_finset_prod (p : ℕ) [Fact p.Prime] (hp3 : 3 < p)
    (hpmod3 : p % 3 = 2) (a : ZMod p) (ha3 : a ^ 3 = 2)
    (ω : GaloisField p 2) (hω3 : ω ^ 3 = 1) (hω1 : ω ≠ 1)
    (S : Finset (GaloisField p 2))
    (hS : ∀ x, x ∈ S ↔
        x = algebraMap (ZMod p) (GaloisField p 2) a ∨
        x = algebraMap (ZMod p) (GaloisField p 2) a * ω ∨
        x = algebraMap (ZMod p) (GaloisField p 2) a * ω ^ 2) :
    S.card = 3 ∧
    (∏ x ∈ S, (X - C x)) = (X ^ 3 - C 2 : (GaloisField p 2)[X]) ∧
    ∀ x ∈ S, x ^ 3 = 2 := by
  classical
  set ab : GaloisField p 2 := algebraMap (ZMod p) (GaloisField p 2) a with hab_def
  have hSmem : ∀ x, x ∈ S ↔ x = ab ∨ x = ab * ω ∨ x = ab * ω ^ 2 := by
    intro x
    simpa [hab_def] using hS x
  have ha0 : a ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num : 3 ≠ 0)] at ha3
    have h2zero : (2 : ZMod p) = 0 := ha3.symm
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2zero
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have hab0 : ab ≠ 0 := by
    intro h
    apply ha0
    have hmap : algebraMap (ZMod p) (GaloisField p 2) a =
        algebraMap (ZMod p) (GaloisField p 2) 0 := by
      simpa [hab_def] using h
    exact (algebraMap (ZMod p) (GaloisField p 2)).injective hmap
  have hab3 : ab ^ 3 = 2 := by
    have h := congr_arg (fun x : ZMod p => algebraMap (ZMod p) (GaloisField p 2) x) ha3
    have h2map : algebraMap (ZMod p) (GaloisField p 2) (2 : ZMod p) = 2 := by
      rw [map_ofNat]
    rw [map_pow, h2map] at h
    simpa [hab_def] using h
  have hω2ne1 : ω ^ 2 ≠ 1 := by
    intro h
    apply hω1
    have : ω ^ 3 = ω ^ 2 * ω := by ring
    rw [hω3, h, one_mul] at this
    exact this.symm
  have hω0 : ω ≠ 0 := by
    intro h
    rw [h, zero_pow (by norm_num : 3 ≠ 0)] at hω3
    norm_num at hω3
  have hω6 : (ω ^ 2) ^ 3 = 1 := by
    calc (ω ^ 2) ^ 3 = (ω ^ 3) ^ 2 := by ring
      _ = 1 := by rw [hω3]; ring
  have h_ab_ne_abω : ab ≠ ab * ω := by
    intro h
    have h' : ab * 1 = ab * ω := by simpa using h
    exact hω1 (mul_left_cancel₀ hab0 h'.symm)
  have h_ab_ne_abω2 : ab ≠ ab * ω ^ 2 := by
    intro h
    have h' : ab * 1 = ab * ω ^ 2 := by simpa using h
    exact hω2ne1 (mul_left_cancel₀ hab0 h'.symm)
  have h_abω_ne_abω2 : ab * ω ≠ ab * ω ^ 2 := by
    intro h
    have hωeq : ω = ω ^ 2 := mul_left_cancel₀ hab0 h
    have : ω * 1 = ω * ω := by simpa [pow_two] using hωeq
    exact hω1 (mul_left_cancel₀ hω0 this.symm)
  have hS_eq : S = {ab, ab * ω, ab * ω ^ 2} := by
    ext x
    simp only [hSmem, Finset.mem_insert, Finset.mem_singleton]
  have hcardS : S.card = 3 := by
    rw [hS_eq]
    simp [h_ab_ne_abω, h_ab_ne_abω2, h_abω_ne_abω2]
  have hroots : ∀ x ∈ S, x ^ 3 = 2 := by
    intro x hx
    rw [hSmem] at hx
    rcases hx with rfl | rfl | rfl
    · exact hab3
    · calc (ab * ω) ^ 3 = ab ^ 3 * ω ^ 3 := by ring
        _ = 2 := by rw [hab3, hω3]; ring
    · calc (ab * ω ^ 2) ^ 3 = ab ^ 3 * (ω ^ 2) ^ 3 := by ring
        _ = 2 := by rw [hab3, hω6]; ring
  have hXeval : ∀ x ∈ S, (X ^ 3 - C 2 : (GaloisField p 2)[X]).eval x = 0 := by
    intro x hx
    have hx3 := hroots x hx
    simp [Polynomial.eval_sub, Polynomial.eval_pow, hx3]
  have hP_dvd : (∏ x ∈ S, (X - C x)) ∣ (X ^ 3 - C 2 : (GaloisField p 2)[X]) :=
    prod_dvd_of_roots_K hXeval
  have hP_monic : (∏ x ∈ S, (X - C x)).Monic :=
    monic_prod_of_monic _ _ fun x _ => monic_X_sub_C x
  have hX_monic : (X ^ 3 - C 2 : (GaloisField p 2)[X]).Monic := monic_X_pow_sub_C 2 (by norm_num)
  have hdegP : (∏ x ∈ S, (X - C x)).natDegree = 3 := by
    rw [natDegree_finsetProd_X_sub_C_eq_card]
    exact hcardS
  have hdegX : (X ^ 3 - C 2 : (GaloisField p 2)[X]).natDegree = 3 := natDegree_X_pow_sub_C
  have heq : (X ^ 3 - C 2 : (GaloisField p 2)[X]) = (∏ x ∈ S, (X - C x)) := by
    apply eq_of_monic_of_dvd_of_natDegree_le hP_monic hX_monic hP_dvd
    rw [hdegP, hdegX]
  refine ⟨hcardS, ?_, hroots⟩
  exact heq.symm

end ShuniaA4Aux

namespace ShuniaA4Aux
open Polynomial

private lemma sign_equation_iff {K : Type*} [Field K] (hp2 : (2 : K) ≠ 0)
    {p : ℕ} (hpodd : Odd p)
    {α A B : K} (hα0 : α ≠ 0) (hαne : α ≠ -1)
    (hαp2 : α ^ (p ^ 2) = α)
    (hA2 : A ^ 2 = 1) (hB2 : B ^ 2 = 1)
    (h : (1 + α ^ p) * A = 1 + α ^ p * B) :
    A = 1 ∧ B = 1 := by
  rcases (sq_eq_one_iff.mp hA2) with hA | hA <;>
    rcases (sq_eq_one_iff.mp hB2) with hB | hB
  · exact ⟨hA, hB⟩
  · exfalso
    rw [hA, hB] at h
    have hx : (2 : K) * α ^ p = 0 := by linear_combination h
    have hxp0 : α ^ p = 0 := by
      rcases mul_eq_zero.mp hx with h2 | hx0
      · exact absurd h2 hp2
      · exact hx0
    have hpne0 : p ≠ 0 := by
      rcases hpodd with ⟨m, hm⟩; omega
    have hαzero : α = 0 := (pow_eq_zero_iff hpne0).mp hxp0
    exact hα0 hαzero
  · exfalso
    rw [hA, hB] at h
    have h2x : (2 : K) * (1 + α ^ p) = 0 := by linear_combination -h
    have h1x : 1 + α ^ p = 0 := by
      rcases mul_eq_zero.mp h2x with h2 | h1
      · exact absurd h2 hp2
      · exact h1
    have hxneg : α ^ p = -1 := by linear_combination h1x
    have hαp2' : α ^ (p * p) = α := by
      rw [← pow_two p]
      exact hαp2
    have h1 : (α ^ p) ^ p = α := by rw [← pow_mul, hαp2']
    have h2 : (α ^ p) ^ p = -1 := by rw [hxneg, Odd.neg_one_pow hpodd]
    have hαeq : α = -1 := by rw [← h1, h2]
    exact hαne hαeq
  · exfalso
    rw [hA, hB] at h
    have htwo : (2 : K) = 0 := by linear_combination -h
    exact hp2 htwo

end ShuniaA4Aux

namespace ShuniaA4Aux
open Polynomial

private lemma r3_eval_even_iff (p : ℕ) [Fact p.Prime] (hp3 : 3 < p)
    (n : ℕ) (hn : n % (p ^ 2 - 1) = p + (p ^ 2 - 1) / 2)
    (α : GaloisField p 2) (hα3 : α ^ 3 = 2) :
    (1 + α) ^ n = 1 + α ^ n ↔ IsSquare α ∧ IsSquare (1 + α) := by
  let K := GaloisField p 2
  letI : Fintype K := Fintype.ofFinite K
  have hcard : Fintype.card K = p ^ 2 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p 2 (by norm_num)
  have hpodd : Odd p := by
    have hpPrime : p.Prime := Fact.out
    exact hpPrime.odd_of_ne_two (by omega)
  have hp2ne0 : (2 : K) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff K p 2).mp h
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have h2ne_neg1 : (2 : K) ≠ -1 := by
    intro h
    have h3 : (3 : K) = 0 := by
      have h' : (2 : K) + 1 = 0 := by linear_combination h
      calc (3 : K) = (2 : K) + 1 := by norm_num
        _ = 0 := h' 
    have hdvd : p ∣ 3 := (CharP.cast_eq_zero_iff K p 3).mp h3
    have hle : p ≤ 3 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have hα0 : α ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num : 3 ≠ 0)] at hα3
    exact hp2ne0 hα3.symm
  have hαne : α ≠ -1 := by
    intro hneg
    have h2val : (2 : K) = -1 := by
      rw [← hα3, hneg]; ring
    exact h2ne_neg1 h2val
  have h1α0 : 1 + α ≠ 0 := by
    intro h
    have hneg : α = -1 := by linear_combination h
    exact hαne hneg
  have hαD : α ^ (p ^ 2 - 1) = 1 := by
    have h := FiniteField.pow_card_sub_one_eq_one α hα0
    rwa [hcard] at h
  have h1αD : (1 + α) ^ (p ^ 2 - 1) = 1 := by
    have h := FiniteField.pow_card_sub_one_eq_one (1 + α) h1α0
    rwa [hcard] at h
  have hαp2 : α ^ (p ^ 2) = α := by
    have h := FiniteField.pow_card α
    rwa [hcard] at h
  have hp2odd : Odd (p ^ 2) := by
    obtain ⟨m, hm⟩ := hpodd
    exact ⟨2 * m * m + 2 * m, by rw [hm]; ring⟩
  have hD_even : 2 ∣ p ^ 2 - 1 := by
    obtain ⟨m, hm⟩ := hp2odd
    refine ⟨m, ?_⟩
    omega
  have hD_half : 2 * ((p ^ 2 - 1) / 2) = p ^ 2 - 1 := by
    rw [mul_comm]
    exact Nat.div_mul_cancel hD_even
  have hhalf2 : ((p ^ 2 - 1) / 2) * 2 = p ^ 2 - 1 := by
    simpa [mul_comm] using hD_half
  have hn_eq : n = (p + (p ^ 2 - 1) / 2) + (p ^ 2 - 1) * (n / (p ^ 2 - 1)) := by
    have h := Nat.mod_add_div n (p ^ 2 - 1)
    rw [hn] at h
    exact h.symm
  have hαn : α ^ n = α ^ p * α ^ ((p ^ 2 - 1) / 2) := by
    rw [hn_eq, pow_add, pow_add, pow_mul, hαD, one_pow, mul_one]
  have h1αn : (1 + α) ^ n = (1 + α) ^ p * (1 + α) ^ ((p ^ 2 - 1) / 2) := by
    rw [hn_eq, pow_add, pow_add, pow_mul, h1αD, one_pow, mul_one]
  have h1p : (1 + α) ^ p = 1 + α ^ p := by
    simpa using add_pow_char (1 : K) α p
  let A : K := (1 + α) ^ ((p ^ 2 - 1) / 2)
  let B : K := α ^ ((p ^ 2 - 1) / 2)
  have hA2 : A ^ 2 = 1 := by
    dsimp [A]
    rw [← pow_mul, hhalf2, h1αD]
  have hB2 : B ^ 2 = 1 := by
    dsimp [B]
    rw [← pow_mul, hhalf2, hαD]
  constructor
  · intro hEq
    have hsign : (1 + α ^ p) * A = 1 + α ^ p * B := by
      rw [h1αn, hαn, h1p] at hEq
      simpa [A, B, mul_assoc] using hEq
    have hs := sign_equation_iff hp2ne0 hpodd hα0 hαne hαp2 hA2 hB2 hsign
    constructor
    · apply (galois2_isSquare_iff p hp3 α hα0).mpr
      exact hs.2
    · apply (galois2_isSquare_iff p hp3 (1 + α) h1α0).mpr
      exact hs.1
  · rintro ⟨hαsq, h1αsq⟩
    have hB : α ^ ((p ^ 2 - 1) / 2) = 1 :=
      (galois2_isSquare_iff p hp3 α hα0).mp hαsq
    have hA : (1 + α) ^ ((p ^ 2 - 1) / 2) = 1 :=
      (galois2_isSquare_iff p hp3 (1 + α) h1α0).mp h1αsq
    rw [h1αn, hαn, h1p, hA, hB]
    ring

end ShuniaA4Aux

namespace ShuniaA4Aux
#check Nat.div_eq_of_eq_mul_right
#check Nat.mul_div_cancel_left
#check Nat.div_eq_of_eq_mul_left
#check Nat.mul_div_right
#check Nat.mul_div_cancel_left
#check Nat.two_mul_div_two_of_even
#check Nat.mul_div_assoc
#check Nat.div_mul_cancel
#check Nat.mul_div_cancel'

private lemma halfD_eq_mul_pred (p : ℕ) (hpodd : Odd p) :
    (p ^ 2 - 1) / 2 = (p + 1) * ((p - 1) / 2) := by
  obtain ⟨m, hm⟩ := hpodd
  have hpm : p - 1 = 2 * m := by omega
  have hhalf : (p - 1) / 2 = m := by
    rw [hpm, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
  rw [hhalf]
  have hprod : p ^ 2 - 1 = 2 * ((p + 1) * m) := by
    rw [hm]
    ring_nf
    omega
  rw [hprod, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]

end ShuniaA4Aux

namespace ShuniaA4Aux
open Polynomial

private lemma halfD_eq_mul_succ (p : ℕ) (hpodd : Odd p) :
    (p ^ 2 - 1) / 2 = (p - 1) * ((p + 1) / 2) := by
  obtain ⟨m, hm⟩ := hpodd
  have hpm : p + 1 = 2 * (m + 1) := by omega
  have hhalf : (p + 1) / 2 = m + 1 := by
    rw [hpm, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
  rw [hhalf]
  have hprod : p ^ 2 - 1 = 2 * ((p - 1) * (m + 1)) := by
    rw [hm]
    have hpred : 2 * m + 1 - 1 = 2 * m := by omega
    rw [hpred]
    have hsq : (2 * m + 1) ^ 2 - 1 = 4 * m ^ 2 + 4 * m := by
      have hsq2 : (2 * m + 1) ^ 2 = 4 * m ^ 2 + 4 * m + 1 := by ring
      rw [hsq2, Nat.add_sub_cancel]
    rw [hsq]
    ring
  rw [hprod, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]

private lemma zmod_isSquare_iff_pow (p : ℕ) [Fact p.Prime] (hp3 : 3 < p)
    (x : ZMod p) (hx : x ≠ 0) :
    IsSquare x ↔ x ^ ((p - 1) / 2) = 1 := by
  have hchar : ringChar (ZMod p) = p := ringChar.eq (ZMod p) p
  have hF : ringChar (ZMod p) ≠ 2 := by rw [hchar]; omega
  have h := FiniteField.isSquare_iff hF hx
  have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  rw [hcard] at h
  have hpodd : Odd p := by
    have hpPrime : p.Prime := Fact.out
    exact hpPrime.odd_of_ne_two (by omega)
  obtain ⟨m, hm⟩ := hpodd
  have hdiv : p / 2 = (p - 1) / 2 := by
    rw [hm]; omega
  rwa [hdiv] at h

private lemma isSquare_of_zmod_cast (p : ℕ) [Fact p.Prime] (hp3 : 3 < p)
    (x : ZMod p) :
    IsSquare (algebraMap (ZMod p) (GaloisField p 2) x) := by
  let K := GaloisField p 2
  let xK : K := algebraMap (ZMod p) K x
  by_cases hx : x = 0
  · refine ⟨0, ?_⟩
    simp [xK, hx]
  · have hxK : xK ≠ 0 := by
      intro h0
      apply hx
      have hmap : algebraMap (ZMod p) K x = algebraMap (ZMod p) K 0 := by
        simpa [xK] using h0
      exact (algebraMap (ZMod p) K).injective hmap
    have hpodd : Odd p := by
      have hpPrime : p.Prime := Fact.out
      exact hpPrime.odd_of_ne_two (by omega)
    have hpow : x ^ ((p ^ 2 - 1) / 2) = 1 := by
      rw [halfD_eq_mul_succ p hpodd]
      have hfermat : x ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx
      rw [pow_mul, hfermat, one_pow]
    have hpowK : xK ^ ((p ^ 2 - 1) / 2) = 1 := by
      have hmap := congr_arg (fun y : ZMod p => algebraMap (ZMod p) K y) hpow
      have hmap2 : algebraMap (ZMod p) K (x ^ ((p ^ 2 - 1) / 2)) =
          xK ^ ((p ^ 2 - 1) / 2) := by simp [xK]
      rw [hmap2, map_one] at hmap
      exact hmap
    exact (galois2_isSquare_iff p hp3 xK hxK).mpr hpowK

private lemma r3_eval_odd (p : ℕ) [Fact p.Prime] (hp3 : 3 < p)
    (n : ℕ) (hn : n % (p ^ 2 - 1) = p)
    (α : GaloisField p 2) (hα3 : α ^ 3 = 2) :
    (1 + α) ^ n = 1 + α ^ n := by
  let K := GaloisField p 2
  letI : Fintype K := Fintype.ofFinite K
  have hcard : Fintype.card K = p ^ 2 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p 2 (by norm_num)
  have hp2ne0 : (2 : K) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff K p 2).mp h
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have hα0 : α ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num : 3 ≠ 0)] at hα3
    exact hp2ne0 hα3.symm
  have h1α0 : 1 + α ≠ 0 := by
    intro h
    have hneg : α = -1 := by linear_combination h
    have h2val : (2 : K) = -1 := by
      rw [← hα3, hneg]; ring
    have h3 : (3 : K) = 0 := by
      have h' : (2 : K) + 1 = 0 := by linear_combination h2val
      calc (3 : K) = (2 : K) + 1 := by norm_num
        _ = 0 := h'
    have hdvd : p ∣ 3 := (CharP.cast_eq_zero_iff K p 3).mp h3
    have hle : p ≤ 3 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have hαD : α ^ (p ^ 2 - 1) = 1 := by
    have h := FiniteField.pow_card_sub_one_eq_one α hα0
    rwa [hcard] at h
  have h1αD : (1 + α) ^ (p ^ 2 - 1) = 1 := by
    have h := FiniteField.pow_card_sub_one_eq_one (1 + α) h1α0
    rwa [hcard] at h
  have hn_eq : n = p + (p ^ 2 - 1) * (n / (p ^ 2 - 1)) := by
    have h := Nat.mod_add_div n (p ^ 2 - 1)
    rw [hn] at h
    exact h.symm
  have hαn : α ^ n = α ^ p := by
    rw [hn_eq, pow_add, pow_mul, hαD, one_pow, mul_one]
  have h1αn : (1 + α) ^ n = (1 + α) ^ p := by
    rw [hn_eq, pow_add, pow_mul, h1αD, one_pow, mul_one]
  have h1p : (1 + α) ^ p = 1 + α ^ p := by
    simpa using add_pow_char (1 : K) α p
  rw [h1αn, hαn, h1p]

end ShuniaA4Aux

namespace ShuniaA4Aux
open Polynomial

private lemma pow_eq_pow_mod_of_pow_eq_one {M : Type*} [Monoid M] (x : M) {d n : ℕ}
    (h : x ^ d = 1) : x ^ n = x ^ (n % d) := by
  calc x ^ n = x ^ (n % d + d * (n / d)) := by rw [Nat.mod_add_div]
    _ = x ^ (n % d) * x ^ (d * (n / d)) := by rw [pow_add]
    _ = x ^ (n % d) * (x ^ d) ^ (n / d) := by rw [pow_mul]
    _ = x ^ (n % d) := by rw [h, one_pow, mul_one]

private lemma r3_nontrivial_root_even (p : ℕ) [Fact p.Prime] (hp3 : 3 < p)
    (hpmod3 : p % 3 = 2)
    (n : ℕ) (hn : n % (p ^ 2 - 1) = p + (p ^ 2 - 1) / 2)
    (a : ZMod p) (ha3 : a ^ 3 = 2)
    (η : GaloisField p 2) (hη3 : η ^ 3 = 1) (hη1 : η ≠ 1) :
    let α : GaloisField p 2 := algebraMap (ZMod p) (GaloisField p 2) a * η
    ((1 + α) ^ n = 1 + α ^ n ↔
      1 - a + a ^ 2 ≠ 0 ∧ IsSquare (1 - a + a ^ 2)) := by
  let K := GaloisField p 2
  let abar : K := algebraMap (ZMod p) K a
  let γ0 : ZMod p := 1 - a + a ^ 2
  let γK : K := algebraMap (ZMod p) K γ0
  let α : K := abar * η
  have hαdef : α = algebraMap (ZMod p) K a * η := rfl
  intro _
  have hpodd : Odd p := by
    have hpPrime : p.Prime := Fact.out
    exact hpPrime.odd_of_ne_two (by omega)
  have h2half : 2 * ((p - 1) / 2) = p - 1 := by
    have h2dvd : 2 ∣ p - 1 := by
      obtain ⟨m, hm⟩ := hpodd
      exact ⟨m, by omega⟩
    exact Nat.mul_div_cancel' h2dvd
  have ha0 : a ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num : 3 ≠ 0)] at ha3
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp ha3.symm
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have habar0 : abar ≠ 0 := by
    intro h
    apply ha0
    have hmap : algebraMap (ZMod p) K a = algebraMap (ZMod p) K 0 := by
      simpa [abar] using h
    exact (algebraMap (ZMod p) K).injective hmap
  have habar3 : abar ^ 3 = 2 := by
    have h := congr_arg (fun x : ZMod p => algebraMap (ZMod p) K x) ha3
    have h2map : algebraMap (ZMod p) K (2 : ZMod p) = 2 := by rw [map_ofNat]
    rw [map_pow, h2map] at h
    simpa [abar] using h
  have hη0 : η ≠ 0 := by
    intro h
    rw [h, zero_pow (by norm_num : 3 ≠ 0)] at hη3
    norm_num at hη3
  have hηsum : 1 + η + η ^ 2 = 0 := by
    have hfac : (η - 1) * (1 + η + η ^ 2) = 0 := by
      calc (η - 1) * (1 + η + η ^ 2) = η ^ 3 - 1 := by ring
        _ = 0 := by rw [hη3]; ring
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hη1)
  have hηsum2 : η + η ^ 2 = -1 := by linear_combination hηsum
  have hηp : η ^ p = η ^ 2 := by
    have h := pow_eq_pow_mod_of_pow_eq_one η hη3 (n := p)
    have hmod : p % 3 = 2 := hpmod3
    rw [hmod] at h
    exact h
  have hα3 : α ^ 3 = 2 := by
    dsimp [α]
    calc (abar * η) ^ 3 = abar ^ 3 * η ^ 3 := by ring
      _ = 2 := by rw [habar3, hη3]; ring
  have hαp : α ^ p = abar * η ^ 2 := by
    dsimp [α]
    rw [mul_pow]
    have hap : abar ^ p = abar := by
      dsimp [abar]
      rw [← map_pow, ZMod.pow_card]
    rw [hap, hηp]
  have hαp1 : α ^ (p + 1) = abar ^ 2 := by
    rw [pow_succ, hαp]
    calc (abar * η ^ 2) * (abar * η) = abar ^ 2 * (η ^ 2 * η) := by ring
      _ = abar ^ 2 * η ^ 3 := by ring
      _ = abar ^ 2 := by rw [hη3, mul_one]
  have hα0 : α ≠ 0 := by
    dsimp [α]
    exact mul_ne_zero habar0 hη0
  have hγ0_ne : γ0 ≠ 0 := by
    intro hγ
    have hcalc : (1 + a) * γ0 = 3 := by
      dsimp [γ0]
      calc (1 + a) * (1 - a + a ^ 2) = 1 + a ^ 3 := by ring
        _ = 3 := by rw [ha3]; norm_num
    rw [hγ] at hcalc
    have h3 : (3 : ZMod p) = 0 := by
      simpa using hcalc.symm
    have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h3
    have hle : p ≤ 3 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have hγK_ne : γK ≠ 0 := by
    intro h
    have hγ0eq : γ0 = 0 := by
      apply (algebraMap (ZMod p) K).injective
      have hmap : algebraMap (ZMod p) K γ0 = algebraMap (ZMod p) K 0 := by
        simpa [γK] using h
      exact hmap
    exact hγ0_ne hγ0eq
  have hprod_fact : (1 + abar * η ^ 2) * (1 + abar * η) = 1 - abar + abar ^ 2 := by
    calc (1 + abar * η ^ 2) * (1 + abar * η)
        = 1 + abar * (η + η ^ 2) + abar ^ 2 * η ^ 3 := by ring
      _ = 1 - abar + abar ^ 2 := by rw [hηsum2, hη3]; ring
  have h1α0 : 1 + α ≠ 0 := by
    intro h1
    apply hγK_ne
    have hγeq : γK = (1 + abar * η ^ 2) * (1 + abar * η) := by
      dsimp [γK, γ0]
      have hmap : algebraMap (ZMod p) K (1 - a + a ^ 2) =
          1 - abar + abar ^ 2 := by
        simp [abar]
      rw [hmap]
      exact hprod_fact.symm
    rw [hγeq]
    dsimp [α] at h1
    rw [h1, mul_zero]
  have hbar_fermat : abar ^ (p - 1) = 1 := by
    have h := congr_arg (fun x : ZMod p => algebraMap (ZMod p) K x)
      (ZMod.pow_card_sub_one_eq_one ha0)
    have h' : algebraMap (ZMod p) K (a ^ (p - 1)) = abar ^ (p - 1) := by
      simp [abar]
    rw [h', map_one] at h
    exact h
  have hαhalf : α ^ ((p ^ 2 - 1) / 2) = 1 := by
    rw [halfD_eq_mul_pred p hpodd, pow_mul, hαp1]
    have hsq : (abar ^ 2) ^ ((p - 1) / 2) = abar ^ (p - 1) := by
      rw [← pow_mul, h2half]
    rw [hsq, hbar_fermat]
  have hIsSqα : IsSquare α :=
    (galois2_isSquare_iff p hp3 α hα0).mpr hαhalf
  have h1αp1 : (1 + α) ^ (p + 1) = γK := by
    rw [pow_succ, add_pow_char (1 : K) α p, one_pow, hαp]
    have hγeq : γK = (1 + abar * η ^ 2) * (1 + abar * η) := by
      dsimp [γK, γ0]
      have hmap : algebraMap (ZMod p) K (1 - a + a ^ 2) =
          1 - abar + abar ^ 2 := by
        simp [abar]
      rw [hmap]
      exact hprod_fact.symm
    rw [hγeq]
  have h1αhalf : (1 + α) ^ ((p ^ 2 - 1) / 2) =
      algebraMap (ZMod p) K (γ0 ^ ((p - 1) / 2)) := by
    calc (1 + α) ^ ((p ^ 2 - 1) / 2)
        = ((1 + α) ^ (p + 1)) ^ ((p - 1) / 2) := by
            rw [halfD_eq_mul_pred p hpodd, pow_mul]
      _ = γK ^ ((p - 1) / 2) := by rw [h1αp1]
      _ = algebraMap (ZMod p) K (γ0 ^ ((p - 1) / 2)) := by
            dsimp [γK]; rw [map_pow]
  have hIsSq1α_iff : IsSquare (1 + α) ↔ IsSquare γ0 := by
    rw [galois2_isSquare_iff p hp3 (1 + α) h1α0,
      h1αhalf, zmod_isSquare_iff_pow p hp3 γ0 hγ0_ne]
    constructor
    · intro h
      apply (algebraMap (ZMod p) K).injective
      rw [h, map_one]
    · intro h
      rw [h, map_one]
  have hEval := r3_eval_even_iff p hp3 n hn α hα3
  constructor
  · intro hEq
    have hs := hEval.mp hEq
    exact ⟨hγ0_ne, hIsSq1α_iff.mp hs.2⟩
  · intro h
    exact hEval.mpr ⟨hIsSqα, hIsSq1α_iff.mpr h.2⟩

end ShuniaA4Aux

namespace ShuniaA4Aux
open Polynomial

private lemma map_F3 (p : ℕ) [Fact p.Prime] :
    Polynomial.map (algebraMap (ZMod p) (GaloisField p 2))
      ((X ^ 3 - C 2 : (ZMod p)[X])) =
      (X ^ 3 - C 2 : (GaloisField p 2)[X]) := by
  simp [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_C, map_ofNat]

private lemma eval_map_G (p : ℕ) [Fact p.Prime] (n : ℕ) (x : GaloisField p 2) :
    (Polynomial.map (algebraMap (ZMod p) (GaloisField p 2))
      (((1 + X) ^ n - (1 + X ^ n)) : (ZMod p)[X])).eval x =
      (1 + x) ^ n - (1 + x ^ n) := by
  simp [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_add,
    Polynomial.map_one, Polynomial.map_X, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X]

end ShuniaA4Aux

namespace ShuniaA4Aux
open Polynomial

private lemma r3_poly_dvd_iff_even (p : ℕ) [Fact p.Prime] (hp3 : 3 < p)
    (hpmod3 : p % 3 = 2) (n : ℕ)
    (hn : n % (p ^ 2 - 1) = p + (p ^ 2 - 1) / 2) :
    ((X ^ 3 - C 2 : (ZMod p)[X]) ∣ ((1 + X) ^ n - (1 + X ^ n)) ↔
      ∀ a : ZMod p, a ^ 3 = 2 →
        1 - a + a ^ 2 ≠ 0 ∧ IsSquare (1 - a + a ^ 2)) := by
  classical
  let K := GaloisField p 2
  let φ : ZMod p →+* K := algebraMap (ZMod p) K
  let Fp : (ZMod p)[X] := X ^ 3 - C 2
  let Gp : (ZMod p)[X] := (1 + X) ^ n - (1 + X ^ n)
  change (Fp ∣ Gp ↔ ∀ a : ZMod p, a ^ 3 = 2 →
    1 - a + a ^ 2 ≠ 0 ∧ IsSquare (1 - a + a ^ 2))
  constructor
  · intro hdvd a ha3
    obtain ⟨ω, hω3, hω1, hωsum⟩ := exists_cube_root_unity_two p hpmod3
    have hmapdvd : (X ^ 3 - C 2 : K[X]) ∣ Polynomial.map φ Gp := by
      have h := Polynomial.map_dvd φ hdvd
      dsimp [Fp] at h
      have hF := map_F3 p
      -- φ is algebraMap defeq
      rwa [show Polynomial.map φ (X ^ 3 - C 2 : (ZMod p)[X]) =
          (X ^ 3 - C 2 : K[X]) from map_F3 p] at h
    let α : K := φ a * ω
    have hα3 : α ^ 3 = 2 := by
      dsimp [α]
      have ha3' : (φ a) ^ 3 = 2 := by
        have h := congr_arg φ ha3
        have h2map : φ (2 : ZMod p) = 2 := by rw [map_ofNat]
        rw [map_pow, h2map] at h
        exact h
      calc (φ a * ω) ^ 3 = (φ a) ^ 3 * ω ^ 3 := by ring
        _ = 2 := by rw [ha3', hω3]; ring
    have heval0 : (Polynomial.map φ Gp).eval α = 0 := by
      rcases hmapdvd with ⟨q, hq⟩
      rw [hq]
      simp [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, hα3]
    have hEq : (1 + α) ^ n = 1 + α ^ n := by
      have h := heval0
      rw [show (Polynomial.map φ Gp).eval α =
          (1 + α) ^ n - (1 + α ^ n) from by
        dsimp [Gp]
        exact eval_map_G p n α] at h
      exact sub_eq_zero.mp h
    have hiff := r3_nontrivial_root_even p hp3 hpmod3 n hn a ha3 ω hω3 hω1
    exact hiff.mp hEq
  · intro hcond
    obtain ⟨a0, ha03⟩ := exists_cube_eq_two_zmod p hp3 hpmod3
    obtain ⟨ω, hω3, hω1, hωsum⟩ := exists_cube_root_unity_two p hpmod3
    let abar : K := φ a0
    let S : Finset K := {abar, abar * ω, abar * ω ^ 2}
    have hS : ∀ x, x ∈ S ↔ x = φ a0 ∨ x = φ a0 * ω ∨ x = φ a0 * ω ^ 2 := by
      intro x
      simp [S, abar]
    have hfact := cube_root_finset_prod p hp3 hpmod3 a0 ha03 ω hω3 hω1 S hS
    have hGx : ∀ x : K, (1 + x) ^ n = 1 + x ^ n →
        (Polynomial.map φ Gp).eval x = 0 := by
      intro x hx
      have h : (Polynomial.map φ Gp).eval x = (1 + x) ^ n - (1 + x ^ n) := by
        dsimp [Gp]
        exact eval_map_G p n x
      rw [h, hx, sub_self]
    have hrootbar : abar ^ 3 = 2 := by
      dsimp [abar]
      have h := congr_arg φ ha03
      have h2map : φ (2 : ZMod p) = 2 := by rw [map_ofNat]
      rw [map_pow, h2map] at h
      exact h
    have hbarEq : (1 + abar) ^ n = 1 + abar ^ n := by
      have hev := r3_eval_even_iff p hp3 n hn abar hrootbar
      apply hev.mpr
      constructor
      · have hsq := isSquare_of_zmod_cast p hp3 a0
        simpa [abar, φ] using hsq
      · have hsq := isSquare_of_zmod_cast p hp3 (1 + a0)
        simpa [abar, φ] using hsq
    have hconda := hcond a0 ha03
    have hωEq : (1 + abar * ω) ^ n = 1 + (abar * ω) ^ n := by
      have hiff := r3_nontrivial_root_even p hp3 hpmod3 n hn a0 ha03 ω hω3 hω1
      exact hiff.mpr hconda
    have hω2ne1 : ω ^ 2 ≠ 1 := by
      intro h2
      apply hω1
      calc ω = ω * 1 := (mul_one _).symm
        _ = ω * ω ^ 2 := by rw [h2]
        _ = ω ^ 3 := by ring
        _ = 1 := hω3
    have hω23 : (ω ^ 2) ^ 3 = 1 := by
      calc (ω ^ 2) ^ 3 = (ω ^ 3) ^ 2 := by ring
        _ = 1 := by rw [hω3]; ring
    have hω2Eq : (1 + abar * ω ^ 2) ^ n = 1 + (abar * ω ^ 2) ^ n := by
      have hiff := r3_nontrivial_root_even p hp3 hpmod3 n hn a0 ha03 (ω ^ 2) hω23 hω2ne1
      exact hiff.mpr hconda
    have hevalS : ∀ x ∈ S, (Polynomial.map φ Gp).eval x = 0 := by
      intro x hx
      rw [hS x] at hx
      rcases hx with rfl | rfl | rfl
      · exact hGx abar hbarEq
      · exact hGx (abar * ω) hωEq
      · exact hGx (abar * ω ^ 2) hω2Eq
    have hdvdK : (∏ x ∈ S, (X - C x)) ∣ Polynomial.map φ Gp :=
      prod_dvd_of_roots_K hevalS
    rw [hfact.2.1] at hdvdK
    have hdvdK' : Polynomial.map φ (X ^ 3 - C 2 : (ZMod p)[X]) ∣
        Polynomial.map φ Gp := by
      rw [show Polynomial.map φ (X ^ 3 - C 2 : (ZMod p)[X]) =
          (X ^ 3 - C 2 : K[X]) from map_F3 p]
      exact hdvdK
    have hdvd := (Polynomial.map_dvd_map' φ).mp hdvdK'
    exact hdvd

private lemma r3_poly_dvd_odd (p : ℕ) [Fact p.Prime] (hp3 : 3 < p)
    (hpmod3 : p % 3 = 2) (n : ℕ)
    (hn : n % (p ^ 2 - 1) = p) :
    (X ^ 3 - C 2 : (ZMod p)[X]) ∣ ((1 + X) ^ n - (1 + X ^ n)) := by
  classical
  let K := GaloisField p 2
  let φ : ZMod p →+* K := algebraMap (ZMod p) K
  let Gp : (ZMod p)[X] := (1 + X) ^ n - (1 + X ^ n)
  obtain ⟨a0, ha03⟩ := exists_cube_eq_two_zmod p hp3 hpmod3
  obtain ⟨ω, hω3, hω1, hωsum⟩ := exists_cube_root_unity_two p hpmod3
  let abar : K := φ a0
  let S : Finset K := {abar, abar * ω, abar * ω ^ 2}
  have hS : ∀ x, x ∈ S ↔ x = φ a0 ∨ x = φ a0 * ω ∨ x = φ a0 * ω ^ 2 := by
    intro x
    simp [S, abar]
  have hfact := cube_root_finset_prod p hp3 hpmod3 a0 ha03 ω hω3 hω1 S hS
  have hGx : ∀ x : K, (1 + x) ^ n = 1 + x ^ n →
      (Polynomial.map φ Gp).eval x = 0 := by
    intro x hx
    have h : (Polynomial.map φ Gp).eval x = (1 + x) ^ n - (1 + x ^ n) := by
      dsimp [Gp]
      exact eval_map_G p n x
    rw [h, hx, sub_self]
  have hevalS : ∀ x ∈ S, (Polynomial.map φ Gp).eval x = 0 := by
    intro x hx
    have hx3 := hfact.2.2 x hx
    exact hGx x (r3_eval_odd p hp3 n hn x hx3)
  have hdvdK : (∏ x ∈ S, (X - C x)) ∣ Polynomial.map φ Gp :=
    prod_dvd_of_roots_K hevalS
  rw [hfact.2.1] at hdvdK
  have hdvdK' : Polynomial.map φ (X ^ 3 - C 2 : (ZMod p)[X]) ∣
      Polynomial.map φ Gp := by
    rw [show Polynomial.map φ (X ^ 3 - C 2 : (ZMod p)[X]) =
        (X ^ 3 - C 2 : K[X]) from map_F3 p]
    exact hdvdK
  exact (Polynomial.map_dvd_map' φ).mp hdvdK'

end ShuniaA4Aux

namespace ShuniaA4Aux
open Polynomial

private lemma four_dvd_succ_of_mod4_eq_three {a : ℕ} (h : a % 4 = 3) : 4 ∣ a + 1 := by
  refine ⟨a / 4 + 1, ?_⟩
  have ha : a % 4 + 4 * (a / 4) = a := Nat.mod_add_div a 4
  rw [h] at ha
  omega

private lemma sq_sub_one_eq_mul {p : ℕ} (hp : 1 ≤ p) :
    p ^ 2 - 1 = (p - 1) * (p + 1) := by
  have hp2ge : 1 ≤ p ^ 2 := by nlinarith
  apply Nat.cast_injective (R := ℤ)
  rw [Nat.cast_sub hp2ge, Nat.cast_mul, Nat.cast_sub hp]
  push_cast
  ring

private lemma D_div4_eq_of_mod4_eq_three {p : ℕ} (hp4 : p % 4 = 3) :
    (p ^ 2 - 1) / 4 = (p - 1) * ((p + 1) / 4) := by
  have h4p : 4 ∣ p + 1 := four_dvd_succ_of_mod4_eq_three hp4
  rcases h4p with ⟨k, hk⟩
  have hk' : (p + 1) / 4 = k := by
    rw [hk, Nat.mul_div_cancel_left _ (by norm_num : 0 < 4)]
  rw [hk']
  have hpge : 1 ≤ p := by omega
  have hprod : p ^ 2 - 1 = 4 * ((p - 1) * k) := by
    rw [sq_sub_one_eq_mul hpge, hk]
    ring
  rw [hprod, Nat.mul_div_cancel_left _ (by norm_num : 0 < 4)]

private lemma D_half_eq_two_mul_div4_of_mod4_eq_three {p : ℕ} (hp4 : p % 4 = 3) :
    (p ^ 2 - 1) / 2 = 2 * ((p ^ 2 - 1) / 4) := by
  have h4p : 4 ∣ p + 1 := four_dvd_succ_of_mod4_eq_three hp4
  rcases h4p with ⟨k, hk⟩
  have hpge : 1 ≤ p := by omega
  have hprod : p ^ 2 - 1 = 4 * ((p - 1) * k) := by
    rw [sq_sub_one_eq_mul hpge, hk]
    ring
  have h4dvd : 4 ∣ p ^ 2 - 1 := ⟨(p - 1) * k, hprod⟩
  have hD4 : p ^ 2 - 1 = 4 * ((p ^ 2 - 1) / 4) := (Nat.mul_div_cancel' h4dvd).symm
  rw [hD4]
  omega

end ShuniaA4Aux

namespace ShuniaA4Aux
open Polynomial

private lemma exists_quartic_root_finset (p : ℕ) [Fact p.Prime] (hp3 : 3 < p)
    (hp4 : p % 4 = 3) :
    ∃ S : Finset (GaloisField p 2),
      S.card = 4 ∧
      (∏ x ∈ S, (X - C x)) = (X ^ 4 - C 2 : (GaloisField p 2)[X]) ∧
      ∀ x ∈ S, x ^ 4 = 2 := by
  classical
  let K := GaloisField p 2
  letI : Fintype K := Fintype.ofFinite K
  have hcard : Fintype.card K = p ^ 2 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p 2 (by norm_num)
  have hp2ne0 : (2 : K) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff K p 2).mp h
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have h2z : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have hQ : (p ^ 2 - 1) / 2 = 2 * ((p ^ 2 - 1) / 4) :=
    D_half_eq_two_mul_div4_of_mod4_eq_three hp4
  have hR : (p ^ 2 - 1) / 4 = (p - 1) * ((p + 1) / 4) :=
    D_div4_eq_of_mod4_eq_three hp4
  have hfermatK : (2 : K) ^ (p - 1) = 1 := by
    have h := congr_arg (fun x : ZMod p => algebraMap (ZMod p) K x)
      (ZMod.pow_card_sub_one_eq_one h2z)
    have h2map : algebraMap (ZMod p) K (2 : ZMod p) = 2 := by rw [map_ofNat]
    rw [map_pow, h2map, map_one] at h
    exact h
  have h2D4 : (2 : K) ^ ((p ^ 2 - 1) / 4) = 1 := by
    rw [hR, pow_mul, hfermatK, one_pow]
  have hIsSq2 : IsSquare (2 : K) := by
    have h := isSquare_of_zmod_cast p hp3 (2 : ZMod p)
    have h2map : algebraMap (ZMod p) (GaloisField p 2) (2 : ZMod p) = 2 := by
      rw [map_ofNat]
    rw [h2map] at h
    exact h
  obtain ⟨α0, hα0eq⟩ := hIsSq2
  have hα0sq : α0 ^ 2 = 2 := by
    have h : α0 * α0 = 2 := hα0eq.symm
    simpa [pow_two] using h
  have hα0ne : α0 ≠ 0 := by
    intro h0
    rw [h0] at hα0sq
    norm_num at hα0sq
    exact hp2ne0 hα0sq.symm
  have hα0half : α0 ^ ((p ^ 2 - 1) / 2) = 1 := by
    rw [hQ, pow_mul, hα0sq, h2D4]
  have hα0_isSq : IsSquare α0 :=
    (galois2_isSquare_iff p hp3 α0 hα0ne).mpr hα0half
  obtain ⟨β, hβeq⟩ := hα0_isSq
  have hβsq : β ^ 2 = α0 := by
    have h : β * β = α0 := hβeq.symm
    simpa [pow_two] using h
  have hβ4 : β ^ 4 = 2 := by
    calc β ^ 4 = (β ^ 2) ^ 2 := by ring
      _ = α0 ^ 2 := by rw [hβsq]
      _ = 2 := hα0sq
  have hnegαhalf : (-α0) ^ ((p ^ 2 - 1) / 2) = 1 := by
    have hnegpow : ((-1 : K) ^ ((p ^ 2 - 1) / 2)) = 1 := by
      rw [hQ, pow_mul]
      norm_num
    calc (-α0) ^ ((p ^ 2 - 1) / 2)
        = ((-1 : K) * α0) ^ ((p ^ 2 - 1) / 2) := by
          rw [show -α0 = (-1 : K) * α0 by ring]
      _ = ((-1 : K) ^ ((p ^ 2 - 1) / 2)) * α0 ^ ((p ^ 2 - 1) / 2) := by
          rw [mul_pow]
      _ = 1 := by rw [hnegpow, hα0half, mul_one]
  have hnegαne : -α0 ≠ 0 := by
    intro h0
    apply hα0ne
    linear_combination -h0
  have hnegα_isSq : IsSquare (-α0) :=
    (galois2_isSquare_iff p hp3 (-α0) hnegαne).mpr hnegαhalf
  obtain ⟨γ, hγeq⟩ := hnegα_isSq
  have hγsq : γ ^ 2 = -α0 := by
    have h : γ * γ = -α0 := hγeq.symm
    simpa [pow_two] using h
  have hγ4 : γ ^ 4 = 2 := by
    calc γ ^ 4 = (γ ^ 2) ^ 2 := by ring
      _ = (-α0) ^ 2 := by rw [hγsq]
      _ = α0 ^ 2 := by ring
      _ = 2 := hα0sq
  have hβ0 : β ≠ 0 := by
    intro h0
    rw [h0] at hβ4
    norm_num at hβ4
    exact hp2ne0 hβ4.symm
  have hγ0 : γ ≠ 0 := by
    intro h0
    rw [h0] at hγ4
    norm_num at hγ4
    exact hp2ne0 hγ4.symm
  have h2α0ne : (2 : K) * α0 ≠ 0 := by
    exact mul_ne_zero hp2ne0 hα0ne
  have hsq_contra : ∀ {x y : K}, x ^ 2 = α0 → y ^ 2 = -α0 → x ≠ y := by
    intro x y hx hy hxy
    apply h2α0ne
    have hEq : α0 = -α0 := by
      calc α0 = x ^ 2 := hx.symm
        _ = y ^ 2 := by rw [hxy]
        _ = -α0 := hy
    linear_combination hEq
  have hsq_contra_neg : ∀ {x y : K}, x ^ 2 = α0 → y ^ 2 = -α0 → x ≠ -y := by
    intro x y hx hy hxy
    apply h2α0ne
    have hEq : α0 = -α0 := by
      calc α0 = x ^ 2 := hx.symm
        _ = (-y) ^ 2 := by rw [hxy]
        _ = y ^ 2 := by ring
        _ = -α0 := hy
    linear_combination hEq
  have hβ_ne_negβ : β ≠ -β := by
    intro h
    have h2 : (2 : K) * β = 0 := by linear_combination h
    rcases mul_eq_zero.mp h2 with h2z | hβz
    · exact hp2ne0 h2z
    · exact hβ0 hβz
  have hγ_ne_negγ : γ ≠ -γ := by
    intro h
    have h2 : (2 : K) * γ = 0 := by linear_combination h
    rcases mul_eq_zero.mp h2 with h2z | hγz
    · exact hp2ne0 h2z
    · exact hγ0 hγz
  have hβ_ne_γ : β ≠ γ := hsq_contra hβsq hγsq
  have hβ_ne_negγ : β ≠ -γ := hsq_contra_neg hβsq hγsq
  have hnegβ_ne_γ : -β ≠ γ := by
    intro h
    apply hsq_contra_neg hβsq hγsq
    linear_combination -h
  have hnegβ_ne_negγ : -β ≠ -γ := by
    intro h
    apply hβ_ne_γ
    linear_combination -h
  let S : Finset K := {β, -β, γ, -γ}
  have hS_eq : S = {β, -β, γ, -γ} := rfl
  have hcardS : S.card = 4 := by
    rw [hS_eq]
    simp [hβ_ne_negβ, hγ_ne_negγ, hβ_ne_γ, hβ_ne_negγ, hnegβ_ne_γ, hnegβ_ne_negγ]
  have hroots : ∀ x ∈ S, x ^ 4 = 2 := by
    intro x hx
    simp [S] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hβ4
    · calc (-β) ^ 4 = β ^ 4 := by ring
        _ = 2 := hβ4
    · exact hγ4
    · calc (-γ) ^ 4 = γ ^ 4 := by ring
        _ = 2 := hγ4
  have hXeval : ∀ x ∈ S, (X ^ 4 - C 2 : K[X]).eval x = 0 := by
    intro x hx
    have hx4 := hroots x hx
    simp [Polynomial.eval_sub, Polynomial.eval_pow, hx4]
  have hP_dvd : (∏ x ∈ S, (X - C x)) ∣ (X ^ 4 - C 2 : K[X]) :=
    prod_dvd_of_roots_K hXeval
  have hP_monic : (∏ x ∈ S, (X - C x)).Monic :=
    monic_prod_of_monic _ _ fun x _ => monic_X_sub_C x
  have hX_monic : (X ^ 4 - C 2 : K[X]).Monic := monic_X_pow_sub_C 2 (by norm_num)
  have hdegP : (∏ x ∈ S, (X - C x)).natDegree = 4 := by
    rw [natDegree_finsetProd_X_sub_C_eq_card]
    exact hcardS
  have hdegX : (X ^ 4 - C 2 : K[X]).natDegree = 4 := natDegree_X_pow_sub_C
  have heq : (X ^ 4 - C 2 : K[X]) = (∏ x ∈ S, (X - C x)) := by
    apply eq_of_monic_of_dvd_of_natDegree_le hP_monic hX_monic hP_dvd
    rw [hdegP, hdegX]
  exact ⟨S, hcardS, heq.symm, hroots⟩

end ShuniaA4Aux

namespace ShuniaA4Aux
open Polynomial

private lemma r4_eval_even_iff (p : ℕ) [Fact p.Prime] (hp3 : 3 < p)
    (n : ℕ) (hn : n % (p ^ 2 - 1) = p + (p ^ 2 - 1) / 2)
    (α : GaloisField p 2) (hα4 : α ^ 4 = 2) :
    (1 + α) ^ n = 1 + α ^ n ↔ IsSquare α ∧ IsSquare (1 + α) := by
  let K := GaloisField p 2
  letI : Fintype K := Fintype.ofFinite K
  have hcard : Fintype.card K = p ^ 2 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p 2 (by norm_num)
  have hpodd : Odd p := by
    have hpPrime : p.Prime := Fact.out
    exact hpPrime.odd_of_ne_two (by omega)
  have hp2ne0 : (2 : K) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff K p 2).mp h
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have hp2ne1 : (2 : K) ≠ 1 := by
    intro h
    have h1 : (1 : K) = 0 := by linear_combination h
    exact one_ne_zero h1
  have hα0 : α ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num : 4 ≠ 0)] at hα4
    exact hp2ne0 hα4.symm
  have hαne : α ≠ -1 := by
    intro hneg
    have h2val : (2 : K) = 1 := by
      rw [← hα4, hneg]; ring
    exact hp2ne1 h2val
  have h1α0 : 1 + α ≠ 0 := by
    intro h
    have hneg : α = -1 := by linear_combination h
    exact hαne hneg
  have hαD : α ^ (p ^ 2 - 1) = 1 := by
    have h := FiniteField.pow_card_sub_one_eq_one α hα0
    rwa [hcard] at h
  have h1αD : (1 + α) ^ (p ^ 2 - 1) = 1 := by
    have h := FiniteField.pow_card_sub_one_eq_one (1 + α) h1α0
    rwa [hcard] at h
  have hαp2 : α ^ (p ^ 2) = α := by
    have h := FiniteField.pow_card α
    rwa [hcard] at h
  have hp2odd : Odd (p ^ 2) := by
    obtain ⟨m, hm⟩ := hpodd
    exact ⟨2 * m * m + 2 * m, by rw [hm]; ring⟩
  have hD_even : 2 ∣ p ^ 2 - 1 := by
    obtain ⟨m, hm⟩ := hp2odd
    refine ⟨m, ?_⟩
    omega
  have hD_half : 2 * ((p ^ 2 - 1) / 2) = p ^ 2 - 1 := by
    rw [mul_comm]
    exact Nat.div_mul_cancel hD_even
  have hhalf2 : ((p ^ 2 - 1) / 2) * 2 = p ^ 2 - 1 := by
    simpa [mul_comm] using hD_half
  have hn_eq : n = (p + (p ^ 2 - 1) / 2) + (p ^ 2 - 1) * (n / (p ^ 2 - 1)) := by
    have h := Nat.mod_add_div n (p ^ 2 - 1)
    rw [hn] at h
    exact h.symm
  have hαn : α ^ n = α ^ p * α ^ ((p ^ 2 - 1) / 2) := by
    rw [hn_eq, pow_add, pow_add, pow_mul, hαD, one_pow, mul_one]
  have h1αn : (1 + α) ^ n = (1 + α) ^ p * (1 + α) ^ ((p ^ 2 - 1) / 2) := by
    rw [hn_eq, pow_add, pow_add, pow_mul, h1αD, one_pow, mul_one]
  have h1p : (1 + α) ^ p = 1 + α ^ p := by
    simpa using add_pow_char (1 : K) α p
  let A : K := (1 + α) ^ ((p ^ 2 - 1) / 2)
  let B : K := α ^ ((p ^ 2 - 1) / 2)
  have hA2 : A ^ 2 = 1 := by
    dsimp [A]
    rw [← pow_mul, hhalf2, h1αD]
  have hB2 : B ^ 2 = 1 := by
    dsimp [B]
    rw [← pow_mul, hhalf2, hαD]
  constructor
  · intro hEq
    have hsign : (1 + α ^ p) * A = 1 + α ^ p * B := by
      rw [h1αn, hαn, h1p] at hEq
      simpa [A, B, mul_assoc] using hEq
    have hs := sign_equation_iff hp2ne0 hpodd hα0 hαne hαp2 hA2 hB2 hsign
    constructor
    · apply (galois2_isSquare_iff p hp3 α hα0).mpr
      exact hs.2
    · apply (galois2_isSquare_iff p hp3 (1 + α) h1α0).mpr
      exact hs.1
  · rintro ⟨hαsq, h1αsq⟩
    have hB : α ^ ((p ^ 2 - 1) / 2) = 1 :=
      (galois2_isSquare_iff p hp3 α hα0).mp hαsq
    have hA : (1 + α) ^ ((p ^ 2 - 1) / 2) = 1 :=
      (galois2_isSquare_iff p hp3 (1 + α) h1α0).mp h1αsq
    rw [h1αn, hαn, h1p, hA, hB]
    ring

end ShuniaA4Aux

namespace ShuniaA4Aux
open Polynomial

private lemma D_mul_div8 {p : ℕ} (hp4 : p % 4 = 3) :
    p ^ 2 - 1 = 8 * (((p - 1) / 2) * ((p + 1) / 4)) := by
  have h4p : 4 ∣ p + 1 := four_dvd_succ_of_mod4_eq_three hp4
  have h2p : 2 ∣ p - 1 := by
    refine ⟨2 * (p / 4) + 1, ?_⟩
    have ha : p % 4 + 4 * (p / 4) = p := Nat.mod_add_div p 4
    rw [hp4] at ha
    omega
  have h2eq : 2 * ((p - 1) / 2) = p - 1 := Nat.mul_div_cancel' h2p
  have h4eq : 4 * ((p + 1) / 4) = p + 1 := Nat.mul_div_cancel' h4p
  have hpge : 1 ≤ p := by omega
  have hsq : p ^ 2 - 1 = (p - 1) * (p + 1) := sq_sub_one_eq_mul hpge
  have hgoal : (p - 1) * (p + 1) = 8 * (((p - 1) / 2) * ((p + 1) / 4)) := by
    nlinarith [h2eq, h4eq]
  exact hsq.trans hgoal

private lemma D_div8_eq {p : ℕ} (hp4 : p % 4 = 3) :
    (p ^ 2 - 1) / 8 = ((p - 1) / 2) * ((p + 1) / 4) := by
  rw [D_mul_div8 hp4, Nat.mul_div_cancel_left _ (by norm_num : 0 < 8)]

private lemma D_half_eq_four_mul_div8 {p : ℕ} (hp4 : p % 4 = 3) :
    (p ^ 2 - 1) / 2 = 4 * ((p ^ 2 - 1) / 8) := by
  have h8dvd : 8 ∣ p ^ 2 - 1 := ⟨((p - 1) / 2) * ((p + 1) / 4), D_mul_div8 hp4⟩
  have hD8 : p ^ 2 - 1 = 8 * ((p ^ 2 - 1) / 8) := (Nat.mul_div_cancel' h8dvd).symm
  rw [hD8]
  omega

private lemma two_pow_D8_eq_one_iff_mod8 (p : ℕ) [Fact p.Prime] (hp3 : 3 < p)
    (hp4 : p % 4 = 3) :
    (2 : GaloisField p 2) ^ ((p ^ 2 - 1) / 8) = 1 ↔ p % 8 = 7 := by
  let K := GaloisField p 2
  have h2z : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have hp2ne0 : (2 : K) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff K p 2).mp h
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have hpodd : Odd p := by
    have hpPrime : p.Prime := Fact.out
    exact hpPrime.odd_of_ne_two (by omega)
  have h2p : 2 ∣ p - 1 := by
    refine ⟨2 * (p / 4) + 1, ?_⟩
    have ha : p % 4 + 4 * (p / 4) = p := Nat.mod_add_div p 4
    rw [hp4] at ha
    omega
  have h2half : 2 * ((p - 1) / 2) = p - 1 := Nat.mul_div_cancel' h2p
  let A : ZMod p := (2 : ZMod p) ^ ((p - 1) / 2)
  have hA2 : A ^ 2 = 1 := by
    dsimp [A]
    rw [pow_two, ← pow_add,
      show (p - 1) / 2 + (p - 1) / 2 = p - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one h2z
  have hA_one_iff : A = 1 ↔ p % 8 = 7 := by
    have h1 : IsSquare (2 : ZMod p) ↔ A = 1 := by
      have h := zmod_isSquare_iff_pow p hp3 (2 : ZMod p) h2z
      simpa [A] using h
    have hpn2 : p ≠ 2 := by omega
    have h2 : IsSquare (2 : ZMod p) ↔ p % 8 = 7 := by
      rw [ZMod.exists_sq_eq_two_iff hpn2]
      constructor
      · rintro (h1 | h7)
        · omega
        · exact h7
      · intro h7; exact Or.inr h7
    exact h1.symm.trans h2
  have hmap2 : algebraMap (ZMod p) K A = (2 : K) ^ ((p - 1) / 2) := by
    dsimp [A]
    rw [map_pow, map_ofNat]
  have hpow : (2 : K) ^ ((p ^ 2 - 1) / 8) =
      (algebraMap (ZMod p) K A) ^ ((p + 1) / 4) := by
    rw [D_div8_eq hp4, pow_mul]
    exact congr_arg (fun z : K => z ^ ((p + 1) / 4)) hmap2.symm
  have hp8cases : p % 8 = 3 ∨ p % 8 = 7 := by omega
  constructor
  · intro h1
    by_contra hne
    have h83 : p % 8 = 3 := by rcases hp8cases with h | h; exact h; exact absurd h hne
    have hAm : A ^ ((p + 1) / 4) = 1 := by
      apply (algebraMap (ZMod p) K).injective
      rw [map_pow, map_one]
      rw [← hpow]
      exact h1
    have hAne1 : A ≠ 1 := fun h => hne (hA_one_iff.mp h)
    have hAneg : A = -1 := by
      rcases sq_eq_one_iff.mp hA2 with h | h
      · exact absurd h hAne1
      · exact h
    have hm_odd : Odd ((p + 1) / 4) := by
      let q := p / 8
      have hp_eq : p = 8 * q + 3 := by
        have h := Nat.mod_add_div p 8
        rw [h83] at h
        dsimp [q]
        omega
      refine ⟨q, ?_⟩
      have hpeq : p + 1 = 4 * (2 * q + 1) := by rw [hp_eq]; ring
      rw [hpeq, Nat.mul_div_cancel_left _ (by norm_num : 0 < 4)]
    have hneg1 : (-1 : ZMod p) ≠ 1 := by
      intro h
      have h2zero : (2 : ZMod p) = 0 := by linear_combination -h
      exact h2z h2zero
    rw [hAneg, Odd.neg_one_pow hm_odd] at hAm
    exact hneg1 hAm
  · intro h8
    have hA1 : A = 1 := hA_one_iff.mpr h8
    rw [hpow, hA1, map_one, one_pow]

end ShuniaA4Aux

namespace ShuniaA4Aux
open Polynomial

private lemma nonsquare_root_of_two_frobenius (p : ℕ) [Fact p.Prime] (hp3 : 3 < p)
    (b : ZMod p) (hb2 : b ^ 2 = 2) (hbn : ¬ IsSquare b) :
    ∃ α : GaloisField p 2,
      α ^ 2 = algebraMap (ZMod p) (GaloisField p 2) b ∧
      α ^ p = -α ∧ 1 + α ≠ 0 := by
  let K := GaloisField p 2
  let φ : ZMod p →+* K := algebraMap (ZMod p) K
  have h2z : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have hb0 : b ≠ 0 := by
    intro h0
    rw [h0] at hb2
    norm_num at hb2
    exact h2z hb2.symm
  have hIsSq : IsSquare (φ b) := by
    have h := isSquare_of_zmod_cast p hp3 b
    exact h
  obtain ⟨α, hαeq⟩ := hIsSq
  have hαsq : α ^ 2 = φ b := by
    have h : α * α = φ b := hαeq.symm
    simpa [pow_two] using h
  have hα0 : α ≠ 0 := by
    intro h0
    rw [h0] at hαsq
    have hφ0 : φ b = 0 := by simpa using hαsq.symm
    apply hb0
    apply φ.injective
    simpa using hφ0
  have hαp_sq : (α ^ p) ^ 2 = α ^ 2 := by
    calc (α ^ p) ^ 2 = α ^ (p * 2) := by rw [← pow_mul]
      _ = α ^ (2 * p) := by rw [mul_comm]
      _ = (α ^ 2) ^ p := by rw [pow_mul]
      _ = (φ b) ^ p := by rw [hαsq]
      _ = φ b := by rw [← map_pow, ZMod.pow_card]
      _ = α ^ 2 := hαsq.symm
  have hcases : α ^ p = α ∨ α ^ p = -α := by
    have hfac : (α ^ p - α) * (α ^ p + α) = 0 := by
      have h : (α ^ p - α) * (α ^ p + α) = (α ^ p) ^ 2 - α ^ 2 := by ring
      rw [h, hαp_sq, sub_self]
    rcases mul_eq_zero.mp hfac with h | h
    · left; linear_combination h
    · right; linear_combination h
  have hp_pos : 1 ≤ p := by omega
  have hpodd : Odd p := by
    have hpPrime : p.Prime := Fact.out
    exact hpPrime.odd_of_ne_two (by omega)
  have h2p : 2 ∣ p - 1 := by
    obtain ⟨m, hm⟩ := hpodd
    exact ⟨m, by omega⟩
  have h2half : 2 * ((p - 1) / 2) = p - 1 := Nat.mul_div_cancel' h2p
  have hne_pos : α ^ p ≠ α := by
    intro hEq
    have hpow : α ^ (p - 1) * α = α ^ p := by
      rw [← pow_succ, Nat.sub_add_cancel hp_pos]
    have hmul : α ^ (p - 1) * α = 1 * α := by
      rw [hpow, hEq, one_mul]
    have hαpminus : α ^ (p - 1) = 1 := by
      exact mul_right_cancel₀ hα0 hmul
    have hαsqpow : α ^ (p - 1) = (α ^ 2) ^ ((p - 1) / 2) := by
      calc α ^ (p - 1) = α ^ (2 * ((p - 1) / 2)) := by rw [h2half]
        _ = (α ^ 2) ^ ((p - 1) / 2) := by rw [pow_mul]
    rw [hαsqpow, hαsq, ← map_pow] at hαpminus
    have hbpow : b ^ ((p - 1) / 2) = 1 := φ.injective (by simpa using hαpminus)
    exact hbn ((zmod_isSquare_iff_pow p hp3 b hb0).mpr hbpow)
  have hαpneg : α ^ p = -α := hcases.resolve_left hne_pos
  have hp2ne1 : (2 : K) ≠ 1 := by
    intro h
    have h1 : (1 : K) = 0 := by linear_combination h
    exact one_ne_zero h1
  have h1α0 : 1 + α ≠ 0 := by
    intro h1
    have hneg : α = -1 := by linear_combination h1
    have h4 : α ^ 4 = 2 := by
      calc α ^ 4 = (α ^ 2) ^ 2 := by ring
        _ = (φ b) ^ 2 := by rw [hαsq]
        _ = φ (b ^ 2) := by rw [← map_pow]
        _ = φ 2 := by rw [hb2]
        _ = 2 := by rw [map_ofNat]
    rw [hneg] at h4
    norm_num at h4
    exact hp2ne1 h4.symm
  exact ⟨α, hαsq, hαpneg, h1α0⟩

end ShuniaA4Aux

namespace ShuniaA4Aux
open Polynomial

private lemma frobenius_eq_neg_of_sq_eq_nonsquare (p : ℕ) [Fact p.Prime] (hp3 : 3 < p)
    (b : ZMod p) (hbn : ¬ IsSquare b) (x : GaloisField p 2)
    (hx2 : x ^ 2 = algebraMap (ZMod p) (GaloisField p 2) b) :
    x ^ p = -x := by
  let K := GaloisField p 2
  let φ : ZMod p →+* K := algebraMap (ZMod p) K
  have h2z : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have hb0 : b ≠ 0 := by
    intro h0
    apply hbn
    exact ⟨0, by simp [h0]⟩
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0] at hx2
    have : φ b = 0 := by simpa using hx2.symm
    exact hb0 (φ.injective (by simpa using this))
  have hxp_sq : (x ^ p) ^ 2 = x ^ 2 := by
    calc (x ^ p) ^ 2 = x ^ (p * 2) := by rw [← pow_mul]
      _ = x ^ (2 * p) := by rw [mul_comm]
      _ = (x ^ 2) ^ p := by rw [pow_mul]
      _ = (φ b) ^ p := by rw [hx2]
      _ = φ b := by rw [← map_pow, ZMod.pow_card]
      _ = x ^ 2 := hx2.symm
  have hcases : x ^ p = x ∨ x ^ p = -x := by
    have hfac : (x ^ p - x) * (x ^ p + x) = 0 := by
      have h : (x ^ p - x) * (x ^ p + x) = (x ^ p) ^ 2 - x ^ 2 := by ring
      rw [h, hxp_sq, sub_self]
    rcases mul_eq_zero.mp hfac with h | h
    · left; linear_combination h
    · right; linear_combination h
  have hp_pos : 1 ≤ p := by omega
  have hpodd : Odd p := by
    have hpPrime : p.Prime := Fact.out
    exact hpPrime.odd_of_ne_two (by omega)
  have h2p : 2 ∣ p - 1 := by
    obtain ⟨m, hm⟩ := hpodd
    exact ⟨m, by omega⟩
  have h2half : 2 * ((p - 1) / 2) = p - 1 := Nat.mul_div_cancel' h2p
  refine hcases.resolve_left ?_
  intro hEq
  have hpow : x ^ (p - 1) * x = x ^ p := by
    rw [← pow_succ, Nat.sub_add_cancel hp_pos]
  have hmul : x ^ (p - 1) * x = 1 * x := by
    rw [hpow, hEq, one_mul]
  have hxpminus : x ^ (p - 1) = 1 := mul_right_cancel₀ hx0 hmul
  have hxsqpow : x ^ (p - 1) = (x ^ 2) ^ ((p - 1) / 2) := by
    calc x ^ (p - 1) = x ^ (2 * ((p - 1) / 2)) := by rw [h2half]
      _ = (x ^ 2) ^ ((p - 1) / 2) := by rw [pow_mul]
  rw [hxsqpow, hx2, ← map_pow] at hxpminus
  have hbpow : b ^ ((p - 1) / 2) = 1 := φ.injective (by simpa using hxpminus)
  exact hbn ((zmod_isSquare_iff_pow p hp3 b hb0).mpr hbpow)

private lemma isSquare_one_add_of_sq_eq_base (p : ℕ) [Fact p.Prime] (hp3 : 3 < p)
    (hp4 : p % 4 = 3) (hp8 : p % 8 = 7)
    (b : ZMod p) (hb2 : b ^ 2 = 2)
    (hcond : ∀ b : ZMod p, b ^ 2 = 2 → ¬ IsSquare b →
      1 - b ≠ 0 ∧ IsSquare (1 - b))
    (x : GaloisField p 2) (hx2 : x ^ 2 = algebraMap (ZMod p) (GaloisField p 2) b) :
    IsSquare (1 + x) := by
  let K := GaloisField p 2
  let φ : ZMod p →+* K := algebraMap (ZMod p) K
  have h2z : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have hpodd : Odd p := by
    have hpPrime : p.Prime := Fact.out
    exact hpPrime.odd_of_ne_two (by omega)
  have hb0 : b ≠ 0 := by
    intro h0
    rw [h0] at hb2
    norm_num at hb2
    exact h2z hb2.symm
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0] at hx2
    have : φ b = 0 := by simpa using hx2.symm
    exact hb0 (φ.injective (by simpa using this))
  by_cases hbsq : IsSquare b
  · obtain ⟨d, hd⟩ := hbsq
    have hd2 : d ^ 2 = b := by
      have h : d * d = b := hd.symm
      simpa [pow_two] using h
    have hfac : (x - φ d) * (x + φ d) = 0 := by
      have h : (x - φ d) * (x + φ d) = x ^ 2 - (φ d) ^ 2 := by ring
      rw [h, hx2, ← map_pow, hd2, sub_self]
    rcases mul_eq_zero.mp hfac with h | h
    · have hx : x = φ d := by linear_combination h
      have h1 : 1 + x = φ (1 + d) := by
        rw [hx, map_add, map_one]
      rw [h1]
      exact isSquare_of_zmod_cast p hp3 (1 + d)
    · have hx : x = -φ d := by linear_combination h
      have h1 : 1 + x = φ (1 - d) := by
        rw [hx]
        have : (1 : K) + -φ d = φ (1 - d) := by
          rw [map_sub, map_one]; ring
        exact this
      rw [h1]
      exact isSquare_of_zmod_cast p hp3 (1 - d)
  · obtain ⟨h1bne, h1bsq⟩ := hcond b hb2 hbsq
    have hxpneg : x ^ p = -x :=
      frobenius_eq_neg_of_sq_eq_nonsquare p hp3 b hbsq x hx2
    have h1x0 : 1 + x ≠ 0 := by
      intro h1
      have hxneg : x = -1 := by linear_combination h1
      have hb1 : b = 1 := by
        apply φ.injective
        calc φ b = x ^ 2 := hx2.symm
          _ = (-1) ^ 2 := by rw [hxneg]
          _ = 1 := by ring
          _ = φ (1 : ZMod p) := by simp
      have hb1sq : (1 : ZMod p) ^ 2 = 2 := by simpa [hb1] using hb2
      norm_num at hb1sq
      have h1z : (1 : ZMod p) = 0 := by linear_combination -hb1sq
      exact one_ne_zero h1z
    have h1x_p1 : (1 + x) ^ (p + 1) = φ (1 - b) := by
      rw [pow_succ, add_pow_char (1 : K) x p, one_pow, hxpneg]
      calc (1 + -x) * (1 + x) = 1 - x ^ 2 := by ring
        _ = 1 - φ b := by rw [hx2]
        _ = φ (1 - b) := by rw [map_sub, map_one]
    have hhalf : (1 + x) ^ ((p ^ 2 - 1) / 2) = 1 := by
      have hpow : (1 + x) ^ ((p ^ 2 - 1) / 2) =
          (φ (1 - b)) ^ ((p - 1) / 2) := by
        calc (1 + x) ^ ((p ^ 2 - 1) / 2)
            = ((1 + x) ^ (p + 1)) ^ ((p - 1) / 2) := by
                rw [halfD_eq_mul_pred p hpodd, pow_mul]
          _ = (φ (1 - b)) ^ ((p - 1) / 2) := by rw [h1x_p1]
      rw [hpow]
      have h1bpow : (1 - b) ^ ((p - 1) / 2) = 1 :=
        (zmod_isSquare_iff_pow p hp3 (1 - b) h1bne).mp h1bsq
      rw [← map_pow, h1bpow, map_one]
    exact (galois2_isSquare_iff p hp3 (1 + x) h1x0).mpr hhalf

end ShuniaA4Aux

namespace ShuniaA4Aux
open Polynomial

private lemma quartic_root_square_props (p : ℕ) [Fact p.Prime] (hp3 : 3 < p)
    (hp4 : p % 4 = 3) (hp8 : p % 8 = 7)
    (hcond : ∀ b : ZMod p, b ^ 2 = 2 → ¬ IsSquare b →
      1 - b ≠ 0 ∧ IsSquare (1 - b))
    (x : GaloisField p 2) (hx4 : x ^ 4 = 2) :
    IsSquare x ∧ IsSquare (1 + x) := by
  let K := GaloisField p 2
  let φ : ZMod p →+* K := algebraMap (ZMod p) K
  have h2ne0 : (2 : K) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff K p 2).mp h
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num : 4 ≠ 0)] at hx4
    exact h2ne0 hx4.symm
  have h2D8 : (2 : K) ^ ((p ^ 2 - 1) / 8) = 1 :=
    (two_pow_D8_eq_one_iff_mod8 p hp3 hp4).mpr hp8
  have hxhalf : x ^ ((p ^ 2 - 1) / 2) = 1 := by
    rw [D_half_eq_four_mul_div8 hp4, pow_mul, hx4, h2D8]
  have hIsSqx : IsSquare x := (galois2_isSquare_iff p hp3 x hx0).mpr hxhalf
  have hc2 : (x ^ 2) ^ 2 = 2 := by
    calc (x ^ 2) ^ 2 = x ^ 4 := by ring
      _ = 2 := hx4
  have hsq2 : IsSquare (2 : ZMod p) := by
    have hpne2 : p ≠ 2 := by omega
    exact (ZMod.exists_sq_eq_two_iff hpne2).mpr (Or.inr hp8)
  obtain ⟨r, hr⟩ := hsq2
  have hr2 : r ^ 2 = 2 := by
    have h : r * r = 2 := hr.symm
    simpa [pow_two] using h
  have hφr_sq : (φ r) ^ 2 = 2 := by
    rw [← map_pow, hr2, map_ofNat]
  have hfac : (x ^ 2 - φ r) * (x ^ 2 + φ r) = 0 := by
    have h : (x ^ 2 - φ r) * (x ^ 2 + φ r) = (x ^ 2) ^ 2 - (φ r) ^ 2 := by ring
    rw [h, hc2, hφr_sq, sub_self]
  refine ⟨hIsSqx, ?_⟩
  rcases mul_eq_zero.mp hfac with h | h
  · have hc_eq : x ^ 2 = φ r := by linear_combination h
    exact isSquare_one_add_of_sq_eq_base p hp3 hp4 hp8 r hr2 hcond x hc_eq
  · have hc_eq : x ^ 2 = -φ r := by linear_combination h
    let b : ZMod p := -r
    have hb2 : b ^ 2 = 2 := by
      dsimp [b]
      rw [neg_sq, hr2]
    have hx2 : x ^ 2 = φ b := by
      rw [hc_eq]
      dsimp [b]
      rw [map_neg]
    exact isSquare_one_add_of_sq_eq_base p hp3 hp4 hp8 b hb2 hcond x hx2

end ShuniaA4Aux

namespace ShuniaA4Aux
open Polynomial

private lemma eval_odd_of_ne_zero (p : ℕ) [Fact p.Prime] (hp3 : 3 < p)
    (n : ℕ) (hn : n % (p ^ 2 - 1) = p)
    (α : GaloisField p 2) (hα0 : α ≠ 0) (h1α0 : 1 + α ≠ 0) :
    (1 + α) ^ n = 1 + α ^ n := by
  let K := GaloisField p 2
  letI : Fintype K := Fintype.ofFinite K
  have hcard : Fintype.card K = p ^ 2 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p 2 (by norm_num)
  have hαD : α ^ (p ^ 2 - 1) = 1 := by
    have h := FiniteField.pow_card_sub_one_eq_one α hα0
    rwa [hcard] at h
  have h1αD : (1 + α) ^ (p ^ 2 - 1) = 1 := by
    have h := FiniteField.pow_card_sub_one_eq_one (1 + α) h1α0
    rwa [hcard] at h
  have hn_eq : n = p + (p ^ 2 - 1) * (n / (p ^ 2 - 1)) := by
    have h := Nat.mod_add_div n (p ^ 2 - 1)
    rw [hn] at h
    exact h.symm
  have hαn : α ^ n = α ^ p := by
    rw [hn_eq, pow_add, pow_mul, hαD, one_pow, mul_one]
  have h1αn : (1 + α) ^ n = (1 + α) ^ p := by
    rw [hn_eq, pow_add, pow_mul, h1αD, one_pow, mul_one]
  have h1p : (1 + α) ^ p = 1 + α ^ p := by
    simpa using add_pow_char (1 : K) α p
  rw [h1αn, hαn, h1p]

private lemma r4_eval_odd (p : ℕ) [Fact p.Prime] (hp3 : 3 < p)
    (n : ℕ) (hn : n % (p ^ 2 - 1) = p)
    (α : GaloisField p 2) (hα4 : α ^ 4 = 2) :
    (1 + α) ^ n = 1 + α ^ n := by
  let K := GaloisField p 2
  have hp2ne0 : (2 : K) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff K p 2).mp h
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have hα0 : α ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num : 4 ≠ 0)] at hα4
    exact hp2ne0 hα4.symm
  have h1α0 : 1 + α ≠ 0 := by
    intro h
    have hneg : α = -1 := by linear_combination h
    have h2val : (2 : K) = 1 := by rw [← hα4, hneg]; ring
    have h1 : (1 : K) = 0 := by linear_combination h2val
    exact one_ne_zero h1
  exact eval_odd_of_ne_zero p hp3 n hn α hα0 h1α0

end ShuniaA4Aux

namespace ShuniaA4Aux
open Polynomial

private lemma r4_poly_dvd_iff_even (p : ℕ) [Fact p.Prime] (hp3 : 3 < p)
    (hp4 : p % 4 = 3) (n : ℕ)
    (hn : n % (p ^ 2 - 1) = p + (p ^ 2 - 1) / 2) :
    ((X ^ 4 - C 2 : (ZMod p)[X]) ∣ ((1 + X) ^ n - (1 + X ^ n)) ↔
      p % 8 = 7 ∧
      ∀ b : ZMod p, b ^ 2 = 2 → ¬ IsSquare b → 1 - b ≠ 0 ∧ IsSquare (1 - b)) := by
  classical
  let K := GaloisField p 2
  let φ : ZMod p →+* K := algebraMap (ZMod p) K
  let Fp : (ZMod p)[X] := X ^ 4 - C 2
  let Gp : (ZMod p)[X] := (1 + X) ^ n - (1 + X ^ n)
  change (Fp ∣ Gp ↔ p % 8 = 7 ∧
    ∀ b : ZMod p, b ^ 2 = 2 → ¬ IsSquare b → 1 - b ≠ 0 ∧ IsSquare (1 - b))
  have hpodd : Odd p := by
    have hpPrime : p.Prime := Fact.out
    exact hpPrime.odd_of_ne_two (by omega)
  have evalG : ∀ x : K, (Polynomial.map φ Gp).eval x =
      (1 + x) ^ n - (1 + x ^ n) := by
    intro x
    dsimp [Gp]
    exact eval_map_G p n x
  constructor
  · intro hdvd
    have hmapdvd : (X ^ 4 - C 2 : K[X]) ∣ Polynomial.map φ Gp := by
      have h := Polynomial.map_dvd φ hdvd
      dsimp [Fp] at h
      have hF : Polynomial.map φ (X ^ 4 - C 2 : (ZMod p)[X]) =
          (X ^ 4 - C 2 : K[X]) := by
        dsimp [φ]
        simp [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_C, map_ofNat]
      rwa [hF] at h
    have eval_zero_of_root : ∀ x : K, x ^ 4 = 2 →
        (Polynomial.map φ Gp).eval x = 0 := by
      intro x hx4
      rcases hmapdvd with ⟨q, hq⟩
      rw [hq]
      simp [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, hx4]
    have root_eq : ∀ x : K, x ^ 4 = 2 →
        (Polynomial.map φ Gp).eval x = 0 → (1 + x) ^ n = 1 + x ^ n := by
      intro x hx4 h0
      rw [evalG x] at h0
      exact sub_eq_zero.mp h0
    obtain ⟨S, hcardS, hprodS, hrootsS⟩ := exists_quartic_root_finset p hp3 hp4
    have hSpos : 0 < S.card := by omega
    obtain ⟨x0, hx0⟩ := Finset.card_pos.mp hSpos
    have hx04 : x0 ^ 4 = 2 := hrootsS x0 hx0
    have hEq0 : (1 + x0) ^ n = 1 + x0 ^ n :=
      root_eq x0 hx04 (eval_zero_of_root x0 hx04)
    have hsqs0 := (r4_eval_even_iff p hp3 n hn x0 hx04).mp hEq0
    have hx0ne : x0 ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by norm_num : 4 ≠ 0)] at hx04
      have h2ne0 : (2 : K) ≠ 0 := by
        intro h2
        have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff K p 2).mp h2
        have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
        omega
      exact h2ne0 hx04.symm
    have hx0half : x0 ^ ((p ^ 2 - 1) / 2) = 1 :=
      (galois2_isSquare_iff p hp3 x0 hx0ne).mp hsqs0.1
    have h2D8 : (2 : K) ^ ((p ^ 2 - 1) / 8) = 1 := by
      have hcalc : x0 ^ ((p ^ 2 - 1) / 2) = (2 : K) ^ ((p ^ 2 - 1) / 8) := by
        rw [D_half_eq_four_mul_div8 hp4, pow_mul, hx04]
      rw [← hcalc]
      exact hx0half
    have hp8 : p % 8 = 7 := (two_pow_D8_eq_one_iff_mod8 p hp3 hp4).mp h2D8
    refine ⟨hp8, ?_⟩
    intro b hb2 hbn
    obtain ⟨α, hα2, hαpneg, h1α0⟩ :=
      nonsquare_root_of_two_frobenius p hp3 b hb2 hbn
    have hα4 : α ^ 4 = 2 := by
      calc α ^ 4 = (α ^ 2) ^ 2 := by ring
        _ = (φ b) ^ 2 := by rw [hα2]
        _ = φ (b ^ 2) := by rw [← map_pow]
        _ = φ 2 := by rw [hb2]
        _ = 2 := by rw [map_ofNat]
    have hEqα : (1 + α) ^ n = 1 + α ^ n :=
      root_eq α hα4 (eval_zero_of_root α hα4)
    have hsqsα := (r4_eval_even_iff p hp3 n hn α hα4).mp hEqα
    have h1α_half : (1 + α) ^ ((p ^ 2 - 1) / 2) = 1 :=
      (galois2_isSquare_iff p hp3 (1 + α) h1α0).mp hsqsα.2
    have h1α_p1 : (1 + α) ^ (p + 1) = φ (1 - b) := by
      rw [pow_succ, add_pow_char (1 : K) α p, one_pow, hαpneg]
      calc (1 + -α) * (1 + α) = 1 - α ^ 2 := by ring
        _ = 1 - φ b := by rw [hα2]
        _ = φ (1 - b) := by rw [map_sub, map_one]
    have hφpow : (φ (1 - b)) ^ ((p - 1) / 2) = 1 := by
      have hcalc : (1 + α) ^ ((p ^ 2 - 1) / 2) =
          (φ (1 - b)) ^ ((p - 1) / 2) := by
        calc (1 + α) ^ ((p ^ 2 - 1) / 2)
            = ((1 + α) ^ (p + 1)) ^ ((p - 1) / 2) := by
                rw [halfD_eq_mul_pred p hpodd, pow_mul]
          _ = (φ (1 - b)) ^ ((p - 1) / 2) := by rw [h1α_p1]
      rw [← hcalc]
      exact h1α_half
    have hφne : φ (1 - b) ≠ 0 := by
      rw [← h1α_p1]
      exact pow_ne_zero _ h1α0
    have h1bne : 1 - b ≠ 0 := by
      intro h0
      apply hφne
      rw [h0, map_zero]
    have h1bpow : (1 - b) ^ ((p - 1) / 2) = 1 := by
      apply φ.injective
      have hinner : φ ((1 - b) ^ ((p - 1) / 2)) = 1 := by
        rw [map_pow]
        exact hφpow
      rw [hinner, map_one]
    exact ⟨h1bne, (zmod_isSquare_iff_pow p hp3 (1 - b) h1bne).mpr h1bpow⟩
  · rintro ⟨hp8, hcond⟩
    obtain ⟨S, hcardS, hprodS, hrootsS⟩ := exists_quartic_root_finset p hp3 hp4
    have hevalS : ∀ x ∈ S, (Polynomial.map φ Gp).eval x = 0 := by
      intro x hx
      have hx4 := hrootsS x hx
      have hprops := quartic_root_square_props p hp3 hp4 hp8 hcond x hx4
      have hEq : (1 + x) ^ n = 1 + x ^ n :=
        (r4_eval_even_iff p hp3 n hn x hx4).mpr hprops
      rw [evalG x, hEq, sub_self]
    have hdvdK : (∏ x ∈ S, (X - C x)) ∣ Polynomial.map φ Gp :=
      prod_dvd_of_roots_K hevalS
    rw [hprodS] at hdvdK
    have hF : Polynomial.map φ (X ^ 4 - C 2 : (ZMod p)[X]) =
        (X ^ 4 - C 2 : K[X]) := by
      dsimp [φ]
      simp [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_C, map_ofNat]
    rw [← hF] at hdvdK
    exact (Polynomial.map_dvd_map' φ).mp hdvdK

private lemma r4_poly_dvd_odd (p : ℕ) [Fact p.Prime] (hp3 : 3 < p)
    (hp4 : p % 4 = 3) (n : ℕ)
    (hn : n % (p ^ 2 - 1) = p) :
    (X ^ 4 - C 2 : (ZMod p)[X]) ∣ ((1 + X) ^ n - (1 + X ^ n)) := by
  classical
  let K := GaloisField p 2
  let φ : ZMod p →+* K := algebraMap (ZMod p) K
  let Gp : (ZMod p)[X] := (1 + X) ^ n - (1 + X ^ n)
  obtain ⟨S, hcardS, hprodS, hrootsS⟩ := exists_quartic_root_finset p hp3 hp4
  have hevalS : ∀ x ∈ S, (Polynomial.map φ Gp).eval x = 0 := by
    intro x hx
    have hx4 := hrootsS x hx
    have hEq : (1 + x) ^ n = 1 + x ^ n := r4_eval_odd p hp3 n hn x hx4
    have h : (Polynomial.map φ Gp).eval x = (1 + x) ^ n - (1 + x ^ n) := by
      dsimp [Gp]
      exact eval_map_G p n x
    rw [h, hEq, sub_self]
  have hdvdK : (∏ x ∈ S, (X - C x)) ∣ Polynomial.map φ Gp :=
    prod_dvd_of_roots_K hevalS
  rw [hprodS] at hdvdK
  have hF : Polynomial.map φ (X ^ 4 - C 2 : (ZMod p)[X]) =
      (X ^ 4 - C 2 : K[X]) := by
    dsimp [φ]
    simp [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_C, map_ofNat]
  rw [← hF] at hdvdK
  exact (Polynomial.map_dvd_map' φ).mp hdvdK

end ShuniaA4Aux

namespace ShuniaGlobalAux
open Polynomial

private lemma zmod_eq_zero_of_forall_cast_eq_zero {n : ℕ} (hn0 : n ≠ 0) (hnsq : Squarefree n)
    (a : ZMod n)
    (h : ∀ (p : ℕ) (hp : p ∈ n.primeFactors),
      ZMod.castHom ((Nat.mem_primeFactors.mp hp).2.1) (ZMod p) a = 0) : a = 0 := by
  haveI : NeZero n := ⟨hn0⟩
  by_cases ha : a.val = 0
  · have hcast := ZMod.natCast_zmod_val a
    rw [ha, Nat.cast_zero] at hcast
    exact hcast.symm
  · have hdvd : ∀ p ∈ n.primeFactors, p ∣ a.val := by
      intro p hp
      have hcast := h p hp
      rw [ZMod.castHom_apply] at hcast
      have hval : (a.val : ZMod p) = 0 := by
        rw [ZMod.natCast_val]
        exact hcast
      exact (ZMod.natCast_eq_zero_iff a.val p).mp hval
    have hsub : n.primeFactors ⊆ a.val.primeFactors := by
      intro p hp
      exact Nat.mem_primeFactors.mpr
        ⟨(Nat.mem_primeFactors.mp hp).1, hdvd p hp, ha⟩
    have hprod := (Nat.prod_primeFactors_dvd_iff ha).mpr hsub
    rw [Nat.prod_primeFactors_of_squarefree hnsq] at hprod
    have hzero : a.val = 0 := Nat.eq_zero_of_dvd_of_lt hprod (ZMod.val_lt a)
    exact absurd hzero ha

private lemma two_pow_sub_one_eq_one_zmod {n : ℕ} (hn0 : n ≠ 0) (hnsq : Squarefree n)
    (hnodd : Odd n)
    (hwill : ∀ p ∈ n.primeFactors, (p - 1) ∣ (n - 1) ∧ (p + 1) ∣ (n + 1)) :
    (2 : ZMod n) ^ (n - 1) = 1 := by
  have hzero := zmod_eq_zero_of_forall_cast_eq_zero hn0 hnsq
    ((2 : ZMod n) ^ (n - 1) - 1)
  have hcastzero : ∀ (p : ℕ) (hp : p ∈ n.primeFactors),
      ZMod.castHom ((Nat.mem_primeFactors.mp hp).2.1) (ZMod p)
        ((2 : ZMod n) ^ (n - 1) - 1) = 0 := by
    intro p hp
    have hpPrime : p.Prime := (Nat.mem_primeFactors.mp hp).1
    have hpdvd : p ∣ n := (Nat.mem_primeFactors.mp hp).2.1
    have hpne2 : p ≠ 2 := by
      intro hpeq
      rw [hpeq] at hpdvd
      exact (Odd.not_two_dvd_nat hnodd) hpdvd
    have hp2z : (2 : ZMod p) ≠ 0 := by
      intro h
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
      have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
      have hp2 := hpPrime.two_le
      exact hpne2 (by omega)
    haveI : Fact p.Prime := ⟨hpPrime⟩
    have hfermat : (2 : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hp2z
    rcases (hwill p hp).1 with ⟨q, hq⟩
    have hpow : (2 : ZMod p) ^ (n - 1) = 1 := by
      rw [hq, pow_mul, hfermat, one_pow]
    let χ : ZMod n →+* ZMod p := ZMod.castHom hpdvd (ZMod p)
    change χ ((2 : ZMod n) ^ (n - 1) - 1) = 0
    rw [map_sub, map_pow, map_one]
    have hcast2 : χ (2 : ZMod n) = (2 : ZMod p) := by
      change χ ((2 : ℕ) : ZMod n) = ((2 : ℕ) : ZMod p)
      rw [map_natCast]
    rw [hcast2, hpow, sub_self]
  have hres := hzero hcastzero
  exact sub_eq_zero.mp hres

private lemma mod_of_mod12 {n r m : ℕ} (h : n % 12 = r) (hm : m ∣ 12) : n % m = r % m := by
  have hrlt : r < 12 := by rw [← h]; exact Nat.mod_lt n (by norm_num)
  have hmod : n ≡ r [MOD 12] := by rw [Nat.ModEq, h, Nat.mod_eq_of_lt hrlt]
  exact hmod.of_dvd hm

private lemma mod12_eq_of_mod4_mod3 {a b : ℕ} (h4 : a % 4 = b % 4) (h3 : a % 3 = b % 3) :
    a % 12 = b % 12 := by
  have hm4 : a ≡ b [MOD 4] := h4
  have hm3 : a ≡ b [MOD 3] := h3
  have h12 : a ≡ b [MOD 4 * 3] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by norm_num : Nat.Coprime 4 3)).mp ⟨hm4, hm3⟩
  rw [Nat.ModEq] at h12
  simpa using h12

private lemma mod4_eq_of_mem {n p : ℕ} (hnodd : Odd n)
    (hwill : ∀ p ∈ n.primeFactors, (p - 1) ∣ (n - 1) ∧ (p + 1) ∣ (n + 1))
    (hp : p ∈ n.primeFactors) : p % 4 = n % 4 := by
  have hp_props := Nat.mem_primeFactors.mp hp
  have hpprime : p.Prime := hp_props.1
  have hpdvd : p ∣ n := hp_props.2.1
  have hpodd : Odd p := Odd.of_dvd_nat hnodd hpdvd
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by
    have hlt4 : p % 4 < 4 := Nat.mod_lt p (by norm_num)
    have hodd2 : p % 2 = 1 := by
      obtain ⟨m, hm⟩ := hpodd
      omega
    omega
  rcases hp4 with hp4 | hp4
  · have h4p : 4 ∣ p - 1 := LastFactorA4.four_dvd_pred_of_mod4_eq_one hp4
    have h4n : 4 ∣ n - 1 := dvd_trans h4p (hwill p hp).1
    rw [LastFactorA4.mod4_eq_one_of_four_dvd_pred (by omega : 0 < n) h4n, hp4]
  · have h4p : 4 ∣ p + 1 := LastFactorA4.four_dvd_succ_of_mod4_eq_three hp4
    have h4n : 4 ∣ n + 1 := dvd_trans h4p (hwill p hp).2
    rw [LastFactorA4.mod4_eq_three_of_four_dvd_succ h4n, hp4]

private lemma mod3_eq_of_mem {n p : ℕ} (hnodd : Odd n) (h3n : n % 3 ≠ 0)
    (hwill : ∀ p ∈ n.primeFactors, (p - 1) ∣ (n - 1) ∧ (p + 1) ∣ (n + 1))
    (hp : p ∈ n.primeFactors) : p % 3 = n % 3 := by
  have hp_props := Nat.mem_primeFactors.mp hp
  have hpprime : p.Prime := hp_props.1
  have hpdvd : p ∣ n := hp_props.2.1
  have hpne3 : p ≠ 3 := by
    intro hpeq
    apply h3n
    rw [← Nat.mod_eq_zero_of_dvd (hpeq ▸ hpdvd)]
  have hp3lt : p % 3 < 3 := Nat.mod_lt p (by norm_num)
  have hp3ne0 : p % 3 ≠ 0 := by
    intro h0
    have h3dvd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
    have hcases := (Nat.dvd_prime hpprime).mp h3dvd
    rcases hcases with h31 | h3p
    · omega
    · exact hpne3 h3p.symm
  have hnpos : 0 < n := by
    obtain ⟨m, hm⟩ := hnodd; omega
  have hp3cases : p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases hp3cases with hp31 | hp32
  · have h3p : 3 ∣ p - 1 := by
      rw [Nat.dvd_iff_mod_eq_zero]
      have hsub : (p - 1) % 3 = 0 := by
        have hp_eq : p = 3 * (p / 3) + 1 := by
          have h := Nat.mod_add_div p 3; rw [hp31] at h; omega
        rw [hp_eq]; omega
      exact hsub
    have h3n' : 3 ∣ n - 1 := dvd_trans h3p (hwill p hp).1
    have hn3 : n % 3 = 1 := ShuniaA4Aux.mod_eq_one_of_dvd_pred (by norm_num) hnpos h3n'
    rw [hp31, hn3]
  · have h3p : 3 ∣ p + 1 := by
      rw [Nat.dvd_iff_mod_eq_zero]
      rw [Nat.add_mod, hp32]
    have h3n' : 3 ∣ n + 1 := dvd_trans h3p (hwill p hp).2
    have hn3 : n % 3 = 2 := by
      have h := ShuniaA4Aux.mod_eq_sub_one_of_dvd_succ (m := 3) (a := n) (by norm_num) h3n'
      norm_num at h
      exact h
    rw [hp32, hn3]

private lemma mod12_eq_of_mem {n p : ℕ} (hnodd : Odd n) (h3n : n % 3 ≠ 0)
    (hwill : ∀ p ∈ n.primeFactors, (p - 1) ∣ (n - 1) ∧ (p + 1) ∣ (n + 1))
    (hp : p ∈ n.primeFactors) : p % 12 = n % 12 :=
  mod12_eq_of_mod4_mod3 (mod4_eq_of_mem hnodd hwill hp) (mod3_eq_of_mem hnodd h3n hwill hp)

end ShuniaGlobalAux

namespace ShuniaGlobalAux
open Polynomial

private lemma map_F_zmod (n r p : ℕ) (h : p ∣ n) :
    Polynomial.map (ZMod.castHom h (ZMod p))
      (X ^ r - C 2 : (ZMod n)[X]) = (X ^ r - C 2 : (ZMod p)[X]) := by
  have h2 : ZMod.castHom h (ZMod p) (2 : ZMod n) = (2 : ZMod p) := by
    change ZMod.castHom h (ZMod p) ((2 : ℕ) : ZMod n) = ((2 : ℕ) : ZMod p)
    rw [map_natCast]
  simp [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_C, h2]

private lemma map_G_zmod (n p : ℕ) (h : p ∣ n) :
    Polynomial.map (ZMod.castHom h (ZMod p))
      (((1 + X) ^ n - (1 + X ^ n)) : (ZMod n)[X]) =
      ((1 + X) ^ n - (1 + X ^ n) : (ZMod p)[X]) := by
  simp [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_add,
    Polynomial.map_one, Polynomial.map_X]

private lemma poly_dvd_iff_forall_prime {n r : ℕ} (hn0 : n ≠ 0) (hnsq : Squarefree n)
    (hr : r ≠ 0) (f : (ZMod n)[X]) :
    ((X ^ r - C 2 : (ZMod n)[X]) ∣ f) ↔
      ∀ (p : ℕ) (hp : p ∈ n.primeFactors),
        (X ^ r - C 2 : (ZMod p)[X]) ∣
          Polynomial.map (ZMod.castHom ((Nat.mem_primeFactors.mp hp).2.1) (ZMod p)) f := by
  let d : (ZMod n)[X] := X ^ r - C 2
  have hdmonic : d.Monic := by
    dsimp [d]
    exact monic_X_pow_sub_C 2 hr
  constructor
  · intro hdvd p hp
    let χ : ZMod n →+* ZMod p :=
      ZMod.castHom ((Nat.mem_primeFactors.mp hp).2.1) (ZMod p)
    have h := Polynomial.map_dvd χ hdvd
    have hmapd : Polynomial.map χ d = (X ^ r - C 2 : (ZMod p)[X]) := by
      dsimp [d]
      exact map_F_zmod n r p ((Nat.mem_primeFactors.mp hp).2.1)
    rwa [hmapd] at h
  · intro hforall
    let rem : (ZMod n)[X] := f %ₘ d
    have hrem_coeff : ∀ k : ℕ, rem.coeff k = 0 := by
      intro k
      apply zmod_eq_zero_of_forall_cast_eq_zero hn0 hnsq (rem.coeff k)
      intro p hp
      let χ : ZMod n →+* ZMod p :=
        ZMod.castHom ((Nat.mem_primeFactors.mp hp).2.1) (ZMod p)
      have hmapd : Polynomial.map χ d = (X ^ r - C 2 : (ZMod p)[X]) := by
        dsimp [d]
        exact map_F_zmod n r p ((Nat.mem_primeFactors.mp hp).2.1)
      have hrem0 : Polynomial.map χ rem = 0 := by
        dsimp [rem]
        rw [Polynomial.map_modByMonic χ hdmonic]
        have hmod : (Polynomial.map χ f) %ₘ (Polynomial.map χ d) = 0 := by
          rw [hmapd]
          exact (Polynomial.modByMonic_eq_zero_iff_dvd
            (monic_X_pow_sub_C 2 hr)).mpr (hforall p hp)
        rw [hmod]
      have hcoeff := congr_arg (fun P : (ZMod p)[X] => P.coeff k) hrem0
      simpa [χ] using hcoeff
    have hrem0 : rem = 0 := by
      apply Polynomial.ext
      intro k
      simpa using hrem_coeff k
    have hdvd := (Polynomial.modByMonic_eq_zero_iff_dvd hdmonic).mp hrem0
    exact hdvd

private lemma mod_eq_left_of_dvd_sub {n p D : ℕ} (hpD : p < D) (hple : p ≤ n)
    (h : D ∣ n - p) : n % D = p := by
  rcases h with ⟨q, hq⟩
  have hn : n = p + D * q := by omega
  rw [hn, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hpD]

private lemma mod_eq_right_of_half_dvd {n p D : ℕ} (hple : p ≤ n)
    (hDhalf : 2 * (D / 2) = D) (hnotD : ¬ D ∣ n - p)
    (hD2 : D / 2 ∣ n - p) (hlt : p + D / 2 < D) :
    n % D = p + D / 2 := by
  rcases hD2 with ⟨m, hm⟩
  have hodd_m : Odd m := by
    by_contra hnotodd
    have heven : Even m := Nat.not_odd_iff_even.mp hnotodd
    rcases (even_iff_exists_two_mul.mp heven) with ⟨q, hq⟩
    apply hnotD
    refine ⟨q, ?_⟩
    have hDhalf' : (D / 2) * 2 = D := by rw [mul_comm]; exact hDhalf
    calc n - p = (D / 2) * m := hm
      _ = (D / 2) * (2 * q) := by rw [hq]
      _ = ((D / 2) * 2) * q := by rw [mul_assoc]
      _ = D * q := by rw [hDhalf']
  rcases hodd_m with ⟨q, hq⟩
  have hDhalf' : (D / 2) * 2 = D := by rw [mul_comm]; exact hDhalf
  have hm2 : (D / 2) * m = D * q + D / 2 := by
    rw [hq]
    calc (D / 2) * (2 * q + 1) = ((D / 2) * 2) * q + D / 2 := by ring
      _ = D * q + D / 2 := by rw [hDhalf']
  rw [hm2] at hm
  have hn : n = (p + D / 2) + D * q := by omega
  rw [hn, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

private lemma half_D_dvd_sub_of_williams {n p : ℕ} (hnodd : Odd n)
    (hwill : ∀ p ∈ n.primeFactors, (p - 1) ∣ (n - 1) ∧ (p + 1) ∣ (n + 1))
    (hp : p ∈ n.primeFactors) : (p ^ 2 - 1) / 2 ∣ n - p := by
  have hp_props := Nat.mem_primeFactors.mp hp
  have hpprime : p.Prime := hp_props.1
  have hpdvd : p ∣ n := hp_props.2.1
  have hpodd : Odd p := Odd.of_dvd_nat hnodd hpdvd
  have hpne2 : p ≠ 2 := by
    intro hpeq
    rw [hpeq] at hpdvd
    exact (Odd.not_two_dvd_nat hnodd) hpdvd
  have hp2le : 2 ≤ p := hpprime.two_le
  have hp3le : 3 ≤ p := by omega
  have hn_ne0 : n ≠ 0 := by
    obtain ⟨k, hk⟩ := hnodd; omega
  have hp_le_n : p ≤ n := Nat.le_of_dvd (by omega) hpdvd
  have hp1dvd : p - 1 ∣ n - p := by
    have h1 := (hwill p hp).1
    have hsub := Nat.dvd_sub h1 (dvd_refl (p - 1))
    have harg : (n - 1) - (p - 1) = n - p := by omega
    rwa [harg] at hsub
  have hp2dvd : p + 1 ∣ n - p := by
    have h2 := (hwill p hp).2
    have hsub := Nat.dvd_sub h2 (dvd_refl (p + 1))
    have harg : (n + 1) - (p + 1) = n - p := by omega
    rwa [harg] at hsub
  obtain ⟨m, hm⟩ := hpodd
  have hpm1 : p - 1 = 2 * m := by omega
  have hpp1 : p + 1 = 2 * (m + 1) := by omega
  have hneven : 2 ∣ n - p := by
    obtain ⟨k, hk⟩ := hnodd
    refine ⟨k - m, ?_⟩
    omega
  rcases hneven with ⟨c, hc⟩
  have ha : m ∣ c := by
    have h : 2 * m ∣ 2 * c := by
      rwa [hpm1, hc] at hp1dvd
    exact (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 2)).mp h
  have hb : m + 1 ∣ c := by
    have h : 2 * (m + 1) ∣ 2 * c := by
      rwa [hpp1, hc] at hp2dvd
    exact (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 2)).mp h
  have hcop : Nat.Coprime m (m + 1) := by
    have h := (Nat.coprime_self_add_right (m := m) (n := 1)).mpr (Nat.coprime_one_right m)
    simpa using h
  have hab : m * (m + 1) ∣ c := hcop.mul_dvd_of_dvd_of_dvd ha hb
  have hpD : p ^ 2 - 1 = 2 * (2 * (m * (m + 1))) := by
    rw [ShuniaA4Aux.sq_sub_one_eq_mul (by omega : 1 ≤ p), hpm1, hpp1]
    ring
  have hDhalf : (p ^ 2 - 1) / 2 = 2 * (m * (m + 1)) := by
    rw [hpD, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
  rw [hDhalf, hc]
  exact Nat.mul_dvd_mul_left 2 hab

private lemma dvd_pred_of_mod_eq_one {m a : ℕ} (hm : 1 < m) (h : a % m = 1) : m ∣ a - 1 := by
  have hapos : 0 < a := by
    rcases Nat.eq_zero_or_pos a with ha0 | hpos
    · rw [ha0, Nat.zero_mod] at h
      omega
    · exact hpos
  have hmod : (1 : ℕ) ≡ a [MOD m] := by
    rw [Nat.ModEq, h]
    exact Nat.mod_eq_of_lt hm
  exact (Nat.modEq_iff_dvd' (by omega : 1 ≤ a)).mp hmod

private lemma dvd_succ_of_mod_eq_sub_one {m a : ℕ} (hm : 1 < m) (h : a % m = m - 1) : m ∣ a + 1 := by
  have hpos : 0 < m := by omega
  have hsum : (a + 1) % m = 0 := by
    rw [Nat.add_mod, h, Nat.mod_eq_of_lt hm]
    have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel (by omega)
    rw [hm1, Nat.mod_self]
  exact Nat.dvd_of_mod_eq_zero hsum

private lemma two_mul_half_sq_sub_one {p : ℕ} (hpodd : Odd p) :
    2 * ((p ^ 2 - 1) / 2) = p ^ 2 - 1 := by
  have hp2odd : Odd (p ^ 2) := by
    obtain ⟨m, hm⟩ := hpodd
    exact ⟨2 * m * m + 2 * m, by rw [hm]; ring⟩
  obtain ⟨m, hm⟩ := hp2odd
  have h2dvd : 2 ∣ p ^ 2 - 1 := ⟨m, by omega⟩
  rw [mul_comm]
  exact Nat.div_mul_cancel h2dvd

private lemma add_half_lt_sq_sub_one {p : ℕ} (hpodd : Odd p) (hp3 : 3 ≤ p) :
    p + (p ^ 2 - 1) / 2 < p ^ 2 - 1 := by
  have h2half : 2 * ((p ^ 2 - 1) / 2) = p ^ 2 - 1 := two_mul_half_sq_sub_one hpodd
  have h2p : 2 * p < p ^ 2 - 1 := by
    by_cases h1 : p = 3
    · subst p; norm_num
    · have hp4 : 4 ≤ p := by omega
      have h1int : ((2 * p : ℕ) : ℤ) < ((p ^ 2 - 1 : ℕ) : ℤ) := by
        have hp2ge : 1 ≤ p ^ 2 := by nlinarith
        rw [Nat.cast_sub hp2ge, Nat.cast_mul, Nat.cast_pow]
        norm_num
        have hp4z : (4 : ℤ) ≤ p := by exact_mod_cast hp4
        nlinarith
      exact_mod_cast h1int
  omega

private lemma mod_D_of_parity {n p : ℕ} (hnodd : Odd n)
    (hwill : ∀ p ∈ n.primeFactors, (p - 1) ∣ (n - 1) ∧ (p + 1) ∣ (n + 1))
    (hp : p ∈ n.primeFactors) (k : ℤ)
    (hkiff : ((p ^ 2 - 1) ∣ (n - p) ↔ Odd k)) :
    (Odd k → n % (p ^ 2 - 1) = p) ∧
    (Even k → n % (p ^ 2 - 1) = p + (p ^ 2 - 1) / 2) := by
  have hp_props := Nat.mem_primeFactors.mp hp
  have hpprime : p.Prime := hp_props.1
  have hpdvd : p ∣ n := hp_props.2.1
  have hpodd : Odd p := Odd.of_dvd_nat hnodd hpdvd
  have hpne2 : p ≠ 2 := by
    intro hpeq
    rw [hpeq] at hpdvd
    exact (Odd.not_two_dvd_nat hnodd) hpdvd
  have hp3 : 3 ≤ p := by
    have h := hpprime.two_le
    omega
  have hple : p ≤ n := Nat.le_of_dvd (by obtain ⟨m, hm⟩ := hnodd; omega) hpdvd
  have hlt : p + (p ^ 2 - 1) / 2 < p ^ 2 - 1 :=
    add_half_lt_sq_sub_one hpodd hp3
  have hDhalf : 2 * ((p ^ 2 - 1) / 2) = p ^ 2 - 1 :=
    two_mul_half_sq_sub_one hpodd
  have hDhalf_dvd : (p ^ 2 - 1) / 2 ∣ n - p :=
    half_D_dvd_sub_of_williams hnodd hwill hp
  constructor
  · intro hodd
    have hd := hkiff.mpr hodd
    have hpDlt : p < p ^ 2 - 1 := by omega
    exact mod_eq_left_of_dvd_sub hpDlt hple hd
  · intro heven
    have hnotodd : ¬ Odd k := fun hodd => (Int.not_even_iff_odd.mpr hodd) heven
    have hnotd : ¬ (p ^ 2 - 1) ∣ (n - p) := fun hd => hnotodd (hkiff.mp hd)
    exact mod_eq_right_of_half_dvd hple hDhalf hnotd hDhalf_dvd hlt

private lemma mod_of_mod_dvd {n r M m : ℕ} (h : n % M = r) (hM : 0 < M) (hm : m ∣ M) :
    n % m = r % m := by
  have hrlt : r < M := by rw [← h]; exact Nat.mod_lt n hM
  have hmod : n ≡ r [MOD M] := by
    rw [Nat.ModEq, h, Nat.mod_eq_of_lt hrlt]
  exact hmod.of_dvd hm

private lemma padicValInt_two_four_mul {m : ℤ} (hm : m ≠ 0) :
    padicValInt 2 (4 * m) = 2 + padicValInt 2 m := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h4 : (4 : ℤ) = 2 * 2 := by norm_num
  have h2 : (2 : ℤ) ≠ 0 := by norm_num
  rw [h4, mul_assoc, padicValInt.mul h2 (mul_ne_zero h2 hm),
    padicValInt.mul h2 hm]
  have hself : padicValInt 2 (2 : ℤ) = 1 := by
    have h := padicValInt.self (p := 2) (by norm_num : 1 < 2)
    simpa using h
  rw [hself]
  omega

private lemma padicValInt_two_n_sub_s_of_mod24 (n : ℕ) (hnodd : Odd n) (s : ℤ)
    (hs_def : s = (if n % 4 = 1 then (1 : ℤ) else -1))
    (h24 : n % 24 = 5 ∨ n % 24 = 11 ∨ n % 24 = 19) :
    padicValInt 2 ((n : ℤ) - s) = 2 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hzero_odd : ∀ m : ℤ, Odd m → padicValInt 2 m = 0 := by
    intro m hm
    have hmne : m ≠ 0 := by
      intro hm0
      rcases hm with ⟨t, ht⟩
      omega
    exact (LastFactorA4.padicValInt_two_eq_zero_iff_odd hmne).mpr hm
  rcases h24 with h5 | h11 | h19
  · have hn4 : n % 4 = 1 := by
      have h := mod_of_mod_dvd h5 (by norm_num : 0 < 24) (by norm_num : 4 ∣ 24)
      norm_num at h
      exact h
    have hs1 : s = 1 := by rw [hs_def]; simp [hn4]
    let q : ℕ := n / 24
    have hn_eq : n = 24 * q + 5 := by
      have h := Nat.mod_add_div n 24
      rw [h5] at h
      dsimp [q]
      omega
    have hnZ : (n : ℤ) = 24 * (q : ℤ) + 5 := by exact_mod_cast hn_eq
    let m : ℤ := 6 * (q : ℤ) + 1
    have hm_odd : Odd m := ⟨3 * (q : ℤ), by dsimp [m]; ring⟩
    have hm_ne : m ≠ 0 := by
      intro hm0; rcases hm_odd with ⟨t, ht⟩; omega
    have hdiff : (n : ℤ) - s = 4 * m := by
      rw [hs1]; dsimp [m]; linarith
    rw [hdiff, padicValInt_two_four_mul hm_ne, hzero_odd m hm_odd]
  · have hn4 : n % 4 = 3 := by
      have h := mod_of_mod_dvd h11 (by norm_num : 0 < 24) (by norm_num : 4 ∣ 24)
      norm_num at h
      exact h
    have hs1 : s = -1 := by
      rw [hs_def]
      have hne : n % 4 ≠ 1 := by omega
      simp [hne]
    let q : ℕ := n / 24
    have hn_eq : n = 24 * q + 11 := by
      have h := Nat.mod_add_div n 24
      rw [h11] at h
      dsimp [q]
      omega
    have hnZ : (n : ℤ) = 24 * (q : ℤ) + 11 := by exact_mod_cast hn_eq
    let m : ℤ := 6 * (q : ℤ) + 3
    have hm_odd : Odd m := ⟨3 * (q : ℤ) + 1, by dsimp [m]; ring⟩
    have hm_ne : m ≠ 0 := by
      intro hm0; rcases hm_odd with ⟨t, ht⟩; omega
    have hdiff : (n : ℤ) - s = 4 * m := by
      rw [hs1]; dsimp [m]; linarith
    rw [hdiff, padicValInt_two_four_mul hm_ne, hzero_odd m hm_odd]
  · have hn4 : n % 4 = 3 := by
      have h := mod_of_mod_dvd h19 (by norm_num : 0 < 24) (by norm_num : 4 ∣ 24)
      norm_num at h
      exact h
    have hs1 : s = -1 := by
      rw [hs_def]
      have hne : n % 4 ≠ 1 := by omega
      simp [hne]
    let q : ℕ := n / 24
    have hn_eq : n = 24 * q + 19 := by
      have h := Nat.mod_add_div n 24
      rw [h19] at h
      dsimp [q]
      omega
    have hnZ : (n : ℤ) = 24 * (q : ℤ) + 19 := by exact_mod_cast hn_eq
    let m : ℤ := 6 * (q : ℤ) + 5
    have hm_odd : Odd m := ⟨3 * (q : ℤ) + 2, by dsimp [m]; ring⟩
    have hm_ne : m ≠ 0 := by
      intro hm0; rcases hm_odd with ⟨t, ht⟩; omega
    have hdiff : (n : ℤ) - s = 4 * m := by
      rw [hs1]; dsimp [m]; linarith
    rw [hdiff, padicValInt_two_four_mul hm_ne, hzero_odd m hm_odd]

end ShuniaGlobalAux

open ShuniaWilliams Polynomial in
theorem _root_.P2MRelease.sol_ShuniaWilliams_last_factor_of_two (n : ℕ) (hn : IsWilliamsNumber n) :
    let s : ℤ := if n % 4 = 1 then 1 else -1
    (∀ p ∈ n.primeFactors,
      ((p ^ 2 - 1) ∣ (n - p) ↔ Odd (((n : ℤ) - s) / ((p : ℤ) - s))) ∧
      (Odd (((n : ℤ) - s) / ((p : ℤ) - s)) ↔
        padicValInt 2 ((p : ℤ) - s) = padicValInt 2 ((n : ℤ) - s))) ∧
    (n % 12 = 5 ∨ n % 12 = 7 ∨ n % 12 = 11 →
      Odd n.primeFactors.card ∧
      ∀ r : ℕ, IsLeastNonDivisor r (n * (n - 1)) →
        ((2 ^ (n - 1) ≡ 1 [MOD n] ∧
            ((X : (ZMod n)[X]) ^ r - C 2) ∣ (1 + X) ^ n - (1 + X ^ n)) ↔
          ∀ p ∈ n.primeFactors, Even (((n : ℤ) - s) / ((p : ℤ) - s)) →
            (n % 3 = 2 → ∀ a : ZMod p, a ^ 3 = 2 →
              1 - a + a ^ 2 ≠ 0 ∧ IsSquare (1 - a + a ^ 2)) ∧
            (n % 12 = 7 → p % 8 = 7 ∧ ∀ b : ZMod p, b ^ 2 = 2 → ¬ IsSquare b →
              1 - b ≠ 0 ∧ IsSquare (1 - b)))) ∧
    (n % 24 = 5 ∨ n % 24 = 11 ∨ n % 24 = 19 →
      ∀ r : ℕ, IsLeastNonDivisor r (n * (n - 1)) →
        2 ^ (n - 1) ≡ 1 [MOD n] ∧
          ((X : (ZMod n)[X]) ^ r - C 2) ∣ (1 + X) ^ n - (1 + X ^ n)) := by
  intro s
  have hs_def : s = (if n % 4 = 1 then (1 : ℤ) else -1) := rfl
  have hnodd : Odd n := hn.1
  have hnsq : Squarefree n := hn.2.1
  have hn1 : 1 < n := hn.2.2.1
  have hncomp : ¬ n.Prime := hn.2.2.2.1
  have hwill : ∀ p ∈ n.primeFactors, (p - 1) ∣ (n - 1) ∧ (p + 1) ∣ (n + 1) :=
    hn.2.2.2.2
  have hn_ne0 : n ≠ 0 := by omega
  have hpart1 : ∀ p ∈ n.primeFactors,
      (((p ^ 2 - 1) ∣ (n - p) ↔ Odd (((n : ℤ) - s) / ((p : ℤ) - s))) ∧
        (Odd (((n : ℤ) - s) / ((p : ℤ) - s)) ↔
          padicValInt 2 ((p : ℤ) - s) = padicValInt 2 ((n : ℤ) - s))) := by
    intro p hp
    have hp_props := Nat.mem_primeFactors.mp hp
    have hpprime : p.Prime := hp_props.1
    have hpdvd : p ∣ n := hp_props.2.1
    have hpodd : Odd p := Odd.of_dvd_nat hnodd hpdvd
    have hpne2 : p ≠ 2 := by
      rintro rfl
      exact (Odd.not_two_dvd_nat hnodd) hpdvd
    have hp3le : 3 ≤ p := by
      have h2 := hpprime.two_le
      omega
    have hplt : p < n := by
      have hple : p ≤ n := Nat.le_of_dvd (by omega) hpdvd
      refine lt_of_le_of_ne hple ?_
      intro hpeq
      apply hncomp
      rwa [← hpeq]
    have hple : p ≤ n := le_of_lt hplt
    have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by
      have hlt4 : p % 4 < 4 := Nat.mod_lt p (by norm_num)
      have hodd2 : p % 2 = 1 := by
        obtain ⟨m, hm⟩ := hpodd
        omega
      omega
    have hsp : p % 4 = n % 4 := by
      rcases hp4 with hp4 | hp4
      · have h4p : 4 ∣ p - 1 := LastFactorA4.four_dvd_pred_of_mod4_eq_one hp4
        have h4n : 4 ∣ n - 1 := dvd_trans h4p (hwill p hp).1
        rw [LastFactorA4.mod4_eq_one_of_four_dvd_pred (by omega : 0 < n) h4n, hp4]
      · have h4p : 4 ∣ p + 1 := LastFactorA4.four_dvd_succ_of_mod4_eq_three hp4
        have h4n : 4 ∣ n + 1 := dvd_trans h4p (hwill p hp).2
        rw [LastFactorA4.mod4_eq_three_of_four_dvd_succ h4n, hp4]
    have hs_cases : (s = 1 ∧ n % 4 = 1) ∨ (s = -1 ∧ n % 4 = 3) := by
      rw [hs_def]
      by_cases h : n % 4 = 1
      · left; exact ⟨by simp [h], h⟩
      · right
        have hn4 : n % 4 = 1 ∨ n % 4 = 3 := by
          obtain ⟨m, hm⟩ := hnodd
          omega
        have h3 : n % 4 = 3 := by rcases hn4 with h1 | h3; exact absurd h1 h; exact h3
        exact ⟨by simp [h], h3⟩
    -- integer quotient k = (n - s)/(p - s)
    have hps_dvd_ns : ((p : ℤ) - s) ∣ ((n : ℤ) - s) := by
      rcases hs_cases with ⟨hs1, _⟩ | ⟨hsm1, _⟩
      · rw [hs1]
        have hnat : (p - 1) ∣ (n - 1) := (hwill p hp).1
        have hcast := Int.natCast_dvd_natCast.mpr hnat
        rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_sub (by omega : 1 ≤ n)] at hcast
        exact hcast
      · rw [hsm1]
        have hnat : (p + 1) ∣ (n + 1) := (hwill p hp).2
        have hcast := Int.natCast_dvd_natCast.mpr hnat
        push_cast at hcast
        exact hcast
    have hp_s_pos : 0 < (p : ℤ) - s := by
      rcases hs_cases with ⟨hs1, _⟩ | ⟨hsm1, _⟩
      · rw [hs1]; omega
      · rw [hsm1]; omega
    have hn_s_pos : 0 < (n : ℤ) - s := by
      rcases hs_cases with ⟨hs1, _⟩ | ⟨hsm1, _⟩
      · rw [hs1]; omega
      · rw [hsm1]; omega
    have hps_ne0 : ((p : ℤ) - s) ≠ 0 := by omega
    set k : ℤ := ((n : ℤ) - s) / ((p : ℤ) - s) with hk_def
    have hk_eq : ((n : ℤ) - s) = ((p : ℤ) - s) * k := by
      rw [hk_def]
      exact (Int.mul_ediv_cancel' hps_dvd_ns).symm
    have hk_ne0 : k ≠ 0 := by
      intro hk0
      rw [hk0, mul_zero] at hk_eq
      omega
    have hps_mul : ((p : ℤ) - s) * ((p : ℤ) + s) = (p : ℤ) ^ 2 - 1 := by
      rcases hs_cases with ⟨hs1, _⟩ | ⟨hsm1, _⟩
      · rw [hs1]; ring
      · rw [hsm1]; ring
    have hnp_factor : (n : ℤ) - (p : ℤ) = ((p : ℤ) - s) * (k - 1) := by
      calc (n : ℤ) - (p : ℤ) = ((n : ℤ) - s) - ((p : ℤ) - s) := by ring
        _ = ((p : ℤ) - s) * k - ((p : ℤ) - s) := by rw [hk_eq]
        _ = ((p : ℤ) - s) * (k - 1) := by ring
    have hDcast : ((p ^ 2 - 1 : ℕ) : ℤ) = (p : ℤ) ^ 2 - 1 := by
      have hp2ge : 1 ≤ p ^ 2 := by nlinarith
      rw [Nat.cast_sub hp2ge]
      push_cast
      ring
    have hnat_iff : ((p ^ 2 - 1 : ℕ) ∣ (n - p)) ↔
        ((p : ℤ) ^ 2 - 1) ∣ ((n : ℤ) - (p : ℤ)) := by
      rw [← Int.natCast_dvd_natCast, hDcast, Nat.cast_sub hple]
    have hcancel : ((p : ℤ) ^ 2 - 1) ∣ ((n : ℤ) - (p : ℤ)) ↔
        ((p : ℤ) + s) ∣ (k - 1) := by
      rw [← hps_mul, hnp_factor, mul_dvd_mul_iff_left hps_ne0]
    -- t = (p + s)/2
    let t : ℤ := ((p : ℤ) + s) / 2
    have h2_dvd : (2 : ℤ) ∣ (p : ℤ) + s := by
      obtain ⟨m, hm⟩ := hpodd
      rcases hs_cases with ⟨hs1, _⟩ | ⟨hsm1, _⟩
      · rw [hs1, hm]; push_cast; exact ⟨(m : ℤ) + 1, by ring⟩
      · rw [hsm1, hm]; push_cast; exact ⟨(m : ℤ), by ring⟩
    have h2t : 2 * t = (p : ℤ) + s := by
      dsimp [t]
      exact Int.mul_ediv_cancel' h2_dvd
    have hp_plus_s_pos : 0 < (p : ℤ) + s := by
      rcases hs_cases with ⟨hs1, _⟩ | ⟨hsm1, _⟩
      · rw [hs1]; omega
      · rw [hsm1]; omega
    have ht_ne0 : t ≠ 0 := by
      intro ht0
      rw [ht0, mul_zero] at h2t
      omega
    have ht_odd : Odd t := by
      rw [LastFactorA4.int_odd_iff_two_dvd_sub_one]
      have h4_dvd : (4 : ℤ) ∣ (p : ℤ) + s - 2 := by
        rcases hs_cases with ⟨hs1, hnmod1⟩ | ⟨hsm1, hnmod3⟩
        · rw [hs1]
          have hpmod1 : p % 4 = 1 := by rw [hsp, hnmod1]
          rcases LastFactorA4.four_dvd_pred_of_mod4_eq_one hpmod1 with ⟨q, hq⟩
          refine ⟨(q : ℤ), ?_⟩
          have hqint : ((p - 1 : ℕ) : ℤ) = ((4 * q : ℕ) : ℤ) := by exact_mod_cast hq
          rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_mul] at hqint
          norm_num at hqint
          linarith
        · rw [hsm1]
          have hpmod3 : p % 4 = 3 := by rw [hsp, hnmod3]
          have h4nat : 4 ∣ p - 3 := by
            refine ⟨p / 4, ?_⟩
            have ha : p % 4 + 4 * (p / 4) = p := Nat.mod_add_div p 4
            rw [hpmod3] at ha
            omega
          rcases h4nat with ⟨q, hq⟩
          refine ⟨(q : ℤ), ?_⟩
          have hqint : ((p - 3 : ℕ) : ℤ) = ((4 * q : ℕ) : ℤ) := by exact_mod_cast hq
          rw [Nat.cast_sub (by omega : 3 ≤ p), Nat.cast_mul] at hqint
          norm_num at hqint
          linarith
      have h4eq : (4 : ℤ) ∣ 2 * (t - 1) := by
        have heq : 2 * (t - 1) = (p : ℤ) + s - 2 := by linarith [h2t]
        rwa [heq]
      rcases h4eq with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      linarith
    have h_t_dvd : t ∣ k - 1 := by
      rcases hs_cases with ⟨hs1, _⟩ | ⟨hsm1, _⟩
      · have hpn : ((p : ℤ) + 1) ∣ ((n : ℤ) + 1) := by
          have h := Int.natCast_dvd_natCast.mpr (hwill p hp).2
          push_cast at h
          exact h
        have h2 : ((p : ℤ) + 1) ∣ 2 * (k - 1) := by
          have hdvd : ((p : ℤ) + 1) ∣ ((p : ℤ) + 1) * k - ((n : ℤ) + 1) :=
            dvd_sub (dvd_mul_right _ _) hpn
          have heq : ((p : ℤ) + 1) * k - ((n : ℤ) + 1) = 2 * (k - 1) := by
            rw [hs1] at hk_eq
            nlinarith
          rwa [heq] at hdvd
        rw [hs1] at h2t
        rw [← h2t] at h2
        exact (mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)).mp h2
      · have hpn : ((p : ℤ) - 1) ∣ ((n : ℤ) - 1) := by
          have h := Int.natCast_dvd_natCast.mpr (hwill p hp).1
          rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_sub (by omega : 1 ≤ n)] at h
          exact h
        have h2 : ((p : ℤ) - 1) ∣ 2 * (k - 1) := by
          have hdvd : ((p : ℤ) - 1) ∣ ((n : ℤ) - 1) - ((p : ℤ) - 1) * k :=
            dvd_sub hpn (dvd_mul_right _ _)
          have heq : ((n : ℤ) - 1) - ((p : ℤ) - 1) * k = 2 * (k - 1) := by
            rw [hsm1] at hk_eq
            nlinarith
          rwa [heq] at hdvd
        rw [hsm1] at h2t
        have h2t' : 2 * t = (p : ℤ) - 1 := by linarith [h2t]
        rw [← h2t'] at h2
        exact (mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)).mp h2
    have h_odd_iff : ((p : ℤ) + s) ∣ (k - 1) ↔ Odd k := by
      have hcop : IsCoprime (2 : ℤ) t := Int.isCoprime_two_left.mpr ht_odd
      have hiff : ((p : ℤ) + s) ∣ (k - 1) ↔ (2 : ℤ) ∣ (k - 1) := by
        rw [← h2t]
        constructor
        · intro h
          exact dvd_trans ⟨t, by ring⟩ h
        · intro h2k
          exact hcop.mul_dvd h2k h_t_dvd
      exact hiff.trans (LastFactorA4.int_odd_iff_two_dvd_sub_one k).symm
    constructor
    · exact hnat_iff.trans (hcancel.trans h_odd_iff)
    · haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have hv2 : padicValInt 2 ((n : ℤ) - s) =
          padicValInt 2 ((p : ℤ) - s) + padicValInt 2 k := by
        rw [hk_eq, padicValInt.mul hps_ne0 hk_ne0]
      rw [hv2]
      constructor
      · intro hodd
        have hzero : padicValInt 2 k = 0 :=
          (LastFactorA4.padicValInt_two_eq_zero_iff_odd hk_ne0).mpr hodd
        omega
      · intro heq
        have hzero : padicValInt 2 k = 0 := by omega
        exact (LastFactorA4.padicValInt_two_eq_zero_iff_odd hk_ne0).mp hzero
  have hsecond :
      (n % 12 = 5 ∨ n % 12 = 7 ∨ n % 12 = 11 →
        Odd n.primeFactors.card ∧
        ∀ r : ℕ, IsLeastNonDivisor r (n * (n - 1)) →
          ((2 ^ (n - 1) ≡ 1 [MOD n] ∧
              ((X : (ZMod n)[X]) ^ r - C 2) ∣ (1 + X) ^ n - (1 + X ^ n)) ↔
            ∀ p ∈ n.primeFactors, Even (((n : ℤ) - s) / ((p : ℤ) - s)) →
              (n % 3 = 2 → ∀ a : ZMod p, a ^ 3 = 2 →
                1 - a + a ^ 2 ≠ 0 ∧ IsSquare (1 - a + a ^ 2)) ∧
              (n % 12 = 7 → p % 8 = 7 ∧ ∀ b : ZMod p, b ^ 2 = 2 → ¬ IsSquare b →
                1 - b ≠ 0 ∧ IsSquare (1 - b)))) := by
    intro h12
    have h3n_cases : n % 3 = 1 ∨ n % 3 = 2 := by
      rcases h12 with h5 | h7 | h11
      · right
        have h := ShuniaGlobalAux.mod_of_mod12 h5 (by norm_num : 3 ∣ 12)
        norm_num at h
        exact h
      · left
        have h := ShuniaGlobalAux.mod_of_mod12 h7 (by norm_num : 3 ∣ 12)
        norm_num at h
        exact h
      · right
        have h := ShuniaGlobalAux.mod_of_mod12 h11 (by norm_num : 3 ∣ 12)
        norm_num at h
        exact h
    have h3n_ne0 : n % 3 ≠ 0 := by
      rcases h3n_cases with h | h <;> omega
    have hz12 : (n : ZMod 12) = 5 ∨ (n : ZMod 12) = 7 ∨ (n : ZMod 12) = 11 := by
      rcases h12 with h5 | h7 | h11
      · left
        change (n : ZMod 12) = ((5 : ℕ) : ZMod 12)
        rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq, h5]
      · right; left
        change (n : ZMod 12) = ((7 : ℕ) : ZMod 12)
        rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq, h7]
      · right; right
        change (n : ZMod 12) = ((11 : ℕ) : ZMod 12)
        rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq, h11]
    have hn_sq12 : (n : ZMod 12) ^ 2 = 1 := by
      rcases hz12 with h5 | h7 | h11
      · rw [h5]; decide
      · rw [h7]; decide
      · rw [h11]; decide
    have hn_ne1_12 : (n : ZMod 12) ≠ 1 := by
      rcases hz12 with h5 | h7 | h11
      · rw [h5]; decide
      · rw [h7]; decide
      · rw [h11]; decide
    have hpmap : ∀ p ∈ n.primeFactors, (p : ZMod 12) = (n : ZMod 12) := by
      intro p hp
      have hp12 := ShuniaGlobalAux.mod12_eq_of_mem hnodd h3n_ne0 hwill hp
      rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq]
      exact hp12
    have hpow_eq : (n : ZMod 12) = (n : ZMod 12) ^ n.primeFactors.card := by
      have hprod := Nat.prod_primeFactors_of_squarefree hnsq
      have h1 : ((∏ p ∈ n.primeFactors, p : ℕ) : ZMod 12) =
          ∏ p ∈ n.primeFactors, (p : ZMod 12) := by
        rw [Nat.cast_prod]
      rw [hprod] at h1
      have h2 : (∏ p ∈ n.primeFactors, (p : ZMod 12)) =
          (n : ZMod 12) ^ n.primeFactors.card := by
        calc (∏ p ∈ n.primeFactors, (p : ZMod 12))
            = ∏ p ∈ n.primeFactors, (n : ZMod 12) := by
                apply Finset.prod_congr rfl
                intro p hp
                exact hpmap p hp
          _ = (n : ZMod 12) ^ n.primeFactors.card := by rw [Finset.prod_const]
      exact h1.trans h2
    have hcardodd : Odd n.primeFactors.card := by
      by_contra hnot
      have heven : Even n.primeFactors.card := Nat.not_odd_iff_even.mp hnot
      rcases (even_iff_exists_two_mul.mp heven) with ⟨m, hm⟩
      have hpow1 : (n : ZMod 12) ^ n.primeFactors.card = 1 := by
        rw [hm, pow_mul, hn_sq12, one_pow]
      exact hn_ne1_12 (hpow_eq.trans hpow1)
    have hcong1 : 2 ^ (n - 1) ≡ 1 [MOD n] := by
      apply (ZMod.natCast_eq_natCast_iff (2 ^ (n - 1)) 1 n).mp
      have h := ShuniaGlobalAux.two_pow_sub_one_eq_one_zmod hn_ne0 hnsq hnodd hwill
      simpa [Nat.cast_pow] using h
    constructor
    · exact hcardodd
    · intro r hr
      have hpoly_iff :
          (((X : (ZMod n)[X]) ^ r - C 2) ∣ ((1 + X) ^ n - (1 + X ^ n))) ↔
            ∀ (p : ℕ) (hp : p ∈ n.primeFactors),
              (X ^ r - C 2 : (ZMod p)[X]) ∣
                ((1 + X) ^ n - (1 + X ^ n) : (ZMod p)[X]) := by
        rw [ShuniaGlobalAux.poly_dvd_iff_forall_prime hn_ne0 hnsq (Nat.ne_of_gt hr.1)]
        constructor
        · intro h p hp
          have h' := h p hp
          rwa [ShuniaGlobalAux.map_G_zmod n p ((Nat.mem_primeFactors.mp hp).2.1)] at h'
        · intro h p hp
          have h' := h p hp
          rwa [ShuniaGlobalAux.map_G_zmod n p ((Nat.mem_primeFactors.mp hp).2.1)]
      have h2dvd_base : 2 ∣ n * (n - 1) := by
        obtain ⟨m, hm⟩ := hnodd
        have hm1 : n - 1 = 2 * m := by omega
        refine ⟨m * n, ?_⟩
        rw [hm]
        rw [show 2 * m + 1 - 1 = 2 * m by omega]
        ring
      by_cases hn7 : n % 12 = 7
      · have hn3_7 : n % 3 = 1 := by
          have h := ShuniaGlobalAux.mod_of_mod12 hn7 (by norm_num : 3 ∣ 12)
          norm_num at h
          exact h
        have hn4_7 : n % 4 = 3 := by
          have h := ShuniaGlobalAux.mod_of_mod12 hn7 (by norm_num : 4 ∣ 12)
          norm_num at h
          exact h
        have hr4 : r = 4 := by
          have h3pred : 3 ∣ n - 1 :=
            ShuniaGlobalAux.dvd_pred_of_mod_eq_one (by norm_num : 1 < 3) hn3_7
          have h3dvd : 3 ∣ n * (n - 1) := dvd_mul_of_dvd_right h3pred n
          have h4not : ¬ 4 ∣ n * (n - 1) := by
            intro hd
            have hzero := Nat.dvd_iff_mod_eq_zero.mp hd
            have hn_eq : n = 4 * (n / 4) + 3 := by
              have h := Nat.mod_add_div n 4
              rw [hn4_7] at h
              omega
            have hn1eq : n - 1 = 4 * (n / 4) + 2 := by omega
            have hn1mod : (n - 1) % 4 = 2 := by
              rw [hn1eq, Nat.mul_add_mod]
            have hprodmod : (n * (n - 1)) % 4 = 2 := by
              rw [Nat.mul_mod, hn4_7, hn1mod]
            rw [hprodmod] at hzero
            norm_num at hzero
          exact LastFactorA4.eq_four_of_leastNonDivisor hr h2dvd_base h3dvd h4not
        have hpoint : ∀ p ∈ n.primeFactors,
            ((X ^ r - C 2 : (ZMod p)[X]) ∣
                ((1 + X) ^ n - (1 + X ^ n) : (ZMod p)[X])) ↔
              (Even (((n : ℤ) - s) / ((p : ℤ) - s)) →
                (n % 3 = 2 → ∀ a : ZMod p, a ^ 3 = 2 →
                  1 - a + a ^ 2 ≠ 0 ∧ IsSquare (1 - a + a ^ 2)) ∧
                (n % 12 = 7 → p % 8 = 7 ∧
                  ∀ b : ZMod p, b ^ 2 = 2 → ¬ IsSquare b →
                    1 - b ≠ 0 ∧ IsSquare (1 - b))) := by
          intro p hp
          have hpprime : p.Prime := (Nat.mem_primeFactors.mp hp).1
          have hpdvd : p ∣ n := (Nat.mem_primeFactors.mp hp).2.1
          haveI : Fact p.Prime := ⟨hpprime⟩
          have hpodd : Odd p := Odd.of_dvd_nat hnodd hpdvd
          have hp12 : p % 12 = n % 12 :=
            ShuniaGlobalAux.mod12_eq_of_mem hnodd h3n_ne0 hwill hp
          have hp7 : p % 12 = 7 := by rw [hp12, hn7]
          have hp4p : p % 4 = 3 := by
            have h := ShuniaGlobalAux.mod_of_mod12 hp7 (by norm_num : 4 ∣ 12)
            norm_num at h
            exact h
          have hpne2 : p ≠ 2 := by
            intro hpeq
            rw [hpeq] at hpdvd
            exact (Odd.not_two_dvd_nat hnodd) hpdvd
          have hp3lt : 3 < p := by
            have hpge7 : 7 ≤ p := by
              have h := Nat.mod_add_div p 12
              rw [hp7] at h
              omega
            omega
          let k : ℤ := ((n : ℤ) - s) / ((p : ℤ) - s)
          have hkiff : ((p ^ 2 - 1) ∣ (n - p)) ↔ Odd k := by
            have hp1 := (hpart1 p hp).1
            dsimp [k]
            exact hp1
          have hpar := ShuniaGlobalAux.mod_D_of_parity hnodd hwill hp k hkiff
          have hL4 : ((X ^ r - C 2 : (ZMod p)[X]) ∣
              ((1 + X) ^ n - (1 + X ^ n) : (ZMod p)[X])) ↔
              ((X ^ 4 - C 2 : (ZMod p)[X]) ∣
              ((1 + X) ^ n - (1 + X ^ n) : (ZMod p)[X])) := by
            rw [hr4]
          by_cases hEven : Even k
          · have hnmod : n % (p ^ 2 - 1) = p + (p ^ 2 - 1) / 2 := hpar.2 hEven
            have hloc := ShuniaA4Aux.r4_poly_dvd_iff_even p hp3lt hp4p n hnmod
            constructor
            · intro hD
              intro _
              refine ⟨?_, ?_⟩
              · intro h3eq; omega
              · intro _
                exact hloc.mp (hL4.mp hD)
            · intro hCond
              apply hL4.mpr
              apply hloc.mpr
              exact (hCond hEven).2 hn7
          · have hOdd : Odd k := (Int.not_even_iff_odd).mp hEven
            have hnmod : n % (p ^ 2 - 1) = p := hpar.1 hOdd
            have hloc := ShuniaA4Aux.r4_poly_dvd_odd p hp3lt hp4p n hnmod
            constructor
            · intro _
              intro hEv
              exact absurd hEv (Int.not_even_iff_odd.mpr hOdd)
            · intro _
              exact hL4.mpr hloc
        have hforall :
            (∀ (p : ℕ) (hp : p ∈ n.primeFactors),
                (X ^ r - C 2 : (ZMod p)[X]) ∣
                  ((1 + X) ^ n - (1 + X ^ n) : (ZMod p)[X])) ↔
              (∀ p ∈ n.primeFactors, Even (((n : ℤ) - s) / ((p : ℤ) - s)) →
                (n % 3 = 2 → ∀ a : ZMod p, a ^ 3 = 2 →
                  1 - a + a ^ 2 ≠ 0 ∧ IsSquare (1 - a + a ^ 2)) ∧
                (n % 12 = 7 → p % 8 = 7 ∧
                  ∀ b : ZMod p, b ^ 2 = 2 → ¬ IsSquare b →
                    1 - b ≠ 0 ∧ IsSquare (1 - b))) := by
          constructor
          · intro h p hp
            exact (hpoint p hp).mp (h p hp)
          · intro h p hp
            exact (hpoint p hp).mpr (h p hp)
        constructor
        · rintro ⟨_, hP⟩
          exact hforall.mp (hpoly_iff.mp hP)
        · intro hCond
          exact ⟨hcong1, hpoly_iff.mpr (hforall.mpr hCond)⟩
      · have hn3_2 : n % 3 = 2 := by
          rcases h12 with h5 | h7 | h11
          · have h := ShuniaGlobalAux.mod_of_mod12 h5 (by norm_num : 3 ∣ 12)
            norm_num at h
            exact h
          · exact absurd h7 hn7
          · have h := ShuniaGlobalAux.mod_of_mod12 h11 (by norm_num : 3 ∣ 12)
            norm_num at h
            exact h
        have hr3 : r = 3 := by
          have h3not : ¬ 3 ∣ n * (n - 1) := by
            intro hd
            have hzero := Nat.dvd_iff_mod_eq_zero.mp hd
            have hn_eq : n = 3 * (n / 3) + 2 := by
              have h := Nat.mod_add_div n 3
              rw [hn3_2] at h
              omega
            have hn1eq : n - 1 = 3 * (n / 3) + 1 := by omega
            have hn1mod : (n - 1) % 3 = 1 := by
              rw [hn1eq, Nat.mul_add_mod]
            have hprodmod : (n * (n - 1)) % 3 = 2 := by
              rw [Nat.mul_mod, hn3_2, hn1mod]
            rw [hprodmod] at hzero
            norm_num at hzero
          exact LastFactorA4.eq_three_of_leastNonDivisor hr h2dvd_base h3not
        have hpoint : ∀ p ∈ n.primeFactors,
            ((X ^ r - C 2 : (ZMod p)[X]) ∣
                ((1 + X) ^ n - (1 + X ^ n) : (ZMod p)[X])) ↔
              (Even (((n : ℤ) - s) / ((p : ℤ) - s)) →
                (n % 3 = 2 → ∀ a : ZMod p, a ^ 3 = 2 →
                  1 - a + a ^ 2 ≠ 0 ∧ IsSquare (1 - a + a ^ 2)) ∧
                (n % 12 = 7 → p % 8 = 7 ∧
                  ∀ b : ZMod p, b ^ 2 = 2 → ¬ IsSquare b →
                    1 - b ≠ 0 ∧ IsSquare (1 - b))) := by
          intro p hp
          have hpprime : p.Prime := (Nat.mem_primeFactors.mp hp).1
          have hpdvd : p ∣ n := (Nat.mem_primeFactors.mp hp).2.1
          haveI : Fact p.Prime := ⟨hpprime⟩
          have hpmod3 : p % 3 = n % 3 :=
            ShuniaGlobalAux.mod3_eq_of_mem hnodd h3n_ne0 hwill hp
          have hp32 : p % 3 = 2 := by rw [hpmod3, hn3_2]
          have hpne2 : p ≠ 2 := by
            intro hpeq
            rw [hpeq] at hpdvd
            exact (Odd.not_two_dvd_nat hnodd) hpdvd
          have hp3lt : 3 < p := by
            have hpne3 : p ≠ 3 := by
              intro hpeq
              rw [hpeq] at hp32
              norm_num at hp32
            have h2 := hpprime.two_le
            omega
          let k : ℤ := ((n : ℤ) - s) / ((p : ℤ) - s)
          have hkiff : ((p ^ 2 - 1) ∣ (n - p)) ↔ Odd k := by
            have hp1 := (hpart1 p hp).1
            dsimp [k]
            exact hp1
          have hpar := ShuniaGlobalAux.mod_D_of_parity hnodd hwill hp k hkiff
          have hL3 : ((X ^ r - C 2 : (ZMod p)[X]) ∣
              ((1 + X) ^ n - (1 + X ^ n) : (ZMod p)[X])) ↔
              ((X ^ 3 - C 2 : (ZMod p)[X]) ∣
              ((1 + X) ^ n - (1 + X ^ n) : (ZMod p)[X])) := by
            rw [hr3]
          by_cases hEven : Even k
          · have hnmod : n % (p ^ 2 - 1) = p + (p ^ 2 - 1) / 2 := hpar.2 hEven
            have hloc := ShuniaA4Aux.r3_poly_dvd_iff_even p hp3lt hp32 n hnmod
            constructor
            · intro hD
              intro _
              refine ⟨?_, ?_⟩
              · intro _
                exact hloc.mp (hL3.mp hD)
              · intro h7; exact absurd h7 hn7
            · intro hCond
              apply hL3.mpr
              apply hloc.mpr
              exact (hCond hEven).1 hn3_2
          · have hOdd : Odd k := (Int.not_even_iff_odd).mp hEven
            have hnmod : n % (p ^ 2 - 1) = p := hpar.1 hOdd
            have hloc := ShuniaA4Aux.r3_poly_dvd_odd p hp3lt hp32 n hnmod
            constructor
            · intro _
              intro hEv
              exact absurd hEv (Int.not_even_iff_odd.mpr hOdd)
            · intro _
              exact hL3.mpr hloc
        have hforall :
            (∀ (p : ℕ) (hp : p ∈ n.primeFactors),
                (X ^ r - C 2 : (ZMod p)[X]) ∣
                  ((1 + X) ^ n - (1 + X ^ n) : (ZMod p)[X])) ↔
              (∀ p ∈ n.primeFactors, Even (((n : ℤ) - s) / ((p : ℤ) - s)) →
                (n % 3 = 2 → ∀ a : ZMod p, a ^ 3 = 2 →
                  1 - a + a ^ 2 ≠ 0 ∧ IsSquare (1 - a + a ^ 2)) ∧
                (n % 12 = 7 → p % 8 = 7 ∧
                  ∀ b : ZMod p, b ^ 2 = 2 → ¬ IsSquare b →
                    1 - b ≠ 0 ∧ IsSquare (1 - b))) := by
          constructor
          · intro h p hp
            exact (hpoint p hp).mp (h p hp)
          · intro h p hp
            exact (hpoint p hp).mpr (h p hp)
        constructor
        · rintro ⟨_, hP⟩
          exact hforall.mp (hpoly_iff.mp hP)
        · intro hCond
          exact ⟨hcong1, hpoly_iff.mpr (hforall.mpr hCond)⟩
  have hthird :
      (n % 24 = 5 ∨ n % 24 = 11 ∨ n % 24 = 19 →
        ∀ r : ℕ, IsLeastNonDivisor r (n * (n - 1)) →
          2 ^ (n - 1) ≡ 1 [MOD n] ∧
            ((X : (ZMod n)[X]) ^ r - C 2) ∣ (1 + X) ^ n - (1 + X ^ n)) := by
    intro h24 r hr
    have h12 : n % 12 = 5 ∨ n % 12 = 7 ∨ n % 12 = 11 := by
      rcases h24 with h5 | h11 | h19
      · left
        have h := ShuniaGlobalAux.mod_of_mod_dvd h5 (by norm_num : 0 < 24)
          (by norm_num : 12 ∣ 24)
        norm_num at h
        exact h
      · right; right
        have h := ShuniaGlobalAux.mod_of_mod_dvd h11 (by norm_num : 0 < 24)
          (by norm_num : 12 ∣ 24)
        norm_num at h
        exact h
      · right; left
        have h := ShuniaGlobalAux.mod_of_mod_dvd h19 (by norm_num : 0 < 24)
          (by norm_num : 12 ∣ 24)
        norm_num at h
        exact h
    have hQ : ∀ p ∈ n.primeFactors, Even (((n : ℤ) - s) / ((p : ℤ) - s)) →
        (n % 3 = 2 → ∀ a : ZMod p, a ^ 3 = 2 →
          1 - a + a ^ 2 ≠ 0 ∧ IsSquare (1 - a + a ^ 2)) ∧
        (n % 12 = 7 → p % 8 = 7 ∧
          ∀ b : ZMod p, b ^ 2 = 2 → ¬ IsSquare b →
            1 - b ≠ 0 ∧ IsSquare (1 - b)) := by
      intro p hp hEven
      let k : ℤ := ((n : ℤ) - s) / ((p : ℤ) - s)
      have hp_props := Nat.mem_primeFactors.mp hp
      have hpprime : p.Prime := hp_props.1
      have hpdvd : p ∣ n := hp_props.2.1
      have hpodd : Odd p := Odd.of_dvd_nat hnodd hpdvd
      have hp4eq : p % 4 = n % 4 := ShuniaGlobalAux.mod4_eq_of_mem hnodd hwill hp
      have hs_cases : (s = 1 ∧ n % 4 = 1) ∨ (s = -1 ∧ n % 4 = 3) := by
        rw [hs_def]
        by_cases h1 : n % 4 = 1
        · left; exact ⟨by simp [h1], h1⟩
        · right
          have hn4 : n % 4 = 1 ∨ n % 4 = 3 := by
            obtain ⟨m, hm⟩ := hnodd; omega
          have h3 : n % 4 = 3 := by
            rcases hn4 with h | h
            · exact absurd h h1
            · exact h
          exact ⟨by simp [h1], h3⟩
      have hn_val : padicValInt 2 ((n : ℤ) - s) = 2 :=
        ShuniaGlobalAux.padicValInt_two_n_sub_s_of_mod24 n hnodd s hs_def h24
      have hps_dvd_ns : ((p : ℤ) - s) ∣ ((n : ℤ) - s) := by
        rcases hs_cases with ⟨hs1, _⟩ | ⟨hsm1, _⟩
        · rw [hs1]
          have hnat : (p - 1) ∣ (n - 1) := (hwill p hp).1
          have hcast := Int.natCast_dvd_natCast.mpr hnat
          rw [Nat.cast_sub (by have := hpprime.two_le; omega : 1 ≤ p),
            Nat.cast_sub (by omega : 1 ≤ n)] at hcast
          exact hcast
        · rw [hsm1]
          have hnat : (p + 1) ∣ (n + 1) := (hwill p hp).2
          have hcast := Int.natCast_dvd_natCast.mpr hnat
          push_cast at hcast
          exact hcast
      have hp_val_ge : 2 ≤ padicValInt 2 ((p : ℤ) - s) := by
        rcases hs_cases with ⟨hs1, hn4⟩ | ⟨hsm1, hn4⟩
        · rw [hs1]
          have hp4 : p % 4 = 1 := by rw [hp4eq, hn4]
          have hp_eq : p = 4 * (p / 4) + 1 := by
            have h := Nat.mod_add_div p 4
            rw [hp4] at h
            omega
          have hpZ : (p : ℤ) = 4 * ((p / 4 : ℕ) : ℤ) + 1 := by exact_mod_cast hp_eq
          have hp_eqZ : (p : ℤ) - 1 = 4 * ((p / 4 : ℕ) : ℤ) := by linarith
          have hqpos : 0 < p / 4 := by
            by_contra hnot
            have hq0 : p / 4 = 0 := by omega
            have : p = 1 := by omega
            have h2 := hpprime.two_le
            omega
          have hm_ne : ((p / 4 : ℕ) : ℤ) ≠ 0 := by
            intro h0
            have hq0 : p / 4 = 0 := by exact_mod_cast h0
            omega
          rw [hp_eqZ, ShuniaGlobalAux.padicValInt_two_four_mul hm_ne]
          omega
        · rw [hsm1]
          have hp4 : p % 4 = 3 := by rw [hp4eq, hn4]
          have hp_eq : p = 4 * (p / 4) + 3 := by
            have h := Nat.mod_add_div p 4
            rw [hp4] at h
            omega
          have hpZ : (p : ℤ) = 4 * ((p / 4 : ℕ) : ℤ) + 3 := by exact_mod_cast hp_eq
          have hp_eqZ : (p : ℤ) - (-1) = 4 * (((p / 4 : ℕ) : ℤ) + 1) := by linarith
          have hm_ne : (((p / 4 : ℕ) : ℤ) + 1) ≠ 0 := by
            have hnonneg : (0 : ℤ) ≤ ((p / 4 : ℕ) : ℤ) := by exact_mod_cast Nat.zero_le _
            omega
          rw [hp_eqZ, ShuniaGlobalAux.padicValInt_two_four_mul hm_ne]
          omega
      have hps_ne0 : ((p : ℤ) - s) ≠ 0 := by
        rcases hs_cases with ⟨hs1, _⟩ | ⟨hsm1, _⟩
        · rw [hs1]
          have h2 := hpprime.two_le
          omega
        · rw [hsm1]
          have h2 := hpprime.two_le
          omega
      have hk_eq : ((n : ℤ) - s) = ((p : ℤ) - s) * k := by
        dsimp [k]
        exact (Int.mul_ediv_cancel' hps_dvd_ns).symm
      have hk_ne0 : k ≠ 0 := by
        intro hk0
        rw [hk_eq, hk0, mul_zero, padicValInt.zero] at hn_val
        norm_num at hn_val
      haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have hv2 : padicValInt 2 ((n : ℤ) - s) =
          padicValInt 2 ((p : ℤ) - s) + padicValInt 2 k := by
        rw [hk_eq, padicValInt.mul hps_ne0 hk_ne0]
      have hvp_eq : padicValInt 2 ((p : ℤ) - s) =
          padicValInt 2 ((n : ℤ) - s) := by omega
      have hOdd : Odd k := by
        have hkiff := (hpart1 p hp).2
        dsimp [k]
        exact hkiff.mpr hvp_eq
      exact absurd hEven (Int.not_even_iff_odd.mpr hOdd)
    exact ((hsecond h12).2 r hr).mpr hQ
  exact ⟨hpart1, hsecond, hthird⟩
