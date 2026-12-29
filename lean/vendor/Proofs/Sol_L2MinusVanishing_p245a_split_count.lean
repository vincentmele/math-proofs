/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `L2MinusVanishing.p245a_split_count`, Prove2Me theorem 98e5d729-53e0-55d3-9bd5-b2c43caf4274
  https://prove2.me/theorems/98e5d729-53e0-55d3-9bd5-b2c43caf4274
Submission 06212e61-bfbf-4b4c-b7bc-351f1a38a941 by vincentmele,
  submitted 2026-12-27 02:05 UTC, accepted 2026-12-27 02:07 UTC.
Statement by vincentmele, published 2026-12-27 01:36 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 02:07 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_L2MinusVanishing_p245a_split_count`;
  18 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import Theorems.Thm_L2MinusVanishing_p245a_unit_iff
import Theorems.Thm_L2MinusVanishing_p245a_torsion_bij
import Theorems.Thm_L2MinusVanishing_p245a_field_count
import Theorems.Thm_L2MinusVanishing_p245a_sqrt_lift

open L2MinusVanishing Polynomial
namespace SplitAux

private lemma rootpair_dvd {T : Type*} [CommRing T] (α β : T) (hu : IsUnit (α - β)) (h : T[X])
    (ha : h.eval α = 0) (hb : h.eval β = 0) : (X - C α) * (X - C β) ∣ h := by
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.2 ha
  have hq0 : q.eval β = 0 := by
    rw [hq, eval_mul, eval_sub, eval_X, eval_C] at hb
    have hu' : IsUnit (β - α) := by rw [← neg_sub]; exact hu.neg
    exact (hu'.mul_right_eq_zero).1 hb
  obtain ⟨q', hq'⟩ := Polynomial.dvd_iff_isRoot.2 hq0
  exact ⟨q', by rw [hq, hq']; ring⟩

private lemma quad_eq {T : Type*} [CommRing T] (x y α β : T) (hs : α + β = -x) (hpr : α * β = y) :
    (X ^ 2 + C x * X + C y : T[X]) = (X - C α) * (X - C β) := by
  have hx : x = -(α + β) := by rw [hs]; ring
  subst hx hpr
  simp only [map_neg, map_add, map_mul]
  ring

variable {p r n : ℕ}

private lemma two_unit (hp : p.Prime) (hp2 : p ≠ 2) (hr : r ≠ 0) : IsUnit (2 : ZMod (p ^ r)) := by
  rw [p245a_unit_iff p r hp hr, map_ofNat]
  haveI : Fact p.Prime := ⟨hp⟩
  intro h
  have := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 this)

private lemma unit_or (hp : p.Prime) (hr : r ≠ 0) (u v : ZMod (p ^ r)) (h : IsUnit (u - v)) :
    IsUnit u ∨ IsUnit v := by
  rw [p245a_unit_iff p r hp hr] at h ⊢
  rw [p245a_unit_iff p r hp hr]
  by_contra hc
  push_neg at hc
  rw [map_sub, hc.1, hc.2] at h
  simp at h

private lemma pi_surj (hr : r ≠ 0) : Function.Surjective (ZMod.castHom (dvd_pow_self p hr) (ZMod p)) :=
  ZMod.castHom_surjective _

private lemma pi_ker (hp : p.Prime) (hr : r ≠ 0) (s : ZMod (p ^ r))
    (hs : ZMod.castHom (dvd_pow_self p hr) (ZMod p) s = 0) : (p : ZMod (p ^ r)) ∣ s := by
  haveI : NeZero (p ^ r) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have e1 : ZMod.castHom (dvd_pow_self p hr) (ZMod p) s = ((s.val : ℕ) : ZMod p) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val s]
    rw [map_natCast]
  rw [e1] at hs
  obtain ⟨c, hc⟩ := (ZMod.natCast_eq_zero_iff _ _).1 hs
  refine ⟨(c : ZMod (p ^ r)), ?_⟩
  rw [← ZMod.natCast_zmod_val s, hc]; push_cast; ring

private lemma pS (hp : p.Prime) (r : ℕ) : (p : ZMod (p ^ r)) ^ r = 0 := by
  rw [← Nat.cast_pow]; exact ZMod.natCast_self _

private lemma cnt [Fact p.Prime] (d : ℕ) (hd : 0 < d) :
    (Finset.univ.filter fun z : ZMod p => z ^ d = 1).card = Nat.gcd (p - 1) d := by
  have h := p245a_field_count (k := ZMod p) d
  rw [Nat.card_zmod] at h
  rw [← h, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  apply Finset.filter_congr
  intro z _
  constructor
  · intro hz; refine ⟨?_, hz⟩; rintro rfl; rw [zero_pow hd.ne'] at hz; exact zero_ne_one hz
  · exact fun h => h.2

variable [Fact p.Prime]

open Classical in
private noncomputable def Gs (p r n : ℕ) [Fact p.Prime] (hr : r ≠ 0) : Finset (ZMod (p ^ r) × ZMod (p ^ r)) :=
  Finset.univ.filter fun xy => IsUnit (xy.1 ^ 2 - 4 * xy.2) ∧
    IsSquare (ZMod.castHom (dvd_pow_self p hr) (ZMod p) (xy.1 ^ 2 - 4 * xy.2)) ∧ IsUnit xy.2 ∧
    (X ^ 2 + C xy.1 * X + C xy.2) ∣ (X ^ n + X + C xy.1)

open Classical in
private noncomputable def Om (p r n : ℕ) [Fact p.Prime] (hr : r ≠ 0) : Finset (ZMod (p ^ r)) :=
  Finset.univ.filter fun α => α ^ (n ^ 2 - 1) = 1 ∧
    ZMod.castHom (dvd_pow_self p hr) (ZMod p) α ^ (n - 1) ≠ 1

private def Psi (p r n : ℕ) (α : ZMod (p ^ r)) : ZMod (p ^ r) × ZMod (p ^ r) := (-(α + α ^ n), α ^ (n + 1))

private lemma om_card (hp2 : p ≠ 2) (hr : r ≠ 0) (hn : 0 < n) (hpn : p ∣ n) :
    (Om p r n hr).card + Nat.gcd (n - 1) (p - 1) = Nat.gcd (n ^ 2 - 1) (p - 1) := by
  have hp : p.Prime := Fact.out
  have hn3 : 3 ≤ n := by
    have := Nat.le_of_dvd hn hpn
    have := hp.two_le
    omega
  set m := n ^ 2 - 1 with hm
  have hm0 : 0 < m := by have : 9 ≤ n ^ 2 := by nlinarith
                         omega
  have hcop : Nat.Coprime m p := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
    intro hd
    have h1 : p ∣ n ^ 2 := dvd_pow hpn (by norm_num)
    have h2 : p ∣ n ^ 2 - m := Nat.dvd_sub h1 hd
    have : n ^ 2 - m = 1 := by omega
    rw [this] at h2
    exact hp.one_lt.ne' (Nat.dvd_one.1 h2)
  have hbij := p245a_torsion_bij (ZMod.castHom (dvd_pow_self p hr) (ZMod p)) (pi_surj hr) p r m hp
    (Nat.pos_of_ne_zero hr) (pS hp r) (pi_ker hp hr) hm0 hcop
  have h1 : (Om p r n hr).card =
      (Finset.univ.filter fun z : ZMod p => z ^ m = 1 ∧ z ^ (n - 1) ≠ 1).card := by
    apply Finset.card_nbij (ZMod.castHom (dvd_pow_self p hr) (ZMod p))
    · intro α hα
      have hα' := (Finset.mem_filter.1 hα).2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, hα'.2⟩
      rw [← map_pow, hα'.1, map_one]
    · intro α hα α' hα' h
      have h1 := (Finset.mem_filter.1 hα).2
      have h2 := (Finset.mem_filter.1 hα').2
      exact hbij.injOn (show α ∈ {x : ZMod (p ^ r) | x ^ m = 1} from h1.1)
        (show α' ∈ {x : ZMod (p ^ r) | x ^ m = 1} from h2.1) h
    · intro z hz
      have hz' := (Finset.mem_filter.1 hz).2
      obtain ⟨x, hx, hxz⟩ := hbij.surjOn (show z ∈ {z : ZMod p | z ^ m = 1} from hz'.1)
      refine ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩, hxz⟩
      · exact hx
      · rw [hxz]; exact hz'.2
  have hdvd : n - 1 ∣ m := by
    rw [hm]; exact ⟨n + 1, by
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ n by omega)
      simp [Nat.pow_two, Nat.add_sub_cancel_left]; ring_nf; omega⟩
  have h2 := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun z : ZMod p => z ^ m = 1) (fun z => z ^ (n - 1) = 1)
  rw [Finset.filter_filter, Finset.filter_filter] at h2
  have e1 : (Finset.univ.filter fun z : ZMod p => z ^ m = 1 ∧ z ^ (n - 1) = 1) =
      Finset.univ.filter fun z : ZMod p => z ^ (n - 1) = 1 := by
    apply Finset.filter_congr
    intro z _
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      obtain ⟨c, hc⟩ := hdvd
      rw [hc, pow_mul, h, one_pow]
  rw [e1, cnt (n - 1) (by omega), cnt m hm0] at h2
  rw [h1]
  simp only [ne_eq]
  rw [Nat.gcd_comm (n - 1), Nat.gcd_comm m]
  omega

private lemma n2 (hn : 0 < n) : n ^ 2 - 1 + 1 = n ^ 2 := Nat.sub_add_cancel (Nat.one_le_pow _ _ hn)

private lemma om_of_pair (hr : r ≠ 0) (hn : 0 < n) (α β : ZMod (p ^ r)) (hab : α ^ n = β) (hba : β ^ n = α)
    (hu : IsUnit (α - β)) (hα : IsUnit α) : α ∈ Om p r n hr := by
  have hp : p.Prime := Fact.out
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩
  · have h1 : α ^ (n ^ 2) = α := by rw [sq, pow_mul, hab, hba]
    have h2 : α * α ^ (n ^ 2 - 1) = α * 1 := by
      rw [← pow_succ', n2 hn, h1, mul_one]
    exact hα.mul_left_cancel h2
  · intro h
    have h1 : ZMod.castHom (dvd_pow_self p hr) (ZMod p) α ^ n =
        ZMod.castHom (dvd_pow_self p hr) (ZMod p) α := by
      have : n = (n - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ, h, one_mul]
    rw [← map_pow, hab] at h1
    have := (p245a_unit_iff p r hp hr _).1 hu
    apply this
    rw [map_sub, h1, sub_self]

private lemma om_diff (hr : r ≠ 0) (hn : 0 < n) (hn3 : 3 ≤ n) (α : ZMod (p ^ r)) (hα : α ∈ Om p r n hr) :
    IsUnit α ∧ (α ^ n) ^ n = α ∧ IsUnit (α - α ^ n) := by
  have hp : p.Prime := Fact.out
  have h := (Finset.mem_filter.1 hα).2
  have hm : n ^ 2 - 1 ≠ 0 := by
    have : 9 ≤ n ^ 2 := by nlinarith
    omega
  have hunit : IsUnit α := IsUnit.of_pow_eq_one h.1 hm
  refine ⟨hunit, ?_, ?_⟩
  · rw [← pow_mul, ← sq, ← n2 hn, pow_succ, h.1, one_mul]
  · rw [p245a_unit_iff p r hp hr, map_sub]
    intro h0
    have h1 : ZMod.castHom (dvd_pow_self p hr) (ZMod p) α ≠ 0 :=
      ((p245a_unit_iff p r hp hr _).1 hunit)
    rw [map_pow, sub_eq_zero] at h0
    apply h.2
    have : n = (n - 1) + 1 := by omega
    rw [this, pow_succ] at h0
    have h2 : ZMod.castHom (dvd_pow_self p hr) (ZMod p) α * 1 =
        ZMod.castHom (dvd_pow_self p hr) (ZMod p) α * ZMod.castHom (dvd_pow_self p hr) (ZMod p) α ^ (n - 1) := by
      rw [mul_one, mul_comm]; exact h0
    exact (mul_left_cancel₀ h1 h2).symm

open Classical in
private lemma psi_mem (hr : r ≠ 0) (hn : 0 < n) (hn3 : 3 ≤ n) (α : ZMod (p ^ r)) (hα : α ∈ Om p r n hr) :
    Psi p r n α ∈ Gs p r n hr := by
  have hp : p.Prime := Fact.out
  obtain ⟨hunit, hβ, hdiff⟩ := om_diff hr hn hn3 α hα
  have hΔ : (Psi p r n α).1 ^ 2 - 4 * (Psi p r n α).2 = (α - α ^ n) ^ 2 := by
    simp only [Psi]; ring
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩
  · rw [hΔ]; exact hdiff.pow 2
  · rw [hΔ, map_pow]; exact ⟨_, sq _⟩
  · exact (hunit.pow _)
  · have hq := quad_eq (Psi p r n α).1 (Psi p r n α).2 α (α ^ n) (by simp [Psi]) (by simp [Psi, pow_succ'])
    rw [hq]
    apply rootpair_dvd _ _ hdiff
    · simp [Psi]; ring
    · simp [Psi, hβ]

open Classical in
private lemma fiber_card (hp2 : p ≠ 2) (hr : r ≠ 0) (hn : 0 < n) (g : ZMod (p ^ r) × ZMod (p ^ r))
    (hg : g ∈ Gs p r n hr) : ((Om p r n hr).filter fun α => Psi p r n α = g).card = 2 := by
  have hp : p.Prime := Fact.out
  obtain ⟨x, y⟩ := g
  obtain ⟨-, hΔ, hsq, hy, hdvd⟩ := Finset.mem_filter.1 hg
  simp only at hΔ hsq hy hdvd
  obtain ⟨s, hs⟩ := p245a_sqrt_lift p r hp hp2 hr _ hΔ hsq
  have hsu : IsUnit s := by rw [hs] at hΔ; exact isUnit_of_mul_isUnit_left hΔ
  obtain ⟨t, ht⟩ := (two_unit hp hp2 hr).exists_right_inv
  set α₀ := (-x + s) * t with hα₀
  set β₀ := (-x - s) * t with hβ₀
  have hsum : α₀ + β₀ = -x := by rw [hα₀, hβ₀]; linear_combination (-x) * ht
  have hprod : α₀ * β₀ = y := by rw [hα₀, hβ₀]; linear_combination t ^ 2 * hs + y * (2 * t + 1) * ht
  have hdiff : α₀ - β₀ = s := by rw [hα₀, hβ₀]; linear_combination s * ht
  have hq := quad_eq x y α₀ β₀ hsum hprod
  obtain ⟨q', hq'⟩ := hdvd
  have hev : ∀ γ, γ = α₀ ∨ γ = β₀ → γ ^ n + γ + x = 0 := by
    intro γ hγ
    have : Polynomial.eval γ (X ^ n + X + C x : (ZMod (p ^ r))[X]) = 0 := by
      rw [hq', hq]
      rcases hγ with rfl | rfl <;> simp
    simpa using this
  have hα1 : α₀ ^ n = β₀ := by have := hev α₀ (Or.inl rfl); linear_combination this - hsum
  have hβ1 : β₀ ^ n = α₀ := by have := hev β₀ (Or.inr rfl); linear_combination this - hsum
  have hαunit : IsUnit α₀ := isUnit_of_mul_isUnit_left (by rw [hprod]; exact hy)
  have hβunit : IsUnit β₀ := isUnit_of_mul_isUnit_right (by rw [hprod]; exact hy)
  have hmemα : α₀ ∈ Om p r n hr := om_of_pair hr hn α₀ β₀ hα1 hβ1 (by rw [hdiff]; exact hsu) hαunit
  have hmemβ : β₀ ∈ Om p r n hr :=
    om_of_pair hr hn β₀ α₀ hβ1 hα1 (by rw [← neg_sub, hdiff]; exact hsu.neg) hβunit
  have hΨα : Psi p r n α₀ = (x, y) := by
    refine Prod.ext ?_ ?_
    · simp only [Psi]; rw [hα1]; linear_combination (-1 : ZMod (p ^ r)) * hsum
    · simp only [Psi]; rw [pow_succ, hα1, mul_comm, hprod]
  have hΨβ : Psi p r n β₀ = (x, y) := by
    refine Prod.ext ?_ ?_
    · simp only [Psi]; rw [hβ1]; linear_combination (-1 : ZMod (p ^ r)) * hsum
    · simp only [Psi]; rw [pow_succ, hβ1, hprod]
  have hfib : ((Om p r n hr).filter fun α => Psi p r n α = (x, y)) = {α₀, β₀} := by
    ext α
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hα, hΨ⟩
      have h1 : -(α + α ^ n) = x := congrArg Prod.fst hΨ
      have h2 : α ^ (n + 1) = y := congrArg Prod.snd hΨ
      have hz : (α - α₀) * (α - β₀) = 0 := by
        have := congrArg (Polynomial.eval α) hq
        simp only [eval_add, eval_pow, eval_X, eval_mul, eval_C, eval_sub] at this
        rw [← this, ← h1, ← h2, pow_succ]; ring
      have hu : IsUnit ((α - α₀) - (α - β₀)) := by
        have : (α - α₀) - (α - β₀) = -s := by linear_combination (-1 : ZMod (p ^ r)) * hdiff
        rw [this]; exact hsu.neg
      rcases unit_or hp hr _ _ hu with hu1 | hu1
      · right
        have := (hu1.mul_right_eq_zero).1 hz
        exact sub_eq_zero.1 this
      · left
        have := (hu1.mul_left_eq_zero).1 hz
        exact sub_eq_zero.1 this
    · rintro (rfl | rfl)
      · exact ⟨hmemα, hΨα⟩
      · exact ⟨hmemβ, hΨβ⟩
  rw [hfib]
  have : Fact (1 < p ^ r) := ⟨Nat.one_lt_pow hr hp.one_lt⟩
  apply Finset.card_pair
  intro h
  apply hsu.ne_zero
  rw [← hdiff, h, sub_self]

open Classical in
private theorem split_main (hp2 : p ≠ 2) (hr : r ≠ 0) (hn : 0 < n) (hpn : p ∣ n) :
    2 * (Gs p r n hr).card + Nat.gcd (n - 1) (p - 1) = Nat.gcd (n ^ 2 - 1) (p - 1) := by
  have hp : p.Prime := Fact.out
  have hn3 : 3 ≤ n := by
    have := Nat.le_of_dvd hn hpn
    have := hp.two_le
    omega
  have h1 := om_card hp2 hr hn hpn
  have h2 : (Om p r n hr).card = ∑ g ∈ Gs p r n hr, ((Om p r n hr).filter fun α => Psi p r n α = g).card :=
    Finset.card_eq_sum_card_fiberwise (fun α hα => psi_mem hr hn hn3 α hα)
  rw [Finset.sum_congr rfl (fun g hg => fiber_card hp2 hr hn g hg), Finset.sum_const, smul_eq_mul] at h2
  omega

end SplitAux

open L2MinusVanishing Polynomial SplitAux in
open Classical in
theorem _root_.P2MRelease.sol_L2MinusVanishing_p245a_split_count (p r n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hr : r ≠ 0) (hn : 0 < n) (hpn : p ∣ n) :
    2 * (Finset.univ.filter fun xy : ZMod (p ^ r) × ZMod (p ^ r) =>
      IsUnit (xy.1 ^ 2 - 4 * xy.2) ∧
      IsSquare (ZMod.castHom (dvd_pow_self p hr) (ZMod p) (xy.1 ^ 2 - 4 * xy.2)) ∧ IsUnit xy.2 ∧
      (X ^ 2 + C xy.1 * X + C xy.2) ∣ (X ^ n + X + C xy.1)).card + Nat.gcd (n - 1) (p - 1) =
      Nat.gcd (n ^ 2 - 1) (p - 1) :=
  split_main hp2 hr hn hpn
