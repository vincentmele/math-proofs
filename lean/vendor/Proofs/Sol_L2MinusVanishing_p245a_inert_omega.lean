/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `L2MinusVanishing.p245a_inert_omega`, Prove2Me theorem 76ff3141-2119-5447-a136-e9951f92c782
  https://prove2.me/theorems/76ff3141-2119-5447-a136-e9951f92c782
Submission bafd0d5b-a7d9-4b24-819b-a9b3c2995edd by vincentmele,
  submitted 2026-12-27 02:05 UTC, accepted 2026-12-27 02:08 UTC.
Statement by vincentmele, published 2026-12-27 01:37 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 02:08 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_L2MinusVanishing_p245a_inert_omega`;
  15 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import Theorems.Thm_L2MinusVanishing_p245a_unit_iff
import Theorems.Thm_L2MinusVanishing_p245a_torsion_bij
import Theorems.Thm_L2MinusVanishing_p245a_field_count
import Theorems.Thm_L2MinusVanishing_p245a_sqrt_lift

open L2MinusVanishing Polynomial
namespace InertAux

variable {p r n : ℕ} [Fact p.Prime]

/-- reduction of coefficients -/
private def piR (hr : r ≠ 0) : ZMod (p ^ r) →+* ZMod p := ZMod.castHom (dvd_pow_self p hr) (ZMod p)

private lemma piR_apply (hr : r ≠ 0) (x : ZMod (p ^ r)) : piR hr x = ZMod.castHom (dvd_pow_self p hr) (ZMod p) x := rfl

private lemma pi_ker {p r : ℕ} (hp : p.Prime) (hr : r ≠ 0) (s : ZMod (p ^ r))
    (hs : ZMod.castHom (dvd_pow_self p hr) (ZMod p) s = 0) : (p : ZMod (p ^ r)) ∣ s := by
  haveI : NeZero (p ^ r) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have e1 : ZMod.castHom (dvd_pow_self p hr) (ZMod p) s = ((s.val : ℕ) : ZMod p) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val s]
    rw [map_natCast]
  rw [e1] at hs
  obtain ⟨c, hc⟩ := (ZMod.natCast_eq_zero_iff _ _).1 hs
  refine ⟨(c : ZMod (p ^ r)), ?_⟩
  rw [← ZMod.natCast_zmod_val s, hc]; push_cast; ring



/-- the ring map from `R[√D]` to `F_p[√d0]` -/
private def PiH (hr : r ≠ 0) (d0 : ZMod p) (D : ZMod (p ^ r)) (hD : piR hr D = d0) :
    QuadraticAlgebra (ZMod (p ^ r)) D 0 →+* QuadraticAlgebra (ZMod p) d0 0 where
  toFun z := ⟨piR hr z.re, piR hr z.im⟩
  map_one' := by
    ext
    · show piR hr 1 = 1
      exact map_one _
    · show piR hr 0 = 0
      exact map_zero _
  map_zero' := by
    ext
    · show piR hr 0 = 0
      exact map_zero _
    · show piR hr 0 = 0
      exact map_zero _
  map_add' x y := by
    ext
    · show piR hr (x.re + y.re) = piR hr x.re + piR hr y.re
      exact map_add _ _ _
    · show piR hr (x.im + y.im) = piR hr x.im + piR hr y.im
      exact map_add _ _ _
  map_mul' x y := by
    ext
    · show piR hr (x.re * y.re + D * x.im * y.im) = piR hr x.re * piR hr y.re + d0 * piR hr x.im * piR hr y.im
      simp only [map_add, map_mul, hD]
    · show piR hr (x.re * y.im + x.im * y.re + 0 * x.im * y.im) =
        piR hr x.re * piR hr y.im + piR hr x.im * piR hr y.re + 0 * piR hr x.im * piR hr y.im
      simp only [map_add, map_mul, map_zero, zero_mul]

private lemma PiH_re (hr : r ≠ 0) (d0 : ZMod p) (D : ZMod (p ^ r)) (hD : piR hr D = d0)
    (z : QuadraticAlgebra (ZMod (p ^ r)) D 0) : (PiH hr d0 D hD z).re = piR hr z.re := rfl
private lemma PiH_im (hr : r ≠ 0) (d0 : ZMod p) (D : ZMod (p ^ r)) (hD : piR hr D = d0)
    (z : QuadraticAlgebra (ZMod (p ^ r)) D 0) : (PiH hr d0 D hD z).im = piR hr z.im := rfl

private lemma PiH_surj (hr : r ≠ 0) (d0 : ZMod p) (D : ZMod (p ^ r)) (hD : piR hr D = d0) :
    Function.Surjective (PiH hr d0 D hD) := by
  intro y
  obtain ⟨u, hu⟩ := ZMod.castHom_surjective (dvd_pow_self p hr) y.re
  obtain ⟨v, hv⟩ := ZMod.castHom_surjective (dvd_pow_self p hr) y.im
  refine ⟨⟨u, v⟩, ?_⟩
  ext
  · rw [PiH_re, piR_apply]; exact hu
  · rw [PiH_im, piR_apply]; exact hv

private lemma pS' (hp : p.Prime) (D : ZMod (p ^ r)) : ((p : QuadraticAlgebra (ZMod (p ^ r)) D 0)) ^ r = 0 := by
  rw [← Nat.cast_pow]
  ext
  · rw [QuadraticAlgebra.re_natCast]; exact ZMod.natCast_self _
  · rw [QuadraticAlgebra.im_natCast]; rfl

private lemma PiH_ker (hp : p.Prime) (hr : r ≠ 0) (d0 : ZMod p) (D : ZMod (p ^ r)) (hD : piR hr D = d0)
    (s : QuadraticAlgebra (ZMod (p ^ r)) D 0) (hs : PiH hr d0 D hD s = 0) :
    (p : QuadraticAlgebra (ZMod (p ^ r)) D 0) ∣ s := by
  have h1 : piR hr s.re = 0 := by have := congrArg QuadraticAlgebra.re hs; simpa [PiH_re] using this
  have h2 : piR hr s.im = 0 := by have := congrArg QuadraticAlgebra.im hs; simpa [PiH_im] using this
  obtain ⟨c, hc⟩ := pi_ker hp hr _ h1
  obtain ⟨e, he⟩ := pi_ker hp hr _ h2
  refine ⟨⟨c, e⟩, ?_⟩
  ext
  · simp [hc]
  · simp [he]

section K
variable (d0 : ZMod p)

private lemma factK (hd0 : ¬ IsSquare d0) : Fact (∀ x : ZMod p, x ^ 2 ≠ d0 + 0 * x) :=
  ⟨fun x hx => hd0 ⟨x, by rw [← sq]; simpa using hx.symm⟩⟩

private instance finiteQA (R : Type*) [Finite R] (a b : R) : Finite (QuadraticAlgebra R a b) :=
  Finite.of_equiv _ (QuadraticAlgebra.equivProd a b).symm

private lemma cardK : Nat.card (QuadraticAlgebra (ZMod p) d0 0) = p ^ 2 := by
  rw [Nat.card_congr (QuadraticAlgebra.equivProd d0 0), Nat.card_prod, Nat.card_zmod, sq]

private lemma star_eq_pow (hp2 : p ≠ 2) (hd0 : ¬ IsSquare d0) (y : QuadraticAlgebra (ZMod p) d0 0) :
    y ^ p = star y := by
  have hp : p.Prime := Fact.out
  have hcp : CharP (QuadraticAlgebra (ZMod p) d0 0) p :=
    charP_of_injective_algebraMap (QuadraticAlgebra.algebraMap_injective (R := ZMod p) (a := d0) (b := 0)) p
  have hd : d0 ≠ 0 := by rintro rfl; exact hd0 ⟨0, by simp⟩
  have heul : d0 ^ (p / 2) = -1 := by
    rcases ZMod.pow_div_two_eq_neg_one_or_one p hd with h | h
    · exact absurd ((ZMod.euler_criterion p hd).2 h) hd0
    · exact h
  have hp_odd : p = 2 * (p / 2) + 1 := by
    have := hp.eq_two_or_odd'
    rcases this with h | h
    · exact absurd h hp2
    · obtain ⟨k, hk⟩ := h; omega
  set ω : QuadraticAlgebra (ZMod p) d0 0 := ⟨0, 1⟩ with hω
  have hω2 : ω * ω = ⟨d0, 0⟩ := by ext <;> simp [hω]
  have hωp : ω ^ p = -ω := by
    have : ω ^ p = (ω * ω) ^ (p / 2) * ω := by
      have hpe : ω ^ p = ω ^ (2 * (p / 2) + 1) := by rw [← hp_odd]
      rw [hpe, pow_succ, pow_mul, sq]
    rw [this, hω2]
    have h2 : (⟨d0, 0⟩ : QuadraticAlgebra (ZMod p) d0 0) ^ (p / 2) = ⟨d0 ^ (p / 2), 0⟩ := by
      have := QuadraticAlgebra.C_pow (a := d0) (b := (0 : ZMod p)) (p / 2) d0
      exact this.symm
    rw [h2, heul]
    ext <;> simp [hω]
  have hy : y = ⟨y.re, 0⟩ + ⟨y.im, 0⟩ * ω := by ext <;> simp [hω]
  have hC : ∀ z : ZMod p, (⟨z, 0⟩ : QuadraticAlgebra (ZMod p) d0 0) ^ p = ⟨z, 0⟩ := by
    intro z
    have := QuadraticAlgebra.C_pow (a := d0) (b := (0 : ZMod p)) p z
    rw [ZMod.pow_card] at this
    exact this.symm
  conv_lhs => rw [hy]
  have := hcp
  rw [add_pow_char, mul_pow, hC, hC, hωp]
  ext <;> simp [hω]

end K

private lemma PiH_star (hr : r ≠ 0) (d0 : ZMod p) (D : ZMod (p ^ r)) (hD : piR hr D = d0)
    (z : QuadraticAlgebra (ZMod (p ^ r)) D 0) : PiH hr d0 D hD (star z) = star (PiH hr d0 D hD z) := by
  ext
  · simp [PiH_re]
  · simp [PiH_im]

private lemma omega_card (hp2 : p ≠ 2) (hr : r ≠ 0) (hn : 0 < n) (hpn : p ∣ n)
    (d0 : ZMod p) (hd0 : ¬ IsSquare d0) (D : ZMod (p ^ r)) (hD : piR hr D = d0) :
    Nat.card {α : QuadraticAlgebra (ZMod (p ^ r)) D 0 // α ^ (n ^ 2 - 1) = 1 ∧ α ^ n = star α ∧
        piR hr α.im ≠ 0} + Nat.gcd (n - 1) (p - 1) = Nat.gcd (p ^ 2 - 1) (n - p) := by
  classical
  have hp : p.Prime := Fact.out
  haveI := factK d0 hd0
  have hpn' : p ≤ n := Nat.le_of_dvd hn hpn
  have hn3 : 3 ≤ n := by have := hp.two_le; omega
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
  have hbij := p245a_torsion_bij (PiH hr d0 D hD) (PiH_surj hr d0 D hD) p r m hp (Nat.pos_of_ne_zero hr)
    (pS' hp D) (PiH_ker hp hr d0 D hD) hm0 hcop
  haveI : Fintype (QuadraticAlgebra (ZMod p) d0 0) := Fintype.ofFinite _
  -- Step A
  have hA : Nat.card {α : QuadraticAlgebra (ZMod (p ^ r)) D 0 // α ^ m = 1 ∧ α ^ n = star α ∧ piR hr α.im ≠ 0} =
      Nat.card {y : QuadraticAlgebra (ZMod p) d0 0 // y ^ m = 1 ∧ y ^ n = star y ∧ y.im ≠ 0} := by
    apply Nat.card_congr
    refine Equiv.ofBijective (fun α => ⟨PiH hr d0 D hD α.1, ?_⟩) ⟨?_, ?_⟩
    · obtain ⟨h1, h2, h3⟩ := α.2
      refine ⟨by rw [← map_pow, h1, map_one], ?_, ?_⟩
      · rw [← map_pow, h2, PiH_star]
      · rw [PiH_im]; exact h3
    · intro α α' h
      have h' : PiH hr d0 D hD α.1 = PiH hr d0 D hD α'.1 := congrArg Subtype.val h
      exact Subtype.ext (hbij.injOn (show α.1 ∈ {x | x ^ m = 1} from α.2.1)
        (show α'.1 ∈ {x | x ^ m = 1} from α'.2.1) h')
    · intro y
      obtain ⟨α, hα, hαy⟩ := hbij.surjOn (show y.1 ∈ {z : QuadraticAlgebra (ZMod p) d0 0 | z ^ m = 1} from y.2.1)
      have hα1 : α ^ m = 1 := hα
      have hstar : α ^ n = star α := by
        apply hbij.injOn (show α ^ n ∈ {x | x ^ m = 1} by
              show (α ^ n) ^ m = 1
              rw [← pow_mul, mul_comm, pow_mul, hα1, one_pow])
          (show star α ∈ {x | x ^ m = 1} by
              show (star α) ^ m = 1
              rw [← star_pow, hα1, star_one])
        rw [map_pow, PiH_star, hαy, y.2.2.1]
      refine ⟨⟨α, hα1, hstar, ?_⟩, Subtype.ext hαy⟩
      have := y.2.2.2
      rw [← hαy, PiH_im] at this
      exact this
  rw [hA, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hfc := p245a_field_count (k := QuadraticAlgebra (ZMod p) d0 0) (n - p)
  rw [cardK] at hfc
  have hTcard : (Finset.univ.filter fun y : QuadraticAlgebra (ZMod p) d0 0 => y ≠ 0 ∧ y ^ (n - p) = 1).card =
      Nat.gcd (p ^ 2 - 1) (n - p) := by
    rw [← hfc, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h1 := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun y : QuadraticAlgebra (ZMod p) d0 0 => y ≠ 0 ∧ y ^ (n - p) = 1)
    (fun y => y.im ≠ 0)
  rw [Finset.filter_filter, Finset.filter_filter, hTcard] at h1
  have hQ : (Finset.univ.filter fun y : QuadraticAlgebra (ZMod p) d0 0 => y ^ m = 1 ∧ y ^ n = star y ∧ y.im ≠ 0) =
      Finset.univ.filter fun y : QuadraticAlgebra (ZMod p) d0 0 => (y ≠ 0 ∧ y ^ (n - p) = 1) ∧ y.im ≠ 0 := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2, h3⟩
      have hy0 : y ≠ 0 := by
        rintro rfl; rw [zero_pow hm0.ne'] at h1; exact zero_ne_one h1
      refine ⟨⟨hy0, ?_⟩, h3⟩
      rw [← star_eq_pow d0 hp2 hd0 y] at h2
      have : y ^ p * y ^ (n - p) = y ^ p * 1 := by rw [← pow_add, Nat.add_sub_cancel' hpn', h2, mul_one]
      exact mul_left_cancel₀ (pow_ne_zero _ hy0) this
    · rintro ⟨⟨hy0, h1⟩, h3⟩
      refine ⟨?_, ?_, h3⟩
      · have hF : y ^ (p ^ 2 - 1) = 1 := by
          have := FiniteField.pow_card_sub_one_eq_one y hy0
          rwa [Fintype.card_eq_nat_card, cardK] at this
        have e : n ^ 2 = (n - p) * (n + p) + p ^ 2 := by
          obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hpn'
          simp only [Nat.add_sub_cancel_left]; ring
        have hp1 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ hp.pos
        have : m = (n - p) * (n + p) + (p ^ 2 - 1) := by rw [hm]; omega
        rw [this, pow_add, pow_mul, h1, one_pow, one_mul, hF]
      · rw [← star_eq_pow d0 hp2 hd0 y, ← Nat.add_sub_cancel' hpn', pow_add, h1, mul_one]
  have hT0 : (Finset.univ.filter fun y : QuadraticAlgebra (ZMod p) d0 0 =>
      (y ≠ 0 ∧ y ^ (n - p) = 1) ∧ ¬ (y.im ≠ 0)).card = Nat.gcd (p - 1) (n - p) := by
    have h2 := p245a_field_count (k := ZMod p) (n - p)
    rw [Nat.card_zmod] at h2
    rw [← h2, Nat.card_eq_fintype_card, Fintype.card_subtype]
    symm
    apply Finset.card_bij (fun z _ => (⟨z, 0⟩ : QuadraticAlgebra (ZMod p) d0 0))
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      refine ⟨⟨?_, ?_⟩, by simp⟩
      · intro h0
        have := congrArg QuadraticAlgebra.re h0
        simp at this
        exact hz.1 this
      · have := QuadraticAlgebra.C_pow (a := d0) (b := (0 : ZMod p)) (n - p) z
        have h3 : (⟨z, 0⟩ : QuadraticAlgebra (ZMod p) d0 0) ^ (n - p) = ⟨z ^ (n - p), 0⟩ := this.symm
        rw [h3, hz.2]; rfl
    · intro z _ z' _ h
      exact congrArg QuadraticAlgebra.re h
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      obtain ⟨⟨hy0, hy1⟩, hy2⟩ := hy
      have hyim : y.im = 0 := not_not.1 hy2
      have hyeq : y = ⟨y.re, 0⟩ := by ext <;> simp [hyim]
      refine ⟨y.re, ?_, hyeq.symm⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · intro h0; apply hy0; rw [hyeq, h0]; rfl
      · have := QuadraticAlgebra.C_pow (a := d0) (b := (0 : ZMod p)) (n - p) y.re
        have h3 : (⟨y.re, 0⟩ : QuadraticAlgebra (ZMod p) d0 0) ^ (n - p) = ⟨y.re ^ (n - p), 0⟩ := this.symm
        rw [hyeq] at hy1
        rw [h3] at hy1
        exact congrArg QuadraticAlgebra.re hy1
  rw [hQ]
  have hg : Nat.gcd (n - 1) (p - 1) = Nat.gcd (p - 1) (n - p) := by
    have : n - 1 = (n - p) + (p - 1) := by have := hp.two_le; omega
    rw [this, Nat.gcd_add_self_left, Nat.gcd_comm]
  rw [hg]
  have e1 : (fun y : QuadraticAlgebra (ZMod p) d0 0 => ¬ (y.im ≠ 0)) = (fun y => ¬ y.im ≠ 0) := rfl
  omega

end InertAux

open L2MinusVanishing InertAux in
theorem _root_.P2MRelease.sol_L2MinusVanishing_p245a_inert_omega (p r n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hr : r ≠ 0) (hn : 0 < n) (hpn : p ∣ n)
    (d0 : ZMod p) (hd0 : ¬ IsSquare d0) (D : ZMod (p ^ r))
    (hD : ZMod.castHom (dvd_pow_self p hr) (ZMod p) D = d0) :
    Nat.card {α : QuadraticAlgebra (ZMod (p ^ r)) D 0 // α ^ (n ^ 2 - 1) = 1 ∧ α ^ n = star α ∧
        ZMod.castHom (dvd_pow_self p hr) (ZMod p) α.im ≠ 0} + Nat.gcd (n - 1) (p - 1) =
      Nat.gcd (p ^ 2 - 1) (n - p) :=
  omega_card hp2 hr hn hpn d0 hd0 D hD
