/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246w_class`, Prove2Me theorem 61be5c7f-0258-5deb-9240-c11652b3563e
  https://prove2.me/theorems/61be5c7f-0258-5deb-9240-c11652b3563e
Submission d2dc4774-52cc-42d2-8030-f6df7e831148 by vincentmele,
  submitted 2026-12-29 20:40 UTC, accepted 2026-12-29 20:41 UTC.
Statement by vincentmele, published 2026-12-29 20:39 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-29 20:41 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246w_class`;
  9 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3

namespace P257E2W1
open LarsenShiftedCarmichael

private lemma carLam_eq {n : ℕ} (hn : n ≠ 0) : carLam n = ArithmeticFunction.carmichael n :=
  (ArithmeticFunction.carmichael_eq_exponent hn).symm

private lemma carLam_pos {n : ℕ} (hn : n ≠ 0) : 0 < carLam n := by
  have : NeZero n := ⟨hn⟩
  unfold carLam
  exact Monoid.exponent_pos.2 Monoid.ExponentExists.of_finite

private lemma carLam_dvd_totient {n : ℕ} (hn : n ≠ 0) : carLam n ∣ Nat.totient n := by
  rw [carLam_eq hn]; exact ArithmeticFunction.carmichael_dvd_totient n

private lemma modEq_lcm {a b : ℤ} {m n : ℕ} (h1 : a ≡ b [ZMOD m]) (h2 : a ≡ b [ZMOD n]) :
    a ≡ b [ZMOD (Nat.lcm m n : ℕ)] := by
  rw [Int.modEq_iff_dvd] at *
  have h1' := Int.natCast_dvd.1 h1
  have h2' := Int.natCast_dvd.1 h2
  exact Int.natCast_dvd.2 (Nat.lcm_dvd h1' h2')

private lemma gcd_lcm_dvd {a b m : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hm : m ≠ 0) :
    Nat.gcd (Nat.lcm a b) m ∣ Nat.lcm (Nat.gcd a m) (Nat.gcd b m) := by
  have hl : Nat.lcm a b ≠ 0 := Nat.lcm_ne_zero ha hb
  have hga : Nat.gcd a m ≠ 0 := by positivity
  have hgb : Nat.gcd b m ≠ 0 := by positivity
  rw [← Nat.factorization_le_iff_dvd (by positivity) (Nat.lcm_ne_zero hga hgb),
    Nat.factorization_gcd hl hm, Nat.factorization_lcm ha hb, Nat.factorization_lcm hga hgb,
    Nat.factorization_gcd ha hm, Nat.factorization_gcd hb hm]
  rw [Finsupp.le_def]; intro x
  simp only [Finsupp.inf_apply, Finsupp.sup_apply]
  omega

private lemma crt_int (n k : ℕ) (x y : ℤ) (h : x ≡ y [ZMOD (Nat.gcd n k : ℕ)]) :
    ∃ a : ℤ, a ≡ x [ZMOD n] ∧ a ≡ y [ZMOD k] := by
  obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.1 h
  have hb := Int.gcd_eq_gcd_ab (n : ℤ) (k : ℤ)
  have hg : Int.gcd (n : ℤ) (k : ℤ) = Nat.gcd n k := Int.gcd_natCast_natCast n k
  rw [hg] at hb
  refine ⟨x + n * (Int.gcdA n k * c), ?_, ?_⟩
  · exact Int.modEq_iff_dvd.2 ⟨-(Int.gcdA n k * c), by ring⟩
  · exact Int.modEq_iff_dvd.2 ⟨Int.gcdB n k * c, by linear_combination hc + c * hb⟩

private lemma iscop_congr {x y n : ℤ} (h : x ≡ y [ZMOD n]) (hy : IsCoprime y n) : IsCoprime x n := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.1 h
  obtain ⟨u, v, huv⟩ := hy
  exact ⟨u, v + u * k, by linear_combination huv - u * hk⟩

private lemma g_facts {m : ℕ} (hm : 0 < m) {r : ℤ} (hr : IsCompatible r m) :
    0 < Int.gcd r m ∧ Int.gcd r m ∣ m ∧ ((Int.gcd r m : ℕ) : ℤ) ∣ r ∧ Odd (Int.gcd r m) ∧
      Squarefree (Int.gcd r m) ∧ Nat.Coprime (Int.gcd r m) (Nat.totient (Int.gcd r m)) ∧
      Nat.Coprime (Int.gcd r m) (carLam (Int.gcd r m)) := by
  have h1 := hr.1
  have hgm : Int.gcd r m ∣ m := Int.natCast_dvd_natCast.1 (Int.gcd_dvd_right r m)
  have hgpos : 0 < Int.gcd r m := Int.gcd_pos_of_ne_zero_right r (by exact_mod_cast hm.ne')
  set g := Int.gcd r m with hg
  have hcop : Nat.Coprime g (2 * Nat.totient g) := h1
  have hcop2 : Nat.Coprime g (Nat.totient g) := Nat.Coprime.coprime_dvd_right (dvd_mul_left _ 2) hcop
  refine ⟨hgpos, hgm, Int.gcd_dvd_left r m, ?_, ?_, hcop2, ?_⟩
  · by_contra hev
    have h2 : 2 ∣ g := by
      rcases Nat.even_or_odd g with he | ho
      · exact even_iff_two_dvd.1 he
      · exact absurd ho hev
    have : 2 ∣ Nat.gcd g (2 * Nat.totient g) := Nat.dvd_gcd h2 (dvd_mul_right 2 _)
    rw [h1] at this; omega
  · rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hpp
    obtain ⟨k, hk⟩ := hpp
    have hpg : p ∣ g := ⟨p * k, by rw [hk]; ring⟩
    have hpn : p ∣ p * k := dvd_mul_right p k
    have h3 : Nat.totient (p * (p * k)) = p * Nat.totient (p * k) :=
      Nat.totient_mul_of_prime_of_dvd hp hpn
    have h4 : p ∣ Nat.totient g := by
      have : g = p * (p * k) := by rw [hk]; ring
      rw [this, h3]; exact dvd_mul_right _ _
    have := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left hpg (Nat.Coprime.coprime_dvd_right h4 hcop2)) (dvd_refl p)
    exact hp.one_lt.ne' this
  · exact Nat.Coprime.coprime_dvd_right (carLam_dvd_totient hgpos.ne') hcop2

private theorem class_proof (m : ℕ) (hm : 0 < m) (r : ℤ) (hr : IsCompatible r m) (t : ℤ)
    (ht : PlusMinusOne12 t) (h1 : Mod12First r m t) (h2 : Mod12Second r m t) :
    ∃ (q : ℕ) (a : ℤ), 0 < q ∧ m / Int.gcd r m ∣ q ∧ carLam (Int.gcd r m) ∣ q ∧
      Int.gcd a q = 1 ∧ (∃ n : ℤ, n ≡ a [ZMOD q] ∧ PlusMinusOne12 n) ∧
      a ≡ r / (Int.gcd r m : ℤ) [ZMOD ((m / Int.gcd r m : ℕ) : ℤ)] ∧
      a * (Int.gcd r m : ℤ) ≡ 1 [ZMOD (carLam (Int.gcd r m) : ℕ)] := by
  obtain ⟨hgpos, hgm, hgr, hodd, hsqf, hcop, hcopL⟩ := g_facts hm hr
  have hcompat2 := hr.2.1
  have hgg := Int.gcd_div_gcd_div_gcd (i := r) (j := (m : ℤ)) (by simpa using hgpos)
  unfold Mod12First at h1
  unfold Mod12Second at h2
  set g := Int.gcd r m with hg
  set A := m / g with hA
  set B := carLam g with hB
  have hApos : 0 < A := Nat.div_pos (Nat.le_of_dvd hm hgm) hgpos
  have hBpos : 0 < B := carLam_pos hgpos.ne'
  have hgB : IsCoprime (g : ℤ) (B : ℤ) := Nat.isCoprime_iff_coprime.2 hcopL
  obtain ⟨u, v, huv⟩ := hgB
  have hdvdA : (Nat.gcd A B) ∣ A := Nat.gcd_dvd_left A B
  have hdvdB : (Nat.gcd A B) ∣ B := Nat.gcd_dvd_right A B
  have hAm : A ∣ m := Nat.div_dvd_of_dvd hgm
  have hd : (r / (g : ℤ)) ≡ u [ZMOD (Nat.gcd A B : ℕ)] := by
    have hdh : Nat.gcd A B ∣ Nat.gcd B m := Nat.dvd_gcd hdvdB (dvd_trans hdvdA hAm)
    have hr1 : ((Nat.gcd A B : ℕ) : ℤ) ∣ r - 1 :=
      dvd_trans (Int.natCast_dvd_natCast.2 hdh) hcompat2
    have hdB : ((Nat.gcd A B : ℕ) : ℤ) ∣ (B : ℤ) := Int.natCast_dvd_natCast.2 hdvdB
    have hcopd : IsCoprime ((Nat.gcd A B : ℕ) : ℤ) (g : ℤ) :=
      (IsCoprime.of_isCoprime_of_dvd_right (show IsCoprime (g : ℤ) (B : ℤ) from ⟨u, v, huv⟩) hdB).symm
    have hmul : (g : ℤ) * (r / (g : ℤ)) = r := Int.mul_ediv_cancel' hgr
    refine Int.modEq_iff_dvd.2 ?_
    apply hcopd.dvd_of_dvd_mul_right
    have e : (u - r / (g : ℤ)) * (g : ℤ) = (1 - r) - v * (B : ℤ) := by
      linear_combination huv - hmul
    rw [e]
    exact dvd_sub (by simpa using dvd_neg.2 hr1) (dvd_mul_of_dvd_right hdB v)
  obtain ⟨a, haA, haB⟩ := crt_int A B (r / (g : ℤ)) u hd
  have haB' : a * (g : ℤ) ≡ 1 [ZMOD (B : ℤ)] := by
    have : a * (g : ℤ) ≡ u * (g : ℤ) [ZMOD (B : ℤ)] := haB.mul_right _
    refine this.trans ?_
    exact Int.modEq_iff_dvd.2 ⟨v, by linear_combination (-1 : ℤ) * huv⟩
  have hA' : ((m / g : ℕ) : ℤ) = (m : ℤ) / (g : ℤ) := Int.natCast_div m g
  have hcopr : IsCoprime (r / (g : ℤ)) (A : ℤ) := by
    rw [hA]; rw [hA']
    exact Int.isCoprime_iff_gcd_eq_one.2 hgg
  have hcopaA : IsCoprime a (A : ℤ) := iscop_congr haA hcopr
  have hcopaB : IsCoprime a (B : ℤ) := by
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.1 haB'
    exact ⟨(g : ℤ), k, by linear_combination (-1 : ℤ) * hk⟩
  have hqpos : 0 < Nat.lcm A B := Nat.pos_of_ne_zero (Nat.lcm_ne_zero hApos.ne' hBpos.ne')
  have hcopq : IsCoprime a ((Nat.lcm A B : ℕ) : ℤ) :=
    IsCoprime.of_isCoprime_of_dvd_right (hcopaA.mul_right hcopaB)
      (by exact_mod_cast Nat.lcm_dvd (dvd_mul_right A B) (dvd_mul_left B A))
  have e1 : a ≡ t [ZMOD (Nat.gcd A 12 : ℕ)] :=
    (Int.ModEq.of_dvd (by exact_mod_cast Nat.gcd_dvd_left A 12) haA).trans h1.symm
  have e2 : a ≡ t [ZMOD (Nat.gcd B 12 : ℕ)] := by
    have hd2B : ((Nat.gcd B 12 : ℕ) : ℤ) ∣ (B : ℤ) := by exact_mod_cast Nat.gcd_dvd_left B 12
    have h3 : a * (g : ℤ) ≡ 1 [ZMOD (Nat.gcd B 12 : ℕ)] := Int.ModEq.of_dvd hd2B haB'
    have h4 : a * (g : ℤ) ≡ t * (g : ℤ) [ZMOD (Nat.gcd B 12 : ℕ)] := h3.trans h2.symm
    have hcop3 : IsCoprime ((Nat.gcd B 12 : ℕ) : ℤ) (g : ℤ) :=
      (IsCoprime.of_isCoprime_of_dvd_right (show IsCoprime (g : ℤ) (B : ℤ) from ⟨u, v, huv⟩) hd2B).symm
    refine Int.modEq_iff_dvd.2 ?_
    apply hcop3.dvd_of_dvd_mul_right
    have h5 := Int.modEq_iff_dvd.1 h4
    rw [show (t - a) * (g : ℤ) = t * (g : ℤ) - a * (g : ℤ) by ring]
    exact h5
  have e3 : a ≡ t [ZMOD (Nat.lcm (Nat.gcd A 12) (Nat.gcd B 12) : ℕ)] := modEq_lcm e1 e2
  have e4 : a ≡ t [ZMOD (Nat.gcd (Nat.lcm A B) 12 : ℕ)] :=
    Int.ModEq.of_dvd (by exact_mod_cast gcd_lcm_dvd hApos.ne' hBpos.ne' (by norm_num : (12 : ℕ) ≠ 0)) e3
  obtain ⟨n, hn1, hn2⟩ := crt_int (Nat.lcm A B) 12 a t e4
  have hn2' : n ≡ t [ZMOD 12] := by exact_mod_cast hn2
  refine ⟨Nat.lcm A B, a, hqpos, Nat.dvd_lcm_left A B, Nat.dvd_lcm_right A B,
    Int.isCoprime_iff_gcd_eq_one.1 hcopq, ⟨n, hn1, ?_⟩, haA, haB'⟩
  rcases ht with h | h
  · left; exact hn2'.trans h
  · right; exact hn2'.trans h

end P257E2W1

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246w_class (m : ℕ) (hm : 0 < m) (r : ℤ) (hr : LarsenShiftedCarmichael.IsCompatible r m) (t : ℤ)
    (ht : LarsenShiftedCarmichael.PlusMinusOne12 t) (h1 : LarsenShiftedCarmichael.Mod12First r m t)
    (h2 : LarsenShiftedCarmichael.Mod12Second r m t) :
    ∃ (q : ℕ) (a : ℤ), 0 < q ∧ m / Int.gcd r m ∣ q ∧ LarsenShiftedCarmichael.carLam (Int.gcd r m) ∣ q ∧
      Int.gcd a q = 1 ∧ (∃ n : ℤ, n ≡ a [ZMOD q] ∧ LarsenShiftedCarmichael.PlusMinusOne12 n) ∧
      a ≡ r / (Int.gcd r m : ℤ) [ZMOD ((m / Int.gcd r m : ℕ) : ℤ)] ∧
      a * (Int.gcd r m : ℤ) ≡ 1 [ZMOD (LarsenShiftedCarmichael.carLam (Int.gcd r m) : ℕ)] :=
  P257E2W1.class_proof m hm r hr t ht h1 h2
