/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `WilliamsVariants.frobenius_of_inert`, Prove2Me theorem b8922364-f7b3-5cfe-9c29-3c8939d2819f
  https://prove2.me/theorems/b8922364-f7b3-5cfe-9c29-3c8939d2819f
Submission a2954109-4763-4ba1-a3f3-ee90295596bf by vincentmele,
  submitted 2026-12-24 20:10 UTC, accepted 2026-12-24 20:11 UTC.
Statement by vincentmele, published 2026-12-24 16:50 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-24 20:11 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_WilliamsVariants_frobenius_of_inert`;
  11 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_WilliamsVariants
import Theorems.Thm_WilliamsVariants_s_number_properties


open Polynomial

namespace P211qFrob

/-! ### Divisibility over a squarefree modulus is divisibility at every prime factor -/

private lemma zmod_eq_zero_of_forall_prime {n : ℕ} (hn : Squarefree n) (c : ZMod n)
    (H : ∀ p : ℕ, p.Prime → ∀ h : p ∣ n, ZMod.castHom h (ZMod p) c = 0) : c = 0 := by
  haveI : NeZero n := ⟨hn.ne_zero⟩
  by_cases hc : c.val = 0
  · exact (ZMod.val_eq_zero c).mp hc
  have hdvd : n ∣ c.val := by
    rw [← Nat.factorization_prime_le_iff_dvd hn.ne_zero hc]
    intro p hp
    by_cases hpn : p ∣ n
    · have hfac : n.factorization p = 1 := Nat.factorization_eq_one_of_squarefree hn hp hpn
      have hle : 1 ≤ c.val.factorization p := by
        rw [← hp.dvd_iff_one_le_factorization hc]
        have h := H p hp hpn
        rw [ZMod.castHom_apply, ZMod.cast_eq_val] at h
        exact (ZMod.natCast_eq_zero_iff c.val p).mp h
      omega
    · rw [Nat.factorization_eq_zero_of_not_dvd hpn]
      exact Nat.zero_le _
  exact (ZMod.val_eq_zero c).mp (Nat.eq_zero_of_dvd_of_lt hdvd c.val_lt)

private lemma map_eq_zero_of_forall_prime {n : ℕ} (hn : Squarefree n) (r : (ZMod n)[X])
    (H : ∀ p : ℕ, p.Prime → ∀ h : p ∣ n, r.map (ZMod.castHom h (ZMod p)) = 0) : r = 0 := by
  ext k
  rw [Polynomial.coeff_zero]
  refine zmod_eq_zero_of_forall_prime hn (r.coeff k) ?_
  intro p hp h
  have := congrArg (fun s : (ZMod p)[X] => s.coeff k) (H p hp h)
  simpa using this

private theorem monic_dvd_squarefree_iff {n : ℕ} (hn : Squarefree n) {f g : (ZMod n)[X]}
    (hf : f.Monic) :
    f ∣ g ↔ ∀ p : ℕ, p.Prime → ∀ h : p ∣ n,
      f.map (ZMod.castHom h (ZMod p)) ∣ g.map (ZMod.castHom h (ZMod p)) := by
  constructor
  · intro hd p hp h
    exact Polynomial.map_dvd _ hd
  · intro H
    rw [← modByMonic_eq_zero_iff_dvd hf]
    refine map_eq_zero_of_forall_prime hn _ ?_
    intro p hp h
    rw [map_modByMonic _ hf, modByMonic_eq_zero_iff_dvd (hf.map _)]
    exact H p hp h

/-! ### Quadratic polynomials over a field -/

private lemma quad_dvd {K : Type*} [Field K] (a b z : K) (hz : z ^ 2 - a * z + b = 0)
    (hne : z ≠ a - z) (g : K[X]) (h1 : g.IsRoot z) (h2 : g.IsRoot (a - z)) :
    (X ^ 2 - C a * X + C b : K[X]) ∣ g := by
  have hb : b = z * (a - z) := by linear_combination hz
  have hf : (X ^ 2 - C a * X + C b : K[X]) = (X - C z) * (X - C (a - z)) := by
    rw [hb]; simp only [map_mul, map_sub]; ring
  rw [hf]
  have hcop : IsCoprime (X - C z : K[X]) (X - C (a - z)) := by
    apply isCoprime_X_sub_C_of_isUnit_sub
    exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne)
  exact hcop.mul_dvd (dvd_iff_isRoot.mpr h1) (dvd_iff_isRoot.mpr h2)

private lemma pow_eq_of_frob {K : Type*} [CommRing K] (p s k : ℕ) (hp : 1 ≤ p) (hs : 1 ≤ s)
    (w : K) (hw : w ^ s = w) : w ^ (p + k * (s - 1)) = w ^ p := by
  induction k with
  | zero => simp
  | succ j ih =>
    have e : w ^ p * w ^ (s - 1) = w ^ p := by
      rw [← pow_add, show p + (s - 1) = s + (p - 1) by omega, pow_add, hw, ← pow_succ',
        Nat.sub_add_cancel hp]
    rw [add_one_mul, ← add_assoc, pow_add, ih, e]

/-- In characteristic `p`, a root `w` of `x² - a x + b` (with `a, b` fixed by Frobenius and
`a² - 4b` a non-square in the sense of Euler's criterion) satisfies `w ^ n = a - w`. -/
private lemma key_root {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) {K : Type*} [Field K] [CharP K p]
    (a b : K) (ha : a ^ p = a) (hb : b ^ p = b) (hD : (a ^ 2 - 4 * b) ^ (p / 2) = -1)
    (k : ℕ) (w : K) (hw : w ^ 2 - a * w + b = 0) :
    w ^ (p + k * (p ^ 2 - 1)) = a - w := by
  have hp1 : 1 ≤ p := hp.out.one_lt.le
  have hp3 : 3 ≤ p := by have := hp.out.two_le; omega
  have hu : (w ^ p) ^ 2 - a * w ^ p + b = 0 := by
    have : (w ^ 2 - a * w + b) ^ p = (w ^ p) ^ 2 - a * w ^ p + b := by
      rw [add_pow_char, sub_pow_char, mul_pow, ← pow_mul, mul_comm 2 p, pow_mul, ha, hb]
    rw [← this, hw, zero_pow hp.out.ne_zero]
  have hfac : (w ^ p - w) * (w ^ p + w - a) = 0 := by linear_combination hu - hw
  rcases mul_eq_zero.mp hfac with h | h
  · exfalso
    have hwp : w ^ p = w := sub_eq_zero.mp h
    have hs : (2 * w - a) ^ p = 2 * w - a := by
      have e : 2 * w - a = (w + w) - a := by ring
      rw [e, sub_pow_char, add_pow_char, hwp, ha]
    have hs2 : (2 * w - a) ^ 2 = a ^ 2 - 4 * b := by linear_combination 4 * hw
    have hsne : 2 * w - a ≠ 0 := by
      intro h0
      rw [h0] at hs2
      rw [← hs2, zero_pow two_ne_zero, zero_pow (by omega)] at hD
      have : (1 : K) = 0 := by linear_combination hD
      exact one_ne_zero this
    have h1 : (2 * w - a) ^ (p - 1) = 1 := by
      have : (2 * w - a) * (2 * w - a) ^ (p - 1) = (2 * w - a) * 1 := by
        rw [← pow_succ', Nat.sub_add_cancel hp1, hs, mul_one]
      exact mul_left_cancel₀ hsne this
    obtain ⟨r, hr⟩ := hp.out.odd_of_ne_two hp2
    have hr2 : p / 2 = r := by omega
    have h2 : (a ^ 2 - 4 * b) ^ (p / 2) = 1 := by
      rw [← hs2, ← pow_mul, hr2, show 2 * r = p - 1 by omega, h1]
    rw [h2] at hD
    have h22 : ((2 : ℕ) : K) = 0 := by
      have : (2 : K) = 0 := by linear_combination hD
      exact_mod_cast this
    have := (CharP.cast_eq_zero_iff K p 2).mp h22
    have hle := Nat.le_of_dvd (by norm_num) this
    omega
  · have hwp : w ^ p = a - w := by linear_combination h
    have hw2 : w ^ (p ^ 2) = w := by
      rw [sq p, pow_mul, hwp, sub_pow_char, ha, hwp]; ring
    rw [pow_eq_of_frob p (p ^ 2) k hp1 (Nat.one_le_pow _ _ (by omega)) w hw2, hwp]

/-- A nonsquare in the sense of Euler's criterion has no square root. -/
private lemma nonsquare {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (x y : ZMod p)
    (hx : x ^ (p / 2) = -1) : y ^ 2 ≠ x := by
  intro h
  rw [← h, ← pow_mul] at hx
  obtain ⟨r, hr⟩ := hp.out.odd_of_ne_two hp2
  have hr2 : 2 * (p / 2) = p - 1 := by omega
  rw [hr2] at hx
  have hp3 : 3 ≤ p := by have := hp.out.two_le; omega
  haveI : Fact (2 < p) := ⟨by omega⟩
  by_cases hy : y = 0
  · rw [hy, zero_pow (by omega)] at hx
    have : (1 : ZMod p) = 0 := by linear_combination hx
    exact one_ne_zero this
  · rw [ZMod.pow_card_sub_one_eq_one hy] at hx
    exact ZMod.neg_one_ne_one hx.symm

/-- Euler's criterion for the discriminant, from the Jacobi symbol at a prime. -/
private lemma euler_of_jacobi (p : ℕ) [hp : Fact p.Prime] (P Q : ℤ)
    (hD : jacobiSym (P ^ 2 - 4 * Q) p = -1) :
    ((P : ZMod p) ^ 2 - 4 * (Q : ZMod p)) ^ (p / 2) = -1 := by
  have hleg : legendreSym p (P ^ 2 - 4 * Q) = -1 :=
    (jacobiSym.legendreSym.to_jacobiSym p (P ^ 2 - 4 * Q)).trans hD
  have := legendreSym.eq_pow p (P ^ 2 - 4 * Q)
  rw [hleg] at this
  push_cast at this
  exact this.symm

/-- The prime-by-prime step: `x² - Px + Q` divides `x ^ n - (P - x)` modulo `p`, when
`n = p + k (p² - 1)` and the discriminant is a non-residue. -/
private lemma frob_prime (p k : ℕ) [hp : Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K]
    [Algebra (ZMod p) K] (hp2 : p ≠ 2) (P Q : ℤ)
    (hD : jacobiSym (P ^ 2 - 4 * Q) p = -1) :
    (X ^ 2 - C (P : ZMod p) * X + C (Q : ZMod p) : (ZMod p)[X]) ∣
      X ^ (p + k * (p ^ 2 - 1)) - (C (P : ZMod p) - X) := by
  have heul := euler_of_jacobi p P Q hD
  have hmon : (X ^ 2 - C (P : ZMod p) * X + C (Q : ZMod p) : (ZMod p)[X]).Monic := by
    monicity!
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  have ha : (algebraMap (ZMod p) K (P : ZMod p)) ^ p = algebraMap (ZMod p) K (P : ZMod p) := by
    rw [← map_pow, ZMod.pow_card]
  have hb : (algebraMap (ZMod p) K (Q : ZMod p)) ^ p = algebraMap (ZMod p) K (Q : ZMod p) := by
    rw [← map_pow, ZMod.pow_card]
  have hDK : ((algebraMap (ZMod p) K (P : ZMod p)) ^ 2 - 4 * algebraMap (ZMod p) K (Q : ZMod p)) ^ (p / 2) = -1 := by
    have h := congrArg (algebraMap (ZMod p) K) heul
    simp only [map_pow, map_sub, map_mul, map_neg, map_one, map_ofNat] at h
    exact h
  set a : K := algebraMap (ZMod p) K (P : ZMod p) with ha_def
  set b : K := algebraMap (ZMod p) K (Q : ZMod p) with hb_def
  have hdeg : (X ^ 2 - C a * X + C b : K[X]).degree ≠ 0 := by
    have : (X ^ 2 - C a * X + C b : K[X]).degree = 2 := by compute_degree!
    rw [this]; norm_num
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root _ hdeg
  have hz' : z ^ 2 - a * z + b = 0 := by simpa [IsRoot] using hz
  have hz2 : (a - z) ^ 2 - a * (a - z) + b = 0 := by linear_combination hz'
  have hne : z ≠ a - z := by
    intro h
    have ha2 : a = 2 * z := by linear_combination -h
    have hD0 : a ^ 2 - 4 * b = 0 := by linear_combination (a - 2 * z) * ha2 - 4 * hz'
    rw [hD0, zero_pow (by have := hp.out.two_le; omega)] at hDK
    have : (1 : K) = 0 := by linear_combination hDK
    exact one_ne_zero this
  have k1 := key_root hp2 a b ha hb hDK k z hz'
  have k2 := key_root hp2 a b ha hb hDK k (a - z) hz2
  have hdvdK := quad_dvd a b z hz' hne (X ^ (p + k * (p ^ 2 - 1)) - (C a - X))
    (by simp only [IsRoot, eval_sub, eval_pow, eval_X, eval_C]; rw [k1, sub_self])
    (by simp only [IsRoot, eval_sub, eval_pow, eval_X, eval_C]; rw [k2, sub_self])
  have hmap : (X ^ 2 - C (P : ZMod p) * X + C (Q : ZMod p) : (ZMod p)[X]).map (algebraMap (ZMod p) K) =
      X ^ 2 - C a * X + C b := by simp [ha_def, hb_def]
  have hmap2 : (X ^ (p + k * (p ^ 2 - 1)) - (C (P : ZMod p) - X) : (ZMod p)[X]).map (algebraMap (ZMod p) K) =
      X ^ (p + k * (p ^ 2 - 1)) - (C a - X) := by simp [ha_def]
  rw [← hmap, ← hmap2] at hdvdK
  exact (Polynomial.map_dvd_map (algebraMap (ZMod p) K) (algebraMap (ZMod p) K).injective hmon).mp hdvdK

/-- The Jacobi symbol of a squarefree number is the product over its prime factors. -/
private lemma jacobi_prod (D : ℤ) (n : ℕ) (hsq : Squarefree n)
    (h : ∀ p ∈ n.primeFactors, jacobiSym D p = -1) :
    jacobiSym D n = (-1) ^ n.primeFactors.card := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h1 : n = 1
    · subst h1; simp
    have hn0 : n ≠ 0 := hsq.ne_zero
    obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd h1
    obtain ⟨m, rfl⟩ := hpn
    obtain ⟨hcop, hsqp, hsqm⟩ := Nat.squarefree_mul_iff.mp hsq
    have hm0 : m ≠ 0 := right_ne_zero_of_mul hn0
    have hlt : m < p * m := by
      have := hp.two_le
      have := Nat.pos_of_ne_zero hm0
      nlinarith
    have hpf : (p * m).primeFactors = insert p m.primeFactors := by
      rw [Nat.primeFactors_mul hp.ne_zero hm0, hp.primeFactors, Finset.insert_eq]
    have hpm : p ∉ m.primeFactors := by
      intro hmem
      exact hp.ne_one (hcop.eq_one_of_dvd (Nat.mem_primeFactors.mp hmem).2.1)
    have hpmem : p ∈ (p * m).primeFactors := by rw [hpf]; exact Finset.mem_insert_self _ _
    have h' : ∀ q ∈ m.primeFactors, jacobiSym D q = -1 := fun q hq =>
      h q (by rw [hpf]; exact Finset.mem_insert_of_mem hq)
    rw [jacobiSym.mul_right' D hp.ne_zero hm0, hpf, Finset.card_insert_of_notMem hpm, pow_succ,
      h p hpmem, ih m hlt hsqm h']
    ring

/-- The gcd statement of the theorem. -/
private lemma gcd_part (n : ℕ) (hodd : Odd n) (hpr : ∀ p ∈ n.primeFactors, p ≠ 2) (P Q : ℤ)
    (h : ∀ p ∈ n.primeFactors, jacobiSym (P ^ 2 - 4 * Q) p = -1) :
    Int.gcd (n : ℤ) (2 * Q * (P ^ 2 - 4 * Q)) = 1 := by
  by_contra hne
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
  have hg1 : (p : ℤ) ∣ (n : ℤ) :=
    (Int.natCast_dvd_natCast.mpr hpd).trans (Int.gcd_dvd_left _ _)
  have hg2 : (p : ℤ) ∣ 2 * Q * (P ^ 2 - 4 * Q) :=
    (Int.natCast_dvd_natCast.mpr hpd).trans (Int.gcd_dvd_right _ _)
  have hpn : p ∣ n := Int.natCast_dvd_natCast.mp hg1
  have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, hodd.pos.ne'⟩
  haveI : Fact p.Prime := ⟨hp⟩
  have hp2 := hpr p hmem
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have heul := euler_of_jacobi p P Q (h p hmem)
  rcases hpz.dvd_or_dvd hg2 with h3 | h3
  · rcases hpz.dvd_or_dvd h3 with h4 | h4
    · have : p ∣ 2 := by exact_mod_cast h4
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
    · have hQ : (Q : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd Q p).mpr h4
      rw [hQ] at heul
      exact (nonsquare hp2 _ (P : ZMod p) heul) (by ring)
  · have hD : ((P ^ 2 - 4 * Q : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h3
    push_cast at hD
    rw [hD, zero_pow (by have := hp.two_le; omega)] at heul
    have : (1 : ZMod p) = 0 := by linear_combination heul
    exact one_ne_zero this

end P211qFrob

open WilliamsVariants Polynomial in
theorem _root_.P2MRelease.sol_WilliamsVariants_frobenius_of_inert (n : ℕ) (hn : IsSNumber n) (P Q : ℤ)
    (h : ∀ p ∈ n.primeFactors, jacobiSym (P ^ 2 - 4 * Q) p = -1) :
    quadPoly n P Q ∣ X ^ n - (C (P : ZMod n) - X) ∧
    jacobiSym (P ^ 2 - 4 * Q) n = -1 ∧
    Int.gcd (n : ℤ) (2 * Q * (P ^ 2 - 4 * Q)) = 1 := by
  obtain ⟨hW, -, -, hcard, -⟩ := s_number_properties n hn
  have hodd : Odd n := hW.1
  have hsq : Squarefree n := hn.1
  have hn0 : 0 < n := hodd.pos
  have hpr : ∀ p ∈ n.primeFactors, p ≠ 2 := by
    intro p hp h2
    subst h2
    have h2n : 2 ∣ n := (Nat.mem_primeFactors.mp hp).2.1
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h2n)
  refine ⟨?_, ?_, P211qFrob.gcd_part n hodd hpr P Q h⟩
  · have hmon : (quadPoly n P Q).Monic := by unfold quadPoly; monicity!
    rw [P211qFrob.monic_dvd_squarefree_iff hsq hmon]
    intro p hp hpn
    haveI : Fact p.Prime := ⟨hp⟩
    have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, hn0.ne'⟩
    obtain ⟨k, hk⟩ := hn.2.2.2 p hmem
    have hle : p ≤ n := Nat.le_of_dvd hn0 hpn
    have hnk : n = p + k * (p ^ 2 - 1) := by
      calc n = p + (n - p) := (Nat.add_sub_cancel' hle).symm
        _ = p + (p ^ 2 - 1) * k := by rw [hk]
        _ = p + k * (p ^ 2 - 1) := by rw [mul_comm]
    have key := P211qFrob.frob_prime p k (AlgebraicClosure (ZMod p)) (hpr p hmem) P Q (h p hmem)
    have e1 : (quadPoly n P Q).map (ZMod.castHom hpn (ZMod p)) =
        X ^ 2 - C (P : ZMod p) * X + C (Q : ZMod p) := by simp [quadPoly]
    have e2 : (X ^ n - (C (P : ZMod n) - X) : (ZMod n)[X]).map (ZMod.castHom hpn (ZMod p)) =
        X ^ n - (C (P : ZMod p) - X) := by simp
    rw [e1, e2, hnk]
    exact key
  · rw [P211qFrob.jacobi_prod _ n hsq h]
    exact hcard.neg_one_pow
