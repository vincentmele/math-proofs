/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `WilliamsVariants.qtwo_iff_quadratic_orders`, Prove2Me theorem fce6a402-6c8c-56b7-b966-ddff72dbf391
  https://prove2.me/theorems/fce6a402-6c8c-56b7-b966-ddff72dbf391
Submission 05a1d211-e978-4bc9-880f-0b25c0259b89 by vincentmele,
  submitted 2026-12-24 20:11 UTC, accepted 2026-12-24 20:12 UTC.
Statement by vincentmele, published 2026-12-24 16:50 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-24 20:12 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_WilliamsVariants_qtwo_iff_quadratic_orders`;
  10 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_WilliamsVariants



open Polynomial

namespace P211qQ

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


/-- A root `w` of `x² - a x + b` with `a, b` fixed by Frobenius has `w ^ p = w` or `w ^ p = a - w`. -/
private lemma frob_root {p : ℕ} [hp : Fact p.Prime] {K : Type*} [Field K] [CharP K p]
    (a b : K) (ha : a ^ p = a) (hb : b ^ p = b) (w : K) (hw : w ^ 2 - a * w + b = 0) :
    w ^ p = w ∨ w ^ p = a - w := by
  have hu : (w ^ p) ^ 2 - a * w ^ p + b = 0 := by
    have : (w ^ 2 - a * w + b) ^ p = (w ^ p) ^ 2 - a * w ^ p + b := by
      rw [add_pow_char, sub_pow_char, mul_pow, ← pow_mul, mul_comm 2 p, pow_mul, ha, hb]
    rw [← this, hw, zero_pow hp.out.ne_zero]
  have hfac : (w ^ p - w) * (w ^ p + w - a) = 0 := by linear_combination hu - hw
  rcases mul_eq_zero.mp hfac with h | h
  · left; exact sub_eq_zero.mp h
  · right; linear_combination h

/-- Frobenius and evaluation of a polynomial with coefficients in `ZMod p`. -/
private lemma frob_eval (p : ℕ) [Fact p.Prime] {K : Type*} [Field K] [CharP K p] [Algebra (ZMod p) K] (g : (ZMod p)[X]) (x : K) :
    (eval x (g.map (algebraMap (ZMod p) K))) ^ p = eval (x ^ p) (g.map (algebraMap (ZMod p) K)) := by
  have h1 : (g.map (algebraMap (ZMod p) K)) ^ p = expand K p (g.map (algebraMap (ZMod p) K)) := by
    rw [← Polynomial.map_pow, ← ZMod.expand_card, Polynomial.map_expand]
  calc (eval x (g.map (algebraMap (ZMod p) K))) ^ p
      = eval x ((g.map (algebraMap (ZMod p) K)) ^ p) := (eval_pow _).symm
    _ = eval x (expand K p (g.map (algebraMap (ZMod p) K))) := by rw [h1]
    _ = eval (x ^ p) (g.map (algebraMap (ZMod p) K)) := expand_eval p _ x

/-- Over `ZMod p`, with non-zero discriminant, `x² - P x + Q` divides `g ^ N - g` when
`N ≡ 1 (mod p² - 1)`. -/
private lemma dvd_pow_sub_self (p : ℕ) [hp : Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K]
    [Algebra (ZMod p) K] (P Q : ZMod p) (hD : P ^ 2 - 4 * Q ≠ 0)
    (N : ℕ) (hN : ∃ k, N = 1 + k * (p ^ 2 - 1)) (g : (ZMod p)[X]) :
    (X ^ 2 - C P * X + C Q : (ZMod p)[X]) ∣ g ^ N - g := by
  obtain ⟨k, hk⟩ := hN
  have hmon : (X ^ 2 - C P * X + C Q : (ZMod p)[X]).Monic := by monicity!
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  set a : K := algebraMap (ZMod p) K P with ha_def
  set b : K := algebraMap (ZMod p) K Q with hb_def
  have ha : a ^ p = a := by rw [ha_def, ← map_pow, ZMod.pow_card]
  have hb : b ^ p = b := by rw [hb_def, ← map_pow, ZMod.pow_card]
  have hDK : a ^ 2 - 4 * b ≠ 0 := by
    intro h
    apply hD
    have h2 : algebraMap (ZMod p) K (P ^ 2 - 4 * Q) = 0 := by
      rw [map_sub, map_pow, map_mul, map_ofNat]; exact h
    exact (map_eq_zero _).mp h2
  have hdeg : (X ^ 2 - C a * X + C b : K[X]).degree ≠ 0 := by
    have : (X ^ 2 - C a * X + C b : K[X]).degree = 2 := by compute_degree!
    rw [this]; norm_num
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root _ hdeg
  have hz' : z ^ 2 - a * z + b = 0 := by simpa [IsRoot] using hz
  have hz2 : (a - z) ^ 2 - a * (a - z) + b = 0 := by linear_combination hz'
  have hne : z ≠ a - z := by
    intro h
    have ha2 : a = 2 * z := by linear_combination -h
    exact hDK (by linear_combination (a - 2 * z) * ha2 - 4 * hz')
  have hroot : ∀ w : K, w ^ 2 - a * w + b = 0 → ((g ^ N - g).map (algebraMap (ZMod p) K)).IsRoot w := by
    intro w hw
    have hw2 : w ^ (p ^ 2) = w := by
      rcases frob_root a b ha hb w hw with h | h
      · rw [sq p, pow_mul, h, h]
      · rw [sq p, pow_mul, h, sub_pow_char, ha, h]; ring
    have hy : (eval w (g.map (algebraMap (ZMod p) K))) ^ (p ^ 2) = eval w (g.map (algebraMap (ZMod p) K)) := by
      rw [sq p, pow_mul, frob_eval p g w, frob_eval p g (w ^ p), ← pow_mul, ← sq p, hw2]
    have hy' : (eval w (g.map (algebraMap (ZMod p) K))) ^ N = eval w (g.map (algebraMap (ZMod p) K)) := by
      have := pow_eq_of_frob 1 (p ^ 2) k le_rfl (Nat.one_le_pow _ _ hp.out.pos) (eval w (g.map (algebraMap (ZMod p) K))) hy
      rw [hk]
      simpa using this
    have hm : (g ^ N - g).map (algebraMap (ZMod p) K) = (g.map (algebraMap (ZMod p) K)) ^ N - g.map (algebraMap (ZMod p) K) := by simp
    rw [IsRoot, hm, eval_sub, eval_pow, hy', sub_self]
  have hdvdK := quad_dvd a b z hz' hne _ (hroot z hz') (hroot (a - z) hz2)
  have hmap : (X ^ 2 - C P * X + C Q : (ZMod p)[X]).map (algebraMap (ZMod p) K) = X ^ 2 - C a * X + C b := by
    simp [ha_def, hb_def]
  rw [← hmap, Polynomial.map_dvd_map (algebraMap (ZMod p) K) (algebraMap (ZMod p) K).injective hmon] at hdvdK
  exact hdvdK

/-- The direction `IsQTwo → Carmichael in every quadratic order`. -/
private theorem forward (n : ℕ) (hsq : Squarefree n) (hq : ∀ p ∈ n.primeFactors, (p ^ 2 - 1) ∣ (n ^ 2 - 1))
    (P Q : ℤ) (hcop : IsCoprime (P ^ 2 - 4 * Q) (n : ℤ))
    (α : AdjoinRoot (WilliamsVariants.quadPoly n P Q)) : α ^ (n ^ 2) = α := by
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective α
  rw [show (AdjoinRoot.mk (WilliamsVariants.quadPoly n P Q) g) ^ (n ^ 2) =
      AdjoinRoot.mk (WilliamsVariants.quadPoly n P Q) (g ^ (n ^ 2)) from (map_pow _ _ _).symm,
    AdjoinRoot.mk_eq_mk]
  have hmon : (WilliamsVariants.quadPoly n P Q).Monic := by
    unfold WilliamsVariants.quadPoly; monicity!
  rw [monic_dvd_squarefree_iff hsq hmon]
  intro p hp hpn
  haveI : Fact p.Prime := ⟨hp⟩
  have hn0 : 0 < n := Nat.pos_of_ne_zero hsq.ne_zero
  have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, hn0.ne'⟩
  have hD : (P : ZMod p) ^ 2 - 4 * (Q : ZMod p) ≠ 0 := by
    intro h0
    have h3 : (p : ℤ) ∣ P ^ 2 - 4 * Q := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; exact h0
    have h2 : (p : ℤ) ∣ (n : ℤ) := by exact_mod_cast hpn
    have hu := hcop.isUnit_of_dvd' h3 h2
    have := hp.two_le
    rcases Int.isUnit_iff.mp hu with h | h <;> omega
  have hN : ∃ k, n ^ 2 = 1 + k * (p ^ 2 - 1) := by
    obtain ⟨k, hk⟩ := hq p hmem
    refine ⟨k, ?_⟩
    have h1 : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ hn0
    rw [mul_comm k]
    omega
  have key := dvd_pow_sub_self p (AlgebraicClosure (ZMod p)) (P : ZMod p) (Q : ZMod p) hD (n ^ 2) hN
    (g.map (ZMod.castHom hpn (ZMod p)))
  have e1 : (WilliamsVariants.quadPoly n P Q).map (ZMod.castHom hpn (ZMod p)) =
      X ^ 2 - C (P : ZMod p) * X + C (Q : ZMod p) := by simp [WilliamsVariants.quadPoly]
  rw [e1]
  simpa using key

/-- The converse: a generator of `F_{p²}ˣ` and its minimal polynomial. -/
private theorem backward (n : ℕ) (hsq : Squarefree n)
    (H : ∀ P Q : ℤ, IsCoprime (P ^ 2 - 4 * Q) (n : ℤ) →
      ∀ α : AdjoinRoot (WilliamsVariants.quadPoly n P Q), α ^ (n ^ 2) = α)
    (p : ℕ) (hp : p.Prime) (hpn : p ∣ n) : (p ^ 2 - 1) ∣ (n ^ 2 - 1) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hn0 : 0 < n := Nat.pos_of_ne_zero hsq.ne_zero
  have hp2 := hp.two_le
  -- the field with p ^ 2 elements and a generator of its unit group
  let F := GaloisField p 2
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hord : orderOf g = p ^ 2 - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units, GaloisField.card p 2 two_ne_zero]
  set θ : F := (g : F) with hθdef
  have hθ0 : θ ≠ 0 := g.ne_zero
  have hθ1 : ∀ j : ℕ, θ ^ j = 1 ↔ (p ^ 2 - 1) ∣ j := by
    intro j
    rw [← hord, orderOf_dvd_iff_pow_eq_one, ← Units.val_eq_one, Units.val_pow_eq_pow_val]
  have hθp : θ ^ p ≠ θ := by
    intro h
    have h1 : θ ^ (p - 1) = 1 := by
      have : θ * θ ^ (p - 1) = θ * 1 := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega), h, mul_one]
      exact mul_left_cancel₀ hθ0 this
    have h2 := (hθ1 _).mp h1
    have hpos : 0 < p - 1 := by omega
    have h3 := Nat.le_of_dvd hpos h2
    have h4 : p ^ 2 = p * p := sq p
    have h5 : 2 * p ≤ p * p := Nat.mul_le_mul_right p hp2
    omega
  -- the minimal polynomial of θ over F_p is x² - Pb x + Qb
  have hint : IsIntegral (ZMod p) θ := IsIntegral.of_finite (ZMod p) θ
  have hmonf : (minpoly (ZMod p) θ).Monic := minpoly.monic hint
  have hdeg2 : (minpoly (ZMod p) θ).natDegree = 2 := by
    have hle : (minpoly (ZMod p) θ).natDegree ≤ 2 := by
      have := minpoly.natDegree_le (A := ZMod p) θ
      rwa [GaloisField.finrank p two_ne_zero] at this
    have hpos := minpoly.natDegree_pos hint
    have hne1 : (minpoly (ZMod p) θ).natDegree ≠ 1 := by
      intro h1
      obtain ⟨c, hc⟩ := (minpoly.natDegree_eq_one_iff).mp h1
      apply hθp
      rw [← hc, ← map_pow, ZMod.pow_card]
    omega
  set Pb : ZMod p := -(minpoly (ZMod p) θ).coeff 1 with hPb
  set Qb : ZMod p := (minpoly (ZMod p) θ).coeff 0 with hQb
  have hf : minpoly (ZMod p) θ = X ^ 2 - C Pb * X + C Qb := by
    have h := hmonf.as_sum
    rw [hdeg2] at h
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one,
      pow_one] at h
    simp only [hPb, hQb, C_neg, neg_mul, sub_neg_eq_add]
    linear_combination h
  have hroot : θ ^ 2 - algebraMap (ZMod p) F Pb * θ + algebraMap (ZMod p) F Qb = 0 := by
    have := minpoly.aeval (ZMod p) θ
    rw [hf] at this
    simpa using this
  set a : F := algebraMap (ZMod p) F Pb with ha_def
  set b : F := algebraMap (ZMod p) F Qb with hb_def
  have ha : a ^ p = a := by rw [ha_def, ← map_pow, ZMod.pow_card]
  have hb : b ^ p = b := by rw [hb_def, ← map_pow, ZMod.pow_card]
  have hconj : θ ^ p = a - θ := (frob_root a b ha hb θ hroot).resolve_left hθp
  have hD : Pb ^ 2 - 4 * Qb ≠ 0 := by
    intro h0
    have h1 : a ^ 2 - 4 * b = 0 := by
      have h2 : algebraMap (ZMod p) F (Pb ^ 2 - 4 * Qb) = 0 := by rw [h0, map_zero]
      rw [map_sub, map_pow, map_mul, map_ofNat] at h2
      exact h2
    have h2 : a ^ 2 - 4 * b = (θ - θ ^ p) ^ 2 := by
      rw [hconj]; linear_combination (-4 : F) * hroot
    rw [h2] at h1
    exact hθp (by have := (pow_eq_zero_iff two_ne_zero).mp h1; linear_combination -this)
  -- integers P, Q by the Chinese remainder theorem: P ≡ Pb, Q ≡ Qb (mod p), P ≡ 1, Q ≡ 0 (mod m)
  obtain ⟨m, hm⟩ := hpn
  have hcopm : Nat.Coprime p m := (Nat.squarefree_mul_iff.mp (hm ▸ hsq)).1
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hcopm
  obtain ⟨P0, hP0⟩ : ∃ P0 : ℤ, (P0 : ZMod p) = Pb := ⟨(Pb.val : ℤ), by simp⟩
  obtain ⟨Q0, hQ0⟩ : ∃ Q0 : ℤ, (Q0 : ZMod p) = Qb := ⟨(Qb.val : ℤ), by simp⟩
  obtain ⟨P, hP⟩ : ∃ P : ℤ, P = P0 * (v * m) + u * p := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℤ, Q = Q0 * (v * m) := ⟨_, rfl⟩
  have hvm : (v : ZMod p) * (m : ZMod p) = 1 := by
    have := congrArg (Int.cast : ℤ → ZMod p) huv
    push_cast at this
    simpa [ZMod.natCast_self] using this
  have hPp : (P : ZMod p) = Pb := by
    rw [hP]; push_cast; rw [hP0, hvm, ZMod.natCast_self]; ring
  have hQp : (Q : ZMod p) = Qb := by
    rw [hQ]; push_cast; rw [hQ0, hvm]; ring
  have hDp : IsCoprime (P ^ 2 - 4 * Q) (p : ℤ) := by
    have hnd : ¬ (p : ℤ) ∣ P ^ 2 - 4 * Q := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [hPp, hQp]
      exact hD
    exact ((Nat.prime_iff_prime_int.mp hp).irreducible.coprime_iff_not_dvd.mpr hnd).symm
  have hDm : IsCoprime (P ^ 2 - 4 * Q) (m : ℤ) := by
    refine ⟨1, -(2 * ((P0 - 1) * v) + ((P0 - 1) * v) ^ 2 * m - 4 * Q0 * v), ?_⟩
    rw [hP, hQ]
    linear_combination (2 * P0 * (v * m) + u * p + 1 - v * m) * huv
  have hcop : IsCoprime (P ^ 2 - 4 * Q) (n : ℤ) := by
    rw [hm]; push_cast
    exact hDp.mul_right hDm
  -- apply the hypothesis to the root of x² - P x + Q
  have hH := H P Q hcop (AdjoinRoot.root (WilliamsVariants.quadPoly n P Q))
  have hH' : AdjoinRoot.mk (WilliamsVariants.quadPoly n P Q) (X ^ (n ^ 2)) =
      AdjoinRoot.mk (WilliamsVariants.quadPoly n P Q) X := by
    rw [map_pow, AdjoinRoot.mk_X]; exact hH
  have hH2 := AdjoinRoot.mk_eq_mk.mp hH'
  have hdvd := Polynomial.map_dvd (ZMod.castHom (Dvd.intro m hm.symm) (ZMod p)) hH2
  have e1 : (WilliamsVariants.quadPoly n P Q).map (ZMod.castHom (Dvd.intro m hm.symm) (ZMod p)) =
      minpoly (ZMod p) θ := by
    rw [hf, ← hPp, ← hQp]; simp [WilliamsVariants.quadPoly]
  rw [e1] at hdvd
  have hev := Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero hdvd (minpoly.aeval (ZMod p) θ)
  have hθn : θ ^ (n ^ 2) = θ := by simpa [sub_eq_zero] using hev
  have h1 : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ hn0
  have : θ ^ (n ^ 2 - 1) = 1 := by
    have : θ * θ ^ (n ^ 2 - 1) = θ * 1 := by
      rw [← pow_succ', Nat.sub_add_cancel h1, hθn, mul_one]
    exact mul_left_cancel₀ hθ0 this
  exact (hθ1 _).mp this

end P211qQ

open WilliamsVariants Polynomial in
theorem _root_.P2MRelease.sol_WilliamsVariants_qtwo_iff_quadratic_orders (n : ℕ) (hsq : Squarefree n) (h1 : 1 < n) (hnp : ¬ n.Prime) :
    IsQTwo n ↔ ∀ P Q : ℤ, IsCoprime (P ^ 2 - 4 * Q) (n : ℤ) →
      ∀ α : AdjoinRoot (quadPoly n P Q), α ^ (n ^ 2) = α := by
  constructor
  · intro hq P Q hcop α
    exact P211qQ.forward n hsq hq.2.2.2 P Q hcop α
  · intro H
    exact ⟨hsq, h1, hnp, fun p hp => P211qQ.backward n hsq H p
      (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)⟩
