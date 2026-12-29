/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `HigherCarmichael.frobenius_congruence`, Prove2Me theorem 44bb98c1-069a-5077-8b14-ed6f301a5a29
  https://prove2.me/theorems/44bb98c1-069a-5077-8b14-ed6f301a5a29
Submission 065868e9-4655-4f10-9c9c-1dcecc37a22a by vincentmele,
  submitted 2026-12-24 16:43 UTC, accepted 2026-12-24 16:44 UTC.
Statement by vincentmele, published 2026-12-24 16:23 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-24 16:44 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_HigherCarmichael_frobenius_congruence`;
  6 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ABCarmichael
import Definitions.Def_HigherCarmichael
open Real Filter
open scoped Topology
open Polynomial

namespace P210aFrob

/-- root-wise divisibility over an algebraically closed field of char p, separable case -/
private lemma dvd_of_roots {K : Type*} [Field K] [IsAlgClosed K] {P g : K[X]} (hP : P.Monic)
    (hsep : P.Separable) (hg : g ≠ 0) (hroots : ∀ z, P.IsRoot z → g.IsRoot z) : P ∣ g := by
  have hsplit : P.Splits := IsAlgClosed.splits P
  have h1 : P = (P.roots.map fun a => X - C a).prod := by
    have := hsplit.eq_prod_roots_of_monic hP
    simpa using this
  have hle : P.roots ≤ g.roots := by
    rw [Multiset.le_iff_subset (nodup_roots hsep)]
    intro z hz
    rw [mem_roots hP.ne_zero] at hz
    rw [mem_roots hg]
    exact hroots z hz
  calc P = (P.roots.map fun a => X - C a).prod := h1
    _ ∣ (g.roots.map fun a => X - C a).prod :=
        Multiset.prod_dvd_prod_of_le (Multiset.map_le_map hle)
    _ ∣ g := prod_multiset_X_sub_C_dvd g

/-- key power identity -/
private lemma pow_eq_of_frob {K : Type*} [Field K] (p n f k : ℕ) (hp : 0 < p) (hn : 0 < n)
    (hk : n = p + k * (p ^ f - 1)) (y : K) (hy : y ^ (p ^ f) = y) : y ^ n = y ^ p := by
  by_cases h0 : y = 0
  · subst h0; rw [zero_pow hn.ne', zero_pow hp.ne']
  · have hpf : 0 < p ^ f := pow_pos hp _
    have h1 : y ^ (p ^ f - 1) = 1 := by
      have : y * y ^ (p ^ f - 1) = y * 1 := by
        rw [← pow_succ', Nat.sub_add_cancel hpf, mul_one, hy]
      exact mul_left_cancel₀ h0 this
    rw [hk, pow_add, mul_comm k, pow_mul, h1, one_pow, mul_one]


/-- A coefficient vanishes... -/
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

/-- A polynomial over `ZMod n`, `n` squarefree, vanishes iff all its reductions to
`ZMod p` (`p` prime, `p ∣ n`) vanish. -/
private lemma map_eq_zero_of_forall_prime {n : ℕ} (hn : Squarefree n) (r : (ZMod n)[X])
    (H : ∀ p : ℕ, p.Prime → ∀ h : p ∣ n, r.map (ZMod.castHom h (ZMod p)) = 0) : r = 0 := by
  ext k
  rw [Polynomial.coeff_zero]
  refine zmod_eq_zero_of_forall_prime hn (r.coeff k) ?_
  intro p hp h
  have := congrArg (fun s : (ZMod p)[X] => s.coeff k) (H p hp h)
  simpa using this

/-- **Divisibility over a squarefree modulus is divisibility at every prime factor**
(shared lemma). -/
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

private lemma frob_prime (p n r f : ℕ) [Fact p.Prime] (hr : 0 < r) (hpr : ¬ p ∣ r) (hn : 0 < n)
    (hpn : p ≤ n) (hrf : r ∣ p ^ f - 1) (hf : (p ^ f - 1) ∣ (n - p)) (a : ZMod p) :
    ((X : (ZMod p)[X]) ^ r - 1) ∣ (X + C a) ^ n - (X ^ n + C a) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨k, hk0⟩ := hf
  have hk : n = p + k * (p ^ f - 1) := by rw [mul_comm]; omega
  obtain ⟨m, hm⟩ := hrf
  have hpf : 0 < p ^ f := pow_pos hp _
  let K := AlgebraicClosure (ZMod p)
  have : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  have hmon : ((X : (ZMod p)[X]) ^ r - 1).Monic := by
    simpa using monic_X_pow_sub_C (1 : ZMod p) hr.ne'
  rw [← Polynomial.map_dvd_map (algebraMap (ZMod p) K) (algebraMap (ZMod p) K).injective hmon]
  have hmonK : ((X : K[X]) ^ r - 1).Monic := by
    simpa using monic_X_pow_sub_C (1 : K) hr.ne'
  have hsep : ((X : K[X]) ^ r - 1).Separable := by
    have := separable_X_pow_sub_C' p r (1 : K) hpr one_ne_zero
    simpa using this
  have hmapP : ((X : (ZMod p)[X]) ^ r - 1).map (algebraMap (ZMod p) K) = (X : K[X]) ^ r - 1 := by
    simp
  rw [hmapP]
  by_cases hg : ((X + C a) ^ n - (X ^ n + C a) : (ZMod p)[X]).map (algebraMap (ZMod p) K) = 0
  · rw [hg]; exact dvd_zero _
  refine dvd_of_roots hmonK hsep hg ?_
  intro z hz
  have hz' : z ^ r = 1 := by
    have := hz; simp [IsRoot, sub_eq_zero] at this; exact this
  have hzf : z ^ (p ^ f) = z := by
    have : p ^ f = 1 + r * m := by omega
    rw [this, pow_add, pow_mul, hz']; simp
  set a' : K := algebraMap (ZMod p) K a with ha'
  have ha'f : a' ^ (p ^ f) = a' := by
    rw [ha', ← map_pow, ZMod.pow_card_pow]
  have hy : (z + a') ^ (p ^ f) = z + a' := by
    rw [add_pow_char_pow, hzf, ha'f]
  have e1 := pow_eq_of_frob p n f k hp hn hk (z + a') hy
  have e2 := pow_eq_of_frob p n f k hp hn hk z hzf
  have e3 := pow_eq_of_frob p n f k hp hn hk a' ha'f
  have hexp : (z + a') ^ p = z ^ p + a' ^ p := add_pow_char _ _ _
  have e4 : a' ^ p = a' := by
    rw [ha', ← map_pow, ZMod.pow_card]
  simp only [IsRoot.def, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_add,
    Polynomial.map_X, Polynomial.map_C, eval_sub, eval_pow, eval_add, eval_X, eval_C, ← ha']
  rw [e1, e2, hexp, e4]
  ring


end P210aFrob

theorem _root_.P2MRelease.sol_HigherCarmichael_frobenius_congruence (n r f : ℕ) (hsq : Squarefree n) (hr : 0 < r) (hcop : n.Coprime r)
    (h : ∀ p ∈ n.primeFactors, r ∣ p ^ f - 1 ∧ (p ^ f - 1) ∣ (n - p)) (a : ℤ) :
    ((X : (ZMod n)[X]) ^ r - 1) ∣ (X + C (a : ZMod n)) ^ n - (X ^ n + C (a : ZMod n)) := by
  have hmon : ((X : (ZMod n)[X]) ^ r - 1).Monic := by
    simpa using monic_X_pow_sub_C (1 : ZMod n) hr.ne'
  rw [P210aFrob.monic_dvd_squarefree_iff hsq hmon]
  intro p hp hpn
  haveI : Fact p.Prime := ⟨hp⟩
  have hn0 : 0 < n := Nat.pos_of_ne_zero hsq.ne_zero
  have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, hsq.ne_zero⟩
  have hpr : ¬ p ∣ r := by
    intro hd
    have : p ∣ n.gcd r := Nat.dvd_gcd hpn hd
    rw [hcop] at this
    exact hp.not_dvd_one this
  obtain ⟨h1, h2⟩ := h p hmem
  have := P210aFrob.frob_prime p n r f hr hpr hn0 (Nat.le_of_dvd hn0 hpn) h1 h2 (a : ZMod p)
  simpa using this
