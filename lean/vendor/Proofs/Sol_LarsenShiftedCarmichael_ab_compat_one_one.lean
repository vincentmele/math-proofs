/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.ab_compat_one_one`, Prove2Me theorem 1970e3f9-8742-5d30-9b6c-fdbcfa577e5a
  https://prove2.me/theorems/1970e3f9-8742-5d30-9b6c-fdbcfa577e5a
Submission e90c7a6b-48c8-45af-bd31-1304c38cbe0d by vincentmele,
  submitted 2026-12-31 02:38 UTC, accepted 2026-12-31 02:40 UTC.
Statement by vincentmele, published 2026-12-31 02:24 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-31 02:40 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_ab_compat_one_one`;
  19 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3
import Definitions.Def_LarsenShiftedCarmichaelAB

namespace P262O
open LarsenShiftedCarmichael

private lemma lam_dvd_iff (a : ℤ) (M L : ℕ) :
    lambdaA a M ∣ L ↔ (M = 1 → 2 ∣ L) ∧ ∀ p ∈ M.primeFactors, ((p : ℤ) - a).natAbs ∣ L := by
  unfold lambdaA
  by_cases hM : M = 1
  · subst hM; simp
  · simp only [if_neg hM, Finset.lcm_dvd_iff]
    constructor
    · intro h; exact ⟨fun h1 => absurd h1 hM, h⟩
    · rintro ⟨-, h⟩; exact h

private lemma prod_modEq {q₀ : ℕ} {a₀ : ℤ} {N : ℕ} (hN : Squarefree N)
    (h : ∀ p ∈ N.primeFactors, (p : ℤ) ≡ a₀ [ZMOD q₀]) :
    (N : ℤ) ≡ a₀ ^ N.primeFactors.card [ZMOD q₀] := by
  rw [← ZMod.intCast_eq_intCast_iff]
  have e : ((N : ℕ) : ZMod q₀) = ∏ p ∈ N.primeFactors, (p : ZMod q₀) := by
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hN]
    rw [Nat.cast_prod]
  push_cast
  rw [e, ← Finset.prod_const]
  apply Finset.prod_congr rfl
  intro p hp
  have := (ZMod.intCast_eq_intCast_iff _ _ _).2 (h p hp)
  simpa using this

private lemma pm_of_primes {N : ℕ} (hN : Squarefree N)
    (h : ∀ p ∈ N.primeFactors, (p : ℤ) ≡ 11 [ZMOD 12]) :
    (N : ℤ) ≡ 1 [ZMOD 12] ∨ (N : ℤ) ≡ 11 [ZMOD 12] := by
  have hk := prod_modEq hN h
  have hm1 : (11 : ℤ) ^ N.primeFactors.card ≡ (-1) ^ N.primeFactors.card [ZMOD 12] :=
    Int.ModEq.pow _ (by decide)
  have hk2 := hk.trans hm1
  rcases Nat.even_or_odd N.primeFactors.card with he | ho
  · left; rw [he.neg_one_pow] at hk2; exact hk2
  · right; rw [ho.neg_one_pow] at hk2; exact hk2.trans (by decide)

/-- `λ` of a product of distinct odd primes is the lcm of the `q - 1`. -/
private lemma carLam_prod (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime ∧ q ≠ 2) :
    carLam (∏ q ∈ S, q) = S.lcm (fun q => q - 1) := by
  have hne : (∏ q ∈ S, q) ≠ 0 := Finset.prod_ne_zero_iff.2 (fun q hq => (hS q hq).1.ne_zero)
  unfold carLam
  rw [← ArithmeticFunction.carmichael_eq_exponent hne, ArithmeticFunction.carmichael_finsetProd]
  · apply Finset.lcm_congr rfl
    intro q hq
    have h := ArithmeticFunction.carmichael_pow_of_prime_ne_two 1 (hS q hq).1 (hS q hq).2
    rw [pow_one, Nat.totient_prime (hS q hq).1] at h
    exact h
  · intro a ha b hb hab
    exact (Nat.coprime_primes (hS a ha).1 (hS b hb).1).2 hab

private lemma totient_prod (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) :
    Nat.totient (∏ q ∈ S, q) = ∏ q ∈ S, (q - 1) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hpa := hS a (Finset.mem_insert_self a s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime a (∏ q ∈ s, q) := by
      apply Nat.Coprime.prod_right
      intro q hq
      exact (Nat.coprime_primes hpa (hs q hq)).2 (fun h => ha (by rw [h]; exact hq))
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Nat.totient_mul hcop, Nat.totient_prime hpa, ih hs]

private lemma phi_eq {g : ℕ} (hsq : Squarefree g) :
    Nat.totient g = ∏ p ∈ g.primeFactors, (p - 1) := by
  conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq]
  exact totient_prod _ (fun p hp => Nat.prime_of_mem_primeFactors hp)

private lemma lam1_dvd {g p : ℕ} (hp : p ∈ g.primeFactors) : p - 1 ∣ lambdaA 1 g := by
  have := ((lam_dvd_iff 1 g _).1 dvd_rfl).2 p hp
  have e : (((p : ℤ) - 1).natAbs) = p - 1 := by
    have := (Nat.prime_of_mem_primeFactors hp).two_le; omega
  rwa [e] at this

private lemma lam1_dvd_tot {g : ℕ} (hsq : Squarefree g) (h1 : g ≠ 1) : lambdaA 1 g ∣ Nat.totient g := by
  unfold lambdaA
  rw [if_neg h1, phi_eq hsq]
  refine Finset.lcm_dvd (fun p hp => ?_)
  have e : (((p : ℤ) - 1).natAbs) = p - 1 := by
    have := (Nat.prime_of_mem_primeFactors hp).two_le; omega
  rw [e]
  exact Finset.dvd_prod_of_mem _ hp

private lemma lam1_eq {g : ℕ} (hsq : Squarefree g) (hodd : Odd g) (h1 : g ≠ 1) :
    carLam g = lambdaA 1 g := by
  have hprod := Nat.prod_primeFactors_of_squarefree hsq
  have hpr : ∀ q ∈ g.primeFactors, q.Prime ∧ q ≠ 2 := fun q hq =>
    ⟨Nat.prime_of_mem_primeFactors hq, fun h2 => by
      have := Nat.dvd_of_mem_primeFactors hq
      rw [h2] at this
      exact (Nat.not_even_iff_odd.2 hodd) (even_iff_two_dvd.2 this)⟩
  have h := carLam_prod g.primeFactors hpr
  rw [hprod] at h
  rw [h]
  unfold lambdaA
  rw [if_neg h1]
  apply Finset.lcm_congr rfl
  intro p hp
  have := (hpr p hp).1.two_le
  omega

private lemma lemA {g : ℕ} :
    Nat.gcd g (2 * Nat.totient g) = 1 ↔ (Odd g ∧ Squarefree g ∧ Nat.Coprime g (lambdaA 1 g)) := by
  constructor
  · intro h
    have hc : Nat.Coprime g (2 * Nat.totient g) := h
    have hodd : Odd g :=
      Nat.coprime_two_right.1 (Nat.Coprime.coprime_dvd_right (dvd_mul_right 2 _) hc)
    have hsq : Squarefree g := by
      rw [Nat.squarefree_iff_prime_squarefree]
      intro p hp hpp
      obtain ⟨k, hk⟩ := hpp
      have hpg : p ∣ g := ⟨p * k, by rw [hk]; ring⟩
      have htot : p ∣ Nat.totient g := by
        have : g = p * (p * k) := by rw [hk]; ring
        rw [this, Nat.totient_mul_of_prime_of_dvd hp (dvd_mul_right p k)]
        exact dvd_mul_right _ _
      have : p ∣ Nat.gcd g (2 * Nat.totient g) := Nat.dvd_gcd hpg (Dvd.dvd.mul_left htot 2)
      rw [h] at this
      exact hp.one_lt.ne' (Nat.dvd_one.1 this)
    refine ⟨hodd, hsq, ?_⟩
    by_cases hg1 : g = 1
    · subst hg1; exact Nat.coprime_one_left _
    · apply Nat.coprime_of_dvd
      intro k hk hkg hkl
      have hkt : k ∣ Nat.totient g := hkl.trans (lam1_dvd_tot hsq hg1)
      have : k ∣ Nat.gcd g (2 * Nat.totient g) := Nat.dvd_gcd hkg (Dvd.dvd.mul_left hkt 2)
      rw [h] at this
      exact hk.one_lt.ne' (Nat.dvd_one.1 this)
  · rintro ⟨hodd, hsq, hcop⟩
    have h2 : Nat.Coprime g 2 := Nat.coprime_two_right.2 hodd
    have hφ : Nat.Coprime g (Nat.totient g) := by
      apply Nat.coprime_of_dvd
      intro k hk hkg hkφ
      rw [phi_eq hsq] at hkφ
      obtain ⟨p, hp, hkp⟩ := (Prime.dvd_finset_prod_iff hk.prime _).1 hkφ
      have hkl : k ∣ lambdaA 1 g := hkp.trans (lam1_dvd hp)
      have : k ∣ Nat.gcd g (lambdaA 1 g) := Nat.dvd_gcd hkg hkl
      rw [Nat.Coprime.gcd_eq_one hcop] at this
      exact hk.one_lt.ne' (Nat.dvd_one.1 this)
    exact Nat.Coprime.mul_right h2 hφ

/-- both versions of the C2 divisibility hold when `g = 1`. -/
private lemma c2_one {m : ℕ} {r : ℤ} (hg1 : Int.gcd r m = 1) (L : ℕ) (hL : L ∣ 2) :
    ((Nat.gcd L m : ℕ) : ℤ) ∣ r - 1 := by
  have h1 : Nat.gcd L m ∣ 2 := (Nat.gcd_dvd_left L m).trans hL
  rcases (Nat.dvd_prime Nat.prime_two).1 h1 with h | h
  · rw [h]; simp
  · rw [h]
    have h2m : (2 : ℤ) ∣ (m : ℤ) := by
      have : 2 ∣ m := by rw [← h]; exact Nat.gcd_dvd_right L m
      exact_mod_cast this
    have h2r : ¬ (2 : ℤ) ∣ r := by
      intro h2r
      have := Int.dvd_coe_gcd h2r h2m
      rw [hg1] at this
      omega
    push_cast
    omega

private lemma carLam_one : carLam 1 ∣ 1 := by
  unfold carLam
  exact Monoid.exponent_dvd_of_forall_pow_eq_one (fun u => Units.ext (Subsingleton.elim _ _))

private lemma lemC {m : ℕ} {r : ℤ} {g : ℕ} (hg : g = Int.gcd r m) (hsq : Squarefree g) (hodd : Odd g) :
    ((Nat.gcd (carLam g) m : ℕ) : ℤ) ∣ r - 1 ↔ ((Nat.gcd (lambdaA 1 g) m : ℕ) : ℤ) ∣ r - 1 := by
  by_cases h1 : g = 1
  · subst h1
    have hg1 : Int.gcd r m = 1 := hg.symm
    exact ⟨fun _ => c2_one hg1 _ (by unfold lambdaA; simp),
      fun _ => c2_one hg1 _ (carLam_one.trans (by norm_num))⟩
  · rw [lam1_eq hsq hodd h1]

private lemma setup (m : ℕ) (hm : 0 < m) (r : ℤ) :
    ∃ m' : ℕ, ∃ r' : ℤ, 0 < Int.gcd r m ∧ m = Int.gcd r m * m' ∧ r = (Int.gcd r m : ℤ) * r' ∧
      m / Int.gcd r m = m' ∧ r / (Int.gcd r m : ℤ) = r' ∧ Int.gcd r' m' = 1 := by
  have hgm : Int.gcd r m ∣ m := Int.natCast_dvd_natCast.1 (Int.gcd_dvd_right r m)
  have hgr : ((Int.gcd r m : ℕ) : ℤ) ∣ r := Int.gcd_dvd_left r m
  have hgpos : 0 < Int.gcd r m := Nat.pos_of_dvd_of_pos hgm hm
  have hgg := Int.gcd_div_gcd_div_gcd (i := r) (j := (m : ℤ)) (by simpa using hgpos)
  generalize hg : Int.gcd r m = g at hgm hgr hgpos hgg ⊢
  obtain ⟨m', hm'⟩ := hgm
  obtain ⟨r', hr'⟩ := hgr
  have e2 : m / g = m' := by rw [hm']; exact Nat.mul_div_cancel_left _ hgpos
  have e3 : r / (g : ℤ) = r' := by
    rw [hr']; exact Int.mul_ediv_cancel_left _ (by exact_mod_cast hgpos.ne')
  refine ⟨m', r', hgpos, hm', hr', e2, e3, ?_⟩
  have e : (m : ℤ) / (g : ℤ) = (m' : ℤ) := by
    rw [← e2]; exact (Int.natCast_div _ _)
  rw [e, e3] at hgg
  exact hgg

private lemma four_dvd {g m m' : ℕ} (hodd : Odd g) (hm' : m = g * m') (h : 4 ∣ m) : 4 ∣ m' := by
  have hc : Nat.Coprime 4 g := by
    have : Nat.Coprime 2 g := Nat.coprime_two_left.2 hodd
    simpa using Nat.Coprime.pow_left 2 this
  rw [hm'] at h
  exact Nat.Coprime.dvd_of_dvd_mul_left hc h

private lemma p4 {g m : ℕ} {r : ℤ} (hodd : Odd g)
    (hC2 : ((Nat.gcd (lambdaA 1 g) m : ℕ) : ℤ) ∣ r - 1) (h4m : 4 ∣ m) (h4r : ¬ (4 : ℤ) ∣ r - 1) :
    ∀ p ∈ g.primeFactors, p % 4 = 3 := by
  intro p hp
  have hpo : Odd p := Odd.of_dvd_nat hodd (Nat.dvd_of_mem_primeFactors hp)
  have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
  by_contra hne
  have h41 : p % 4 = 1 := by obtain ⟨j, hj⟩ := hpo; omega
  have h4p : 4 ∣ p - 1 := by omega
  have h4lam : 4 ∣ lambdaA 1 g := h4p.trans (lam1_dvd hp)
  have h4g : 4 ∣ Nat.gcd (lambdaA 1 g) m := Nat.dvd_gcd h4lam h4m
  exact h4r (dvd_trans (by exact_mod_cast h4g) hC2)

private lemma p3 {g m : ℕ} {r : ℤ}
    (hC2 : ((Nat.gcd (lambdaA 1 g) m : ℕ) : ℤ) ∣ r - 1) (h3m : 3 ∣ m) (h3r : ¬ (3 : ℤ) ∣ r - 1) :
    ∀ p ∈ g.primeFactors, p ≠ 3 → p % 3 = 2 := by
  intro p hp hp3
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hp2 := hpp.two_le
  have hp0 : ¬ 3 ∣ p := fun h => hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hpp).1 h).symm
  by_contra hne
  have h31 : p % 3 = 1 := by omega
  have h3p : 3 ∣ p - 1 := by omega
  have h3lam : 3 ∣ lambdaA 1 g := h3p.trans (lam1_dvd hp)
  have h3g : 3 ∣ Nat.gcd (lambdaA 1 g) m := Nat.dvd_gcd h3lam h3m
  exact h3r (dvd_trans (by exact_mod_cast h3g) hC2)

private lemma lemD_fwd {g m m' : ℕ} {r r' : ℤ} (hm' : m = g * m') (hr' : r = g * r')
    (hcopr : Int.gcd r' m' = 1) (hodd : Odd g) (hsq : Squarefree g)
    (hC2 : ((Nat.gcd (lambdaA 1 g) m : ℕ) : ℤ) ∣ r - 1)
    (hL : ¬ (36 ∣ m ∧ r ≡ 3 [ZMOD 12] ∧ (r' ≡ 5 [ZMOD 12] ∨ r' ≡ 7 [ZMOD 12])))
    (hN4 : 4 ∣ m ∧ ¬ (4 : ℤ) ∣ r - 1)
    (hN3 : (3 : ℤ) ∣ 1 ∨ (3 ∣ m ∧ ¬ (3 : ℤ) ∣ r - 1)) (h3m' : 3 ∣ m') : PlusMinusOne12 r' := by
  obtain ⟨h4m, h4r⟩ := hN4
  rcases hN3 with h | ⟨h3m, h3r⟩
  · exact absurd h (by norm_num)
  have h4m' := four_dvd hodd hm' h4m
  have hr2 : ¬ (2 : ℤ) ∣ r' := by
    intro h2
    have := Int.dvd_coe_gcd h2 (show (2 : ℤ) ∣ (m' : ℤ) by exact_mod_cast dvd_trans (by norm_num) h4m')
    rw [hcopr] at this
    omega
  have hr3 : ¬ (3 : ℤ) ∣ r' := by
    intro h3
    have := Int.dvd_coe_gcd h3 (show (3 : ℤ) ∣ (m' : ℤ) by exact_mod_cast h3m')
    rw [hcopr] at this
    omega
  have hp4 := p4 hodd hC2 h4m h4r
  have hp3 := p3 hC2 h3m h3r
  have hr12 : r' % 12 = 0 ∨ r' % 12 = 1 ∨ r' % 12 = 2 ∨ r' % 12 = 3 ∨ r' % 12 = 4 ∨ r' % 12 = 5 ∨
      r' % 12 = 6 ∨ r' % 12 = 7 ∨ r' % 12 = 8 ∨ r' % 12 = 9 ∨ r' % 12 = 10 ∨ r' % 12 = 11 := by omega
  by_cases h3g : 3 ∣ g
  · obtain ⟨g₁, hg₁⟩ := h3g
    have hsq1 : Squarefree g₁ := Squarefree.squarefree_of_dvd ⟨3, by rw [hg₁]; ring⟩ hsq
    have h31 : ¬ 3 ∣ g₁ := by
      rintro ⟨k, hk⟩
      have : 3 * 3 ∣ g := ⟨k, by rw [hg₁, hk]; ring⟩
      exact absurd (hsq 3 this) (by norm_num)
    have hall : ∀ p ∈ g₁.primeFactors, (p : ℤ) ≡ 11 [ZMOD 12] := by
      intro p hp
      have hpd := Nat.dvd_of_mem_primeFactors hp
      have hpg : p ∈ g.primeFactors :=
        Nat.mem_primeFactors.2 ⟨Nat.prime_of_mem_primeFactors hp, hpd.trans ⟨3, by rw [hg₁]; ring⟩,
          hsq.ne_zero⟩
      have hp3' : p ≠ 3 := by rintro rfl; exact h31 hpd
      have a1 := hp4 p hpg
      have a2 := hp3 p hpg hp3'
      unfold Int.ModEq
      omega
    have hg12 := pm_of_primes hsq1 hall
    have h9m : 9 ∣ m := by
      rw [hm', hg₁]
      obtain ⟨k, hk⟩ := h3m'
      exact ⟨g₁ * k, by rw [hk]; ring⟩
    have h36 : 36 ∣ m := by omega
    have hreq : r = 3 * ((g₁ : ℤ) * r') := by
      have := hr'
      rw [hg₁] at this
      push_cast at this
      linarith
    have hmod : (g₁ : ℤ) * r' ≡ 1 * r' [ZMOD 12] ∨ (g₁ : ℤ) * r' ≡ 11 * r' [ZMOD 12] := by
      rcases hg12 with h | h
      · left; exact h.mul_right r'
      · right; exact h.mul_right r'
    generalize (g₁ : ℤ) * r' = X at hmod hreq
    have hL' : ¬ (r ≡ 3 [ZMOD 12] ∧ (r' ≡ 5 [ZMOD 12] ∨ r' ≡ 7 [ZMOD 12])) := fun h => hL ⟨h36, h⟩
    unfold PlusMinusOne12 Int.ModEq
    unfold Int.ModEq at hmod hL'
    rcases hmod with hmod | hmod <;>
      rcases hr12 with h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  · have hall : ∀ p ∈ g.primeFactors, (p : ℤ) ≡ 11 [ZMOD 12] := by
      intro p hp
      have hp3' : p ≠ 3 := by rintro rfl; exact h3g (Nat.dvd_of_mem_primeFactors hp)
      have a1 := hp4 p hp
      have a2 := hp3 p hp hp3'
      unfold Int.ModEq
      omega
    have hg12 := pm_of_primes hsq hall
    have hmod : r ≡ 1 * r' [ZMOD 12] ∨ r ≡ 11 * r' [ZMOD 12] := by
      rcases hg12 with h | h
      · left; rw [hr']; exact h.mul_right r'
      · right; rw [hr']; exact h.mul_right r'
    unfold PlusMinusOne12 Int.ModEq
    unfold Int.ModEq at hmod
    rcases hmod with hmod | hmod <;>
      rcases hr12 with h | h | h | h | h | h | h | h | h | h | h | h <;> omega

private lemma lemD_bwd {g m m' : ℕ} {r r' : ℤ} (hg : g = Int.gcd r m) (hm' : m = g * m')
    (hsq : Squarefree g)
    (hAB : (4 ∣ m ∧ ¬ (4 : ℤ) ∣ r - 1) → ((3 : ℤ) ∣ 1 ∨ (3 ∣ m ∧ ¬ (3 : ℤ) ∣ r - 1)) → 3 ∣ m' →
      PlusMinusOne12 r') :
    ¬ (36 ∣ m ∧ r ≡ 3 [ZMOD 12] ∧ (r' ≡ 5 [ZMOD 12] ∨ r' ≡ 7 [ZMOD 12])) := by
  rintro ⟨h36, hr3, hr'57⟩
  have h4m : 4 ∣ m := dvd_trans (by norm_num) h36
  have h3m : 3 ∣ m := dvd_trans (by norm_num) h36
  have h9m : 9 ∣ m := dvd_trans (by norm_num) h36
  unfold Int.ModEq at hr3 hr'57
  have h3r : (3 : ℤ) ∣ r := by omega
  have h3g : 3 ∣ g := by
    rw [hg]
    have := Int.dvd_coe_gcd h3r (show (3 : ℤ) ∣ (m : ℤ) by exact_mod_cast h3m)
    exact_mod_cast this
  obtain ⟨g₁, hg₁⟩ := h3g
  have h31 : ¬ 3 ∣ g₁ := by
    rintro ⟨k, hk⟩
    have : 3 * 3 ∣ g := ⟨k, by rw [hg₁, hk]; ring⟩
    exact absurd (hsq 3 this) (by norm_num)
  have h3m' : 3 ∣ m' := by
    have h9 : 9 ∣ 3 * (g₁ * m') := by
      have := h9m
      rw [hm', hg₁] at this
      rwa [mul_assoc] at this
    have h9' : 3 * 3 ∣ 3 * (g₁ * m') := by simpa using h9
    have h3' : 3 ∣ g₁ * m' := Nat.dvd_of_mul_dvd_mul_left (by norm_num : 0 < 3) h9'
    have hc : Nat.Coprime 3 g₁ := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h31
    exact Nat.Coprime.dvd_of_dvd_mul_left hc h3'
  have := hAB ⟨h4m, by omega⟩ (Or.inr ⟨h3m, by omega⟩) h3m'
  unfold PlusMinusOne12 Int.ModEq at this
  omega

end P262O

open LarsenShiftedCarmichael P262O in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_ab_compat_one_one (m : ℕ) (hm : 0 < m) (r : ℤ) : IsABCompatible 1 1 r m ↔ IsCompatible r m := by
  obtain ⟨m', r', hgpos, hm', hr', e2, e3, hcopr⟩ := setup m hm r
  unfold IsABCompatible IsCompatible
  generalize hg : Int.gcd r m = g at *
  have hg' : g = Int.gcd r m := hg.symm
  rw [e2, e3]
  constructor
  · rintro ⟨hodd, hsq, -, hcop, -, hC2, -, hC3⟩
    exact ⟨lemA.2 ⟨hodd, hsq, hcop⟩, (lemC hg' hsq hodd).2 hC2, lemD_bwd hg' hm' hsq (hC3 rfl)⟩
  · rintro ⟨hA, hC2, hL⟩
    obtain ⟨hodd, hsq, hcop⟩ := lemA.1 hA
    have hC2' := (lemC hg' hsq hodd).1 hC2
    exact ⟨hodd, hsq, by simp, hcop, by simp, hC2', fun h => absurd h (by norm_num),
      fun _ hN4 hN3 h3 => lemD_fwd hm' hr' hcopr hodd hsq hC2' hL hN4 hN3 h3⟩
