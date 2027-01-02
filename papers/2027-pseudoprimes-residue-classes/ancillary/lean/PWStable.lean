/-
  Standalone statement file (31 Dec 2026): imports only Mathlib.

  What this file states: Theorem A of the notes on the stable form (section 2; Theorem 1.5 of the paper), for the conditions of
  Pomerance and Wagstaff, "Some thoughts on pseudoprimes", arXiv:2103.00679 (v1, 1 Mar 2021); Bull. Cl. Sci.
  Math. Nat. Sci. Math. 46 (2021) 53-72 (conditions (1.1) on p. 54, the Jacobi condition on p. 55).

  The definitions `coprimePart`, `ell`, `CondH`, `CondG`, `CondJacobi`, `PWConditions` and `CondIIIstar` are
  copied VERBATIM (names, bodies, docstrings) from `PWStatement.lean`, so that a reader can
  `diff` them against that file.  The new definitions are `LiftPW`, `StablePW`, `M0`, `Target`, `TheoremA`.
  Nothing here is proved; the proof is in `PWStable.lean`, which begins with a byte-identical copy of this file.
-/
import Mathlib

open scoped Nat

namespace PW

/-- PW, p. 2 (arXiv v1): "If a, n are positive integers, not necessarily coprime, let `n_a` denote the
largest divisor of `n` coprime to `a`."  Defined literally as the largest element of the set of
divisors of `n` that are coprime to `a` (for `n = 0` this is `0`; it is never used there). -/
def coprimePart (a n : ℕ) : ℕ :=
  ((Nat.divisors n).filter (fun d => Nat.Coprime d a)).sup id

/-- PW, p. 2: "For positive coprime integers `a, n` let `ℓ_a(n)` denote the order of `a (mod n)` in
`(ℤ/nℤ)^*`."  Formalised as the multiplicative order of the residue `a` in the monoid `ZMod n`; for
`a` coprime to `n` (the only case used) this is the order in the unit group. -/
noncomputable def ell (a n : ℕ) : ℕ := orderOf (a : ZMod n)

/-- PW (1.1), first half (p. 54; arXiv p. 2): with `g = gcd(r, m)` and `h = gcd(ℓ_a(g_a), m)`,
"`h ∣ r - 1`".  The divisibility is read in `ℤ` so that `r = 0` is not truncated. -/
def CondH (a r m : ℕ) : Prop :=
  ((Nat.gcd (ell a (coprimePart a (Nat.gcd r m))) m : ℕ) : ℤ) ∣ (r : ℤ) - 1

/-- PW (1.1), second half: "`g / g_a ∣ a`". -/
def CondG (a r m : ℕ) : Prop :=
  Nat.gcd r m / coprimePart a (Nat.gcd r m) ∣ a

/-- PW p. 55 (arXiv p. 2): "if `g` is even, the residue class `r (mod m)` must contain some integer
`k` with the Jacobi symbol `(a / k_{2a}) = 1`."  `k` ranges over positive integers (`k_{2a}` is
defined by PW for positive integers; a witness over a larger range would only weaken the condition,
and the witnesses used below are positive).  The reading "every `k`" is not meant: it would make PW's
necessity lemma false (286 is a base-3 pseudoprime in the class 2 mod 4, while `k = 10` has
`(3 / 5) = -1`). -/
def CondJacobi (a r m : ℕ) : Prop :=
  Even (Nat.gcd r m) →
    ∃ k : ℕ, 0 < k ∧ k ≡ r [MOD m] ∧ jacobiSym (a : ℤ) (coprimePart (2 * a) k) = 1

/-- PW's three necessary conditions (the "conditions (1.1)", with the Jacobi condition), for a base
`a`, a residue `r` and a modulus `m`. -/
def PWConditions (a r m : ℕ) : Prop :=
  CondH a r m ∧ CondG a r m ∧ CondJacobi a r m

/-- The condition (iii★) (the paper, Definition 4.1), for a class `r (mod m)` with `g = gcd(r, m)`
even.  A *2a-cofactor* is an integer `u ≥ 1` all of whose prime factors divide `2a`, with
`gcd(u, m/g) = 1`, such that `G = g·u` satisfies (G1) `v_p(G) ≤ v_p(a)` for every prime `p ∣ a`,
(G2) `ℓ := ℓ_a(G_a)` is odd, (G3) `gcd(G, ℓ) = 1`.  Then (iii★) asks for some 2a-cofactor `u` and some
positive integer `β`, prime to `2a`, with `β·u ≡ r/g (mod m/g)`, `β·G ≡ 1 (mod ℓ)` and Jacobi symbol
`(a/β) = 1` (the note: "a lift of `α_u` to a unit `β` modulo `lcm(q_u, 4a)` with `χ_a(β) = 1`",
where `χ_a(β) = (a/β)` for `β` odd and prime to `a`, the first notes §13.1). -/
def CondIIIstar (a r m : ℕ) : Prop :=
  Even (Nat.gcd r m) →
    ∃ u : ℕ, 0 < u ∧ (∀ p : ℕ, p.Prime → p ∣ u → p ∣ 2 * a) ∧
      Nat.Coprime u (m / Nat.gcd r m) ∧
      (∀ p : ℕ, p.Prime → p ∣ a →
        (Nat.gcd r m * u).factorization p ≤ a.factorization p) ∧
      Odd (ell a (coprimePart a (Nat.gcd r m * u))) ∧
      Nat.Coprime (Nat.gcd r m * u) (ell a (coprimePart a (Nat.gcd r m * u))) ∧
      ∃ β : ℕ, 0 < β ∧ Nat.Coprime β (2 * a) ∧
        β * u ≡ r / Nat.gcd r m [MOD m / Nat.gcd r m] ∧
        β * (Nat.gcd r m * u) ≡ 1 [MOD ell a (coprimePart a (Nat.gcd r m * u))] ∧
        jacobiSym (a : ℤ) β = 1

/-! ### Theorem A of the notes on the stable form (section 2; Theorem 1.5 of the paper) -/

/-- The class `r (mod m)` has a *lift* to the modulus `M` satisfying PW's conditions: a natural number `r'`
(every class modulo a positive `M` has one, so nothing is lost)
with `r' ≡ r (mod m)` such that the class `r' (mod M)` satisfies `PWConditions`, i.e. (i), (ii), (iii) of
the notes on the stable form section 2.  (A "lift" of `r mod m` to a multiple `M` of `m` is a class `r' mod M` with
`r' ≡ r (mod m)`; the divisibility `m ∣ M` is not part of this definition, it is a hypothesis of its uses.) -/
def LiftPW (a r m M : ℕ) : Prop :=
  ∃ r' : ℕ, r' ≡ r [MOD m] ∧ PWConditions a r' M

/-- The notes on the stable form, Theorem A (1): "for every positive multiple `M` of `m` some lift of `r mod m` to `M`
satisfies (i)-(iii)".  (It is *some* lift for each `M`, never *every* lift: finding B1 of the review of the notes on the stable form; for example the
class 0 mod 2 contains base-2 pseudoprimes, while its lift 0 mod 4 violates (ii).) -/
def StablePW (a r m : ℕ) : Prop :=
  ∀ M : ℕ, 0 < M → m ∣ M → LiftPW a r m M

/-- The notes on the stable form, Theorem A: the explicit modulus `M₀ = lcm(m, 2a²(a-1))`, which depends on `a` and `m`
only. -/
def M0 (a m : ℕ) : ℕ := Nat.lcm m (2 * a ^ 2 * (a - 1))

/-- The notes on the stable form, Theorem A (3): "(i) and (ii) hold for `r mod m` if `g = gcd(r, m)` is odd; (iii★) holds for
`r mod m` if `g` is even" (`CondIIIstar` is the paper, Definition 4.1; (i) is
`CondH`, (ii) is `CondG`). -/
def Target (a r m : ℕ) : Prop :=
  (¬ Even (Nat.gcd r m) ∧ CondH a r m ∧ CondG a r m) ∨
  (Even (Nat.gcd r m) ∧ CondIIIstar a r m)

/-- **Theorem A of the notes on the stable form (Theorem 1.5 of the paper).**  For every base `a ≥ 2` and every class `r mod m` (`m > 0`), the three
conditions of the notes on the stable form Theorem A are equivalent: (1) `StablePW a r m` (some lift to every positive
multiple of `m` satisfies (i)-(iii)); (2) `LiftPW a r m (M0 a m)` (some lift to `M₀ = lcm(m, 2a²(a-1))`
does); (3) `Target a r m`. -/
def TheoremA : Prop :=
  ∀ a r m : ℕ, 2 ≤ a → 0 < m →
    (StablePW a r m ↔ LiftPW a r m (M0 a m)) ∧ (LiftPW a r m (M0 a m) ↔ Target a r m)

/-- The sentence after Theorem A of the notes on the stable form / the LaTeX theorem proposed for the paper (fidelity review, C1): if
`g = gcd(r, m)` is odd, the class `r mod m` is stably admissible if and only if it satisfies PW's
conditions (i)-(iii) itself (for `g` odd (iii) is vacuous, `CondJacobi` begins with `Even g →`). -/
def TheoremAOdd : Prop :=
  ∀ a r m : ℕ, 2 ≤ a → 0 < m → ¬ Even (Nat.gcd r m) →
    (StablePW a r m ↔ PWConditions a r m)

end PW

/-! ## Proofs -/

namespace PW

/-! ### `coprimePart` -/

lemma cp_dvd_self {a n : ℕ} (hn : n ≠ 0) :
    coprimePart a n ∣ n ∧ Nat.Coprime (coprimePart a n) a := by
  have hne : ((Nat.divisors n).filter (fun d => Nat.Coprime d a)).Nonempty :=
    ⟨1, by simp [Nat.mem_divisors, hn]⟩
  obtain ⟨d, hd, hdeq⟩ := Finset.exists_mem_eq_sup _ hne id
  unfold coprimePart
  rw [hdeq]
  simp only [Finset.mem_filter, Nat.mem_divisors] at hd
  exact ⟨hd.1.1, hd.2⟩

lemma cp_le {a n d : ℕ} (hn : n ≠ 0) (hd : d ∣ n) (hc : Nat.Coprime d a) :
    d ≤ coprimePart a n := by
  unfold coprimePart
  exact Finset.le_sup (f := id)
    (Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd, hn⟩, hc⟩)

lemma cp_pos {a n : ℕ} (hn : n ≠ 0) : 0 < coprimePart a n :=
  lt_of_lt_of_le one_pos (cp_le hn (one_dvd n) (Nat.coprime_one_left a))

/-- Every divisor of `n` coprime to `a` divides `n_a`. -/
lemma cp_dvd_of {a n d : ℕ} (hn : n ≠ 0) (hd : d ∣ n) (hc : Nat.Coprime d a) :
    d ∣ coprimePart a n := by
  obtain ⟨h1, h2⟩ := cp_dvd_self (a := a) hn
  have hl : Nat.lcm d (coprimePart a n) ∣ n := Nat.lcm_dvd hd h1
  have hlc : Nat.Coprime (Nat.lcm d (coprimePart a n)) a :=
    Nat.Coprime.coprime_dvd_left (Nat.lcm_dvd_mul _ _) (Nat.Coprime.mul_left hc h2)
  have hle : Nat.lcm d (coprimePart a n) ≤ coprimePart a n := cp_le hn hl hlc
  have hle' : coprimePart a n ≤ Nat.lcm d (coprimePart a n) :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by rintro rfl; simp at hd; exact hn hd)
      (cp_pos hn).ne')) (Nat.dvd_lcm_right _ _)
  have : Nat.lcm d (coprimePart a n) = coprimePart a n := le_antisymm hle hle'
  rw [← this]
  exact Nat.dvd_lcm_left _ _

/-- The valuations of `n_a`. -/
lemma cp_fact {a n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) :
    (coprimePart a n).factorization p = if p ∣ a then 0 else n.factorization p := by
  obtain ⟨h1, h2⟩ := cp_dvd_self (a := a) hn
  have hc0 : coprimePart a n ≠ 0 := (cp_pos hn).ne'
  split_ifs with hpa
  · apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    have : p ∣ Nat.gcd (coprimePart a n) a := Nat.dvd_gcd hd hpa
    rw [h2] at this
    exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  · apply le_antisymm
    · exact (Nat.factorization_le_iff_dvd hc0 hn).mpr h1 p
    · have hcp : Nat.Coprime (p ^ n.factorization p) a :=
        Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpa)
      have hd : p ^ n.factorization p ∣ coprimePart a n :=
        cp_dvd_of hn (Nat.ordProj_dvd n p) hcp
      exact (hp.pow_dvd_iff_le_factorization hc0).mp hd

lemma cp_dvd_cp {a x y : ℕ} (hy : y ≠ 0) (hxy : x ∣ y) :
    coprimePart a x ∣ coprimePart a y := by
  have hx : x ≠ 0 := ne_zero_of_dvd_ne_zero hy hxy
  exact cp_dvd_of hy ((cp_dvd_self hx).1.trans hxy) (cp_dvd_self hx).2

lemma cp_mul {a x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    coprimePart a (x * y) = coprimePart a x * coprimePart a y := by
  have hxy : x * y ≠ 0 := Nat.mul_ne_zero hx hy
  refine Nat.eq_of_factorization_eq (cp_pos hxy).ne'
    (Nat.mul_ne_zero (cp_pos hx).ne' (cp_pos hy).ne') fun p => ?_
  by_cases hp : p.Prime
  · rw [Nat.factorization_mul (cp_pos hx).ne' (cp_pos hy).ne', Finsupp.add_apply,
      cp_fact hxy hp, cp_fact hx hp, cp_fact hy hp, Nat.factorization_mul hx hy, Finsupp.add_apply]
    split_ifs <;> simp
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

lemma cp_of_coprime {a n : ℕ} (hn : n ≠ 0) (hc : Nat.Coprime n a) : coprimePart a n = n :=
  le_antisymm (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (cp_dvd_self hn).1) (cp_le hn dvd_rfl hc)

lemma cp_eq_one {c u : ℕ} (hu : u ≠ 0) (h : ∀ p : ℕ, p.Prime → p ∣ u → p ∣ c) :
    coprimePart c u = 1 := by
  obtain ⟨h1, h2⟩ := cp_dvd_self (a := c) hu
  by_contra hne
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
  have : p ∣ Nat.gcd (coprimePart c u) c := Nat.dvd_gcd hpd (h p hp (hpd.trans h1))
  rw [h2] at this
  exact hp.one_lt.ne' (Nat.dvd_one.mp this)

/-- `(ii)` in terms of valuations. -/
lemma condG_iff {a g : ℕ} (hg : g ≠ 0) (ha : a ≠ 0) :
    g / coprimePart a g ∣ a ↔
      ∀ p : ℕ, p.Prime → p ∣ a → g.factorization p ≤ a.factorization p := by
  obtain ⟨hc, -⟩ := cp_dvd_self (a := a) hg
  have hc0 : coprimePart a g ≠ 0 := (cp_pos hg).ne'
  have hq0 : g / coprimePart a g ≠ 0 := by
    intro h
    rw [Nat.div_eq_zero_iff] at h
    rcases h with h | h
    · exact hc0 h
    · exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hg) hc) (not_le.mpr h)
  have hv : ∀ p : ℕ, p.Prime →
      (g / coprimePart a g).factorization p = if p ∣ a then g.factorization p else 0 := by
    intro p hp
    rw [Nat.factorization_div hc, Finsupp.tsub_apply, cp_fact hg hp]
    split_ifs <;> simp
  constructor
  · intro hd p hp hpa
    have := (Nat.factorization_le_iff_dvd hq0 ha).mpr hd p
    rw [hv p hp, if_pos hpa] at this
    exact this
  · intro h
    refine (Nat.factorization_le_iff_dvd hq0 ha).mp fun p => ?_
    by_cases hp : p.Prime
    · rw [hv p hp]
      split_ifs with hpa
      · exact h p hp hpa
      · exact Nat.zero_le _
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-! ### `ell` -/

lemma ell_dvd_iff {a n k : ℕ} : ell a n ∣ k ↔ a ^ k ≡ 1 [MOD n] := by
  unfold ell
  rw [orderOf_dvd_iff_pow_eq_one]
  have := ZMod.natCast_eq_natCast_iff (a ^ k) 1 n
  simp only [Nat.cast_pow, Nat.cast_one] at this
  exact this

lemma pow_ell {a n : ℕ} : a ^ ell a n ≡ 1 [MOD n] := ell_dvd_iff.mp dvd_rfl

lemma ell_dvd_ell {a n n' : ℕ} (h : n ∣ n') : ell a n ∣ ell a n' :=
  ell_dvd_iff.mpr (pow_ell.of_dvd h)

lemma ell_ne_zero {a n : ℕ} (hn : n ≠ 0) (hc : Nat.Coprime a n) : ell a n ≠ 0 := by
  intro h
  have : ell a n ∣ Nat.totient n := ell_dvd_iff.mpr (Nat.ModEq.pow_totient hc)
  rw [h] at this
  exact (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn)).ne' (Nat.eq_zero_of_zero_dvd this)

/-! ### Jacobi symbols -/

lemma jac_prime_of_odd_order {a p : ℕ} (hp : p.Prime) (hpa : ¬ p ∣ a) (ho : Odd (ell a p)) :
    jacobiSym (a : ℤ) p = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← jacobiSym.legendreSym.to_jacobiSym]
  have ha0 : (a : ZMod p) ≠ 0 := by
    intro h
    exact hpa ((ZMod.natCast_eq_zero_iff a p).mp h)
  rw [legendreSym.eq_one_iff' p ha0]
  obtain ⟨j, hj⟩ := ho
  have h1 : (a : ZMod p) ^ ell a p = 1 := by
    unfold ell
    exact pow_orderOf_eq_one _
  refine ⟨(a : ZMod p) ^ (j + 1), ?_⟩
  calc (a : ZMod p) = (a : ZMod p) ^ ell a p * a := by rw [h1, one_mul]
    _ = (a : ZMod p) ^ (j + 1) * (a : ZMod p) ^ (j + 1) := by
        rw [← pow_succ, ← pow_add]; congr 1; omega

lemma jac_one_of_primes (a : ℤ) :
    ∀ N : ℕ, (∀ p : ℕ, p.Prime → p ∣ N → jacobiSym a p = 1) → jacobiSym a N = 1 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro h
    rcases Nat.lt_or_ge N 2 with hN | hN
    · interval_cases N
      · simp [jacobiSym]
      · exact jacobiSym.one_right a
    · obtain ⟨p, hp, hpN⟩ := Nat.exists_prime_and_dvd (by omega : N ≠ 1)
      obtain ⟨q, rfl⟩ := hpN
      have hq0 : q ≠ 0 := by rintro rfl; omega
      rw [jacobiSym.mul_right' a hp.ne_zero hq0, h p hp (dvd_mul_right _ _), one_mul]
      exact ih q (by have := hp.two_le; nlinarith [Nat.pos_of_ne_zero hq0])
        (fun p' hp' hd => h p' hp' (dvd_mul_of_dvd_right hd _))

/-- If `ℓ_a(n_a)` is odd then `(a / n_{2a}) = 1`. -/
lemma jac_cp_two_a {a n : ℕ} (hn : n ≠ 0) (ho : Odd (ell a (coprimePart a n))) :
    jacobiSym (a : ℤ) (coprimePart (2 * a) n) = 1 := by
  obtain ⟨h1, h2⟩ := cp_dvd_self (a := 2 * a) hn
  apply jac_one_of_primes
  intro q hq hqd
  have hq2a : ¬ q ∣ 2 * a := by
    intro hd
    have : q ∣ Nat.gcd (coprimePart (2 * a) n) (2 * a) := Nat.dvd_gcd hqd hd
    rw [h2] at this
    exact hq.one_lt.ne' (Nat.dvd_one.mp this)
  have hqa : ¬ q ∣ a := fun hd => hq2a (hd.mul_left 2)
  have hqca : Nat.Coprime q a := (Nat.Prime.coprime_iff_not_dvd hq).mpr hqa
  have hqn : q ∣ coprimePart a n := cp_dvd_of hn (hqd.trans h1) hqca
  have hord : ell a q ∣ ell a (coprimePart a n) := ell_dvd_ell hqn
  exact jac_prime_of_odd_order hq hqa (Odd.of_dvd_nat ho hord)

/-! ### Lemma 1 (coarsening) and congruences -/

lemma gcd_ne_zero' {r M : ℕ} (hM : M ≠ 0) : Nat.gcd r M ≠ 0 :=
  (Nat.gcd_pos_of_pos_right r (Nat.pos_of_ne_zero hM)).ne'

/-- Lemma 1 of the notes on the stable form: PW's conditions pass from `ρ mod M₂` to `ρ mod M₁` for `M₁ ∣ M₂`. -/
lemma coarsen {a ρ M₁ M₂ : ℕ} (ha : a ≠ 0) (hM₁ : M₁ ≠ 0) (hM₂ : M₂ ≠ 0) (hd : M₁ ∣ M₂)
    (h : PWConditions a ρ M₂) : PWConditions a ρ M₁ := by
  obtain ⟨hH, hG, hJ⟩ := h
  have hg : Nat.gcd ρ M₁ ∣ Nat.gcd ρ M₂ := Nat.gcd_dvd_gcd_of_dvd_right ρ hd
  have hg1 : Nat.gcd ρ M₁ ≠ 0 := gcd_ne_zero' hM₁
  have hg2 : Nat.gcd ρ M₂ ≠ 0 := gcd_ne_zero' hM₂
  refine ⟨?_, ?_, ?_⟩
  · unfold CondH at hH ⊢
    have e : ell a (coprimePart a (Nat.gcd ρ M₁)) ∣ ell a (coprimePart a (Nat.gcd ρ M₂)) :=
      ell_dvd_ell (cp_dvd_cp hg2 hg)
    have e2 : Nat.gcd (ell a (coprimePart a (Nat.gcd ρ M₁))) M₁ ∣
        Nat.gcd (ell a (coprimePart a (Nat.gcd ρ M₂))) M₂ :=
      Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans e) ((Nat.gcd_dvd_right _ _).trans hd)
    exact (Int.natCast_dvd_natCast.mpr e2).trans hH
  · unfold CondG at hG ⊢
    rw [condG_iff hg2 ha] at hG
    rw [condG_iff hg1 ha]
    intro p hp hpa
    exact ((Nat.factorization_le_iff_dvd hg1 hg2).mpr hg p).trans (hG p hp hpa)
  · unfold CondJacobi at hJ ⊢
    intro hev
    have hev2 : Even (Nat.gcd ρ M₂) := even_iff_two_dvd.mpr ((even_iff_two_dvd.mp hev).trans hg)
    obtain ⟨k, hk, hkρ, hj⟩ := hJ hev2
    exact ⟨k, hk, hkρ.of_dvd hd, hj⟩

lemma condH_congr {a r r' m : ℕ} (h : r' ≡ r [MOD m]) (hH : CondH a r' m) : CondH a r m := by
  unfold CondH at hH ⊢
  rw [← h.gcd_eq]
  have h1 : (m : ℤ) ∣ (r : ℤ) - (r' : ℤ) := (Nat.modEq_iff_dvd).mp h
  have h2 : ((Nat.gcd (ell a (coprimePart a (Nat.gcd r' m))) m : ℕ) : ℤ) ∣ (r : ℤ) - (r' : ℤ) :=
    (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)).trans h1
  have := dvd_add h2 hH
  simpa using this

lemma condG_congr {a r r' m : ℕ} (h : r' ≡ r [MOD m]) (hG : CondG a r' m) : CondG a r m := by
  unfold CondG at hG ⊢
  rw [← h.gcd_eq]
  exact hG

lemma coprime_g_ell {a ρ M : ℕ} (hH : CondH a ρ M) :
    Nat.Coprime (Nat.gcd ρ M) (ell a (coprimePart a (Nat.gcd ρ M))) := by
  apply Nat.coprime_of_dvd
  intro q hq hqg hql
  have hqm : q ∣ M := hqg.trans (Nat.gcd_dvd_right ρ M)
  have hqr : q ∣ ρ := hqg.trans (Nat.gcd_dvd_left ρ M)
  have h1 : (q : ℤ) ∣ ((Nat.gcd (ell a (coprimePart a (Nat.gcd ρ M))) M : ℕ) : ℤ) :=
    Int.natCast_dvd_natCast.mpr (Nat.dvd_gcd hql hqm)
  have h2 : (q : ℤ) ∣ (ρ : ℤ) - 1 := h1.trans hH
  have h3 : (q : ℤ) ∣ (ρ : ℤ) := Int.natCast_dvd_natCast.mpr hqr
  have h4 : (q : ℤ) ∣ 1 := by have := dvd_sub h3 h2; simpa using this
  have h5 : (q : ℤ) = 1 := Int.eq_one_of_dvd_one (by positivity) h4
  exact hq.one_lt.ne' (by exact_mod_cast h5)

lemma exists_inv {g ℓ : ℕ} (h : Nat.Coprime g ℓ) : ∃ y : ℕ, g * y ≡ 1 [MOD ℓ] := by
  rcases Nat.lt_or_ge 1 ℓ with hl | hl
  · obtain ⟨y, -, hy⟩ := Nat.exists_mul_mod_eq_one_of_coprime h hl
    exact ⟨y, by unfold Nat.ModEq; rw [hy, Nat.mod_eq_of_lt hl]⟩
  · interval_cases ℓ
    · have : g = 1 := by simpa using h
      subst this
      exact ⟨1, Nat.ModEq.refl _⟩
    · exact ⟨0, Nat.modEq_one⟩

lemma coprime_of_mul_modEq_one {g y ℓ : ℕ} (h : g * y ≡ 1 [MOD ℓ]) :
    Nat.Coprime g ℓ ∧ Nat.Coprime y ℓ := by
  have : Nat.Coprime (g * y) ℓ := by
    unfold Nat.Coprime; rw [h.gcd_eq]; simp
  exact Nat.coprime_mul_iff_left.mp this

/-- Elementary replacement for Dirichlet's theorem (the notes on the stable form section 3.3, Remark 1): a class `c mod L`
with `c` prime to `L` contains a positive integer prime to any given `M`.  Take `c + L P` with `P` the
product of the primes of `M` not dividing `c`. -/
lemma exists_coprime_modEq {c L M : ℕ} (hL : L ≠ 0) (hM : M ≠ 0) (hc : Nat.Coprime c L) :
    ∃ N : ℕ, 0 < N ∧ N ≡ c [MOD L] ∧ Nat.Coprime N M := by
  classical
  obtain ⟨P, hP⟩ : ∃ P : ℕ, P = ∏ q ∈ M.primeFactors.filter (fun q => ¬ q ∣ c), q := ⟨_, rfl⟩
  have hP0 : 0 < P := by
    rw [hP]
    exact Finset.prod_pos
      (fun q hq => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos)
  refine ⟨c + L * P, Nat.add_pos_right c (Nat.mul_pos (Nat.pos_of_ne_zero hL) hP0), ?_, ?_⟩
  · unfold Nat.ModEq
    rw [Nat.add_mul_mod_self_left]
  · apply Nat.coprime_of_dvd
    intro q hq hq1 hq2
    by_cases hqc : q ∣ c
    · have hqLP : q ∣ L * P := (Nat.dvd_add_right hqc).mp hq1
      rcases (Nat.Prime.dvd_mul hq).mp hqLP with hqL | hqP
      · have h1 : q ∣ Nat.gcd c L := Nat.dvd_gcd hqc hqL
        rw [Nat.Coprime.gcd_eq_one hc] at h1
        exact hq.one_lt.ne' (Nat.dvd_one.mp h1)
      · rw [hP] at hqP
        obtain ⟨p, hp, hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp hqP
        have hpp : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
        have hqeq : q = p := (Nat.prime_dvd_prime_iff_eq hq hpp).mp hqp
        subst hqeq
        exact (Finset.mem_filter.mp hp).2 hqc
    · have hqP : q ∣ P := by
        rw [hP]
        exact Finset.dvd_prod_of_mem _
          (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq, hq2, hM⟩, hqc⟩)
      have h1 : q ∣ L * P := dvd_mul_of_dvd_right hqP L
      exact hqc ((Nat.dvd_add_left h1).mp hq1)

lemma exists_N {n₁ n₂ x₁ x₂ M : ℕ} (hn₁ : n₁ ≠ 0) (hn₂ : n₂ ≠ 0) (hM : M ≠ 0)
    (hcomp : x₁ ≡ x₂ [MOD Nat.gcd n₁ n₂]) (hc₁ : Nat.Coprime x₁ n₁) (hc₂ : Nat.Coprime x₂ n₂) :
    ∃ N : ℕ, 0 < N ∧ N ≡ x₁ [MOD n₁] ∧ N ≡ x₂ [MOD n₂] ∧ Nat.Coprime N M := by
  obtain ⟨x, hx1, hx2⟩ := Nat.chineseRemainder' hcomp
  have c1 : Nat.Coprime x n₁ := by unfold Nat.Coprime; rw [hx1.gcd_eq]; exact hc₁
  have c2 : Nat.Coprime x n₂ := by unfold Nat.Coprime; rw [hx2.gcd_eq]; exact hc₂
  have c : Nat.Coprime x (Nat.lcm n₁ n₂) :=
    Nat.Coprime.coprime_dvd_right (Nat.lcm_dvd_mul _ _) (Nat.Coprime.mul_right c1 c2)
  obtain ⟨N, hN0, hN, hNM⟩ := exists_coprime_modEq (Nat.lcm_ne_zero hn₁ hn₂) hM c
  exact ⟨N, hN0, (hN.of_dvd (Nat.dvd_lcm_left _ _)).trans hx1,
    (hN.of_dvd (Nat.dvd_lcm_right _ _)).trans hx2, hNM⟩

/-! ### Proposition D (g odd) -/

theorem propD {a r m M : ℕ} (hm : m ≠ 0) (hM : M ≠ 0) (hmM : m ∣ M)
    (hodd : ¬ Even (Nat.gcd r m)) (hH : CondH a r m) (hG : CondG a r m) :
    LiftPW a r m M := by
  have hcop := coprime_g_ell hH
  have hgm : Nat.gcd r m ∣ m := Nat.gcd_dvd_right r m
  have hgr : Nat.gcd r m ∣ r := Nat.gcd_dvd_left r m
  have hg0 : 0 < Nat.gcd r m := Nat.gcd_pos_of_pos_right r (Nat.pos_of_ne_zero hm)
  have hrm : Nat.Coprime (r / Nat.gcd r m) (m / Nat.gcd r m) :=
    Nat.coprime_div_gcd_div_gcd hg0
  have hcpne : coprimePart a (Nat.gcd r m) ≠ 0 := (cp_pos hg0.ne').ne'
  have hcpc : Nat.Coprime a (coprimePart a (Nat.gcd r m)) := (cp_dvd_self hg0.ne').2.symm
  have hℓ0 : ell a (coprimePart a (Nat.gcd r m)) ≠ 0 := ell_ne_zero hcpne hcpc
  unfold CondH at hH
  unfold CondG at hG
  generalize hℓ : ell a (coprimePart a (Nat.gcd r m)) = ℓ at *
  generalize hg : Nat.gcd r m = g at *
  obtain ⟨y, hy⟩ := exists_inv hcop
  have hgM : g ∣ M := hgm.trans hmM
  have hmg0 : m / g ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hgm) hg0).ne'
  have hcomp : r / g ≡ y [MOD Nat.gcd (m / g) ℓ] := by
    have hdm : Nat.gcd (m / g) ℓ ∣ m := (Nat.gcd_dvd_left _ _).trans (Nat.div_dvd_of_dvd hgm)
    have hdl : Nat.gcd (m / g) ℓ ∣ ℓ := Nat.gcd_dvd_right _ _
    have hdh : ((Nat.gcd (m / g) ℓ : ℕ) : ℤ) ∣ (r : ℤ) - 1 :=
      (Int.natCast_dvd_natCast.mpr (Nat.dvd_gcd hdl hdm)).trans hH
    have hr1 : 1 ≡ r [MOD Nat.gcd (m / g) ℓ] := Nat.modEq_iff_dvd.mpr (by simpa using hdh)
    have h2 : g * (r / g) ≡ g * y [MOD Nat.gcd (m / g) ℓ] := by
      rw [Nat.mul_div_cancel' hgr]
      exact hr1.symm.trans (hy.of_dvd hdl).symm
    exact Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.coprime_dvd_left hdl hcop.symm) h2
  obtain ⟨N, hN0, hN1, hN2, hNM⟩ :=
    exists_N hmg0 hℓ0 hM hcomp hrm (coprime_of_mul_modEq_one hy).2
  have hmod : g * N ≡ r [MOD m] := by
    have h1 := hN1.mul_left' g
    rwa [Nat.mul_div_cancel' hgr, Nat.mul_div_cancel' hgm] at h1
  have hgcd : Nat.gcd (g * N) M = g := by
    obtain ⟨M', hM'⟩ := hgM
    have hc : Nat.Coprime N M' := Nat.Coprime.coprime_dvd_right ⟨g, by rw [hM']; ring⟩ hNM
    rw [hM', Nat.gcd_mul_left, hc, Nat.mul_one]
  refine ⟨g * N, hmod, ?_⟩
  unfold PWConditions CondH CondG CondJacobi
  rw [hgcd]
  refine ⟨?_, hG, fun h => absurd h hodd⟩
  have h1 : 1 ≡ g * N [MOD ℓ] := ((hN2.mul_left g).trans hy).symm
  have h2 : (ℓ : ℤ) ∣ ((g * N : ℕ) : ℤ) - 1 := by
    have := Nat.modEq_iff_dvd.mp h1
    simpa using this
  rw [hℓ]
  exact (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)).trans h2

/-! ### Small arithmetic helpers -/

lemma coprime_lcm {b x y : ℕ} (h1 : Nat.Coprime b x) (h2 : Nat.Coprime b y) :
    Nat.Coprime b (Nat.lcm x y) :=
  Nat.Coprime.coprime_dvd_right (Nat.lcm_dvd_mul x y) (Nat.Coprime.mul_right h1 h2)

lemma odd_of_coprime_two_mul {b a : ℕ} (h : Nat.Coprime b (2 * a)) : Odd b :=
  Nat.coprime_two_right.mp (Nat.Coprime.coprime_dvd_right (dvd_mul_right 2 a) h)

lemma coprime_four_mul {b a : ℕ} (h : Nat.Coprime b (2 * a)) : Nat.Coprime b (4 * a) := by
  have h2 : Nat.Coprime b 2 := Nat.Coprime.coprime_dvd_right (dvd_mul_right 2 a) h
  have : 4 * a = 2 * (2 * a) := by ring
  rw [this]
  exact Nat.Coprime.mul_right h2 h

/-- `(a / b)` depends only on `b` modulo `4a` (for odd `b`): Mathlib's `jacobiSym.mod_right'`. -/
lemma jac_modEq {a b b' : ℕ} (hb : Odd b) (hb' : Odd b') (h : b ≡ b' [MOD 4 * a]) :
    jacobiSym (a : ℤ) b = jacobiSym (a : ℤ) b' := by
  rw [jacobiSym.mod_right' a hb, jacobiSym.mod_right' a hb']
  have h' : b % (4 * a) = b' % (4 * a) := h
  rw [h']

lemma coprime_mod2a {b b' a : ℕ} (h : b ≡ b' [MOD 4 * a]) (hb' : Nat.Coprime b' (2 * a)) :
    Nat.Coprime b (2 * a) := by
  have h2 : b ≡ b' [MOD 2 * a] := h.of_dvd ⟨2, by ring⟩
  unfold Nat.Coprime
  rw [h2.gcd_eq]
  exact hb'

lemma four_mul_dvd {a : ℕ} : 4 * a ∣ 2 * a ^ 2 * (a - 1) := by
  obtain ⟨c, hc⟩ := Nat.even_mul_pred_self a
  refine ⟨c, ?_⟩
  calc 2 * a ^ 2 * (a - 1) = 2 * a * (a * (a - 1)) := by ring
    _ = 2 * a * (c + c) := by rw [hc]
    _ = 4 * a * c := by ring

/-! ### Proposition C (g even: (iii★) gives a good lift at every level) -/

theorem propC {a r m M : ℕ} (ha : a ≠ 0) (hm : m ≠ 0) (hM : M ≠ 0) (_hmM : m ∣ M)
    (hev : Even (Nat.gcd r m)) (hstar : CondIIIstar a r m) : LiftPW a r m M := by
  obtain ⟨u, hu0, hup, hucop, hG1, hodd, hGcop, β, hβ0, hβcop, hβu, hβG, hβj⟩ := hstar hev
  have hgm : Nat.gcd r m ∣ m := Nat.gcd_dvd_right r m
  have hgr : Nat.gcd r m ∣ r := Nat.gcd_dvd_left r m
  have hg0 : 0 < Nat.gcd r m := Nat.gcd_pos_of_pos_right r (Nat.pos_of_ne_zero hm)
  have hrm : Nat.Coprime (r / Nat.gcd r m) (m / Nat.gcd r m) := Nat.coprime_div_gcd_div_gcd hg0
  have hmg0 : m / Nat.gcd r m ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hgm) hg0).ne'
  generalize hg : Nat.gcd r m = g at *
  have hGne : g * u ≠ 0 := Nat.mul_ne_zero hg0.ne' hu0.ne'
  have hℓ0 : ell a (coprimePart a (g * u)) ≠ 0 :=
    ell_ne_zero (cp_pos hGne).ne' (cp_dvd_self hGne).2.symm
  generalize hℓ : ell a (coprimePart a (g * u)) = ℓ at *
  have hβm : Nat.Coprime β (m / g) := by
    have h1 : Nat.Coprime (β * u) (m / g) := by
      unfold Nat.Coprime; rw [hβu.gcd_eq]; exact hrm
    exact (Nat.coprime_mul_iff_left.mp h1).1
  have hβℓ : Nat.Coprime β ℓ := (coprime_of_mul_modEq_one hβG).1
  have hβL : Nat.Coprime β (Nat.lcm (Nat.lcm (m / g) ℓ) (4 * a)) :=
    coprime_lcm (coprime_lcm hβm hβℓ) (coprime_four_mul hβcop)
  have hL0 : Nat.lcm (Nat.lcm (m / g) ℓ) (4 * a) ≠ 0 :=
    Nat.lcm_ne_zero (Nat.lcm_ne_zero hmg0 hℓ0) (by omega)
  obtain ⟨N, hN0, hN, hNM⟩ := exists_coprime_modEq hL0 hM hβL
  have hN1 : N ≡ β [MOD m / g] :=
    hN.of_dvd ((Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_left _ _))
  have hN2 : N ≡ β [MOD ℓ] :=
    hN.of_dvd ((Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_left _ _))
  have hN3 : N ≡ β [MOD 4 * a] := hN.of_dvd (Nat.dvd_lcm_right _ _)
  have hNcop : Nat.Coprime N (2 * a) := coprime_mod2a hN3 hβcop
  have hmod : g * u * N ≡ r [MOD m] := by
    have h1 : N * u ≡ r / g [MOD m / g] := (hN1.mul_right u).trans hβu
    have h2 := h1.mul_left' g
    rw [Nat.mul_div_cancel' hgr, Nat.mul_div_cancel' hgm] at h2
    have e : g * u * N = g * (N * u) := by ring
    rw [e]
    exact h2
  have hgcd : Nat.gcd (g * u * N) M = Nat.gcd (g * u) M :=
    Nat.Coprime.gcd_mul_right_cancel _ hNM
  refine ⟨g * u * N, hmod, ?_⟩
  unfold PWConditions CondH CondG CondJacobi
  rw [hgcd]
  have hg'0 : Nat.gcd (g * u) M ≠ 0 := gcd_ne_zero' hM
  have hg'dvd : Nat.gcd (g * u) M ∣ g * u := Nat.gcd_dvd_left _ _
  refine ⟨?_, ?_, ?_⟩
  · have e : ell a (coprimePart a (Nat.gcd (g * u) M)) ∣ ℓ := by
      rw [← hℓ]; exact ell_dvd_ell (cp_dvd_cp hGne hg'dvd)
    have h1 : 1 ≡ g * u * N [MOD ℓ] := by
      have h3 : g * u * N ≡ g * u * β [MOD ℓ] := hN2.mul_left _
      have h' : β * (g * u) ≡ 1 [MOD ℓ] := hβG
      rw [mul_comm β] at h'
      exact (h3.trans h').symm
    have h2 : (ℓ : ℤ) ∣ ((g * u * N : ℕ) : ℤ) - 1 := by
      have := Nat.modEq_iff_dvd.mp h1
      simpa using this
    exact (Int.natCast_dvd_natCast.mpr ((Nat.gcd_dvd_left _ _).trans e)).trans h2
  · rw [condG_iff hg'0 ha]
    intro p hp hpa
    exact ((Nat.factorization_le_iff_dvd hg'0 hGne).mpr hg'dvd p).trans (hG1 p hp hpa)
  · intro _
    refine ⟨g * u * N, Nat.pos_of_ne_zero (Nat.mul_ne_zero hGne hN0.ne'),
      Nat.ModEq.refl _, ?_⟩
    have hcpg : coprimePart (2 * a) (g * u * N) = coprimePart (2 * a) g * N := by
      rw [cp_mul hGne hN0.ne', cp_mul hg0.ne' hu0.ne', cp_eq_one hu0.ne' hup, mul_one,
        cp_of_coprime hN0.ne' hNcop]
    rw [hcpg, jacobiSym.mul_right' _ (cp_pos hg0.ne').ne' hN0.ne']
    have hog : Odd (ell a (coprimePart a g)) := by
      refine Odd.of_dvd_nat ?_ (ell_dvd_ell (cp_dvd_cp hGne (⟨u, rfl⟩ : g ∣ g * u)))
      rw [hℓ]; exact hodd
    rw [jac_cp_two_a hg0.ne' hog, one_mul,
      jac_modEq (odd_of_coprime_two_mul hNcop) (odd_of_coprime_two_mul hβcop) hN3]
    exact hβj

/-! ### Proposition B (g even: extraction) -/

/-- Pinning (Lemma 2 of the notes on the stable form). -/
lemma pinned {k M ρ p : ℕ} (hk : k ≠ 0) (hM : M ≠ 0) (hkρ : k ≡ ρ [MOD M]) (hp : p.Prime)
    (h : p ^ ((Nat.gcd ρ M).factorization p + 1) ∣ M) :
    k.factorization p = (Nat.gcd ρ M).factorization p := by
  have hg' : Nat.gcd k M = Nat.gcd ρ M := hkρ.gcd_eq
  have hg0 : Nat.gcd ρ M ≠ 0 := gcd_ne_zero' hM
  have h1 : (Nat.gcd ρ M).factorization p ≤ k.factorization p := by
    have : Nat.gcd ρ M ∣ k := by rw [← hg']; exact Nat.gcd_dvd_left k M
    exact (Nat.factorization_le_iff_dvd hg0 hk).mpr this p
  by_contra hne
  have h2 : (Nat.gcd ρ M).factorization p + 1 ≤ k.factorization p := by omega
  have h3 : p ^ ((Nat.gcd ρ M).factorization p + 1) ∣ k :=
    (hp.pow_dvd_iff_le_factorization hk).mpr h2
  have h4 : p ^ ((Nat.gcd ρ M).factorization p + 1) ∣ Nat.gcd ρ M := by
    have h5 : p ^ ((Nat.gcd ρ M).factorization p + 1) ∣ Nat.gcd k M := Nat.dvd_gcd h3 h
    rwa [hg'] at h5
  have := (hp.pow_dvd_iff_le_factorization hg0).mp h4
  omega

lemma odd_order_pow_two {a e : ℕ} (ha : Odd a) (ho : Odd (ell a (2 ^ e))) : 2 ^ e ∣ a - 1 := by
  rcases e with _ | e
  · simp
  · have hc : Nat.Coprime a (2 ^ (e + 1)) :=
      Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr ha)
    have h1 : ell a (2 ^ (e + 1)) ∣ Nat.totient (2 ^ (e + 1)) :=
      ell_dvd_iff.mpr (Nat.ModEq.pow_totient hc)
    rw [Nat.totient_prime_pow_succ Nat.prime_two] at h1
    have h2 : ell a (2 ^ (e + 1)) ∣ 2 ^ e := by simpa using h1
    have h3 : Nat.Coprime (ell a (2 ^ (e + 1))) (2 ^ e) :=
      Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr ho)
    have h4 : ell a (2 ^ (e + 1)) = 1 := Nat.Coprime.eq_one_of_dvd h3 h2
    have h5 : a ^ 1 ≡ 1 [MOD 2 ^ (e + 1)] := ell_dvd_iff.mp (by rw [h4])
    have h6 : 1 ≡ a [MOD 2 ^ (e + 1)] := by simpa using h5.symm
    exact (Nat.modEq_iff_dvd' ha.pos).mp h6

theorem propB {a r m M : ℕ} (ha2 : 2 ≤ a) (hm : m ≠ 0) (hM : M ≠ 0) (hmM : m ∣ M)
    (hM2 : 2 * a ^ 2 * (a - 1) ∣ M) (hev : Even (Nat.gcd r m)) (hlift : LiftPW a r m M) :
    CondIIIstar a r m := by
  have ha : a ≠ 0 := by omega
  intro _
  obtain ⟨r', hr', hH, hG, hJ⟩ := hlift
  have hgm : Nat.gcd r m ∣ m := Nat.gcd_dvd_right r m
  have hgr : Nat.gcd r m ∣ r := Nat.gcd_dvd_left r m
  have hg0 : 0 < Nat.gcd r m := Nat.gcd_pos_of_pos_right r (Nat.pos_of_ne_zero hm)
  have hrm : Nat.Coprime (r / Nat.gcd r m) (m / Nat.gcd r m) := Nat.coprime_div_gcd_div_gcd hg0
  have hgr' : Nat.gcd r m ∣ r' := by rw [← hr'.gcd_eq]; exact Nat.gcd_dvd_left r' m
  have hgM : Nat.gcd r m ∣ M := hgm.trans hmM
  have hgg' : Nat.gcd r m ∣ Nat.gcd r' M := Nat.dvd_gcd hgr' hgM
  have hg'0 : Nat.gcd r' M ≠ 0 := gcd_ne_zero' hM
  have hev' : Even (Nat.gcd r' M) :=
    even_iff_two_dvd.mpr ((even_iff_two_dvd.mp hev).trans hgg')
  have hcop' := coprime_g_ell hH
  have hodd' : Odd (ell a (coprimePart a (Nat.gcd r' M))) := by
    by_contra hne
    have h2 : 2 ∣ ell a (coprimePart a (Nat.gcd r' M)) :=
      even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hne)
    have h3 : 2 ∣ Nat.gcd (Nat.gcd r' M) (ell a (coprimePart a (Nat.gcd r' M))) :=
      Nat.dvd_gcd (even_iff_two_dvd.mp hev') h2
    rw [Nat.Coprime.gcd_eq_one hcop'] at h3
    exact absurd (Nat.dvd_one.mp h3) (by norm_num)
  have hGv : ∀ p : ℕ, p.Prime → p ∣ a →
      (Nat.gcd r' M).factorization p ≤ a.factorization p := by
    have h := hG
    unfold CondG at h
    rwa [condG_iff hg'0 ha] at h
  obtain ⟨k, hk0, hkr', hkj⟩ := hJ hev'
  have hk0' : k ≠ 0 := hk0.ne'
  have hkM : Nat.gcd k M = Nat.gcd r' M := hkr'.gcd_eq
  have hg'k : Nat.gcd r' M ∣ k := by rw [← hkM]; exact Nat.gcd_dvd_left k M
  have hMa : ∀ p : ℕ, p.Prime → p ∣ a → p ^ (a.factorization p + 1) ∣ M := by
    intro p hp hpa
    have h1 : 1 ≤ a.factorization p := (hp.dvd_iff_one_le_factorization ha).mp hpa
    have h2 : p ^ (a.factorization p + 1) ∣ a ^ 2 := by
      have : p ^ (a.factorization p * 2) ∣ a ^ 2 := by
        rw [pow_mul]; exact pow_dvd_pow_of_dvd (Nat.ordProj_dvd a p) 2
      exact (pow_dvd_pow p (by omega)).trans this
    exact h2.trans ((Dvd.intro (2 * (a - 1)) (by ring) : a ^ 2 ∣ 2 * a ^ 2 * (a - 1)).trans hM2)
  have hM2a : ∀ e : ℕ, 2 ^ e ∣ a - 1 → 2 ^ (e + 1) ∣ M := by
    intro e he
    have : 2 ^ (e + 1) ∣ 2 * (a - 1) := by
      rw [pow_succ']; exact Nat.mul_dvd_mul_left 2 he
    exact this.trans ((Dvd.intro (a ^ 2) (by ring) : 2 * (a - 1) ∣ 2 * a ^ 2 * (a - 1)).trans hM2)
  have hpin : ∀ p : ℕ, p.Prime → p ∣ 2 * a →
      k.factorization p = (Nat.gcd r' M).factorization p := by
    intro p hp hp2a
    apply pinned hk0' hM hkr' hp
    by_cases hpa : p ∣ a
    · exact (pow_dvd_pow p (Nat.succ_le_succ (hGv p hp hpa))).trans (hMa p hp hpa)
    · have hp2 : p = 2 := by
        rcases (Nat.Prime.dvd_mul hp).mp hp2a with h | h
        · exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h
        · exact absurd h hpa
      subst hp2
      have haodd : Odd a := by
        rcases Nat.even_or_odd a with h | h
        · exact absurd (even_iff_two_dvd.mp h) hpa
        · exact h
      have hdiv : 2 ^ (Nat.gcd r' M).factorization 2 ∣ a - 1 := by
        apply odd_order_pow_two haodd
        have h1 : 2 ^ (Nat.gcd r' M).factorization 2 ∣ coprimePart a (Nat.gcd r' M) :=
          cp_dvd_of hg'0 (Nat.ordProj_dvd _ 2)
            (Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr haodd))
        exact Odd.of_dvd_nat hodd' (ell_dvd_ell h1)
      exact hM2a _ hdiv
  have hL1M : Nat.lcm (m / Nat.gcd r m) (4 * a) ∣ M :=
    Nat.lcm_dvd ((Nat.div_dvd_of_dvd hgm).trans hmM) (four_mul_dvd.trans hM2)
  generalize hg : Nat.gcd r m = g at *
  obtain ⟨w, hw⟩ := hgg'
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hw
    exact hg'0 hw
  obtain ⟨u, hu⟩ : ∃ u, u = w / coprimePart (2 * a) w := ⟨_, rfl⟩
  have hcw := cp_dvd_self (a := 2 * a) hw0
  have hu_dvd : u ∣ w := by rw [hu]; exact Nat.div_dvd_of_dvd hcw.1
  have hu0 : u ≠ 0 := by
    rw [hu]
    exact (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hw0) hcw.1) (cp_pos hw0)).ne'
  have hvu : ∀ p : ℕ, p.Prime →
      u.factorization p = if p ∣ 2 * a then w.factorization p else 0 := by
    intro p hp
    rw [hu, Nat.factorization_div hcw.1, Finsupp.tsub_apply, cp_fact hw0 hp]
    split_ifs <;> simp
  have hup : ∀ p : ℕ, p.Prime → p ∣ u → p ∣ 2 * a := by
    intro p hp hpu
    by_contra hn
    have := Nat.Prime.factorization_pos_of_dvd hp hu0 hpu
    rw [hvu p hp, if_neg hn] at this
    exact lt_irrefl _ this
  have hGdvd : g * u ∣ Nat.gcd r' M := by rw [hw]; exact Nat.mul_dvd_mul_left g hu_dvd
  have hGne : g * u ≠ 0 := Nat.mul_ne_zero hg0.ne' hu0
  have hvG : ∀ p : ℕ, p.Prime → p ∣ 2 * a →
      (g * u).factorization p = (Nat.gcd r' M).factorization p := by
    intro p hp hp2a
    rw [Nat.factorization_mul hg0.ne' hu0, Finsupp.add_apply, hvu p hp, if_pos hp2a, hw,
      Nat.factorization_mul hg0.ne' hw0, Finsupp.add_apply]
  have hell : ell a (coprimePart a (g * u)) ∣ ell a (coprimePart a (Nat.gcd r' M)) :=
    ell_dvd_ell (cp_dvd_cp hg'0 hGdvd)
  have hGodd : Odd (ell a (coprimePart a (g * u))) := Odd.of_dvd_nat hodd' hell
  have hGcop : Nat.Coprime (g * u) (ell a (coprimePart a (g * u))) :=
    Nat.Coprime.coprime_dvd_right hell (Nat.Coprime.coprime_dvd_left hGdvd hcop')
  have hℓ0 : ell a (coprimePart a (g * u)) ≠ 0 :=
    ell_ne_zero (cp_pos hGne).ne' (cp_dvd_self hGne).2.symm
  generalize hℓ : ell a (coprimePart a (g * u)) = ℓ at *
  obtain ⟨β₀, hkβ⟩ := hGdvd.trans hg'k
  have hβ00 : β₀ ≠ 0 := by
    rintro rfl
    simp at hkβ
    exact hk0' hkβ
  have hβ₀cop : Nat.Coprime β₀ (2 * a) := by
    apply Nat.coprime_of_dvd
    intro p hp hpβ hp2a
    have h1 : k.factorization p = (g * u).factorization p + β₀.factorization p := by
      rw [hkβ, Nat.factorization_mul hGne hβ00, Finsupp.add_apply]
    have h2 := Nat.Prime.factorization_pos_of_dvd hp hβ00 hpβ
    have h3 := hpin p hp hp2a
    rw [hvG p hp hp2a] at h1
    omega
  have hβ₀u : β₀ * u ≡ r / g [MOD m / g] := by
    have h1 : g * (β₀ * u) ≡ r [MOD m] := by
      have e : g * (β₀ * u) = k := by rw [hkβ]; ring
      rw [e]
      exact (hkr'.of_dvd hmM).trans hr'
    have h2 : g * (β₀ * u) ≡ g * (r / g) [MOD g * (m / g)] := by
      rw [Nat.mul_div_cancel' hgr, Nat.mul_div_cancel' hgm]; exact h1
    exact (Nat.ModEq.mul_left_cancel_iff' hg0.ne').mp h2
  have hjac : jacobiSym (a : ℤ) β₀ = 1 := by
    have hcpk : coprimePart (2 * a) k = coprimePart (2 * a) g * β₀ := by
      rw [hkβ, cp_mul hGne hβ00, cp_mul hg0.ne' hu0, cp_eq_one hu0 hup, mul_one,
        cp_of_coprime hβ00 hβ₀cop]
    rw [hcpk, jacobiSym.mul_right' _ (cp_pos hg0.ne').ne' hβ00] at hkj
    have hog : Odd (ell a (coprimePart a g)) := by
      refine Odd.of_dvd_nat ?_ (ell_dvd_ell (cp_dvd_cp hGne (⟨u, rfl⟩ : g ∣ g * u)))
      rw [hℓ]; exact hGodd
    rw [jac_cp_two_a hg0.ne' hog, one_mul] at hkj
    exact hkj
  have hD : g * u * β₀ ≡ 1 [MOD Nat.gcd ℓ M] := by
    have h1 : Nat.gcd ℓ M ∣ Nat.gcd (ell a (coprimePart a (Nat.gcd r' M))) M :=
      Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans hell) (Nat.gcd_dvd_right _ _)
    have h2 : ((Nat.gcd ℓ M : ℕ) : ℤ) ∣ (r' : ℤ) - 1 :=
      (Int.natCast_dvd_natCast.mpr h1).trans hH
    have h3 : 1 ≡ r' [MOD Nat.gcd ℓ M] := Nat.modEq_iff_dvd.mpr (by simpa using h2)
    rw [← hkβ]
    exact (hkr'.of_dvd (Nat.gcd_dvd_right _ _)).trans h3.symm
  obtain ⟨y, hy⟩ := exists_inv hGcop
  have hmg0 : m / g ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hgm) hg0).ne'
  have hL10 : Nat.lcm (m / g) (4 * a) ≠ 0 := Nat.lcm_ne_zero hmg0 (by omega)
  have hcomp : β₀ ≡ y [MOD Nat.gcd (Nat.lcm (m / g) (4 * a)) ℓ] := by
    have hd1 : Nat.gcd (Nat.lcm (m / g) (4 * a)) ℓ ∣ Nat.gcd ℓ M :=
      Nat.dvd_gcd (Nat.gcd_dvd_right _ _) ((Nat.gcd_dvd_left _ _).trans hL1M)
    have hd2 : Nat.gcd (Nat.lcm (m / g) (4 * a)) ℓ ∣ ℓ := Nat.gcd_dvd_right _ _
    have h1 : g * u * β₀ ≡ g * u * y [MOD Nat.gcd (Nat.lcm (m / g) (4 * a)) ℓ] :=
      (hD.of_dvd hd1).trans (hy.of_dvd hd2).symm
    exact Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.coprime_dvd_right hd2 hGcop).symm h1
  obtain ⟨x, hx1, hx2⟩ := Nat.chineseRemainder' hcomp
  obtain ⟨β, hβdef⟩ : ∃ β, β = x + Nat.lcm (m / g) (4 * a) * ℓ := ⟨_, rfl⟩
  have hβ0 : 0 < β := by
    rw [hβdef]
    exact Nat.add_pos_right x (Nat.mul_pos (Nat.pos_of_ne_zero hL10) (Nat.pos_of_ne_zero hℓ0))
  have hβ1 : β ≡ β₀ [MOD Nat.lcm (m / g) (4 * a)] := by
    have : β ≡ x [MOD Nat.lcm (m / g) (4 * a)] := by
      unfold Nat.ModEq; rw [hβdef, Nat.add_mul_mod_self_left]
    exact this.trans hx1
  have hβ2 : β ≡ y [MOD ℓ] := by
    have : β ≡ x [MOD ℓ] := by
      unfold Nat.ModEq; rw [hβdef, Nat.add_mul_mod_self_right]
    exact this.trans hx2
  have hβm : β ≡ β₀ [MOD m / g] := hβ1.of_dvd (Nat.dvd_lcm_left _ _)
  have hβ4 : β ≡ β₀ [MOD 4 * a] := hβ1.of_dvd (Nat.dvd_lcm_right _ _)
  have hβcop : Nat.Coprime β (2 * a) := coprime_mod2a hβ4 hβ₀cop
  have hβu : β * u ≡ r / g [MOD m / g] := (hβm.mul_right u).trans hβ₀u
  refine ⟨u, Nat.pos_of_ne_zero hu0, hup, ?_, ?_, by rw [hℓ]; exact hGodd,
    by rw [hℓ]; exact hGcop, β, hβ0, hβcop, hβu, ?_, ?_⟩
  · have h1 : Nat.Coprime (β * u) (m / g) := by
      unfold Nat.Coprime; rw [hβu.gcd_eq]; exact hrm
    exact (Nat.coprime_mul_iff_left.mp h1).2
  · intro p hp hpa
    rw [hvG p hp (dvd_mul_of_dvd_right hpa 2)]
    exact hGv p hp hpa
  · rw [hℓ]
    have h1 : y * (g * u) ≡ 1 [MOD ℓ] := by rw [mul_comm]; exact hy
    exact (hβ2.mul_right (g * u)).trans h1
  · exact (jac_modEq (odd_of_coprime_two_mul hβcop) (odd_of_coprime_two_mul hβ₀cop) hβ4).trans hjac

/-! ### Theorem A -/

lemma M0_facts {a m : ℕ} (ha : 2 ≤ a) (hm : m ≠ 0) :
    M0 a m ≠ 0 ∧ m ∣ M0 a m ∧ 2 * a ^ 2 * (a - 1) ∣ M0 a m := by
  have hpos : 2 * a ^ 2 * (a - 1) ≠ 0 :=
    Nat.mul_ne_zero (Nat.mul_ne_zero two_ne_zero (pow_ne_zero 2 (by omega))) (by omega)
  exact ⟨Nat.lcm_ne_zero hm hpos, Nat.dvd_lcm_left _ _, Nat.dvd_lcm_right _ _⟩

lemma toTarget {a r m : ℕ} (ha : 2 ≤ a) (hm : m ≠ 0) (h : LiftPW a r m (M0 a m)) :
    Target a r m := by
  obtain ⟨hM0, hmM, hM2⟩ := M0_facts ha hm
  by_cases hev : Even (Nat.gcd r m)
  · exact Or.inr ⟨hev, propB ha hm hM0 hmM hM2 hev h⟩
  · obtain ⟨r', hr', hP⟩ := h
    have hc := coarsen (by omega) hm hM0 hmM hP
    exact Or.inl ⟨hev, condH_congr hr' hc.1, condG_congr hr' hc.2.1⟩

lemma fromTarget {a r m M : ℕ} (ha : 2 ≤ a) (hm : m ≠ 0) (hM : M ≠ 0) (hmM : m ∣ M)
    (h : Target a r m) : LiftPW a r m M := by
  rcases h with ⟨hev, hH, hG⟩ | ⟨hev, hstar⟩
  · exact propD hm hM hmM hev hH hG
  · exact propC (by omega) hm hM hmM hev hstar

/-- **Theorem A of the notes on the stable form (Theorem 1.5 of the paper).** -/
theorem theoremA : TheoremA := by
  intro a r m ha hm
  have hm0 : m ≠ 0 := hm.ne'
  obtain ⟨hM0, hmM, hM2⟩ := M0_facts ha hm0
  refine ⟨⟨fun h => h _ (Nat.pos_of_ne_zero hM0) hmM, fun h M hM hmM' => ?_⟩, ?_, ?_⟩
  · exact fromTarget ha hm0 hM.ne' hmM' (toTarget ha hm0 h)
  · exact toTarget ha hm0
  · exact fromTarget ha hm0 hM0 hmM

/-- The sentence after Theorem A (fidelity review, C1): for `g` odd, `StablePW` is the same as
`PWConditions` for the class itself. -/
theorem theoremA_odd : TheoremAOdd := by
  intro a r m ha hm hodd
  have hA := theoremA a r m ha hm
  have hiff : Target a r m ↔ PWConditions a r m := by
    unfold Target PWConditions
    constructor
    · rintro (⟨_, hH, hG⟩ | ⟨hev, _⟩)
      · exact ⟨hH, hG, fun hev => absurd hev hodd⟩
      · exact absurd hev hodd
    · rintro ⟨hH, hG, _⟩
      exact Or.inl ⟨hodd, hH, hG⟩
  exact (hA.1.trans hA.2).trans hiff

/-! ### Controls (the definitions and the theorem are not vacuous) -/

lemma cp_3_26 : coprimePart 3 26 = 26 := by decide +kernel
lemma cp_6_26 : coprimePart 6 26 = 13 := by decide +kernel
lemma cp_2_5 : coprimePart 2 5 = 5 := by decide +kernel
lemma cp_2_2 : coprimePart 2 2 = 1 := by decide +kernel

lemma ell_3_26 : ell 3 26 = 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  unfold ell
  exact orderOf_eq_prime (by decide +kernel) (by decide +kernel)

lemma ell_2_5 : ell 2 5 = 4 := by
  unfold ell
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨by decide +kernel, ?_⟩
  intro m hm hm0
  interval_cases m <;> decide +kernel

lemma ell_2_1 : ell 2 1 = 1 := by
  unfold ell
  exact orderOf_eq_one_iff.mpr (by decide +kernel)

/-- Positive control: PW's conditions hold for base 3 and the class 26 mod 52 (which contains the
pseudoprime 286), so the class has a lift to the modulus 52 itself. -/
theorem control_lift_3_26_52 : LiftPW 3 26 52 52 := by
  refine ⟨26, Nat.ModEq.refl _, ?_, ?_, ?_⟩
  · unfold CondH
    rw [show Nat.gcd 26 52 = 26 by norm_num, cp_3_26, ell_3_26]
    norm_num
  · unfold CondG
    rw [show Nat.gcd 26 52 = 26 by norm_num, cp_3_26]
    norm_num
  · unfold CondJacobi
    intro _
    refine ⟨26, by norm_num, Nat.ModEq.refl _, ?_⟩
    norm_num [cp_6_26]

/-- Positive control for the target: base 3, class 26 mod 52, `g = 26` even; `u = 1`, `β = 11`. -/
theorem control_target_3_26_52 : Target 3 26 52 := by
  right
  refine ⟨by rw [show Nat.gcd 26 52 = 26 by norm_num]; decide, ?_⟩
  intro _
  rw [show Nat.gcd 26 52 = 26 by norm_num]
  refine ⟨1, by norm_num, fun p hp hpu => ?_, by norm_num, ?_, ?_, ?_, 11, by norm_num, ?_, ?_, ?_, ?_⟩
  · exact absurd (Nat.dvd_one.mp hpu) hp.one_lt.ne'
  · intro p hp hpa
    have : ¬ p ∣ 26 := by
      intro hd
      have h3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hpa
      subst h3
      omega
    simp [Nat.factorization_eq_zero_of_not_dvd this]
  · rw [mul_one, cp_3_26, ell_3_26]
    decide
  · rw [mul_one, cp_3_26, ell_3_26]
    norm_num
  · norm_num
  · norm_num [Nat.ModEq]
  · rw [mul_one, cp_3_26, ell_3_26]
    decide
  · norm_num

/-- By Theorem A, the class 26 mod 52 (base 3) is stably admissible. -/
theorem control_stable_3_26_52 : StablePW 3 26 52 :=
  ((theoremA 3 26 52 (by norm_num) (by norm_num)).1.mpr
    ((theoremA 3 26 52 (by norm_num) (by norm_num)).2.mpr control_target_3_26_52))

/-- Negative control (g odd): PW's own example `a = 2, r = 15, m = 20` fails (i) (`g = 5`, `h = 4`), so
by Theorem A the class is not stably admissible (no lift to `M0 2 20` satisfies PW's conditions). -/
theorem control_not_stable_2_15_20 : ¬ StablePW 2 15 20 := by
  intro h
  have hA := theoremA 2 15 20 (by norm_num) (by norm_num)
  have hT : Target 2 15 20 := hA.2.mp (hA.1.mp h)
  unfold Target at hT
  rw [show Nat.gcd 15 20 = 5 by norm_num] at hT
  rcases hT with ⟨_, hH, _⟩ | ⟨hev, _⟩
  · unfold CondH at hH
    rw [show Nat.gcd 15 20 = 5 by norm_num, cp_2_5, ell_2_5] at hH
    norm_num at hH
  · exact absurd hev (by decide)

/-- Negative control (g even, (ii) fails): the class 0 mod 4 for base 2 is not stably admissible
(`g = 4`, and (G1) needs `v_2(4u) ≤ v_2(2) = 1`). -/
theorem control_not_stable_2_0_4 : ¬ StablePW 2 0 4 := by
  intro h
  have hA := theoremA 2 0 4 (by norm_num) (by norm_num)
  have hT : Target 2 0 4 := hA.2.mp (hA.1.mp h)
  unfold Target at hT
  rw [show Nat.gcd 0 4 = 4 by norm_num] at hT
  rcases hT with ⟨hev, _⟩ | ⟨_, hstar⟩
  · exact hev (by decide)
  · unfold CondIIIstar at hstar
    rw [show Nat.gcd 0 4 = 4 by norm_num] at hstar
    obtain ⟨u, hu0, -, -, hG1, -⟩ := hstar (by decide)
    have h2 := hG1 2 Nat.prime_two (dvd_refl 2)
    rw [Nat.Prime.factorization_self Nat.prime_two] at h2
    have h4 : 2 ^ 2 ∣ 4 * u := ⟨u, by norm_num⟩
    have := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp h4
    omega

/-- Positive control (g even): the class 0 mod 2 for base 2 (which contains pseudoprimes such as 161038)
is stably admissible. -/
theorem control_stable_2_0_2 : StablePW 2 0 2 := by
  have hA := theoremA 2 0 2 (by norm_num) (by norm_num)
  refine hA.1.mpr (hA.2.mpr ?_)
  right
  refine ⟨by rw [show Nat.gcd 0 2 = 2 by norm_num]; decide, ?_⟩
  intro _
  rw [show Nat.gcd 0 2 = 2 by norm_num]
  refine ⟨1, by norm_num, fun p hp hpu => ?_, by norm_num, ?_, ?_, ?_, 1, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact absurd (Nat.dvd_one.mp hpu) hp.one_lt.ne'
  · intro p hp hpa
    have h2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hpa
    subst h2
    simp [Nat.Prime.factorization_self Nat.prime_two]
  · rw [mul_one, cp_2_2, ell_2_1]; decide
  · rw [mul_one, cp_2_2, ell_2_1]; norm_num
  · exact Nat.modEq_one
  · rw [mul_one, cp_2_2, ell_2_1]; exact Nat.modEq_one
  · exact jacobiSym.one_right _

/-- PW's conditions hold for base 3 and the class 26 mod 104 (`PWDisproof.lean`, `cond_3_26_104`). -/
theorem control_pw_3_26_104 : PWConditions 3 26 104 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold CondH
    rw [show Nat.gcd 26 104 = 26 by norm_num, cp_3_26, ell_3_26]
    norm_num
  · unfold CondG
    rw [show Nat.gcd 26 104 = 26 by norm_num, cp_3_26]
    norm_num
  · unfold CondJacobi
    intro _
    refine ⟨26, by norm_num, Nat.ModEq.refl _, ?_⟩
    norm_num [cp_6_26]

lemma cp_3_78 : coprimePart 3 78 = 26 := by decide +kernel

/-- (iii★) fails for base 3 and the class 26 mod 104 (by hand in the notes on the stable form section 4: `u ∈ {1, 3}`,
`u = 3` violates (G3), and `u = 1` forces `β ≡ 5 (mod 12)`, where `(3/β) = -1`). -/
theorem not_target_3_26_104 : ¬ Target 3 26 104 := by
  have hg : Nat.gcd 26 104 = 26 := by norm_num
  unfold Target
  rw [hg]
  rintro (⟨hev, -⟩ | ⟨-, hstar⟩)
  · exact hev (by decide)
  · unfold CondIIIstar at hstar
    rw [hg] at hstar
    obtain ⟨u, hu0, hup, hucop, hG1, hodd, hGcop, β, hβ0, hβcop, hβu, hβG, hβj⟩ :=
      hstar (by decide)
    norm_num at hucop hβu
    have hu_odd : Odd u := Nat.coprime_two_right.mp
      (Nat.Coprime.coprime_dvd_right (by norm_num : 2 ∣ 4) hucop)
    have hu3 : ∀ {d : ℕ}, Nat.Prime d → d ∣ u → d = 3 := by
      intro d hd hdu
      have h6 : d ∣ 2 * 3 := hup d hd hdu
      have : d = 2 ∨ d = 3 := by
        rcases (Nat.Prime.dvd_mul hd).mp h6 with h | h
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hd Nat.prime_two).mp h)
        · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hd Nat.prime_three).mp h)
      rcases this with h2 | h3
      · subst h2
        exact absurd (hu_odd.of_dvd_nat hdu) (by decide)
      · exact h3
    obtain ⟨k, hk⟩ : ∃ k, u = 3 ^ k := ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd hu0.ne' hu3⟩
    have hkle : k ≤ 1 := by
      by_contra hk2
      have h9 : 3 ^ 2 ∣ 26 * u := by
        rw [hk]
        exact Dvd.dvd.mul_left (pow_dvd_pow 3 (by omega)) 26
      have h1 := hG1 3 Nat.prime_three (dvd_refl 3)
      rw [Nat.Prime.factorization_self Nat.prime_three] at h1
      have := (Nat.prime_three.pow_dvd_iff_le_factorization (by positivity)).mp h9
      omega
    have hcases : u = 1 ∨ u = 3 := by
      interval_cases k
      · left; simpa using hk
      · right; simpa using hk
    rcases hcases with rfl | rfl
    · rw [show 26 * 1 = 26 by norm_num, cp_3_26, ell_3_26] at hβG
      have hβodd : Odd β := odd_of_coprime_two_mul hβcop
      have h4 : β % 4 = 1 := by simpa [Nat.ModEq] using hβu
      have h3 : (β * 26) % 3 = 1 := hβG
      rw [jacobiSym.mod_right' 3 hβodd, show β % (4 * 3) = 5 by omega] at hβj
      norm_num at hβj
    · rw [show 26 * 3 = 78 by norm_num, cp_3_78, ell_3_26] at hGcop
      norm_num at hGcop

/-- The class 26 mod 104 for base 3 satisfies PW's conditions (`control_pw_3_26_104`) but is not
stably admissible: no lift to `M0 3 104` satisfies them, so the class is not stably admissible.  (For
PW's counterexample, `PWDisproof.lean` shows that the class has no pseudoprime.) -/
theorem control_not_stable_3_26_104 : ¬ StablePW 3 26 104 := by
  intro h
  have hA := theoremA 3 26 104 (by norm_num) (by norm_num)
  exact not_target_3_26_104 (hA.2.mp (hA.1.mp h))

/-- Positive control (g odd, the fidelity review C4): the class 1 mod 2 for base 2 (`g = 1`) satisfies PW's conditions
and is stably admissible, by `theoremA_odd`. -/
theorem control_stable_2_1_2 : StablePW 2 1 2 := by
  refine (theoremA_odd 2 1 2 (by norm_num) (by norm_num) (by decide)).mpr ?_
  refine ⟨?_, ?_, fun hev => absurd hev (by decide)⟩
  · unfold CondH
    simp
  · unfold CondG
    have h1 : coprimePart 2 (Nat.gcd 1 2) = 1 := by decide +kernel
    rw [h1]
    norm_num

end PW

open PW in
#print axioms PW.theoremA
open PW in
#print axioms PW.control_lift_3_26_52
open PW in
#print axioms PW.control_target_3_26_52
open PW in
#print axioms PW.control_stable_3_26_52
open PW in
#print axioms PW.control_not_stable_2_15_20
open PW in
#print axioms PW.control_not_stable_2_0_4
open PW in
#print axioms PW.control_stable_2_0_2
open PW in
#print axioms PW.control_pw_3_26_104
open PW in
#print axioms PW.not_target_3_26_104
open PW in
#print axioms PW.control_not_stable_3_26_104
open PW in
#print axioms PW.theoremA_odd
open PW in
#print axioms PW.control_stable_2_1_2
