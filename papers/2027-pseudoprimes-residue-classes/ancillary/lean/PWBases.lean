/-
  Standalone statement file (31 Dec 2026): imports only Mathlib.

  Theorem 2 of the notes on the bases (Theorem 1.6 of the paper): the bases `a ≥ 2` for which Pomerance and
  Wagstaff's conjecture holds as printed.  A base is "PW-true" (`PWTrue`) if, in every residue class `r mod m`
  with `gcd(r, m)` even, PW's conditions (i)-(iii) imply the condition (iii★) (the paper,
  Definition 4.1).  Theorem 2: `a` is PW-true if and only if `BaseCondition a`, with `a = s b^2`, `s` squarefree:
  `s = 1`, or `s = 2`, or `s` is a prime `≡ 1 (mod 8)`; and `(s/q) = 1` for every odd prime `q ∣ a` with `q ∤ s`.
  The "only if" direction, with the paper's Lemma 4.2 (Lean `PW.lemmaN` of `PWDisproof.lean`, whose proof is copied in
  `PWBases.lean`), gives `PrintedFails`: for every base `a ≥ 2` that is not PW-true, some class satisfies (i)-(iii)
  and contains no base-`a` pseudoprime.

  The definitions `coprimePart`, `ell`, `IsPseudoprime`, `CondH`, `CondG`, `CondJacobi`, `PWConditions`,
  `NoPseudoprimeInClass`, `CondIIIstar`, `LemmaN` are copied verbatim (names, bodies, docstrings) from
  `PWStatement.lean` (source: C. Pomerance and S. S. Wagstaff, Jr., "Some thoughts on
  pseudoprimes", arXiv:2103.00679; Bull. Cl. Sci. Math. Nat. Sci. Math. 46 (2021) 53-72).  The new definitions
  are `sqfPart`, `BaseCondition`, `PWTrue`, `Theorem2`, `PrintedFails`, `SqfPartSpec` and the controls, and
  (fidelity review, C3) `PWConjectureAt`, `PWConjectureExistsAt` (the per-base forms of `PWStatement.lean`'s `PWConjecture` and
  `PWConjectureExists`, bodies copied literally with `a` fixed) and `PrintedFailsBothForms`.
  Nothing here is proved; the proofs are in `PWBases.lean`, which begins with a byte-identical copy of this file.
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

/-- PW, p. 1: "a pseudoprime base `a` is a composite number `n` with `aⁿ ≡ a (mod n)`", `a > 1`.
No condition `gcd(a, n) = 1` and no oddness of `n` is required (even and non-coprime `n` are allowed;
PW p. 2: "`n` is a base-`a` pseudoprime if and only if `ℓ_a(n_a) ∣ n - 1` and `n / n_a ∣ a`"). -/
def IsPseudoprime (a n : ℕ) : Prop :=
  1 < n ∧ ¬ n.Prime ∧ a ^ n ≡ a [MOD n]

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

/-- The residue class `r (mod m)` contains no base-`a` pseudoprime. -/
def NoPseudoprimeInClass (a r m : ℕ) : Prop :=
  ∀ n : ℕ, n ≡ r [MOD m] → ¬ IsPseudoprime a n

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

/-- Lemma N (every base): if a class `r (mod m)` with `gcd(r, m)` even contains a base-`a`
pseudoprime, then `h ∣ r - 1` and (iii★) hold. -/
def LemmaN : Prop :=
  ∀ a r m : ℕ, 2 ≤ a → 0 < m → Even (Nat.gcd r m) →
    (∃ n : ℕ, n ≡ r [MOD m] ∧ IsPseudoprime a n) → CondH a r m ∧ CondIIIstar a r m

/-! ### The squarefree part and the condition of Theorem 2 (the notes on the bases, section 2) -/

/-- The squarefree part `s = sqf(a)` of `a`, in the literal form: the product of the primes `p` that divide `a`
to an odd power.  The notes on the bases writes `a = s·b²` with `s` squarefree; `SqfPartSpec` below says that `sqfPart` has this
property (it is proved in `PWBases.lean`). -/
def sqfPart (a : ℕ) : ℕ := ∏ p ∈ a.primeFactors, if Odd (a.factorization p) then p else 1

/-- The notes on the bases, section 2: for `a ≥ 1`, `a = s·b²` with `b ≥ 1` and `s = sqfPart a` squarefree. -/
def SqfPartSpec : Prop :=
  ∀ a : ℕ, 0 < a → Squarefree (sqfPart a) ∧ ∃ b : ℕ, 0 < b ∧ a = sqfPart a * b ^ 2

/-- The notes on the bases, Theorem 2 (the third form, section 0 "Plain status"): with `s = sqf(a)`,
"`s = 1`, or `s = 2`, or `s` is a prime `≡ 1 (mod 8)`; and `(s/q) = 1` for every odd prime `q ∣ a` with
`q ∤ s`".  (`(s/q)` is the Jacobi (= Legendre) symbol `jacobiSym s q`.) -/
def BaseCondition (a : ℕ) : Prop :=
  (sqfPart a = 1 ∨ sqfPart a = 2 ∨ ((sqfPart a).Prime ∧ sqfPart a % 8 = 1)) ∧
  ∀ q : ℕ, q.Prime → Odd q → q ∣ a → ¬ q ∣ sqfPart a →
    jacobiSym ((sqfPart a : ℕ) : ℤ) q = 1

/-- The notes on the bases, section 0: the base `a` is *PW-true* if, in every class `r mod m` with `gcd(r, m)` even, PW's
conditions (i)-(iii) (`PWConditions`) imply (iii★) (`CondIIIstar`, the paper, Definition 4.1).  By Lemma N of
`PWDisproof.lean` (`PW.lemmaN`), a class that satisfies (i)-(iii) and not (iii★) contains no base-`a` pseudoprime; for
a PW-true base no such class exists (PW's conjecture as printed is then not refuted by this mechanism). -/
def PWTrue (a : ℕ) : Prop :=
  ∀ r m : ℕ, 0 < m → Even (Nat.gcd r m) → PWConditions a r m → CondIIIstar a r m

/-- **Theorem 2 of the notes on the bases** (its review: passed after repairs; Lemma Z replaces Lemma Q): a base `a ≥ 2`
is PW-true if and only if `BaseCondition a`. -/
def Theorem2 : Prop :=
  ∀ a : ℕ, 2 ≤ a → (PWTrue a ↔ BaseCondition a)

/-- Corollary 2' of the notes on the bases, the part that does not depend on the paper's Theorems 1.3 and 1.4 (the lower
bounds `x^{1/108-ε}`): for every base `a ≥ 2` outside `BaseCondition`, PW's conjecture as printed fails, in
both forms (infinitely many, at least one): some class `r mod m` satisfies PW's conditions (i)-(iii) and
contains no base-`a` pseudoprime. -/
def PrintedFails : Prop :=
  ∀ a : ℕ, 2 ≤ a → ¬ BaseCondition a →
    ∃ r m : ℕ, 0 < m ∧ PWConditions a r m ∧ NoPseudoprimeInClass a r m

/-- PW's conjecture as printed ("infinitely many base-`a` pseudoprimes `n ≡ r (mod m)`"), for one fixed base
`a`: the per-base form of `PWConjecture` of `PWStatement.lean`, whose body
is copied literally with `a` fixed. -/
def PWConjectureAt (a : ℕ) : Prop :=
  ∀ r m : ℕ, 0 < m → PWConditions a r m →
    {n : ℕ | n ≡ r [MOD m] ∧ IsPseudoprime a n}.Infinite

/-- The existence form of PW's conjecture for one fixed base `a`: the per-base form of `PWConjectureExists`
of `PWStatement.lean`, whose body is copied literally with `a` fixed. -/
def PWConjectureExistsAt (a : ℕ) : Prop :=
  ∀ r m : ℕ, 0 < m → PWConditions a r m →
    ∃ n : ℕ, n ≡ r [MOD m] ∧ IsPseudoprime a n

/-- Corollary 2' of the notes on the bases (the part of `PrintedFails`) as a statement about the conjecture itself: for
every base `a ≥ 2` outside `BaseCondition`, PW's conjecture as printed fails in both forms, the existence
form and the infinite form, for that base. -/
def PrintedFailsBothForms : Prop :=
  ∀ a : ℕ, 2 ≤ a → ¬ BaseCondition a → ¬ PWConjectureExistsAt a ∧ ¬ PWConjectureAt a

/-! ### Controls -/

/-- `BaseCondition` holds for the bases `2, 4, 8, 9, 17, 98` (the notes on the bases, section 0 and the Remark by the shape
of `a`: `2, 8, 98` are `2b²` with every odd prime factor of `b` `≡ ±1 (mod 8)`, `4` and `9` are squares, `17` is
a prime `≡ 1 (mod 8)`). -/
def Control_BaseCondition_true : Prop :=
  BaseCondition 2 ∧ BaseCondition 4 ∧ BaseCondition 8 ∧ BaseCondition 9 ∧ BaseCondition 17 ∧
    BaseCondition 98

/-- `BaseCondition` fails for `3, 5, 6, 11, 15, 18` (the notes on the bases, section 0 and the Remark by the shape of `a`:
`3` and `11` are `≡ 3 (mod 4)`, `5 ≡ 5 (mod 8)`, `6` and `15` have `s` composite, `18 = 2·3²` has the odd
prime `3` with `(2/3) = -1`). -/
def Control_BaseCondition_false : Prop :=
  ¬ BaseCondition 3 ∧ ¬ BaseCondition 5 ∧ ¬ BaseCondition 6 ∧ ¬ BaseCondition 11 ∧ ¬ BaseCondition 15 ∧
    ¬ BaseCondition 18

/-- Further `BaseCondition` controls (fidelity review, C2).  `33 = 3·11` and `65 = 5·13` have `s` composite and odd
(the `Prime` conjunct); `153 = 9·17` has `s = 17`, a prime `≡ 1 (mod 8)`, but the odd prime `q = 3 ∣ a`,
`3 ∤ 17`, has `(17/3) = -1` (the Jacobi clause for `s` a prime `≡ 1 (mod 8)`); `657 = 9·73` has `s = 73`,
a prime `≡ 1 (mod 8)`, and the only such `q` is `3` with `(73/3) = 1`, so `BaseCondition 657` holds. -/
def Control_BaseCondition_more : Prop :=
  ¬ BaseCondition 33 ∧ ¬ BaseCondition 65 ∧ ¬ BaseCondition 153 ∧ BaseCondition 657

/-- The least failing classes of the notes on the bases, section 0 (found by computation, checked from the definitions
in the notes on the bases): base `6`, the class `38 mod 304`, satisfies (i)-(iii) and not (iii★). -/
def Control_failing_6_38_304 : Prop := PWConditions 6 38 304 ∧ ¬ CondIIIstar 6 38 304

/-- Base `15`, the class `22 mod 264`: (i)-(iii) hold and (iii★) fails (the notes on the bases, section 0). -/
def Control_failing_15_22_264 : Prop := PWConditions 15 22 264 ∧ ¬ CondIIIstar 15 22 264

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

lemma gcd_ne_zero' {r M : ℕ} (hM : M ≠ 0) : Nat.gcd r M ≠ 0 :=
  (Nat.gcd_pos_of_pos_right r (Nat.pos_of_ne_zero hM)).ne'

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
/-! ### Lemma N (copied from `PWDisproof.lean`; used only for `printedFails`) -/

/-- If `n` is even with `aⁿ ≡ a (mod n)`, then `a` is a square modulo `n`: `b = a^(n/2)`. -/
lemma sq_of_even {a n : ℕ} (hn : a ^ n ≡ a [MOD n]) (h2 : 2 ∣ n) :
    ∃ b : ℕ, b ^ 2 ≡ a [MOD n] := by
  obtain ⟨t, rfl⟩ := h2
  refine ⟨a ^ t, ?_⟩
  rw [← pow_mul, mul_comm t 2]
  exact hn

/-- If `n` is even, `aⁿ ≡ a (mod n)`, `K ∣ n` and `K` is coprime to `a`, then `(a / K) = 1`. -/
lemma jacobi_one {a n K : ℕ} (hn : a ^ n ≡ a [MOD n]) (h2 : 2 ∣ n) (hK : K ∣ n)
    (hc : Nat.Coprime a K) : jacobiSym (a : ℤ) K = 1 := by
  obtain ⟨b, hb⟩ := sq_of_even hn h2
  have hbK : b ^ 2 ≡ a [MOD K] := hb.of_dvd hK
  have hcop : Nat.Coprime (b ^ 2) K := by
    have := hbK.gcd_eq
    unfold Nat.Coprime at hc ⊢
    rw [this]; exact hc
  have hcop' : Nat.Coprime b K := (Nat.coprime_pow_left_iff (by norm_num) b K).mp hcop
  have hint : ((b : ℤ) ^ 2) % (K : ℤ) = (a : ℤ) % (K : ℤ) := by
    have := Int.natCast_modEq_iff.mpr hbK
    simpa [Int.ModEq] using this
  rw [← jacobiSym.mod_left' hint]
  apply jacobiSym.sq_one'
  rw [Int.gcd_natCast_natCast]
  exact hcop'

lemma ell_dvd_of {a d k : ℕ} (hk : a ^ k ≡ 1 [MOD d]) : ell a d ∣ k := by
  unfold ell
  rw [orderOf_dvd_iff_pow_eq_one]
  have := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hk
  simpa using this

lemma ell_dvd_pred {a n d : ℕ} (hn : a ^ n ≡ a [MOD n]) (hd : d ∣ n) (hc : Nat.Coprime a d)
    (hn1 : 1 ≤ n) : ell a d ∣ n - 1 := by
  apply ell_dvd_of
  have h1 : a ^ n ≡ a [MOD d] := hn.of_dvd hd
  have h2 : a ^ (n - 1) * a ≡ 1 * a [MOD d] := by
    rw [← pow_succ, Nat.sub_add_cancel hn1, one_mul]; exact h1
  exact Nat.ModEq.cancel_right_of_coprime (Nat.Coprime.symm hc) h2

lemma val_le {a n p : ℕ} (hp : p.Prime) (hpa : p ∣ a) (ha : a ≠ 0)
    (hn : a ^ n ≡ a [MOD n]) (hn2 : 2 ≤ n) : n.factorization p ≤ a.factorization p := by
  by_contra hlt
  push_neg at hlt
  have hn0 : n ≠ 0 := by omega
  have hc1 : 1 ≤ a.factorization p := (hp.dvd_iff_one_le_factorization ha).mp hpa
  have hdiv_n : p ^ (a.factorization p + 1) ∣ n :=
    (hp.pow_dvd_iff_le_factorization hn0).mpr hlt
  have h1 : a ^ n ≡ a [MOD p ^ (a.factorization p + 1)] := hn.of_dvd hdiv_n
  have hpc : p ^ a.factorization p ∣ a :=
    (hp.pow_dvd_iff_le_factorization ha).mpr le_rfl
  have h2 : p ^ (a.factorization p + 1) ∣ a ^ n := by
    have : p ^ (a.factorization p * n) ∣ a ^ n := by
      rw [pow_mul]; exact pow_dvd_pow_of_dvd hpc n
    exact (pow_dvd_pow p (by nlinarith)).trans this
  have h3 : a ≡ 0 [MOD p ^ (a.factorization p + 1)] :=
    h1.symm.trans (Nat.modEq_zero_iff_dvd.mpr h2)
  exact Nat.pow_succ_factorization_not_dvd ha hp (Nat.modEq_zero_iff_dvd.mp h3)

theorem lemmaN : LemmaN := by
  intro a r m ha hm hge ⟨n, hnr, hnp⟩
  obtain ⟨hn1, -, hpow⟩ := hnp
  have hn1' : 1 ≤ n := hn1.le
  have hn0 : n ≠ 0 := by omega
  have ha0 : a ≠ 0 := by omega
  obtain ⟨g, hg⟩ : ∃ g, g = Nat.gcd r m := ⟨_, rfl⟩
  rw [← hg] at hge
  have hgn : Nat.gcd n m = g := by rw [hg]; exact hnr.gcd_eq
  have hgn_dvd : g ∣ n := by rw [← hgn]; exact Nat.gcd_dvd_left n m
  have hgm : g ∣ m := by rw [hg]; exact Nat.gcd_dvd_right r m
  have hgr : g ∣ r := by rw [hg]; exact Nat.gcd_dvd_left r m
  have hgpos : 0 < g := by rw [hg]; exact Nat.gcd_pos_of_pos_right r hm
  have hn_even : 2 ∣ n := (even_iff_two_dvd.mp hge).trans hgn_dvd
  have hn_odd : Odd (n - 1) := by
    obtain ⟨t, ht⟩ := hn_even
    exact ⟨t - 1, by omega⟩
  -- (i)
  have hH : CondH a r m := by
    unfold CondH
    rw [← hg]
    have hd : coprimePart a g ∣ n := (cp_dvd_self (a := a) hgpos.ne').1.trans hgn_dvd
    have hc : Nat.Coprime a (coprimePart a g) := (cp_dvd_self (a := a) hgpos.ne').2.symm
    have h1 : ell a (coprimePart a g) ∣ n - 1 := ell_dvd_pred hpow hd hc hn1'
    have h2 : Nat.gcd (ell a (coprimePart a g)) m ∣ n - 1 := (Nat.gcd_dvd_left _ _).trans h1
    have h3 : ((Nat.gcd (ell a (coprimePart a g)) m : ℕ) : ℤ) ∣ (n : ℤ) - 1 := by
      have := Int.natCast_dvd_natCast.mpr h2
      rwa [Nat.cast_sub hn1', Nat.cast_one] at this
    have h4 : ((Nat.gcd (ell a (coprimePart a g)) m : ℕ) : ℤ) ∣ (r : ℤ) - (n : ℤ) :=
      (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)).trans
        ((Nat.modEq_iff_dvd).mp hnr)
    have := dvd_add h4 h3
    simpa using this
  refine ⟨hH, ?_⟩
  unfold CondIIIstar
  rw [← hg]
  intro _
  -- decomposition n = g K, r = g r', m = g m'
  obtain ⟨K, hK⟩ := hgn_dvd
  obtain ⟨r', hr'⟩ := hgr
  obtain ⟨m', hm'⟩ := hgm
  have hrg : r / g = r' := by rw [hr']; exact Nat.mul_div_cancel_left r' hgpos
  have hmg : m / g = m' := by rw [hm']; exact Nat.mul_div_cancel_left m' hgpos
  rw [hrg, hmg]
  have hK0 : K ≠ 0 := by rintro rfl; omega
  have hKm : Nat.Coprime K m' := by
    have := Nat.coprime_div_gcd_div_gcd (m := n) (n := m) (by rw [hgn]; exact hgpos)
    rw [hgn] at this
    have e1 : n / g = K := by rw [hK]; exact Nat.mul_div_cancel_left K hgpos
    rwa [e1, hmg] at this
  have hcongr : K ≡ r' [MOD m'] := by
    have : g * K ≡ g * r' [MOD g * m'] := by rw [← hK, ← hr', ← hm']; exact hnr
    exact (Nat.ModEq.mul_left_cancel_iff' hgpos.ne').mp this
  obtain ⟨hNdvd, hNcop⟩ := cp_dvd_self (a := 2 * a) hK0
  have hN0 : 0 < coprimePart (2 * a) K := cp_pos hK0
  have hmax : ∀ d, d ∣ K → Nat.Coprime d (2 * a) → d ≤ coprimePart (2 * a) K :=
    fun d h1 h2 => cp_le hK0 h1 h2
  generalize coprimePart (2 * a) K = N at hNdvd hNcop hN0 hmax
  obtain ⟨u, hu⟩ := hNdvd
  have hu0 : 0 < u := by
    rcases Nat.eq_zero_or_pos u with h | h
    · rw [h] at hu; simp at hu; exact absurd hu hK0
    · exact h
  have hGn : g * u ∣ n := ⟨N, by rw [hK, hu]; ring⟩
  have hG0 : g * u ≠ 0 := (Nat.mul_pos hgpos hu0).ne'
  have hdG : coprimePart a (g * u) ∣ n := (cp_dvd_self (a := a) hG0).1.trans hGn
  have hcG : Nat.Coprime a (coprimePart a (g * u)) := (cp_dvd_self (a := a) hG0).2.symm
  have hell : ell a (coprimePart a (g * u)) ∣ n - 1 := ell_dvd_pred hpow hdG hcG hn1'
  refine ⟨u, hu0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp hpu
    by_contra hnp2
    have hcp : Nat.Coprime p (2 * a) := (Nat.Prime.coprime_iff_not_dvd hp).mpr hnp2
    have hdv : p * N ∣ K := by
      rw [hu, mul_comm p N]
      exact Nat.mul_dvd_mul_left N hpu
    have hle := hmax (p * N) hdv (Nat.Coprime.mul hcp hNcop)
    have := hp.two_le
    nlinarith
  · exact Nat.Coprime.coprime_dvd_left ⟨N, by rw [hu]; ring⟩ hKm
  · intro p hp hpa
    have h1 : (g * u).factorization p ≤ n.factorization p :=
      (Nat.factorization_le_iff_dvd hG0 hn0).mpr hGn p
    exact h1.trans (val_le hp hpa ha0 hpow (by omega))
  · exact Odd.of_dvd_nat hn_odd hell
  · apply Nat.eq_one_of_dvd_one
    have h1 : Nat.gcd (g * u) (ell a (coprimePart a (g * u))) ∣ n :=
      (Nat.gcd_dvd_left _ _).trans hGn
    have h2 : Nat.gcd (g * u) (ell a (coprimePart a (g * u))) ∣ n - 1 :=
      (Nat.gcd_dvd_right _ _).trans hell
    have h3 : Nat.gcd (g * u) (ell a (coprimePart a (g * u))) ∣ n - (n - 1) := by
      first | exact Nat.dvd_sub h1 h2 | exact Nat.dvd_sub' h1 h2
    have e : n - (n - 1) = 1 := by omega
    rwa [e] at h3
  · refine ⟨N, hN0, hNcop, ?_, ?_, ?_⟩
    · have : N * u = K := hu.symm
      rw [this]; exact hcongr
    · have e : N * (g * u) = n := by rw [hK, hu]; ring
      rw [e]
      exact ((Nat.modEq_iff_dvd' hn1').mpr hell).symm
    · have hNn : N ∣ n := ⟨g * u, by rw [hK, hu]; ring⟩
      have hNa : Nat.Coprime a N :=
        (Nat.Coprime.coprime_dvd_right (dvd_mul_left a 2) hNcop).symm
      exact jacobi_one hpow hn_even hNn hNa

/-! ### The squarefree part -/

lemma sqfPart_fact {a : ℕ} (ha : a ≠ 0) (p : ℕ) :
    (sqfPart a).factorization p = if Odd (a.factorization p) then 1 else 0 := by
  classical
  unfold sqfPart
  have hne : ∀ q ∈ a.primeFactors, (if Odd (a.factorization q) then q else 1) ≠ 0 := by
    intro q hq
    have := (Nat.prime_of_mem_primeFactors hq).pos
    split_ifs <;> omega
  rw [Nat.factorization_prod hne, Finsupp.finset_sum_apply]
  have h1 : ∀ q ∈ a.primeFactors,
      (if Odd (a.factorization q) then q else 1).factorization p =
        if q = p then (if Odd (a.factorization p) then 1 else 0) else 0 := by
    intro q hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    by_cases hqq : q = p
    · subst hqq
      by_cases h : Odd (a.factorization q) <;> simp [h, hqp.factorization]
    · by_cases h : Odd (a.factorization q) <;>
        simp [h, hqp.factorization, Finsupp.single_apply, hqq]
  rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq']
  by_cases hpm : p ∈ a.primeFactors
  · simp [hpm]
  · rw [if_neg hpm]
    have : ¬ Odd (a.factorization p) := by
      intro hodd
      apply hpm
      by_cases hp : p.Prime
      · rw [Nat.mem_primeFactors]
        refine ⟨hp, ?_, ha⟩
        exact (hp.dvd_iff_one_le_factorization ha).mpr (by obtain ⟨k, hk⟩ := hodd; omega)
      · rw [Nat.factorization_eq_zero_of_not_prime _ hp] at hodd
        simp at hodd
    simp [this]

lemma sqfPart_ne_zero {a : ℕ} (ha : a ≠ 0) : sqfPart a ≠ 0 := by
  unfold sqfPart
  refine Finset.prod_ne_zero_iff.mpr fun q hq => ?_
  have := (Nat.prime_of_mem_primeFactors hq).pos
  split_ifs <;> omega

lemma sqfPart_squarefree {a : ℕ} (ha : a ≠ 0) : Squarefree (sqfPart a) := by
  rw [Nat.squarefree_iff_factorization_le_one (sqfPart_ne_zero ha)]
  intro p
  rw [sqfPart_fact ha]
  split_ifs <;> omega

lemma exists_sq_mul {a : ℕ} (ha : a ≠ 0) : ∃ b : ℕ, 0 < b ∧ a = sqfPart a * b ^ 2 := by
  classical
  let f : ℕ →₀ ℕ := Finsupp.mapRange (fun e => e / 2) (by simp) a.factorization
  have hf : ∀ p ∈ f.support, p.Prime := by
    intro p hp
    have h1 : p ∈ a.factorization.support := Finsupp.support_mapRange hp
    exact Nat.prime_of_mem_primeFactors (by simpa using h1)
  have hb : (f.prod (· ^ ·)).factorization = f := Nat.prod_pow_factorization_eq_self hf
  have hb0 : f.prod (· ^ ·) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (hf p hp).ne_zero
  refine ⟨f.prod (· ^ ·), Nat.pos_of_ne_zero hb0, ?_⟩
  have hs0 := sqfPart_ne_zero ha
  refine Nat.eq_of_factorization_eq ha (Nat.mul_ne_zero hs0 (pow_ne_zero 2 hb0)) fun p => ?_
  rw [Nat.factorization_mul hs0 (pow_ne_zero 2 hb0), Finsupp.add_apply, Nat.factorization_pow,
    Finsupp.smul_apply, hb, sqfPart_fact ha]
  simp only [f, Finsupp.mapRange_apply, smul_eq_mul]
  by_cases h : Odd (a.factorization p)
  · have := Nat.odd_iff.mp h
    rw [if_pos h]
    omega
  · have := Nat.not_odd_iff.mp h
    rw [if_neg h]
    omega

theorem sqfPartSpec : SqfPartSpec := by
  intro a ha
  exact ⟨sqfPart_squarefree ha.ne', exists_sq_mul ha.ne'⟩

/-! ### Jacobi symbol helpers -/

lemma jac_sq_mul {s b β : ℕ} (h : Nat.Coprime b β) :
    jacobiSym ((s * b ^ 2 : ℕ) : ℤ) β = jacobiSym (s : ℤ) β := by
  push_cast
  rw [jacobiSym.mul_left, jacobiSym.sq_one' (by rw [Int.gcd_natCast_natCast]; exact h), mul_one]

lemma jac_left_one_of_primes (β : ℕ) :
    ∀ N : ℕ, N ≠ 0 → (∀ p : ℕ, p.Prime → p ∣ N → jacobiSym (p : ℤ) β = 1) →
      jacobiSym (N : ℤ) β = 1 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN0 h
    rcases Nat.lt_or_ge N 2 with hN | hN
    · have : N = 1 := by omega
      subst this
      simp
    · obtain ⟨p, hp, hpN⟩ := Nat.exists_prime_and_dvd (by omega : N ≠ 1)
      obtain ⟨q, rfl⟩ := hpN
      have hq0 : q ≠ 0 := by rintro rfl; simp at hN0
      push_cast
      rw [jacobiSym.mul_left, h p hp (dvd_mul_right _ _), one_mul]
      exact ih q (by have := hp.two_le; nlinarith [Nat.pos_of_ne_zero hq0]) hq0
        (fun p' hp' hd => h p' hp' (dvd_mul_of_dvd_right hd _))

lemma jac_modEq_left {x y p : ℕ} (h : x ≡ y [MOD p]) :
    jacobiSym (x : ℤ) p = jacobiSym (y : ℤ) p := by
  have hint : (x : ℤ) % (p : ℤ) = (y : ℤ) % (p : ℤ) := by
    have := Int.natCast_modEq_iff.mpr h
    simpa [Int.ModEq] using this
  exact jacobiSym.mod_left' hint

lemma jac_pm_one {x p : ℕ} (h : Nat.Coprime x p) :
    jacobiSym (x : ℤ) p = 1 ∨ jacobiSym (x : ℤ) p = -1 :=
  jacobiSym.eq_one_or_neg_one (by rw [Int.gcd_natCast_natCast]; exact h)

lemma exists_nonres {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ ν : ℕ, jacobiSym (ν : ℤ) p = -1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  obtain ⟨x, hx⟩ := FiniteField.exists_nonsquare hchar
  refine ⟨x.val, ?_⟩
  rw [ZMod.nonsquare_iff_jacobiSym_eq_neg_one]
  simpa using hx

/-! ### Lemma Z (Bang-Zsigmondy for a prime exponent): a prime `q` with `ℓ_A(q) = p` -/

lemma exists_prime_ell_eq {A p : ℕ} (hA : 2 ≤ A) (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ q : ℕ, q.Prime ∧ ell A q = p := by
  classical
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hpodd : Odd p := hp.odd_of_ne_two hp2
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℕ, Φ = ∑ i ∈ Finset.range p, A ^ i := ⟨_, rfl⟩
  -- Φ > p
  have hΦp : p < Φ := by
    have hsub : ({0, p - 1} : Finset ℕ) ⊆ Finset.range p := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_range]
      omega
    have h1 := Finset.sum_le_sum_of_subset (f := fun i => A ^ i) hsub
    rw [Finset.sum_pair (by omega)] at h1
    have h2 : p ≤ A ^ (p - 1) := by
      have h3 : p - 1 < 2 ^ (p - 1) := Nat.lt_two_pow_self
      have h4 : 2 ^ (p - 1) ≤ A ^ (p - 1) := Nat.pow_le_pow_left hA _
      omega
    rw [hΦ]
    simp only [pow_zero] at h1
    omega
  have hΦ0 : Φ ≠ 0 := by omega
  -- the cast of Φ in a field/ring
  have hcast : ∀ (R : Type) [CommRing R], ((Φ : ℕ) : R) = ∑ i ∈ Finset.range p, ((A : R)) ^ i := by
    intro R _
    rw [hΦ]
    simp
  -- a prime divisor of Φ different from p
  obtain ⟨q, hq, hqΦ, hqp⟩ : ∃ q : ℕ, q.Prime ∧ q ∣ Φ ∧ q ≠ p := by
    by_contra hno
    push_neg at hno
    have hpow : Φ = p ^ Φ.primeFactorsList.length :=
      Nat.eq_prime_pow_of_unique_prime_dvd hΦ0 (fun {d} hd hdv => hno d hd hdv)
    have he : 2 ≤ Φ.primeFactorsList.length := by
      by_contra hlt
      push_neg at hlt
      have : Φ.primeFactorsList.length = 0 ∨ Φ.primeFactorsList.length = 1 := by omega
      rcases this with h | h
      · rw [h] at hpow; simp at hpow; omega
      · rw [h] at hpow; simp at hpow; omega
    have hp2Φ : p ^ 2 ∣ Φ := by
      rw [hpow]; exact pow_dvd_pow p he
    have hpΦ : p ∣ Φ := (dvd_pow_self p (by norm_num : 2 ≠ 0)).trans hp2Φ
    -- A ≡ 1 mod p
    haveI : Fact p.Prime := ⟨hp⟩
    have hz : ((Φ : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff Φ p).mpr hpΦ
    rw [hcast (ZMod _)] at hz
    have hpow1 : (A : ZMod p) ^ p = 1 := by
      have := geom_sum_mul (A : ZMod p) p
      rw [hz, zero_mul] at this
      exact (sub_eq_zero.mp this.symm)
    have hA1 : (A : ZMod p) = 1 := by
      rw [← hpow1]
      exact (ZMod.pow_card (A : ZMod p)).symm
    have hmod : A ≡ 1 [MOD p] := by
      have := (ZMod.natCast_eq_natCast_iff A 1 p).mp (by simpa using hA1)
      exact this
    obtain ⟨c, hc⟩ : ∃ c : ℕ, A = 1 + p * c := by
      have h1 : p ∣ A - 1 := (Nat.modEq_iff_dvd' (by omega)).mp hmod.symm
      obtain ⟨c, hc⟩ := h1
      exact ⟨c, by omega⟩
    have hsq := odd_sq_dvd_geom_sum₂_sub (R := ℤ) (p := p) (1 : ℤ) (c : ℤ) hpodd
    simp only [one_pow, mul_one] at hsq
    have hsum : (∑ i ∈ Finset.range p, ((1 : ℤ) + (p : ℤ) * (c : ℤ)) ^ i) = (Φ : ℤ) := by
      rw [hΦ]
      simp [hc]
    rw [hsum] at hsq
    have hp2Φ' : ((p : ℤ)) ^ 2 ∣ (Φ : ℤ) := by exact_mod_cast hp2Φ
    have h5 : ((p : ℤ)) ^ 2 ∣ (p : ℤ) := by
      have := dvd_sub hp2Φ' hsq
      simpa using this
    have h6 : p ^ 2 ∣ p := by exact_mod_cast h5
    have := Nat.le_of_dvd hp.pos h6
    nlinarith
  -- the order
  haveI : Fact q.Prime := ⟨hq⟩
  have hz : ((Φ : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff Φ q).mpr hqΦ
  rw [hcast (ZMod _)] at hz
  have hpow1 : (A : ZMod q) ^ p = 1 := by
    have := geom_sum_mul (A : ZMod q) p
    rw [hz, zero_mul] at this
    exact (sub_eq_zero.mp this.symm)
  have hApq : A ^ p ≡ 1 [MOD q] := by
    have := (ZMod.natCast_eq_natCast_iff (A ^ p) 1 q).mp (by simpa using hpow1)
    exact this
  have hdvd : ell A q ∣ p := ell_dvd_iff.mpr hApq
  refine ⟨q, hq, ?_⟩
  rcases (Nat.dvd_prime hp).mp hdvd with h1 | h1
  · exfalso
    have hA1 : (A : ZMod q) = 1 := by
      unfold ell at h1
      exact orderOf_eq_one_iff.mp h1
    have hp0 : ((p : ℕ) : ZMod q) = 0 := by
      rw [hA1] at hz
      simpa using hz
    have : q ∣ p := (ZMod.natCast_eq_zero_iff p q).mp hp0
    exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp this)
  · exact h1

/-- `ℓ_a(q) = p` forces `q ∤ a`, `p ∣ q - 1` (so `q ≡ 1 (mod p)`, `q > p`). -/
lemma ell_prime_facts {a q p : ℕ} (hq : q.Prime) (h : ell a q = p) (hp : p.Prime) :
    Nat.Coprime a q ∧ p ∣ q - 1 := by
  have hpow : a ^ p ≡ 1 [MOD q] := by rw [← h]; exact pow_ell
  have hc : Nat.Coprime a q := by
    have h1 : Nat.Coprime (a ^ p) q := by
      unfold Nat.Coprime; rw [hpow.gcd_eq]; simp
    exact (Nat.coprime_pow_left_iff hp.pos a q).mp h1
  refine ⟨hc, ?_⟩
  have h2 : ell a q ∣ Nat.totient q := ell_dvd_iff.mpr (Nat.ModEq.pow_totient hc)
  rw [h, Nat.totient_prime hq] at h2
  exact h2

/-! ### CRT helper with one extra modulus -/

lemma exists_N_extra {Q ℓ F x₁ x₂ x₃ M : ℕ} (hQ : Q ≠ 0) (hℓ : ℓ ≠ 0) (hF : F ≠ 0) (hM : M ≠ 0)
    (hcomp : x₁ ≡ x₂ [MOD Nat.gcd Q ℓ]) (hc₁ : Nat.Coprime x₁ Q) (hc₂ : Nat.Coprime x₂ ℓ)
    (hFℓ : Nat.Coprime F ℓ) (hx₃ : x₃ ≡ x₁ [MOD Nat.gcd Q F]) (hc₃ : Nat.Coprime x₃ F) :
    ∃ N : ℕ, 0 < N ∧ N ≡ x₁ [MOD Q] ∧ N ≡ x₂ [MOD ℓ] ∧ N ≡ x₃ [MOD F] ∧ Nat.Coprime N M := by
  obtain ⟨R', h1, h2⟩ := Nat.chineseRemainder' hx₃.symm
  have c1 : Nat.Coprime R' Q := by unfold Nat.Coprime; rw [h1.gcd_eq]; exact hc₁
  have c2 : Nat.Coprime R' F := by unfold Nat.Coprime; rw [h2.gcd_eq]; exact hc₃
  have c : Nat.Coprime R' (Nat.lcm Q F) :=
    Nat.Coprime.coprime_dvd_right (Nat.lcm_dvd_mul _ _) (Nat.Coprime.mul_right c1 c2)
  have hd : Nat.gcd (Nat.lcm Q F) ℓ ∣ Nat.gcd Q ℓ := by
    apply Nat.dvd_gcd _ (Nat.gcd_dvd_right _ _)
    have h3 : Nat.gcd (Nat.lcm Q F) ℓ ∣ Q * F :=
      (Nat.gcd_dvd_left _ _).trans (Nat.lcm_dvd_mul _ _)
    have h4 : Nat.Coprime (Nat.gcd (Nat.lcm Q F) ℓ) F :=
      Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_right _ _) hFℓ.symm
    exact h4.dvd_of_dvd_mul_right h3
  have hcomp' : R' ≡ x₂ [MOD Nat.gcd (Nat.lcm Q F) ℓ] := by
    have h5 : R' ≡ x₁ [MOD Nat.gcd Q ℓ] := h1.of_dvd (Nat.gcd_dvd_left _ _)
    exact (h5.trans hcomp).of_dvd hd
  obtain ⟨N, hN0, hN1, hN2, hNM⟩ :=
    exists_N (Nat.lcm_ne_zero hQ hF) hℓ hM hcomp' c hc₂
  exact ⟨N, hN0, (hN1.of_dvd (Nat.dvd_lcm_left _ _)).trans h1, hN2,
    (hN1.of_dvd (Nat.dvd_lcm_right _ _)).trans h2, hNM⟩


/-! ## The "only if" direction: classes that satisfy (i)-(iii) and not (iii★) -/

lemma ell_eq_one_of_dvd_two {a d : ℕ} (hd : d ∣ 2) (hc : Nat.Coprime a d) : ell a d = 1 := by
  have h2 : d = 1 ∨ d = 2 := (Nat.dvd_prime Nat.prime_two).mp hd
  apply Nat.eq_one_of_dvd_one
  apply ell_dvd_iff.mpr
  rcases h2 with rfl | rfl
  · exact Nat.modEq_one
  · have hodd : Odd a := by
      rcases Nat.even_or_odd a with h | h
      · exfalso
        have h1 : 2 ∣ Nat.gcd a 2 := Nat.dvd_gcd (even_iff_two_dvd.mp h) dvd_rfl
        rw [hc.gcd_eq_one] at h1
        omega
      · exact h
    have := Nat.odd_iff.mp hodd
    unfold Nat.ModEq
    rw [pow_one]
    omega

lemma not_star_of_u1 {a r m g Q R : ℕ} (hg : Nat.gcd r m = g) (hQ : m / g = Q) (hR : r / g = R)
    (hev : Even g)
    (hu1 : ∀ u : ℕ, 0 < u → (∀ p : ℕ, p.Prime → p ∣ u → p ∣ 2 * a) → Nat.Coprime u Q →
        (∀ p : ℕ, p.Prime → p ∣ a → (g * u).factorization p ≤ a.factorization p) →
        Odd (ell a (coprimePart a (g * u))) →
        Nat.Coprime (g * u) (ell a (coprimePart a (g * u))) → u = 1)
    (hβ : ∀ β : ℕ, 0 < β → Nat.Coprime β (2 * a) → β ≡ R [MOD Q] →
        β * g ≡ 1 [MOD ell a (coprimePart a g)] → jacobiSym (a : ℤ) β ≠ 1) :
    ¬ CondIIIstar a r m := by
  intro h
  unfold CondIIIstar at h
  rw [hg] at h
  obtain ⟨u, hu0, hup, hucop, hG1, hodd, hGcop, β, hβ0, hβcop, hβu, hβG, hβj⟩ := h hev
  rw [hQ] at hucop
  have hu := hu1 u hu0 hup hucop hG1 hodd hGcop
  subst hu
  rw [hQ, hR] at hβu
  simp only [mul_one] at hβu hβG
  exact hβ β hβ0 hβcop hβu hβG hβj

lemma core_fail {a g Q R : ℕ} (hg : 0 < g) (hQ : 0 < Q) (hcop : Nat.Coprime R Q) (hev : Even g)
    (hH : ((Nat.gcd (ell a (coprimePart a g)) (g * Q) : ℕ) : ℤ) ∣ ((g * R : ℕ) : ℤ) - 1)
    (hG : g / coprimePart a g ∣ a)
    (hJ : ∃ k : ℕ, 0 < k ∧ k ≡ g * R [MOD g * Q] ∧
      jacobiSym (a : ℤ) (coprimePart (2 * a) k) = 1)
    (hu : ∀ u : ℕ, 0 < u → (∀ p : ℕ, p.Prime → p ∣ u → p ∣ 2 * a) → Nat.Coprime u Q →
        (∀ p : ℕ, p.Prime → p ∣ a → (g * u).factorization p ≤ a.factorization p) →
        Odd (ell a (coprimePart a (g * u))) →
        Nat.Coprime (g * u) (ell a (coprimePart a (g * u))) → u = 1)
    (hβ : ∀ β : ℕ, 0 < β → Nat.Coprime β (2 * a) → β ≡ R [MOD Q] →
        β * g ≡ 1 [MOD ell a (coprimePart a g)] → jacobiSym (a : ℤ) β ≠ 1) :
    ∃ r m : ℕ, 0 < m ∧ Even (Nat.gcd r m) ∧ PWConditions a r m ∧ ¬ CondIIIstar a r m := by
  have hgcd : Nat.gcd (g * R) (g * Q) = g := by
    rw [Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]
  have hmg : g * Q / g = Q := Nat.mul_div_cancel_left Q hg
  have hrg : g * R / g = R := Nat.mul_div_cancel_left R hg
  refine ⟨g * R, g * Q, Nat.mul_pos hg hQ, by rw [hgcd]; exact hev, ?_,
    not_star_of_u1 hgcd hmg hrg hev hu hβ⟩
  unfold PWConditions
  refine ⟨?_, ?_, ?_⟩
  · unfold CondH; rw [hgcd]; exact hH
  · unfold CondG; rw [hgcd]; exact hG
  · unfold CondJacobi; intro _; exact hJ

lemma coprime_beta_b {a b s β : ℕ} (hab : a = s * b ^ 2) (hβ : Nat.Coprime β (2 * a)) :
    Nat.Coprime b β := by
  have hba : b ∣ a := ⟨s * b, by rw [hab]; ring⟩
  have h1 : Nat.Coprime β a := Nat.Coprime.coprime_dvd_right (dvd_mul_left a 2) hβ
  exact (Nat.Coprime.coprime_dvd_right hba h1).symm

lemma jac_a_eq_s {a b s β : ℕ} (hab : a = s * b ^ 2) (hβ : Nat.Coprime β (2 * a)) :
    jacobiSym (a : ℤ) β = jacobiSym (s : ℤ) β := by
  have := jac_sq_mul (s := s) (coprime_beta_b hab hβ)
  rwa [← hab] at this

lemma fact_two_mul_pow {p v t : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (2 * p ^ v).factorization t = (if t = 2 then 1 else 0) + (if t = p then v else 0) := by
  rw [Nat.factorization_mul (by norm_num) (pow_ne_zero v hp.ne_zero), Finsupp.add_apply,
    Nat.prime_two.factorization, hp.factorization_pow]
  simp [Finsupp.single_apply, eq_comm]

/-! ### Case I: an odd prime `p ∣ a`, `p ∤ s`, `(s/p) = -1` -/

lemma caseI {a p : ℕ} (ha : 2 ≤ a) (hp : p.Prime) (hp2 : p ≠ 2) (hpa : p ∣ a)
    (hps : ¬ p ∣ sqfPart a) (hj : jacobiSym ((sqfPart a : ℕ) : ℤ) p = -1) :
    ∃ r m : ℕ, 0 < m ∧ Even (Nat.gcd r m) ∧ PWConditions a r m ∧ ¬ CondIIIstar a r m := by
  have ha0 : a ≠ 0 := by omega
  obtain ⟨b, hb0, hab⟩ := exists_sq_mul ha0
  obtain ⟨s, hs⟩ : ∃ s, s = sqfPart a := ⟨_, rfl⟩
  rw [← hs] at hab hps hj
  obtain ⟨v, hv⟩ : ∃ v, v = a.factorization p := ⟨_, rfl⟩
  obtain ⟨a', ha'⟩ : ∃ a', a' = a / p ^ v := ⟨_, rfl⟩
  have hdec : p ^ v * a' = a := by rw [ha', hv]; exact Nat.ordProj_mul_ordCompl_eq_self a p
  have hv1 : 1 ≤ v := by rw [hv]; exact (hp.dvd_iff_one_le_factorization ha0).mp hpa
  have hpa' : ¬ p ∣ a' := by rw [ha', hv]; exact Nat.not_dvd_ordCompl hp ha0
  have ha'0 : a' ≠ 0 := by
    rintro h
    rw [h, mul_zero] at hdec
    omega
  have hsa' : s ∣ a' := by
    have hcop : Nat.Coprime s (p ^ v) :=
      Nat.Coprime.pow_right v ((Nat.Prime.coprime_iff_not_dvd hp).mpr hps).symm
    have : s ∣ p ^ v * a' := by rw [hdec]; exact ⟨b ^ 2, hab⟩
    exact hcop.dvd_of_dvd_mul_left this
  have hcop2 : Nat.Coprime p 2 := (Nat.coprime_primes hp Nat.prime_two).mpr hp2
  have hcop4 : Nat.Coprime p 4 := by
    have := Nat.Coprime.pow_right 2 hcop2
    simpa using this
  have hcopa' : Nat.Coprime p a' := (Nat.Prime.coprime_iff_not_dvd hp).mpr hpa'
  have hcopQ : Nat.Coprime p (4 * a') := Nat.Coprime.mul_right hcop4 hcopa'
  have hg0 : 0 < 2 * p ^ v := Nat.mul_pos (by norm_num) (pow_pos hp.pos v)
  have hgne : 2 * p ^ v ≠ 0 := hg0.ne'
  have hfg : ∀ t : ℕ, (2 * p ^ v).factorization t =
      (if t = 2 then 1 else 0) + (if t = p then v else 0) := fun t => fact_two_mul_pow hp hp2
  have hgp : (2 * p ^ v).factorization p = v := by
    rw [hfg p]; simp [hp2]
  -- cp a g divides 2
  have hcpd := cp_dvd_self (a := a) hgne
  have hcpd2 : coprimePart a (2 * p ^ v) ∣ 2 := by
    have h1 : Nat.Coprime (coprimePart a (2 * p ^ v)) p :=
      Nat.Coprime.coprime_dvd_right hpa hcpd.2
    have h2 : Nat.Coprime (coprimePart a (2 * p ^ v)) (p ^ v) := Nat.Coprime.pow_right v h1
    exact h2.dvd_of_dvd_mul_right hcpd.1
  have hell1 : ell a (coprimePart a (2 * p ^ v)) = 1 :=
    ell_eq_one_of_dvd_two hcpd2 hcpd.2.symm
  apply core_fail (a := a) (g := 2 * p ^ v) (Q := 4 * a') (R := p) hg0
    (Nat.mul_pos (by norm_num) (Nat.pos_of_ne_zero ha'0))
    hcopQ (even_two_mul _)
  · rw [hell1]; simp
  · rw [condG_iff hgne ha0]
    intro t ht hta
    rw [hfg t]
    by_cases htp : t = p
    · have hh : a.factorization p = v := hv.symm
      rw [htp]; simp [hp2, hh]
    · by_cases ht2 : t = 2
      · subst ht2
        have : 1 ≤ a.factorization 2 := (Nat.prime_two.dvd_iff_one_le_factorization ha0).mp hta
        simp [htp]
        omega
      · simp [htp, ht2]
  · refine ⟨2 * p ^ v * p, Nat.mul_pos hg0 hp.pos, Nat.ModEq.refl _, ?_⟩
    have : coprimePart (2 * a) (2 * p ^ v * p) = 1 := by
      apply cp_eq_one (Nat.mul_pos hg0 hp.pos).ne'
      intro q hq hqd
      rcases (Nat.Prime.dvd_mul hq).mp hqd with h1 | h1
      · rcases (Nat.Prime.dvd_mul hq).mp h1 with h2 | h2
        · exact dvd_mul_of_dvd_left h2 a
        · exact (hq.dvd_of_dvd_pow h2 |>.trans hpa).mul_left 2
      · exact (h1.trans hpa).mul_left 2
    rw [this]
    exact jacobiSym.one_right _
  · intro u hu0 hup hucop hG1 _ _
    by_contra hne
    obtain ⟨q, hq, hqu⟩ := Nat.exists_prime_and_dvd hne
    have hq2a := hup q hq hqu
    have hqp : q = p := by
      by_contra hqp
      have hq4 : q ∣ 4 * a' := by
        have h1 : q ∣ 2 * (p ^ v * a') := by rw [hdec]; exact hq2a
        rcases (Nat.Prime.dvd_mul hq).mp h1 with h2 | h2
        · exact (h2.trans (by norm_num : 2 ∣ 4)).trans (dvd_mul_right _ _)
        · rcases (Nat.Prime.dvd_mul hq).mp h2 with h3 | h3
          · exact absurd ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h3)) hqp
          · exact dvd_mul_of_dvd_right h3 4
      have h5 : q ∣ Nat.gcd u (4 * a') := Nat.dvd_gcd hqu hq4
      rw [Nat.Coprime.gcd_eq_one hucop] at h5
      exact hq.one_lt.ne' (Nat.dvd_one.mp h5)
    rw [hqp] at hqu
    have h1 := hG1 p hp hpa
    rw [Nat.factorization_mul hgne hu0.ne', Finsupp.add_apply, hgp, ← hv] at h1
    have h2 : 1 ≤ u.factorization p := (hp.dvd_iff_one_le_factorization hu0.ne').mp hqu
    omega
  · intro β hβ0 hβc hβm _ h1
    have e := jac_a_eq_s hab hβc
    have hβodd : Odd β := odd_of_coprime_two_mul hβc
    have hpodd : Odd p := hp.odd_of_ne_two hp2
    have hmod : β ≡ p [MOD 4 * s] := hβm.of_dvd (Nat.mul_dvd_mul_left 4 hsa')
    have e2 := jac_modEq hβodd hpodd hmod
    rw [e, e2, hj] at h1
    norm_num at h1

/-! ### Case II: `s` a prime `≡ 5 (mod 8)` -/

lemma jac_two_mod {a s b Q β : ℕ} (hab : a = s * b ^ 2) (hs8 : s % 8 = 5) (hsQ : s ∣ Q)
    (hβ : Nat.Coprime β (2 * a)) (hβQ : β ≡ 2 [MOD Q]) : jacobiSym (a : ℤ) β = -1 := by
  have hβodd : Odd β := odd_of_coprime_two_mul hβ
  have hsodd : Odd s := by rw [Nat.odd_iff]; omega
  rw [jac_a_eq_s hab hβ,
    jacobiSym.quadratic_reciprocity_one_mod_four (by omega : s % 4 = 1) hβodd]
  have h2 : jacobiSym (β : ℤ) s = jacobiSym ((2 : ℕ) : ℤ) s := jac_modEq_left (hβQ.of_dvd hsQ)
  rw [h2]
  have h3 := jacobiSym.at_two hsodd
  rw [Nat.cast_ofNat, h3, ZMod.χ₈_nat_eq_if_mod_eight, if_neg (by omega), if_neg (by omega)]

lemma sq_mod_eight_of_odd {b : ℕ} (hb : Odd b) : b ^ 2 % 8 = 1 := by
  have h := Nat.odd_iff.mp hb
  have : b % 8 = 1 ∨ b % 8 = 3 ∨ b % 8 = 5 ∨ b % 8 = 7 := by omega
  rcases this with h | h | h | h <;> simp [Nat.pow_mod, h]

lemma caseII {a : ℕ} (ha : 2 ≤ a) (hs : (sqfPart a).Prime) (hs8 : sqfPart a % 8 = 5) :
    ∃ r m : ℕ, 0 < m ∧ Even (Nat.gcd r m) ∧ PWConditions a r m ∧ ¬ CondIIIstar a r m := by
  have ha0 : a ≠ 0 := by omega
  obtain ⟨b, hb0, hab⟩ := exists_sq_mul ha0
  obtain ⟨s, hs'⟩ : ∃ s, s = sqfPart a := ⟨_, rfl⟩
  rw [← hs'] at hab hs hs8
  have hsodd : Odd s := by rw [Nat.odd_iff]; omega
  have hcop2 : Nat.Coprime 2 s := (Nat.coprime_two_left).mpr hsodd
  rcases Nat.even_or_odd a with hae | hao
  · -- a even
    have h2a : 2 ∣ a := even_iff_two_dvd.mp hae
    obtain ⟨v, hv⟩ : ∃ v, v = a.factorization 2 := ⟨_, rfl⟩
    obtain ⟨a', ha'⟩ : ∃ a', a' = a / 2 ^ v := ⟨_, rfl⟩
    have hdec : 2 ^ v * a' = a := by rw [ha', hv]; exact Nat.ordProj_mul_ordCompl_eq_self a 2
    have hv1 : 1 ≤ v := by rw [hv]; exact (Nat.prime_two.dvd_iff_one_le_factorization ha0).mp h2a
    have h2a' : ¬ 2 ∣ a' := by rw [ha']; rw [hv]; exact Nat.not_dvd_ordCompl Nat.prime_two ha0
    have ha'0 : a' ≠ 0 := by
      rintro h
      rw [h, mul_zero] at hdec
      omega
    have hsa' : s ∣ a' := by
      have hcop : Nat.Coprime s (2 ^ v) := Nat.Coprime.pow_right v hcop2.symm
      have : s ∣ 2 ^ v * a' := by rw [hdec]; exact ⟨b ^ 2, hab⟩
      exact hcop.dvd_of_dvd_mul_left this
    have ha'odd : Odd a' := by
      rcases Nat.even_or_odd a' with h | h
      · exact absurd (even_iff_two_dvd.mp h) h2a'
      · exact h
    have hcopR : Nat.Coprime 2 a' := (Nat.coprime_two_left).mpr ha'odd
    have hg0 : 0 < 2 ^ v := by positivity
    have hgne : 2 ^ v ≠ 0 := hg0.ne'
    have hcp1 : coprimePart a (2 ^ v) = 1 := by
      apply cp_eq_one hgne
      intro q hq hqd
      have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hqd)
      rw [this]; exact h2a
    have hgv : (2 ^ v).factorization 2 = v := by
      simp [Nat.Prime.factorization_pow Nat.prime_two]
    apply core_fail (a := a) (g := 2 ^ v) (Q := a') (R := 2) hg0 (Nat.pos_of_ne_zero ha'0)
      hcopR (Even.pow_of_ne_zero (by decide) (by omega))
    · rw [hcp1, ell_eq_one_of_dvd_two (one_dvd 2) (Nat.coprime_one_right a)]; simp
    · rw [hcp1, Nat.div_one]
      rw [hv]
      exact Nat.ordProj_dvd a 2
    · refine ⟨2 ^ v * 2, by positivity, Nat.ModEq.refl _, ?_⟩
      have : coprimePart (2 * a) (2 ^ v * 2) = 1 := by
        apply cp_eq_one (by positivity)
        intro q hq hqd
        have h1 : q ∣ 2 := by
          rcases (Nat.Prime.dvd_mul hq).mp hqd with h | h
          · exact hq.dvd_of_dvd_pow h |>.trans (dvd_refl 2) |> fun x => x
          · exact h
        exact h1.trans (dvd_mul_right 2 a)
      rw [this]
      exact jacobiSym.one_right _
    · intro u hu0 hup hucop hG1 _ _
      by_contra hne
      obtain ⟨q, hq, hqu⟩ := Nat.exists_prime_and_dvd hne
      have hq2a := hup q hq hqu
      have hq2 : q = 2 := by
        by_contra hq2
        have hqa' : q ∣ a' := by
          have h1 : q ∣ 2 * (2 ^ v * a') := by rw [hdec]; exact hq2a
          rcases (Nat.Prime.dvd_mul hq).mp h1 with h2 | h2
          · exact absurd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2) hq2
          · rcases (Nat.Prime.dvd_mul hq).mp h2 with h3 | h3
            · exact absurd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
                (hq.dvd_of_dvd_pow h3)) hq2
            · exact h3
        have h5 : q ∣ Nat.gcd u a' := Nat.dvd_gcd hqu hqa'
        rw [Nat.Coprime.gcd_eq_one hucop] at h5
        exact hq.one_lt.ne' (Nat.dvd_one.mp h5)
      rw [hq2] at hqu
      have h1 := hG1 2 Nat.prime_two h2a
      rw [Nat.factorization_mul hgne hu0.ne', Finsupp.add_apply, hgv, ← hv] at h1
      have h2 : 1 ≤ u.factorization 2 :=
        (Nat.prime_two.dvd_iff_one_le_factorization hu0.ne').mp hqu
      omega
    · intro β hβ0 hβc hβm _ h1
      exact absurd (jac_two_mod hab hs8 hsa' hβc hβm) (by rw [h1]; norm_num)
  · -- a odd
    have hao' := hao
    have h2a : ¬ 2 ∣ a := by
      intro h
      exact (Nat.not_even_iff_odd.mpr hao) (even_iff_two_dvd.mpr h)
    have hbodd : Odd b := by
      have : Odd (s * b ^ 2) := by rw [← hab]; exact hao
      have h2 : Odd (b * b) := by rw [← sq]; exact (Nat.odd_mul.mp this).2
      exact (Nat.odd_mul.mp h2).1
    have ha8 : a % 8 = 5 := by
      rw [hab, Nat.mul_mod, sq_mod_eight_of_odd hbodd, hs8]
    have hcopR : Nat.Coprime 2 a := (Nat.coprime_two_left).mpr hao
    have hcop4 : Nat.Coprime 4 a := by
      have := Nat.Coprime.pow_left 2 hcopR
      simpa using this
    have hcp4 : coprimePart a 4 = 4 := cp_of_coprime (by norm_num) hcop4
    have hell : ell a 4 = 1 := by
      apply Nat.eq_one_of_dvd_one
      apply ell_dvd_iff.mpr
      unfold Nat.ModEq
      rw [pow_one]
      omega
    have hsa : s ∣ a := ⟨b ^ 2, hab⟩
    apply core_fail (a := a) (g := 4) (Q := a) (R := 2) (by norm_num) (by omega)
      hcopR (by decide)
    · rw [hcp4, hell]; simp
    · rw [hcp4]; simp
    · refine ⟨4 * 2, by norm_num, Nat.ModEq.refl _, ?_⟩
      have : coprimePart (2 * a) (4 * 2) = 1 := by
        apply cp_eq_one (by norm_num)
        intro q hq hqd
        have h1 : q ∣ 2 := by
          have : q ∣ 2 ^ 3 := by norm_num; exact hqd
          exact hq.dvd_of_dvd_pow this
        exact h1.trans (dvd_mul_right 2 a)
      rw [this]
      exact jacobiSym.one_right _
    · intro u hu0 hup hucop hG1 hodd _
      by_contra hne
      obtain ⟨q, hq, hqu⟩ := Nat.exists_prime_and_dvd hne
      have hq2a := hup q hq hqu
      have hq2 : q = 2 := by
        by_contra hq2
        have hqa : q ∣ a := by
          rcases (Nat.Prime.dvd_mul hq).mp hq2a with h2 | h2
          · exact absurd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2) hq2
          · exact h2
        have h5 : q ∣ Nat.gcd u a := Nat.dvd_gcd hqu hqa
        rw [Nat.Coprime.gcd_eq_one hucop] at h5
        exact hq.one_lt.ne' (Nat.dvd_one.mp h5)
      rw [hq2] at hqu
      have hcopG : Nat.Coprime (4 * u) a := Nat.Coprime.mul_left hcop4 hucop
      rw [cp_of_coprime (by positivity) hcopG] at hodd
      have h8 : 8 ∣ 4 * u := by
        obtain ⟨t, ht⟩ := hqu
        exact ⟨t, by rw [ht]; ring⟩
      have hodd8 : Odd (ell a (2 ^ 3)) := by
        have := ell_dvd_ell (a := a) h8
        exact Odd.of_dvd_nat hodd (by norm_num at this ⊢; exact this)
      have := odd_order_pow_two hao hodd8
      norm_num at this
      omega
    · intro β hβ0 hβc hβm _ h1
      exact absurd (jac_two_mod hab hs8 hsa hβc hβm) (by rw [h1]; norm_num)

/-! ### Case III: `s` has an odd prime factor `p`, and `s` is not a prime `≡ 1 (mod 4)` -/

lemma coprime_of_jac_ne_zero {x n : ℕ} (hn : n ≠ 0) (h : jacobiSym (x : ℤ) n ≠ 0) :
    Nat.Coprime x n := by
  haveI : NeZero n := ⟨hn⟩
  have := mt jacobiSym.eq_zero_iff_not_coprime.mpr h
  push_neg at this
  rw [Int.gcd_natCast_natCast] at this
  exact this

lemma exists_crt3 {n₁ n₂ n₃ x₁ x₂ x₃ M : ℕ} (h12 : Nat.Coprime n₁ n₂) (h13 : Nat.Coprime n₁ n₃)
    (h23 : Nat.Coprime n₂ n₃) (hn₁ : n₁ ≠ 0) (hn₂ : n₂ ≠ 0) (hn₃ : n₃ ≠ 0) (hM : M ≠ 0)
    (hc₁ : Nat.Coprime x₁ n₁) (hc₂ : Nat.Coprime x₂ n₂) (hc₃ : Nat.Coprime x₃ n₃) :
    ∃ N : ℕ, 0 < N ∧ N ≡ x₁ [MOD n₁] ∧ N ≡ x₂ [MOD n₂] ∧ N ≡ x₃ [MOD n₃] ∧ Nat.Coprime N M :=
  exists_N_extra hn₁ hn₂ hn₃ hM (by rw [h12.gcd_eq_one]; exact Nat.modEq_one) hc₁ hc₂ h23.symm
    (by rw [h13.gcd_eq_one]; exact Nat.modEq_one) hc₃

lemma jac_two_val {n : ℕ} (hn : Odd n) :
    jacobiSym ((2 : ℕ) : ℤ) n = if n % 8 = 1 ∨ n % 8 = 7 then 1 else -1 := by
  have h := Nat.odd_iff.mp hn
  rw [Nat.cast_ofNat, jacobiSym.at_two hn, ZMod.χ₈_nat_eq_if_mod_eight, if_neg (by omega)]

lemma sq_pm_one {x : ℤ} (h : x = 1 ∨ x = -1) : x * x = 1 := by
  rcases h with h | h <;> rw [h] <;> norm_num

lemma ell_cp_two_mul {a q p : ℕ} (hq : q.Prime) (hqa : Nat.Coprime a q) (hell : ell a q = p)
    (hq2 : q ≠ 2) : ell a (coprimePart a (2 * q)) = p := by
  have hg0 : 2 * q ≠ 0 := Nat.mul_ne_zero (by norm_num) hq.ne_zero
  obtain ⟨hd1, hd2⟩ := cp_dvd_self (a := a) hg0
  have hqcp : q ∣ coprimePart a (2 * q) := cp_dvd_of hg0 (dvd_mul_left q 2) hqa.symm
  have h1 : ell a q ∣ ell a (coprimePart a (2 * q)) := ell_dvd_ell hqcp
  rw [hell] at h1
  have h2 : ell a (coprimePart a (2 * q)) ∣ p := by
    apply ell_dvd_iff.mpr
    have hpq : a ^ p ≡ 1 [MOD q] := by rw [← hell]; exact pow_ell
    rcases Nat.even_or_odd a with hae | hao
    · have hcp2 : Nat.Coprime (coprimePart a (2 * q)) 2 :=
        Nat.Coprime.coprime_dvd_right (even_iff_two_dvd.mp hae) hd2
      have hcpq : coprimePart a (2 * q) ∣ q := hcp2.dvd_of_dvd_mul_left hd1
      exact hpq.of_dvd hcpq
    · have h2' : a ^ p ≡ 1 [MOD 2] := by
        unfold Nat.ModEq
        have := Nat.odd_iff.mp (hao.pow (n := p))
        omega
      have hqodd : Odd q := hq.odd_of_ne_two hq2
      have : a ^ p ≡ 1 [MOD 2 * q] :=
        (Nat.modEq_and_modEq_iff_modEq_mul (Nat.coprime_two_left.mpr hqodd)).mp ⟨h2', hpq⟩
      exact this.of_dvd hd1
  exact Nat.dvd_antisymm h2 h1

/-- Flip: the Jacobi symbol `(s/·)` takes the value `-1` on every class `c mod p`, `c` a unit. -/
lemma flipY {s p s₁ c M : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hs : s = p * s₁)
    (hcop : Nat.Coprime p s₁) (hsf : Squarefree s₁) (h3 : s₁ = 1 → p % 4 = 3)
    (hc : Nat.Coprime c p) (hM : M ≠ 0) :
    ∃ β : ℕ, 0 < β ∧ Nat.Coprime β M ∧ β ≡ c [MOD p] ∧ jacobiSym (s : ℤ) β = -1 := by
  have hpodd : Odd p := hp.odd_of_ne_two hp2
  have hs₁0 : s₁ ≠ 0 := by
    rintro rfl
    exact absurd hsf (by simp)
  have hεc := jac_pm_one hc
  by_cases hF1 : ∃ p' : ℕ, p'.Prime ∧ p' ≠ 2 ∧ p' ∣ s₁
  · -- F1: another odd prime of s₁
    obtain ⟨p', hp', hp'2, hp's₁⟩ := hF1
    obtain ⟨s₃, hs₃⟩ := hp's₁
    have hs₃0 : s₃ ≠ 0 := by rintro rfl; simp at hs₃; exact hs₁0 hs₃
    have hsf' : Squarefree (p' * s₃) := hs₃ ▸ hsf
    have hcop' : Nat.Coprime p' s₃ := (Nat.squarefree_mul_iff.mp hsf').1
    have hpp' : Nat.Coprime p p' :=
      Nat.Coprime.coprime_dvd_right ⟨s₃, hs₃⟩ hcop
    have hps₃ : Nat.Coprime p s₃ :=
      Nat.Coprime.coprime_dvd_right ⟨p', by rw [mul_comm]; exact hs₃⟩ hcop
    have hp'odd : Odd p' := hp'.odd_of_ne_two hp'2
    obtain ⟨ν, hν⟩ := exists_nonres hp' hp'2
    obtain ⟨x, hx⟩ : ∃ x : ℕ, jacobiSym (x : ℤ) p' = -(jacobiSym (c : ℤ) p) := by
      rcases hεc with h | h
      · exact ⟨ν, by rw [hν, h]⟩
      · exact ⟨1, by rw [h]; simp⟩
    have hxne : jacobiSym (x : ℤ) p' ≠ 0 := by
      rcases hεc with h | h <;> rw [hx, h] <;> norm_num
    have hxc : Nat.Coprime x p' := coprime_of_jac_ne_zero hp'.ne_zero hxne
    have h4s₃ : Nat.Coprime (4 * s₃) p' := by
      have h4 : Nat.Coprime 4 p' := by
        have := Nat.Coprime.pow_left 2 ((Nat.coprime_two_left).mpr hp'odd)
        simpa using this
      exact Nat.Coprime.mul h4 hcop'.symm
    have h4s₃p : Nat.Coprime (4 * s₃) p := by
      have h4 : Nat.Coprime 4 p := by
        have := Nat.Coprime.pow_left 2 ((Nat.coprime_two_left).mpr hpodd)
        simpa using this
      exact Nat.Coprime.mul h4 hps₃.symm
    obtain ⟨N, hN0, hN1, hN2, hN3, hNM⟩ := exists_crt3 (n₁ := 4 * s₃) (n₂ := p') (n₃ := p)
      (x₁ := 1) (x₂ := x) (x₃ := c) (M := M) h4s₃ h4s₃p hpp'.symm
      (Nat.mul_ne_zero (by norm_num) hs₃0) hp'.ne_zero hp.ne_zero hM
      (Nat.coprime_one_left _) hxc hc
    refine ⟨N, hN0, hNM, hN3, ?_⟩
    have hN4 : N % 4 = 1 := by
      have := hN1.of_dvd (dvd_mul_right 4 s₃)
      unfold Nat.ModEq at this
      omega
    have hNodd : Odd N := by rw [Nat.odd_iff]; omega
    have e1 : jacobiSym ((p : ℕ) : ℤ) N = jacobiSym (N : ℤ) p :=
      jacobiSym.quadratic_reciprocity_one_mod_four' hpodd hN4
    have e2 : jacobiSym ((p' : ℕ) : ℤ) N = jacobiSym (N : ℤ) p' :=
      jacobiSym.quadratic_reciprocity_one_mod_four' hp'odd hN4
    have e3 : jacobiSym ((s₃ : ℕ) : ℤ) N = 1 := by
      have := jac_modEq (a := s₃) hNodd (by simp : Odd 1) hN1
      rw [this]; exact jacobiSym.one_right _
    have e4 : jacobiSym (N : ℤ) p = jacobiSym (c : ℤ) p := jac_modEq_left hN3
    have e5 : jacobiSym (N : ℤ) p' = jacobiSym (x : ℤ) p' := jac_modEq_left hN2
    rw [hs, hs₃]
    push_cast
    rw [jacobiSym.mul_left, jacobiSym.mul_left, e1, e2, e4, e5, hx]
    push_cast at e3
    rw [e3, mul_one]
    rcases hεc with h | h <;> rw [h] <;> norm_num
  · push_neg at hF1
    have hs₁ : s₁ = 1 ∨ s₁ = 2 := by
      by_cases h1 : s₁ = 1
      · exact Or.inl h1
      · right
        obtain ⟨t, ht, htd⟩ := Nat.exists_prime_and_dvd h1
        have ht2 : t = 2 := by
          by_contra hne
          exact hF1 t ht hne htd
        rw [ht2] at htd
        obtain ⟨s₄, hs₄⟩ := htd
        by_cases h4 : s₄ = 1
        · rw [hs₄, h4]
        · exfalso
          obtain ⟨t', ht', ht'd⟩ := Nat.exists_prime_and_dvd h4
          have : t' ∣ s₁ := by rw [hs₄]; exact dvd_mul_of_dvd_right ht'd 2
          have ht'2 : t' = 2 := by
            by_contra hne
            exact hF1 t' ht' hne this
          rw [ht'2] at ht'd
          obtain ⟨s₅, hs₅⟩ := ht'd
          have h44 : 2 * 2 ∣ s₁ := ⟨s₅, by rw [hs₄, hs₅]; ring⟩
          have := hsf 2 h44
          norm_num at this
    rcases hs₁ with hs₁ | hs₁
    · -- F3: s₁ = 1, p ≡ 3 mod 4
      have hp4 := h3 hs₁
      have hs1 : s = p := by rw [hs, hs₁, mul_one]
      obtain ⟨x₄, hx₄⟩ : ∃ x₄ : ℕ, (x₄ = 3 ∧ jacobiSym (c : ℤ) p = 1) ∨
          (x₄ = 1 ∧ jacobiSym (c : ℤ) p = -1) := by
        rcases hεc with h | h
        · exact ⟨3, Or.inl ⟨rfl, h⟩⟩
        · exact ⟨1, Or.inr ⟨rfl, h⟩⟩
      have hx4c : Nat.Coprime x₄ 4 := by
        rcases hx₄ with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
      have hp4c : Nat.Coprime p 4 := by
        have := Nat.Coprime.pow_left 2 ((Nat.coprime_two_left).mpr hpodd)
        simpa using this.symm
      obtain ⟨N, hN0, hN1, hN2, hNM⟩ := exists_N (n₁ := p) (n₂ := 4) (x₁ := c) (x₂ := x₄)
        (M := M) hp.ne_zero (by norm_num) hM
        (by rw [hp4c.gcd_eq_one]; exact Nat.modEq_one) hc hx4c
      refine ⟨N, hN0, hNM, hN1, ?_⟩
      have hN4 : N % 4 = x₄ := by
        unfold Nat.ModEq at hN2
        rcases hx₄ with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
      have hNodd : Odd N := by
        rw [Nat.odd_iff]
        rcases hx₄ with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
      have e4 : jacobiSym (N : ℤ) p = jacobiSym (c : ℤ) p := jac_modEq_left hN1
      rw [hs1]
      rcases hx₄ with ⟨hx3, hε⟩ | ⟨hx1, hε⟩
      · have := jacobiSym.quadratic_reciprocity_three_mod_four (a := p) (b := N) hp4
          (by omega)
        rw [this, e4, hε]
      · have := jacobiSym.quadratic_reciprocity_one_mod_four' (a := p) (b := N) hpodd
          (by omega)
        rw [this, e4, hε]
    · -- F2: s₁ = 2
      have hs1 : s = p * 2 := by rw [hs, hs₁]
      obtain ⟨x₈, hx₈⟩ : ∃ x₈ : ℕ, (x₈ = 5 ∧ jacobiSym (c : ℤ) p = 1) ∨
          (x₈ = 1 ∧ jacobiSym (c : ℤ) p = -1) := by
        rcases hεc with h | h
        · exact ⟨5, Or.inl ⟨rfl, h⟩⟩
        · exact ⟨1, Or.inr ⟨rfl, h⟩⟩
      have hx8c : Nat.Coprime x₈ 8 := by
        rcases hx₈ with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
      have hp8c : Nat.Coprime p 8 := by
        have := Nat.Coprime.pow_left 3 ((Nat.coprime_two_left).mpr hpodd)
        simpa using this.symm
      obtain ⟨N, hN0, hN1, hN2, hNM⟩ := exists_N (n₁ := p) (n₂ := 8) (x₁ := c) (x₂ := x₈)
        (M := M) hp.ne_zero (by norm_num) hM
        (by rw [hp8c.gcd_eq_one]; exact Nat.modEq_one) hc hx8c
      refine ⟨N, hN0, hNM, hN1, ?_⟩
      have hN8 : N % 8 = x₈ := by
        unfold Nat.ModEq at hN2
        rcases hx₈ with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
      have hN4 : N % 4 = 1 := by
        rcases hx₈ with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
      have hNodd : Odd N := by rw [Nat.odd_iff]; omega
      have e1 : jacobiSym ((p : ℕ) : ℤ) N = jacobiSym (N : ℤ) p :=
        jacobiSym.quadratic_reciprocity_one_mod_four' hpodd hN4
      have e4 : jacobiSym (N : ℤ) p = jacobiSym (c : ℤ) p := jac_modEq_left hN1
      have e5 := jac_two_val hNodd
      rw [hs1]
      push_cast
      rw [jacobiSym.mul_left]
      push_cast at e1 e5
      rw [e1, e4, e5]
      rcases hx₈ with ⟨rfl, hε⟩ | ⟨rfl, hε⟩
      · rw [hε, if_neg (by omega)]; norm_num
      · rw [hε, if_pos (Or.inl (by omega))]; norm_num

/-- Flip at `Q`: a unit `y ≡ 1 (mod Q)` with `(s/y) = -1`, where `4 s₁ ∣ Q` and `p ∤ Q`. -/
lemma flip_y {s p s₁ Q M : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hs : s = p * s₁)
    (hQ : 4 * s₁ ∣ Q) (hQ0 : Q ≠ 0) (hpQ : Nat.Coprime p Q) (hM : M ≠ 0) :
    ∃ y : ℕ, 0 < y ∧ Nat.Coprime y M ∧ y ≡ 1 [MOD Q] ∧ jacobiSym (s : ℤ) y = -1 := by
  have hpodd : Odd p := hp.odd_of_ne_two hp2
  obtain ⟨ν, hν⟩ := exists_nonres hp hp2
  have hνc : Nat.Coprime ν p :=
    coprime_of_jac_ne_zero hp.ne_zero (by rw [hν]; norm_num)
  obtain ⟨N, hN0, hN1, hN2, hNM⟩ := exists_N (n₁ := Q) (n₂ := p) (x₁ := 1) (x₂ := ν) (M := M)
    hQ0 hp.ne_zero hM (by rw [hpQ.symm.gcd_eq_one]; exact Nat.modEq_one)
    (Nat.coprime_one_left _) hνc
  refine ⟨N, hN0, hNM, hN1, ?_⟩
  have hN4 : N % 4 = 1 := by
    have := hN1.of_dvd ((dvd_mul_right 4 s₁).trans hQ)
    unfold Nat.ModEq at this
    omega
  have hNodd : Odd N := by rw [Nat.odd_iff]; omega
  have e1 : jacobiSym ((p : ℕ) : ℤ) N = jacobiSym (N : ℤ) p :=
    jacobiSym.quadratic_reciprocity_one_mod_four' hpodd hN4
  have e3 : jacobiSym ((s₁ : ℕ) : ℤ) N = 1 := by
    have := jac_modEq (a := s₁) hNodd (by simp : Odd 1) (hN1.of_dvd hQ)
    rw [this]; exact jacobiSym.one_right _
  have e4 : jacobiSym (N : ℤ) p = jacobiSym (ν : ℤ) p := jac_modEq_left hN2
  rw [hs]
  push_cast
  rw [jacobiSym.mul_left]
  push_cast at e1 e3
  rw [e1, e3, e4, hν]
  norm_num

lemma caseIII {a p : ℕ} (ha : 2 ≤ a) (hp : p.Prime) (hp2 : p ≠ 2) (hps : p ∣ sqfPart a)
    (hnot : ¬ ((sqfPart a).Prime ∧ sqfPart a % 4 = 1)) :
    ∃ r m : ℕ, 0 < m ∧ Even (Nat.gcd r m) ∧ PWConditions a r m ∧ ¬ CondIIIstar a r m := by
  have ha0 : a ≠ 0 := by omega
  obtain ⟨b, hb0, hab⟩ := exists_sq_mul ha0
  have hsf0 := sqfPart_squarefree ha0
  obtain ⟨s, hs⟩ : ∃ s, s = sqfPart a := ⟨_, rfl⟩
  rw [← hs] at hab hps hnot hsf0
  have hpodd : Odd p := hp.odd_of_ne_two hp2
  obtain ⟨s₁, hs₁⟩ := hps
  have hsf₁ : Squarefree (p * s₁) := hs₁ ▸ hsf0
  have hcops₁ : Nat.Coprime p s₁ := (Nat.squarefree_mul_iff.mp hsf₁).1
  have hsq₁ : Squarefree s₁ := (Nat.squarefree_mul_iff.mp hsf₁).2.2
  have h3 : s₁ = 1 → p % 4 = 3 := by
    intro h1
    have hsp : s = p := by rw [hs₁, h1, mul_one]
    have : ¬ p % 4 = 1 := fun h => hnot ⟨by rw [hsp]; exact hp, by rw [hsp]; exact h⟩
    have h2 := Nat.odd_iff.mp hpodd
    omega
  -- the auxiliary prime q with ℓ_a(q) = p
  obtain ⟨q, hq, hell⟩ := exists_prime_ell_eq (A := a) ha hp hp2
  obtain ⟨hqa, hpq1⟩ := ell_prime_facts hq hell hp
  have hq1 : p < q := by
    have h1 : 1 ≤ q - 1 := by have := hq.two_le; omega
    have := Nat.le_of_dvd (by omega) hpq1
    omega
  have hp3 := hp.two_le
  have hq2 : q ≠ 2 := by omega
  have hqp : q ≠ p := by omega
  have hqodd : Odd q := hq.odd_of_ne_two hq2
  have hqa' : ¬ q ∣ a := by
    intro h
    have : q ∣ Nat.gcd a q := Nat.dvd_gcd h dvd_rfl
    rw [hqa.gcd_eq_one] at this
    exact hq.one_lt.ne' (Nat.dvd_one.mp this)
  have hcop_pq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hqp.symm
  have hcop_p2 : Nat.Coprime p 2 := (Nat.coprime_primes hp Nat.prime_two).mpr hp2
  have hcop_p8 : Nat.Coprime p 8 := by
    have := Nat.Coprime.pow_left 3 ((Nat.coprime_two_left).mpr hpodd)
    simpa using this.symm
  -- a = p^v * a''
  obtain ⟨v, hv⟩ : ∃ v, v = a.factorization p := ⟨_, rfl⟩
  obtain ⟨a'', ha''⟩ : ∃ a'', a'' = a / p ^ v := ⟨_, rfl⟩
  have hpa : p ∣ a := by rw [hs₁] at hab; exact ⟨s₁ * b ^ 2, by rw [hab]; ring⟩
  have hdec : p ^ v * a'' = a := by rw [ha'', hv]; exact Nat.ordProj_mul_ordCompl_eq_self a p
  have hpa'' : ¬ p ∣ a'' := by rw [ha'', hv]; exact Nat.not_dvd_ordCompl hp ha0
  have ha''0 : a'' ≠ 0 := by
    rintro h
    rw [h, mul_zero] at hdec
    omega
  have hs₁a'' : s₁ ∣ a'' := by
    have hcop : Nat.Coprime s₁ (p ^ v) := Nat.Coprime.pow_right v hcops₁.symm
    have : s₁ ∣ p ^ v * a'' := by rw [hdec]; exact ⟨p * b ^ 2, by rw [hab, hs₁]; ring⟩
    exact hcop.dvd_of_dvd_mul_left this
  have hcop_pa'' : Nat.Coprime p a'' := (Nat.Prime.coprime_iff_not_dvd hp).mpr hpa''
  have hcop_pQ : Nat.Coprime p (8 * a'') := Nat.Coprime.mul_right hcop_p8 hcop_pa''
  have hcop_pg : Nat.Coprime p (2 * q) := Nat.Coprime.mul_right hcop_p2 hcop_pq
  -- the class
  have hg0 : 0 < 2 * q := Nat.mul_pos (by norm_num) hq.pos
  have hgne : 2 * q ≠ 0 := hg0.ne'
  have hQ0 : 0 < 8 * a'' := Nat.mul_pos (by norm_num) (Nat.pos_of_ne_zero ha''0)
  obtain ⟨c, hc⟩ := exists_inv (g := 2 * q) (ℓ := p) hcop_pg.symm
  have hcc : Nat.Coprime c p := (coprime_of_mul_modEq_one hc).2
  obtain ⟨βm, hβm0, hβmM, hβmc, hβmj⟩ :=
    flipY (s := s) (p := p) (s₁ := s₁) (c := c) (M := 2 * a) hp hp2 hs₁ hcops₁ hsq₁ h3 hcc
      (by omega)
  obtain ⟨y, hy0, hyM, hy1, hyj⟩ :=
    flip_y (s := s) (p := p) (s₁ := s₁) (Q := 8 * a'') (M := 2 * a) hp hp2 hs₁
      (by
        have : 4 * s₁ ∣ 8 * a'' := Nat.mul_dvd_mul (by norm_num) hs₁a''
        exact this) hQ0.ne' hcop_pQ (by omega)
  have hβmQ : Nat.Coprime βm (8 * a'') := by
    have h1 : Nat.Coprime βm 2 := Nat.Coprime.coprime_dvd_right (dvd_mul_right 2 a) hβmM
    have h2 : Nat.Coprime βm 8 := by
      have := Nat.Coprime.pow_right 3 h1
      simpa using this
    have h3' : Nat.Coprime βm a'' :=
      Nat.Coprime.coprime_dvd_right
        ⟨p ^ v, by rw [mul_comm]; exact hdec.symm⟩
        (Nat.Coprime.coprime_dvd_right (dvd_mul_left a 2) hβmM)
    exact Nat.Coprime.mul_right h2 h3'
  have hell_cp : ell a (coprimePart a (2 * q)) = p := ell_cp_two_mul hq hqa hell hq2
  have hcpd := cp_dvd_self (a := a) hgne
  apply core_fail (a := a) (g := 2 * q) (Q := 8 * a'') (R := βm) hg0 hQ0 hβmQ (even_two_mul _)
  · -- (i)
    rw [hell_cp, Nat.Coprime.gcd_eq_one (Nat.Coprime.mul_right hcop_pg hcop_pQ)]
    simp
  · -- (ii)
    rw [condG_iff hgne ha0]
    intro t ht hta
    rw [Nat.factorization_mul (by norm_num) hq.ne_zero, Finsupp.add_apply,
      Nat.prime_two.factorization, hq.factorization]
    simp only [Finsupp.single_apply]
    by_cases ht2 : t = 2
    · subst ht2
      have : 1 ≤ a.factorization 2 := (Nat.prime_two.dvd_iff_one_le_factorization ha0).mp hta
      by_cases h : q = 2
      · exact absurd h hq2
      · simp [h]; omega
    · have htq : t ≠ q := by rintro rfl; exact hqa' hta
      simp [Ne.symm ht2, Ne.symm htq]
  · -- (iii)
    have hK : Nat.Coprime (βm * y) (2 * a) := Nat.Coprime.mul hβmM hyM
    have hKQ : βm * y ≡ βm [MOD 8 * a''] := by
      have := hy1.mul_left βm
      simpa using this
    refine ⟨2 * q * (βm * y), Nat.mul_pos hg0 (Nat.mul_pos hβm0 hy0), hKQ.mul_left' (2 * q), ?_⟩
    have hq2a : Nat.Coprime q (2 * a) :=
      Nat.Coprime.mul_right ((Nat.coprime_primes hq Nat.prime_two).mpr hq2)
        ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqa')
    have hcp2 : coprimePart (2 * a) 2 = 1 := by
      apply cp_eq_one (by norm_num)
      intro r hr hrd
      have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hrd
      rw [this]; exact dvd_mul_right 2 a
    have hcpq : coprimePart (2 * a) q = q := cp_of_coprime hq.ne_zero hq2a
    have hby0 : βm * y ≠ 0 := (Nat.mul_pos hβm0 hy0).ne'
    have hcpby : coprimePart (2 * a) (βm * y) = βm * y := cp_of_coprime hby0 hK
    rw [cp_mul hgne hby0, cp_mul (by norm_num) hq.ne_zero, hcp2, hcpq, hcpby, one_mul]
    push_cast
    rw [jacobiSym.mul_right' _ hq.ne_zero hby0]
    have h1 : jacobiSym (a : ℤ) q = 1 :=
      jac_prime_of_odd_order hq hqa' (by rw [hell]; exact hpodd)
    have h2 : jacobiSym (a : ℤ) (βm * y) = jacobiSym (s : ℤ) (βm * y) := jac_a_eq_s hab hK
    push_cast at h1
    rw [h1, one_mul]
    push_cast at h2
    rw [h2, jacobiSym.mul_right' _ hβm0.ne' hy0.ne', hβmj, hyj]
    norm_num
  · -- the cofactor is trivial
    intro u hu0 hup hucop _ _ hGcop
    by_contra hne
    obtain ⟨t, ht, htu⟩ := Nat.exists_prime_and_dvd hne
    have ht2a := hup t ht htu
    have htp : t = p := by
      by_contra htp
      have htQ : t ∣ 8 * a'' := by
        have h1 : t ∣ 2 * (p ^ v * a'') := by rw [hdec]; exact ht2a
        rcases (Nat.Prime.dvd_mul ht).mp h1 with h2 | h2
        · exact (h2.trans (by norm_num : 2 ∣ 8)).trans (dvd_mul_right _ _)
        · rcases (Nat.Prime.dvd_mul ht).mp h2 with h3 | h3
          · exact absurd ((Nat.prime_dvd_prime_iff_eq ht hp).mp (ht.dvd_of_dvd_pow h3)) htp
          · exact dvd_mul_of_dvd_right h3 8
      have h5 : t ∣ Nat.gcd u (8 * a'') := Nat.dvd_gcd htu htQ
      rw [Nat.Coprime.gcd_eq_one hucop] at h5
      exact ht.one_lt.ne' (Nat.dvd_one.mp h5)
    rw [htp] at htu
    have hGne : 2 * q * u ≠ 0 := Nat.mul_ne_zero hgne hu0.ne'
    have hqd : q ∣ coprimePart a (2 * q * u) :=
      cp_dvd_of hGne ⟨2 * u, by ring⟩ hqa.symm
    have hpl : p ∣ ell a (coprimePart a (2 * q * u)) := by
      have := ell_dvd_ell (a := a) hqd
      rw [hell] at this
      exact this
    have hpG : p ∣ 2 * q * u := dvd_mul_of_dvd_right htu _
    have h5 : p ∣ Nat.gcd (2 * q * u) (ell a (coprimePart a (2 * q * u))) := Nat.dvd_gcd hpG hpl
    rw [Nat.Coprime.gcd_eq_one hGcop] at h5
    exact hp.one_lt.ne' (Nat.dvd_one.mp h5)
  · -- every admissible β has (s/β) = -1
    intro β hβ0 hβc hβQ hβg h1
    rw [hell_cp] at hβg
    have hβc' : β ≡ βm [MOD p] := by
      have h2 : βm * (2 * q) ≡ 1 [MOD p] := by
        have := hβmc.mul_right (2 * q)
        exact this.trans (by rw [mul_comm]; exact hc)
      have h3 : β * (2 * q) ≡ βm * (2 * q) [MOD p] := hβg.trans h2.symm
      exact Nat.ModEq.cancel_right_of_coprime (by exact hcop_pg.gcd_eq_one) h3
    have hβ4 : β ≡ βm [MOD 8 * a'' * p] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hcop_pQ.symm).mp ⟨hβQ, hβc'⟩
    have h4s : 4 * s ∣ 8 * a'' * p := by
      obtain ⟨k, hk⟩ := hs₁a''
      refine ⟨2 * k, ?_⟩
      rw [hs₁, hk]
      ring
    have hmod : β ≡ βm [MOD 4 * s] := hβ4.of_dvd h4s
    have hβodd : Odd β := odd_of_coprime_two_mul hβc
    have hβmodd : Odd βm := odd_of_coprime_two_mul hβmM
    rw [jac_a_eq_s hab hβc, jac_modEq hβodd hβmodd hmod, hβmj] at h1
    norm_num at h1

/-! ## The "if" direction -/

lemma odd_ell_of_even {g ℓ : ℕ} (hev : Even g) (hcop : Nat.Coprime g ℓ) : Odd ℓ := by
  by_contra hℓ
  have h2 : Even ℓ := Nat.not_odd_iff_even.mp hℓ
  have : 2 ∣ Nat.gcd g ℓ := Nat.dvd_gcd (even_iff_two_dvd.mp hev) (even_iff_two_dvd.mp h2)
  rw [hcop.gcd_eq_one] at this
  omega

lemma K_decomp {a K : ℕ} (hK : K ≠ 0) :
    ∃ w K' : ℕ, K = w * K' ∧ K' = coprimePart (2 * a) K ∧ w ≠ 0 ∧ K' ≠ 0 ∧
      Nat.Coprime K' (2 * a) ∧ ∀ q : ℕ, q.Prime → q ∣ w → q ∣ 2 * a := by
  obtain ⟨hd, hc⟩ := cp_dvd_self (a := 2 * a) hK
  have hN0 := cp_pos (a := 2 * a) hK
  have hle : ∀ d, d ∣ K → Nat.Coprime d (2 * a) → d ≤ coprimePart (2 * a) K :=
    fun d h1 h2 => cp_le hK h1 h2
  obtain ⟨N, hNdef⟩ : ∃ N, N = coprimePart (2 * a) K := ⟨_, rfl⟩
  rw [← hNdef] at hd hc hN0 hle
  obtain ⟨w, hw⟩ := hd
  refine ⟨w, N, by rw [mul_comm]; exact hw, hNdef, ?_, hN0.ne', hc, ?_⟩
  · rintro rfl
    simp at hw
    exact hK hw
  · intro q hq hqw
    by_contra hnq
    have hcp : Nat.Coprime q (2 * a) := (Nat.Prime.coprime_iff_not_dvd hq).mpr hnq
    obtain ⟨t, ht⟩ := hqw
    have hdv : q * N ∣ K := ⟨t, by rw [hw, ht]; ring⟩
    have hle' := hle (q * N) hdv (Nat.Coprime.mul_left hcp hc)
    have := hq.two_le
    nlinarith

lemma modEq_mul_g {N y g ℓ : ℕ} (h2 : N ≡ y [MOD ℓ]) (hgy : g * y ≡ 1 [MOD ℓ]) :
    N * g ≡ 1 [MOD ℓ] := (h2.mul_right g).trans (by rw [mul_comm]; exact hgy)

lemma compat_Ry {r m g ℓ y : ℕ} (hgr : g ∣ r) (hgm : g ∣ m) (hg0 : 0 < g)
    (hcop : Nat.Coprime g ℓ) (hy : g * y ≡ 1 [MOD ℓ])
    (hH : ((Nat.gcd ℓ m : ℕ) : ℤ) ∣ (r : ℤ) - 1) : r / g ≡ y [MOD Nat.gcd (m / g) ℓ] := by
  have hdm : Nat.gcd (m / g) ℓ ∣ m := (Nat.gcd_dvd_left _ _).trans (Nat.div_dvd_of_dvd hgm)
  have hdl : Nat.gcd (m / g) ℓ ∣ ℓ := Nat.gcd_dvd_right _ _
  have hdh : ((Nat.gcd (m / g) ℓ : ℕ) : ℤ) ∣ (r : ℤ) - 1 :=
    (Int.natCast_dvd_natCast.mpr (Nat.dvd_gcd hdl hdm)).trans hH
  have hr1 : 1 ≡ r [MOD Nat.gcd (m / g) ℓ] := Nat.modEq_iff_dvd.mpr (by simpa using hdh)
  have h2 : g * (r / g) ≡ g * y [MOD Nat.gcd (m / g) ℓ] := by
    rw [Nat.mul_div_cancel' hgr]
    exact hr1.symm.trans (hy.of_dvd hdl).symm
  exact Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.coprime_dvd_left hdl hcop.symm) h2

lemma star_of_beta {a r m : ℕ} (ha : a ≠ 0) (hm : 0 < m) (hev : Even (Nat.gcd r m))
    (hH : CondH a r m) (hG : CondG a r m)
    (hβ : ∃ β : ℕ, 0 < β ∧ Nat.Coprime β (2 * a) ∧
        β ≡ r / Nat.gcd r m [MOD m / Nat.gcd r m] ∧
        β * Nat.gcd r m ≡ 1 [MOD ell a (coprimePart a (Nat.gcd r m))] ∧
        jacobiSym (a : ℤ) β = 1) :
    CondIIIstar a r m := by
  intro _
  have hg0 : 0 < Nat.gcd r m := Nat.gcd_pos_of_pos_right r hm
  have hcop := coprime_g_ell hH
  obtain ⟨β, hβ0, hβc, hβ1, hβ2, hβj⟩ := hβ
  refine ⟨1, one_pos, fun p hp hpu => absurd (Nat.dvd_one.mp hpu) hp.one_lt.ne', ?_, ?_, ?_, ?_,
    β, hβ0, hβc, ?_, ?_, hβj⟩
  · simp
  · intro p hp hpa
    rw [mul_one]
    exact (condG_iff hg0.ne' ha).mp hG p hp hpa
  · rw [mul_one]
    exact odd_ell_of_even hev hcop
  · rw [mul_one]
    exact hcop
  · simpa using hβ1
  · simpa using hβ2

/-! ### The three shapes of `BaseCondition` -/

lemma beta_s1 {a s b g Q R ℓ y : ℕ} (hab : a = s * b ^ 2) (hs : s = 1) (ha : 2 ≤ a)
    (hQ : Q ≠ 0) (hℓ : ℓ ≠ 0) (hRQ : Nat.Coprime R Q)
    (hgy : g * y ≡ 1 [MOD ℓ]) (hcomp : R ≡ y [MOD Nat.gcd Q ℓ]) :
    ∃ β : ℕ, 0 < β ∧ Nat.Coprime β (2 * a) ∧ β ≡ R [MOD Q] ∧ β * g ≡ 1 [MOD ℓ] ∧
      jacobiSym (a : ℤ) β = 1 := by
  obtain ⟨β, hβ0, hβ1, hβ2, hβM⟩ := exists_N hQ hℓ (M := 2 * a) (by omega) hcomp hRQ
    (coprime_of_mul_modEq_one hgy).2
  refine ⟨β, hβ0, hβM, hβ1, modEq_mul_g hβ2 hgy, ?_⟩
  rw [jac_a_eq_s hab hβM, hs]
  simp

lemma beta_s2 {a s b g Q R ℓ y : ℕ} (hab : a = s * b ^ 2) (hs : s = 2) (ha : 2 ≤ a)
    (hQ : Q ≠ 0) (hℓ : ℓ ≠ 0) (hℓodd : Odd ℓ) (hRQ : Nat.Coprime R Q)
    (hgy : g * y ≡ 1 [MOD ℓ]) (hcomp : R ≡ y [MOD Nat.gcd Q ℓ])
    (hK : ∃ K : ℕ, 0 < K ∧ K ≡ R [MOD Q] ∧ jacobiSym (a : ℤ) (coprimePart (2 * a) K) = 1)
    (hBq : ∀ q : ℕ, q.Prime → Odd q → q ∣ a → ¬ q ∣ s → jacobiSym (s : ℤ) q = 1) :
    ∃ β : ℕ, 0 < β ∧ Nat.Coprime β (2 * a) ∧ β ≡ R [MOD Q] ∧ β * g ≡ 1 [MOD ℓ] ∧
      jacobiSym (a : ℤ) β = 1 := by
  have hyc : Nat.Coprime y ℓ := (coprime_of_mul_modEq_one hgy).2
  have hFℓ : Nat.Coprime 8 ℓ := by
    have := Nat.Coprime.pow_left 3 ((Nat.coprime_two_left).mpr hℓodd)
    simpa using this
  -- a value x₃ mod 8 with (2/x₃) = 1
  have key : ∃ x₃ : ℕ, Odd x₃ ∧ x₃ ≡ R [MOD Nat.gcd Q 8] ∧
      jacobiSym ((2 : ℕ) : ℤ) x₃ = 1 ∧ ∀ N : ℕ, Odd N → N ≡ x₃ [MOD 8] →
        jacobiSym ((2 : ℕ) : ℤ) N = 1 := by
    by_cases h8 : 8 ∣ Q
    · -- the class mod Q determines the class mod 8; use K
      obtain ⟨K, hK0, hKR, hKj⟩ := hK
      obtain ⟨w, K', hKw, hK', hw0, hK'0, hK'c, hwq⟩ := K_decomp (a := a) hK0.ne'
      have h2Q : 2 ∣ Q := (by norm_num : 2 ∣ 8).trans h8
      have hRodd : Odd R := by
        have : Nat.Coprime R 2 := Nat.Coprime.coprime_dvd_right h2Q hRQ
        exact Nat.coprime_two_right.mp this
      have hKc : Nat.Coprime K Q := by
        unfold Nat.Coprime; rw [hKR.gcd_eq]; exact hRQ
      have hKodd : Odd K := by
        have : Nat.Coprime K 2 := Nat.Coprime.coprime_dvd_right h2Q hKc
        exact Nat.coprime_two_right.mp this
      have hwodd : Odd w := by
        have h1 : Odd (w * K') := by rw [← hKw]; exact hKodd
        exact (Nat.odd_mul.mp h1).1
      have hJw : jacobiSym ((2 : ℕ) : ℤ) w = 1 := by
        apply jac_one_of_primes
        intro q hq hqw
        have hq2a := hwq q hq hqw
        have hqodd : Odd q := by
          rcases hq.eq_two_or_odd' with h | h
          · rw [h] at hqw; exact absurd (even_iff_two_dvd.mpr hqw) (Nat.not_even_iff_odd.mpr hwodd)
          · exact h
        have hqa : q ∣ a := by
          have hc : Nat.Coprime q 2 := (Nat.coprime_two_right).mpr hqodd
          exact hc.dvd_of_dvd_mul_left hq2a
        have hqs : ¬ q ∣ s := by
          rw [hs]
          intro h
          have := Nat.le_of_dvd (by norm_num) h
          have := hq.two_le
          have := Nat.odd_iff.mp hqodd
          omega
        have := hBq q hq hqodd hqa hqs
        rw [hs] at this
        exact this
      have hJK' : jacobiSym ((2 : ℕ) : ℤ) K' = 1 := by
        have h1 := jac_a_eq_s hab hK'c
        rw [hs] at h1
        have h2 : jacobiSym (a : ℤ) K' = 1 := by rw [hK']; exact hKj
        rw [h2] at h1
        exact h1.symm
      have hJK : jacobiSym ((2 : ℕ) : ℤ) K = 1 := by
        rw [hKw]
        push_cast
        rw [jacobiSym.mul_right' _ hw0 hK'0]
        push_cast at hJw hJK'
        rw [hJw, hJK']; norm_num
      have hK8 : K ≡ R [MOD 4 * 2] := hKR.of_dvd h8
      have hJR : jacobiSym ((2 : ℕ) : ℤ) R = 1 := by
        rw [← jac_modEq hKodd hRodd hK8]; exact hJK
      refine ⟨R, hRodd, ?_, hJR, ?_⟩
      · exact Nat.ModEq.refl _
      · intro N hN hN8
        rw [jac_modEq hN hRodd (by simpa using hN8 : N ≡ R [MOD 4 * 2])]
        exact hJR
    · refine ⟨if R % 4 = 3 then 7 else 1, ?_, ?_, ?_, ?_⟩
      · split_ifs <;> decide
      · by_cases h2Q : 2 ∣ Q
        · have hRodd : Odd R := by
            have : Nat.Coprime R 2 := Nat.Coprime.coprime_dvd_right h2Q hRQ
            exact Nat.coprime_two_right.mp this
          have hd4 : Nat.gcd Q 8 ∣ 4 := by
            have hd8 : Nat.gcd Q 8 ∣ 2 ^ 3 := by simpa using Nat.gcd_dvd_right Q 8
            obtain ⟨i, hi, hdi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd8
            interval_cases i
            · rw [hdi]; norm_num
            · rw [hdi]; norm_num
            · rw [hdi]; norm_num
            · exfalso
              apply h8
              have : Nat.gcd Q 8 ∣ Q := Nat.gcd_dvd_left Q 8
              rw [hdi] at this
              simpa using this
          have h4 : (if R % 4 = 3 then 7 else 1) ≡ R [MOD 4] := by
            have := Nat.odd_iff.mp hRodd
            unfold Nat.ModEq
            split_ifs with h <;> omega
          exact h4.of_dvd hd4
        · have hcQ : Nat.Coprime Q 8 := by
            have h1 : Nat.Coprime Q 2 := (Nat.coprime_two_right).mpr (by
              rcases Nat.even_or_odd Q with h | h
              · exact absurd (even_iff_two_dvd.mp h) h2Q
              · exact h)
            have := Nat.Coprime.pow_right 3 h1
            simpa using this
          rw [hcQ.gcd_eq_one]
          exact Nat.modEq_one
      · split_ifs <;> norm_num [jacobiSym]
      · intro N hN hN8
        have hx : Odd (if R % 4 = 3 then 7 else 1) := by split_ifs <;> decide
        rw [jac_modEq hN hx (by simpa using hN8 : N ≡ _ [MOD 4 * 2])]
        split_ifs <;> norm_num [jacobiSym]
  obtain ⟨x₃, hx₃odd, hx₃, -, hx₃J⟩ := key
  have hx₃c : Nat.Coprime x₃ 8 := by
    have := (Nat.coprime_two_left).mpr hx₃odd
    have := Nat.Coprime.pow_right 3 ((Nat.coprime_two_right).mpr hx₃odd)
    simpa using this
  obtain ⟨β, hβ0, hβ1, hβ2, hβ3, hβM⟩ := exists_N_extra hQ hℓ (by norm_num : (8 : ℕ) ≠ 0)
    (M := 2 * a) (by omega) hcomp hRQ hyc hFℓ hx₃ hx₃c
  refine ⟨β, hβ0, hβM, hβ1, modEq_mul_g hβ2 hgy, ?_⟩
  rw [jac_a_eq_s hab hβM, hs]
  exact hx₃J β (odd_of_coprime_two_mul hβM) hβ3

lemma beta_sp {a s b g Q R ℓ y : ℕ} (hab : a = s * b ^ 2) (hs : s.Prime) (hs8 : s % 8 = 1)
    (ha : 2 ≤ a) (hQ : Q ≠ 0) (hℓ : ℓ ≠ 0) (hℓodd : Odd ℓ) (hRQ : Nat.Coprime R Q)
    (hg0 : g ≠ 0) (hgℓ : Nat.Coprime g ℓ)
    (hgy : g * y ≡ 1 [MOD ℓ]) (hcomp : R ≡ y [MOD Nat.gcd Q ℓ])
    (hgq : ∀ q : ℕ, q.Prime → q ∣ g → ¬ q ∣ 2 * a → jacobiSym (a : ℤ) q = 1)
    (hK : ∃ K : ℕ, 0 < K ∧ K ≡ R [MOD Q] ∧ jacobiSym (a : ℤ) (coprimePart (2 * a) K) = 1)
    (hBq : ∀ q : ℕ, q.Prime → Odd q → q ∣ a → ¬ q ∣ s → jacobiSym (s : ℤ) q = 1) :
    ∃ β : ℕ, 0 < β ∧ Nat.Coprime β (2 * a) ∧ β ≡ R [MOD Q] ∧ β * g ≡ 1 [MOD ℓ] ∧
      jacobiSym (a : ℤ) β = 1 := by
  have hyc : Nat.Coprime y ℓ := (coprime_of_mul_modEq_one hgy).2
  have hp4 : s % 4 = 1 := by omega
  have hsodd : Odd s := by rw [Nat.odd_iff]; omega
  have hsa : s ∣ a := ⟨b ^ 2, hab⟩
  have hsb : ∀ β : ℕ, Nat.Coprime β (2 * a) → Odd β → jacobiSym (a : ℤ) β = jacobiSym (β : ℤ) s :=
    fun β hβ hβodd => by
      rw [jac_a_eq_s hab hβ]
      exact jacobiSym.quadratic_reciprocity_one_mod_four hp4 hβodd
  -- (q/s) = 1 for every prime q ≠ s dividing 2a
  have hq2a : ∀ q : ℕ, q.Prime → q ≠ s → q ∣ 2 * a → jacobiSym (q : ℤ) s = 1 := by
    intro q hq hqs hq2a
    by_cases hq2 : q = 2
    · subst hq2
      rw [jac_two_val hsodd, if_pos (Or.inl hs8)]
    · have hqodd : Odd q := hq.odd_of_ne_two hq2
      have hqa : q ∣ a := by
        have hc : Nat.Coprime q 2 := (Nat.coprime_two_right).mpr hqodd
        exact hc.dvd_of_dvd_mul_left hq2a
      have hqns : ¬ q ∣ s := fun h => hqs ((Nat.prime_dvd_prime_iff_eq hq hs).mp h)
      have := hBq q hq hqodd hqa hqns
      rw [← jacobiSym.quadratic_reciprocity_one_mod_four hp4 hqodd]
      exact this
  by_cases hsQ : s ∣ Q
  · -- the class modulo Q fixes the class modulo s
    obtain ⟨β, hβ0, hβ1, hβ2, hβM⟩ := exists_N hQ hℓ (M := 2 * a) (by omega) hcomp hRQ hyc
    refine ⟨β, hβ0, hβM, hβ1, modEq_mul_g hβ2 hgy, ?_⟩
    rw [hsb β hβM (odd_of_coprime_two_mul hβM)]
    have hβR : jacobiSym (β : ℤ) s = jacobiSym (R : ℤ) s := jac_modEq_left (hβ1.of_dvd hsQ)
    rw [hβR]
    obtain ⟨K, hK0, hKR, hKj⟩ := hK
    obtain ⟨w, K', hKw, hK', hw0, hK'0, hK'c, hwq⟩ := K_decomp (a := a) hK0.ne'
    have hKc : Nat.Coprime K Q := by
      unfold Nat.Coprime; rw [hKR.gcd_eq]; exact hRQ
    have hKs : ¬ s ∣ K := by
      intro h
      have : s ∣ Nat.gcd K Q := Nat.dvd_gcd h hsQ
      rw [hKc.gcd_eq_one] at this
      exact hs.one_lt.ne' (Nat.dvd_one.mp this)
    have hJw : jacobiSym (w : ℤ) s = 1 := by
      apply jac_left_one_of_primes s w hw0
      intro q hq hqw
      have hqs : q ≠ s := by
        rintro rfl
        exact hKs (by rw [hKw]; exact dvd_mul_of_dvd_left hqw K')
      exact hq2a q hq hqs (hwq q hq hqw)
    have hJK' : jacobiSym (K' : ℤ) s = 1 := by
      rw [← hsb K' hK'c (odd_of_coprime_two_mul hK'c), hK']
      exact hKj
    have hJK : jacobiSym (K : ℤ) s = 1 := by
      rw [hKw]
      push_cast
      rw [jacobiSym.mul_left, hJw, hJK']; norm_num
    rw [← jac_modEq_left (hKR.of_dvd hsQ)]
    exact hJK
  · by_cases hsℓ : s ∣ ℓ
    · obtain ⟨β, hβ0, hβ1, hβ2, hβM⟩ := exists_N hQ hℓ (M := 2 * a) (by omega) hcomp hRQ hyc
      refine ⟨β, hβ0, hβM, hβ1, modEq_mul_g hβ2 hgy, ?_⟩
      rw [hsb β hβM (odd_of_coprime_two_mul hβM)]
      have hβg : β * g ≡ 1 [MOD s] := (modEq_mul_g hβ2 hgy).of_dvd hsℓ
      have hsg : ¬ s ∣ g := by
        intro h
        have : s ∣ Nat.gcd g ℓ := Nat.dvd_gcd h hsℓ
        rw [hgℓ.gcd_eq_one] at this
        exact hs.one_lt.ne' (Nat.dvd_one.mp this)
      have hJg : jacobiSym (g : ℤ) s = 1 := by
        apply jac_left_one_of_primes s g hg0
        intro q hq hqg
        have hqs : q ≠ s := by rintro rfl; exact hsg hqg
        by_cases hq2a' : q ∣ 2 * a
        · exact hq2a q hq hqs hq2a'
        · have h1 := hgq q hq hqg hq2a'
          have hq2 : q ≠ 2 := by
            rintro rfl
            exact hq2a' (dvd_mul_right 2 a)
          have hqodd : Odd q := hq.odd_of_ne_two hq2
          have hqb : Nat.Coprime b q := by
            have hqa : ¬ q ∣ a := fun h => hq2a' (h.mul_left 2)
            have h2 : Nat.Coprime a q := (Nat.Prime.coprime_iff_not_dvd hq).mpr hqa |>.symm
            exact Nat.Coprime.coprime_dvd_left ⟨s * b, by rw [hab]; ring⟩ h2
          have h1' : jacobiSym (a : ℤ) q = jacobiSym (s : ℤ) q := by
            have := jac_sq_mul (s := s) hqb
            rwa [← hab] at this
          rw [h1'] at h1
          rw [← jacobiSym.quadratic_reciprocity_one_mod_four hp4 hqodd]
          exact h1
      have h1 : jacobiSym ((β * g : ℕ) : ℤ) s = 1 := by
        rw [jac_modEq_left hβg]; simp
      push_cast at h1
      rw [jacobiSym.mul_left, hJg, mul_one] at h1
      exact h1
    · have hsQ' : Nat.Coprime Q s := by
        exact ((Nat.Prime.coprime_iff_not_dvd hs).mpr hsQ).symm
      have hsℓ' : Nat.Coprime s ℓ := (Nat.Prime.coprime_iff_not_dvd hs).mpr hsℓ
      obtain ⟨β, hβ0, hβ1, hβ2, hβ3, hβM⟩ := exists_N_extra hQ hℓ hs.ne_zero (M := 2 * a)
        (by omega) hcomp hRQ hyc hsℓ' (x₃ := 1)
        (by rw [hsQ'.gcd_eq_one]; exact Nat.modEq_one) (Nat.coprime_one_left _)
      refine ⟨β, hβ0, hβM, hβ1, modEq_mul_g hβ2 hgy, ?_⟩
      rw [hsb β hβM (odd_of_coprime_two_mul hβM), jac_modEq_left hβ3]
      simp

lemma beta_main {a s b g Q R ℓ y : ℕ} (hab : a = s * b ^ 2) (ha : 2 ≤ a)
    (hB1 : s = 1 ∨ s = 2 ∨ (s.Prime ∧ s % 8 = 1))
    (hBq : ∀ q : ℕ, q.Prime → Odd q → q ∣ a → ¬ q ∣ s → jacobiSym (s : ℤ) q = 1)
    (hQ : Q ≠ 0) (hℓ : ℓ ≠ 0) (hℓodd : Odd ℓ) (hRQ : Nat.Coprime R Q)
    (hg0 : g ≠ 0) (hgℓ : Nat.Coprime g ℓ) (hgy : g * y ≡ 1 [MOD ℓ])
    (hcomp : R ≡ y [MOD Nat.gcd Q ℓ])
    (hgq : ∀ q : ℕ, q.Prime → q ∣ g → ¬ q ∣ 2 * a → jacobiSym (a : ℤ) q = 1)
    (hK : ∃ K : ℕ, 0 < K ∧ K ≡ R [MOD Q] ∧ jacobiSym (a : ℤ) (coprimePart (2 * a) K) = 1) :
    ∃ β : ℕ, 0 < β ∧ Nat.Coprime β (2 * a) ∧ β ≡ R [MOD Q] ∧ β * g ≡ 1 [MOD ℓ] ∧
      jacobiSym (a : ℤ) β = 1 := by
  rcases hB1 with hs | hs | ⟨hsp, hs8⟩
  · exact beta_s1 hab hs ha hQ hℓ hRQ hgy hcomp
  · exact beta_s2 hab hs ha hQ hℓ hℓodd hRQ hgy hcomp hK hBq
  · exact beta_sp hab hsp hs8 ha hQ hℓ hℓodd hRQ hg0 hgℓ hgy hcomp hgq hK hBq

theorem ifDir {a : ℕ} (ha : 2 ≤ a) (hB : BaseCondition a) : PWTrue a := by
  intro r m hm hev hPW
  obtain ⟨hH, hG, hJ⟩ := hPW
  have ha0 : a ≠ 0 := by omega
  obtain ⟨b, hb0, hab⟩ := exists_sq_mul ha0
  obtain ⟨s, hs⟩ : ∃ s, s = sqfPart a := ⟨_, rfl⟩
  rw [← hs] at hab
  have hB' : (s = 1 ∨ s = 2 ∨ (s.Prime ∧ s % 8 = 1)) ∧
      ∀ q : ℕ, q.Prime → Odd q → q ∣ a → ¬ q ∣ s → jacobiSym (s : ℤ) q = 1 := by
    have := hB
    unfold BaseCondition at this
    rw [← hs] at this
    exact this
  apply star_of_beta ha0 hm hev hH hG
  have hg0 : 0 < Nat.gcd r m := Nat.gcd_pos_of_pos_right r hm
  have hgm : Nat.gcd r m ∣ m := Nat.gcd_dvd_right r m
  have hgr : Nat.gcd r m ∣ r := Nat.gcd_dvd_left r m
  have hcop := coprime_g_ell hH
  have hrm : Nat.Coprime (r / Nat.gcd r m) (m / Nat.gcd r m) := Nat.coprime_div_gcd_div_gcd hg0
  have hmg0 : m / Nat.gcd r m ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hm hgm) hg0).ne'
  have hcpne : coprimePart a (Nat.gcd r m) ≠ 0 := (cp_pos hg0.ne').ne'
  have hℓ0 : ell a (coprimePart a (Nat.gcd r m)) ≠ 0 :=
    ell_ne_zero hcpne (cp_dvd_self hg0.ne').2.symm
  have hℓodd := odd_ell_of_even hev hcop
  obtain ⟨y, hy⟩ := exists_inv hcop
  have hcomp := compat_Ry hgr hgm hg0 hcop hy hH
  -- primes of g outside 2a have (a/q) = 1
  have hgq : ∀ q : ℕ, q.Prime → q ∣ Nat.gcd r m → ¬ q ∣ 2 * a → jacobiSym (a : ℤ) q = 1 := by
    intro q hq hqg hq2a
    have hqa : ¬ q ∣ a := fun h => hq2a (h.mul_left 2)
    have hqca : Nat.Coprime q a := (Nat.Prime.coprime_iff_not_dvd hq).mpr hqa
    have hqcp : q ∣ coprimePart a (Nat.gcd r m) := cp_dvd_of hg0.ne' hqg hqca
    have : ell a q ∣ ell a (coprimePart a (Nat.gcd r m)) := ell_dvd_ell hqcp
    exact jac_prime_of_odd_order hq hqa (Odd.of_dvd_nat hℓodd this)
  -- (iii) gives the integer K
  obtain ⟨k, hk0, hkr, hkj⟩ := hJ hev
  have hgk : Nat.gcd r m ∣ k := by
    have h1 : k ≡ r [MOD Nat.gcd r m] := hkr.of_dvd hgm
    exact (Nat.modEq_zero_iff_dvd).mp (h1.trans ((Nat.modEq_zero_iff_dvd).mpr hgr))
  obtain ⟨K, hK⟩ := hgk
  have hK0 : 0 < K := by
    rcases Nat.eq_zero_or_pos K with h | h
    · rw [h, mul_zero] at hK; omega
    · exact h
  have hKR : K ≡ r / Nat.gcd r m [MOD m / Nat.gcd r m] := by
    have h1 : Nat.gcd r m * K ≡ Nat.gcd r m * (r / Nat.gcd r m) [MOD Nat.gcd r m * (m / Nat.gcd r m)] := by
      rw [← hK, Nat.mul_div_cancel' hgr, Nat.mul_div_cancel' hgm]
      exact hkr
    exact (Nat.ModEq.mul_left_cancel_iff' hg0.ne').mp h1
  have hKj : jacobiSym (a : ℤ) (coprimePart (2 * a) K) = 1 := by
    have hJg := jac_cp_two_a hg0.ne' hℓodd
    rw [hK, cp_mul hg0.ne' hK0.ne'] at hkj
    push_cast at hkj
    rw [jacobiSym.mul_right' _ (cp_pos hg0.ne').ne' (cp_pos hK0.ne').ne'] at hkj
    push_cast at hJg
    rw [hJg, one_mul] at hkj
    exact hkj
  exact beta_main hab ha hB'.1 hB'.2 hmg0 hℓ0 hℓodd hrm hg0.ne' hcop hy hcomp hgq
    ⟨K, hK0, hKR, hKj⟩

/-! ## Theorem 2 and the printed conjecture -/

lemma exists_odd_prime_dvd {s : ℕ} (hsf : Squarefree s) (h1 : s ≠ 1) (h2 : s ≠ 2) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ s := by
  obtain ⟨t, ht, htd⟩ := Nat.exists_prime_and_dvd h1
  by_cases ht2 : t = 2
  · rw [ht2] at htd
    obtain ⟨s', hs'⟩ := htd
    have hs'1 : s' ≠ 1 := by rintro rfl; exact h2 (by simpa using hs')
    obtain ⟨t', ht', ht'd⟩ := Nat.exists_prime_and_dvd hs'1
    by_cases ht'2 : t' = 2
    · exfalso
      rw [ht'2] at ht'd
      obtain ⟨s'', hs''⟩ := ht'd
      have h44 : 2 * 2 ∣ s := ⟨s'', by rw [hs', hs'']; ring⟩
      have := hsf 2 h44
      norm_num at this
    · exact ⟨t', ht', ht'2, by rw [hs']; exact dvd_mul_of_dvd_right ht'd 2⟩
  · exact ⟨t, ht, ht2, htd⟩

theorem onlyIf {a : ℕ} (ha : 2 ≤ a) (hn : ¬ BaseCondition a) :
    ∃ r m : ℕ, 0 < m ∧ Even (Nat.gcd r m) ∧ PWConditions a r m ∧ ¬ CondIIIstar a r m := by
  have ha0 : a ≠ 0 := by omega
  by_cases hI : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ∣ a ∧ ¬ q ∣ sqfPart a ∧
      jacobiSym ((sqfPart a : ℕ) : ℤ) q ≠ 1
  · obtain ⟨q, hq, hqodd, hqa, hqs, hqj⟩ := hI
    have hq2 : q ≠ 2 := by rintro rfl; exact absurd hqodd (by decide)
    have hcop : Nat.Coprime (sqfPart a) q :=
      ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqs).symm
    have hj : jacobiSym ((sqfPart a : ℕ) : ℤ) q = -1 := by
      rcases jac_pm_one hcop with h | h
      · exact absurd h hqj
      · exact h
    exact caseI ha hq hq2 hqa hqs hj
  · push_neg at hI
    have hfirst : ¬ (sqfPart a = 1 ∨ sqfPart a = 2 ∨ ((sqfPart a).Prime ∧ sqfPart a % 8 = 1)) :=
      fun h => hn ⟨h, hI⟩
    push_neg at hfirst
    obtain ⟨h1, h2, h3⟩ := hfirst
    have hsf := sqfPart_squarefree ha0
    by_cases hs41 : (sqfPart a).Prime ∧ sqfPart a % 4 = 1
    · have hs8 : sqfPart a % 8 = 5 := by
        have := h3 hs41.1
        have := hs41.2
        omega
      exact caseII ha hs41.1 hs8
    · obtain ⟨p, hp, hp2, hps⟩ := exists_odd_prime_dvd hsf h1 h2
      exact caseIII ha hp hp2 hps hs41

theorem printedFails : PrintedFails := by
  intro a ha hn
  obtain ⟨r, m, hm, hev, hPW, hnstar⟩ := onlyIf ha hn
  refine ⟨r, m, hm, hPW, ?_⟩
  intro n hnr hps
  exact hnstar (lemmaN a r m ha hm hev ⟨n, hnr, hps⟩).2

theorem theorem2 : Theorem2 := by
  intro a ha
  constructor
  · intro hT
    by_contra hn
    obtain ⟨r, m, hm, hev, hPW, hnstar⟩ := onlyIf ha hn
    exact hnstar (hT r m hm hev hPW)
  · exact ifDir ha

/-! ## Controls -/

lemma sqfPart_eq_of {a s b : ℕ} (hs : Squarefree s) (hab : a = s * b ^ 2) (h0 : a ≠ 0) :
    sqfPart a = s := by
  have hb0 : b ≠ 0 := by
    rintro rfl
    simp at hab
    exact h0 hab
  have hs0 : s ≠ 0 := hs.ne_zero
  refine Nat.eq_of_factorization_eq (sqfPart_ne_zero h0) hs0 fun p => ?_
  rw [sqfPart_fact h0]
  have h1 : a.factorization p = s.factorization p + 2 * b.factorization p := by
    rw [hab, Nat.factorization_mul hs0 (pow_ne_zero 2 hb0), Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  have h2 : s.factorization p ≤ 1 := (Nat.squarefree_iff_factorization_le_one hs0).mp hs p
  rw [h1]
  by_cases h : Odd (s.factorization p + 2 * b.factorization p)
  · rw [if_pos h]
    have := Nat.odd_iff.mp h
    omega
  · rw [if_neg h]
    have := Nat.not_odd_iff_even.mp h
    obtain ⟨k, hk⟩ := this
    omega

lemma baseCondition_iff {a s b : ℕ} (hs : Squarefree s) (hab : a = s * b ^ 2) (h0 : a ≠ 0) :
    BaseCondition a ↔ (s = 1 ∨ s = 2 ∨ (s.Prime ∧ s % 8 = 1)) ∧
      ∀ q : ℕ, q.Prime → Odd q → q ∣ a → ¬ q ∣ s → jacobiSym (s : ℤ) q = 1 := by
  unfold BaseCondition
  rw [sqfPart_eq_of hs hab h0]

lemma sf_two : Squarefree 2 := Nat.prime_two.squarefree
lemma sf_three : Squarefree 3 := Nat.prime_three.squarefree
lemma sf_five : Squarefree 5 := (by norm_num : Nat.Prime 5).squarefree
lemma sf_eleven : Squarefree 11 := (by norm_num : Nat.Prime 11).squarefree
lemma sf_seventeen : Squarefree 17 := (by norm_num : Nat.Prime 17).squarefree
lemma sf_six : Squarefree 6 :=
  (show (6 : ℕ) = 2 * 3 by norm_num) ▸
    Nat.squarefree_mul_iff.mpr ⟨by norm_num, Nat.prime_two.squarefree, Nat.prime_three.squarefree⟩
lemma sf_fifteen : Squarefree 15 :=
  (show (15 : ℕ) = 3 * 5 by norm_num) ▸
    Nat.squarefree_mul_iff.mpr ⟨by norm_num, Nat.prime_three.squarefree, sf_five⟩

lemma jac_two_seven : jacobiSym ((2 : ℕ) : ℤ) 7 = 1 := by
  have := jac_two_val (n := 7) (by decide)
  simpa using this

lemma jac_two_three : jacobiSym ((2 : ℕ) : ℤ) 3 = -1 := by
  have := jac_two_val (n := 3) (by decide)
  simpa using this

theorem control_BaseCondition_true : Control_BaseCondition_true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [baseCondition_iff (s := 2) (b := 1) sf_two (by norm_num) (by norm_num)]
    refine ⟨Or.inr (Or.inl rfl), ?_⟩
    intro q hq hqo hqa hqs
    have hle := Nat.le_of_dvd (by norm_num) hqa
    have h2 := hq.two_le
    have ho := Nat.odd_iff.mp hqo
    omega
  · rw [baseCondition_iff (s := 1) (b := 2) squarefree_one (by norm_num) (by norm_num)]
    refine ⟨Or.inl rfl, ?_⟩
    intro q hq hqo hqa hqs
    have hle := Nat.le_of_dvd (by norm_num) hqa
    have h2 := hq.two_le
    have ho := Nat.odd_iff.mp hqo
    interval_cases q <;> first | omega | simp
  · rw [baseCondition_iff (s := 2) (b := 2) sf_two (by norm_num) (by norm_num)]
    refine ⟨Or.inr (Or.inl rfl), ?_⟩
    intro q hq hqo hqa hqs
    have hle := Nat.le_of_dvd (by norm_num) hqa
    have h2 := hq.two_le
    have ho := Nat.odd_iff.mp hqo
    interval_cases q <;> first | omega | simp
  · rw [baseCondition_iff (s := 1) (b := 3) squarefree_one (by norm_num) (by norm_num)]
    refine ⟨Or.inl rfl, ?_⟩
    intro q hq hqo hqa hqs
    have hle := Nat.le_of_dvd (by norm_num) hqa
    have h2 := hq.two_le
    have ho := Nat.odd_iff.mp hqo
    interval_cases q <;> first | omega | simp | (norm_num at hq; done)
  · rw [baseCondition_iff (s := 17) (b := 1) sf_seventeen (by norm_num) (by norm_num)]
    refine ⟨Or.inr (Or.inr ⟨by norm_num, by norm_num⟩), ?_⟩
    intro q hq hqo hqa hqs
    have hle := Nat.le_of_dvd (by norm_num) hqa
    have h2 := hq.two_le
    have ho := Nat.odd_iff.mp hqo
    interval_cases q <;> omega
  · rw [baseCondition_iff (s := 2) (b := 7) sf_two (by norm_num) (by norm_num)]
    refine ⟨Or.inr (Or.inl rfl), ?_⟩
    intro q hq hqo hqa hqs
    have hle := Nat.le_of_dvd (by norm_num) hqa
    have h2 := hq.two_le
    have ho := Nat.odd_iff.mp hqo
    interval_cases q <;> first | omega | (norm_num at hq; done) | exact jac_two_seven

theorem control_BaseCondition_false : Control_BaseCondition_false := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [baseCondition_iff (s := 3) (b := 1) sf_three (by norm_num) (by norm_num)]
    rintro ⟨h | h | ⟨_, h⟩, _⟩ <;> omega
  · rw [baseCondition_iff (s := 5) (b := 1) sf_five (by norm_num) (by norm_num)]
    rintro ⟨h | h | ⟨_, h⟩, _⟩ <;> omega
  · rw [baseCondition_iff (s := 6) (b := 1) sf_six (by norm_num) (by norm_num)]
    rintro ⟨h | h | ⟨_, h⟩, _⟩ <;> omega
  · rw [baseCondition_iff (s := 11) (b := 1) sf_eleven (by norm_num) (by norm_num)]
    rintro ⟨h | h | ⟨_, h⟩, _⟩ <;> omega
  · rw [baseCondition_iff (s := 15) (b := 1) sf_fifteen (by norm_num) (by norm_num)]
    rintro ⟨h | h | ⟨_, h⟩, _⟩ <;> omega
  · rw [baseCondition_iff (s := 2) (b := 3) sf_two (by norm_num) (by norm_num)]
    rintro ⟨_, h⟩
    have := h 3 (by norm_num) (by decide) (by norm_num) (by norm_num)
    rw [jac_two_three] at this
    norm_num at this

/-- Consequences of Theorem 2 on the named bases. -/
theorem control_pwTrue_2 : PWTrue 2 :=
  (theorem2 2 le_rfl).mpr (control_BaseCondition_true.1)

theorem control_not_pwTrue_6 : ¬ PWTrue 6 := fun h =>
  control_BaseCondition_false.2.2.1 ((theorem2 6 (by norm_num)).mp h)

/-! ### The named failing classes -/

lemma cp_6_38 : coprimePart 6 38 = 19 := by decide +kernel
lemma cp_12_38 : coprimePart 12 38 = 19 := by decide +kernel
lemma cp_15_22 : coprimePart 15 22 = 22 := by decide +kernel
lemma cp_30_22 : coprimePart 30 22 = 11 := by decide +kernel

lemma ell_6_19 : ell 6 19 = 9 := by
  unfold ell
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨by decide +kernel, ?_⟩
  intro m hm hm0
  interval_cases m <;> decide +kernel

lemma ell_15_22 : ell 15 22 = 5 := by
  unfold ell
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨by decide +kernel, ?_⟩
  intro m hm hm0
  interval_cases m <;> decide +kernel

lemma ell_15_11 : ell 15 11 = 5 := by
  unfold ell
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨by decide +kernel, ?_⟩
  intro m hm hm0
  interval_cases m <;> decide +kernel

lemma jac_6_19 : jacobiSym ((6 : ℕ) : ℤ) 19 = 1 := by
  norm_num [jacobiSym]

lemma jac_15_11 : jacobiSym ((15 : ℕ) : ℤ) 11 = 1 := by
  norm_num [jacobiSym]

lemma jac_6_17 : jacobiSym ((6 : ℕ) : ℤ) 17 = -1 := by
  norm_num [jacobiSym]

lemma jac_15_13 : jacobiSym ((15 : ℕ) : ℤ) 13 = -1 := by
  norm_num [jacobiSym]

theorem control_failing_6 : Control_failing_6_38_304 := by
  have hgcd : Nat.gcd 38 304 = 38 := by norm_num
  refine ⟨?_, ?_⟩
  · unfold PWConditions
    refine ⟨?_, ?_, ?_⟩
    · unfold CondH
      rw [hgcd, cp_6_38, ell_6_19]
      norm_num
    · unfold CondG
      rw [hgcd, cp_6_38]
      norm_num
    · unfold CondJacobi
      intro _
      refine ⟨38, by norm_num, Nat.ModEq.refl _, ?_⟩
      rw [cp_12_38]
      exact jac_6_19
  · apply not_star_of_u1 (g := 38) (Q := 8) (R := 1) hgcd (by norm_num) (by norm_num)
      (by decide)
    · intro u hu0 hup hucop hG1 hodd hGcop
      by_contra hne
      obtain ⟨t, ht, htu⟩ := Nat.exists_prime_and_dvd hne
      have ht12 := hup t ht htu
      have htle := Nat.le_of_dvd (by norm_num) ht12
      have h2 := ht.two_le
      have hcopu : Nat.gcd u 8 = 1 := hucop
      have hGne : 38 * u ≠ 0 := Nat.mul_ne_zero (by norm_num) hu0.ne'
      have hqd : 19 ∣ coprimePart 6 (38 * u) :=
        cp_dvd_of hGne ⟨2 * u, by ring⟩ (by norm_num)
      have h9 : 9 ∣ ell 6 (coprimePart 6 (38 * u)) := by
        have := ell_dvd_ell (a := 6) hqd
        rw [ell_6_19] at this
        exact this
      have ht' : t = 2 ∨ t = 3 := by
        interval_cases t <;> first | omega | (norm_num at ht; done)
      rcases ht' with rfl | rfl
      · have : 2 ∣ Nat.gcd u 8 := Nat.dvd_gcd htu (by norm_num)
        rw [hcopu] at this
        omega
      · have h3G : 3 ∣ 38 * u := dvd_mul_of_dvd_right htu _
        have h3l : 3 ∣ ell 6 (coprimePart 6 (38 * u)) := (by norm_num : 3 ∣ 9).trans h9
        have : 3 ∣ Nat.gcd (38 * u) (ell 6 (coprimePart 6 (38 * u))) := Nat.dvd_gcd h3G h3l
        rw [Nat.Coprime.gcd_eq_one hGcop] at this
        omega
    · intro β hβ0 hβc hβm hβg h1
      rw [cp_6_38, ell_6_19] at hβg
      have hβodd : Odd β := odd_of_coprime_two_mul hβc
      have hb1 : β % 8 = 1 := by unfold Nat.ModEq at hβm; omega
      have hb2 : (β * 38) % 9 = 1 := by unfold Nat.ModEq at hβg; omega
      have hmod : β ≡ 17 [MOD 4 * 6] := by unfold Nat.ModEq; omega
      have e := jac_modEq (a := 6) hβodd (by decide : Odd 17) hmod
      rw [e, jac_6_17] at h1
      norm_num at h1

theorem control_failing_15 : Control_failing_15_22_264 := by
  have hgcd : Nat.gcd 22 264 = 22 := by norm_num
  refine ⟨?_, ?_⟩
  · unfold PWConditions
    refine ⟨?_, ?_, ?_⟩
    · unfold CondH
      rw [hgcd, cp_15_22, ell_15_22]
      norm_num
    · unfold CondG
      rw [hgcd, cp_15_22]
      norm_num
    · unfold CondJacobi
      intro _
      refine ⟨22, by norm_num, Nat.ModEq.refl _, ?_⟩
      rw [cp_30_22]
      exact jac_15_11
  · apply not_star_of_u1 (g := 22) (Q := 12) (R := 1) hgcd (by norm_num) (by norm_num)
      (by decide)
    · intro u hu0 hup hucop hG1 hodd hGcop
      by_contra hne
      obtain ⟨t, ht, htu⟩ := Nat.exists_prime_and_dvd hne
      have ht30 := hup t ht htu
      have htle := Nat.le_of_dvd (by norm_num) ht30
      have h2 := ht.two_le
      have hcopu : Nat.gcd u 12 = 1 := hucop
      have hGne : 22 * u ≠ 0 := Nat.mul_ne_zero (by norm_num) hu0.ne'
      have hqd : 11 ∣ coprimePart 15 (22 * u) :=
        cp_dvd_of hGne ⟨2 * u, by ring⟩ (by norm_num)
      have h5 : 5 ∣ ell 15 (coprimePart 15 (22 * u)) := by
        have := ell_dvd_ell (a := 15) hqd
        rw [ell_15_11] at this
        exact this
      have ht' : t = 2 ∨ t = 3 ∨ t = 5 := by
        interval_cases t <;> first | omega | (norm_num at ht; done)
      rcases ht' with rfl | rfl | rfl
      · have : 2 ∣ Nat.gcd u 12 := Nat.dvd_gcd htu (by norm_num)
        rw [hcopu] at this
        omega
      · have : 3 ∣ Nat.gcd u 12 := Nat.dvd_gcd htu (by norm_num)
        rw [hcopu] at this
        omega
      · have h5G : 5 ∣ 22 * u := dvd_mul_of_dvd_right htu _
        have : 5 ∣ Nat.gcd (22 * u) (ell 15 (coprimePart 15 (22 * u))) := Nat.dvd_gcd h5G h5
        rw [Nat.Coprime.gcd_eq_one hGcop] at this
        omega
    · intro β hβ0 hβc hβm hβg h1
      rw [cp_15_22, ell_15_22] at hβg
      have hβodd : Odd β := odd_of_coprime_two_mul hβc
      have hb1 : β % 12 = 1 := by unfold Nat.ModEq at hβm; omega
      have hb2 : (β * 22) % 5 = 1 := by unfold Nat.ModEq at hβg; omega
      have hmod : β ≡ 13 [MOD 4 * 15] := by unfold Nat.ModEq; omega
      have e := jac_modEq (a := 15) hβodd (by decide : Odd 13) hmod
      rw [e, jac_15_13] at h1
      norm_num at h1

example : Theorem2 := theorem2
example : PrintedFails := printedFails
example : SqfPartSpec := sqfPartSpec


/-! ### The fidelity review's C2, C3: further controls and the per-base conjecture -/

lemma sf_thirtythree : Squarefree 33 :=
  (show (33 : ℕ) = 3 * 11 by norm_num) ▸
    Nat.squarefree_mul_iff.mpr ⟨by norm_num, Nat.prime_three.squarefree, sf_eleven⟩
lemma sf_sixtyfive : Squarefree 65 :=
  (show (65 : ℕ) = 5 * 13 by norm_num) ▸
    Nat.squarefree_mul_iff.mpr ⟨by norm_num, sf_five, (by norm_num : Nat.Prime 13).squarefree⟩
lemma sf_seventythree : Squarefree 73 := (by norm_num : Nat.Prime 73).squarefree

lemma jac_seventeen_three : jacobiSym ((17 : ℕ) : ℤ) 3 = -1 := by
  norm_num

lemma jac_seventythree_three : jacobiSym ((73 : ℕ) : ℤ) 3 = 1 := by
  norm_num

theorem control_BaseCondition_more : Control_BaseCondition_more := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [baseCondition_iff (s := 33) (b := 1) sf_thirtythree (by norm_num) (by norm_num)]
    rintro ⟨h | h | ⟨hp, _⟩, _⟩
    · omega
    · omega
    · exact absurd hp (by norm_num)
  · rw [baseCondition_iff (s := 65) (b := 1) sf_sixtyfive (by norm_num) (by norm_num)]
    rintro ⟨h | h | ⟨hp, _⟩, _⟩
    · omega
    · omega
    · exact absurd hp (by norm_num)
  · rw [baseCondition_iff (s := 17) (b := 3) sf_seventeen (by norm_num) (by norm_num)]
    rintro ⟨_, h⟩
    have := h 3 (by norm_num) (by decide) (by norm_num) (by norm_num)
    rw [jac_seventeen_three] at this
    norm_num at this
  · rw [baseCondition_iff (s := 73) (b := 3) sf_seventythree (by norm_num) (by norm_num)]
    refine ⟨Or.inr (Or.inr ⟨by norm_num, by norm_num⟩), ?_⟩
    intro q hq hqo hqa hqs
    have h657 : (657 : ℕ) = 9 * 73 := by norm_num
    rw [h657] at hqa
    rcases (Nat.Prime.dvd_mul hq).mp hqa with h9 | h73
    · have h3 : q ∣ 3 := hq.dvd_of_dvd_pow (show q ∣ 3 ^ 2 by simpa using h9)
      have hq3 : q = 3 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h3
      subst hq3
      exact jac_seventythree_three
    · exact absurd h73 hqs

theorem printedFailsBothForms : PrintedFailsBothForms := by
  intro a ha hn
  obtain ⟨r, m, hm, hPW, hno⟩ := printedFails a ha hn
  refine ⟨?_, ?_⟩
  · intro h
    obtain ⟨n, hn1, hn2⟩ := h r m hm hPW
    exact hno n hn1 hn2
  · intro h
    obtain ⟨n, hn1, hn2⟩ := (h r m hm hPW).nonempty
    exact hno n hn1 hn2

end PW

open PW in
#print axioms PW.theorem2
open PW in
#print axioms PW.printedFails
open PW in
#print axioms PW.sqfPartSpec
open PW in
#print axioms PW.lemmaN
open PW in
#print axioms PW.onlyIf
open PW in
#print axioms PW.ifDir
open PW in
#print axioms PW.exists_prime_ell_eq
open PW in
#print axioms PW.control_BaseCondition_true
open PW in
#print axioms PW.control_BaseCondition_false
open PW in
#print axioms PW.control_failing_6
open PW in
#print axioms PW.control_failing_15
open PW in
#print axioms PW.control_pwTrue_2
open PW in
#print axioms PW.control_not_pwTrue_6
open PW in
#print axioms PW.control_BaseCondition_more
open PW in
#print axioms PW.printedFailsBothForms
