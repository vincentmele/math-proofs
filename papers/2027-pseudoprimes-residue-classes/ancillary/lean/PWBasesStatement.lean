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
