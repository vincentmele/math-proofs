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
