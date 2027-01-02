/-
  Stage 3 of the existence chain (1 Jan 2027), standalone statement file: imports only Mathlib.

  Source: the paper and the notes on existence with its review
  (its review, "For the Lean agent").  Stage 3 states, for the COVERED bases of the review of the notes on existence:

  * `Theorem18Covered`: Theorem 1.8 of the paper (`thm:even`, proved in Section 9), for the bases in `EvenCovered`;
  * `Theorem11aCovered`: Theorem 1.1(a) of the paper (every class that satisfies (i), (ii), (iii) contains more than
    `x^{1/108-eps}` base-`a` pseudoprimes up to `x`) and the printed conjecture of Pomerance and Wagstaff
    (`PWConjectureAt a`), for the bases with `BaseCondition a` (the notes on the bases) and `R1Good a`;
  * `StableFormCovered`: the stable form (the paper, Theorem 1.2 and Corollary 1.9: a class contains a base-`a` pseudoprime iff it is
    stably admissible iff `Target` iff the count), for the bases that are `OddCovered` and `EvenCovered`;
  * `Prop101`: Proposition 10.1 of the paper ("one pseudoprime gives many"), for every base `a >= 2`.

  The definitions `coprimePart`, `ell`, `IsPseudoprime`, `CondH`, `CondG`, `CondJacobi`, `PWConditions` and `CondIIIstar` are
  copied VERBATIM (docstrings and bodies) from `PWStatement.lean`; `sqfPart`, `BaseCondition` and
  `PWConjectureAt` from `PWBasesStatement.lean`; `LiftPW`, `StablePW` and `Target` from
  `PWStableStatement.lean`; `OddCovered` from `PWExist2aStatement.lean`.  The namespace is
  `PW3` (it was `PW` in `PWStatement.lean`, `PWStable.lean`, `PWBases.lean` and `PW2a` in stage 2a, because each proof file imports modules that declare the
  earlier copies); `gen-3-statement.py` asserts that the copied text is identical to that of the sources.  The new definitions
  are `R1Good`, `EvenCovered`, `CountForm`, the four statements and the controls.  Nothing here is proved; the proofs are in
  `PWExist3.lean`, which repeats this file after its import lines, byte for byte (`check-copy-3.sh`).
-/
import Mathlib

namespace PW3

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

/-- The squarefree part `s = sqf(a)` of `a`, in the literal form: the product of the primes `p` that divide `a`
to an odd power.  The notes on the bases writes `a = s·b²` with `s` squarefree; `SqfPartSpec` below says that `sqfPart` has this
property (it is proved in `PWBases.lean`). -/
def sqfPart (a : ℕ) : ℕ := ∏ p ∈ a.primeFactors, if Odd (a.factorization p) then p else 1

/-- The notes on the bases, Theorem 2 (the third form, section 0 "Plain status"): with `s = sqf(a)`,
"`s = 1`, or `s = 2`, or `s` is a prime `≡ 1 (mod 8)`; and `(s/q) = 1` for every odd prime `q ∣ a` with
`q ∤ s`".  (`(s/q)` is the Jacobi (= Legendre) symbol `jacobiSym s q`.) -/
def BaseCondition (a : ℕ) : Prop :=
  (sqfPart a = 1 ∨ sqfPart a = 2 ∨ ((sqfPart a).Prime ∧ sqfPart a % 8 = 1)) ∧
  ∀ q : ℕ, q.Prime → Odd q → q ∣ a → ¬ q ∣ sqfPart a →
    jacobiSym ((sqfPart a : ℕ) : ℤ) q = 1

/-- PW's conjecture as printed ("infinitely many base-`a` pseudoprimes `n ≡ r (mod m)`"), for one fixed base
`a`: the per-base form of `PWConjecture` of `PWStatement.lean`, whose body
is copied literally with `a` fixed. -/
def PWConjectureAt (a : ℕ) : Prop :=
  ∀ r m : ℕ, 0 < m → PWConditions a r m →
    {n : ℕ | n ≡ r [MOD m] ∧ IsPseudoprime a n}.Infinite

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

/-- The notes on the stable form, Theorem A (3): "(i) and (ii) hold for `r mod m` if `g = gcd(r, m)` is odd; (iii★) holds for
`r mod m` if `g` is even" (`CondIIIstar` is the paper, Definition 4.1; (i) is
`CondH`, (ii) is `CondG`). -/
def Target (a r m : ℕ) : Prop :=
  (¬ Even (Nat.gcd r m) ∧ CondH a r m ∧ CondG a r m) ∨
  (Even (Nat.gcd r m) ∧ CondIIIstar a r m)

/-- the review of the notes on existence, item 4: `a` is *odd-covered* if `a = b^e` with `b ≥ 2`, `e ≥ 1` and
`b ≢ 0 (mod 12)`.  This is equivalent to "the primitive root `b₀` of `a` is `≢ 0 (mod 12)`", and it holds
whenever `12 ∤ a`.  For these bases Lemma 7.9' replaces Chebotarev's theorem in the odd classes (91,699 of the
99,999 bases `2 ≤ a ≤ 10^5`, check B3 of the review of the notes on existence). -/
def OddCovered (a : ℕ) : Prop :=
  ∃ b e : ℕ, 2 ≤ b ∧ 0 < e ∧ b ^ e = a ∧ b % 12 ≠ 0

/-! ### The covered bases (the review of the notes on existence, item 4) -/

/-- the review of the notes on existence, item 4: `R1Good a := ∃ b e, 2 ≤ b ∧ 0 < e ∧ b ^ e = a ∧ (b % 12 ∉ {0,3,8,11} ∨ (Even e ∧ b % 12 ∉ {0,1,4,9}))`
(the two sets are written as conjunctions of `≠`).  These are the bases for which a root `b` of `a` (or `-b` when `e` is even) has
`Φ_k(b) ≢ 1 (mod 12)` for a large prime `k`, so that an auxiliary prime of odd order exists by Lemma 7.9' (the notes on existence). -/
def R1Good (a : ℕ) : Prop :=
  ∃ b e : ℕ, 2 ≤ b ∧ 0 < e ∧ b ^ e = a ∧
    ((b % 12 ≠ 0 ∧ b % 12 ≠ 3 ∧ b % 12 ≠ 8 ∧ b % 12 ≠ 11) ∨
      (Even e ∧ b % 12 ≠ 0 ∧ b % 12 ≠ 1 ∧ b % 12 ≠ 4 ∧ b % 12 ≠ 9))

/-- the review of the notes on existence, item 4: `EvenCovered a := (∃ c, a = 3 c²) ∨ (R1Good a ∧ ¬ (∃ c, a = 5 c²) ∧ ¬ (∃ c, a = 15 c²))`.  For these bases
the paper's Theorem 1.8 needs no Chebotarev theorem (the paper's Lemma 7.9 is replaced by Lemma 7.9' of the notes on existence); `sqf(a) ∈ {5, 15}` is the
case of the condition (R2) of the paper's Lemma 7.7, which is not covered. -/
def EvenCovered (a : ℕ) : Prop :=
  (∃ c : ℕ, a = 3 * c ^ 2) ∨ (R1Good a ∧ ¬ (∃ c : ℕ, a = 5 * c ^ 2) ∧ ¬ (∃ c : ℕ, a = 15 * c ^ 2))

/-- The count form: for every `ε > 0` and all large `x`, the class `r mod m` contains more than `x^{1/108-ε}` base-`a`
pseudoprimes `n ≤ x` (the paper, the form of Theorems 1.1(a), 1.7, 1.8; the set is finite, `ncard` is its cardinality, `x` is real). -/
def CountForm (a r m : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → x ^ ((1 : ℝ) / 108 - ε) <
    ({n : ℕ | (n : ℝ) ≤ x ∧ n ≡ r [MOD m] ∧ IsPseudoprime a n}.ncard : ℝ)

/-! ### The statements -/

/-- The paper, Theorem 1.8 (`thm:even`), with the hypothesis `EvenCovered a` added: "Let `a ≥ 2` and let `r mod m` be a class with
`g` even that satisfies (i) and (iii★).  Then for every `ε > 0` and every `x ≥ x₀(ε, a, r, m)` there are more than
`x^{1/108-ε}` base-`a` pseudoprimes `n ≤ x` with `n ≡ r (mod m)`."  (i) is `CondH`, (iii★) is `CondIIIstar` (the paper, Definition 4.1 /
the paper, Definition 4.1); `m` is a positive integer. -/
def Theorem18Covered : Prop :=
  ∀ a r m : ℕ, 2 ≤ a → 0 < m → EvenCovered a → Even (Nat.gcd r m) → CondH a r m → CondIIIstar a r m →
    ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      x ^ ((1 : ℝ) / 108 - ε) <
        ({n : ℕ | (n : ℝ) ≤ x ∧ n ≡ r [MOD m] ∧ IsPseudoprime a n}.ncard : ℝ)

/-- The paper, Theorem 1.1(a) for the bases with `BaseCondition a` and `R1Good a`: every class that satisfies (i), (ii), (iii)
(`PWConditions`) contains more than `x^{1/108-ε}` base-`a` pseudoprimes up to `x` (`CountForm`), and the printed conjecture
of Pomerance and Wagstaff holds for `a` (`PWConjectureAt a`: infinitely many).  `BaseCondition a` is the set `𝓑` of the paper. -/
def Theorem11aCovered : Prop :=
  ∀ a : ℕ, 2 ≤ a → BaseCondition a → R1Good a →
    (∀ r m : ℕ, 0 < m → PWConditions a r m → CountForm a r m) ∧ PWConjectureAt a

/-- The printed conjecture of Pomerance and Wagstaff holds for the base `2` in every residue class, with the count `x^{1/108-ε}`
(the paper, Corollary 1.9, last statement: `2 ∈ 𝓑`): a consequence of `Theorem11aCovered` for `a = 2` (`BaseCondition 2`, `R1Good 2`). -/
def Corollary_base2 : Prop :=
  PWConjectureAt 2 ∧ ∀ r m : ℕ, 0 < m → PWConditions 2 r m → CountForm 2 r m

/-- The paper, the stable form (Theorem 1.2, with Corollary 1.9): for `a` that is `OddCovered` and `EvenCovered` and every class
`r mod m`, "contains a base-`a` pseudoprime" is equivalent to `StablePW` (some lift to every multiple of `m` satisfies (i)-(iii)),
to `Target` ((i) and (ii) if `g` is odd, (iii★) if `g` is even) and to the count form. -/
def StableFormCovered : Prop :=
  ∀ a r m : ℕ, 2 ≤ a → 0 < m → OddCovered a → EvenCovered a →
    ((∃ n : ℕ, n ≡ r [MOD m] ∧ IsPseudoprime a n) ↔ StablePW a r m) ∧
      (StablePW a r m ↔ Target a r m) ∧ (Target a r m ↔ CountForm a r m)

/-- The paper, Proposition 10.1 (`prop:onemany`), for every base `a ≥ 2`: "Let `n₁ ≡ r (mod m)` be a base-`a` pseudoprime.  For every
`ε > 0` and every `x ≥ x₀(ε, a, m, n₁)` there are more than `x^{1/108-ε}` base-`a` pseudoprimes `n ≤ x` with `n ≡ r (mod m)` and
`n₁ ∣ n`."  (`m` is a positive integer, `x` is real.) -/
def Prop101 : Prop :=
  ∀ a m r n₁ : ℕ, 2 ≤ a → 0 < m → n₁ ≡ r [MOD m] → IsPseudoprime a n₁ →
    ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      x ^ ((1 : ℝ) / 108 - ε) <
        ({n : ℕ | (n : ℝ) ≤ x ∧ n ≡ r [MOD m] ∧ n₁ ∣ n ∧ IsPseudoprime a n}.ncard : ℝ)

/-! ### Controls (the definitions are not vacuous, and the negative ones must fail) -/

/-- `2 = 2^1` (`2 % 12 = 2`), `3 = 3·1²`, `12 = 3·2²` and `16 = 2^4` are covered for the even classes. -/
def Control_EvenCovered_true : Prop := EvenCovered 2 ∧ EvenCovered 3 ∧ EvenCovered 12 ∧ EvenCovered 16

/-- `5 = 5·1²` and `15 = 15·1²` (the case (R2)) are not covered, and neither is the prime `11` (`11 % 12 = 11`, its only root is `11`,
so `R1Good 11` fails and `11` is not `3 c²`). -/
def Control_EvenCovered_false : Prop := ¬ EvenCovered 5 ∧ ¬ EvenCovered 15 ∧ ¬ EvenCovered 11

/-- The hypotheses of `Theorem18Covered` are satisfiable: `a = 2`, the class `0 mod 2` (`g = 2`; it contains `161038`, cited in the paper),
which satisfies (i) and (iii★) with `u = β = 1`. -/
def Control_hyp_18 : Prop := EvenCovered 2 ∧ Even (Nat.gcd 0 2) ∧ CondH 2 0 2 ∧ CondIIIstar 2 0 2

/-- The hypotheses of `Theorem11aCovered` are satisfiable (`a = 2`), and fail for `a = 3` (`BaseCondition 3` is false: `3 ≡ 3 mod 8`)
and for `a = 11` (`R1Good 11` is false). -/
def Control_hyp_11a : Prop :=
  BaseCondition 2 ∧ R1Good 2 ∧ ¬ BaseCondition 3 ∧ ¬ R1Good 11

/-- 341 = 11·31 is a base-2 pseudoprime, and the prime 7 is not (the hypotheses of `Prop101` are satisfiable, and `IsPseudoprime`
excludes primes). -/
def Control_pseudoprime : Prop := IsPseudoprime 2 341 ∧ ¬ IsPseudoprime 2 7

/-- The class `1 mod 2` for base 2 satisfies `Target` (it contains 341), and the class `0 mod 4` does not: `g = 4`, and (G1) of (iii★)
fails since `v₂(4 u) ≥ 2 > v₂(2) = 1`. -/
def Control_target : Prop := Target 2 1 2 ∧ ¬ Target 2 0 4

end PW3
