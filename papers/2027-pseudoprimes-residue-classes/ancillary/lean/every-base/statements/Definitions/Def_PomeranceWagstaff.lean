import Mathlib

/-!
# The conditions and the conjecture of Pomerance and Wagstaff on pseudoprimes in residue classes

Source: C. Pomerance and S. S. Wagstaff, Jr., "Some thoughts on pseudoprimes", Bull. Cl. Sci. Math. Nat.
Sci. Math. 46 (2021) 53-72 (arXiv:2103.00679). Page and line references below are to the published version.

The definitions are those of the paper: `n_a` (`coprimePart`), `ℓ_a(n)` (`ell`), a pseudoprime base `a`
(`IsPseudoprime`), the conditions (1.1) of the paper (`CondH`, `CondG`), the Jacobi symbol condition
(`CondJacobi`), their conjunction (`PWConditions`) and the printed conjecture (`PWConjecture`). The definitions
`NoPseudoprimeInClass` and `CounterexampleClass` say that a class `r (mod m)` satisfies the conditions and
contains no pseudoprime. `CondIIIstar` is an auxiliary condition that is not in the paper; it is a necessary
condition for a class with `gcd(r, m)` even to contain a pseudoprime (see `lemma_n`).
-/

open scoped Nat

namespace PomeranceWagstaff

/-- Pomerance and Wagstaff, p. 54, ll. 28-29 (arXiv v1, p. 2): "If a, n are positive integers, not necessarily
coprime, let `n_a` denote the largest divisor of `n` coprime to `a`." Defined literally as the largest element of
the set of divisors of `n` that are coprime to `a` (for `n = 0` this is `0`; it is never used there). -/
def coprimePart (a n : ℕ) : ℕ :=
  ((Nat.divisors n).filter (fun d => Nat.Coprime d a)).sup id

/-- Pomerance and Wagstaff, p. 54, ll. 26-27 (arXiv v1, p. 2): "For positive coprime integers `a, n` let `ℓ_a(n)`
denote the order of `a (mod n)` in `(ℤ/nℤ)^*`." Formalised as the multiplicative order of the residue `a` in the
monoid `ZMod n`; for `a` coprime to `n` (the only case used) this is the order in the unit group. -/
noncomputable def ell (a n : ℕ) : ℕ := orderOf (a : ZMod n)

/-- Pomerance and Wagstaff, p. 54, l. 3 (arXiv v1, p. 1): "a pseudoprime base `a` is a composite number `n` with
`aⁿ ≡ a (mod n)`". No condition `gcd(a, n) = 1` and no oddness of `n` is required: p. 54, ll. 29-31: "`n` is a
base-`a` pseudoprime if and only if `n` is composite, `ℓ_a(n_a) ∣ n - 1`, and `n / n_a ∣ a`"; the even pseudoprime
161038 (p. 56) is not coprime to 2. The hypothesis `a ≥ 2` is in the conjecture (Lemma 4.1, p. 64), not here. -/
def IsPseudoprime (a n : ℕ) : Prop :=
  1 < n ∧ ¬ n.Prime ∧ a ^ n ≡ a [MOD n]

/-- Pomerance and Wagstaff, (1.1), first half (p. 54, ll. 35-37; arXiv v1, p. 2): with `g = gcd(r, m)` and
`h = gcd(ℓ_a(g_a), m)`, "`h ∣ r - 1`". The divisibility is read in `ℤ` so that `r = 0` is not truncated. -/
def CondH (a r m : ℕ) : Prop :=
  ((Nat.gcd (ell a (coprimePart a (Nat.gcd r m))) m : ℕ) : ℤ) ∣ (r : ℤ) - 1

/-- Pomerance and Wagstaff, (1.1), second half (p. 54, ll. 35-37): "`g / g_a ∣ a`", with `g = gcd(r, m)`. -/
def CondG (a r m : ℕ) : Prop :=
  Nat.gcd r m / coprimePart a (Nat.gcd r m) ∣ a

/-- Pomerance and Wagstaff, p. 55, ll. 2-3 and Lemma 4.1, p. 64, ll. 22-23 ("there is an integer `k ≡ r (mod m)`")
(arXiv v1, pp. 2 and 12): "if `g` is even, the residue class `r (mod m)` must contain some integer `k` with the
Jacobi symbol `(a / k_{2a}) = 1`." Here `k` ranges over positive integers (`k_{2a}` is defined by the paper for
positive integers); a witness over a larger range would only weaken the condition, and the witnesses used in the
four classes are positive. The reading "every `k`" is not meant: it would make the necessity lemma of the paper
false (286 is a base-3 pseudoprime in the class 2 mod 4, while `k = 10` has `(3 / 5) = -1`). So `CondJacobi`
implies the condition of the paper, `PWConditions` implies the conditions of the paper, and the conjecture of the
paper implies `PWConjecture`: refuting `PWConjecture` refutes the conjecture of the paper. -/
def CondJacobi (a r m : ℕ) : Prop :=
  Even (Nat.gcd r m) →
    ∃ k : ℕ, 0 < k ∧ k ≡ r [MOD m] ∧ jacobiSym (a : ℤ) (coprimePart (2 * a) k) = 1

/-- The three necessary conditions of Pomerance and Wagstaff (the conditions (1.1) and the Jacobi condition), for a
base `a`, a residue `r` and a modulus `m`. -/
def PWConditions (a r m : ℕ) : Prop :=
  CondH a r m ∧ CondG a r m ∧ CondJacobi a r m

/-- The residue class `r (mod m)` contains no base-`a` pseudoprime. -/
def NoPseudoprimeInClass (a r m : ℕ) : Prop :=
  ∀ n : ℕ, n ≡ r [MOD m] → ¬ IsPseudoprime a n

/-- The class `r (mod m)` for the base `a` satisfies the conditions of Pomerance and Wagstaff and contains no
pseudoprime: a counterexample to their conjecture. -/
def CounterexampleClass (a r m : ℕ) : Prop :=
  2 ≤ a ∧ 0 < m ∧ PWConditions a r m ∧ NoPseudoprimeInClass a r m

/-- Pomerance and Wagstaff, p. 55, ll. 3-5 (arXiv v1, p. 2), the printed conjecture: "We conjecture that these
conditions are sufficient for there to be infinitely many base-`a` pseudoprimes `n ≡ r (mod m)`." The quantifiers
are those of Lemma 4.1 (p. 64, l. 20): `a ≥ 2` and `m > 0`. The restatement after Lemma 4.1 (p. 64, ll. 36-38) reads
"the conditions of Lemma 4.1 are not only sufficient for there to be a pseudoprime base `a` in the residue class
`r (mod m)`, but sufficient for there to be infinitely many". -/
def PWConjecture : Prop :=
  ∀ a r m : ℕ, 2 ≤ a → 0 < m → PWConditions a r m →
    {n : ℕ | n ≡ r [MOD m] ∧ IsPseudoprime a n}.Infinite

/-- An auxiliary condition (not in the paper), for a class `r (mod m)` with `g = gcd(r, m)` even. A *`2a`-cofactor*
is an integer `u ≥ 1` all of whose prime factors divide `2a`, with `gcd(u, m / g) = 1`, such that `G = g * u`
satisfies (G1) `v_p(G) ≤ v_p(a)` for every prime `p ∣ a`, (G2) `ℓ := ℓ_a(G_a)` is odd, and (G3) `gcd(G, ℓ) = 1`.
The condition asks for some `2a`-cofactor `u` and some positive integer `β`, prime to `2a`, with
`β * u ≡ r / g (mod m / g)`, `β * G ≡ 1 (mod ℓ)` and Jacobi symbol `(a / β) = 1`. -/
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

end PomeranceWagstaff
