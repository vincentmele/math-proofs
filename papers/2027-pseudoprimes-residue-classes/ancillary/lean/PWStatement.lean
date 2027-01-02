/-
  Standalone statement file (31 Dec 2026): imports only Mathlib.

  Source of the definitions: C. Pomerance and S. S. Wagstaff, Jr., "Some thoughts on pseudoprimes",
  arXiv:2103.00679 (v1, 1 Mar 2021); Bull. Cl. Sci. Math. Nat. Sci. Math. 46 (2021) 53-72
  (conditions (1.1) on p. 54, the Jacobi condition and the conjecture on p. 55, their necessity in
  Lemma 4.1 on p. 64; in arXiv v1 these are (1) and the conjecture on pp. 2-3 and Lemma 2 on p. 12).

  What this file contains: definitions (PW's printed text, quoted in the docstrings) and the statements
  to be proved, each as a `def ... : Prop`.  Nothing here is proved; the proofs are in
  `PWDisproof.lean`, which begins with a verbatim copy of this file's body.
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

/-- The class `r (mod m)` for the base `a` satisfies PW's conditions and contains no pseudoprime:
a counterexample to PW's conjecture in any of its forms below. -/
def CounterexampleClass (a r m : ℕ) : Prop :=
  2 ≤ a ∧ 0 < m ∧ PWConditions a r m ∧ NoPseudoprimeInClass a r m

/-- PW p. 55 (arXiv p. 2), the printed conjecture: "We conjecture that these conditions are sufficient
for there to be infinitely many base-`a` pseudoprimes `n ≡ r (mod m)`."  (Published version, p. 65
restatement: "sufficient for there to be infinitely many".) -/
def PWConjecture : Prop :=
  ∀ a r m : ℕ, 2 ≤ a → 0 < m → PWConditions a r m →
    {n : ℕ | n ≡ r [MOD m] ∧ IsPseudoprime a n}.Infinite

/-- The weaker existence form: every class satisfying PW's conditions contains at least one base-`a`
pseudoprime (PW p. 64, restatement of Lemma 4.1: the conditions are "not only sufficient for there
to be a pseudoprime base `a` in the residue class"). -/
def PWConjectureExists : Prop :=
  ∀ a r m : ℕ, 2 ≤ a → 0 < m → PWConditions a r m →
    ∃ n : ℕ, n ≡ r [MOD m] ∧ IsPseudoprime a n

open scoped Classical in
/-- The quantitative form that PW say a heuristic of Erdős suggests: "`P_{a,r,m}(x) = x^{1-o(1)}`",
here as the lower bound `P_{a,r,m}(x) ≥ x^{1-ε}` for every `ε > 0` and all large `x`.  (A heuristic,
not their printed conjecture; included because it is the strongest of the three.) -/
def PWConjectureCount : Prop :=
  ∀ a r m : ℕ, 2 ≤ a → 0 < m → PWConditions a r m →
    ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
      (x : ℝ) ^ (1 - ε) ≤
        (((Finset.range (x + 1)).filter
          (fun n => n ≡ r [MOD m] ∧ IsPseudoprime a n)).card : ℝ)

/-! ### The statements proved in `PWDisproof.lean` -/

/-- Proposition C (Theorem 1.3 of the paper), part (a): base 3, the class 26 mod 104. -/
def PropC_3_26_104 : Prop := CounterexampleClass 3 26 104

/-- Proposition C, part (b1): base 5, the class 8 mod 20. -/
def PropC_5_8_20 : Prop := CounterexampleClass 5 8 20

/-- Proposition C, part (b2): base 5, the class 12 mod 20. -/
def PropC_5_12_20 : Prop := CounterexampleClass 5 12 20

/-- Proposition C, part (c): base 13, the class 8 mod 52. -/
def PropC_13_8_52 : Prop := CounterexampleClass 13 8 52

/-- Proposition C (Theorem 1.3 of the paper). -/
def PropositionC : Prop :=
  PropC_3_26_104 ∧ PropC_5_8_20 ∧ PropC_5_12_20 ∧ PropC_13_8_52

/-- Headline: PW's conjecture is false (all three forms). -/
def HeadlineStatement : Prop :=
  ¬ PWConjectureExists ∧ ¬ PWConjecture ∧ ¬ PWConjectureCount

/-! ### Positive controls (the definitions are not vacuous) -/

/-- 286 = 2·11·13 is a base-3 pseudoprime (even, and coprime to the base). -/
def Control_286 : Prop := IsPseudoprime 3 286

/-- 161038 = 2·73·1103 (Lehmer 1950) is a base-2 pseudoprime. -/
def Control_161038 : Prop := IsPseudoprime 2 161038

/-- 341 = 11·31 is a base-2 pseudoprime (odd). -/
def Control_341 : Prop := IsPseudoprime 2 341

/-- 4 is a base-5 pseudoprime (5 ≡ 1 mod 4; even; it lies in the class 4 mod 20). -/
def Control_4_base5 : Prop := IsPseudoprime 5 4

/-- A class that PW's conditions admit and that does contain a pseudoprime: base 3, class 26 mod 52,
which contains 286.  (Contrast the class 26 mod 104 of Proposition C.) -/
def Control_class_26_52 : Prop :=
  PWConditions 3 26 52 ∧ 286 ≡ 26 [MOD 52] ∧ IsPseudoprime 3 286

/-- A negative control for the conditions: PW's own example `a = 2, r = 15, m = 20` fails `h ∣ r - 1`
(`g = 5`, `h = 4`). -/
def Control_fail_15_20 : Prop := ¬ CondH 2 15 20

/-! ### Lemma N (Lemma 4.2 of the paper) (necessity of (i) and (iii★), every base) -/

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

end PW
