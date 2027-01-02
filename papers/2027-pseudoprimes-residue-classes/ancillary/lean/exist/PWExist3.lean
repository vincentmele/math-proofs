import Mathlib
import Theorems.Thm_LarsenShiftedCarmichael_lemma_9_4_residues
import PWExistStatement
import PWExist2bProp74
import PWExist2b78
import PWExist2a
import PWBases
import PWStable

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

/- ===== part P1_chi ===== -/

namespace PW2a

/-! ### The character `χ_a` modulo `q` (the paper, Lemma 2.2) and Jacobi-symbol facts -/

/-- The Jacobi symbol `J(a | n)` depends only on `n` modulo `4a`, for odd `n`. -/
lemma jac_congr {a x y : ℕ} (hx : Odd x) (hy : Odd y) (h : x ≡ y [MOD 4 * a]) :
    jacobiSym (a : ℤ) x = jacobiSym (a : ℤ) y := by
  have h1 := jacobiSym.mod_right' a hx
  have h2 := jacobiSym.mod_right' a hy
  rw [h1, h2]
  have : x % (4 * a) = y % (4 * a) := h
  rw [this]

lemma odd_mod_of_even_dvd {q n : ℕ} (hq : 2 ∣ q) (hn : Odd n) : Odd (n % q) := by
  rw [Nat.odd_iff] at hn ⊢
  have : (n % q) % 2 = n % 2 := Nat.mod_mod_of_dvd n hq
  omega

/-- `J(a | n) = J(a | n % q)` for odd `n` and `4a ∣ q`. -/
lemma jac_mod_q {a q n : ℕ} (hq : 4 * a ∣ q) (hn : Odd n) :
    jacobiSym (a : ℤ) n = jacobiSym (a : ℤ) (n % q) := by
  have h2q : 2 ∣ q := (show 2 ∣ 4 * a from ⟨2 * a, by ring⟩).trans hq
  apply jac_congr hn (odd_mod_of_even_dvd h2q hn)
  have : n % q ≡ n [MOD q] := Nat.mod_modEq n q
  exact (this.of_dvd hq).symm

lemma unit_val_coprime {q : ℕ} [NeZero q] {x : ZMod q} (hx : IsUnit x) : Nat.Coprime x.val q := by
  obtain ⟨u, rfl⟩ := hx
  exact ZMod.val_coe_unit_coprime u

lemma unit_val_odd {q : ℕ} (hq : 2 ∣ q) (hq0 : 0 < q) {x : ZMod q} (hx : IsUnit x) : Odd x.val := by
  haveI : NeZero q := ⟨hq0.ne'⟩
  exact Nat.coprime_two_right.mp (Nat.Coprime.coprime_dvd_right hq (unit_val_coprime hx))

lemma unit_val_ne_zero {q : ℕ} (hq1 : 1 < q) {x : ZMod q} (hx : IsUnit x) : x.val ≠ 0 := by
  haveI : NeZero q := ⟨by omega⟩
  intro h
  have hc := unit_val_coprime hx
  rw [h] at hc
  have : q = 1 := by simpa using hc
  omega

lemma four_dvd_pos {a q : ℕ} (hq : 4 * a ∣ q) (hq0 : 0 < q) : 0 < a ∧ 4 ≤ q ∧ 2 ∣ q := by
  have ha : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp at hq; omega)
  refine ⟨ha, ?_, (show 2 ∣ 4 * a from ⟨2 * a, by ring⟩).trans hq⟩
  have := Nat.le_of_dvd hq0 hq
  omega

/-- The real character `χ_a` modulo `q` (for `4a ∣ q`, `q > 0`), as a Dirichlet character with values in `ℂ`:
on a unit `x` of `ZMod q` it is the Jacobi symbol `J(a | x.val)`; it is `0` on the non-units. -/
noncomputable def chiA (a q : ℕ) (hq : 4 * a ∣ q) (hq0 : 0 < q) : DirichletCharacter ℂ q where
  toFun := by classical exact fun x => if IsUnit x then ((jacobiSym (a : ℤ) x.val : ℤ) : ℂ) else 0
  map_one' := by
    classical
    haveI : Fact (1 < q) := ⟨by have := (four_dvd_pos hq hq0).2.1; omega⟩
    simp [ZMod.val_one, jacobiSym.one_right]
  map_mul' := by
    classical
    intro x y
    haveI : NeZero q := ⟨hq0.ne'⟩
    obtain ⟨ha, h4, h2⟩ := four_dvd_pos hq hq0
    by_cases hx : IsUnit x
    · by_cases hy : IsUnit y
      · have hxy : IsUnit (x * y) := hx.mul hy
        simp only [hx, hy, hxy, if_true]
        rw [ZMod.val_mul]
        have hxo := unit_val_odd h2 hq0 hx
        have hyo := unit_val_odd h2 hq0 hy
        have hx0 := unit_val_ne_zero (by omega) hx
        have hy0 := unit_val_ne_zero (by omega) hy
        rw [← jac_mod_q hq (hxo.mul hyo), jacobiSym.mul_right' _ hx0 hy0]
        push_cast
        ring
      · have : ¬ IsUnit (x * y) := fun h => hy ((IsUnit.mul_iff.mp h).2)
        simp [hx, hy, this]
    · have : ¬ IsUnit (x * y) := fun h => hx ((IsUnit.mul_iff.mp h).1)
      simp [hx, this]
  map_nonunit' := by
    classical
    intro x hx
    simp [hx]

open Classical in
lemma chiA_def {a q : ℕ} (hq : 4 * a ∣ q) (hq0 : 0 < q) (x : ZMod q) :
    chiA a q hq hq0 x = if IsUnit x then ((jacobiSym (a : ℤ) x.val : ℤ) : ℂ) else 0 := rfl

/-- The value of `χ_a` at a natural number prime to `q` is the Jacobi symbol. -/
lemma chiA_apply_nat {a q : ℕ} (hq : 4 * a ∣ q) (hq0 : 0 < q) {n : ℕ} (hn : Nat.Coprime n q) :
    chiA a q hq hq0 (n : ZMod q) = ((jacobiSym (a : ℤ) n : ℤ) : ℂ) := by
  haveI : NeZero q := ⟨hq0.ne'⟩
  obtain ⟨ha, h4, h2⟩ := four_dvd_pos hq hq0
  have hu : IsUnit (n : ZMod q) := (ZMod.isUnit_iff_coprime n q).mpr hn
  have hno : Odd n := Nat.coprime_two_right.mp (Nat.Coprime.coprime_dvd_right h2 hn)
  rw [chiA_def, if_pos hu, ZMod.val_natCast, ← jac_mod_q hq hno]

/-- `χ_a` is real: `χ_a ^ 2 = 1`. -/
lemma chiA_sq {a q : ℕ} (hq : 4 * a ∣ q) (hq0 : 0 < q) : (chiA a q hq hq0) ^ 2 = 1 := by
  haveI : NeZero q := ⟨hq0.ne'⟩
  obtain ⟨ha, h4, h2⟩ := four_dvd_pos hq hq0
  apply MulChar.ext
  intro u
  rw [MulChar.pow_apply_coe, MulChar.one_apply_coe]
  have hu : IsUnit (u : ZMod q) := u.isUnit
  rw [chiA_def, if_pos hu]
  have hcop : Nat.Coprime (u : ZMod q).val q := ZMod.val_coe_unit_coprime u
  have hg : Int.gcd (a : ℤ) ((u : ZMod q).val) = 1 := by
    rw [Int.gcd_natCast_natCast]
    exact Nat.Coprime.coprime_dvd_left (Dvd.dvd.trans (show a ∣ 4 * a from ⟨4, by ring⟩) hq) hcop.symm
  have h1 := jacobiSym.sq_one hg
  exact_mod_cast h1

/-- `χ_a` takes the values `1` and `-1` only on units. -/
lemma chiA_eq_one_or_neg {a q : ℕ} (hq : 4 * a ∣ q) (hq0 : 0 < q) {x : ZMod q} (hx : IsUnit x) :
    chiA a q hq hq0 x = 1 ∨ chiA a q hq hq0 x = -1 := by
  have h := congrArg (fun χ : DirichletCharacter ℂ q => χ x) (chiA_sq hq hq0)
  have h2 : chiA a q hq hq0 x ^ 2 = 1 := by
    obtain ⟨u, rfl⟩ := hx
    have := MulChar.pow_apply_coe (chiA a q hq hq0) 2 u
    rw [← this]
    simpa using h
  have h3 : chiA a q hq hq0 x * chiA a q hq hq0 x = 1 := by rw [← sq]; exact h2
  exact mul_self_eq_one_iff.mp h3

/-! ### Euler's criterion and the class `-1` -/

lemma jac_four_a_sub_one {a : ℕ} (ha : 0 < a) : jacobiSym (a : ℤ) (4 * a - 1) = 1 := by
  have hodd : Odd (4 * a - 1) := ⟨2 * a - 1, by omega⟩
  have hb : 1 < 4 * a - 1 := by omega
  have h1 : jacobiSym ((4 * a : ℕ) : ℤ) (4 * a - 1) = 1 := by
    rw [jacobiSym.mod_left]
    have h : ((4 * a : ℕ) : ℤ) % ((4 * a - 1 : ℕ) : ℤ) = 1 := by
      have e : ((4 * a : ℕ) : ℤ) = 1 + ((4 * a - 1 : ℕ) : ℤ) * 1 := by
        have : 1 ≤ 4 * a := by omega
        push_cast [Nat.cast_sub this]; ring
      rw [e, Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (by norm_num) (by exact_mod_cast hb)
    rw [h]; exact jacobiSym.one_left _
  have h2 : jacobiSym ((4 * a : ℕ) : ℤ) (4 * a - 1) =
      jacobiSym 4 (4 * a - 1) * jacobiSym (a : ℤ) (4 * a - 1) := by
    have : ((4 * a : ℕ) : ℤ) = 4 * (a : ℤ) := by push_cast; ring
    rw [this, jacobiSym.mul_left]
  rw [h2, jacobiSym.at_four hodd, one_mul] at h1
  exact h1

/-- `J(a | n) = 1` for odd `n` with `n ≡ -1 (mod 4a)`. -/
lemma jac_neg_class {a n : ℕ} (ha : 0 < a) (hn : Odd n) (h : 4 * a ∣ n + 1) :
    jacobiSym (a : ℤ) n = 1 := by
  rw [jacobiSym.mod_right' a hn]
  have hmod : n % (4 * a) = 4 * a - 1 := by
    obtain ⟨c, hc⟩ := h
    have hsm : n % (4 * a) = (4 * a - 1) % (4 * a) := by
      have h1 : (n + 1) % (4 * a) = 0 := by rw [hc]; exact Nat.mul_mod_right _ _
      have h2 : 1 ≤ 4 * a := by omega
      have h3 : n + 1 ≡ 0 [MOD 4 * a] := h1
      have h4 : n ≡ 4 * a - 1 [MOD 4 * a] := by
        have := h3.add_right (4 * a - 1)
        have e1 : n + 1 + (4 * a - 1) = n + 4 * a := by omega
        rw [e1] at this
        have e2 : (0 : ℕ) + (4 * a - 1) = 4 * a - 1 := by omega
        rw [e2] at this
        have : n + 4 * a ≡ n [MOD 4 * a] := by
          unfold Nat.ModEq; simp
        exact this.symm.trans ‹n + 4 * a ≡ 4 * a - 1 [MOD 4 * a]›
      exact h4
    rw [hsm]
    exact Nat.mod_eq_of_lt (by omega)
  rw [hmod]
  exact jac_four_a_sub_one ha

/-- Euler's criterion: `J(a | p) = 1` gives `a ^ (p / 2) ≡ 1 (mod p)`. -/
lemma pow_half_of_jac_one {a p : ℕ} (hp : p.Prime) (h : jacobiSym (a : ℤ) p = 1) :
    a ^ (p / 2) ≡ 1 [MOD p] := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h1 := legendreSym.eq_pow p (a : ℤ)
  rw [jacobiSym.legendreSym.to_jacobiSym p (a : ℤ), h] at h1
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  simpa using h1.symm

end PW2a

/- ===== part P2a_adm ===== -/

namespace PW2a

/-! ### Admissible units, and `χ_a` on them (the paper, Lemma 7.7) -/

/-- A unit `u` modulo `q` is *admissible* (the paper, before Lemma 7.7): `u ≡ 3 (mod 4)` and `u ≢ 1` modulo every odd
prime of `q`. -/
def Adm (q : ℕ) (u : ℤ) : Prop :=
  Int.gcd u q = 1 ∧ u ≡ 3 [ZMOD 4] ∧ ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → ℓ ∣ q → ¬ (u ≡ 1 [ZMOD ℓ])

/-- A natural representative, prime to `q`, of an integer prime to `q`. -/
lemma exists_natrep {q : ℕ} (hq0 : 0 < q) {x : ℤ} (hx : Int.gcd x q = 1) :
    ∃ n : ℕ, Nat.Coprime n q ∧ x ≡ (n : ℤ) [ZMOD q] := by
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq0
  have hnn : (((x % q).toNat : ℕ) : ℤ) = x % q := Int.toNat_of_nonneg (Int.emod_nonneg _ hq'.ne')
  refine ⟨(x % q).toNat, ?_, ?_⟩
  · obtain ⟨u, v, huv⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hx
    have h1 : (((x % q).toNat : ℕ) : ZMod q) = (x : ZMod q) := by
      rw [← ZMod.intCast_mod x q, ← hnn]
      simp
    have hu : IsUnit (x : ZMod q) := by
      have : (u : ZMod q) * (x : ZMod q) = 1 := by
        have := congrArg (fun z : ℤ => (z : ZMod q)) huv
        simpa using this
      exact IsUnit.of_mul_eq_one (u : ZMod q) (by rw [mul_comm]; exact this)
    rw [← h1] at hu
    exact (ZMod.isUnit_iff_coprime _ _).mp hu
  · rw [hnn]
    exact (Int.mod_modEq x q).symm

lemma chiA_int_eq {a q : ℕ} (hq : 4 * a ∣ q) (hq0 : 0 < q) {x : ℤ} {n : ℕ}
    (hn : Nat.Coprime n q) (hxn : x ≡ (n : ℤ) [ZMOD q]) :
    chiA a q hq hq0 (x : ZMod q) = ((jacobiSym (a : ℤ) n : ℤ) : ℂ) := by
  have : (x : ZMod q) = (n : ZMod q) := by
    have := (ZMod.intCast_eq_intCast_iff x (n : ℤ) q).mpr hxn
    simpa using this
  rw [this]
  exact chiA_apply_nat hq hq0 hn

lemma three_dvd_of_a {a q : ℕ} (c : ℕ) (ha : a = 3 * c ^ 2) (hq : 4 * a ∣ q) : 3 ∣ q :=
  (show 3 ∣ 4 * a from ⟨4 * c ^ 2, by rw [ha]; ring⟩).trans hq

lemma jac_two_three_neg : jacobiSym (2 : ℤ) 3 = -1 := by
  have := jacobiSym.at_two (b := 3) (by decide)
  rw [this]
  decide

/-- If `a = c²`, every unit has `χ_a = 1`. -/
lemma chi_one_of_sq {a q : ℕ} (hq : 4 * a ∣ q) (hq0 : 0 < q) {c : ℕ} (hc : a = c ^ 2) {x : ℤ}
    (hx : Int.gcd x q = 1) : chiA a q hq hq0 (x : ZMod q) = 1 := by
  obtain ⟨n, hn, hxn⟩ := exists_natrep hq0 hx
  rw [chiA_int_eq hq hq0 hn hxn]
  have hcq : c ∣ q := (show c ∣ 4 * a from ⟨4 * c, by rw [hc]; ring⟩).trans hq
  have hcn : Nat.Coprime c n := (Nat.Coprime.coprime_dvd_left hcq hn.symm)
  have hg : Int.gcd (c : ℤ) (n : ℤ) = 1 := by rw [Int.gcd_natCast_natCast]; exact hcn
  have h1 := jacobiSym.sq_one' hg
  have : (a : ℤ) = (c : ℤ) ^ 2 := by rw [hc]; push_cast; ring
  rw [this, h1]
  simp

/-- If `a = 3 c²`, every admissible unit has `χ_a = 1` (here `3 ∣ q`, so the admissible units are `≡ 2 (mod 3)`). -/
lemma chi_one_of_three {a q : ℕ} (hq : 4 * a ∣ q) (hq0 : 0 < q) {c : ℕ} (hc : a = 3 * c ^ 2) {x : ℤ}
    (hx : Adm q x) : chiA a q hq hq0 (x : ZMod q) = 1 := by
  obtain ⟨hx1, hx4, hx3⟩ := hx
  have h3q : 3 ∣ q := three_dvd_of_a c hc hq
  obtain ⟨n, hn, hxn⟩ := exists_natrep hq0 hx1
  rw [chiA_int_eq hq hq0 hn hxn]
  have h4q : 4 ∣ q := (show 4 ∣ 4 * a from ⟨a, rfl⟩).trans hq
  have hn4 : (n : ℤ) ≡ 3 [ZMOD 4] := (hxn.of_dvd (by exact_mod_cast h4q)).symm.trans hx4
  have hn4' : n % 4 = 3 := by
    have := hn4; unfold Int.ModEq at this; omega
  have hn3 : n % 3 ≠ 0 := by
    intro h
    have : 3 ∣ n := Nat.dvd_of_mod_eq_zero h
    have h1 : 3 ∣ Nat.gcd n q := Nat.dvd_gcd this h3q
    rw [hn] at h1
    omega
  have hn3' : n % 3 ≠ 1 := by
    intro h
    apply hx3 3 Nat.prime_three (by norm_num) h3q
    have : (n : ℤ) ≡ 1 [ZMOD 3] := by unfold Int.ModEq; omega
    exact (hxn.of_dvd (by exact_mod_cast h3q)).trans this
  have hn32 : n % 3 = 2 := by omega
  have hcq : c ∣ q := (show c ∣ 4 * a from ⟨12 * c, by rw [hc]; ring⟩).trans hq
  have hcn : Nat.Coprime c n := (Nat.Coprime.coprime_dvd_left hcq hn.symm)
  have hg : Int.gcd (c : ℤ) (n : ℤ) = 1 := by rw [Int.gcd_natCast_natCast]; exact hcn
  have h1 := jacobiSym.sq_one' hg
  have ha : (a : ℤ) = 3 * (c : ℤ) ^ 2 := by rw [hc]; push_cast; ring
  rw [ha, jacobiSym.mul_left, h1, mul_one]
  have hnodd : Odd n := by rw [Nat.odd_iff]; omega
  have hrec := jacobiSym.quadratic_reciprocity_three_mod_four (a := 3) (b := n) (by norm_num) hn4'
  have e3 : ((3 : ℕ) : ℤ) = 3 := by norm_num
  rw [e3] at hrec
  rw [hrec, jacobiSym.mod_left, show ((n : ℤ) % ((3 : ℕ) : ℤ)) = 2 by omega, jac_two_three_neg]
  simp

end PW2a

/- ===== part P2b_flip ===== -/

namespace PW2a

/-! ### The flipping element of Lemma 7.7: a prime `p ∣ sqf(a)`, `p = 2` or `p ≥ 7`, gives a unit `c ≡ 1 (mod 4)` with `χ_a(c) = -1`
that is `≡ 1` modulo every odd prime of `q` except `p` (the paper, Lemma 7.7, the free prime `p*`) -/

/-- The conclusion of the two lemmas below: `c` is prime to `q`, `c ≡ 1 (mod 4)`, `J(a | c) = -1`, and for every odd prime `ℓ ∣ q`,
`x c ≢ 1` and `c ≢ y (mod ℓ)` (so that `x c` and `y c⁻¹` stay admissible). -/
def FlipOK (a q : ℕ) (x y : ℤ) (c : ℕ) : Prop :=
  Nat.Coprime c q ∧ c % 4 = 1 ∧ jacobiSym (a : ℤ) c = -1 ∧
    ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → ℓ ∣ q → ¬ (x * (c : ℤ) ≡ 1 [ZMOD ℓ]) ∧ ¬ ((c : ℤ) ≡ y [ZMOD ℓ])

lemma nat_modEq_one_int {c ℓ : ℕ} (h : c ≡ 1 [MOD ℓ]) : (c : ℤ) ≡ 1 [ZMOD ℓ] := by
  have := Int.natCast_modEq_iff.mpr h
  simpa using this

lemma prime_dvd_cofactor {p e q' ℓ : ℕ} (hp : p.Prime) (hℓ : ℓ.Prime) (hℓp : ℓ ≠ p)
    (h : ℓ ∣ p ^ e * q') : ℓ ∣ q' := by
  rcases (Nat.Prime.dvd_mul hℓ).mp h with h1 | h1
  · exact absurd ((Nat.prime_dvd_prime_iff_eq hℓ hp).mp (hℓ.dvd_of_dvd_pow h1)) hℓp
  · exact h1

lemma exists_flip_two {a q : ℕ} (hq : 4 * a ∣ q) (hq0 : 0 < q) (hodd : Odd (a.factorization 2))
    {x y : ℤ} (hx : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → ℓ ∣ q → ¬ (x ≡ 1 [ZMOD ℓ]))
    (hy : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → ℓ ∣ q → ¬ (y ≡ 1 [ZMOD ℓ])) : ∃ c, FlipOK a q x y c := by
  obtain ⟨ha, h4, h2⟩ := four_dvd_pos hq hq0
  have hj1 : 1 ≤ a.factorization 2 := by obtain ⟨t, ht⟩ := hodd; omega
  obtain ⟨j, hj⟩ : ∃ j, j = a.factorization 2 := ⟨_, rfl⟩
  obtain ⟨a', ha'⟩ : ∃ a', a' = a / 2 ^ a.factorization 2 := ⟨_, rfl⟩
  have hadec : 2 ^ j * a' = a := by rw [hj, ha']; exact Nat.ordProj_mul_ordCompl_eq_self a 2
  have ha'odd : Odd a' := by
    have := Nat.coprime_ordCompl Nat.prime_two ha.ne'
    rw [← ha'] at this
    exact Nat.coprime_two_left.mp this
  obtain ⟨e, he⟩ : ∃ e, e = q.factorization 2 := ⟨_, rfl⟩
  obtain ⟨q', hq'⟩ : ∃ q', q' = q / 2 ^ q.factorization 2 := ⟨_, rfl⟩
  have hqdec : 2 ^ e * q' = q := by rw [he, hq']; exact Nat.ordProj_mul_ordCompl_eq_self q 2
  have hcopq : Nat.Coprime 2 q' := by
    have := Nat.coprime_ordCompl Nat.prime_two hq0.ne'
    rwa [← hq'] at this
  have hcop : Nat.Coprime (2 ^ e) q' := Nat.Coprime.pow_left e hcopq
  have hj' : hodd = hodd := rfl
  have hjodd : Odd j := by rw [hj]; exact hodd
  have he3 : 3 ≤ e := by
    have h1 : 2 ^ (j + 2) ∣ q := by
      refine Dvd.dvd.trans ?_ hq
      refine ⟨a', ?_⟩
      rw [pow_add, ← hadec]; ring
    have := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hq0.ne').mp h1
    have hj1' : 1 ≤ j := by rw [hj]; exact hj1
    omega
  obtain ⟨c, hc1, hc2⟩ := Nat.chineseRemainder hcop 5 1
  have h8e : 8 ∣ 2 ^ e := by
    have : 2 ^ 3 ∣ 2 ^ e := pow_dvd_pow 2 he3
    simpa using this
  have hc8 : c % 8 = 5 := by
    have := hc1.of_dvd h8e
    unfold Nat.ModEq at this
    omega
  have hcodd : Odd c := by rw [Nat.odd_iff]; omega
  have hc4 : c % 4 = 1 := by omega
  have hcq' : Nat.Coprime c q' := by
    unfold Nat.Coprime; rw [hc2.gcd_eq]; simp
  have hcq : Nat.Coprime c q := by
    rw [← hqdec]
    exact Nat.Coprime.mul_right (Nat.Coprime.pow_right e (Nat.coprime_two_right.mpr hcodd)) hcq'
  have ha'q' : a' ∣ q' := by
    have h1 : a' ∣ q := by
      refine Dvd.dvd.trans ?_ hq
      exact ⟨2 ^ j * 4, by rw [← hadec]; ring⟩
    rw [← hqdec] at h1
    have hco : Nat.Coprime a' (2 ^ e) :=
      Nat.Coprime.pow_right e (Nat.coprime_two_right.mpr ha'odd)
    exact hco.dvd_of_dvd_mul_left h1
  have hJ2 : jacobiSym 2 c = -1 := by
    rw [jacobiSym.at_two hcodd, ← ZMod.natCast_mod c 8, hc8]
    decide
  have hJ' : jacobiSym (a' : ℤ) c = 1 := by
    have h1 := jacobiSym.quadratic_reciprocity_one_mod_four (a := c) (b := a') hc4 ha'odd
    rw [← h1]
    have h2 : (c : ℤ) % (a' : ℤ) = 1 % (a' : ℤ) := by
      have := nat_modEq_one_int (hc2.of_dvd ha'q')
      exact this
    rw [jacobiSym.mod_left' h2, jacobiSym.one_left]
  refine ⟨c, hcq, hc4, ?_, ?_⟩
  · have : (a : ℤ) = (2 : ℤ) ^ j * (a' : ℤ) := by rw [← hadec]; push_cast; ring
    rw [this, jacobiSym.mul_left, jacobiSym.pow_left, hJ2, hJ', mul_one]
    exact hjodd.neg_one_pow
  · intro ℓ hℓ hℓ2 hℓq
    have hℓq' : ℓ ∣ q' := prime_dvd_cofactor Nat.prime_two hℓ hℓ2 (by rw [hqdec]; exact hℓq)
    have hc1ℓ : (c : ℤ) ≡ 1 [ZMOD ℓ] := nat_modEq_one_int (hc2.of_dvd hℓq')
    refine ⟨fun h => hx ℓ hℓ hℓ2 hℓq ?_, fun h => hy ℓ hℓ hℓ2 hℓq (h.symm.trans hc1ℓ)⟩
    have h1 : x * 1 ≡ x * (c : ℤ) [ZMOD ℓ] := hc1ℓ.symm.mul_left x
    rw [mul_one] at h1
    exact h1.trans h


lemma seven_le_of_prime {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) (h5 : p ≠ 5) : 7 ≤ p := by
  have := hp.two_le
  by_contra hlt
  interval_cases p
  · exact h2 rfl
  · exact h3 rfl
  · norm_num at hp
  · exact h5 rfl
  · norm_num at hp

lemma nonsq_mul_sq {p : ℕ} [Fact p.Prime] {n0 s : ZMod p} (hs : s ≠ 0) (h : ¬ IsSquare n0) :
    ¬ IsSquare (s * s * n0) := by
  rintro ⟨t, ht⟩
  apply h
  refine ⟨t / s, ?_⟩
  field_simp
  linear_combination ht

lemma zmod_ne_zero_of_lt {p : ℕ} [Fact p.Prime] {k : ℕ} (hk : 0 < k) (hkp : k < p) : (k : ZMod p) ≠ 0 := by
  intro h
  have := (ZMod.natCast_eq_zero_iff k p).mp h
  have := Nat.le_of_dvd hk this
  omega

/-- A non-square modulo `p ≥ 7` different from two given residues (`n₀, 4 n₀, 9 n₀` are three distinct non-squares). -/
lemma exists_nonsq_avoid {p : ℕ} [Fact p.Prime] (hp7 : 7 ≤ p) (u v : ZMod p) :
    ∃ c : ZMod p, ¬ IsSquare c ∧ c ≠ u ∧ c ≠ v := by
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  obtain ⟨n0, hn0⟩ := FiniteField.exists_nonsquare hchar
  have hn00 : n0 ≠ 0 := fun h => hn0 (h ▸ (⟨0, by simp⟩ : IsSquare (0 : ZMod p)))
  have h2 : (2 : ZMod p) ≠ 0 := by simpa using zmod_ne_zero_of_lt (p := p) (k := 2) (by norm_num) (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := by simpa using zmod_ne_zero_of_lt (p := p) (k := 3) (by norm_num) (by omega)
  have h5 : (5 : ZMod p) ≠ 0 := by simpa using zmod_ne_zero_of_lt (p := p) (k := 5) (by norm_num) (by omega)
  have h8 : (8 : ZMod p) ≠ 0 := by
    intro h
    have := (ZMod.natCast_eq_zero_iff 8 p).mp (by exact_mod_cast h)
    have := Nat.le_of_dvd (by norm_num) this
    have hp8 : p ∣ 8 := by assumption
    have hpp : p.Prime := Fact.out
    have : p ∣ 2 ^ 3 := by simpa using hp8
    have := (Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp (hpp.dvd_of_dvd_pow this)
    omega
  have n1 : ¬ IsSquare ((2 : ZMod p) * 2 * n0) := nonsq_mul_sq h2 hn0
  have n2 : ¬ IsSquare ((3 : ZMod p) * 3 * n0) := nonsq_mul_sq h3 hn0
  have f12 : (2 : ZMod p) * 2 * n0 ≠ n0 := by
    intro h
    have : (3 : ZMod p) * n0 = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h' | h'
    · exact h3 h'
    · exact hn00 h'
  have f13 : (3 : ZMod p) * 3 * n0 ≠ n0 := by
    intro h
    have : (8 : ZMod p) * n0 = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h' | h'
    · exact h8 h'
    · exact hn00 h'
  have f23 : (3 : ZMod p) * 3 * n0 ≠ (2 : ZMod p) * 2 * n0 := by
    intro h
    have : (5 : ZMod p) * n0 = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h' | h'
    · exact h5 h'
    · exact hn00 h'
  by_contra hcon
  push Not at hcon
  have key : ∀ c : ZMod p, ¬ IsSquare c → c = u ∨ c = v := by
    intro c hc
    by_contra h
    push Not at h
    exact h.2 (hcon c hc h.1)
  rcases key n0 hn0 with h1 | h1 <;> rcases key _ n1 with h2' | h2' <;> rcases key _ n2 with h3' | h3' <;>
    first
    | exact f12 (h2'.trans h1.symm)
    | exact f13 (h3'.trans h1.symm)
    | exact f23 (h3'.trans h2'.symm)

lemma exists_flip_odd {a q : ℕ} (hq : 4 * a ∣ q) (hq0 : 0 < q) {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p)
    (hodd : Odd (a.factorization p)) {x y : ℤ} (hxu : Int.gcd x q = 1)
    (hx : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → ℓ ∣ q → ¬ (x ≡ 1 [ZMOD ℓ]))
    (hy : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → ℓ ∣ q → ¬ (y ≡ 1 [ZMOD ℓ])) : ∃ c, FlipOK a q x y c := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨ha, h4, h2⟩ := four_dvd_pos hq hq0
  have hp2 : p ≠ 2 := by omega
  have hj1 : 1 ≤ a.factorization p := by obtain ⟨t, ht⟩ := hodd; omega
  obtain ⟨j, hj⟩ : ∃ j, j = a.factorization p := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = a / p ^ a.factorization p := ⟨_, rfl⟩
  have hadec : p ^ j * b = a := by rw [hj, hb]; exact Nat.ordProj_mul_ordCompl_eq_self a p
  have hbp : Nat.Coprime p b := by
    have := Nat.coprime_ordCompl hp ha.ne'
    rwa [← hb] at this
  obtain ⟨e, he⟩ : ∃ e, e = q.factorization p := ⟨_, rfl⟩
  obtain ⟨q', hq'⟩ : ∃ q', q' = q / p ^ q.factorization p := ⟨_, rfl⟩
  have hqdec : p ^ e * q' = q := by rw [he, hq']; exact Nat.ordProj_mul_ordCompl_eq_self q p
  have hcopq : Nat.Coprime p q' := by
    have := Nat.coprime_ordCompl hp hq0.ne'
    rwa [← hq'] at this
  have hcop : Nat.Coprime (p ^ e) q' := Nat.Coprime.pow_left e hcopq
  have hjodd : Odd j := by rw [hj]; exact hodd
  have hj1' : 1 ≤ j := by rw [hj]; exact hj1
  have hpq : p ∣ q := by
    refine Dvd.dvd.trans ?_ (Dvd.dvd.trans (show a ∣ 4 * a from ⟨4, by ring⟩) hq)
    exact ⟨p ^ (j - 1) * b, by rw [← hadec]; cases j with | zero => omega | succ j' => simp [pow_succ]; ring⟩
  have he1 : 1 ≤ e := by
    rw [he]
    exact (hp.dvd_iff_one_le_factorization hq0.ne').mp hpq
  have hpe : p ∣ p ^ e := dvd_pow_self p (by omega)
  have hcop4 : Nat.Coprime 4 (p ^ e) := by
    have h24 : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hp2)
    have : Nat.Coprime (2 ^ 2) (p ^ e) := Nat.Coprime.pow 2 e h24
    simpa using this
  have h4q' : 4 ∣ q' := by
    have : 4 ∣ p ^ e * q' := by rw [hqdec]; exact (show 4 ∣ 4 * a from ⟨a, rfl⟩).trans hq
    exact hcop4.dvd_of_dvd_mul_left this
  have hb4 : 4 * b ∣ q' := by
    have h1 : 4 * b ∣ q := by
      refine Dvd.dvd.trans ?_ hq
      exact Nat.mul_dvd_mul_left 4 ⟨p ^ j, by rw [← hadec]; ring⟩
    rw [← hqdec] at h1
    have hco : Nat.Coprime (4 * b) (p ^ e) :=
      Nat.Coprime.mul_left hcop4 (Nat.Coprime.pow_right e hbp.symm)
    exact hco.dvd_of_dvd_mul_left h1
  have hxp : (x : ZMod p) ≠ 0 := by
    intro h
    have h1 : (p : ℤ) ∣ x := (ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp h
    have h2' : (p : ℤ) ∣ (q : ℤ) := by exact_mod_cast hpq
    have h3 : (p : ℤ) ∣ (Int.gcd x q : ℤ) := Int.dvd_coe_gcd h1 h2'
    rw [hxu] at h3
    have : p ∣ 1 := by exact_mod_cast h3
    exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  obtain ⟨c0, hc0sq, hc0u, hc0y⟩ := exists_nonsq_avoid hp7 ((x : ZMod p)⁻¹) (y : ZMod p)
  obtain ⟨c, hc1, hc2⟩ := Nat.chineseRemainder hcop c0.val 1
  have hcp : (c : ZMod p) = c0 := by
    have := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hc1.of_dvd hpe)
    rw [this, ZMod.natCast_zmod_val]
  have hc0 : c0 ≠ 0 := fun h => hc0sq (h ▸ (⟨0, by simp⟩ : IsSquare (0 : ZMod p)))
  have hc4 : c % 4 = 1 := by
    have := hc2.of_dvd h4q'
    unfold Nat.ModEq at this
    omega
  have hcodd : Odd c := by rw [Nat.odd_iff]; omega
  have hcpc : Nat.Coprime c p := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
    intro hd
    apply hc0
    rw [← hcp]
    exact (ZMod.natCast_eq_zero_iff c p).mpr hd
  have hcq' : Nat.Coprime c q' := by
    unfold Nat.Coprime; rw [hc2.gcd_eq]; simp
  have hcq : Nat.Coprime c q := by
    rw [← hqdec]
    exact Nat.Coprime.mul_right (Nat.Coprime.pow_right e hcpc) hcq'
  have hJb : jacobiSym (b : ℤ) c = 1 := by
    have hcb : c ≡ 1 [MOD 4 * b] := (hc2.of_dvd hb4)
    have hone : Odd 1 := odd_one
    have := jac_congr (a := b) hcodd hone hcb
    rw [this]; exact jacobiSym.one_right _
  have hJp : jacobiSym (p : ℤ) c = -1 := by
    have h1 := jacobiSym.quadratic_reciprocity_one_mod_four (a := c) (b := p) hc4 (hp.odd_of_ne_two hp2)
    rw [← h1]
    apply ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr
    rw [Int.cast_natCast, hcp]
    exact hc0sq
  refine ⟨c, hcq, hc4, ?_, ?_⟩
  · have : (a : ℤ) = (p : ℤ) ^ j * (b : ℤ) := by rw [← hadec]; push_cast; ring
    rw [this, jacobiSym.mul_left, jacobiSym.pow_left, hJp, hJb, mul_one]
    exact hjodd.neg_one_pow
  · intro ℓ hℓ hℓ2 hℓq
    by_cases hℓp : ℓ = p
    · subst hℓp
      constructor
      · intro h
        have h1 := (ZMod.intCast_eq_intCast_iff _ _ ℓ).mpr h
        push_cast at h1
        rw [hcp] at h1
        apply hc0u
        exact (eq_inv_of_mul_eq_one_right h1)
      · intro h
        have h1 := (ZMod.intCast_eq_intCast_iff _ _ ℓ).mpr h
        push_cast at h1
        rw [hcp] at h1
        exact hc0y h1
    · have hℓq' : ℓ ∣ q' := prime_dvd_cofactor hp hℓ hℓp (by rw [hqdec]; exact hℓq)
      have hc1ℓ : (c : ℤ) ≡ 1 [ZMOD ℓ] := nat_modEq_one_int (hc2.of_dvd hℓq')
      refine ⟨fun h => hx ℓ hℓ hℓ2 hℓq ?_, fun h => hy ℓ hℓ hℓ2 hℓq (h.symm.trans hc1ℓ)⟩
      have h1 : x * 1 ≡ x * (c : ℤ) [ZMOD ℓ] := hc1ℓ.symm.mul_left x
      rw [mul_one] at h1
      exact h1.trans h

end PW2a

/- ===== part P2c_l77 ===== -/

namespace PW2a

/-! ### Lemma 7.7 of the paper (`lem:residuesstar`) for the covered bases -/

/-- The shape of `a` that Lemma 7.7 is proved for here (the review of the notes on existence, item 4): `a` is a square, or `3 c²`, or some prime `p ≠ 3, 5`
divides `sqf(a)` (`v_p(a)` odd).  (`a ∈ {5 c², 15 c²}` is the case of the paper's condition (R2) and is not covered.) -/
def AStruct (a : ℕ) : Prop :=
  (∃ c, a = c ^ 2) ∨ (∃ c, a = 3 * c ^ 2) ∨ (∃ p : ℕ, p.Prime ∧ p ≠ 3 ∧ p ≠ 5 ∧ Odd (a.factorization p))

/-- Two admissible units with `χ_a = -1` are replaced by two with `χ_a = 1` and the same product. -/
lemma flip_pair {a q : ℕ} (hq : 4 * a ∣ q) (hq0 : 0 < q)
    (hA : ∃ p : ℕ, p.Prime ∧ p ≠ 3 ∧ p ≠ 5 ∧ Odd (a.factorization p))
    {x y : ℤ} (hx : Adm q x) (hy : Adm q y)
    (hχx : chiA a q hq hq0 (x : ZMod q) = -1) (hχy : chiA a q hq hq0 (y : ZMod q) = -1) :
    ∃ x' y' : ℤ, Adm q x' ∧ Adm q y' ∧ chiA a q hq hq0 (x' : ZMod q) = 1 ∧
      chiA a q hq hq0 (y' : ZMod q) = 1 ∧ x' * y' ≡ x * y [ZMOD q] := by
  obtain ⟨hx1, hx4, hx3⟩ := hx
  obtain ⟨hy1, hy4, hy3⟩ := hy
  obtain ⟨p, hp, hp3, hp5, hpodd⟩ := hA
  obtain ⟨c, hc⟩ : ∃ c, FlipOK a q x y c := by
    by_cases hp2 : p = 2
    · subst hp2
      exact exists_flip_two hq hq0 hpodd hx3 hy3
    · exact exists_flip_odd hq hq0 hp (seven_le_of_prime hp hp2 hp3 hp5) hpodd hx1 hx3 hy3
  obtain ⟨hcq, hc4, hcJ, hcl⟩ := hc
  obtain ⟨c', hcc'⟩ := exists_inv hcq
  have h4q : 4 ∣ q := (show 4 ∣ 4 * a from ⟨a, rfl⟩).trans hq
  have hc4z : (c : ℤ) ≡ 1 [ZMOD 4] := by unfold Int.ModEq; omega
  have hcc'z : (c : ℤ) * c' ≡ 1 [ZMOD q] := by
    have := Int.natCast_modEq_iff.mpr hcc'
    simpa using this
  have hcq' : Nat.Coprime c' q := (coprime_of_mul_modEq_one hcc').2
  have hc'4 : (c' : ℤ) ≡ 1 [ZMOD 4] := by
    have h1 : (c : ℤ) * c' ≡ 1 [ZMOD 4] := hcc'z.of_dvd (by exact_mod_cast h4q)
    have h2 : (c : ℤ) * c' ≡ 1 * c' [ZMOD 4] := hc4z.mul_right c'
    rw [one_mul] at h2
    exact h2.symm.trans h1
  have hcz : IsCoprime (c : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.mpr hcq
  have hc'z : IsCoprime (c' : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.mpr hcq'
  have hxz : IsCoprime x (q : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr hx1
  have hyz : IsCoprime y (q : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr hy1
  -- χ on c and c'
  have hχc : chiA a q hq hq0 (c : ZMod q) = -1 := by
    rw [chiA_apply_nat hq hq0 hcq, hcJ]; simp
  have hcc'zm : (c : ZMod q) * (c' : ZMod q) = 1 := by
    have := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hcc'
    simpa using this
  have hχc' : chiA a q hq hq0 (c' : ZMod q) = -1 := by
    have h1 : chiA a q hq hq0 (c : ZMod q) * chiA a q hq hq0 (c' : ZMod q) = 1 := by
      rw [← map_mul, hcc'zm, map_one]
    rw [hχc] at h1
    linear_combination -h1
  refine ⟨x * c, y * c', ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact Int.isCoprime_iff_gcd_eq_one.mp (hxz.mul_left hcz)
  · have := hx4.mul hc4z
    simpa using this
  · intro ℓ hℓ hℓ2 hℓq h
    exact (hcl ℓ hℓ hℓ2 hℓq).1 (by simpa [mul_comm] using h)
  · exact Int.isCoprime_iff_gcd_eq_one.mp (hyz.mul_left hc'z)
  · have := hy4.mul hc'4
    simpa using this
  · intro ℓ hℓ hℓ2 hℓq h
    apply (hcl ℓ hℓ hℓ2 hℓq).2
    have hℓz : (ℓ : ℤ) ∣ (q : ℤ) := by exact_mod_cast hℓq
    have h1 : y * c' * c ≡ 1 * c [ZMOD ℓ] := h.mul_right c
    have h2 : y * c' * c = y * (c * c') := by ring
    have h3 : (c : ℤ) * c' ≡ 1 [ZMOD ℓ] := hcc'z.of_dvd hℓz
    have h4 : y * (c * c') ≡ y * 1 [ZMOD ℓ] := h3.mul_left y
    rw [h2, one_mul] at h1
    rw [mul_one] at h4
    exact (h4.symm.trans h1).symm
  · push_cast
    rw [map_mul, hχx, hχc]; norm_num
  · push_cast
    rw [map_mul, hχy, hχc']; norm_num
  · have h1 : x * c * (y * c') = x * y * (c * c') := by ring
    rw [h1]
    have h2 : x * y * (c * c') ≡ x * y * 1 [ZMOD q] := hcc'z.mul_left (x * y)
    rw [mul_one] at h2
    exact h2

lemma lemma77_rep {q : ℕ} (hq : 4 ∣ q) (hq0 : 0 < q) {α : ℤ} (hα : Int.gcd α q = 1)
    (hR1 : 3 ∣ q → (α ≡ 1 [ZMOD 3] ↔ α ≡ 1 [ZMOD 4])) :
    ∃ n : ℤ, n ≡ α [ZMOD q] ∧ (n ≡ 1 [ZMOD 12] ∨ n ≡ 11 [ZMOD 12]) := by
  have hcop : ∀ p : ℕ, p.Prime → p ∣ q → ¬ ((p : ℤ) ∣ α) := by
    intro p hp hpq hpa
    have h1 : (p : ℤ) ∣ (Int.gcd α q : ℤ) := Int.dvd_coe_gcd hpa (by exact_mod_cast hpq)
    rw [hα] at h1
    have : p ∣ 1 := by exact_mod_cast h1
    exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  have hα2 : α % 2 = 1 := by
    have := hcop 2 Nat.prime_two (dvd_trans (by norm_num) hq)
    omega
  by_cases h3 : 3 ∣ q
  · have hα3 : α % 3 ≠ 0 := by
      have := hcop 3 Nat.prime_three h3
      omega
    refine ⟨α, Int.ModEq.refl _, ?_⟩
    have hr := hR1 h3
    unfold Int.ModEq at hr ⊢
    omega
  · have hco : Nat.Coprime q 3 := by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]; exact h3
    have h4 : (α ≡ 1 [ZMOD 4]) ∨ (α ≡ 3 [ZMOD 4]) := by
      unfold Int.ModEq; omega
    rcases h4 with h4 | h4
    · obtain ⟨n, hn1, hn2⟩ := int_crt hco α 1
      refine ⟨n, hn1, Or.inl ?_⟩
      have hn4 : n ≡ α [ZMOD 4] := hn1.of_dvd (by exact_mod_cast hq)
      unfold Int.ModEq at hn4 hn2 h4 ⊢
      omega
    · obtain ⟨n, hn1, hn2⟩ := int_crt hco α 2
      refine ⟨n, hn1, Or.inr ?_⟩
      have hn4 : n ≡ α [ZMOD 4] := hn1.of_dvd (by exact_mod_cast hq)
      unfold Int.ModEq at hn4 hn2 h4 ⊢
      omega

/-- **Lemma 7.7 of the paper** (`lem:residuesstar`), for the bases of shape `AStruct a` (so (R2) is void), from Lemma 7.7 with `a = 1`
(`h94`, paper 242's `lemma_9_4_residues`): a unit `α` modulo `q` (`4a ∣ q`) with `χ_a(α) = 1` satisfying (R1) is a product of `k ∈ {2, 3}`
admissible units with `χ_a = 1`. -/
theorem lemma77 (h94 : Res94) {a q : ℕ} (hq : 4 * a ∣ q) (hq0 : 0 < q) (hA : AStruct a) {α : ℤ}
    (hα : Int.gcd α q = 1) (hχ : chiA a q hq hq0 (α : ZMod q) = 1)
    (hR1 : 3 ∣ q → (α ≡ 1 [ZMOD 3] ↔ α ≡ 1 [ZMOD 4])) :
    PW.RStarChi q (chiA a q hq hq0) α := by
  have h4q : 4 ∣ q := (show 4 ∣ 4 * a from ⟨a, rfl⟩).trans hq
  obtain ⟨k, hk, as, has, hprod⟩ := h94 q hq0 α hα (lemma77_rep h4q hq0 hα hR1)
  have hadm : ∀ i, Adm q (as i) := by
    intro i
    obtain ⟨h1, h2, h3⟩ := has i
    refine ⟨?_, h2, ?_⟩
    · rwa [lcm_four h4q] at h1
    · intro ℓ hℓ hℓ2 hℓq hcon
      apply h3 ℓ (Nat.mem_primeFactors.mpr ⟨hℓ, hℓq, hq0.ne'⟩) hℓ2
      have := (Int.modEq_iff_dvd).mp hcon.symm
      simpa using this
  have hunit : ∀ i, IsUnit ((as i : ℤ) : ZMod q) := by
    intro i
    obtain ⟨u, v, huv⟩ := Int.isCoprime_iff_gcd_eq_one.mpr (hadm i).1
    have : (u : ZMod q) * ((as i : ℤ) : ZMod q) = 1 := by
      have := congrArg (fun z : ℤ => (z : ZMod q)) huv
      simpa using this
    exact IsUnit.of_mul_eq_one (u : ZMod q) (by rw [mul_comm]; exact this)
  have hsign : ∀ i, chiA a q hq hq0 ((as i : ℤ) : ZMod q) = 1 ∨
      chiA a q hq hq0 ((as i : ℤ) : ZMod q) = -1 := fun i => chiA_eq_one_or_neg hq hq0 (hunit i)
  have hprodχ : ∏ i, chiA a q hq hq0 ((as i : ℤ) : ZMod q) = 1 := by
    rw [← map_prod]
    have : ((∏ i, as i : ℤ) : ZMod q) = (α : ZMod q) := by
      exact (ZMod.intCast_eq_intCast_iff _ _ _).mpr hprod
    rw [← hχ]
    congr 1
    rw [← this]; push_cast; rfl
  -- assemble an `RStarChi` from a family with all `χ_a = 1`
  have finish : ∀ (u : Fin k → ℤ), (∀ i, Adm q (u i)) →
      (∀ i, chiA a q hq hq0 ((u i : ℤ) : ZMod q) = 1) → ∏ i, u i ≡ α [ZMOD q] →
      PW.RStarChi q (chiA a q hq hq0) α := by
    intro u hu hχu hp
    exact ⟨k, u, by omega, fun i => ⟨(hu i).1, (hu i).2.1, (hu i).2.2, hχu i⟩, hp⟩
  have finish2 : ∀ x y : ℤ, Adm q x → Adm q y → chiA a q hq hq0 (x : ZMod q) = 1 →
      chiA a q hq hq0 (y : ZMod q) = 1 → x * y ≡ α [ZMOD q] → PW.RStarChi q (chiA a q hq hq0) α := by
    intro x y hx hy hχx hχy hp
    refine ⟨2, ![x, y], le_refl _, fun i => ?_, by simpa [Fin.prod_univ_two] using hp⟩
    fin_cases i
    · exact ⟨hx.1, hx.2.1, hx.2.2, hχx⟩
    · exact ⟨hy.1, hy.2.1, hy.2.2, hχy⟩
  have finish3 : ∀ x y z : ℤ, Adm q x → Adm q y → Adm q z → chiA a q hq hq0 (x : ZMod q) = 1 →
      chiA a q hq hq0 (y : ZMod q) = 1 → chiA a q hq hq0 (z : ZMod q) = 1 → x * y * z ≡ α [ZMOD q] →
      PW.RStarChi q (chiA a q hq hq0) α := by
    intro x y z hx hy hz hχx hχy hχz hp
    refine ⟨3, ![x, y, z], by norm_num, fun i => ?_, by simpa [Fin.prod_univ_three] using hp⟩
    fin_cases i
    · exact ⟨hx.1, hx.2.1, hx.2.2, hχx⟩
    · exact ⟨hy.1, hy.2.1, hy.2.2, hχy⟩
    · exact ⟨hz.1, hz.2.1, hz.2.2, hχz⟩
  rcases hA with ⟨c, hc⟩ | ⟨c, hc⟩ | hp
  · exact finish as hadm (fun i => chi_one_of_sq hq hq0 hc (hadm i).1) hprod
  · exact finish as hadm (fun i => chi_one_of_three hq hq0 hc (hadm i)) hprod
  · -- a free prime: flip the negative signs in pairs
    rcases hk with rfl | rfl
    · rw [Fin.prod_univ_two] at hprodχ hprod
      have h0 := hsign 0
      have h1 := hsign 1
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
      · exact finish2 _ _ (hadm 0) (hadm 1) h0 h1 hprod
      · rw [h0, h1] at hprodχ; norm_num at hprodχ
      · rw [h0, h1] at hprodχ; norm_num at hprodχ
      · obtain ⟨x', y', hx', hy', hχx', hχy', hxy⟩ := flip_pair hq hq0 hp (hadm 0) (hadm 1) h0 h1
        exact finish2 x' y' hx' hy' hχx' hχy' (hxy.trans hprod)
    · rw [Fin.prod_univ_three] at hprodχ hprod
      have h0 := hsign 0
      have h1 := hsign 1
      have h2 := hsign 2
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact finish3 _ _ _ (hadm 0) (hadm 1) (hadm 2) h0 h1 h2 hprod
      · rw [h0, h1, h2] at hprodχ; norm_num at hprodχ
      · rw [h0, h1, h2] at hprodχ; norm_num at hprodχ
      · obtain ⟨x', y', hx', hy', hχx', hχy', hxy⟩ := flip_pair hq hq0 hp (hadm 1) (hadm 2) h1 h2
        refine finish3 (as 0) x' y' (hadm 0) hx' hy' h0 hχx' hχy' ?_
        calc as 0 * x' * y' = as 0 * (x' * y') := by ring
          _ ≡ as 0 * (as 1 * as 2) [ZMOD q] := hxy.mul_left _
          _ = as 0 * as 1 * as 2 := by ring
          _ ≡ α [ZMOD q] := hprod
      · rw [h0, h1, h2] at hprodχ; norm_num at hprodχ
      · obtain ⟨x', y', hx', hy', hχx', hχy', hxy⟩ := flip_pair hq hq0 hp (hadm 0) (hadm 2) h0 h2
        refine finish3 x' (as 1) y' hx' (hadm 1) hy' hχx' h1 hχy' ?_
        calc x' * as 1 * y' = as 1 * (x' * y') := by ring
          _ ≡ as 1 * (as 0 * as 2) [ZMOD q] := hxy.mul_left _
          _ = as 0 * as 1 * as 2 := by ring
          _ ≡ α [ZMOD q] := hprod
      · obtain ⟨x', y', hx', hy', hχx', hχy', hxy⟩ := flip_pair hq hq0 hp (hadm 0) (hadm 1) h0 h1
        refine finish3 x' y' (as 2) hx' hy' (hadm 2) hχx' hχy' h2 ?_
        calc x' * y' * as 2 ≡ as 0 * as 1 * as 2 [ZMOD q] := hxy.mul_right _
          _ ≡ α [ZMOD q] := hprod
      · rw [h0, h1, h2] at hprodχ; norm_num at hprodχ

end PW2a

/- ===== part P3_core ===== -/

namespace PW2a

/-! ### The core of Theorem 1.8 (the paper, Theorem 9.1, Steps 2 to 4), for an even `G` -/

/-- The local verification that `G P N` is a base-`a` pseudoprime, for an even `n = G P N` (the paper, Theorem 9.1, Step 4):
the conditions at the primes of `P` and of `N` are `a ^ (n - 1) ≡ 1 (mod p)` (for `p ∤ a`). -/
lemma pseudo_triple_even {a G P N : ℕ} (ha : 2 ≤ a) (hG : 0 < G) (hP : 1 < P) (hN : 0 < N)
    (hPnp : ¬ P.Prime) (hGP : Nat.Coprime G P) (hNGP : Nat.Coprime N (G * P))
    (hPsq : Squarefree P) (hNsq : Squarefree N)
    (hcpG : a ^ (G * P * N - 1) ≡ 1 [MOD coprimePart a G]) (hcg : G / coprimePart a G ∣ a)
    (hPd : ∀ p ∈ P.primeFactors, ¬ p ∣ a → a ^ (G * P * N - 1) ≡ 1 [MOD p])
    (hNd : ∀ p ∈ N.primeFactors, ¬ p ∣ a → a ^ (G * P * N - 1) ≡ 1 [MOD p]) :
    IsPseudoprime a (G * P * N) := by
  have ha0 : a ≠ 0 := by omega
  have hPN : P ≤ G * P * N := by
    calc P = 1 * P * 1 := by ring
      _ ≤ G * P * N := Nat.mul_le_mul (Nat.mul_le_mul hG le_rfl) hN
  have hn2 : 2 ≤ G * P * N := by omega
  refine ⟨by omega, ?_, ?_⟩
  · intro hpr
    have hPd' : P ∣ G * P * N := ⟨G * N, by ring⟩
    rcases hpr.eq_one_or_self_of_dvd P hPd' with h | h
    · omega
    · exact hPnp (h ▸ hpr)
  · apply pseudo_of_local ha hn2
    intro p hp hpn
    have hfact := fact_mul3 (p := p) (P := P) hG.ne' (by omega) hN.ne'
    have hn1 : 1 ≤ G * P * N := by omega
    have hpa_one : p ∣ a → 1 ≤ a.factorization p := fun h =>
      hp.factorization_pos_of_dvd ha0 h
    rcases (Nat.Prime.dvd_mul hp).mp hpn with hpGP | hpN
    · rcases (Nat.Prime.dvd_mul hp).mp hpGP with hpG | hpP
      · have hpP : ¬ p ∣ P := not_dvd_of_coprime' hGP hp hpG
        have hpN : ¬ p ∣ N := fun h => not_dvd_of_coprime' hNGP hp h (dvd_mul_of_dvd_left hpG P)
        have hv : (G * P * N).factorization p = G.factorization p := by
          rw [hfact, Nat.factorization_eq_zero_of_not_dvd hpP, Nat.factorization_eq_zero_of_not_dvd hpN]
          simp
        rw [hv]
        refine ⟨fun hpa => ?_, fun hpa => ?_⟩
        · have hcp : (coprimePart a G).factorization p = G.factorization p := by
            rw [cp_fact hG.ne' hp, if_neg hpa]
          have hdvd : p ^ G.factorization p ∣ coprimePart a G := by
            rw [← hcp]; exact Nat.ordProj_dvd _ _
          exact hcpG.of_dvd hdvd
        · exact ((condG_iff hG.ne' ha0).mp hcg) p hp hpa
      · have hpG : ¬ p ∣ G := fun h => not_dvd_of_coprime' hGP hp h hpP
        have hpN : ¬ p ∣ N := not_dvd_of_coprime' hNGP.symm hp (dvd_mul_of_dvd_right hpP G)
        have hv : (G * P * N).factorization p = 1 := by
          rw [hfact, Nat.factorization_eq_zero_of_not_dvd hpG, Nat.factorization_eq_zero_of_not_dvd hpN,
            fact_one_of_sqf hPsq hp hpP]
        rw [hv]
        refine ⟨fun hpa => ?_, fun hpa => hpa_one hpa⟩
        have := hPd p (Nat.mem_primeFactors.mpr ⟨hp, hpP, by omega⟩) hpa
        simpa using this
    · have hpGP : ¬ p ∣ G * P := not_dvd_of_coprime' hNGP hp hpN
      have hpG : ¬ p ∣ G := fun h => hpGP (dvd_mul_of_dvd_left h P)
      have hpP : ¬ p ∣ P := fun h => hpGP (dvd_mul_of_dvd_right h G)
      have hv : (G * P * N).factorization p = 1 := by
        rw [hfact, Nat.factorization_eq_zero_of_not_dvd hpG, Nat.factorization_eq_zero_of_not_dvd hpP,
          fact_one_of_sqf hNsq hp hpN]
      rw [hv]
      refine ⟨fun hpa => ?_, fun hpa => hpa_one hpa⟩
      have := hNd p (Nat.mem_primeFactors.mpr ⟨hp, hpN, by omega⟩) hpa
      simpa using this

lemma coprime_four_mul' {b a : ℕ} (h : Nat.Coprime b (2 * a)) : Nat.Coprime b (4 * a) := by
  have h2 : Nat.Coprime b 2 := Nat.Coprime.coprime_dvd_right (Dvd.intro _ rfl) h
  have ha : Nat.Coprime b a := Nat.Coprime.coprime_dvd_right (Dvd.intro_left _ rfl) h
  have : Nat.Coprime b (2 ^ 2) := Nat.Coprime.pow_right 2 h2
  have h4 : Nat.Coprime b 4 := by simpa using this
  exact Nat.Coprime.mul_right h4 ha

/-- Steps 2 and 3 of the paper, Theorem 9.1 (the multiplier `P` of Lemma 7.8 with the character `χ_a`, and the seed parameters), and the
verification of Step 4 for a seed `N`, for a class given by `(M, R, G, t, L)`: `G` even, `G ∣ M`, `G ∣ R`, `t ≡ R / G (mod M / G)`,
`G t ≡ 1 (mod L)` with `ℓ_a(G_a) ∣ L`, `t` prime to `2a`, and (R★) for `t` modulo `Q = lcm(M/G, L, 4a)` with `χ_a`
(the hypothesis `hR`, supplied by Lemma 7.7). -/
lemma core_data_even (h78 : PW.Lemma78)
    {a M R G t L : ℕ} (ha : 2 ≤ a) (hM : 0 < M) (hG0 : 0 < G) (hGev : Even G) (hGM : G ∣ M) (hGR : G ∣ R)
    (ht : t ≡ R / G [MOD M / G]) (htc : Nat.Coprime t (M / G)) (hL0 : L ≠ 0)
    (hL : ell a (coprimePart a G) ∣ L) (htl : G * t ≡ 1 [MOD L]) (hta : Nat.Coprime t (2 * a))
    (hcg : G / coprimePart a G ∣ a) {Q : ℕ} (hQdef : Q = Nat.lcm (Nat.lcm (M / G) L) (4 * a))
    (hQ4 : 4 * a ∣ Q) (hQ0 : 0 < Q) (hR : PW.RStarChi Q (chiA a Q hQ4 hQ0) (t : ℤ)) :
    ∃ (P q0 : ℕ) (a0 : ℤ) (ℓ0 : ℕ), 0 < G * P ∧ Even (G * P) ∧ 0 < q0 ∧ Even q0 ∧ Int.gcd a0 q0 = 1 ∧
      Int.gcd (a0 - 1) q0 = 2 ∧ 0 < ℓ0 ∧
      ∀ N : ℕ, Squarefree N → Nat.Coprime N (2 * (G * P) * q0) → N.primeFactors.card ≡ 2 [MOD ℓ0] →
        (∀ p ∈ N.primeFactors, (p : ℤ) ≡ a0 [ZMOD q0] ∧ ((p : ℤ) - 1) / 2 ∣ ((G * P : ℕ) : ℤ) * N - 1) →
        G * P * N ≡ R [MOD M] ∧ IsPseudoprime a (G * P * N) := by
  classical
  set cpG := coprimePart a G with hcpG
  have hcpG0 : cpG ≠ 0 := (cp_pos hG0.ne').ne'
  set A := M / G with hA
  have hMA : G * A = M := Nat.mul_div_cancel' hGM
  have hA0 : A ≠ 0 := by intro h; rw [h] at hMA; omega
  have ha0 : 0 < a := by omega
  have h4Q : 4 ∣ Q := (show 4 ∣ 4 * a from ⟨a, rfl⟩).trans hQ4
  have hAQ : A ∣ Q := by rw [hQdef]; exact (Nat.dvd_lcm_left A L).trans (Nat.dvd_lcm_left _ _)
  have hLQ : L ∣ Q := by rw [hQdef]; exact (Nat.dvd_lcm_right A L).trans (Nat.dvd_lcm_left _ _)
  obtain ⟨hGL, htL⟩ := coprime_of_mul_modEq_one htl
  have hta4 : Nat.Coprime t (4 * a) := coprime_four_mul' hta
  have htQ : Nat.Coprime t Q := by rw [hQdef]; exact coprime_lcm (coprime_lcm htc htL) hta4
  obtain ⟨P, hPsq, hPodd, hPQ, hPcard, hPp, hLodd, hLQ', hLGP, hPinv, hPsquare⟩ :=
    (h78 Q (chiA a Q hQ4 hQ0) (t : ℤ) G hQ0 h4Q (chiA_sq hQ4 hQ0)
      (by rw [Int.gcd_natCast_natCast]; exact htQ) hG0).mp hR
  set L' := PW.carmichaelLambda P / 2 with hL'
  have hL'0 : L' ≠ 0 := by
    intro h; rw [h] at hLodd; exact absurd hLodd (by decide)
  have hPpos : 0 < P := Nat.pos_of_ne_zero hPsq.ne_zero
  have hP1 : 1 < P := by
    by_contra hcon
    have : P = 1 := by omega
    subst this
    simp at hPcard
  have hPnp : ¬ P.Prime := by
    intro hpr
    rw [hpr.primeFactors] at hPcard
    simp at hPcard
  have hPG : Nat.Coprime P G := Nat.coprime_of_dvd (fun k hk hkP hkG =>
    (hPp k (Nat.mem_primeFactors.mpr ⟨hk, hkP, hPpos.ne'⟩)).2.1 hkG)
  have hGP : Nat.Coprime G P := hPG.symm
  have hPt : P ≡ t [MOD Q] := by
    have hu : IsUnit ((t : ℤ) : ZMod Q) := by
      rw [Int.cast_natCast]
      exact (ZMod.isUnit_iff_coprime _ _).mpr htQ
    have h1 : (P : ZMod Q) = (t : ZMod Q) := by
      have := congrArg (fun z => ((t : ℤ) : ZMod Q) * z) hPinv
      rw [← mul_assoc, ZMod.mul_inv_of_unit _ hu, one_mul, mul_one] at this
      simpa using this
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp h1
  haveI : NeZero L' := ⟨hL'0⟩
  obtain ⟨y, hy⟩ := hPsquare
  have hunit : IsUnit (((G * P : ℕ)) : ZMod L') := (ZMod.isUnit_iff_coprime _ _).mpr hLGP.symm
  have hyu : IsUnit y := by
    rw [hy] at hunit
    exact isUnit_of_mul_isUnit_left hunit
  set z : ZMod L' := y⁻¹ with hz
  have hzy : z * y = 1 := ZMod.inv_mul_of_unit y hyu
  have hz2 : z * z * ((G * P : ℕ) : ZMod L') = 1 := by
    rw [hy]
    calc z * z * (y * y) = (z * y) * (z * y) := by ring
      _ = 1 := by rw [hzy]; ring
  set s0 : ℤ := (z.val : ℤ) with hs0
  have hs0cast : ((s0 : ℤ) : ZMod L') = z := by simp [hs0]
  have hs0sq : s0 ^ 2 * ((G * P : ℕ) : ℤ) ≡ 1 [ZMOD L'] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    push_cast
    have hz2' := hz2
    push_cast at hz2'
    rw [hs0cast]
    linear_combination hz2'
  obtain ⟨s, hs2, hsp⟩ := sign_choice L' hLodd s0
  have hsGP : s ^ 2 * ((G * P : ℕ) : ℤ) ≡ 1 [ZMOD L'] := (hs2.mul_right _).trans hs0sq
  set s' : ℕ := (s % (L' : ℤ)).toNat with hs'
  have hs's : (s' : ℤ) ≡ s [ZMOD L'] := by
    have : (s' : ℤ) = s % L' := Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hL'0))
    rw [this]
    exact Int.mod_modEq s L'
  have hQL : Nat.Coprime Q L' := hLQ'.symm
  obtain ⟨a0n, ha0Q, ha0L⟩ := Nat.chineseRemainder hQL (Q - 1) s'
  set q0 := Q * L' with hq0
  have hQ0' : Q ≠ 0 := hQ0.ne'
  have hq0pos : 0 < q0 := Nat.pos_of_ne_zero (Nat.mul_ne_zero hQ0' hL'0)
  have hQq0 : Q ∣ q0 := Dvd.intro _ rfl
  have hLq0 : L' ∣ q0 := Dvd.intro_left _ rfl
  have ha0Qz : (a0n : ℤ) ≡ -1 [ZMOD Q] := by
    have h1 : (a0n : ℤ) ≡ ((Q - 1 : ℕ) : ℤ) [ZMOD Q] := Int.natCast_modEq_iff.mpr ha0Q
    have h2 : ((Q - 1 : ℕ) : ℤ) = (Q : ℤ) - 1 := by
      have : 1 ≤ Q := Nat.one_le_iff_ne_zero.mpr hQ0'
      push_cast [Nat.cast_sub this]; ring
    have h3 : (Q : ℤ) - 1 ≡ -1 [ZMOD Q] := by
      have : (Q : ℤ) ≡ 0 [ZMOD Q] := (Int.modEq_zero_iff_dvd).mpr dvd_rfl
      simpa using this.sub_right 1
    rw [h2] at h1
    exact h1.trans h3
  have ha0Lz : (a0n : ℤ) ≡ s [ZMOD L'] := (Int.natCast_modEq_iff.mpr ha0L).trans hs's
  have hcopQ : Nat.Coprime a0n Q := by
    have h : Nat.gcd a0n Q = Nat.gcd (Q - 1) Q := ha0Q.gcd_eq
    have h1 : Nat.Coprime (Q - 1) Q := by
      obtain ⟨c, hc⟩ : ∃ c, Q = c + 1 := ⟨Q - 1, by omega⟩
      rw [hc]; simp
    unfold Nat.Coprime
    rw [h]; exact h1
  have hL2 : (a0n : ZMod L') ^ 2 * ((G : ZMod L') * (P : ZMod L')) = 1 := by
    have h1 : ((a0n : ℤ) ^ 2 * ((G * P : ℕ) : ℤ)) ≡ 1 [ZMOD L'] := ((ha0Lz.pow 2).mul_right _).trans hsGP
    have h2 := (ZMod.intCast_eq_intCast_iff _ _ _).mpr h1
    push_cast at h2
    exact h2
  have hcopL : Nat.Coprime a0n L' := by
    have : IsUnit (a0n : ZMod L') :=
      isUnit_iff_exists_inv.mpr ⟨(a0n : ZMod L') * ((G : ZMod L') * (P : ZMod L')), by linear_combination hL2⟩
    exact (ZMod.isUnit_iff_coprime _ _).mp this
  have hcop : Nat.Coprime a0n q0 := Nat.Coprime.mul_right hcopQ hcopL
  have hg1 : Int.gcd (a0n : ℤ) (q0 : ℤ) = 1 := by
    rw [Int.gcd_natCast_natCast]; exact hcop
  have hg2 : Int.gcd ((a0n : ℤ) - 1) (q0 : ℤ) = 2 := by
    set x : ℤ := (a0n : ℤ) - 1 with hx
    have hd : Int.gcd x (q0 : ℤ) = Nat.gcd x.natAbs q0 := by
      rw [Int.gcd_eq_natAbs]; simp
    have hsplit : Nat.gcd x.natAbs q0 = Nat.gcd x.natAbs Q * Nat.gcd x.natAbs L' :=
      Nat.Coprime.gcd_mul _ hQL
    have hL1 : Nat.gcd x.natAbs L' = 1 := by
      apply Nat.coprime_of_dvd
      intro p hp hpx hpL
      have hpx' : (p : ℤ) ∣ x := Int.natCast_dvd.mpr hpx
      have h1 : (1 : ℤ) ≡ (a0n : ℤ) [ZMOD p] := (Int.modEq_iff_dvd).mpr hpx'
      have h2 : (a0n : ℤ) ≡ s [ZMOD p] := ha0Lz.of_dvd (by exact_mod_cast hpL)
      exact hsp p hp hpL (h2.symm.trans h1.symm)
    have hQ1 : Nat.gcd x.natAbs Q = 2 := by
      apply Nat.dvd_antisymm
      · have h1 : ((Nat.gcd x.natAbs Q : ℕ) : ℤ) ∣ x := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
        have h2 : ((Nat.gcd x.natAbs Q : ℕ) : ℤ) ∣ (Q : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
        have h3 : x ≡ -2 [ZMOD Q] := by
          have := ha0Qz.sub_right 1
          simpa [hx, show (-1 : ℤ) - 1 = -2 by norm_num] using this
        have h4 : (Q : ℤ) ∣ (-2) - x := (Int.modEq_iff_dvd).mp h3
        have h5 : ((Nat.gcd x.natAbs Q : ℕ) : ℤ) ∣ (-2) := by
          have := dvd_add (h2.trans h4) h1
          simpa using this
        have h6 : ((Nat.gcd x.natAbs Q : ℕ) : ℤ) ∣ 2 := by simpa using h5.neg_right
        exact_mod_cast h6
      · apply Nat.dvd_gcd
        · have h4 : (a0n : ℤ) ≡ -1 [ZMOD 4] := ha0Qz.of_dvd (by exact_mod_cast h4Q)
          have h5 : (a0n : ℤ) % 4 = 3 := by
            have := h4
            unfold Int.ModEq at this
            omega
          have h6 : ((2 : ℕ) : ℤ) ∣ x := by
            rw [hx]; push_cast; omega
          exact Int.natCast_dvd.mp h6
        · exact (by norm_num : 2 ∣ 4).trans h4Q
    rw [hd, hsplit, hL1, hQ1]
  have hcopN2 : ∀ N : ℕ, Nat.Coprime N (2 * (G * P) * q0) → Odd N ∧ Nat.Coprime N (G * P) := by
    intro N hN
    refine ⟨Nat.coprime_two_right.mp (hN.coprime_dvd_right ?_), hN.coprime_dvd_right ?_⟩
    · exact ⟨G * P * q0, by ring⟩
    · exact ⟨2 * q0, by ring⟩
  refine ⟨P, q0, (a0n : ℤ), Nat.totient q0, Nat.mul_pos hG0 hPpos, hGev.mul_right P, hq0pos, ?_, hg1, hg2,
    Nat.totient_pos.mpr hq0pos, ?_⟩
  · exact even_iff_two_dvd.mpr ((by norm_num : 2 ∣ 4).trans (h4Q.trans hQq0))
  intro N hNsq hNcop hω hNp
  have hN0 : 0 < N := Nat.pos_of_ne_zero hNsq.ne_zero
  obtain ⟨hNodd, hNGP⟩ := hcopN2 N hNcop
  have hNa : N ≡ a0n ^ 2 [MOD q0] := by
    have hprod : N = ∏ p ∈ N.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hNsq).symm
    have h1 : N ≡ a0n ^ N.primeFactors.card [MOD q0] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      have h2 : ((N : ℕ) : ZMod q0) = ∏ p ∈ N.primeFactors, (p : ZMod q0) := by
        conv_lhs => rw [hprod]
        rw [Nat.cast_prod]
      rw [h2, Nat.cast_pow]
      have h3 : ∀ p ∈ N.primeFactors, (p : ZMod q0) = (a0n : ZMod q0) := by
        intro p hp
        have := (ZMod.intCast_eq_intCast_iff _ _ _).mpr (hNp p hp).1
        simpa using this
      rw [Finset.prod_congr rfl h3, Finset.prod_const]
    exact h1.trans (pow_modEq_of_modEq_totient hcop hω)
  have hNQ : N ≡ 1 [MOD Q] := by
    have h1 : N ≡ a0n ^ 2 [MOD Q] := hNa.of_dvd hQq0
    have h2 : (a0n : ℤ) ^ 2 ≡ 1 [ZMOD Q] := by
      have := ha0Qz.pow 2
      simpa using this
    have h3 : (N : ℤ) ≡ 1 [ZMOD Q] := by
      have := Int.natCast_modEq_iff.mpr h1
      push_cast at this
      exact this.trans h2
    exact_mod_cast Int.natCast_modEq_iff.mp (by exact_mod_cast h3)
  have hNL : N * (G * P) ≡ 1 [MOD L'] := by
    have h1 : N ≡ a0n ^ 2 [MOD L'] := hNa.of_dvd hLq0
    have h2 : (N : ℤ) * ((G * P : ℕ) : ℤ) ≡ 1 [ZMOD L'] := by
      have := Int.natCast_modEq_iff.mpr h1
      push_cast at this
      have h3 : (N : ℤ) * ((G * P : ℕ) : ℤ) ≡ (a0n : ℤ) ^ 2 * ((G * P : ℕ) : ℤ) [ZMOD L'] := by
        have := this.mul_right (((G * P : ℕ) : ℤ))
        exact this
      exact h3.trans (((ha0Lz.pow 2).mul_right _).trans hsGP)
    exact_mod_cast Int.natCast_modEq_iff.mp (by exact_mod_cast h2)
  have hPN_Q : P * N ≡ t [MOD Q] := by
    calc P * N ≡ t * 1 [MOD Q] := hPt.mul hNQ
      _ = t := mul_one t
  have hn1 : 1 ≤ G * P * N := Nat.mul_pos (Nat.mul_pos hG0 hPpos) hN0
  have hnL' : G * P * N ≡ 1 [MOD L'] := by
    have : G * P * N = N * (G * P) := by ring
    rw [this]; exact hNL
  refine ⟨?_, ?_⟩
  · have h1 : P * N ≡ t [MOD A] := hPN_Q.of_dvd hAQ
    have h2 : P * N ≡ R / G [MOD A] := h1.trans ht
    have h3 := h2.mul_left' G
    rw [hMA, Nat.mul_div_cancel' hGR] at h3
    calc G * P * N = G * (P * N) := by ring
      _ ≡ R [MOD M] := h3
  · have hnL : G * P * N ≡ 1 [MOD L] := by
      calc G * P * N = G * (P * N) := by ring
        _ ≡ G * t [MOD L] := (hPN_Q.of_dvd hLQ).mul_left G
        _ ≡ 1 [MOD L] := htl
    have hcpG' : a ^ (G * P * N - 1) ≡ 1 [MOD cpG] :=
      ell_dvd_iff.mp (hL.trans ((Nat.modEq_iff_dvd' hn1).mp hnL.symm))
    apply pseudo_triple_even ha hG0 hP1 hN0 hPnp hGP hNGP hPsq hNsq hcpG' hcg
    · intro p hp hpa
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hpP := Nat.dvd_of_mem_primeFactors hp
      obtain ⟨hp4, -, hχp⟩ := hPp p hp
      have hpQ : Nat.Coprime p Q := Nat.Coprime.coprime_dvd_left hpP hPQ
      have hJ : jacobiSym (a : ℤ) p = 1 := by
        rw [chiA_apply_nat hQ4 hQ0 hpQ] at hχp
        exact_mod_cast hχp
      have hpow := pow_half_of_jac_one hpp hJ
      have hdv := carLam_dvd hpp hpP hPpos.ne'
      obtain ⟨u, hu⟩ : ∃ u, p - 1 = 2 * u := ⟨(p - 1) / 2, by omega⟩
      have hpu : p / 2 = u := by omega
      have h2cL : 2 ∣ PW.carmichaelLambda P := (Dvd.intro u hu.symm : 2 ∣ p - 1).trans hdv
      have hcL : PW.carmichaelLambda P = 2 * L' := by
        rw [hL']; exact (Nat.mul_div_cancel' h2cL).symm
      have hu1 : u ∣ L' := by
        rw [hu, hcL] at hdv
        exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) hdv
      have hu2 : u ∣ G * P * N - 1 := hu1.trans ((Nat.modEq_iff_dvd' hn1).mp hnL'.symm)
      obtain ⟨k, hk⟩ := hu2
      rw [hk, pow_mul, ← hpu]
      simpa using hpow.pow k
    · intro p hp hpa
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hpN := Nat.dvd_of_mem_primeFactors hp
      obtain ⟨hp1, hp2⟩ := hNp p hp
      have hpodd : Odd p := hNodd.of_dvd_nat hpN
      have hpQ : (p : ℤ) ≡ -1 [ZMOD Q] := (hp1.of_dvd (by exact_mod_cast hQq0)).trans ha0Qz
      have h4a : 4 * a ∣ p + 1 := by
        have h1 : (Q : ℤ) ∣ (p : ℤ) + 1 := by
          have := (Int.modEq_iff_dvd).mp hpQ.symm
          simpa using this
        have h2 : Q ∣ p + 1 := by exact_mod_cast h1
        exact hQ4.trans h2
      have hJ : jacobiSym (a : ℤ) p = 1 := jac_neg_class ha0 hpodd h4a
      have hpow := pow_half_of_jac_one hpp hJ
      obtain ⟨u, hu⟩ : ∃ u, p = 2 * u + 1 := ⟨p / 2, by obtain ⟨c, hc⟩ := hpodd; omega⟩
      have hpu : p / 2 = u := by omega
      have hu2 : u ∣ G * P * N - 1 := by
        have h1 : ((p : ℤ) - 1) / 2 = (u : ℤ) := by
          rw [hu]; push_cast; omega
        rw [h1] at hp2
        have : (u : ℤ) ∣ ((G * P * N - 1 : ℕ) : ℤ) := by
          push_cast [Nat.cast_sub hn1]
          simpa [mul_assoc] using hp2
        exact_mod_cast this
      obtain ⟨k, hk⟩ := hu2
      rw [hk, pow_mul, ← hpu]
      simpa using hpow.pow k

lemma eM_even' {m : ℕ} (hev : Even m) : PW.eM m = 2 := by
  unfold PW.eM
  have : 2 ∣ m := even_iff_two_dvd.mp hev
  exact Nat.gcd_eq_right this

/-- The core of Theorem 1.8 for a class `(M, R, G, t, L)` as in `core_data_even`: more than `x^{1/108-ε}` base-`a`
pseudoprimes `n ≤ x` with `n ≡ R (mod M)`, from Proposition 7.4 for the even modulus `G P` (`h74`) and Lemma 7.8 (`h78`). -/
theorem core_even (h74 : PW.Prop74) (h78 : PW.Lemma78)
    {a M R G t L : ℕ} (ha : 2 ≤ a) (hM : 0 < M) (hG0 : 0 < G) (hGev : Even G) (hGM : G ∣ M) (hGR : G ∣ R)
    (ht : t ≡ R / G [MOD M / G]) (htc : Nat.Coprime t (M / G)) (hL0 : L ≠ 0)
    (hL : ell a (coprimePart a G) ∣ L) (htl : G * t ≡ 1 [MOD L]) (hta : Nat.Coprime t (2 * a))
    (hcg : G / coprimePart a G ∣ a) {Q : ℕ} (hQdef : Q = Nat.lcm (Nat.lcm (M / G) L) (4 * a))
    (hQ4 : 4 * a ∣ Q) (hQ0 : 0 < Q) (hR : PW.RStarChi Q (chiA a Q hQ4 hQ0) (t : ℤ))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      x ^ ((1 : ℝ) / 108 - ε) <
        ({n : ℕ | (n : ℝ) ≤ x ∧ n ≡ R [MOD M] ∧ IsPseudoprime a n}.ncard : ℝ) := by
  obtain ⟨P, q0, a0, ℓ0, hm0, hmev, hq0, hq0e, hg1, hg2, hℓ0, hmain⟩ :=
    core_data_even h78 ha hM hG0 hGev hGM hGR ht htc hL0 hL htl hta hcg hQdef hQ4 hQ0 hR
  set m : ℕ := G * P with hm
  have hm1 : 0 < m := hm0
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm1
  set ε₀ : ℝ := min ε (1 / 216) with hε₀
  have hε₀pos : 0 < ε₀ := lt_min hε (by norm_num)
  have hε₀le : ε₀ ≤ ε := min_le_left _ _
  have hε₀le' : ε₀ ≤ 1 / 216 := min_le_right _ _
  obtain ⟨X₁, hX₁⟩ := h74 m q0 a0 ℓ0 hm1 hq0 hq0e hg1 hg2 hℓ0 (ε₀ / 2) (by positivity)
  have hc' : 0 < (1 : ℝ) / 108 - ε₀ / 2 := by linarith
  obtain ⟨X₂, hX₂⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop (half_pos hε₀pos)).eventually_ge_atTop
      ((m : ℝ) ^ ((1 : ℝ) / 108 - ε₀ / 2)))
  refine ⟨max (max ((m : ℝ) * X₁) X₂) 1, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  have hx2 : X₂ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx3 : (m : ℝ) * X₁ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx0 : 0 < x := by linarith
  have hxX₁ : X₁ ≤ x / m := by
    rw [le_div_iff₀ hmR]; linarith
  have hS := hX₁ (x / m) hxX₁
  have hkey : x ^ ((1 : ℝ) / 108 - ε₀) * (m : ℝ) ^ ((1 : ℝ) / 108 - ε₀ / 2) ≤
      x ^ ((1 : ℝ) / 108 - ε₀ / 2) := by
    have : x ^ ((1 : ℝ) / 108 - ε₀ / 2) =
        x ^ ((1 : ℝ) / 108 - ε₀) * x ^ (ε₀ / 2) := by
      rw [← Real.rpow_add hx0]; congr 1; ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (hX₂ x hx2) (Real.rpow_nonneg hx0.le _)
  have hpowS : x ^ ((1 : ℝ) / 108 - ε) ≤ (x / m) ^ ((1 : ℝ) / 108 - ε₀ / 2) := by
    calc x ^ ((1 : ℝ) / 108 - ε) ≤ x ^ ((1 : ℝ) / 108 - ε₀) :=
          Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      _ ≤ x ^ ((1 : ℝ) / 108 - ε₀ / 2) / (m : ℝ) ^ ((1 : ℝ) / 108 - ε₀ / 2) := by
          rw [le_div_iff₀ (Real.rpow_pos_of_pos hmR _)]; exact hkey
      _ = (x / m) ^ ((1 : ℝ) / 108 - ε₀ / 2) := by
          rw [Real.div_rpow hx0.le hmR.le]
  refine lt_of_le_of_lt hpowS (lt_of_lt_of_le hS ?_)
  set T : Set ℕ := {n : ℕ | (n : ℝ) ≤ x ∧ n ≡ R [MOD M] ∧ IsPseudoprime a n} with hT
  have hfin : T.Finite :=
    (Set.finite_Iic ⌊x⌋₊).subset (fun n hn => Nat.le_floor hn.1)
  have := Set.ncard_le_ncard_of_injOn (fun N : ℕ => m * N) (t := T)
    (s := PW.Seeds74 m q0 a0 ℓ0 (x / m)) ?_ ?_ hfin
  · exact_mod_cast this
  · rintro N ⟨hNsq, hNx, hNc, hNω, hNp⟩
    have hNp' : ∀ p ∈ N.primeFactors, (p : ℤ) ≡ a0 [ZMOD q0] ∧ ((p : ℤ) - 1) / 2 ∣ (m : ℤ) * N - 1 := by
      intro p hp
      obtain ⟨h1, h2⟩ := hNp p hp
      refine ⟨h1, ?_⟩
      rw [eM_even' hmev] at h2
      simpa using h2
    obtain ⟨h1, h2⟩ := hmain N hNsq hNc hNω hNp'
    refine ⟨?_, h1, h2⟩
    have : (m : ℝ) * N ≤ x := by
      have := (le_div_iff₀ hmR).mp hNx
      linarith
    push_cast
    exact this
  · intro N₁ _ N₂ _ h
    exact Nat.eq_of_mul_eq_mul_left hm1 h

end PW2a

/- ===== part P4a_defs ===== -/

namespace PW2a

/-! ### The covered bases for the even classes (the review of the notes on existence, item 4), and Theorem 1.8 -/

/-- the review of the notes on existence, item 4: `R1Good a := ∃ b e, 2 ≤ b ∧ 0 < e ∧ b ^ e = a ∧ (b % 12 ∉ {0,3,8,11} ∨ (Even e ∧ b % 12 ∉ {0,1,4,9}))`
(the sets written as conjunctions of `≠`). -/
def R1Good (a : ℕ) : Prop :=
  ∃ b e : ℕ, 2 ≤ b ∧ 0 < e ∧ b ^ e = a ∧
    ((b % 12 ≠ 0 ∧ b % 12 ≠ 3 ∧ b % 12 ≠ 8 ∧ b % 12 ≠ 11) ∨
      (Even e ∧ b % 12 ≠ 0 ∧ b % 12 ≠ 1 ∧ b % 12 ≠ 4 ∧ b % 12 ≠ 9))

/-- the review of the notes on existence, item 4: `EvenCovered a := (∃ c, a = 3 c²) ∨ (R1Good a ∧ ¬ (∃ c, a = 5 c²) ∧ ¬ (∃ c, a = 15 c²))`. -/
def EvenCovered (a : ℕ) : Prop :=
  (∃ c : ℕ, a = 3 * c ^ 2) ∨ (R1Good a ∧ ¬ (∃ c : ℕ, a = 5 * c ^ 2) ∧ ¬ (∃ c : ℕ, a = 15 * c ^ 2))

/-- The condition (iii★) (copy of `PW.CondIIIstar`, with the definitions of this namespace). -/
def CondIIIstar' (a r m : ℕ) : Prop :=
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

theorem condIIIstar'_iff {a r m : ℕ} : PW.CondIIIstar a r m ↔ CondIIIstar' a r m := Iff.rfl

/-- Theorem 1.8 of the paper (`thm:even`) for the bases in `EvenCovered`. -/
def Theorem18Covered : Prop :=
  ∀ a r m : ℕ, 2 ≤ a → 0 < m → EvenCovered a → Even (Nat.gcd r m) → CondH a r m → CondIIIstar' a r m →
    ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      x ^ ((1 : ℝ) / 108 - ε) <
        ({n : ℕ | (n : ℝ) ≤ x ∧ n ≡ r [MOD m] ∧ IsPseudoprime a n}.ncard : ℝ)

/-! ### Small facts on `AStruct`, the class (R1) and Lemma 7.7 on natural numbers -/

lemma astruct_of_not {a : ℕ} (ha : 0 < a) (h5 : ¬ ∃ c : ℕ, a = 5 * c ^ 2)
    (h15 : ¬ ∃ c : ℕ, a = 15 * c ^ 2) : AStruct a := by
  obtain ⟨s, b, hsb, hsq⟩ := Nat.sq_mul_squarefree a
  have hb0 : b ≠ 0 := by rintro rfl; simp at hsb; omega
  have hs0 : s ≠ 0 := hsq.ne_zero
  by_cases hex : ∃ p : ℕ, p.Prime ∧ p ∣ s ∧ p ≠ 3 ∧ p ≠ 5
  · obtain ⟨p, hp, hps, hp3, hp5⟩ := hex
    right; right
    refine ⟨p, hp, hp3, hp5, ?_⟩
    have h1 : s.factorization p = 1 := fact_one_of_sqf hsq hp hps
    have : a.factorization p = 2 * b.factorization p + 1 := by
      rw [← hsb, Nat.factorization_mul (pow_ne_zero 2 hb0) hs0, Finsupp.add_apply, Nat.factorization_pow,
        Finsupp.smul_apply, h1]
      simp
    exact ⟨b.factorization p, by omega⟩
  · push Not at hex
    have hsub : s.primeFactors ⊆ ({3, 5} : Finset ℕ) := by
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hps := Nat.dvd_of_mem_primeFactors hp
      by_cases h3 : p = 3
      · simp [h3]
      · have := hex p hpp hps h3
        simp [this]
    have hs15 : s ∣ 15 := by
      have h1 : ∏ p ∈ s.primeFactors, p ∣ ∏ p ∈ ({3, 5} : Finset ℕ), p :=
        Finset.prod_dvd_prod_of_subset _ _ _ hsub
      rw [Nat.prod_primeFactors_of_squarefree hsq] at h1
      simpa using h1
    have hmem : s ∈ Nat.divisors 15 := Nat.mem_divisors.mpr ⟨hs15, by norm_num⟩
    have hd : Nat.divisors 15 = {1, 3, 5, 15} := by decide
    rw [hd] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h
    · left; exact ⟨b, by rw [← hsb, h]; ring⟩
    · right; left; exact ⟨b, by rw [← hsb, h]; ring⟩
    · exact absurd ⟨b, by rw [← hsb, h]; ring⟩ h5
    · exact absurd ⟨b, by rw [← hsb, h]; ring⟩ h15

lemma astruct_of_evenCovered {a : ℕ} (ha : 0 < a) (h : EvenCovered a) : AStruct a := by
  rcases h with ⟨c, hc⟩ | ⟨-, h5, h15⟩
  · right; left; exact ⟨c, hc⟩
  · exact astruct_of_not ha h5 h15

/-- Lemma 7.7, for a natural representative `t` of the class. -/
lemma lemma77_nat (h94 : Res94) {a q t : ℕ} (hq : 4 * a ∣ q) (hq0 : 0 < q) (hA : AStruct a)
    (htq : Nat.Coprime t q) (hJ : jacobiSym (a : ℤ) t = 1)
    (hR1 : 3 ∣ q → (t % 3 = 1 ↔ t % 4 = 1)) :
    PW.RStarChi q (chiA a q hq hq0) (t : ℤ) := by
  refine lemma77 h94 hq hq0 hA (by rw [Int.gcd_natCast_natCast]; exact htq) ?_ ?_
  · rw [Int.cast_natCast, chiA_apply_nat hq hq0 htq, hJ]; simp
  · intro h3
    have := hR1 h3
    constructor
    · intro h
      unfold Int.ModEq at h ⊢
      have : t % 3 = 1 := by omega
      have h4 := this
      omega
    · intro h
      unfold Int.ModEq at h ⊢
      have : t % 4 = 1 := by omega
      omega

/-- For `a = 3 c²`, the class of `β` with `J(a | β) = 1` satisfies (R1). -/
lemma r1_of_three {a c β : ℕ} (hc : a = 3 * c ^ 2) (hβ : Nat.Coprime β (2 * a))
    (hJ : jacobiSym (a : ℤ) β = 1) : β % 3 = 1 ↔ β % 4 = 1 := by
  have hβ2 : Nat.Coprime β 2 := Nat.Coprime.coprime_dvd_right (Dvd.intro _ rfl) hβ
  have hβa : Nat.Coprime β a := Nat.Coprime.coprime_dvd_right (Dvd.intro_left _ rfl) hβ
  have hβodd : Odd β := Nat.coprime_two_right.mp hβ2
  have hβ3 : Nat.Coprime β 3 :=
    Nat.Coprime.coprime_dvd_right (show 3 ∣ a from ⟨c ^ 2, hc⟩) hβa
  have hβc : Nat.Coprime c β :=
    (Nat.Coprime.coprime_dvd_right (show c ∣ a from ⟨3 * c, by rw [hc]; ring⟩) hβa).symm
  have hg : Int.gcd (c : ℤ) (β : ℤ) = 1 := by rw [Int.gcd_natCast_natCast]; exact hβc
  have ha : (a : ℤ) = 3 * (c : ℤ) ^ 2 := by rw [hc]; push_cast; ring
  rw [ha, jacobiSym.mul_left, jacobiSym.sq_one' hg, mul_one] at hJ
  have hm3 : β % 3 = 1 ∨ β % 3 = 2 := by
    have : β % 3 ≠ 0 := by
      intro h
      have h3 : 3 ∣ β := Nat.dvd_of_mod_eq_zero h
      have := Nat.dvd_gcd h3 (dvd_refl 3)
      rw [hβ3.gcd_eq_one] at this
      omega
    omega
  have hm4 : β % 4 = 1 ∨ β % 4 = 3 := by
    rw [Nat.odd_iff] at hβodd; omega
  have hrec := jacobiSym.quadratic_reciprocity_if (a := 3) (b := β) (by norm_num) (by rw [Nat.odd_iff] at hβodd; exact hβodd)
  have e3 : ((3 : ℕ) : ℤ) = 3 := by norm_num
  rw [e3] at hrec
  have hJβ3 : jacobiSym (β : ℤ) 3 = if β % 3 = 1 then 1 else -1 := by
    rw [show (3 : ℕ) = 3 from rfl, jacobiSym.mod_left]
    rcases hm3 with h | h
    · rw [show (β : ℤ) % ((3 : ℕ) : ℤ) = 1 by omega]; simp [h]
    · rw [show (β : ℤ) % ((3 : ℕ) : ℤ) = 2 by omega, jac_two_three_neg]; simp [h]
  rw [hJβ3] at hrec
  rcases hm4 with h4 | h4 <;> rcases hm3 with h3 | h3
  · simp [h4, h3]
  · exfalso
    rw [← hrec] at hJ
    simp [h4, h3] at hJ
  · exfalso
    rw [← hrec] at hJ
    simp [h4, h3] at hJ
  · simp [h4, h3]

end PW2a

/- ===== part P4b_reduc ===== -/

namespace PW2a

/-- What `core_even` needs (`PW2a.core_even`): a modulus `M` multiple of `m`, a class `R ≡ r (mod m)`, an even divisor `G` of `M`
and `R`, a representative `t` of the class of `R / G` modulo `M / G` with `G t ≡ 1 (mod L)` for a multiple `L` of `ℓ_a(G_a)`,
`t` prime to `2a`, and (R★) for `t` modulo `Q = lcm(M/G, L, 4a)` with `χ_a` (Lemma 7.7). -/
def ReducEven (a r m : ℕ) : Prop :=
  ∃ M R G t L Q : ℕ, 0 < M ∧ m ∣ M ∧ R ≡ r [MOD m] ∧ 0 < G ∧ Even G ∧ G ∣ M ∧ G ∣ R ∧
    t ≡ R / G [MOD M / G] ∧ Nat.Coprime t (M / G) ∧ L ≠ 0 ∧ ell a (coprimePart a G) ∣ L ∧
    G * t ≡ 1 [MOD L] ∧ Nat.Coprime t (2 * a) ∧ G / coprimePart a G ∣ a ∧
    Q = Nat.lcm (Nat.lcm (M / G) L) (4 * a) ∧
    ∃ (hQ4 : 4 * a ∣ Q) (hQ0 : 0 < Q), PW.RStarChi Q (chiA a Q hQ4 hQ0) (t : ℤ)

/-- The packaging of `ReducEven`: the modulus `M = m D`, the divisor `G = g D` (`D ≥ 1`), `R = g D t`. -/
lemma reduc_pack {a r m g D t L Q : ℕ} (ha : 2 ≤ a) (hm : 0 < m) (hgdef : Nat.gcd r m = g) (hD : 0 < D)
    (hgev : Even g) (htA : D * t ≡ r / g [MOD m / g]) (htc : Nat.Coprime t (m / g)) (hL0 : L ≠ 0)
    (hL : ell a (coprimePart a (g * D)) ∣ L) (htl : g * D * t ≡ 1 [MOD L]) (hta : Nat.Coprime t (2 * a))
    (hcg : (g * D) / coprimePart a (g * D) ∣ a)
    (hQdef : Q = Nat.lcm (Nat.lcm (m / g) L) (4 * a)) (hQ4 : 4 * a ∣ Q) (hQ0 : 0 < Q)
    (hR : PW.RStarChi Q (chiA a Q hQ4 hQ0) (t : ℤ)) : ReducEven a r m := by
  have hg0 : 0 < g := hgdef ▸ Nat.gcd_pos_of_pos_right r hm
  have hgm : g ∣ m := hgdef ▸ Nat.gcd_dvd_right r m
  have hgr : g ∣ r := hgdef ▸ Nat.gcd_dvd_left r m
  have hMG : m * D / (g * D) = m / g := Nat.mul_div_mul_right m g hD
  have hRG : g * D * t / (g * D) = t := Nat.mul_div_cancel_left t (Nat.mul_pos hg0 hD)
  refine ⟨m * D, g * D * t, g * D, t, L, Q, Nat.mul_pos hm hD, dvd_mul_right _ _, ?_, Nat.mul_pos hg0 hD,
    hgev.mul_right D, mul_dvd_mul_right hgm D, dvd_mul_right _ _, ?_, ?_, hL0, hL, htl, hta, hcg, ?_,
    hQ4, hQ0, hR⟩
  · have h3 := htA.mul_left' g
    rw [Nat.mul_div_cancel' hgm, Nat.mul_div_cancel' hgr] at h3
    calc g * D * t = g * (D * t) := by ring
      _ ≡ r [MOD m] := h3
  · rw [hMG, hRG]
  · rw [hMG]; exact htc
  · rw [hMG]; exact hQdef

lemma nat_modEq_mul_left_eq {a b c : ℕ} : a * b * c = a * (b * c) := by ring

lemma r1_flip_dec5 : ∀ x : Fin 12, ∀ y : Fin 12, (5 * x.val) % 12 = y.val → y.val % 3 ≠ 0 → y.val % 2 = 1 →
    ¬ (y.val % 3 = 1 ↔ y.val % 4 = 1) → (x.val % 3 = 1 ↔ x.val % 4 = 1) := by decide

lemma r1_flip_dec7 : ∀ x : Fin 12, ∀ y : Fin 12, (7 * x.val) % 12 = y.val → y.val % 3 ≠ 0 → y.val % 2 = 1 →
    ¬ (y.val % 3 = 1 ↔ y.val % 4 = 1) → (x.val % 3 = 1 ↔ x.val % 4 = 1) := by decide

lemma r1_flip {p t β : ℕ} (hp : p % 12 = 5 ∨ p % 12 = 7) (h : p * t ≡ β [MOD 12])
    (hβ3 : β % 3 ≠ 0) (hβ2 : β % 2 = 1) (hn : ¬ (β % 3 = 1 ↔ β % 4 = 1)) : t % 3 = 1 ↔ t % 4 = 1 := by
  have h12 : (p * t) % 12 = β % 12 := h
  rw [Nat.mul_mod] at h12
  have ex : (t % 12) % 3 = t % 3 := by omega
  have ex4 : (t % 12) % 4 = t % 4 := by omega
  have ey : (β % 12) % 3 = β % 3 := by omega
  have ey4 : (β % 12) % 4 = β % 4 := by omega
  have ey2 : (β % 12) % 2 = β % 2 := by omega
  have key : ∀ (x y : Fin 12), x.val = t % 12 → y.val = β % 12 →
      (p % 12 * (t % 12)) % 12 = β % 12 → (t % 3 = 1 ↔ t % 4 = 1) := by
    intro x y hx hy h12'
    rw [← ex, ← ex4, ← hx]
    rw [← ey, ← ey4, ← hy] at hn
    rw [← ey] at hβ3
    rw [← ey2] at hβ2
    rw [← hy] at hβ3 hβ2
    rcases hp with h5 | h5
    · rw [h5, ← hx, ← hy] at h12'
      exact r1_flip_dec5 x y h12' (by simpa using hβ3) (by simpa using hβ2) hn
    · rw [h5, ← hx, ← hy] at h12'
      exact r1_flip_dec7 x y h12' (by simpa using hβ3) (by simpa using hβ2) hn
  exact key ⟨t % 12, Nat.mod_lt _ (by norm_num)⟩ ⟨β % 12, Nat.mod_lt _ (by norm_num)⟩ rfl rfl h12

set_option maxHeartbeats 1000000 in
/-- Step 0 and Step 1 of the paper, Theorem 9.1 (with Lemma 7.9' in place of Lemma 7.9, for `R1Good` bases) and Lemma 7.7: the reduction of a
class `r mod m` with `g` even that satisfies (i) and (iii★) to the hypotheses of the core theorem. -/
theorem reduc_even (h94 : Res94) {a r m : ℕ} (ha : 2 ≤ a) (hm : 0 < m) (hcov : EvenCovered a)
    (hev : Even (Nat.gcd r m)) (hIII : CondIIIstar' a r m) : ReducEven a r m := by
  have ha0 : 0 < a := by omega
  have hAS : AStruct a := astruct_of_evenCovered ha0 hcov
  obtain ⟨u, hu0, hu2a, huc, hG1, hℓodd, hGℓ, β, hβ0, hβ2a, hβu, hβℓ, hJβ⟩ := hIII hev
  have hg0 : 0 < Nat.gcd r m := Nat.gcd_pos_of_pos_right r hm
  have hgm := Nat.gcd_dvd_right r m
  have hgr := Nat.gcd_dvd_left r m
  have hrA : Nat.Coprime (r / Nat.gcd r m) (m / Nat.gcd r m) := Nat.coprime_div_gcd_div_gcd hg0
  generalize hgdef : Nat.gcd r m = g at *
  have hG0pos : 0 < g * u := Nat.mul_pos hg0 hu0
  have hcpne : coprimePart a (g * u) ≠ 0 := (cp_pos hG0pos.ne').ne'
  have hcpc : Nat.Coprime a (coprimePart a (g * u)) := (cp_dvd_self hG0pos.ne').2.symm
  have hℓ0 : ell a (coprimePart a (g * u)) ≠ 0 := ell_ne_zero hcpne hcpc
  obtain ⟨hβℓc, hGℓc⟩ := coprime_of_mul_modEq_one hβℓ
  have hcg0 : (g * u) / coprimePart a (g * u) ∣ a := (condG_iff hG0pos.ne' ha0.ne').mpr hG1
  have hAm : g * (m / g) = m := Nat.mul_div_cancel' hgm
  have hA0 : m / g ≠ 0 := by intro h; rw [h] at hAm; omega
  have hβA : Nat.Coprime β (m / g) := by
    have : Nat.Coprime (β * u) (m / g) := by
      unfold Nat.Coprime; rw [hβu.gcd_eq]; exact hrA
    exact (Nat.coprime_mul_iff_left.mp this).1
  generalize hℓdef : ell a (coprimePart a (g * u)) = ℓ0 at *
  set A := m / g with hA
  set q0 := Nat.lcm (Nat.lcm A ℓ0) (4 * a) with hq0
  have hq0pos : 0 < q0 := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (Nat.lcm_ne_zero hA0 hℓ0) (by omega))
  have h4aq0 : 4 * a ∣ q0 := Nat.dvd_lcm_right _ _
  have hAq0 : A ∣ q0 := (Nat.dvd_lcm_left A ℓ0).trans (Nat.dvd_lcm_left _ _)
  have hℓq0 : ℓ0 ∣ q0 := (Nat.dvd_lcm_right A ℓ0).trans (Nat.dvd_lcm_left _ _)
  have hβ4a : Nat.Coprime β (4 * a) := coprime_four_mul' hβ2a
  have hβq0 : Nat.Coprime β q0 := coprime_lcm (coprime_lcm hβA hβℓc) hβ4a
  by_cases hR1 : 3 ∣ q0 → (β % 3 = 1 ↔ β % 4 = 1)
  · -- (R1) holds: no auxiliary prime
    refine reduc_pack ha hm hgdef hu0 hev (by simpa [mul_comm] using hβu) hβA hℓ0 (by rw [hℓdef]) ?_ hβ2a
      hcg0 rfl h4aq0 hq0pos ?_
    · calc g * u * β = β * (g * u) := by ring
        _ ≡ 1 [MOD ℓ0] := hβℓ
    · exact lemma77_nat h94 h4aq0 hq0pos hAS hβq0 hJβ hR1
  · -- (R1) fails: one auxiliary prime `p₀ ≡ 5` or `7 (mod 12)` of odd order (Lemma 7.9')
    obtain ⟨h3q0, hnR1⟩ := _root_.not_imp.mp hR1
    rcases hcov with ⟨c, hc⟩ | ⟨hRg, h5, h15⟩
    · exact absurd (fun _ => r1_of_three hc hβ2a hJβ) hR1
    obtain ⟨b, e, hb, he, hbe, hcase⟩ := hRg
    have hb12 : b % 12 ≠ 0 := by
      rcases hcase with ⟨h0, -⟩ | ⟨-, h0, -⟩ <;> exact h0
    obtain ⟨k, p0, hk, hp0, hkN, hk5, hp0_12, hp0k, hp0a, -, hordk⟩ :=
      lemma79Prime b e a (q0 + g * u + a + 12) hb he hbe.symm hb12
    have hkord : orderOf (a : ZMod p0) = k := hordk hcase
    have hk_q0 : q0 < k := by omega
    have hk_G : g * u < k := by omega
    have hp0k' : k < p0 := lt_of_mod_eq_one hp0.two_le hp0k
    have hkodd : Odd k := hk.odd_of_ne_two (by omega)
    have hp0odd : Odd p0 := Nat.odd_iff.mpr (by omega)
    have hpa : ¬ p0 ∣ a := fun h => hp0a (dvd_mul_of_dvd_right h 6)
    have hp0q0 : Nat.Coprime p0 q0 := (coprime_of_le hp0 hq0pos (by omega)).symm
    have hqk : Nat.Coprime q0 k := coprime_of_le hk hq0pos hk_q0
    have hp0k_c : Nat.Coprime p0 k := by
      unfold Nat.Coprime
      rw [Nat.gcd_comm, Nat.gcd_rec, hp0k]
      simp
    have hG0k : Nat.Coprime (g * u) k := coprime_of_le hk hG0pos hk_G
    have hG1k : Nat.Coprime (g * u * p0) k := Nat.Coprime.mul_left hG0k hp0k_c
    have hℓ0k : Nat.Coprime ℓ0 k :=
      coprime_of_le hk (Nat.pos_of_ne_zero hℓ0) (lt_of_le_of_lt (Nat.le_of_dvd hq0pos hℓq0) hk_q0)
    have hG0p0 : Nat.Coprime (coprimePart a (g * u)) p0 := by
      have hle : coprimePart a (g * u) ≤ g * u := Nat.le_of_dvd hG0pos (cp_dvd_self hG0pos.ne').1
      exact (coprime_of_le hp0 (cp_pos hG0pos.ne') (by omega)).symm.symm
    obtain ⟨Einv, hEinv⟩ := exists_inv hp0q0
    obtain ⟨y, hy⟩ := exists_inv hG1k
    obtain ⟨t1, ht1q, ht1k⟩ := Nat.chineseRemainder hqk (β * Einv) y
    have hp0t : p0 * t1 ≡ β [MOD q0] := by
      calc p0 * t1 ≡ p0 * (β * Einv) [MOD q0] := ht1q.mul_left p0
        _ = β * (p0 * Einv) := by ring
        _ ≡ β * 1 [MOD q0] := hEinv.mul_left β
        _ = β := mul_one β
    have htk : g * u * p0 * t1 ≡ 1 [MOD k] := (ht1k.mul_left _).trans hy
    -- the class of `t1`
    have hp0tA : p0 * t1 ≡ β [MOD A] := hp0t.of_dvd hAq0
    have hp0tℓ : p0 * t1 ≡ β [MOD ℓ0] := hp0t.of_dvd hℓq0
    have hp0t4a : p0 * t1 ≡ β [MOD 4 * a] := hp0t.of_dvd h4aq0
    have hp0t12 : p0 * t1 ≡ β [MOD 12] := by
      have h4q : 4 ∣ q0 := (show 4 ∣ 4 * a from ⟨a, rfl⟩).trans h4aq0
      have h12 : 12 ∣ q0 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 3 4) h3q0 h4q
      exact hp0t.of_dvd h12
    have hp0t_cop : Nat.Coprime (p0 * t1) (4 * a) := by
      unfold Nat.Coprime; rw [hp0t4a.gcd_eq]; exact hβ4a
    have ht14a : Nat.Coprime t1 (4 * a) := (Nat.coprime_mul_iff_left.mp hp0t_cop).2
    have ht12a : Nat.Coprime t1 (2 * a) :=
      Nat.Coprime.coprime_dvd_right (show 2 * a ∣ 4 * a from ⟨2, by ring⟩) ht14a
    have ht1odd : Odd t1 := Nat.coprime_two_right.mp
      (Nat.Coprime.coprime_dvd_right (Dvd.intro _ rfl) ht12a)
    have ht1A : Nat.Coprime t1 A := by
      have : Nat.Coprime (p0 * t1) A := by
        unfold Nat.Coprime; rw [hp0tA.gcd_eq]; exact hβA
      exact (Nat.coprime_mul_iff_left.mp this).2
    -- the Jacobi symbol
    have hJp0 : jacobiSym (a : ℤ) p0 = 1 := by
      apply PW.jac_prime_of_odd_order hp0 hpa
      show Odd (orderOf (a : ZMod p0))
      rw [hkord]; exact hkodd
    have hJ1 : jacobiSym (a : ℤ) t1 = 1 := by
      have h1 : jacobiSym (a : ℤ) (p0 * t1) = jacobiSym (a : ℤ) β := jac_congr (hp0odd.mul ht1odd)
        (Nat.coprime_two_right.mp (Nat.Coprime.coprime_dvd_right (Dvd.intro _ rfl) hβ2a)) hp0t4a
      rw [jacobiSym.mul_right' _ hp0.ne_zero (by rintro rfl; simp at ht1odd), hJp0, one_mul, hJβ] at h1
      exact h1
    -- (R1) for `t1`
    have hR1' : t1 % 3 = 1 ↔ t1 % 4 = 1 := by
      have hβ3ne : β % 3 ≠ 0 := by
        intro h
        have h3 : 3 ∣ Nat.gcd β q0 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h) h3q0
        rw [hβq0.gcd_eq_one] at h3
        omega
      have hβ2ne : β % 2 = 1 := Nat.odd_iff.mp
        (Nat.coprime_two_right.mp (Nat.Coprime.coprime_dvd_right (Dvd.intro _ rfl) hβ2a))
      exact r1_flip hp0_12 hp0t12 hβ3ne hβ2ne hnR1
    -- the new data
    set L1 := ℓ0 * k with hL1
    have hL10 : L1 ≠ 0 := Nat.mul_ne_zero hℓ0 hk.ne_zero
    have hcpG1 : coprimePart a (g * (u * p0)) = coprimePart a (g * u) * p0 := by
      rw [← mul_assoc, cp_mul hG0pos.ne' hp0.ne_zero, cp_of_coprime hp0.ne_zero
        ((Nat.Prime.coprime_iff_not_dvd hp0).mpr hpa)]
    have hL1dvd : ell a (coprimePart a (g * (u * p0))) ∣ L1 := by
      rw [hcpG1]
      apply ell_dvd_iff.mpr
      apply (Nat.modEq_and_modEq_iff_modEq_mul hG0p0).mp
      refine ⟨ell_dvd_iff.mp ?_, ?_⟩
      · rw [hℓdef]; exact dvd_mul_right _ _
      · haveI : Fact p0.Prime := ⟨hp0⟩
        have h1 : orderOf (a : ZMod p0) ∣ L1 := by rw [hkord]; exact dvd_mul_left _ _
        have h2 : (a : ZMod p0) ^ L1 = 1 := orderOf_dvd_iff_pow_eq_one.mp h1
        have : ((a ^ L1 : ℕ) : ZMod p0) = ((1 : ℕ) : ZMod p0) := by simpa using h2
        exact (ZMod.natCast_eq_natCast_iff _ _ _).mp this
    have hcg1 : (g * (u * p0)) / coprimePart a (g * (u * p0)) ∣ a := by
      rw [hcpG1, ← mul_assoc, Nat.mul_div_mul_right _ _ hp0.pos]
      exact hcg0
    have hG1t : g * (u * p0) * t1 ≡ 1 [MOD L1] := by
      have e : g * (u * p0) * t1 = g * u * (p0 * t1) := by ring
      rw [e]
      apply (Nat.modEq_and_modEq_iff_modEq_mul hℓ0k).mp
      refine ⟨?_, ?_⟩
      · calc g * u * (p0 * t1) ≡ g * u * β [MOD ℓ0] := hp0tℓ.mul_left _
          _ = β * (g * u) := by ring
          _ ≡ 1 [MOD ℓ0] := hβℓ
      · have e2 : g * u * (p0 * t1) = g * u * p0 * t1 := by ring
        rw [e2]; exact htk
    have ht1L1 : Nat.Coprime t1 L1 := (coprime_of_mul_modEq_one hG1t).2
    have hQ1def : Nat.lcm (Nat.lcm A L1) (4 * a) = Nat.lcm (Nat.lcm A L1) (4 * a) := rfl
    have hQ1_4 : 4 * a ∣ Nat.lcm (Nat.lcm A L1) (4 * a) := Nat.dvd_lcm_right _ _
    have hQ1_0 : 0 < Nat.lcm (Nat.lcm A L1) (4 * a) :=
      Nat.pos_of_ne_zero (Nat.lcm_ne_zero (Nat.lcm_ne_zero hA0 hL10) (by omega))
    have ht1Q : Nat.Coprime t1 (Nat.lcm (Nat.lcm A L1) (4 * a)) := coprime_lcm (coprime_lcm ht1A ht1L1) ht14a
    have hR : PW.RStarChi (Nat.lcm (Nat.lcm A L1) (4 * a)) (chiA a _ hQ1_4 hQ1_0) (t1 : ℤ) :=
      lemma77_nat h94 hQ1_4 hQ1_0 hAS ht1Q hJ1 (fun _ => hR1')
    refine reduc_pack ha hm hgdef (Nat.mul_pos hu0 hp0.pos) hev ?_ ht1A hL10 hL1dvd hG1t ht12a hcg1 rfl hQ1_4 hQ1_0 hR
    -- `u p₀ t₁ ≡ r / g (mod m / g)`
    have e : u * p0 * t1 = u * (p0 * t1) := by ring
    rw [e]
    calc u * (p0 * t1) ≡ u * β [MOD A] := hp0tA.mul_left u
      _ = β * u := by ring
      _ ≡ r / g [MOD A] := hβu

end PW2a

/- ===== part P5a_thm18 ===== -/

namespace PW2a

/-! ### Theorem 1.8 of the paper for the covered bases -/

/-- A set with more than `x^{1/108-ε}` elements up to `x` for every `ε > 0` and all large `x` is nonempty and infinite. -/
lemma infinite_of_count {P : ℕ → Prop}
    (h : ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      x ^ ((1 : ℝ) / 108 - ε) < ({n : ℕ | (n : ℝ) ≤ x ∧ P n}.ncard : ℝ)) : {n : ℕ | P n}.Infinite := by
  by_contra hinf
  have hfin : {n : ℕ | P n}.Finite := Set.not_infinite.mp hinf
  set S : Set ℕ := {n : ℕ | P n} with hS
  obtain ⟨x₀, hx₀⟩ := h (1 / 216) (by norm_num)
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 216)).eventually_ge_atTop ((S.ncard : ℝ) + 1))
  set x : ℝ := max x₀ X with hx
  have h1 := hx₀ x (le_max_left _ _)
  have h2 : (S.ncard : ℝ) + 1 ≤ x ^ ((1 : ℝ) / 216) := hX x (le_max_right _ _)
  have h3 : (1 : ℝ) / 108 - 1 / 216 = 1 / 216 := by norm_num
  rw [h3] at h1
  have hsub : {n : ℕ | (n : ℝ) ≤ x ∧ P n} ⊆ S := fun n hn => hn.2
  have h4 : ({n : ℕ | (n : ℝ) ≤ x ∧ P n}.ncard : ℝ) ≤ S.ncard := by
    exact_mod_cast Set.ncard_le_ncard hsub hfin
  linarith

lemma nonempty_of_count {P : ℕ → Prop}
    (h : ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      x ^ ((1 : ℝ) / 108 - ε) < ({n : ℕ | (n : ℝ) ≤ x ∧ P n}.ncard : ℝ)) : ∃ n : ℕ, P n := by
  obtain ⟨x₀, hx₀⟩ := h (1 / 216) (by norm_num)
  have h1 := hx₀ (max x₀ 1) (le_max_left _ _)
  have hpos : (0 : ℝ) < (max x₀ 1) ^ ((1 : ℝ) / 108 - 1 / 216) :=
    Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos (le_max_right _ _)) _
  have hne : {n : ℕ | (n : ℝ) ≤ max x₀ 1 ∧ P n}.ncard ≠ 0 := by
    intro h0
    rw [h0] at h1
    simp at h1
    linarith
  obtain ⟨n, hn⟩ := Set.nonempty_of_ncard_ne_zero hne
  exact ⟨n, hn.2⟩

/-- **Theorem 1.8 of the paper for the covered bases**, without the hypothesis (i), which the proof does not use
((iii★) implies (i), the paper, §4). -/
theorem thm18_noH (h74 : PW.Prop74) (h78 : PW.Lemma78) (h94 : Res94) {a r m : ℕ} (ha : 2 ≤ a) (hm : 0 < m)
    (hcov : EvenCovered a) (hev : Even (Nat.gcd r m)) (hIII : CondIIIstar' a r m) (ε : ℝ) (hε : 0 < ε) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      x ^ ((1 : ℝ) / 108 - ε) <
        ({n : ℕ | (n : ℝ) ≤ x ∧ n ≡ r [MOD m] ∧ IsPseudoprime a n}.ncard : ℝ) := by
  obtain ⟨M, R, G, t, L, Q, hM, hmM, hRr, hG0, hGev, hGM, hGR, ht, htc, hL0, hL, htl, hta, hcg, hQdef, hQ4, hQ0, hR⟩ :=
    reduc_even h94 ha hm hcov hev hIII
  obtain ⟨x₀, hx₀⟩ := core_even h74 h78 ha hM hG0 hGev hGM hGR ht htc hL0 hL htl hta hcg hQdef hQ4 hQ0 hR ε hε
  refine ⟨x₀, fun x hx => ?_⟩
  refine lt_of_lt_of_le (hx₀ x hx) ?_
  set T : Set ℕ := {n : ℕ | (n : ℝ) ≤ x ∧ n ≡ r [MOD m] ∧ IsPseudoprime a n} with hT
  have hfin : T.Finite :=
    (Set.finite_Iic ⌊x⌋₊).subset (fun n hn => Nat.le_floor hn.1)
  have hsub : {n : ℕ | (n : ℝ) ≤ x ∧ n ≡ R [MOD M] ∧ IsPseudoprime a n} ⊆ T := by
    rintro n ⟨h1, h2, h3⟩
    exact ⟨h1, ((h2.of_dvd hmM).trans hRr), h3⟩
  exact_mod_cast Set.ncard_le_ncard hsub hfin

theorem theorem18Covered_of (h74 : PW.Prop74) (h78 : PW.Lemma78) (h94 : Res94) : Theorem18Covered := by
  intro a r m ha hm hcov hev _ hIII ε hε
  exact thm18_noH h74 h78 h94 ha hm hcov hev hIII ε hε

/-! ### From Lemma 7.8 to its trivial-character form (for Theorem 1.7 in the odd classes) -/

lemma isUnit_intCast_of_gcd {q : ℕ} {x : ℤ} (h : Int.gcd x q = 1) : IsUnit (x : ZMod q) := by
  obtain ⟨u, v, huv⟩ := Int.isCoprime_iff_gcd_eq_one.mpr h
  have : (u : ZMod q) * (x : ZMod q) = 1 := by
    have := congrArg (fun z : ℤ => (z : ZMod q)) huv
    simpa using this
  exact IsUnit.of_mul_eq_one (u : ZMod q) (by rw [mul_comm]; exact this)

theorem lemma78Trivial_of (h78 : PW.Lemma78) : PW.Lemma78Trivial := by
  intro q α G hq h4 hα hG _ hR
  obtain ⟨k, u, hk, hu, hp⟩ := hR
  have hR' : PW.RStarChi q (1 : DirichletCharacter ℂ q) α := by
    refine ⟨k, u, hk, fun i => ⟨(hu i).1, (hu i).2.1, (hu i).2.2, ?_⟩, hp⟩
    have hunit : IsUnit ((u i : ℤ) : ZMod q) := isUnit_intCast_of_gcd (hu i).1
    rw [MulChar.one_apply hunit]
  obtain ⟨P, hP⟩ := (h78 q 1 α G hq h4 (one_pow 2) hα hG).mp hR'
  obtain ⟨hsq, hodd', hcop, hcard, hpr, hLa, hLb, hLc, hinv, hsqm⟩ := hP
  exact ⟨P, hsq, hodd', hcop, hcard, fun p hp => ⟨(hpr p hp).1, (hpr p hp).2.1⟩, hLa, hLb, hLc, hinv, hsqm⟩

theorem prop74Odd_of (h74 : PW.Prop74) : PW.Prop74Odd := by
  intro m q₀ a₀ ℓ₀ hm _ hq hqe hg1 hg2 hl
  exact h74 m q₀ a₀ ℓ₀ hm hq hqe hg1 hg2 hl

/-- Theorem 1.7 of the paper for the odd-covered bases, from the stage-2b theorems (Proposition 7.4 for every `m`, Lemma 7.8) instead of
the stage-1 theorems. -/
theorem theorem17Covered' (h74 : PW.Prop74) (h78 : PW.Lemma78) (h94 : Res94) : Theorem17Covered :=
  theorem17Covered_of (prop74Odd_of h74) (lemma78Trivial_of h78) h94

end PW2a

/- ===== part P5b_thm11 ===== -/

namespace PW2a

/-! ### Theorem 1.1(a) of the paper and the stable form, for the covered bases -/

/-- The count form of the existence of pseudoprimes in a class. -/
def CountForm (a r m : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → x ^ ((1 : ℝ) / 108 - ε) <
    ({n : ℕ | (n : ℝ) ≤ x ∧ n ≡ r [MOD m] ∧ IsPseudoprime a n}.ncard : ℝ)

/-- Necessity of (i) and (ii) for every class that contains a pseudoprime (Pomerance and Wagstaff, Lemma 4.1; the case of `g` odd). -/
lemma necessity {a r m n : ℕ} (ha : 2 ≤ a) (hm : 0 < m) (hnr : n ≡ r [MOD m]) (hn : IsPseudoprime a n) :
    PW.CondH a r m ∧ PW.CondG a r m := by
  obtain ⟨hn1, -, hpow⟩ := hn
  have hn1' : 1 ≤ n := hn1.le
  have ha0 : a ≠ 0 := by omega
  obtain ⟨g, hg⟩ : ∃ g, g = Nat.gcd r m := ⟨_, rfl⟩
  have hgn : Nat.gcd n m = g := by rw [hg]; exact hnr.gcd_eq
  have hgn_dvd : g ∣ n := by rw [← hgn]; exact Nat.gcd_dvd_left n m
  have hgpos : 0 < g := by rw [hg]; exact Nat.gcd_pos_of_pos_right r hm
  refine ⟨?_, ?_⟩
  · unfold PW.CondH
    rw [← hg]
    have hd : PW.coprimePart a g ∣ n := (PW.cp_dvd_self (a := a) hgpos.ne').1.trans hgn_dvd
    have hc : Nat.Coprime a (PW.coprimePart a g) := (PW.cp_dvd_self (a := a) hgpos.ne').2.symm
    have h1 : PW.ell a (PW.coprimePart a g) ∣ n - 1 := PW.ell_dvd_pred hpow hd hc hn1'
    have h2 : Nat.gcd (PW.ell a (PW.coprimePart a g)) m ∣ n - 1 := (Nat.gcd_dvd_left _ _).trans h1
    have h3 : ((Nat.gcd (PW.ell a (PW.coprimePart a g)) m : ℕ) : ℤ) ∣ (n : ℤ) - 1 := by
      have := Int.natCast_dvd_natCast.mpr h2
      rwa [Nat.cast_sub hn1', Nat.cast_one] at this
    have h4 : ((Nat.gcd (PW.ell a (PW.coprimePart a g)) m : ℕ) : ℤ) ∣ (r : ℤ) - (n : ℤ) :=
      (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)).trans ((Nat.modEq_iff_dvd).mp hnr)
    have := dvd_add h4 h3
    simpa using this
  · unfold PW.CondG
    rw [← hg]
    refine (PW.condG_iff hgpos.ne' ha0).mpr (fun p hp hpa => ?_)
    have h1 : g.factorization p ≤ n.factorization p :=
      (Nat.factorization_le_iff_dvd hgpos.ne' (by omega)).mpr hgn_dvd p
    exact h1.trans (PW.val_le hp hpa ha0 hpow (by omega))

/-- A class that contains a base-`a` pseudoprime satisfies `Target` (Lemma 4.1 of PW for `g` odd, Lemma N for `g` even). -/
lemma target_of_exists {a r m : ℕ} (ha : 2 ≤ a) (hm : 0 < m)
    (h : ∃ n : ℕ, n ≡ r [MOD m] ∧ IsPseudoprime a n) : PW.Target a r m := by
  obtain ⟨n, hnr, hn⟩ := h
  by_cases hev : Even (Nat.gcd r m)
  · obtain ⟨-, hIII⟩ := PW.lemmaN a r m ha hm hev ⟨n, hnr, hn⟩
    exact Or.inr ⟨hev, hIII⟩
  · obtain ⟨hH, hG⟩ := necessity ha hm hnr hn
    exact Or.inl ⟨hev, hH, hG⟩

/-- `Target` gives the count form, for `OddCovered` and `EvenCovered` bases. -/
lemma count_of_target (h74 : PW.Prop74) (h78 : PW.Lemma78) (h94 : Res94) {a r m : ℕ} (ha : 2 ≤ a) (hm : 0 < m)
    (hodd : OddCovered a) (hev : EvenCovered a) (hT : PW.Target a r m) : CountForm a r m := by
  intro ε hε
  rcases hT with ⟨hne, hH, hG⟩ | ⟨hev', hIII⟩
  · obtain ⟨x₀, hx₀⟩ := theorem17Covered' h74 h78 h94 a r m ha hm hodd hne hH hG ε hε
    refine ⟨x₀, fun x hx => lt_of_lt_of_le (hx₀ x hx) ?_⟩
    have hfin : {n : ℕ | (n : ℝ) ≤ x ∧ n ≡ r [MOD m] ∧ IsPseudoprime a n}.Finite :=
      (Set.finite_Iic ⌊x⌋₊).subset (fun n hn => Nat.le_floor hn.1)
    have hsub : {n : ℕ | (n : ℝ) ≤ x ∧ n ≡ r [MOD m] ∧ Odd n ∧ IsPseudoprime a n} ⊆
        {n : ℕ | (n : ℝ) ≤ x ∧ n ≡ r [MOD m] ∧ IsPseudoprime a n} :=
      fun n hn => ⟨hn.1, hn.2.1, hn.2.2.2⟩
    exact_mod_cast Set.ncard_le_ncard hsub hfin
  · exact thm18_noH h74 h78 h94 ha hm hev hev' hIII ε hε

lemma exists_of_count {a r m : ℕ} (h : CountForm a r m) : ∃ n : ℕ, n ≡ r [MOD m] ∧ IsPseudoprime a n :=
  nonempty_of_count (P := fun n => n ≡ r [MOD m] ∧ IsPseudoprime a n) h

lemma oddCovered_of_r1Good {a : ℕ} (h : R1Good a) : OddCovered a := by
  obtain ⟨b, e, hb, he, hbe, hcase⟩ := h
  refine ⟨b, e, hb, he, hbe, ?_⟩
  rcases hcase with ⟨h0, -⟩ | ⟨-, h0, -⟩ <;> exact h0

/-- A base with `BaseCondition` is not of the form `5 c²` or `15 c²`. -/
lemma evenCovered_of_base {a : ℕ} (ha : 2 ≤ a) (hB : PW.BaseCondition a) (hR : R1Good a) : EvenCovered a := by
  refine Or.inr ⟨hR, ?_, ?_⟩
  · rintro ⟨c, hc⟩
    have h := PW.sqfPart_eq_of PW.sf_five hc (by omega)
    obtain ⟨h1, -⟩ := hB
    rw [h] at h1
    rcases h1 with h1 | h1 | ⟨-, h1⟩ <;> omega
  · rintro ⟨c, hc⟩
    have h := PW.sqfPart_eq_of PW.sf_fifteen hc (by omega)
    obtain ⟨h1, -⟩ := hB
    rw [h] at h1
    rcases h1 with h1 | h1 | ⟨h2, -⟩
    · omega
    · omega
    · exact absurd h2 (by decide)

/-- **Theorem 1.1(a) of the paper for the covered bases**: for `a` with `BaseCondition a` and `R1Good a`, every class `r mod m` that satisfies
(i), (ii), (iii) contains more than `x^{1/108-ε}` base-`a` pseudoprimes up to `x`, for every `ε > 0` and all large `x`. -/
theorem thm11a_count (h74 : PW.Prop74) (h78 : PW.Lemma78) (h94 : Res94) {a r m : ℕ} (ha : 2 ≤ a) (hm : 0 < m)
    (hB : PW.BaseCondition a) (hR : R1Good a) (hPW : PW.PWConditions a r m) : CountForm a r m := by
  intro ε hε
  have hcov : EvenCovered a := evenCovered_of_base ha hB hR
  by_cases hev : Even (Nat.gcd r m)
  · have hIII : PW.CondIIIstar a r m := ((PW.theorem2 a ha).mpr hB) r m hm hev hPW
    exact count_of_target h74 h78 h94 ha hm (oddCovered_of_r1Good hR) hcov (Or.inr ⟨hev, hIII⟩) ε hε
  · exact count_of_target h74 h78 h94 ha hm (oddCovered_of_r1Good hR) hcov (Or.inl ⟨hev, hPW.1, hPW.2.1⟩) ε hε

/-- The printed conjecture of Pomerance and Wagstaff for the bases of Theorem 1.1(a) with `R1Good`. -/
theorem thm11a_infinite (h74 : PW.Prop74) (h78 : PW.Lemma78) (h94 : Res94) {a : ℕ} (ha : 2 ≤ a)
    (hB : PW.BaseCondition a) (hR : R1Good a) : PW.PWConjectureAt a := by
  intro r m hm hPW
  exact infinite_of_count (P := fun n => n ≡ r [MOD m] ∧ IsPseudoprime a n)
    (thm11a_count h74 h78 h94 ha hm hB hR hPW)

/-- The stable form, for `OddCovered` and `EvenCovered` bases. -/
theorem stable_form (h74 : PW.Prop74) (h78 : PW.Lemma78) (h94 : Res94) {a r m : ℕ} (ha : 2 ≤ a) (hm : 0 < m)
    (hodd : OddCovered a) (hev : EvenCovered a) :
    ((∃ n : ℕ, n ≡ r [MOD m] ∧ IsPseudoprime a n) ↔ PW.StablePW a r m) ∧
      (PW.StablePW a r m ↔ PW.Target a r m) ∧ (PW.Target a r m ↔ CountForm a r m) := by
  have hA := PWS.theoremA a r m ha hm
  have h12 : PW.StablePW a r m ↔ PW.Target a r m := hA.1.trans hA.2
  have h23 : PW.Target a r m ↔ CountForm a r m :=
    ⟨count_of_target h74 h78 h94 ha hm hodd hev,
      fun h => target_of_exists ha hm (exists_of_count h)⟩
  refine ⟨?_, h12, h23⟩
  exact ⟨fun h => h12.mpr (target_of_exists ha hm h), fun h => exists_of_count (h23.mp (h12.mp h))⟩

end PW2a

/- ===== part P6_prop101 ===== -/

namespace PW2a

/-! ### Proposition 10.1 of the paper ("one pseudoprime gives many"), for every base and every pseudoprime `n₁` -/

/-- The local verification that `G N` is a base-`a` pseudoprime (the paper, Proposition 10.1). -/
lemma pseudo_two {a G N : ℕ} (ha : 2 ≤ a) (hG : 1 < G) (hGnp : ¬ G.Prime) (hN : 0 < N)
    (hNG : Nat.Coprime N G) (hNsq : Squarefree N)
    (hcpG : a ^ (G * N - 1) ≡ 1 [MOD coprimePart a G]) (hcg : G / coprimePart a G ∣ a)
    (hNd : ∀ p ∈ N.primeFactors, ¬ p ∣ a → a ^ (G * N - 1) ≡ 1 [MOD p]) :
    IsPseudoprime a (G * N) := by
  have ha0 : a ≠ 0 := by omega
  have hG0 : 0 < G := by omega
  have hGN : G ≤ G * N := Nat.le_mul_of_pos_right G hN
  have hn2 : 2 ≤ G * N := by omega
  refine ⟨by omega, ?_, ?_⟩
  · intro hpr
    have hd : G ∣ G * N := dvd_mul_right _ _
    rcases hpr.eq_one_or_self_of_dvd G hd with h | h
    · omega
    · exact hGnp (h ▸ hpr)
  · apply pseudo_of_local ha hn2
    intro p hp hpn
    have hfact : (G * N).factorization p = G.factorization p + N.factorization p := by
      rw [Nat.factorization_mul hG0.ne' hN.ne']
      simp [Finsupp.add_apply]
    have hn1 : 1 ≤ G * N := by omega
    have hpa_one : p ∣ a → 1 ≤ a.factorization p := fun h => hp.factorization_pos_of_dvd ha0 h
    rcases (Nat.Prime.dvd_mul hp).mp hpn with hpG | hpN
    · have hpN : ¬ p ∣ N := fun h => not_dvd_of_coprime' hNG hp h hpG
      have hv : (G * N).factorization p = G.factorization p := by
        rw [hfact, Nat.factorization_eq_zero_of_not_dvd hpN]; simp
      rw [hv]
      refine ⟨fun hpa => ?_, fun hpa => ?_⟩
      · have hcp : (coprimePart a G).factorization p = G.factorization p := by
          rw [cp_fact hG0.ne' hp, if_neg hpa]
        have hdvd : p ^ G.factorization p ∣ coprimePart a G := by
          rw [← hcp]; exact Nat.ordProj_dvd _ _
        exact hcpG.of_dvd hdvd
      · exact ((condG_iff hG0.ne' ha0).mp hcg) p hp hpa
    · have hpG : ¬ p ∣ G := fun h => not_dvd_of_coprime' hNG hp hpN h
      have hv : (G * N).factorization p = 1 := by
        rw [hfact, Nat.factorization_eq_zero_of_not_dvd hpG, fact_one_of_sqf hNsq hp hpN]
      rw [hv]
      refine ⟨fun hpa => ?_, fun hpa => hpa_one hpa⟩
      have := hNd p (Nat.mem_primeFactors.mpr ⟨hp, hpN, by omega⟩) hpa
      simpa using this

/-- **Proposition 10.1 of the paper** (`prop:onemany`), for every base `a ≥ 2` and every base-`a` pseudoprime `n₁`, from Proposition 7.4
for every modulus (`h74`). -/
theorem prop101 (h74 : PW.Prop74) {a m r n₁ : ℕ} (ha : 2 ≤ a) (hm : 0 < m) (hn₁r : n₁ ≡ r [MOD m])
    (hn₁ : IsPseudoprime a n₁) (ε : ℝ) (hε : 0 < ε) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → x ^ ((1 : ℝ) / 108 - ε) <
      ({n : ℕ | (n : ℝ) ≤ x ∧ n ≡ r [MOD m] ∧ n₁ ∣ n ∧ IsPseudoprime a n}.ncard : ℝ) := by
  classical
  obtain ⟨hn1, hn1np, hpow⟩ := hn₁
  have hn1' : 1 ≤ n₁ := hn1.le
  have ha0 : 0 < a := by omega
  have hn₁0 : 0 < n₁ := by omega
  set cp := coprimePart a n₁ with hcp
  have hcpd : cp ∣ n₁ := (cp_dvd_self hn₁0.ne').1
  have hcpc : Nat.Coprime a cp := (cp_dvd_self hn₁0.ne').2.symm
  set ℓ₁ := ell a cp with hℓ₁
  have hℓ₁n : ℓ₁ ∣ n₁ - 1 := PW.ell_dvd_pred hpow hcpd hcpc hn1'
  set q₀ := Nat.lcm (Nat.lcm (4 * a) m) ℓ₁ with hq₀
  have hℓ₁0 : ℓ₁ ≠ 0 := ell_ne_zero (cp_pos hn₁0.ne').ne' hcpc
  have hq₀pos : 0 < q₀ := Nat.pos_of_ne_zero
    (Nat.lcm_ne_zero (Nat.lcm_ne_zero (by omega) hm.ne') hℓ₁0)
  have h4aq₀ : 4 * a ∣ q₀ := (Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_left _ _)
  have hmq₀ : m ∣ q₀ := (Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_left _ _)
  have hℓq₀ : ℓ₁ ∣ q₀ := Nat.dvd_lcm_right _ _
  have h4q₀ : 4 ∣ q₀ := (show 4 ∣ 4 * a from ⟨a, rfl⟩).trans h4aq₀
  have hq₀e : Even q₀ := even_iff_two_dvd.mpr ((by norm_num : 2 ∣ 4).trans h4q₀)
  have hg1 : Int.gcd (-1 : ℤ) q₀ = 1 := by simp
  have hg2 : Int.gcd ((-1 : ℤ) - 1) q₀ = 2 := by
    have h2q : 2 ∣ q₀ := (by norm_num : 2 ∣ 4).trans h4q₀
    rw [Int.gcd_eq_natAbs]
    simpa using Nat.gcd_eq_left h2q
  set ε₀ : ℝ := min ε (1 / 216) with hε₀
  have hε₀pos : 0 < ε₀ := lt_min hε (by norm_num)
  have hε₀le : ε₀ ≤ ε := min_le_left _ _
  have hε₀le' : ε₀ ≤ 1 / 216 := min_le_right _ _
  obtain ⟨X₁, hX₁⟩ := h74 n₁ q₀ (-1) 2 hn₁0 hq₀pos hq₀e hg1 hg2 (by norm_num) (ε₀ / 2) (by positivity)
  have hmR : (0 : ℝ) < n₁ := by exact_mod_cast hn₁0
  obtain ⟨X₂, hX₂⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop (half_pos hε₀pos)).eventually_ge_atTop
      ((n₁ : ℝ) ^ ((1 : ℝ) / 108 - ε₀ / 2)))
  refine ⟨max (max ((n₁ : ℝ) * X₁) X₂) 1, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  have hx2 : X₂ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx3 : (n₁ : ℝ) * X₁ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx0 : 0 < x := by linarith
  have hxX₁ : X₁ ≤ x / n₁ := by
    rw [le_div_iff₀ hmR]; linarith
  have hS := hX₁ (x / n₁) hxX₁
  have hkey : x ^ ((1 : ℝ) / 108 - ε₀) * (n₁ : ℝ) ^ ((1 : ℝ) / 108 - ε₀ / 2) ≤
      x ^ ((1 : ℝ) / 108 - ε₀ / 2) := by
    have : x ^ ((1 : ℝ) / 108 - ε₀ / 2) = x ^ ((1 : ℝ) / 108 - ε₀) * x ^ (ε₀ / 2) := by
      rw [← Real.rpow_add hx0]; congr 1; ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (hX₂ x hx2) (Real.rpow_nonneg hx0.le _)
  have hpowS : x ^ ((1 : ℝ) / 108 - ε) ≤ (x / n₁) ^ ((1 : ℝ) / 108 - ε₀ / 2) := by
    calc x ^ ((1 : ℝ) / 108 - ε) ≤ x ^ ((1 : ℝ) / 108 - ε₀) :=
          Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      _ ≤ x ^ ((1 : ℝ) / 108 - ε₀ / 2) / (n₁ : ℝ) ^ ((1 : ℝ) / 108 - ε₀ / 2) := by
          rw [le_div_iff₀ (Real.rpow_pos_of_pos hmR _)]; exact hkey
      _ = (x / n₁) ^ ((1 : ℝ) / 108 - ε₀ / 2) := by
          rw [Real.div_rpow hx0.le hmR.le]
  refine lt_of_le_of_lt hpowS (lt_of_lt_of_le hS ?_)
  set T : Set ℕ := {n : ℕ | (n : ℝ) ≤ x ∧ n ≡ r [MOD m] ∧ n₁ ∣ n ∧ IsPseudoprime a n} with hT
  have hfin : T.Finite :=
    (Set.finite_Iic ⌊x⌋₊).subset (fun n hn => Nat.le_floor hn.1)
  have := Set.ncard_le_ncard_of_injOn (fun N : ℕ => n₁ * N) (t := T)
    (s := PW.Seeds74 n₁ q₀ (-1) 2 (x / n₁)) ?_ ?_ hfin
  · exact_mod_cast this
  · rintro N ⟨hNsq, hNx, hNc, hNω, hNp⟩
    have hN0 : 0 < N := Nat.pos_of_ne_zero hNsq.ne_zero
    have hNcop : Nat.Coprime N n₁ := hNc.coprime_dvd_right ⟨2 * q₀, by ring⟩
    have hNodd : Odd N := Nat.coprime_two_right.mp (hNc.coprime_dvd_right ⟨n₁ * q₀, by ring⟩)
    have hNq₀ : Nat.Coprime N q₀ := hNc.coprime_dvd_right ⟨2 * n₁, by ring⟩
    -- `N ≡ 1 (mod q₀)`
    have hNeven : Even N.primeFactors.card := by
      have : N.primeFactors.card % 2 = 2 % 2 := hNω
      rw [Nat.even_iff]; omega
    have hN1 : N ≡ 1 [MOD q₀] := by
      have hprod : N = ∏ p ∈ N.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hNsq).symm
      rw [← ZMod.natCast_eq_natCast_iff]
      have h2 : ((N : ℕ) : ZMod q₀) = ∏ p ∈ N.primeFactors, (p : ZMod q₀) := by
        conv_lhs => rw [hprod]
        rw [Nat.cast_prod]
      have h3 : ∀ p ∈ N.primeFactors, (p : ZMod q₀) = -1 := by
        intro p hp
        have := (ZMod.intCast_eq_intCast_iff _ _ _).mpr (hNp p hp).1
        simpa using this
      rw [h2, Finset.prod_congr rfl h3, Finset.prod_const, hNeven.neg_one_pow]
      simp
    have hnn₁ : n₁ * N ≡ n₁ [MOD q₀] := by
      calc n₁ * N ≡ n₁ * 1 [MOD q₀] := hN1.mul_left n₁
        _ = n₁ := mul_one n₁
    have hn1ℓ : n₁ ≡ 1 [MOD ℓ₁] := ((Nat.modEq_iff_dvd' hn1').mpr hℓ₁n).symm
    have hnℓ : n₁ * N ≡ 1 [MOD ℓ₁] := (hnn₁.of_dvd hℓq₀).trans hn1ℓ
    have hnN1 : 1 ≤ n₁ * N := Nat.mul_pos hn₁0 hN0
    have hcpG : a ^ (n₁ * N - 1) ≡ 1 [MOD cp] :=
      ell_dvd_iff.mp ((Nat.modEq_iff_dvd' hnN1).mp hnℓ.symm)
    have hcg : n₁ / cp ∣ a := (condG_iff hn₁0.ne' ha0.ne').mpr
      (fun p hp hpa => PW.val_le hp hpa ha0.ne' hpow (by omega))
    have hps : IsPseudoprime a (n₁ * N) := by
      apply pseudo_two ha hn1 hn1np hN0 hNcop hNsq hcpG hcg
      intro p hp hpa
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hpN := Nat.dvd_of_mem_primeFactors hp
      obtain ⟨hp1, hp2⟩ := hNp p hp
      have hpodd : Odd p := hNodd.of_dvd_nat hpN
      have hpq : (p : ℤ) ≡ -1 [ZMOD q₀] := hp1
      have h4a : 4 * a ∣ p + 1 := by
        have h1 : (q₀ : ℤ) ∣ (p : ℤ) + 1 := by
          have := (Int.modEq_iff_dvd).mp hpq.symm
          simpa using this
        have h2 : q₀ ∣ p + 1 := by exact_mod_cast h1
        exact h4aq₀.trans h2
      have hJ : jacobiSym (a : ℤ) p = 1 := jac_neg_class ha0 hpodd h4a
      have hpow' := pow_half_of_jac_one hpp hJ
      obtain ⟨u, hu⟩ : ∃ u, p = 2 * u + 1 := ⟨p / 2, by obtain ⟨c, hc⟩ := hpodd; omega⟩
      have hpu : p / 2 = u := by omega
      have hu2 : u ∣ n₁ * N - 1 := by
        have he : PW.eM n₁ = 1 ∨ PW.eM n₁ = 2 := by
          unfold PW.eM
          have hd : Nat.gcd n₁ 2 ∣ 2 := Nat.gcd_dvd_right _ _
          have : Nat.gcd n₁ 2 ∈ Nat.divisors 2 := Nat.mem_divisors.mpr ⟨hd, by norm_num⟩
          have hd2 : Nat.divisors 2 = {1, 2} := by decide
          rw [hd2] at this
          simpa using this
        have hZ : (u : ℤ) ∣ ((n₁ * N - 1 : ℕ) : ℤ) := by
          push_cast [Nat.cast_sub hnN1]
          rcases he with he | he
          · rw [he] at hp2
            have h1 : ((p : ℤ) - 1) / ((1 : ℕ) : ℤ) = 2 * (u : ℤ) := by rw [hu]; push_cast; omega
            rw [h1] at hp2
            exact (dvd_mul_left (u : ℤ) 2).trans hp2
          · rw [he] at hp2
            have h1 : ((p : ℤ) - 1) / ((2 : ℕ) : ℤ) = (u : ℤ) := by rw [hu]; push_cast; omega
            rw [h1] at hp2
            exact hp2
        exact_mod_cast hZ
      obtain ⟨k, hk⟩ := hu2
      rw [hk, pow_mul, ← hpu]
      simpa using hpow'.pow k
    refine ⟨?_, ?_, dvd_mul_right _ _, hps⟩
    · have : (n₁ : ℝ) * N ≤ x := by
        have := (le_div_iff₀ hmR).mp hNx
        linarith
      push_cast
      exact this
    · exact ((hnn₁.of_dvd hmq₀).trans hn₁r)
  · intro N₁ _ N₂ _ h
    exact Nat.eq_of_mul_eq_mul_left hn₁0 h

end PW2a

/-! ## The headline theorems (stage 3): instantiation of the hypotheses by the accepted theorems of paper 242 and the stage-2b theorems

The four statements of `PWExist3Statement.lean` (namespace `PW3`) are the same propositions as the theorems proved above in the
namespace `PW2a` (about the definitions of `PWExist2aStatement`) and in the namespace `PW` (about the definitions of `PWStatement.lean`, `PWStable.lean` and `PWBases.lean`):
the definitions of `PW3`, `PW2a` and `PW` are copies of one another, with the same text (`README-3.md`), so that the identifications below
are by unfolding the definitions (`exact`). -/

namespace PW3

/-- **Theorem 1.8 of the paper for the covered bases** (`EvenCovered a`).  Rests on `PW.prop74` (stage 2b, from 242's `p246f_general` chain, edited
for even `m`), `PW.lemma78` (stage 2b, from `lemma_9_6_square_multiplier`'s helpers) and `LarsenShiftedCarmichael.lemma_9_4_residues`. -/
theorem theorem18Covered : Theorem18Covered := by
  intro a r m ha hm hcov hev hH hIII
  exact PW2a.theorem18Covered_of PW.prop74 PW.lemma78 LarsenShiftedCarmichael.lemma_9_4_residues a r m ha hm hcov hev hH hIII

/-- **Theorem 1.1(a) of the paper and the printed conjecture, for the bases with `BaseCondition a` and `R1Good a`.** -/
theorem theorem11aCovered : Theorem11aCovered := by
  intro a ha hB hR
  refine ⟨fun r m hm hPW => ?_, ?_⟩
  · exact PW2a.thm11a_count PW.prop74 PW.lemma78 LarsenShiftedCarmichael.lemma_9_4_residues ha hm hB hR hPW
  · exact PW2a.thm11a_infinite PW.prop74 PW.lemma78 LarsenShiftedCarmichael.lemma_9_4_residues ha hB hR

/-- **The stable form, for the `OddCovered` and `EvenCovered` bases.** -/
theorem stableFormCovered : StableFormCovered := by
  intro a r m ha hm hodd hev
  exact PW2a.stable_form PW.prop74 PW.lemma78 LarsenShiftedCarmichael.lemma_9_4_residues ha hm hodd hev

/-- **Proposition 10.1 of the paper, for every base.** -/
theorem prop101 : Prop101 := by
  intro a m r n₁ ha hm hn₁r hn₁ ε hε
  exact PW2a.prop101 PW.prop74 ha hm hn₁r hn₁ ε hε

/-! ### Controls -/

lemma no_mul_sq {a k : ℕ} (hk : 0 < k) (h : ∀ c ≤ a, k * c ^ 2 ≠ a) : ¬ ∃ c : ℕ, a = k * c ^ 2 := by
  rintro ⟨c, hc⟩
  have hca : c ≤ a := by
    have : c ≤ c ^ 2 := Nat.le_self_pow (by norm_num) c
    rw [hc]
    calc c ≤ c ^ 2 := this
      _ ≤ k * c ^ 2 := Nat.le_mul_of_pos_left _ hk
  exact h c hca hc.symm

lemma cp_2_2 : coprimePart 2 2 = 1 := by decide +kernel
lemma cp_2_1 : coprimePart 2 1 = 1 := by decide +kernel
lemma ell_2_1 : ell 2 1 = 1 := by
  unfold ell
  exact orderOf_eq_one_iff.mpr (by decide +kernel)

lemma r1good_2 : R1Good 2 := ⟨2, 1, le_refl _, one_pos, by norm_num, Or.inl (by decide)⟩
lemma r1good_16 : R1Good 16 := ⟨2, 4, by norm_num, by norm_num, by norm_num, Or.inl (by decide)⟩

lemma not_r1good_11 : ¬ R1Good 11 := by
  rintro ⟨b, e, hb, he, hbe, hcase⟩
  have hb11 : b ≤ 11 := by
    have : b ≤ b ^ e := Nat.le_self_pow he.ne' b
    omega
  have he3 : e ≤ 3 := by
    by_contra h
    push Not at h
    have h1 : 2 ^ e ≤ b ^ e := Nat.pow_le_pow_left hb e
    have h2 : 2 ^ 4 ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) h
    omega
  interval_cases b <;> interval_cases e <;> simp_all <;> omega

/-- **The printed conjecture of Pomerance and Wagstaff for base 2, in every residue class** (`2 ∈ 𝓑`, `R1Good 2`). -/
theorem corollary_base2 : Corollary_base2 := by
  have h := theorem11aCovered 2 (le_refl _) PW.control_BaseCondition_true.1 r1good_2
  exact ⟨h.2, h.1⟩

theorem control_EvenCovered_true : Control_EvenCovered_true := by
  refine ⟨?_, Or.inl ⟨1, by norm_num⟩, Or.inl ⟨2, by norm_num⟩, ?_⟩
  · exact Or.inr ⟨r1good_2, no_mul_sq (by norm_num) (by decide), no_mul_sq (by norm_num) (by decide)⟩
  · exact Or.inr ⟨r1good_16, no_mul_sq (by norm_num) (by decide), no_mul_sq (by norm_num) (by decide)⟩

theorem control_EvenCovered_false : Control_EvenCovered_false := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (h | ⟨-, h5, -⟩)
    · exact no_mul_sq (by norm_num) (by decide) h
    · exact h5 ⟨1, by norm_num⟩
  · rintro (h | ⟨-, -, h15⟩)
    · exact no_mul_sq (by norm_num) (by decide) h
    · exact h15 ⟨1, by norm_num⟩
  · rintro (h | ⟨h11, -, -⟩)
    · exact no_mul_sq (by norm_num) (by decide) h
    · exact not_r1good_11 h11

theorem control_hyp_18 : Control_hyp_18 := by
  refine ⟨Or.inr ⟨r1good_2, no_mul_sq (by norm_num) (by decide), no_mul_sq (by norm_num) (by decide)⟩,
    by rw [show Nat.gcd 0 2 = 2 by norm_num]; decide, ?_, ?_⟩
  · unfold CondH
    rw [show Nat.gcd 0 2 = 2 by norm_num, cp_2_2, ell_2_1]
    norm_num
  · unfold CondIIIstar
    rw [show Nat.gcd 0 2 = 2 by norm_num]
    intro _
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

theorem control_hyp_11a : Control_hyp_11a := by
  refine ⟨PW.control_BaseCondition_true.1, r1good_2, PW.control_BaseCondition_false.1, not_r1good_11⟩

theorem control_pseudoprime : Control_pseudoprime := by
  refine ⟨PW2a.control_341, fun h => h.2.1 (by norm_num)⟩

theorem control_target : Control_target := by
  refine ⟨?_, ?_⟩
  · left
    refine ⟨by rw [show Nat.gcd 1 2 = 1 by norm_num]; decide, ?_, ?_⟩
    · unfold CondH
      rw [show Nat.gcd 1 2 = 1 by norm_num, cp_2_1, ell_2_1]
      norm_num
    · unfold CondG
      rw [show Nat.gcd 1 2 = 1 by norm_num, cp_2_1]
      norm_num
  · rintro (⟨h, -⟩ | ⟨-, hIII⟩)
    · exact h (by rw [show Nat.gcd 0 4 = 4 by norm_num]; decide)
    · obtain ⟨u, hu0, -, -, hG1, -⟩ := hIII (by rw [show Nat.gcd 0 4 = 4 by norm_num]; decide)
      have h1 := hG1 2 Nat.prime_two (dvd_refl 2)
      rw [show Nat.gcd 0 4 = 4 by norm_num] at h1
      have h4f : (4 : ℕ).factorization 2 = 2 := by
        have := congrArg (fun f => f 2) (Nat.factorization_pow 2 2)
        simpa [Nat.Prime.factorization_self Nat.prime_two] using this
      have h2 : (4 * u).factorization 2 = 2 + u.factorization 2 := by
        rw [Nat.factorization_mul (by norm_num) hu0.ne']
        simp [h4f]
      have h3 : (2 : ℕ).factorization 2 = 1 := Nat.Prime.factorization_self Nat.prime_two
      omega

end PW3

#print axioms PW3.theorem18Covered
#print axioms PW3.theorem11aCovered
#print axioms PW3.stableFormCovered
#print axioms PW3.prop101
#print axioms PW3.corollary_base2
#print axioms PW3.control_EvenCovered_true
#print axioms PW3.control_EvenCovered_false
#print axioms PW3.control_hyp_18
#print axioms PW3.control_hyp_11a
#print axioms PW3.control_pseudoprime
#print axioms PW3.control_target
#print axioms PW2a.lemma77
#print axioms PW2a.reduc_even
#print axioms PW2a.core_even
