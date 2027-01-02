import Mathlib
import PWExist3

namespace PW4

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

/-- the review of the notes on existence, item 4: `a` is *odd-covered* if `a = b^e` with `b ≥ 2`, `e ≥ 1` and
`b ≢ 0 (mod 12)`.  This is equivalent to "the primitive root `b₀` of `a` is `≢ 0 (mod 12)`", and it holds
whenever `12 ∤ a`.  For these bases Lemma 7.9' replaces Chebotarev's theorem in the odd classes (91,699 of the
99,999 bases `2 ≤ a ≤ 10^5`, check B3 of the review of the notes on existence). -/
def OddCovered (a : ℕ) : Prop :=
  ∃ b e : ℕ, 2 ≤ b ∧ 0 < e ∧ b ^ e = a ∧ b % 12 ≠ 0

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

/-! ### Theorem 1.2 and Corollary 1.9 of the paper, for the covered bases -/

/-- The paper, Theorem 1.2 (`thm:stablemain`), with the hypotheses `OddCovered a` and `EvenCovered a` added: "Let `a ≥ 2`, let `r mod m` be a
residue class, and put `M₀ := lcm(m, 2a²(a-1))`.  The following are equivalent: (a) `r mod m` contains a base-`a` pseudoprime; (b) for
every positive multiple `M` of `m` there is an integer `r' ≡ r (mod m)` such that the class `r' mod M` satisfies (i), (ii) and (iii);
(c) there is an integer `r' ≡ r (mod m)` such that the class `r' mod M₀` satisfies (i), (ii) and (iii); (d) for every `ε > 0` and every
`x ≥ x₀(ε, a, r, m)`, `r mod m` contains more than `x^{1/108-ε}` base-`a` pseudoprimes `n ≤ x`."  (i), (ii), (iii) are `PWConditions`
(`CondH`, `CondG`, `CondJacobi`); `m` is a positive integer, `r` and `r'` are natural numbers (every class has such a representative),
and the equivalence of the four items is stated as (a) ↔ (b), (b) ↔ (c), (c) ↔ (d). -/
def Theorem12Covered : Prop :=
  ∀ a r m : ℕ, 2 ≤ a → 0 < m → OddCovered a → EvenCovered a →
    ((∃ n : ℕ, n ≡ r [MOD m] ∧ IsPseudoprime a n) ↔
      (∀ M : ℕ, 0 < M → m ∣ M → ∃ r' : ℕ, r' ≡ r [MOD m] ∧ PWConditions a r' M)) ∧
    ((∀ M : ℕ, 0 < M → m ∣ M → ∃ r' : ℕ, r' ≡ r [MOD m] ∧ PWConditions a r' M) ↔
      (∃ r' : ℕ, r' ≡ r [MOD m] ∧ PWConditions a r' (Nat.lcm m (2 * a ^ 2 * (a - 1))))) ∧
    ((∃ r' : ℕ, r' ≡ r [MOD m] ∧ PWConditions a r' (Nat.lcm m (2 * a ^ 2 * (a - 1)))) ↔ CountForm a r m)

/-- The paper, Corollary 1.9 (`cor:char`), items (a), (b), (c), with the hypotheses `OddCovered a` and `EvenCovered a` added: "Let `a ≥ 2` and
let `r mod m` be a residue class.  The following are equivalent: (a) `r mod m` contains a base-`a` pseudoprime; (b) (i) and (ii) hold
if `g` is odd, and (i) and (iii★) hold if `g` is even; (c) for every `ε > 0` and every `x ≥ x₀(ε, a, r, m)`, `r mod m` contains more
than `x^{1/108-ε}` base-`a` pseudoprimes `n ≤ x`."  Here `g = gcd(r, m)`, (i) is `CondH`, (ii) is `CondG`, (iii★) is `CondIIIstar`
(the paper, Definition 4.1); `m` is a positive integer.  The equivalence is stated as (a) ↔ (b), (b) ↔ (c). -/
def Corollary19Covered : Prop :=
  ∀ a r m : ℕ, 2 ≤ a → 0 < m → OddCovered a → EvenCovered a →
    ((∃ n : ℕ, n ≡ r [MOD m] ∧ IsPseudoprime a n) ↔
      ((¬ Even (Nat.gcd r m) → CondH a r m ∧ CondG a r m) ∧
        (Even (Nat.gcd r m) → CondH a r m ∧ CondIIIstar a r m))) ∧
    (((¬ Even (Nat.gcd r m) → CondH a r m ∧ CondG a r m) ∧
        (Even (Nat.gcd r m) → CondH a r m ∧ CondIIIstar a r m)) ↔ CountForm a r m)

/-- The paper, Corollary 1.9, the clause "there are more than `x^{1/108-ε}` even base-`2` pseudoprimes up to `x`": for every `ε > 0` and all
large real `x`, more than `x^{1/108-ε}` even numbers `n ≤ x` are base-`2` pseudoprimes. -/
def EvenBase2Count : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    x ^ ((1 : ℝ) / 108 - ε) < ({n : ℕ | (n : ℝ) ≤ x ∧ Even n ∧ IsPseudoprime 2 n}.ncard : ℝ)

/-! ### Control (must fail) -/

/-- Vacuity control for `CountForm`: the class `0 mod 4` does NOT satisfy the count form for the base `2`.  (No base-`2` pseudoprime is
`≡ 0 (mod 4)`: `4 ∣ n` and `2^n ≡ 2 (mod n)` give `2^n ≡ 2 (mod 4)`, while `4 ∣ 2^n`.)  So `CountForm` is a predicate that can be false, and
`Theorem12Covered`, `Corollary19Covered` and the stage-3 statements that end in it are not vacuous in that respect.  (fidelity review, section 7.) -/
def Control_not_countForm : Prop := ¬ CountForm 2 0 4

end PW4

/-! ## Stage 4: the proofs (fidelity review, C4, C5 and the vacuity control)

The statements above are in namespace `PW4`; they are copies, with the same text, of definitions in `PW3` (stage 3), `PW2a` and `PW`.
The identifications are by unfolding (`exact`), as in the headline theorems of stage 3.  The inputs are the stage-3 headlines
(`PW3.stableFormCovered`, `PW3.corollary_base2`), Theorem A of the notes on the stable form (`PWS.theoremA`, which gives item (c) of Theorem 1.2), and PW's
Lemma 4.1 in the form `PW2a.necessity` ((i) for every class that contains a pseudoprime). -/

namespace PW4

/-- The `PW4` copies are the `PW3` constants (checked by the kernel, not only by reading). -/
example : @coprimePart = @PW3.coprimePart := rfl
example : @ell = @PW3.ell := rfl
example : @IsPseudoprime = @PW3.IsPseudoprime := rfl
example : @CondH = @PW3.CondH := rfl
example : @CondG = @PW3.CondG := rfl
example : @CondJacobi = @PW3.CondJacobi := rfl
example : @PWConditions = @PW3.PWConditions := rfl
example : @CondIIIstar = @PW3.CondIIIstar := rfl
example : @OddCovered = @PW3.OddCovered := rfl
example : @R1Good = @PW3.R1Good := rfl
example : @EvenCovered = @PW3.EvenCovered := rfl
example : @CountForm = @PW3.CountForm := rfl

/-- **Theorem 1.2 of the paper, all four items, for the `OddCovered` and `EvenCovered` bases** (C4 of the fidelity review).  Items (a), (b), (d) and the
middle term `Target` are the stage-3 headline `PW3.stableFormCovered`; item (c) is `PWS.theoremA` (of `PWStable.lean`)
((b) ↔ (c) ↔ `Target`, every base `a ≥ 2`). -/
theorem theorem12Covered : Theorem12Covered := by
  intro a r m ha hm hodd hev
  obtain ⟨h1, h2, h3⟩ := PW3.stableFormCovered a r m ha hm hodd hev
  obtain ⟨hA1, hA2⟩ := PWS.theoremA a r m ha hm
  exact ⟨h1, hA1, hA2.trans h3⟩

/-- **Corollary 1.9 of the paper, items (a), (b), (c), for the `OddCovered` and `EvenCovered` bases, with (b) as printed** ("(i) and (ii) hold
if `g` is odd, and (i) and (iii★) hold if `g` is even"; C4 of the fidelity review).  From `PW3.stableFormCovered` and `PW2a.necessity`. -/
theorem corollary19Covered : Corollary19Covered := by
  intro a r m ha hm hodd hev
  obtain ⟨h1, h2, h3⟩ := PW3.stableFormCovered a r m ha hm hodd hev
  have hex : (∃ n : ℕ, n ≡ r [MOD m] ∧ PW3.IsPseudoprime a n) ↔ PW3.Target a r m := h1.trans h2
  have key : PW3.Target a r m ↔
      ((¬ Even (Nat.gcd r m) → PW3.CondH a r m ∧ PW3.CondG a r m) ∧
        (Even (Nat.gcd r m) → PW3.CondH a r m ∧ PW3.CondIIIstar a r m)) := by
    constructor
    · intro ht
      obtain ⟨n, hn, hps⟩ := hex.mpr ht
      have hH : PW3.CondH a r m := (PW2a.necessity ha hm hn hps).1
      rcases ht with ⟨hg, hH', hG⟩ | ⟨hg, hIII⟩
      · exact ⟨fun _ => ⟨hH', hG⟩, fun he => absurd he hg⟩
      · exact ⟨fun h => absurd hg h, fun _ => ⟨hH, hIII⟩⟩
    · rintro ⟨hodd', heven'⟩
      by_cases hg : Even (Nat.gcd r m)
      · exact Or.inr ⟨hg, (heven' hg).2⟩
      · exact Or.inl ⟨hg, (hodd' hg).1, (hodd' hg).2⟩
  exact ⟨hex.trans key, key.symm.trans h3⟩

/-- `PWConditions 2 0 2`: the class of the even numbers satisfies (i)-(iii) for the base 2. -/
theorem pwConditions_2_0_2 : PW3.PWConditions 2 0 2 := by
  refine ⟨PW3.control_hyp_18.2.2.1, ?_, ?_⟩
  · unfold PW3.CondG
    rw [show Nat.gcd 0 2 = 2 by norm_num, PW3.cp_2_2]
  · intro _
    refine ⟨2, by norm_num, by decide, ?_⟩
    rw [show PW3.coprimePart (2 * 2) 2 = 1 by decide +kernel]
    exact jacobiSym.one_right _

/-- **The clause of Corollary 1.9 on even base-2 pseudoprimes** (C5 of the fidelity review): `PW3.corollary_base2` in the class `0 mod 2`
(`PWConditions 2 0 2`), since `Even n ↔ n ≡ 0 (mod 2)`. -/
theorem evenBase2Count : EvenBase2Count := by
  intro ε hε
  obtain ⟨x₀, hx⟩ := PW3.corollary_base2.2 0 2 (by norm_num) pwConditions_2_0_2 ε hε
  refine ⟨x₀, fun x hx' => ?_⟩
  have hs : {n : ℕ | (n : ℝ) ≤ x ∧ Even n ∧ IsPseudoprime 2 n} =
      {n : ℕ | (n : ℝ) ≤ x ∧ n ≡ 0 [MOD 2] ∧ PW3.IsPseudoprime 2 n} := by
    ext n
    simp only [Set.mem_setOf_eq, Nat.modEq_zero_iff_dvd, even_iff_two_dvd]
    rfl
  rw [hs]
  exact hx x hx'

/-- **Vacuity control (must fail), proved directly and not through the headlines:** `CountForm 2 0 4` is false.  No base-`2` pseudoprime is
`≡ 0 (mod 4)`: `4 ∣ n` and `2^n ≡ 2 (mod n)` give `2^n ≡ 2 (mod 4)`, while `4 ∣ 2^n` for `n ≥ 2`; so the set counted is empty. -/
theorem control_not_countForm : Control_not_countForm := by
  intro h
  obtain ⟨x₀, hx⟩ := h (1 / 216) (by norm_num)
  have hx' := hx (max x₀ 1) (le_max_left _ _)
  have hempty : {n : ℕ | (n : ℝ) ≤ max x₀ 1 ∧ n ≡ 0 [MOD 4] ∧ IsPseudoprime 2 n} = ∅ := by
    ext n
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro _ h4 hps
    obtain ⟨h1, -, hpow⟩ := hps
    have h4n : 4 ∣ n := Nat.modEq_zero_iff_dvd.mp h4
    have hmod : 2 ^ n ≡ 2 [MOD 4] := Nat.ModEq.of_dvd h4n hpow
    have hdvd : 4 ∣ 2 ^ n := by
      have : 2 ^ 2 ∣ 2 ^ n := Nat.pow_dvd_pow 2 h1
      simpa using this
    obtain ⟨c, hc⟩ := hdvd
    rw [hc] at hmod
    unfold Nat.ModEq at hmod
    omega
  rw [hempty, Set.ncard_empty, Nat.cast_zero] at hx'
  have hnn : (0 : ℝ) ≤ (max x₀ 1) ^ ((1 : ℝ) / 108 - 1 / 216) :=
    Real.rpow_nonneg (le_trans zero_le_one (le_max_right _ _)) _
  exact absurd hx' (not_lt.mpr hnn)

/-- `OddCovered 2` (`2 = 2^1`, `2 % 12 ≠ 0`); with `EvenCovered 2` of stage 3 the hypotheses of `Theorem12Covered` and `Corollary19Covered` hold at `a = 2`. -/
theorem oddCovered_2 : OddCovered 2 := ⟨2, 1, le_refl _, one_pos, by norm_num, by decide⟩

/-- Positive partner of the control: `CountForm 2 1 2` holds (the class of the odd numbers contains 341 = 11·31 and satisfies `Target`), from
`PW3.stableFormCovered` at `a = 2`. -/
theorem countForm_2_1_2 : CountForm 2 1 2 :=
  ((PW3.stableFormCovered 2 1 2 (le_refl _) (by norm_num) oddCovered_2
    PW3.control_EvenCovered_true.1).2.2).mp PW3.control_target.1

/-- The hypotheses of `Theorem12Covered` and `Corollary19Covered` are satisfiable: `a = 2` is `OddCovered` and `EvenCovered`. -/
theorem control_hyp_12 : OddCovered 2 ∧ EvenCovered 2 := ⟨oddCovered_2, PW3.control_EvenCovered_true.1⟩

end PW4

#print axioms PW4.theorem12Covered
#print axioms PW4.corollary19Covered
#print axioms PW4.evenBase2Count
#print axioms PW4.control_not_countForm
#print axioms PW4.countForm_2_1_2
#print axioms PW4.control_hyp_12
