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

/-! ## Proofs -/

namespace PW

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

lemma sq_mod8_ne_5 (b : ℕ) (h : b ^ 2 ≡ 5 [MOD 8]) : False := by
  unfold Nat.ModEq at h
  rw [Nat.pow_mod] at h
  obtain ⟨c, hc⟩ : ∃ c, c = b % 8 := ⟨_, rfl⟩
  rw [← hc] at h
  have : c < 8 := by omega
  interval_cases c <;> first | (norm_num at h) | omega

lemma jac5 (K : ℕ) (h : jacobiSym (K : ℤ) 5 = 1) : K % 5 = 1 ∨ K % 5 = 4 := by
  rw [jacobiSym.mod_left] at h
  have e : (K : ℤ) % ((5 : ℕ) : ℤ) = ((K % 5 : ℕ) : ℤ) := by omega
  rw [e] at h
  obtain ⟨c, hc⟩ : ∃ c, c = K % 5 := ⟨_, rfl⟩
  rw [← hc] at h ⊢
  have : c < 5 := by omega
  interval_cases c <;> first | omega | (norm_num at h)

lemma jac13 (K : ℕ) (h : jacobiSym (K : ℤ) 13 = 1) :
    K % 13 = 1 ∨ K % 13 = 3 ∨ K % 13 = 4 ∨ K % 13 = 9 ∨ K % 13 = 10 ∨ K % 13 = 12 := by
  rw [jacobiSym.mod_left] at h
  have e : (K : ℤ) % ((13 : ℕ) : ℤ) = ((K % 13 : ℕ) : ℤ) := by omega
  rw [e] at h
  obtain ⟨c, hc⟩ : ∃ c, c = K % 13 := ⟨_, rfl⟩
  rw [← hc] at h ⊢
  have : c < 13 := by omega
  interval_cases c <;> first | omega | (norm_num at h)

lemma jac3 (K : ℕ) (h : jacobiSym (K : ℤ) 3 = 1) : K % 3 = 1 := by
  rw [jacobiSym.mod_left] at h
  have e : (K : ℤ) % ((3 : ℕ) : ℤ) = ((K % 3 : ℕ) : ℤ) := by omega
  rw [e] at h
  obtain ⟨c, hc⟩ : ∃ c, c = K % 3 := ⟨_, rfl⟩
  rw [← hc] at h ⊢
  have : c < 3 := by omega
  interval_cases c <;> first | omega | (norm_num at h)

/-! ### No integer of the four classes satisfies `aⁿ ≡ a (mod n)` -/

theorem no_3_26_104 (n : ℕ) (hr : n ≡ 26 [MOD 104]) : ¬ (3 ^ n ≡ 3 [MOD n]) := by
  intro hn
  have hr' : n % 104 = 26 := hr
  have h13 : 13 ∣ n := by omega
  have h3 : 3 ^ n ≡ 3 [MOD 13] := hn.of_dvd h13
  -- 3^3 ≡ 1 mod 13, so n ≡ 1 mod 3
  have hmod : n % 3 = 1 := by
    have e : 3 ^ n ≡ 3 ^ (n % 3) [MOD 13] := by
      conv_lhs => rw [← Nat.div_add_mod n 3, pow_add, pow_mul]
      have h27 : (3 ^ 3 : ℕ) ≡ 1 [MOD 13] := by decide
      have := (h27.pow (n / 3)).mul_right (3 ^ (n % 3))
      simpa using this
    have h' := e.symm.trans h3
    have : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases this with h0 | h0 | h0
    · rw [h0] at h'; exact absurd h' (by decide)
    · exact h0
    · rw [h0] at h'; exact absurd h' (by decide)
  obtain ⟨M, hM⟩ : ∃ M, n = 2 * M := ⟨n / 2, by omega⟩
  have hMn : M ∣ n := ⟨2, by omega⟩
  have hM4 : M % 4 = 1 := by omega
  have hcop : Nat.Coprime 3 M := by
    apply (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr
    omega
  have hJ : jacobiSym ((3 : ℕ) : ℤ) M = 1 := jacobi_one hn ⟨M, by omega⟩ hMn hcop
  have hrec : jacobiSym ((3 : ℕ) : ℤ) M = jacobiSym (M : ℤ) 3 :=
    jacobiSym.quadratic_reciprocity_one_mod_four' ⟨1, by norm_num⟩ hM4
  have := jac3 M (hrec.symm.trans hJ)
  omega

theorem no_5_class (n : ℕ) (hr : n % 20 = 8 ∨ n % 20 = 12) : ¬ (5 ^ n ≡ 5 [MOD n]) := by
  intro hn
  have h2 : 2 ∣ n := by omega
  obtain ⟨b, hb⟩ := sq_of_even hn h2
  have h8 : ¬ 8 ∣ n := fun h => sq_mod8_ne_5 b (hb.of_dvd h)
  obtain ⟨K, hK⟩ : ∃ K, n = 4 * K := ⟨n / 4, by omega⟩
  have hKodd : Odd K := by rw [Nat.odd_iff]; omega
  have hKn : K ∣ n := ⟨4, by omega⟩
  have hcop : Nat.Coprime 5 K := by
    apply (Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr
    omega
  have hJ : jacobiSym ((5 : ℕ) : ℤ) K = 1 := jacobi_one hn h2 hKn hcop
  have hrec : jacobiSym ((5 : ℕ) : ℤ) K = jacobiSym (K : ℤ) 5 :=
    jacobiSym.quadratic_reciprocity_one_mod_four (by norm_num) hKodd
  have := jac5 K (hrec.symm.trans hJ)
  omega

theorem no_13_8_52 (n : ℕ) (hr : n ≡ 8 [MOD 52]) : ¬ (13 ^ n ≡ 13 [MOD n]) := by
  intro hn
  have hr' : n % 52 = 8 := hr
  have h2 : 2 ∣ n := by omega
  obtain ⟨b, hb⟩ := sq_of_even hn h2
  have h8 : ¬ 8 ∣ n := fun h => by
    have := hb.of_dvd h
    exact sq_mod8_ne_5 b this
  obtain ⟨K, hK⟩ : ∃ K, n = 4 * K := ⟨n / 4, by omega⟩
  have hKodd : Odd K := by rw [Nat.odd_iff]; omega
  have hKn : K ∣ n := ⟨4, by omega⟩
  have hcop : Nat.Coprime 13 K := by
    apply (Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr
    omega
  have hJ : jacobiSym ((13 : ℕ) : ℤ) K = 1 := jacobi_one hn h2 hKn hcop
  have hrec : jacobiSym ((13 : ℕ) : ℤ) K = jacobiSym (K : ℤ) 13 :=
    jacobiSym.quadratic_reciprocity_one_mod_four (by norm_num) hKodd
  have := jac13 K (hrec.symm.trans hJ)
  omega

end PW

/-! ## PW's conditions hold in the four classes -/

namespace PW

lemma cp_3_26 : coprimePart 3 26 = 26 := by decide +kernel
lemma cp_5_4 : coprimePart 5 4 = 4 := by decide +kernel
lemma cp_13_4 : coprimePart 13 4 = 4 := by decide +kernel
lemma cp_2_5 : coprimePart 2 5 = 5 := by decide +kernel
lemma cp_6_26 : coprimePart 6 26 = 13 := by decide +kernel
lemma cp_10_8 : coprimePart 10 8 = 1 := by decide +kernel
lemma cp_10_32 : coprimePart 10 32 = 1 := by decide +kernel
lemma cp_26_8 : coprimePart 26 8 = 1 := by decide +kernel

lemma ell_3_26 : ell 3 26 = 3 := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  unfold ell
  exact orderOf_eq_prime (by decide +kernel) (by decide +kernel)

lemma ell_5_4 : ell 5 4 = 1 := by
  unfold ell
  exact orderOf_eq_one_iff.mpr (by decide +kernel)

lemma ell_13_4 : ell 13 4 = 1 := by
  unfold ell
  exact orderOf_eq_one_iff.mpr (by decide +kernel)

lemma ell_2_5 : ell 2 5 = 4 := by
  unfold ell
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨by decide +kernel, ?_⟩
  intro m hm hm0
  interval_cases m <;> decide +kernel

theorem cond_3_26_104 : PWConditions 3 26 104 := by
  unfold PWConditions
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

theorem cond_3_26_52 : PWConditions 3 26 52 := by
  unfold PWConditions
  refine ⟨?_, ?_, ?_⟩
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

theorem cond_5_8_20 : PWConditions 5 8 20 := by
  unfold PWConditions
  refine ⟨?_, ?_, ?_⟩
  · unfold CondH
    rw [show Nat.gcd 8 20 = 4 by norm_num, cp_5_4, ell_5_4]
    norm_num
  · unfold CondG
    rw [show Nat.gcd 8 20 = 4 by norm_num, cp_5_4]
    norm_num
  · unfold CondJacobi
    intro _
    refine ⟨8, by norm_num, Nat.ModEq.refl _, ?_⟩
    norm_num [cp_10_8]

theorem cond_5_12_20 : PWConditions 5 12 20 := by
  unfold PWConditions
  refine ⟨?_, ?_, ?_⟩
  · unfold CondH
    rw [show Nat.gcd 12 20 = 4 by norm_num, cp_5_4, ell_5_4]
    norm_num
  · unfold CondG
    rw [show Nat.gcd 12 20 = 4 by norm_num, cp_5_4]
    norm_num
  · unfold CondJacobi
    intro _
    refine ⟨32, by norm_num, by decide, ?_⟩
    norm_num [cp_10_32]

theorem cond_13_8_52 : PWConditions 13 8 52 := by
  unfold PWConditions
  refine ⟨?_, ?_, ?_⟩
  · unfold CondH
    rw [show Nat.gcd 8 52 = 4 by norm_num, cp_13_4, ell_13_4]
    norm_num
  · unfold CondG
    rw [show Nat.gcd 8 52 = 4 by norm_num, cp_13_4]
    norm_num
  · unfold CondJacobi
    intro _
    refine ⟨8, by norm_num, Nat.ModEq.refl _, ?_⟩
    norm_num [cp_26_8]

/-! ## Proposition C and the headline -/

theorem propC_3_26_104 : PropC_3_26_104 := by
  unfold PropC_3_26_104 CounterexampleClass
  refine ⟨by norm_num, by norm_num, cond_3_26_104, ?_⟩
  intro n hn hp
  obtain ⟨_, _, hpow⟩ := hp
  exact no_3_26_104 n hn hpow

theorem propC_5_8_20 : PropC_5_8_20 := by
  unfold PropC_5_8_20 CounterexampleClass
  refine ⟨by norm_num, by norm_num, cond_5_8_20, ?_⟩
  intro n hn hp
  obtain ⟨_, _, hpow⟩ := hp
  have h : n % 20 = 8 := hn
  exact no_5_class n (Or.inl h) hpow

theorem propC_5_12_20 : PropC_5_12_20 := by
  unfold PropC_5_12_20 CounterexampleClass
  refine ⟨by norm_num, by norm_num, cond_5_12_20, ?_⟩
  intro n hn hp
  obtain ⟨_, _, hpow⟩ := hp
  have h : n % 20 = 12 := hn
  exact no_5_class n (Or.inr h) hpow

theorem propC_13_8_52 : PropC_13_8_52 := by
  unfold PropC_13_8_52 CounterexampleClass
  refine ⟨by norm_num, by norm_num, cond_13_8_52, ?_⟩
  intro n hn hp
  obtain ⟨_, _, hpow⟩ := hp
  exact no_13_8_52 n hn hpow

theorem propositionC : PropositionC :=
  ⟨propC_3_26_104, propC_5_8_20, propC_5_12_20, propC_13_8_52⟩

open scoped Classical in
/-- One counterexample class refutes all three forms of the conjecture. -/
theorem refutes {a r m : ℕ} (h : CounterexampleClass a r m) :
    ¬ PWConjectureExists ∧ ¬ PWConjecture ∧ ¬ PWConjectureCount := by
  obtain ⟨ha, hm, hc, hno⟩ := h
  have hE : ¬ PWConjectureExists := by
    intro H
    obtain ⟨n, hn, hp⟩ := H a r m ha hm hc
    exact hno n hn hp
  refine ⟨hE, ?_, ?_⟩
  · intro H
    obtain ⟨n, hn, hp⟩ := (H a r m ha hm hc).nonempty
    exact hno n hn hp
  · intro H
    obtain ⟨x₀, hx⟩ := H a r m ha hm hc (1 / 2) (by norm_num)
    have hx' := hx (max x₀ 1) (le_max_left _ _)
    have hpos : (0 : ℝ) < ((max x₀ 1 : ℕ) : ℝ) ^ (1 - (1 / 2 : ℝ)) :=
      Real.rpow_pos_of_pos (by exact_mod_cast (lt_of_lt_of_le one_pos (le_max_right _ _))) _
    have key := lt_of_lt_of_le hpos hx'
    have hcard := Nat.cast_pos.mp key
    obtain ⟨n, hn⟩ := Finset.card_pos.mp hcard
    rw [Finset.mem_filter] at hn
    exact hno n hn.2.1 hn.2.2

theorem headline : HeadlineStatement :=
  refutes (a := 3) (r := 26) (m := 104) propC_3_26_104

/-! ## Positive and negative controls -/

theorem control_286 : Control_286 := by
  unfold Control_286 IsPseudoprime
  exact ⟨by norm_num, by norm_num, by decide +kernel⟩

theorem control_161038 : Control_161038 := by
  unfold Control_161038 IsPseudoprime
  exact ⟨by norm_num, by norm_num, by decide +kernel⟩

theorem control_341 : Control_341 := by
  unfold Control_341 IsPseudoprime
  exact ⟨by norm_num, by norm_num, by decide +kernel⟩

theorem control_4_base5 : Control_4_base5 := by
  unfold Control_4_base5 IsPseudoprime
  exact ⟨by norm_num, by norm_num, by decide +kernel⟩

theorem control_class_26_52 : Control_class_26_52 := by
  unfold Control_class_26_52
  exact ⟨cond_3_26_52, by decide +kernel, control_286⟩

theorem control_fail_15_20 : Control_fail_15_20 := by
  unfold Control_fail_15_20 CondH
  rw [show Nat.gcd 15 20 = 5 by norm_num, cp_2_5, ell_2_5]
  norm_num

end PW

open PW in
#print axioms PW.propositionC
open PW in
#print axioms PW.headline
open PW in
#print axioms PW.control_286
open PW in
#print axioms PW.control_161038
open PW in
#print axioms PW.control_341
open PW in
#print axioms PW.control_4_base5
open PW in
#print axioms PW.control_class_26_52
open PW in
#print axioms PW.control_fail_15_20

/-! ## Lemma N -/

namespace PW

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

end PW

open PW in
#print axioms PW.lemmaN
open PW in
#print axioms PW.propC_3_26_104
open PW in
#print axioms PW.propC_5_8_20
open PW in
#print axioms PW.propC_5_12_20
open PW in
#print axioms PW.propC_13_8_52
open PW in
#print axioms PW.refutes
open PW in
#print axioms PW.no_3_26_104
open PW in
#print axioms PW.no_5_class
open PW in
#print axioms PW.no_13_8_52
