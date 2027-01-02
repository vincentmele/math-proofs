import Mathlib
import Theorems.Thm_LarsenShiftedCarmichael_lemma_9_4_residues
import PWExistOdd
import PWExistR1

namespace PW2a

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

/-! ### Lemma Z+ and Lemma C of the notes on existence (section 2.2), reviewed (checks A1, A7 of the review of the notes on existence) -/

/-- The notes on existence, Lemma Z+ (the review of the notes on existence, item 1): let `b ≥ 2`, `k ≥ 5` prime, `p` prime.
If `k ∤ b - 1` and `p ∣ Φ_k(b) = 1 + b + ⋯ + b^{k-1}`, then `ℓ_b(p) = k` and `p ≡ 1 (mod k)`.  If `k ∤ b + 1`
and `p ∣ Φ_{2k}(b) = Φ_k(-b) = Σ_{i<k} (-b)^i`, then `ℓ_b(p) = 2k` and `p ≡ 1 (mod 2k)`.  (`ℓ_b(p)` is
`orderOf (b : ZMod p)`.) -/
def LemmaZPlus : Prop :=
  ∀ b k p : ℕ, 2 ≤ b → k.Prime → 5 ≤ k → p.Prime →
    (¬ k ∣ b - 1 → p ∣ ∑ i ∈ Finset.range k, b ^ i → orderOf (b : ZMod p) = k ∧ p % k = 1) ∧
    (¬ k ∣ b + 1 → (p : ℤ) ∣ ∑ i ∈ Finset.range k, (-(b : ℤ)) ^ i →
      orderOf (b : ZMod p) = 2 * k ∧ p % (2 * k) = 1)

/-- The notes on existence, Lemma C (the review of the notes on existence, item 2): for a prime `k ≥ 5` and an integer `b`,
`Φ_k(b) = Σ_{i<k} b^i` is `≡ 1, k, 3, 1 (mod 4)` for `b ≡ 0, 1, 2, 3 (mod 4)` and `≡ 1, k, 1 (mod 3)` for
`b ≡ 0, 1, 2 (mod 3)`. -/
def LemmaC : Prop :=
  ∀ k : ℕ, k.Prime → 5 ≤ k → ∀ b : ℤ,
    ((∑ i ∈ Finset.range k, b ^ i) % 4 =
      if b % 4 = 0 then 1 else if b % 4 = 1 then (k : ℤ) % 4 else if b % 4 = 2 then 3 else 1) ∧
    ((∑ i ∈ Finset.range k, b ^ i) % 3 = if b % 3 = 1 then (k : ℤ) % 3 else 1)

/-- The notes on existence, Lemma 7.9' (the review of the notes on existence, item 3), the elementary replacement of the paper's Lemma 7.9 (Chebotarev) in
Step 1 of Theorems 8.1 and 8.2.  For `2 ≤ b`, `0 < e`, `a = b^e`, `b ≢ 0 (mod 12)` and every `N`, there are
primes `k > N`, `k ≥ 5`, and `p ≡ 5 or 7 (mod 12)` with `p ≡ 1 (mod k)` (so `p > N`), `p ∤ 6a`, and
`ℓ_a(p) ∈ {k, 2k}`; and `ℓ_a(p) = k` if `b ≢ 0, 3, 8, 11 (mod 12)`, or if `e` is even and
`b ≢ 0, 1, 4, 9 (mod 12)`.  ("Good" `b` are those with `b mod 12 ∉ {0, 3, 8, 11}`; `-b` is good iff
`b mod 12 ∉ {0, 1, 4, 9}`.) -/
def Lemma79Prime : Prop :=
  ∀ b e a N : ℕ, 2 ≤ b → 0 < e → a = b ^ e → b % 12 ≠ 0 →
    ∃ k p : ℕ, k.Prime ∧ p.Prime ∧ N < k ∧ 5 ≤ k ∧ (p % 12 = 5 ∨ p % 12 = 7) ∧ p % k = 1 ∧
      ¬ p ∣ 6 * a ∧ (orderOf (a : ZMod p) = k ∨ orderOf (a : ZMod p) = 2 * k) ∧
      (((b % 12 ≠ 0 ∧ b % 12 ≠ 3 ∧ b % 12 ≠ 8 ∧ b % 12 ≠ 11) ∨
        (Even e ∧ b % 12 ≠ 0 ∧ b % 12 ≠ 1 ∧ b % 12 ≠ 4 ∧ b % 12 ≠ 9)) →
        orderOf (a : ZMod p) = k)

/-! ### The covered bases and Theorem 1.7 of the paper -/

/-- the review of the notes on existence, item 4: `a` is *odd-covered* if `a = b^e` with `b ≥ 2`, `e ≥ 1` and
`b ≢ 0 (mod 12)`.  This is equivalent to "the primitive root `b₀` of `a` is `≢ 0 (mod 12)`", and it holds
whenever `12 ∤ a`.  For these bases Lemma 7.9' replaces Chebotarev's theorem in the odd classes (91,699 of the
99,999 bases `2 ≤ a ≤ 10^5`, check B3 of the review of the notes on existence). -/
def OddCovered (a : ℕ) : Prop :=
  ∃ b e : ℕ, 2 ≤ b ∧ 0 < e ∧ b ^ e = a ∧ b % 12 ≠ 0

/-- The paper, Theorem 1.7 (`thm:odd`), with the hypothesis `OddCovered a` added: "Let `a ≥ 2` and let `r mod m` be a
class with `g` odd that satisfies (i) and (ii).  Then for every `ε > 0` and every `x ≥ x₀(ε, a, r, m)` there are
more than `x^{1/108-ε}` base-`a` pseudoprimes `n ≤ x` with `n ≡ r (mod m)`, all of them odd."  (i) is `CondH`,
(ii) is `CondG`; `m` is a positive integer and `x` is real; the count is the `ncard` of the set of those `n`
(finite, as `n ≤ x`); "all of them odd" is the conjunct `Odd n` of the set counted. -/
def Theorem17Covered : Prop :=
  ∀ a r m : ℕ, 2 ≤ a → 0 < m → OddCovered a → ¬ Even (Nat.gcd r m) → CondH a r m → CondG a r m →
    ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      x ^ ((1 : ℝ) / 108 - ε) <
        ({n : ℕ | (n : ℝ) ≤ x ∧ n ≡ r [MOD m] ∧ Odd n ∧ IsPseudoprime a n}.ncard : ℝ)

/-- The paper, Theorem 1.7 for the printed conjecture (the paper, §1, after Theorem 1.7: "For `g` odd, (iii) is empty, so
Theorem 1.7 proves the conjecture of Pomerance and Wagstaff ... for every class with `g` odd and every base"),
for the bases in `OddCovered`: every class `r mod m` with `g` odd that satisfies PW's conditions contains
infinitely many base-`a` pseudoprimes. -/
def CorollaryOddCovered : Prop :=
  ∀ a r m : ℕ, 2 ≤ a → 0 < m → OddCovered a → ¬ Even (Nat.gcd r m) → PWConditions a r m →
    {n : ℕ | n ≡ r [MOD m] ∧ IsPseudoprime a n}.Infinite

/-! ### Controls (the definitions are not vacuous, and the negative ones must fail) -/

/-- 341 = 11·31 is a base-2 pseudoprime. -/
def Control_341 : Prop := IsPseudoprime 2 341

/-- `a = 2 = 2^1` is odd-covered (`b = 2`, `2 % 12 = 2`). -/
def Control_OddCovered_2 : Prop := OddCovered 2

/-- `a = 12` is not odd-covered: its only representations `b^e` are `12^1`, and `12 % 12 = 0`. -/
def Control_not_OddCovered_12 : Prop := ¬ OddCovered 12

/-- `a = 144 = 12^2` is not odd-covered either (`144 = 12^2 = 144^1`, both roots `≡ 0 mod 12`). -/
def Control_not_OddCovered_144 : Prop := ¬ OddCovered 144

/-- The hypotheses of `Theorem17Covered` are satisfiable: `a = 2`, the class `15 mod 36` of the paper (p. 22:
`g = 3`, `ℓ_2(3) = 2`, `h = 2`), `g` odd, (i) and (ii). -/
def Control_hyp_2_15_36 : Prop :=
  OddCovered 2 ∧ ¬ Even (Nat.gcd 15 36) ∧ CondH 2 15 36 ∧ CondG 2 15 36

/-- A negative control for the hypotheses (PW's own example `a = 2, r = 15, m = 20` fails `h ∣ r - 1`:
`g = 5`, `h = 4`), copied from `Control_fail_15_20` of `PWDisproof.lean`. -/
def Control_fail_15_20 : Prop := ¬ CondH 2 15 20

/-- A negative control for Lemma Z+: for `k ∣ b - 1` the conclusion fails.  `5 ∣ Φ_5(11) = 16105` and
`11 ≡ 1 (mod 5)`, so `ℓ_11(5) = 1 ≠ 5`. -/
def Control_ZPlus_k_dvd : Prop :=
  5 ∣ ∑ i ∈ Finset.range 5, 11 ^ i ∧ orderOf ((11 : ℕ) : ZMod 5) = 1

/-- A control for Lemma C: `Φ_5(2) = 31 ≡ 7 (mod 12)` (`b = 2`: `≡ 3 mod 4`, `≡ 1 mod 3`), the value 7 that
Lemma 7.9' uses; and `Φ_5(0) = 1`, `Φ_5(1) = 5`. -/
def Control_C : Prop :=
  (∑ i ∈ Finset.range 5, (2 : ℤ) ^ i) % 12 = 7 ∧ (∑ i ∈ Finset.range 5, (0 : ℤ) ^ i) = 1 ∧
    (∑ i ∈ Finset.range 5, (1 : ℤ) ^ i) = 5

end PW2a

/- ===== part A_cyclotomic ===== -/

namespace PW2a

/-! ### Proofs: Lemma Z+, the mod 12 table, Lemma 7.9' (the notes on existence section 2, and its review) -/

/-- If `x` is a root of `1 + x + ... + x^{k-1}` in `ZMod p` (`k` prime) and not (`p = k` and `x = 1`),
then `x` has order `k`. -/
lemma order_of_geom_zero {p k : ℕ} [Fact p.Prime] (hp : p.Prime) (hk : k.Prime) (x : ZMod p)
    (hsum : ∑ i ∈ Finset.range k, x ^ i = 0) (hne : ¬ (p = k ∧ x = 1)) : orderOf x = k := by
  haveI : Fact k.Prime := ⟨hk⟩
  have hpow : x ^ k = 1 := by
    have := geom_sum_mul x k
    rw [hsum, zero_mul] at this
    exact (sub_eq_zero.mp this.symm)
  have hx1 : x ≠ 1 := by
    intro h
    subst h
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hsum
    have : p ∣ k := (ZMod.natCast_eq_zero_iff k p).mp hsum
    exact hne ⟨(Nat.prime_dvd_prime_iff_eq hp hk).mp this, rfl⟩
  exact orderOf_eq_prime hpow hx1

lemma mod_eq_one_of_dvd_pred {p m : ℕ} (hp : 2 ≤ p) (hm : 2 ≤ m) (h : m ∣ p - 1) : p % m = 1 := by
  obtain ⟨c, hc⟩ := h
  have : p = m * c + 1 := by omega
  rw [this, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt (by omega)

lemma zplus_one {b k p : ℕ} (hb : 2 ≤ b) (hk : k.Prime) (hk5 : 5 ≤ k) (hp : p.Prime)
    (hkb : ¬ k ∣ b - 1) (hd : p ∣ ∑ i ∈ Finset.range k, b ^ i) :
    orderOf (b : ZMod p) = k ∧ p % k = 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hsum : ∑ i ∈ Finset.range k, (b : ZMod p) ^ i = 0 := by
    have := (ZMod.natCast_eq_zero_iff _ p).mpr hd
    push_cast at this
    exact this
  have hord : orderOf (b : ZMod p) = k := by
    apply order_of_geom_zero hp hk _ hsum
    rintro ⟨rfl, h1⟩
    apply hkb
    have h2 : (b : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using h1
    have h3 : b ≡ 1 [MOD p] := (ZMod.natCast_eq_natCast_iff _ _ _).mp h2
    exact (Nat.modEq_iff_dvd' (by omega)).mp h3.symm
  refine ⟨hord, ?_⟩
  have hb0 : (b : ZMod p) ≠ 0 := by
    intro h
    rw [h] at hord
    simp at hord
    omega
  have hdvd : k ∣ p - 1 := hord ▸ ZMod.orderOf_dvd_card_sub_one hb0
  exact mod_eq_one_of_dvd_pred hp.two_le (by omega) hdvd

lemma zplus_two {b k p : ℕ} (hb : 2 ≤ b) (hk : k.Prime) (hk5 : 5 ≤ k) (hp : p.Prime)
    (hkb : ¬ k ∣ b + 1) (hd : (p : ℤ) ∣ ∑ i ∈ Finset.range k, (-(b : ℤ)) ^ i) :
    orderOf (b : ZMod p) = 2 * k ∧ p % (2 * k) = 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hsum : ∑ i ∈ Finset.range k, (-(b : ZMod p)) ^ i = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd
    push_cast at this
    exact this
  have hord : orderOf (-(b : ZMod p)) = k := by
    apply order_of_geom_zero hp hk _ hsum
    rintro ⟨rfl, h1⟩
    apply hkb
    have h2 : ((b + 1 : ℕ) : ZMod p) = 0 := by
      push_cast
      rw [← sub_eq_zero.mpr h1.symm]
      ring
    exact (ZMod.natCast_eq_zero_iff _ _).mp h2
  have hb0 : (b : ZMod p) ≠ 0 := by
    intro h
    rw [h] at hord
    simp at hord
    omega
  have hnb0 : (-(b : ZMod p)) ≠ 0 := neg_ne_zero.mpr hb0
  have hdvd : k ∣ p - 1 := hord ▸ ZMod.orderOf_dvd_card_sub_one hnb0
  have hp2 : p ≠ 2 := by
    rintro rfl
    have := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have hneg : orderOf (-1 : ZMod p) = 2 := by
    rw [orderOf_neg_one, ZMod.ringChar_zmod_n]
    simp [hp2]
  have hb : (b : ZMod p) = (-1) * (-(b : ZMod p)) := by ring
  have hcop : (orderOf (-1 : ZMod p)).Coprime (orderOf (-(b : ZMod p))) := by
    rw [hneg, hord]
    exact (Nat.coprime_primes Nat.prime_two hk).mpr (by omega)
  have hord2 : orderOf (b : ZMod p) = 2 * k := by
    rw [hb, (Commute.all _ _).orderOf_mul_eq_mul_orderOf_of_coprime hcop, hneg, hord]
  refine ⟨hord2, ?_⟩
  have hdvd2 : 2 * k ∣ p - 1 := hord2 ▸ ZMod.orderOf_dvd_card_sub_one hb0
  exact mod_eq_one_of_dvd_pred hp.two_le (by omega) hdvd2

theorem lemmaZPlus : LemmaZPlus := by
  intro b k p hb hk hk5 hp
  exact ⟨fun h1 h2 => zplus_one hb hk hk5 hp h1 h2, fun h1 h2 => zplus_two hb hk hk5 hp h1 h2⟩

/-! ### The mod 12 table -/

lemma geom12_shift (B : ZMod 12) (k : ℕ) (hk : 2 ≤ k) :
    ∑ i ∈ Finset.range (k + 12), B ^ i = ∑ i ∈ Finset.range k, B ^ i := by
  have h0 : ∀ B : ZMod 12, B ^ 2 * (∑ i ∈ Finset.range 12, B ^ i) = 0 := by decide +kernel
  have h1 : ∑ i ∈ Finset.range (k + 12), B ^ i =
      ∑ i ∈ Finset.range k, B ^ i + B ^ k * ∑ i ∈ Finset.range 12, B ^ i := by
    rw [Finset.sum_range_add, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_add]
  have h2 : B ^ k * ∑ i ∈ Finset.range 12, B ^ i = 0 := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    have := h0 B
    calc B ^ (j + 2) * ∑ i ∈ Finset.range 12, B ^ i
        = B ^ j * (B ^ 2 * ∑ i ∈ Finset.range 12, B ^ i) := by ring
      _ = 0 := by rw [this, mul_zero]
  rw [h1, h2, add_zero]

lemma geom12_congr (B : ZMod 12) (κ k : ℕ) (hκ : 2 ≤ κ) (h : κ ≤ k) (hmod : k % 12 = κ % 12) :
    ∑ i ∈ Finset.range k, B ^ i = ∑ i ∈ Finset.range κ, B ^ i := by
  obtain ⟨j, hj⟩ : ∃ j, k = κ + 12 * j := ⟨(k - κ) / 12, by omega⟩
  subst hj
  clear hmod h
  induction j with
  | zero => simp
  | succ j ih =>
    have : κ + 12 * (j + 1) = (κ + 12 * j) + 12 := by ring
    rw [this, geom12_shift B _ (by omega), ih]

/-- The table of the notes on existence, section 2.2, in `ZMod 12`: for every good `B` some `κ ∈ {13, 5, 7, 11}` has
`Φ_κ(B) ∈ {5, 7}`. -/
lemma table12 : ∀ B : ZMod 12, (B = 0 ∨ B = 3 ∨ B = 8 ∨ B = 11) ∨
    (∃ κ ∈ ({13, 5, 7, 11} : Finset ℕ), (∑ i ∈ Finset.range κ, B ^ i = 5 ∨
      ∑ i ∈ Finset.range κ, B ^ i = 7)) := by
  decide +kernel

lemma exists_k_V (B : ℤ) (hB : B % 12 ≠ 0 ∧ B % 12 ≠ 3 ∧ B % 12 ≠ 8 ∧ B % 12 ≠ 11) (N : ℕ) :
    ∃ k : ℕ, k.Prime ∧ N < k ∧ 5 ≤ k ∧
      ((∑ i ∈ Finset.range k, B ^ i) % 12 = 5 ∨ (∑ i ∈ Finset.range k, B ^ i) % 12 = 7) := by
  have hcases := table12 (B : ZMod 12)
  have hB' : ¬ ((B : ZMod 12) = 0 ∨ (B : ZMod 12) = 3 ∨ (B : ZMod 12) = 8 ∨ (B : ZMod 12) = 11) := by
    have key : ∀ c : ℤ, ((c : ZMod 12) = 0 ∨ (c : ZMod 12) = 3 ∨ (c : ZMod 12) = 8 ∨ (c : ZMod 12) = 11) →
        (c % 12 = 0 ∨ c % 12 = 3 ∨ c % 12 = 8 ∨ c % 12 = 11) := by
      intro c hc
      have h : ∀ v : ℤ, (c : ZMod 12) = (v : ZMod 12) → c % 12 = v % 12 := by
        intro v hv
        exact (ZMod.intCast_eq_intCast_iff _ _ _).mp hv
      rcases hc with hc | hc | hc | hc
      · have := h 0 (by simpa using hc); omega
      · have := h 3 (by simpa using hc); omega
      · have := h 8 (by simpa using hc); omega
      · have := h 11 (by simpa using hc); omega
    intro hc
    have := key B hc
    omega
  obtain ⟨κ, hκ, hval⟩ := hcases.resolve_left hB'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hκ
  have hκ12 : Nat.Coprime (κ % 12) 12 := by
    rcases hκ with rfl | rfl | rfl | rfl <;> decide
  obtain ⟨k, hkN, hkp, hkmod⟩ := Nat.forall_exists_prime_gt_and_modEq (max N 13) (q := 12) (by norm_num)
    hκ12
  have hkmod' : k % 12 = κ % 12 := by
    have := hkmod
    unfold Nat.ModEq at this
    omega
  have hκ13 : κ ≤ 13 := by rcases hκ with rfl | rfl | rfl | rfl <;> norm_num
  have hκ2 : 2 ≤ κ := by rcases hκ with rfl | rfl | rfl | rfl <;> norm_num
  have hkN' : N < k := lt_of_le_of_lt (le_max_left _ _) hkN
  have hk13 : 13 < k := lt_of_le_of_lt (le_max_right _ _) hkN
  refine ⟨k, hkp, hkN', by omega, ?_⟩
  have hsum : ∑ i ∈ Finset.range k, (B : ZMod 12) ^ i = ∑ i ∈ Finset.range κ, (B : ZMod 12) ^ i :=
    geom12_congr _ κ k hκ2 (by omega) hkmod'
  have hcast : (((∑ i ∈ Finset.range k, B ^ i : ℤ)) : ZMod 12) =
      ∑ i ∈ Finset.range κ, (B : ZMod 12) ^ i := by
    rw [← hsum]; push_cast; rfl
  have h : ∀ v : ℤ, (((∑ i ∈ Finset.range k, B ^ i : ℤ)) : ZMod 12) = (v : ZMod 12) →
      (∑ i ∈ Finset.range k, B ^ i) % 12 = v % 12 := by
    intro v hv
    exact (ZMod.intCast_eq_intCast_iff _ _ _).mp hv
  rcases hval with hv | hv
  · left
    have := h 5 (by rw [hcast, hv]; norm_num)
    omega
  · right
    have := h 7 (by rw [hcast, hv]; norm_num)
    omega

/-- A natural number `≡ 5 or 7 (mod 12)` has a prime factor `≡ 5 or 7 (mod 12)` (`χ₁₂` is multiplicative). -/
lemma exists_prime_5_7 : ∀ n : ℕ, (n % 12 = 5 ∨ n % 12 = 7) →
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ (p % 12 = 5 ∨ p % 12 = 7) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    have hn1 : n ≠ 1 := by omega
    obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hn1
    have hp2 : p % 2 = 1 := by
      by_contra h
      have h2 : 2 ∣ p := by omega
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2
      subst this
      omega
    have hp3 : p % 3 ≠ 0 := by
      intro h
      have h3 : 3 ∣ p := by omega
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3
      subst this
      omega
    by_cases hp57 : p % 12 = 5 ∨ p % 12 = 7
    · exact ⟨p, hp, hpn, hp57⟩
    · obtain ⟨c, hc⟩ := hpn
      have hc0 : c ≠ 0 := by rintro rfl; omega
      have hpc : 2 ≤ p := hp.two_le
      have hclt : c < n := by
        rw [hc]
        have : 2 ≤ p := hp.two_le
        nlinarith [Nat.pos_of_ne_zero hc0]
      have hmul : n % 12 = ((p % 12) * (c % 12)) % 12 := by rw [hc, Nat.mul_mod]
      have hp12 : p % 12 = 1 ∨ p % 12 = 11 := by omega
      have hc57 : c % 12 = 5 ∨ c % 12 = 7 := by
        rcases hp12 with h | h
        · rw [h] at hmul; omega
        · rw [h] at hmul; omega
      obtain ⟨q, hq, hqc, hq57⟩ := ih c hclt hc57
      exact ⟨q, hq, hqc.trans ⟨p, by rw [hc]; ring⟩, hq57⟩

/-! ### Lemma 7.9' -/

lemma ord_pow {b e k : ℕ} {p : ℕ} [Fact p.Prime] (he : 0 < e) (hk : k.Prime) (hke : ¬ k ∣ e)
    (hord : orderOf (b : ZMod p) = k) : orderOf ((b ^ e : ℕ) : ZMod p) = k := by
  push_cast
  rw [orderOf_pow' _ he.ne', hord]
  have : Nat.Coprime k e := (Nat.Prime.coprime_iff_not_dvd hk).mpr hke
  rw [this.gcd_eq_one, Nat.div_one]

lemma ord_pow_two {b e k : ℕ} {p : ℕ} [Fact p.Prime] (he : 0 < e) (hk : k.Prime) (hk5 : 5 ≤ k)
    (hke : ¬ k ∣ e) (hord : orderOf (b : ZMod p) = 2 * k) :
    (orderOf ((b ^ e : ℕ) : ZMod p) = k ∨ orderOf ((b ^ e : ℕ) : ZMod p) = 2 * k) ∧
      (Even e → orderOf ((b ^ e : ℕ) : ZMod p) = k) := by
  push_cast
  rw [orderOf_pow' _ he.ne', hord]
  have hcop : Nat.Coprime k e := (Nat.Prime.coprime_iff_not_dvd hk).mpr hke
  rcases Nat.even_or_odd e with hev | hodd
  · obtain ⟨e', rfl⟩ := hev
    have he' : ¬ k ∣ e' := fun h => hke (h.trans ⟨2, by ring⟩)
    have hc' : Nat.Coprime k e' := (Nat.Prime.coprime_iff_not_dvd hk).mpr he'
    have : Nat.gcd (2 * k) (e' + e') = 2 := by
      rw [← two_mul, Nat.gcd_mul_left, hc'.gcd_eq_one]
    rw [this]
    have h2 : 2 * k / 2 = k := by omega
    rw [h2]
    exact ⟨Or.inl rfl, fun _ => rfl⟩
  · have hc2 : Nat.Coprime 2 e := Nat.coprime_two_left.mpr hodd
    have : Nat.gcd (2 * k) e = 1 := (Nat.Coprime.mul_left hc2 hcop).gcd_eq_one
    rw [this, Nat.div_one]
    exact ⟨Or.inr rfl, fun h => absurd h (Nat.not_even_iff_odd.mpr hodd)⟩

lemma lt_of_mod_eq_one {p k : ℕ} (hp : 2 ≤ p) (hpk : p % k = 1) : k < p := by
  by_contra h
  push_neg at h
  rcases Nat.lt_or_ge p k with h1 | h1
  · rw [Nat.mod_eq_of_lt h1] at hpk; omega
  · have : p = k := le_antisymm h h1
    subst this
    simp at hpk

lemma not_dvd_six_mul {b e k p : ℕ} [Fact p.Prime] (hp : p.Prime) (hk12 : 12 < k) (hpk : p % k = 1)
    (hord : orderOf (b : ZMod p) = k ∨ orderOf (b : ZMod p) = 2 * k) : ¬ p ∣ 6 * b ^ e := by
  intro hd
  have hpk' : k < p := lt_of_mod_eq_one hp.two_le hpk
  rcases (Nat.Prime.dvd_mul hp).mp hd with h6 | hbe
  · have := Nat.le_of_dvd (by norm_num) h6
    omega
  · have hb : p ∣ b := hp.dvd_of_dvd_pow hbe
    have : (b : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff b p).mpr hb
    rw [this, orderOf_zero] at hord
    omega

theorem lemma79Prime : Lemma79Prime := by
  intro b e a N hb he ha hb12
  subst ha
  set N' : ℕ := N + b + e + 12 with hN'
  by_cases hgood : (b % 12 ≠ 0 ∧ b % 12 ≠ 3 ∧ b % 12 ≠ 8 ∧ b % 12 ≠ 11)
  · -- s = 1
    obtain ⟨k, hk, hkN, hk5, hV⟩ := exists_k_V (b : ℤ) (by omega) N'
    obtain ⟨V, hVdef⟩ : ∃ V : ℕ, V = ∑ i ∈ Finset.range k, b ^ i := ⟨_, rfl⟩
    have hVz : (V : ℤ) = ∑ i ∈ Finset.range k, (b : ℤ) ^ i := by rw [hVdef]; push_cast; rfl
    have hV' : V % 12 = 5 ∨ V % 12 = 7 := by rw [← hVz] at hV; omega
    obtain ⟨p, hp, hpV, hp57⟩ := exists_prime_5_7 V hV'
    haveI : Fact p.Prime := ⟨hp⟩
    have hkb : ¬ k ∣ b - 1 := by
      intro h
      have := Nat.le_of_dvd (by omega) h
      omega
    obtain ⟨hord, hpk⟩ := zplus_one hb hk hk5 hp hkb (hVdef ▸ hpV)
    have hke : ¬ k ∣ e := by
      intro h
      have := Nat.le_of_dvd he h
      omega
    refine ⟨k, p, hk, hp, by omega, hk5, hp57, hpk, ?_, Or.inl ?_, fun _ => ?_⟩
    · exact not_dvd_six_mul hp (by omega) hpk (Or.inl hord)
    · exact ord_pow he hk hke hord
    · exact ord_pow he hk hke hord
  · -- s = 2: -b is good
    have hgood2 : ((-(b : ℤ)) % 12 ≠ 0 ∧ (-(b : ℤ)) % 12 ≠ 3 ∧ (-(b : ℤ)) % 12 ≠ 8 ∧
        (-(b : ℤ)) % 12 ≠ 11) := by omega
    obtain ⟨k, hk, hkN, hk5, hV⟩ := exists_k_V (-(b : ℤ)) hgood2 N'
    set V : ℤ := ∑ i ∈ Finset.range k, (-(b : ℤ)) ^ i with hVdef
    have hkodd : Odd k := hk.odd_of_ne_two (by omega)
    have hVpos : 0 < V := by
      have h1 := geom_sum_mul (-(b : ℤ)) k
      rw [← hVdef, hkodd.neg_pow] at h1
      have hb' : (2 : ℤ) ≤ b := by exact_mod_cast hb
      have h2 : (0 : ℤ) < (b : ℤ) ^ k := by positivity
      by_contra hneg
      push_neg at hneg
      nlinarith
    obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = V := ⟨V.toNat, Int.toNat_of_nonneg hVpos.le⟩
    have hn' : n % 12 = 5 ∨ n % 12 = 7 := by
      have : V % 12 = 5 ∨ V % 12 = 7 := hV
      rw [← hn] at this; omega
    obtain ⟨p, hp, hpn, hp57⟩ := exists_prime_5_7 n hn'
    haveI : Fact p.Prime := ⟨hp⟩
    have hkb : ¬ k ∣ b + 1 := by
      intro h
      have := Nat.le_of_dvd (by omega) h
      omega
    have hpd : (p : ℤ) ∣ V := by rw [← hn]; exact_mod_cast hpn
    obtain ⟨hord, hpk2⟩ := zplus_two hb hk hk5 hp hkb hpd
    have hpk : p % k = 1 := by
      have hp2 : p = 2 * k * (p / (2 * k)) + 1 := by
        have := Nat.div_add_mod p (2 * k)
        omega
      rw [hp2, show 2 * k * (p / (2 * k)) = k * (2 * (p / (2 * k))) by ring, Nat.mul_add_mod]
      exact Nat.mod_eq_of_lt (by omega)
    have hke : ¬ k ∣ e := by
      intro h
      have := Nat.le_of_dvd he h
      omega
    obtain ⟨hor, hev⟩ := ord_pow_two he hk hk5 hke hord
    refine ⟨k, p, hk, hp, by omega, hk5, hp57, hpk, ?_, hor, fun h => ?_⟩
    · exact not_dvd_six_mul hp (by omega) hpk (Or.inr hord)
    · rcases h with h | ⟨hev', _⟩
      · exfalso; omega
      · exact hev hev'

end PW2a

/- ===== part B0_basic ===== -/

namespace PW2a

/-! ### Basic lemmas on `coprimePart`, `ell`, congruences (copied from `PWStable.lean`, namespace changed) -/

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
end PW2a

/- ===== part B1_tools ===== -/

namespace PW2a

/-! ### The local criterion for `a ^ n ≡ a (mod n)` (the paper, Lemma 2.1, the direction used) -/

lemma pseudo_of_local {a n : ℕ} (ha : 2 ≤ a) (hn : 2 ≤ n)
    (h : ∀ p : ℕ, p.Prime → p ∣ n →
      (¬ p ∣ a → a ^ (n - 1) ≡ 1 [MOD p ^ n.factorization p]) ∧
      (p ∣ a → n.factorization p ≤ a.factorization p)) :
    a ^ n ≡ a [MOD n] := by
  have ha0 : a ≠ 0 := by omega
  have hn0 : n ≠ 0 := by omega
  have hle : a ≤ a ^ n := by
    calc a = a ^ 1 := (pow_one a).symm
      _ ≤ a ^ n := Nat.pow_le_pow_right (by omega) (by omega)
  have hlt : a < a ^ n := by
    calc a = a ^ 1 := (pow_one a).symm
      _ < a ^ n := Nat.pow_lt_pow_right (by omega) (by omega)
  have hX : a ^ n - a ≠ 0 := by omega
  refine ((Nat.modEq_iff_dvd' hle).mpr ?_).symm
  refine (Nat.factorization_prime_le_iff_dvd hn0 hX).mp ?_
  intro p hp
  by_cases hpn : p ∣ n
  · obtain ⟨h1, h2⟩ := h p hp hpn
    rw [← hp.pow_dvd_iff_le_factorization hX]
    by_cases hpa : p ∣ a
    · have h3 : p ^ n.factorization p ∣ a :=
        (hp.pow_dvd_iff_le_factorization ha0).mpr (h2 hpa)
      have h4 : a ∣ a ^ n - a := by
        apply Nat.dvd_sub
        · exact dvd_pow_self a hn0
        · exact dvd_rfl
      exact h3.trans h4
    · have h3 := h1 hpa
      have h4 : p ^ n.factorization p ∣ a ^ (n - 1) - 1 := by
        have : 1 ≤ a ^ (n - 1) := Nat.one_le_pow _ _ (by omega)
        exact (Nat.modEq_iff_dvd' this).mp h3.symm
      have h5 : a ^ n - a = a * (a ^ (n - 1) - 1) := by
        rw [Nat.mul_sub, mul_one, ← pow_succ']
        congr 2
        omega
      rw [h5]
      exact h4.mul_left a
  · rw [Nat.factorization_eq_zero_of_not_dvd hpn]
    exact Nat.zero_le _

/-- `x ^ ω ≡ x ^ 2` when `ω ≡ 2 (mod φ n)` and `x` is prime to `n`. -/
lemma pow_modEq_of_modEq_totient {x n ω : ℕ} (hc : Nat.Coprime x n) (h : ω ≡ 2 [MOD Nat.totient n]) :
    x ^ ω ≡ x ^ 2 [MOD n] := by
  have key : ∀ k : ℕ, x ^ k ≡ x ^ (k % Nat.totient n) [MOD n] := by
    intro k
    conv_lhs => rw [← Nat.mod_add_div k (Nat.totient n), pow_add, pow_mul]
    have := (Nat.ModEq.pow_totient hc).pow (k / Nat.totient n)
    simpa using (Nat.ModEq.refl (x ^ (k % Nat.totient n))).mul this
  have h2 : ω % Nat.totient n = 2 % Nat.totient n := h
  calc x ^ ω ≡ x ^ (ω % Nat.totient n) [MOD n] := key ω
    _ = x ^ (2 % Nat.totient n) := by rw [h2]
    _ ≡ x ^ 2 [MOD n] := (key 2).symm

/-! ### Chinese remainder theorem and sign choices over `ℤ` -/

lemma int_crt {a b : ℕ} (h : Nat.Coprime a b) (x y : ℤ) :
    ∃ s : ℤ, s ≡ x [ZMOD a] ∧ s ≡ y [ZMOD b] := by
  obtain ⟨u, v, huv⟩ : IsCoprime (a : ℤ) (b : ℤ) := Nat.isCoprime_iff_coprime.mpr h
  refine ⟨x * (v * b) + y * (u * a), ?_, ?_⟩
  · apply (Int.modEq_iff_dvd).mpr
    refine ⟨(x - y) * u, ?_⟩
    have : v * b = 1 - u * a := by linarith
    calc x - (x * (v * b) + y * (u * a)) = x - (x * (1 - u * a) + y * (u * a)) := by rw [this]
      _ = a * ((x - y) * u) := by ring
  · apply (Int.modEq_iff_dvd).mpr
    refine ⟨(y - x) * v, ?_⟩
    have : u * a = 1 - v * b := by linarith
    calc y - (x * (v * b) + y * (u * a)) = y - (x * (v * b) + y * (1 - v * b)) := by rw [this]
      _ = b * ((y - x) * v) := by ring

/-- For an odd modulus `L` and any `s₀`, there is `s` with `s² ≡ s₀² (mod L)` and `s ≢ 1` modulo every prime
divisor of `L` (at each prime power choose one of the two roots `±s₀`). -/
lemma sign_choice : ∀ L : ℕ, Odd L → ∀ s₀ : ℤ,
    ∃ s : ℤ, s ^ 2 ≡ s₀ ^ 2 [ZMOD L] ∧ ∀ p : ℕ, p.Prime → p ∣ L → ¬ (s ≡ 1 [ZMOD p]) := by
  intro L
  induction L using Nat.recOnPosPrimePosCoprime with
  | zero => intro h; exact absurd h (by decide)
  | one =>
    intro _ s₀
    exact ⟨s₀, Int.ModEq.refl _, fun p hp hd => absurd (Nat.le_of_dvd one_pos hd) (by have := hp.two_le; omega)⟩
  | prime_pow p n hp hn =>
    intro hodd s₀
    have hp2 : p ≠ 2 := by
      rintro rfl
      have : 2 ∣ 2 ^ n := dvd_pow_self 2 hn.ne'
      rw [Nat.odd_iff] at hodd
      omega
    have hprime : ∀ q : ℕ, q.Prime → q ∣ p ^ n → q = p := fun q hq hd =>
      (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hd)
    by_cases h1 : s₀ ≡ 1 [ZMOD p]
    · refine ⟨-s₀, by simp [neg_sq, Int.ModEq.refl], fun q hq hd h => ?_⟩
      have hqp := hprime q hq hd
      subst hqp
      have h2 : (-s₀) ≡ -1 [ZMOD q] := h1.neg
      have h3 : (1 : ℤ) ≡ -1 [ZMOD q] := h.symm.trans h2
      have h4 : (q : ℤ) ∣ 2 := by
        have := (Int.modEq_iff_dvd).mp h3
        simpa using this
      have h5 : q ∣ 2 := by exact_mod_cast h4
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h5)
    · refine ⟨s₀, Int.ModEq.refl _, fun q hq hd => ?_⟩
      have hqp := hprime q hq hd
      subst hqp
      exact h1
  | coprime a b ha hb hab iha ihb =>
    intro hodd s₀
    have hoa : Odd a := (Nat.odd_mul.mp hodd).1
    have hob : Odd b := (Nat.odd_mul.mp hodd).2
    obtain ⟨s1, hs1, hs1'⟩ := iha hoa s₀
    obtain ⟨s2, hs2, hs2'⟩ := ihb hob s₀
    obtain ⟨s, hsa, hsb⟩ := int_crt hab s1 s2
    refine ⟨s, ?_, fun p hp hd => ?_⟩
    · have h1 : s ^ 2 ≡ s₀ ^ 2 [ZMOD a] := (hsa.pow 2).trans hs1
      have h2 : s ^ 2 ≡ s₀ ^ 2 [ZMOD b] := (hsb.pow 2).trans hs2
      exact (Int.modEq_and_modEq_iff_modEq_mul (by simpa using hab)).mp ⟨h1, h2⟩
    · rcases (Nat.Prime.dvd_mul hp).mp hd with hpa | hpb
      · intro h
        apply hs1' p hp hpa
        exact (hsa.of_dvd (by exact_mod_cast hpa)).symm.trans h
      · intro h
        apply hs2' p hp hpb
        exact (hsb.of_dvd (by exact_mod_cast hpb)).symm.trans h

/-! ### `p - 1 ∣ λ(P)` for a prime `p ∣ P` -/

lemma carLam_dvd {P p : ℕ} (hp : p.Prime) (hpP : p ∣ P) (hP : P ≠ 0) :
    p - 1 ∣ PW.carmichaelLambda P := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero P := ⟨hP⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  have hcard : Nat.card (ZMod p)ˣ = p - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units]
  obtain ⟨u, hu⟩ := ZMod.unitsMap_surjective hpP g
  have h1 : orderOf g ∣ orderOf u := by
    rw [← hu]
    exact orderOf_map_dvd _ _
  unfold PW.carmichaelLambda
  rw [hg, hcard] at h1
  exact h1.trans (Monoid.order_dvd_exponent u)

end PW2a

/- ===== part C1_res94 ===== -/

namespace PW2a

/-! ### The statement of Lemma 7.7 with `a = 1` in paper 242 (`LarsenShiftedCarmichael.lemma_9_4_residues`),
copied from `vendor/Theorems/Thm_LarsenShiftedCarmichael_lemma_9_4_residues.lean`.  It is used as a
hypothesis of the core theorems and instantiated at the end. -/

def Res94 : Prop :=
  ∀ (q : ℕ) (_ : 0 < q) (a : ℤ) (_ : Int.gcd a q = 1)
    (_ : ∃ n : ℤ, n ≡ a [ZMOD q] ∧ (n ≡ 1 [ZMOD 12] ∨ n ≡ 11 [ZMOD 12])),
    ∃ k : ℕ, (k = 2 ∨ k = 3) ∧ ∃ as : Fin k → ℤ,
      (∀ i, Int.gcd (as i) (Nat.lcm q 4) = 1 ∧ as i ≡ 3 [ZMOD 4] ∧
        ∀ ℓ ∈ q.primeFactors, ℓ ≠ 2 → ¬ (ℓ : ℤ) ∣ as i - 1) ∧
      (∏ i, as i) ≡ a [ZMOD q]

lemma lcm_four {Q : ℕ} (h : 4 ∣ Q) : Nat.lcm Q 4 = Q :=
  Nat.dvd_antisymm (Nat.lcm_dvd dvd_rfl h) (Nat.dvd_lcm_left _ _)

/-- (R★) for the class of `t` modulo `Q`, from Lemma 7.7 (`lemma_9_4_residues`). -/
lemma rstar_of_res94 (h94 : Res94) {Q t : ℕ} (hQ : 0 < Q) (h4Q : 4 ∣ Q) (htQ : Nat.Coprime t Q)
    (ht12 : t % 12 = 1 ∨ t % 12 = 11) : PW.RStar Q (t : ℤ) := by
  obtain ⟨k, hk, as, has, hprod⟩ := h94 Q hQ (t : ℤ) (by rw [Int.gcd_natCast_natCast]; exact htQ)
    ⟨(t : ℤ), Int.ModEq.refl _, by
      rcases ht12 with h | h
      · left; simp only [Int.ModEq]; omega
      · right; simp only [Int.ModEq]; omega⟩
  refine ⟨k, as, by omega, fun i => ⟨?_, (has i).2.1, ?_⟩, hprod⟩
  · have := (has i).1
    rwa [lcm_four h4Q] at this
  · intro ℓ hℓ hℓ2 hℓQ hcon
    apply (has i).2.2 ℓ (Nat.mem_primeFactors.mpr ⟨hℓ, hℓQ, hQ.ne'⟩) hℓ2
    have := (Int.modEq_iff_dvd).mp hcon.symm
    simpa using this

lemma fact_mul3 {G P N p : ℕ} (hG : G ≠ 0) (hP : P ≠ 0) (hN : N ≠ 0) :
    (G * P * N).factorization p = G.factorization p + P.factorization p + N.factorization p := by
  rw [Nat.factorization_mul (Nat.mul_ne_zero hG hP) hN, Nat.factorization_mul hG hP]
  simp [Finsupp.add_apply]

lemma fermat_pow {a p n : ℕ} (hp : p.Prime) (hpa : ¬ p ∣ a) (hn : 1 ≤ n) (hd : p - 1 ∣ n - 1) :
    a ^ (n - 1) ≡ 1 [MOD p ^ 1] := by
  have hcop : Nat.Coprime a p := ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpa).symm
  obtain ⟨t, ht⟩ := hd
  rw [ht, pow_mul, pow_one]
  have := (Nat.ModEq.pow_totient hcop)
  rw [Nat.totient_prime hp] at this
  simpa using this.pow t

end PW2a

/- ===== part C2_pseudo ===== -/

namespace PW2a

lemma not_dvd_of_coprime' {x y p : ℕ} (h : Nat.Coprime x y) (hp : p.Prime) (h1 : p ∣ x) : ¬ p ∣ y := by
  intro h2
  have := Nat.dvd_gcd h1 h2
  rw [h.gcd_eq_one] at this
  exact hp.one_lt.ne' (Nat.dvd_one.mp this)

lemma fact_one_of_sqf {P p : ℕ} (hP : Squarefree P) (hp : p.Prime) (hpP : p ∣ P) :
    P.factorization p = 1 := by
  have h1 : P.factorization p ≤ 1 := Squarefree.natFactorization_le_one p hP
  have h2 : 0 < P.factorization p := hp.factorization_pos_of_dvd hP.ne_zero hpP
  omega

/-- The local verification that `G P N` is a base-`a` pseudoprime (the paper, Theorem 8.1, Step 4). -/
lemma pseudo_triple {a G P N : ℕ} (ha : 2 ≤ a) (hG : 0 < G) (hP : 1 < P) (hN : 0 < N)
    (hPnp : ¬ P.Prime) (hGP : Nat.Coprime G P) (hNGP : Nat.Coprime N (G * P))
    (hPsq : Squarefree P) (hNsq : Squarefree N)
    (hcpG : a ^ (G * P * N - 1) ≡ 1 [MOD coprimePart a G]) (hcg : G / coprimePart a G ∣ a)
    (hPd : ∀ p ∈ P.primeFactors, p - 1 ∣ G * P * N - 1)
    (hNd : ∀ p ∈ N.primeFactors, p - 1 ∣ G * P * N - 1) :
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
      · -- p ∣ G
        have hpP : ¬ p ∣ P := not_dvd_of_coprime' hGP hp hpG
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
      · -- p ∣ P
        have hpG : ¬ p ∣ G := fun h => not_dvd_of_coprime' hGP hp h hpP
        have hpN : ¬ p ∣ N := not_dvd_of_coprime' hNGP.symm hp (dvd_mul_of_dvd_right hpP G)
        have hv : (G * P * N).factorization p = 1 := by
          rw [hfact, Nat.factorization_eq_zero_of_not_dvd hpG, Nat.factorization_eq_zero_of_not_dvd hpN,
            fact_one_of_sqf hPsq hp hpP]
        rw [hv]
        refine ⟨fun hpa => ?_, fun hpa => hpa_one hpa⟩
        exact fermat_pow hp hpa hn1 (hPd p (Nat.mem_primeFactors.mpr ⟨hp, hpP, by omega⟩))
    · -- p ∣ N
      have hpGP : ¬ p ∣ G * P := not_dvd_of_coprime' hNGP hp hpN
      have hpG : ¬ p ∣ G := fun h => hpGP (dvd_mul_of_dvd_left h P)
      have hpP : ¬ p ∣ P := fun h => hpGP (dvd_mul_of_dvd_right h G)
      have hv : (G * P * N).factorization p = 1 := by
        rw [hfact, Nat.factorization_eq_zero_of_not_dvd hpG, Nat.factorization_eq_zero_of_not_dvd hpP,
          fact_one_of_sqf hNsq hp hpN]
      rw [hv]
      refine ⟨fun hpa => ?_, fun hpa => hpa_one hpa⟩
      exact fermat_pow hp hpa hn1 (hNd p (Nat.mem_primeFactors.mpr ⟨hp, hpN, by omega⟩))

end PW2a

/- ===== part C3_data ===== -/

namespace PW2a

/-- Steps 2 and 3 of the paper, Theorem 8.2 (the multiplier `P` of Lemma 7.8 and the seed parameters), and the
verification of Step 4 for a seed `N`. -/
lemma core_data (h78 : PW.Lemma78Trivial) (h94 : Res94)
    {a M R G t : ℕ} (ha : 2 ≤ a) (hM : 0 < M) (hG0 : 0 < G) (hGodd : Odd G) (hGM : G ∣ M) (hGR : G ∣ R)
    (ht : t ≡ R / G [MOD M / G]) (htc : Nat.Coprime t (M / G))
    (htl : G * t ≡ 1 [MOD ell a (coprimePart a G)]) (ht12 : t % 12 = 1 ∨ t % 12 = 11)
    (hcg : G / coprimePart a G ∣ a) :
    ∃ (P q0 : ℕ) (a0 : ℤ) (ℓ0 : ℕ), 0 < G * P ∧ Odd (G * P) ∧ 0 < q0 ∧ Even q0 ∧ Int.gcd a0 q0 = 1 ∧
      Int.gcd (a0 - 1) q0 = 2 ∧ 0 < ℓ0 ∧
      ∀ N : ℕ, Squarefree N → Nat.Coprime N (2 * (G * P) * q0) → N.primeFactors.card ≡ 2 [MOD ℓ0] →
        (∀ p ∈ N.primeFactors, (p : ℤ) ≡ a0 [ZMOD q0] ∧ ((p : ℤ) - 1) ∣ ((G * P : ℕ) : ℤ) * N - 1) →
        G * P * N ≡ R [MOD M] ∧ Odd (G * P * N) ∧ IsPseudoprime a (G * P * N) := by
  classical
  set cpG := coprimePart a G with hcpG
  set ℓ := ell a cpG with hℓdef
  have hcpG0 : cpG ≠ 0 := (cp_pos hG0.ne').ne'
  have hcpGcop : Nat.Coprime a cpG := (cp_dvd_self hG0.ne').2.symm
  have hℓ0 : ℓ ≠ 0 := ell_ne_zero hcpG0 hcpGcop
  set A := M / G with hA
  have hMA : G * A = M := Nat.mul_div_cancel' hGM
  have hA0 : A ≠ 0 := by intro h; rw [h] at hMA; omega
  set Q := Nat.lcm (Nat.lcm A ℓ) 4 with hQ
  have hQ0 : Q ≠ 0 := Nat.lcm_ne_zero (Nat.lcm_ne_zero hA0 hℓ0) (by norm_num)
  have h4Q : 4 ∣ Q := Nat.dvd_lcm_right _ _
  have hAQ : A ∣ Q := (Nat.dvd_lcm_left A ℓ).trans (Nat.dvd_lcm_left _ _)
  have hℓQ : ℓ ∣ Q := (Nat.dvd_lcm_right A ℓ).trans (Nat.dvd_lcm_left _ _)
  obtain ⟨hGℓ, htℓ⟩ := coprime_of_mul_modEq_one htl
  have ht2 : Nat.Coprime t 4 := by
    have h1 : t % 2 = 1 := by omega
    have h2 : Nat.Coprime t 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr h1)
    simpa using Nat.Coprime.pow_right 2 h2
  have htQ : Nat.Coprime t Q := coprime_lcm (coprime_lcm htc htℓ) ht2
  have hR : PW.RStar Q (t : ℤ) := rstar_of_res94 h94 (Nat.pos_of_ne_zero hQ0) h4Q htQ ht12
  obtain ⟨P, hPsq, hPodd, hPQ, hPcard, hPp, hLodd, hLQ, hLGP, hPinv, hPsquare⟩ :=
    h78 Q (t : ℤ) G (Nat.pos_of_ne_zero hQ0) h4Q (by rw [Int.gcd_natCast_natCast]; exact htQ) hG0 hGodd hR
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
    (hPp k (Nat.mem_primeFactors.mpr ⟨hk, hkP, hPpos.ne'⟩)).2 hkG)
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
  -- the square root modulo L'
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
  have hQL : Nat.Coprime Q L' := hLQ.symm
  obtain ⟨a0n, ha0Q, ha0L⟩ := Nat.chineseRemainder hQL (Q - 1) s'
  set q0 := Q * L' with hq0
  have hq0pos : 0 < q0 := Nat.pos_of_ne_zero (Nat.mul_ne_zero hQ0 hL'0)
  have hQq0 : Q ∣ q0 := Dvd.intro _ rfl
  have hLq0 : L' ∣ q0 := Dvd.intro_left _ rfl
  have ha0Qz : (a0n : ℤ) ≡ -1 [ZMOD Q] := by
    have h1 : (a0n : ℤ) ≡ ((Q - 1 : ℕ) : ℤ) [ZMOD Q] := Int.natCast_modEq_iff.mpr ha0Q
    have h2 : ((Q - 1 : ℕ) : ℤ) = (Q : ℤ) - 1 := by
      have : 1 ≤ Q := Nat.one_le_iff_ne_zero.mpr hQ0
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
  refine ⟨P, q0, (a0n : ℤ), Nat.totient q0, Nat.mul_pos hG0 hPpos, hGodd.mul hPodd, hq0pos, ?_, hg1, hg2,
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
  have hnodd : Odd (G * P * N) := (hGodd.mul hPodd).mul hNodd
  have hnL' : G * P * N ≡ 1 [MOD L'] := by
    have : G * P * N = N * (G * P) := by ring
    rw [this]; exact hNL
  refine ⟨?_, hnodd, ?_⟩
  · have h1 : P * N ≡ t [MOD A] := hPN_Q.of_dvd hAQ
    have h2 : P * N ≡ R / G [MOD A] := h1.trans ht
    have h3 := h2.mul_left' G
    rw [hMA, Nat.mul_div_cancel' hGR] at h3
    calc G * P * N = G * (P * N) := by ring
      _ ≡ R [MOD M] := h3
  · have hnℓ : G * P * N ≡ 1 [MOD ℓ] := by
      calc G * P * N = G * (P * N) := by ring
        _ ≡ G * t [MOD ℓ] := (hPN_Q.of_dvd hℓQ).mul_left G
        _ ≡ 1 [MOD ℓ] := htl
    have hcpG' : a ^ (G * P * N - 1) ≡ 1 [MOD cpG] :=
      ell_dvd_iff.mp ((Nat.modEq_iff_dvd' hn1).mp hnℓ.symm)
    have hev : 2 ∣ G * P * N - 1 := by
      obtain ⟨k, hk⟩ := hnodd
      omega
    apply pseudo_triple ha hG0 hP1 hN0 hPnp hGP hNGP hPsq hNsq hcpG' hcg
    · intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hpP := Nat.dvd_of_mem_primeFactors hp
      have hp4 := (hPp p hp).1
      have hdv := carLam_dvd hpp hpP hPpos.ne'
      obtain ⟨u, hu⟩ : ∃ u, p - 1 = 2 * u := ⟨(p - 1) / 2, by omega⟩
      have huodd : Odd u := ⟨(u - 1) / 2, by omega⟩
      have h2cL : 2 ∣ PW.carmichaelLambda P := (Dvd.intro u hu.symm : 2 ∣ p - 1).trans hdv
      have hcL : PW.carmichaelLambda P = 2 * L' := by
        rw [hL']; exact (Nat.mul_div_cancel' h2cL).symm
      have hu1 : u ∣ L' := by
        rw [hu, hcL] at hdv
        exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) hdv
      have hu2 : u ∣ G * P * N - 1 := hu1.trans ((Nat.modEq_iff_dvd' hn1).mp hnL'.symm)
      rw [hu]
      exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.coprime_two_left.mpr huodd) hev hu2
    · intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hdv := (hNp p hp).2
      have : ((p - 1 : ℕ) : ℤ) ∣ ((G * P * N - 1 : ℕ) : ℤ) := by
        push_cast [Nat.cast_sub hpp.one_le, Nat.cast_sub hn1]
        simpa [mul_assoc] using hdv
      exact_mod_cast this

end PW2a

/- ===== part C4_core ===== -/

namespace PW2a

lemma eM_odd' {m : ℕ} (hodd : Odd m) : PW.eM m = 1 := by
  unfold PW.eM
  rw [Nat.gcd_comm, Nat.gcd_rec]
  simp [Nat.odd_iff.mp hodd]

/-- The core of Theorem 1.7 for the odd classes (the paper, Theorem 8.2, Steps 2 to 4), for a class `R mod M`
given through a divisor `G` of `M` and `R` (odd, with `G / G_a ∣ a`) and a representative `t`, `≡ ±1 mod 12`,
of the class `R/G mod M/G` and `(G)⁻¹ mod ℓ_a(G_a)`.  It uses Proposition 7.4 for the odd modulus `G P`
(`h74`), Lemma 7.8 with the trivial character (`h78`) and Lemma 7.7 with `a = 1` (`h94`). -/
theorem core (h74 : PW.Prop74Odd) (h78 : PW.Lemma78Trivial) (h94 : Res94)
    {a M R G t : ℕ} (ha : 2 ≤ a) (hM : 0 < M) (hG0 : 0 < G) (hGodd : Odd G) (hGM : G ∣ M) (hGR : G ∣ R)
    (ht : t ≡ R / G [MOD M / G]) (htc : Nat.Coprime t (M / G))
    (htl : G * t ≡ 1 [MOD ell a (coprimePart a G)]) (ht12 : t % 12 = 1 ∨ t % 12 = 11)
    (hcg : G / coprimePart a G ∣ a) (ε : ℝ) (hε : 0 < ε) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      x ^ ((1 : ℝ) / 108 - ε) <
        ({n : ℕ | (n : ℝ) ≤ x ∧ n ≡ R [MOD M] ∧ Odd n ∧ IsPseudoprime a n}.ncard : ℝ) := by
  obtain ⟨P, q0, a0, ℓ0, hm0, hmodd, hq0, hq0e, hg1, hg2, hℓ0, hmain⟩ :=
    core_data h78 h94 ha hM hG0 hGodd hGM hGR ht htc htl ht12 hcg
  set m : ℕ := G * P with hm
  have hm1 : 0 < m := hm0
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm1
  set ε₀ : ℝ := min ε (1 / 216) with hε₀
  have hε₀pos : 0 < ε₀ := lt_min hε (by norm_num)
  have hε₀le : ε₀ ≤ ε := min_le_left _ _
  have hε₀le' : ε₀ ≤ 1 / 216 := min_le_right _ _
  obtain ⟨X₁, hX₁⟩ := h74 m q0 a0 ℓ0 hm1 hmodd hq0 hq0e hg1 hg2 hℓ0 (ε₀ / 2) (by positivity)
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
  set T : Set ℕ := {n : ℕ | (n : ℝ) ≤ x ∧ n ≡ R [MOD M] ∧ Odd n ∧ IsPseudoprime a n} with hT
  have hfin : T.Finite :=
    (Set.finite_Iic ⌊x⌋₊).subset (fun n hn => Nat.le_floor hn.1)
  have := Set.ncard_le_ncard_of_injOn (fun N : ℕ => m * N) (t := T)
    (s := PW.Seeds74 m q0 a0 ℓ0 (x / m)) ?_ ?_ hfin
  · exact_mod_cast this
  · rintro N ⟨hNsq, hNx, hNc, hNω, hNp⟩
    have hNp' : ∀ p ∈ N.primeFactors, (p : ℤ) ≡ a0 [ZMOD q0] ∧ (p : ℤ) - 1 ∣ (m : ℤ) * N - 1 := by
      intro p hp
      obtain ⟨h1, h2⟩ := hNp p hp
      refine ⟨h1, ?_⟩
      rw [eM_odd' hmodd] at h2
      simpa using h2
    obtain ⟨h1, h2, h3⟩ := hmain N hNsq hNc hNω hNp'
    refine ⟨?_, h1, h2, h3⟩
    have : (m : ℝ) * N ≤ x := by
      have := (le_div_iff₀ hmR).mp hNx
      linarith
    push_cast
    exact this
  · intro N₁ _ N₂ _ h
    exact Nat.eq_of_mul_eq_mul_left hm1 h

end PW2a

/- ===== part D1_pm12 ===== -/

namespace PW2a

/-! ### Step 1 of the paper, Theorems 8.1 and 8.2: when does the class of `α` contain an integer `≡ ±1 (mod 12)`? -/

lemma exists_pm12 (d α : ℕ) (hd : d ∣ 12) (h2 : 2 ∣ d → α % 2 = 1) (h3 : 3 ∣ d → α % 3 ≠ 0)
    (h12 : d = 12 → α % 12 = 1 ∨ α % 12 = 11) :
    ∃ c, (c = 1 ∨ c = 11) ∧ α ≡ c [MOD d] := by
  have hd12 : d ≤ 12 := Nat.le_of_dvd (by norm_num) hd
  by_cases h1 : α ≡ 1 [MOD d]
  · exact ⟨1, Or.inl rfl, h1⟩
  · refine ⟨11, Or.inr rfl, ?_⟩
    unfold Nat.ModEq at h1 ⊢
    interval_cases d <;> omega

lemma pm12_of_not (α q : ℕ) (hq : q ≠ 0) (hαq : Nat.Coprime α q)
    (h : ¬ ∃ t, t ≡ α [MOD q] ∧ (t % 12 = 1 ∨ t % 12 = 11)) :
    12 ∣ q ∧ (α % 12 = 5 ∨ α % 12 = 7) := by
  by_contra hcon
  apply h
  have hd : Nat.gcd q 12 ∣ 12 := Nat.gcd_dvd_right _ _
  have hαd : Nat.Coprime α (Nat.gcd q 12) := Nat.Coprime.coprime_dvd_right (Nat.gcd_dvd_left q 12) hαq
  have hdq : Nat.gcd q 12 ∣ q := Nat.gcd_dvd_left _ _
  have h2 : 2 ∣ Nat.gcd q 12 → α % 2 = 1 := by
    intro h2
    have : Nat.Coprime α 2 := Nat.Coprime.coprime_dvd_right h2 hαd
    have := Nat.coprime_two_right.mp this
    exact Nat.odd_iff.mp this
  have h3 : 3 ∣ Nat.gcd q 12 → α % 3 ≠ 0 := by
    intro h3 h0
    have : Nat.Coprime α 3 := Nat.Coprime.coprime_dvd_right h3 hαd
    have h3' : 3 ∣ α := by omega
    have := Nat.Coprime.eq_one_of_dvd this.symm h3'
    omega
  have h12 : Nat.gcd q 12 = 12 → α % 12 = 1 ∨ α % 12 = 11 := by
    intro h12
    have h12q : 12 ∣ q := by rw [← h12]; exact hdq
    have h2' := h2 (by rw [h12]; norm_num)
    have h3' := h3 (by rw [h12]; norm_num)
    have : ¬ (α % 12 = 5 ∨ α % 12 = 7) := fun h => hcon ⟨h12q, h⟩
    omega
  obtain ⟨c, hc, hαc⟩ := exists_pm12 _ α hd h2 h3 h12
  obtain ⟨t, ht1, ht2⟩ := Nat.chineseRemainder' hαc
  refine ⟨t, ht1, ?_⟩
  have : t % 12 = c % 12 := ht2
  omega

end PW2a

/- ===== part D2_auxprimes ===== -/

namespace PW2a

/-- The order of `a` modulo the prime `p₀` divides `Z - 1` when `k ∣ Z - 1`, `Z` odd and `ℓ_a(p₀) ∈ {k, 2k}`. -/
lemma pow_modEq_of_ord {a k p Z : ℕ} (hp : p.Prime) (hk : k.Prime) (hk5 : 5 ≤ k) (hZ : 1 ≤ Z)
    (hodd : Odd Z) (hkZ : k ∣ Z - 1)
    (hord : orderOf (a : ZMod p) = k ∨ orderOf (a : ZMod p) = 2 * k) : a ^ (Z - 1) ≡ 1 [MOD p] := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h2 : 2 ∣ Z - 1 := by
    obtain ⟨j, hj⟩ := hodd
    omega
  have hd : orderOf (a : ZMod p) ∣ Z - 1 := by
    rcases hord with h | h
    · rw [h]; exact hkZ
    · rw [h]
      exact Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes Nat.prime_two hk).mpr (by omega)) h2 hkZ
  have h1 : (a : ZMod p) ^ (Z - 1) = 1 := orderOf_dvd_iff_pow_eq_one.mp hd
  have : ((a ^ (Z - 1) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using h1
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp this

lemma coprime_of_le {x k : ℕ} (hk : k.Prime) (hx : 0 < x) (hxk : x < k) : Nat.Coprime x k :=
  ((Nat.Prime.coprime_iff_not_dvd hk).mpr (fun h => absurd (Nat.le_of_dvd hx h) (by omega))).symm

/-- The auxiliary primes of Step 1 (the paper, Theorems 8.1 and 8.2), from Lemma 7.9' (the notes on existence) in place of
Chebotarev's theorem: `D ≡ α₁₂ (mod 12)`, a product of one or two primes, and a modulus `L`, such that
`a ^ (Z - 1) ≡ 1 (mod D)` whenever `Z` is odd and `L ∣ Z - 1`. -/
lemma aux_primes {b e a W α12 : ℕ} (hb : 2 ≤ b) (he : 0 < e) (ha : a = b ^ e) (hb12 : b % 12 ≠ 0)
    (hW : 0 < W) (hα : α12 = 5 ∨ α12 = 7) :
    ∃ D L : ℕ, 0 < D ∧ Odd D ∧ D % 12 = α12 ∧ Nat.Coprime D a ∧ (∀ x, x ∣ W → Nat.Coprime x D) ∧
      0 < L ∧ Odd L ∧ (∀ x, x ∣ W → Nat.Coprime x L) ∧ Nat.Coprime D L ∧
      (∀ Z : ℕ, 1 ≤ Z → Odd Z → L ∣ Z - 1 → a ^ (Z - 1) ≡ 1 [MOD D]) := by
  obtain ⟨k, p0, hk, hp0, hkN, hk5, hp0_12, hp0k, hp0a, hord, -⟩ :=
    lemma79Prime b e a (W + a + 12) hb he ha hb12
  have hkW : W < k := by omega
  have hka : a < k := by omega
  have hp0k' : k < p0 := lt_of_mod_eq_one hp0.two_le hp0k
  have ha0 : 0 < a := by rw [ha]; positivity
  have hkodd : Odd k := hk.odd_of_ne_two (by omega)
  have hxpos : ∀ x, x ∣ W → 0 < x := fun x hx => Nat.pos_of_dvd_of_pos hx hW
  have hcopk : ∀ x, x ∣ W → Nat.Coprime x k := fun x hx =>
    coprime_of_le hk (hxpos x hx) (lt_of_le_of_lt (Nat.le_of_dvd hW hx) hkW)
  have hcopp0 : ∀ x, x ∣ W → Nat.Coprime x p0 := fun x hx =>
    coprime_of_le hp0 (hxpos x hx) (lt_of_le_of_lt (Nat.le_of_dvd hW hx) (by omega))
  have hp0odd : Odd p0 := Nat.odd_iff.mpr (by omega)
  have hp0a' : Nat.Coprime p0 a :=
    (Nat.Prime.coprime_iff_not_dvd hp0).mpr (fun h => hp0a (dvd_mul_of_dvd_right h 6))
  have hkp0 : Nat.Coprime p0 k := by
    unfold Nat.Coprime
    rw [Nat.gcd_comm, Nat.gcd_rec, hp0k]
    simp
  have hordmod : ∀ Z : ℕ, 1 ≤ Z → Odd Z → k ∣ Z - 1 → a ^ (Z - 1) ≡ 1 [MOD p0] :=
    fun Z hZ hodd hkZ => pow_modEq_of_ord hp0 hk hk5 hZ hodd hkZ hord
  by_cases hcase : p0 % 12 = α12
  · refine ⟨p0, k, hp0.pos, hp0odd, hcase, hp0a', hcopp0, hk.pos, hkodd, hcopk, hkp0, ?_⟩
    intro Z hZ hodd hkZ
    exact hordmod Z hZ hodd hkZ
  · -- D = p0 * p1
    set M' : ℕ := 12 * W * p0 with hM'
    have hM'0 : M' ≠ 0 := (Nat.mul_pos (Nat.mul_pos (by norm_num) hW) hp0.pos).ne'
    have hM'cop : Nat.Coprime (M' - 1) M' := by
      obtain ⟨c, hc⟩ : ∃ c, M' = c + 1 := ⟨M' - 1, by omega⟩
      rw [hc]; simp
    obtain ⟨p1, hp1gt, hp1, hp1mod⟩ :=
      Nat.forall_exists_prime_gt_and_modEq (p0 + a + W) hM'0 hM'cop
    have hM'dvd : M' ∣ p1 + 1 := by
      have h1 : p1 + 1 ≡ M' - 1 + 1 [MOD M'] := hp1mod.add_right 1
      have h2 : M' - 1 + 1 = M' := by
        have : 1 ≤ M' := Nat.one_le_iff_ne_zero.mpr hM'0
        omega
      rw [h2] at h1
      exact (Nat.modEq_zero_iff_dvd).mp (h1.trans ((Nat.modEq_zero_iff_dvd).mpr dvd_rfl))
    have h12M' : 12 ∣ M' := ⟨W * p0, by rw [hM']; ring⟩
    have hWM' : W ∣ M' := ⟨12 * p0, by rw [hM']; ring⟩
    have hp0M' : p0 ∣ M' := ⟨12 * W, by rw [hM']; ring⟩
    have hp1_12 : p1 % 12 = 11 := by
      have : 12 ∣ p1 + 1 := h12M'.trans hM'dvd
      omega
    have hp1p0 : p0 < p1 := by omega
    have hp1odd : Odd p1 := Nat.odd_iff.mpr (by omega)
    set E : ℕ := (p1 - 1) / 2 with hE
    have hE2 : p1 - 1 = 2 * E := by omega
    have hEodd : Odd E := Nat.odd_iff.mpr (by omega)
    have hE0 : 0 < E := by omega
    have hEM : ∀ q : ℕ, q.Prime → q ∣ E → q ∣ M' → False := by
      intro q hq hqE hqM
      have h1 : q ∣ p1 - 1 := hE2 ▸ dvd_mul_of_dvd_right hqE 2
      have h2 : q ∣ p1 + 1 := hqM.trans hM'dvd
      have h3 : q ∣ (p1 + 1) - (p1 - 1) := Nat.dvd_sub h2 h1
      have h4 : (p1 + 1) - (p1 - 1) = 2 := by omega
      rw [h4] at h3
      have : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h3
      subst this
      have := Nat.odd_iff.mp hEodd
      omega
    have hcopE : ∀ x, x ∣ M' → Nat.Coprime x E := fun x hx =>
      Nat.coprime_of_dvd (fun q hq hqx hqE => hEM q hq hqE (hqx.trans hx))
    have hp1a : Nat.Coprime p1 a := (coprime_of_le hp1 ha0 (by omega)).symm
    have hp1a' : ¬ p1 ∣ a := fun h => by
      have := Nat.le_of_dvd ha0 h
      omega
    have hcopp1 : ∀ x, x ∣ W → Nat.Coprime x p1 := fun x hx =>
      coprime_of_le hp1 (hxpos x hx) (lt_of_le_of_lt (Nat.le_of_dvd hW hx) (by omega))
    have hco01 : Nat.Coprime p0 p1 := (Nat.coprime_primes hp0 hp1).mpr (by omega)
    have hp1k : Nat.Coprime p1 k := (Nat.coprime_primes hp1 hk).mpr (by omega)
    have hEp1 : E < p1 := by omega
    have hp1E : Nat.Coprime p1 E := (coprime_of_le hp1 hE0 hEp1).symm
    refine ⟨p0 * p1, k * E, Nat.mul_pos hp0.pos hp1.pos, hp0odd.mul hp1odd, ?_,
      Nat.Coprime.mul_left hp0a' hp1a, fun x hx => Nat.Coprime.mul_right (hcopp0 x hx) (hcopp1 x hx),
      Nat.mul_pos hk.pos hE0, hkodd.mul hEodd,
      fun x hx => Nat.Coprime.mul_right (hcopk x hx) (hcopE x (hx.trans hWM')),
      Nat.Coprime.mul_left (Nat.Coprime.mul_right hkp0 (hcopE p0 hp0M'))
        (Nat.Coprime.mul_right hp1k hp1E), ?_⟩
    · have hmul : (p0 * p1) % 12 = ((p0 % 12) * (p1 % 12)) % 12 := Nat.mul_mod _ _ _
      rw [hmul, hp1_12]
      omega
    · intro Z hZ hodd hLZ
      have hkZ : k ∣ Z - 1 := (Dvd.intro _ rfl : k ∣ k * E).trans hLZ
      have hEZ : E ∣ Z - 1 := (Dvd.intro_left _ rfl : E ∣ k * E).trans hLZ
      have h0 := hordmod Z hZ hodd hkZ
      have h2 : 2 ∣ Z - 1 := by
        obtain ⟨j, hj⟩ := hodd
        omega
      have h1 : a ^ (Z - 1) ≡ 1 [MOD p1] := by
        have := fermat_pow (a := a) hp1 hp1a' hZ (by
          rw [hE2]
          exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.coprime_two_left.mpr hEodd) h2 hEZ)
        simpa using this
      exact (Nat.modEq_and_modEq_iff_modEq_mul hco01).mp ⟨h0, h1⟩

end PW2a

/- ===== part D3_alpha ===== -/

namespace PW2a

/-- What the core theorem needs (`PW2a.core`): a modulus `M` multiple of `m`, a class `R` with `R ≡ r (mod m)`,
an odd divisor `G` of `M` and `R`, and a representative `t ≡ ±1 (mod 12)` of the class of `R / G` modulo `M / G`
that is the inverse of `G` modulo `ℓ_a(G_a)`. -/
def Reduc (a r m : ℕ) : Prop :=
  ∃ M R G t : ℕ, 0 < M ∧ m ∣ M ∧ R ≡ r [MOD m] ∧ 0 < G ∧ Odd G ∧ G ∣ M ∧ G ∣ R ∧
    t ≡ R / G [MOD M / G] ∧ Nat.Coprime t (M / G) ∧ G * t ≡ 1 [MOD ell a (coprimePart a G)] ∧
    (t % 12 = 1 ∨ t % 12 = 11) ∧ G / coprimePart a G ∣ a

lemma coprime_g_ell' {a ρ M : ℕ} (hH : CondH a ρ M) :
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

/-- The class of `r / g` modulo `m / g` and of `g⁻¹` modulo `ℓ_a(g_a)` (the paper, Theorem 8.1, Step 0). -/
lemma exists_alpha {a r m : ℕ} (hm : 0 < m) (hH : CondH a r m) :
    ∃ α : ℕ, α ≡ r / Nat.gcd r m [MOD m / Nat.gcd r m] ∧
      Nat.gcd r m * α ≡ 1 [MOD ell a (coprimePart a (Nat.gcd r m))] ∧
      Nat.Coprime α (m / Nat.gcd r m) ∧ Nat.Coprime α (ell a (coprimePart a (Nat.gcd r m))) := by
  have hcop := coprime_g_ell' hH
  have hgm : Nat.gcd r m ∣ m := Nat.gcd_dvd_right r m
  have hgr : Nat.gcd r m ∣ r := Nat.gcd_dvd_left r m
  have hg0 : 0 < Nat.gcd r m := Nat.gcd_pos_of_pos_right r hm
  have hrm : Nat.Coprime (r / Nat.gcd r m) (m / Nat.gcd r m) := Nat.coprime_div_gcd_div_gcd hg0
  have hcpne : coprimePart a (Nat.gcd r m) ≠ 0 := (cp_pos hg0.ne').ne'
  have hcpc : Nat.Coprime a (coprimePart a (Nat.gcd r m)) := (cp_dvd_self hg0.ne').2.symm
  have hℓ0 : ell a (coprimePart a (Nat.gcd r m)) ≠ 0 := ell_ne_zero hcpne hcpc
  unfold CondH at hH
  generalize hℓ : ell a (coprimePart a (Nat.gcd r m)) = ℓ at *
  generalize hg : Nat.gcd r m = g at *
  obtain ⟨y, hy⟩ := exists_inv hcop
  have hmg0 : m / g ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (by omega)) hgm) hg0).ne'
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
  obtain ⟨N, hN0, hN1, hN2, -⟩ :=
    exists_N hmg0 hℓ0 (Nat.one_ne_zero) hcomp hrm (coprime_of_mul_modEq_one hy).2
  refine ⟨N, hN1, ?_, ?_, ?_⟩
  · exact (hN2.mul_left g).trans hy
  · unfold Nat.Coprime; rw [hN1.gcd_eq]; exact hrm
  · unfold Nat.Coprime; rw [hN2.gcd_eq]; exact (coprime_of_mul_modEq_one hy).2

end PW2a

/- ===== part D4_reduc ===== -/

namespace PW2a

/-- The reduction of an odd class `r mod m` satisfying (i) and (ii) to the hypotheses of the core theorem
(the paper, Theorems 8.1 and 8.2, Steps 0 and 1, with Lemma 7.9' in place of Lemma 7.9). -/
lemma reduc {a r m : ℕ} (ha : 2 ≤ a) (hm : 0 < m) (hcov : OddCovered a) (hodd : Odd (Nat.gcd r m))
    (hH : CondH a r m) (hG : CondG a r m) : Reduc a r m := by
  obtain ⟨b, e, hb, he, hbe, hb12⟩ := hcov
  obtain ⟨α, hα1, hα2, hαA, hαℓ⟩ := exists_alpha hm hH
  have hg0 : 0 < Nat.gcd r m := Nat.gcd_pos_of_pos_right r hm
  have hgm : Nat.gcd r m ∣ m := Nat.gcd_dvd_right r m
  have hgr : Nat.gcd r m ∣ r := Nat.gcd_dvd_left r m
  have hrA : Nat.Coprime (r / Nat.gcd r m) (m / Nat.gcd r m) := Nat.coprime_div_gcd_div_gcd hg0
  have hcpne : coprimePart a (Nat.gcd r m) ≠ 0 := (cp_pos hg0.ne').ne'
  have hcpc : Nat.Coprime a (coprimePart a (Nat.gcd r m)) := (cp_dvd_self hg0.ne').2.symm
  have hℓ0 : ell a (coprimePart a (Nat.gcd r m)) ≠ 0 := ell_ne_zero hcpne hcpc
  unfold CondG at hG
  generalize hℓ : ell a (coprimePart a (Nat.gcd r m)) = ℓ at *
  clear hH
  generalize hg : Nat.gcd r m = g at *
  have hAm : g * (m / g) = m := Nat.mul_div_cancel' hgm
  have hA0 : m / g ≠ 0 := by intro h; rw [h] at hAm; omega
  set A := m / g with hA
  set q := Nat.lcm A ℓ with hq
  have hq0 : q ≠ 0 := Nat.lcm_ne_zero hA0 hℓ0
  have hAq : A ∣ q := Nat.dvd_lcm_left _ _
  have hℓq : ℓ ∣ q := Nat.dvd_lcm_right _ _
  have hαq : Nat.Coprime α q := coprime_lcm hαA hαℓ
  by_cases hcaseA : ∃ t, t ≡ α [MOD q] ∧ (t % 12 = 1 ∨ t % 12 = 11)
  · obtain ⟨t, htα, ht12⟩ := hcaseA
    refine ⟨m, r, g, t, Nat.pos_of_ne_zero (by omega), dvd_rfl, Nat.ModEq.refl _, hg0, hodd, hgm, hgr,
      ?_, ?_, ?_, ht12, hG⟩
    · exact (htα.of_dvd hAq).trans hα1
    · have : t ≡ α [MOD A] := htα.of_dvd hAq
      unfold Nat.Coprime; rw [this.gcd_eq]; exact hαA
    · rw [hℓ]; exact (((htα.of_dvd hℓq).mul_left g)).trans hα2
  · obtain ⟨h12q, hα12⟩ := pm12_of_not α q hq0 hαq hcaseA
    have hW : 0 < m * g * ℓ := Nat.mul_pos (Nat.mul_pos hm hg0) (Nat.pos_of_ne_zero hℓ0)
    obtain ⟨D, L, hD0, hDodd, hD12, hDa, hDW, hL0, hLodd, hLW, hDL, hDord⟩ :=
      aux_primes hb he hbe.symm hb12 hW (α12 := α % 12) hα12
    have hAW : A ∣ m * g * ℓ := (Nat.div_dvd_of_dvd hgm).trans ⟨g * ℓ, by ring⟩
    have hℓW : ℓ ∣ m * g * ℓ := ⟨m * g, by ring⟩
    have hgW : g ∣ m * g * ℓ := ⟨m * ℓ, by ring⟩
    have hDA : Nat.Coprime D A := (hDW A hAW).symm
    have hDℓ : Nat.Coprime D ℓ := (hDW ℓ hℓW).symm
    have hDg : Nat.Coprime D g := (hDW g hgW).symm
    have hDq : Nat.Coprime D q := coprime_lcm hDA hDℓ
    obtain ⟨Einv, hEinv⟩ := exists_inv hDq
    have hLA : Nat.Coprime A L := hLW A hAW
    have hLℓ : Nat.Coprime ℓ L := hLW ℓ hℓW
    have hLg : Nat.Coprime g L := hLW g hgW
    have hqL : Nat.Coprime q L := (coprime_lcm hLA.symm hLℓ.symm).symm
    have hgD : Nat.Coprime (g * D) L := Nat.Coprime.mul_left hLg hDL
    obtain ⟨t2, ht2⟩ := exists_inv hgD
    obtain ⟨tt, htt1, htt2⟩ := Nat.chineseRemainder hqL (α * Einv) t2
    have hq1 : D * tt ≡ α [MOD q] := by
      calc D * tt ≡ D * (α * Einv) [MOD q] := htt1.mul_left D
        _ = α * (D * Einv) := by ring
        _ ≡ α * 1 [MOD q] := hEinv.mul_left α
        _ = α := mul_one α
    have hqA : D * tt ≡ r / g [MOD A] := (hq1.of_dvd hAq).trans hα1
    have hqℓ : g * (D * tt) ≡ 1 [MOD ℓ] := ((hq1.of_dvd hℓq).mul_left g).trans hα2
    have hL1 : (g * D) * tt ≡ 1 [MOD L] := (htt2.mul_left (g * D)).trans ht2
    have htt12 : tt % 12 = 1 := by
      have h12 : D * tt ≡ α [MOD 12] := hq1.of_dvd h12q
      have hDα : D ≡ α [MOD 12] := by unfold Nat.ModEq; omega
      have h1 : α * tt ≡ α * 1 [MOD 12] := by
        calc α * tt ≡ D * tt [MOD 12] := hDα.symm.mul_right tt
          _ ≡ α [MOD 12] := h12
          _ = α * 1 := (mul_one α).symm
      have hcop12 : Nat.gcd 12 α = 1 := by
        rw [Nat.gcd_rec]
        rcases hα12 with h | h <;> rw [h] <;> norm_num
      have := Nat.ModEq.cancel_left_of_coprime hcop12 h1
      unfold Nat.ModEq at this
      omega
    have hM : m * D / (g * D) = A := Nat.mul_div_mul_right m g hD0
    have hR : g * D * tt / (g * D) = tt := Nat.mul_div_cancel_left tt (Nat.mul_pos hg0 hD0)
    have hZ1 : 1 ≤ g * D * tt := by
      have : tt ≠ 0 := by rintro rfl; simp at htt12
      exact Nat.mul_pos (Nat.mul_pos hg0 hD0) (Nat.pos_of_ne_zero this)
    have hZodd : Odd (g * D * tt) := (hodd.mul hDodd).mul (Nat.odd_iff.mpr (by omega))
    have hcpD : coprimePart a (g * D) = coprimePart a g * D := by
      rw [cp_mul hg0.ne' hD0.ne', cp_of_coprime hD0.ne' hDa]
    refine ⟨m * D, g * D * tt, g * D, tt, Nat.mul_pos hm hD0, dvd_mul_right _ _, ?_, Nat.mul_pos hg0 hD0,
      hodd.mul hDodd, mul_dvd_mul_right hgm D, dvd_mul_right _ _, ?_, ?_, ?_, Or.inl htt12, ?_⟩
    · have h3 := hqA.mul_left' g
      rw [hAm, Nat.mul_div_cancel' hgr] at h3
      calc g * D * tt = g * (D * tt) := by ring
        _ ≡ r [MOD m] := h3
    · rw [hM, hR]
    · rw [hM]
      have h1 : Nat.Coprime (D * tt) A := by
        unfold Nat.Coprime; rw [hqA.gcd_eq]; exact hrA
      exact (Nat.coprime_mul_iff_left.mp h1).2
    · rw [hcpD]
      apply ((Nat.modEq_iff_dvd' hZ1).mpr ?_).symm
      apply ell_dvd_iff.mpr
      have hcopcpD : Nat.Coprime (coprimePart a g) D :=
        Nat.Coprime.coprime_dvd_left (cp_dvd_self (a := a) hg0.ne').1 hDg.symm
      apply (Nat.modEq_and_modEq_iff_modEq_mul hcopcpD).mp
      refine ⟨?_, ?_⟩
      · have hℓZ : ℓ ∣ g * D * tt - 1 :=
          (Nat.modEq_iff_dvd' hZ1).mp (by rw [mul_assoc]; exact hqℓ.symm)
        rw [← hℓ] at hℓZ
        exact ell_dvd_iff.mp hℓZ
      · exact hDord _ hZ1 hZodd ((Nat.modEq_iff_dvd' hZ1).mp hL1.symm)
    · rw [hcpD, Nat.mul_div_mul_right g _ hD0]
      exact hG

end PW2a

/- ===== part D5_theorem ===== -/

namespace PW2a

/-- Theorem 1.7 of the paper for the odd-covered bases, from Proposition 7.4 for odd `m` (`h74`), Lemma 7.8 with the
trivial character (`h78`) and Lemma 7.7 with `a = 1` (`h94`). -/
theorem theorem17Covered_of (h74 : PW.Prop74Odd) (h78 : PW.Lemma78Trivial) (h94 : Res94) :
    Theorem17Covered := by
  intro a r m ha hm hcov hodd hH hG ε hε
  have hodd' : Odd (Nat.gcd r m) := Nat.not_even_iff_odd.mp hodd
  obtain ⟨M, R, G, t, hM, hmM, hRr, hG0, hGodd, hGM, hGR, ht, htc, htl, ht12, hcg⟩ :=
    reduc ha hm hcov hodd' hH hG
  obtain ⟨x₀, hx₀⟩ := core h74 h78 h94 ha hM hG0 hGodd hGM hGR ht htc htl ht12 hcg ε hε
  refine ⟨x₀, fun x hx => ?_⟩
  refine lt_of_lt_of_le (hx₀ x hx) ?_
  set T : Set ℕ := {n : ℕ | (n : ℝ) ≤ x ∧ n ≡ r [MOD m] ∧ Odd n ∧ IsPseudoprime a n} with hT
  have hfin : T.Finite :=
    (Set.finite_Iic ⌊x⌋₊).subset (fun n hn => Nat.le_floor hn.1)
  have hsub : {n : ℕ | (n : ℝ) ≤ x ∧ n ≡ R [MOD M] ∧ Odd n ∧ IsPseudoprime a n} ⊆ T := by
    rintro n ⟨h1, h2, h3, h4⟩
    exact ⟨h1, ((h2.of_dvd hmM).trans hRr), h3, h4⟩
  exact_mod_cast Set.ncard_le_ncard hsub hfin

/-- A set of natural numbers with at least `x^{1/216}` elements below `x`, for all large `x`, is infinite. -/
theorem corollaryOddCovered_of (h : Theorem17Covered) : CorollaryOddCovered := by
  intro a r m ha hm hcov hodd hcond
  obtain ⟨hH, hG, -⟩ := hcond
  by_contra hinf
  have hfin : {n : ℕ | n ≡ r [MOD m] ∧ IsPseudoprime a n}.Finite := Set.not_infinite.mp hinf
  set S : Set ℕ := {n : ℕ | n ≡ r [MOD m] ∧ IsPseudoprime a n} with hS
  obtain ⟨x₀, hx₀⟩ := h a r m ha hm hcov hodd hH hG (1 / 216) (by norm_num)
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 216)).eventually_ge_atTop ((S.ncard : ℝ) + 1))
  set x : ℝ := max x₀ X with hx
  have h1 := hx₀ x (le_max_left _ _)
  have h2 : (S.ncard : ℝ) + 1 ≤ x ^ ((1 : ℝ) / 216) := hX x (le_max_right _ _)
  have h3 : (1 : ℝ) / 108 - 1 / 216 = 1 / 216 := by norm_num
  rw [h3] at h1
  have hsub : {n : ℕ | (n : ℝ) ≤ x ∧ n ≡ r [MOD m] ∧ Odd n ∧ IsPseudoprime a n} ⊆ S :=
    fun n hn => ⟨hn.2.1, hn.2.2.2⟩
  have h4 : ({n : ℕ | (n : ℝ) ≤ x ∧ n ≡ r [MOD m] ∧ Odd n ∧ IsPseudoprime a n}.ncard : ℝ) ≤ S.ncard := by
    exact_mod_cast Set.ncard_le_ncard hsub hfin
  linarith

end PW2a

/- ===== part E1_lemmaC ===== -/

namespace PW2a

/-! ### Lemma C (the notes on existence, section 2.2): `Φ_k(b)` modulo 4 and modulo 3 -/

lemma table12C : ∀ B : ZMod 12, ∀ κ ∈ ({13, 5, 7, 11} : Finset ℕ),
    ((∑ i ∈ Finset.range κ, B ^ i).val % 4 =
      if B.val % 4 = 0 then 1 else if B.val % 4 = 1 then κ % 4 else if B.val % 4 = 2 then 3 else 1) ∧
    ((∑ i ∈ Finset.range κ, B ^ i).val % 3 = if B.val % 3 = 1 then κ % 3 else 1) := by
  decide +kernel

theorem lemmaC : LemmaC := by
  intro k hk hk5 b
  have hk2 : k % 2 = 1 := by
    have := hk.eq_one_or_self_of_dvd 2
    by_contra h
    have h2 : 2 ∣ k := by omega
    rcases this h2 with h | h <;> omega
  have hk3 : k % 3 ≠ 0 := by
    intro h
    have h3 : 3 ∣ k := by omega
    rcases hk.eq_one_or_self_of_dvd 3 h3 with h | h <;> omega
  obtain ⟨κ, hκ, hkmod, hκle⟩ : ∃ κ ∈ ({13, 5, 7, 11} : Finset ℕ), k % 12 = κ % 12 ∧ κ ≤ k := by
    have h12 : k % 12 = 1 ∨ k % 12 = 5 ∨ k % 12 = 7 ∨ k % 12 = 11 := by omega
    rcases h12 with h | h | h | h
    · exact ⟨13, by simp, by omega, by omega⟩
    · exact ⟨5, by simp, by omega, by omega⟩
    · exact ⟨7, by simp, by omega, by omega⟩
    · exact ⟨11, by simp, by omega, by omega⟩
  have hκ2 : 2 ≤ κ := by simp only [Finset.mem_insert, Finset.mem_singleton] at hκ; omega
  have hsum : ∑ i ∈ Finset.range k, (b : ZMod 12) ^ i = ∑ i ∈ Finset.range κ, (b : ZMod 12) ^ i :=
    geom12_congr _ κ k hκ2 hκle hkmod
  have hcast : (((∑ i ∈ Finset.range k, b ^ i : ℤ)) : ZMod 12) =
      ∑ i ∈ Finset.range κ, (b : ZMod 12) ^ i := by
    rw [← hsum]; push_cast; rfl
  have hval := ZMod.val_intCast (n := 12) (∑ i ∈ Finset.range k, b ^ i)
  rw [hcast] at hval
  have hb := ZMod.val_intCast (n := 12) b
  obtain ⟨t4, t3⟩ := table12C (b : ZMod 12) κ hκ
  have hκ' : κ = 13 ∨ κ = 5 ∨ κ = 7 ∨ κ = 11 := by simpa using hκ
  push_cast at hval hb
  constructor
  · by_cases h0 : b % 4 = 0
    · rw [if_pos h0]
      have : (b : ZMod 12).val % 4 = 0 := by omega
      rw [if_pos this] at t4
      omega
    · rw [if_neg h0]
      by_cases h1 : b % 4 = 1
      · rw [if_pos h1]
        have : (b : ZMod 12).val % 4 = 1 := by omega
        rw [if_neg (by omega), if_pos this] at t4
        omega
      · rw [if_neg h1]
        by_cases h2 : b % 4 = 2
        · rw [if_pos h2]
          have : (b : ZMod 12).val % 4 = 2 := by omega
          rw [if_neg (by omega), if_neg (by omega), if_pos this] at t4
          omega
        · rw [if_neg h2]
          have : (b : ZMod 12).val % 4 ≠ 0 ∧ (b : ZMod 12).val % 4 ≠ 1 ∧ (b : ZMod 12).val % 4 ≠ 2 := by omega
          rw [if_neg this.1, if_neg this.2.1, if_neg this.2.2] at t4
          omega
  · by_cases h1 : b % 3 = 1
    · rw [if_pos h1]
      have : (b : ZMod 12).val % 3 = 1 := by omega
      rw [if_pos this] at t3
      omega
    · rw [if_neg h1]
      have : (b : ZMod 12).val % 3 ≠ 1 := by omega
      rw [if_neg this] at t3
      omega

end PW2a

/- ===== part E2_controls ===== -/

namespace PW2a

/-! ### Controls of the statement file -/

lemma cp_2_5 : coprimePart 2 5 = 5 := by decide +kernel
lemma cp_2_3 : coprimePart 2 3 = 3 := by decide +kernel

lemma ell_2_5 : ell 2 5 = 4 := by
  unfold ell
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨by decide +kernel, ?_⟩
  intro m hm hm0
  interval_cases m <;> decide +kernel

lemma ell_2_3 : ell 2 3 = 2 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  unfold ell
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨by decide +kernel, ?_⟩
  intro m hm hm0
  interval_cases m
  decide +kernel

theorem control_341 : Control_341 :=
  ⟨by norm_num, by norm_num, by decide +kernel⟩

theorem control_OddCovered_2 : Control_OddCovered_2 :=
  ⟨2, 1, le_rfl, Nat.one_pos, by norm_num, by norm_num⟩

/-- Only representations `12 = b ^ e` with `b ≥ 2`: `b = 12`, `e = 1` (and `12 % 12 = 0`). -/
theorem control_not_OddCovered_12 : Control_not_OddCovered_12 := by
  rintro ⟨b, e, hb, he, hbe, hb12⟩
  have hb' : b ≤ 12 := by
    calc b = b ^ 1 := (pow_one b).symm
      _ ≤ b ^ e := Nat.pow_le_pow_right (by omega) he
      _ = 12 := hbe
  have he' : e ≤ 12 := by
    have : 2 ^ e ≤ b ^ e := Nat.pow_le_pow_left hb e
    have h2 : e < 2 ^ e := Nat.lt_two_pow_self
    omega
  have key : ∀ b ∈ Finset.range 13, ∀ e ∈ Finset.range 13, 2 ≤ b → 0 < e → b ^ e = 12 → b % 12 = 0 := by
    decide +kernel
  exact hb12 (key b (Finset.mem_range.mpr (by omega)) e (Finset.mem_range.mpr (by omega)) hb he hbe)

theorem control_not_OddCovered_144 : Control_not_OddCovered_144 := by
  rintro ⟨b, e, hb, he, hbe, hb12⟩
  have hb' : b ≤ 144 := by
    calc b = b ^ 1 := (pow_one b).symm
      _ ≤ b ^ e := Nat.pow_le_pow_right (by omega) he
      _ = 144 := hbe
  have he' : e ≤ 8 := by
    by_contra h
    have h9 : 9 ≤ e := by omega
    have h1 : 2 ^ 9 ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) h9
    have h2 : 2 ^ e ≤ b ^ e := Nat.pow_le_pow_left hb e
    omega
  have key : ∀ b ∈ Finset.range 145, ∀ e ∈ Finset.range 9, 2 ≤ b → 0 < e → b ^ e = 144 → b % 12 = 0 := by
    decide +kernel
  exact hb12 (key b (Finset.mem_range.mpr (by omega)) e (Finset.mem_range.mpr (by omega)) hb he hbe)

theorem control_hyp_2_15_36 : Control_hyp_2_15_36 := by
  refine ⟨control_OddCovered_2, by decide, ?_, ?_⟩
  · unfold CondH
    rw [show Nat.gcd 15 36 = 3 by norm_num, cp_2_3, ell_2_3]
    norm_num
  · unfold CondG
    rw [show Nat.gcd 15 36 = 3 by norm_num, cp_2_3]
    norm_num

theorem control_fail_15_20 : Control_fail_15_20 := by
  unfold Control_fail_15_20 CondH
  rw [show Nat.gcd 15 20 = 5 by norm_num, cp_2_5, ell_2_5]
  norm_num

theorem control_ZPlus_k_dvd : Control_ZPlus_k_dvd := by
  refine ⟨by decide +kernel, ?_⟩
  rw [orderOf_eq_one_iff]
  decide +kernel

theorem control_C : Control_C := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

end PW2a

/-! ## The headline theorems (stage 2a): instantiation of the hypotheses by the accepted theorems of paper 242
and the stage-1 theorems -/

namespace PW2a

/-- Theorem 1.7 of the paper for the odd-covered bases.  Rests on `PW.prop74Odd` (stage 1, from 242's `p246f_general`
chain), `PW.lemma78Trivial` (stage 1, from `lemma_9_6_square_multiplier`) and
`LarsenShiftedCarmichael.lemma_9_4_residues`. -/
theorem theorem17Covered : Theorem17Covered :=
  theorem17Covered_of PW.prop74Odd PW.lemma78Trivial LarsenShiftedCarmichael.lemma_9_4_residues

/-- The printed conjecture of Pomerance and Wagstaff for every class with `g` odd, for odd-covered bases. -/
theorem corollaryOddCovered : CorollaryOddCovered := corollaryOddCovered_of theorem17Covered

end PW2a

#print axioms PW2a.theorem17Covered
#print axioms PW2a.corollaryOddCovered
#print axioms PW2a.lemmaZPlus
#print axioms PW2a.lemmaC
#print axioms PW2a.lemma79Prime
#print axioms PW2a.control_341
#print axioms PW2a.control_OddCovered_2
#print axioms PW2a.control_not_OddCovered_12
#print axioms PW2a.control_not_OddCovered_144
#print axioms PW2a.control_hyp_2_15_36
#print axioms PW2a.control_fail_15_20
#print axioms PW2a.control_ZPlus_k_dvd
#print axioms PW2a.control_C
