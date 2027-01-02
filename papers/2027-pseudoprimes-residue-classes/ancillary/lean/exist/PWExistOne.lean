import Mathlib
import Theorems.Thm_LarsenShiftedCarmichael_thm_1_5

namespace PW

/-- PW, p. 1: "a pseudoprime base `a` is a composite number `n` with `aⁿ ≡ a (mod n)`", `a > 1`.
No condition `gcd(a, n) = 1` and no oddness of `n` is required (even and non-coprime `n` are allowed;
PW p. 2: "`n` is a base-`a` pseudoprime if and only if `ℓ_a(n_a) ∣ n - 1` and `n / n_a ∣ a`"). -/
def IsPseudoprime (a n : ℕ) : Prop :=
  1 < n ∧ ¬ n.Prime ∧ a ^ n ≡ a [MOD n]

/-- Carmichael's function `λ(n)` (the paper, Notation; the body of `carLam` of paper 242): the exponent of the
group `(ℤ/nℤ)^×`. -/
noncomputable def carmichaelLambda (n : ℕ) : ℕ :=
  Monoid.exponent (ZMod n)ˣ

/-! ### Proposition 10.1 of the paper, for an odd squarefree `n₁` -/

/-- The paper, Proposition 10.1 (the part with `n₁` odd and squarefree, for which "the proof uses Theorem 7.1 with
`ℓ₀ = 2`, that is, [Mel, Theorem 1.5] alone"): "Let `a ≥ 2` and let `n₁ ≡ r (mod m)` be a base-`a` pseudoprime.
For every `ε > 0` and every `x ≥ x₀(ε, a, m, n₁)` there are more than `x^{1/108-ε}` base-`a` pseudoprimes
`n ≤ x` with `n ≡ r (mod m)` and `n₁ ∣ n`."  Here `m` is a positive integer, `x` is real, and the count is the
`ncard` of the set of those `n` (finite, as `n ≤ x`). -/
def Prop101OddSqf : Prop :=
  ∀ a m r n₁ : ℕ, 2 ≤ a → 0 < m → n₁ ≡ r [MOD m] → IsPseudoprime a n₁ → Odd n₁ → Squarefree n₁ →
    ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      x ^ ((1 : ℝ) / 108 - ε) <
        ({n : ℕ | (n : ℝ) ≤ x ∧ n ≡ r [MOD m] ∧ n₁ ∣ n ∧ IsPseudoprime a n}.ncard : ℝ)

/-! ### Proposition 7.4 of the paper -/

/-- The paper, Proposition 7.4: `e_m := gcd(m, 2)`. -/
def eM (m : ℕ) : ℕ := Nat.gcd m 2

/-- The paper, Proposition 7.4 ("seeds for every modulus"), the set counted: the squarefree `Π ≤ x`, prime to
`2 m q₀`, with `ω(Π) ≡ 2 (mod ℓ₀)`, such that every prime `p ∣ Π` satisfies `p ≡ a₀ (mod q₀)` and
`(p - 1)/e_m ∣ m Π - 1`.  (`ω` is `Finset.card` of `primeFactors`; the quotient `(p - 1)/e_m` is taken in `ℤ`,
and is exact for odd `p`.) -/
def Seeds74 (m q₀ : ℕ) (a₀ : ℤ) (ℓ₀ : ℕ) (x : ℝ) : Set ℕ :=
  {N : ℕ | Squarefree N ∧ (N : ℝ) ≤ x ∧ Nat.Coprime N (2 * m * q₀) ∧
    N.primeFactors.card ≡ 2 [MOD ℓ₀] ∧
    ∀ p ∈ N.primeFactors, (p : ℤ) ≡ a₀ [ZMOD q₀] ∧ ((p : ℤ) - 1) / (eM m : ℤ) ∣ (m : ℤ) * N - 1}

/-- The paper, Proposition 7.4 for every positive `m` (NOT proved in stage 1): "Let `m` be a positive integer and
`e_m := gcd(m, 2)`.  Let `q₀` be a positive even integer, `a₀` an integer prime to `q₀` with `(a₀ - 1, q₀) = 2`,
and `ℓ₀` a positive integer.  For every `ε > 0` and every `x ≥ x₀(ε, m, q₀, a₀, ℓ₀)` there are more than
`x^{1/108-ε}` squarefree `Π ≤ x`, prime to `2 m q₀`, with `ω(Π) ≡ 2 (mod ℓ₀)`, such that every prime `p ∣ Π`
satisfies `p ≡ a₀ (mod q₀)` and `(p - 1)/e_m ∣ m Π - 1`." -/
def Prop74 : Prop :=
  ∀ (m q₀ : ℕ) (a₀ : ℤ) (ℓ₀ : ℕ), 0 < m → 0 < q₀ → Even q₀ → Int.gcd a₀ q₀ = 1 →
    Int.gcd (a₀ - 1) q₀ = 2 → 0 < ℓ₀ →
    ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      x ^ ((1 : ℝ) / 108 - ε) < ((Seeds74 m q₀ a₀ ℓ₀ x).ncard : ℝ)

/-- The part of `Prop74` with `m` odd (so `e_m = 1`), squarefree or not.  This is the statement proved in
stage 1. -/
def Prop74Odd : Prop :=
  ∀ (m q₀ : ℕ) (a₀ : ℤ) (ℓ₀ : ℕ), 0 < m → Odd m → 0 < q₀ → Even q₀ → Int.gcd a₀ q₀ = 1 →
    Int.gcd (a₀ - 1) q₀ = 2 → 0 < ℓ₀ →
    ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      x ^ ((1 : ℝ) / 108 - ε) < ((Seeds74 m q₀ a₀ ℓ₀ x).ncard : ℝ)

/-! ### Lemma 7.8 of the paper with the trivial character -/

/-- The hypothesis (R★) of the paper, Lemma 7.8 (with `χ = 1`, so the condition `χ(aᵢ) = 1` is empty): "there are
`k ≥ 2` and units `a₁, …, a_k` modulo `q` with `aᵢ ≡ 3 (mod 4)`, `aᵢ ≢ 1` modulo every odd prime of `q`,
`χ(aᵢ) = 1` and `a₁ ⋯ a_k ≡ α (mod q)`." -/
def RStar (q : ℕ) (α : ℤ) : Prop :=
  ∃ (k : ℕ) (u : Fin k → ℤ), 2 ≤ k ∧
    (∀ i, Int.gcd (u i) q = 1 ∧ u i ≡ 3 [ZMOD 4] ∧
      ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → ℓ ∣ q → ¬ (u i ≡ 1 [ZMOD ℓ])) ∧
    ∏ i, u i ≡ α [ZMOD q]

/-- The paper, Lemma 7.8, with `χ = 1` and `G` odd: "Let `q` be a positive integer with `4 ∣ q`, `α` a reduced class
modulo `q` and `G` a positive integer.  Suppose (R★).  Then there is a squarefree odd `P`, prime to `q`, with at
least two prime factors, all `≡ 3 (mod 4)`, none dividing `G`, (and with `χ(r) = 1` for every prime `r ∣ P`,
empty for `χ = 1`), such that `λ(P)/2` is odd and prime to `q` and to `GP`, `α⁻¹ P ≡ 1 (mod q)`, and `G P` is a
square modulo `λ(P)/2`."  Stage 1 proves it for `G` odd; the converse direction of the paper is not stated. -/
def Lemma78Trivial : Prop :=
  ∀ (q : ℕ) (α : ℤ) (G : ℕ), 0 < q → 4 ∣ q → Int.gcd α q = 1 → 0 < G → Odd G → RStar q α →
    ∃ P : ℕ, Squarefree P ∧ Odd P ∧ Nat.Coprime P q ∧ 2 ≤ P.primeFactors.card ∧
      (∀ p ∈ P.primeFactors, p % 4 = 3 ∧ ¬ p ∣ G) ∧
      Odd (carmichaelLambda P / 2) ∧ Nat.Coprime (carmichaelLambda P / 2) q ∧
      Nat.Coprime (carmichaelLambda P / 2) (G * P) ∧
      (α : ZMod q)⁻¹ * (P : ZMod q) = 1 ∧ IsSquare (((G * P : ℕ) : ZMod (carmichaelLambda P / 2)))

/-! ### Positive controls (the definitions are not vacuous) -/

/-- 341 = 11·31 is a base-2 pseudoprime (odd, squarefree, so it is an admissible `n₁` of `Prop101OddSqf`). -/
def Control_341 : Prop := IsPseudoprime 2 341 ∧ Odd 341 ∧ Squarefree 341

/-- (R★) holds for `q = 12`, `α = 1`: `k = 2`, `a₁ = a₂ = 11`. -/
def Control_RStar_12_1 : Prop := RStar 12 1

/-- (R★) fails for `q = 12`, `α = 5` (5 ≡ 1 mod 4 forces `k` even, and then the product is `≡ 1 mod 3`, but
`5 ≡ 2 mod 3`). -/
def Control_not_RStar_12_5 : Prop := ¬ RStar 12 5

/-- `carmichaelLambda` is not the constant zero: `λ(15) = 4`. -/
def Control_lambda_15 : Prop := carmichaelLambda 15 = 4

end PW


/-! ## Proofs: Proposition 10.1 for an odd squarefree `n₁` (stage 1; from `LarsenShiftedCarmichael.thm_1_5`) -/

namespace PW

lemma int_dvd_of_squarefree {n : ℕ} {z : ℤ} (hn : Squarefree n)
    (h : ∀ p : ℕ, p.Prime → p ∣ n → (p : ℤ) ∣ z) : (n : ℤ) ∣ z := by
  rw [Int.natCast_dvd]
  rw [← Nat.prod_primeFactors_of_squarefree hn]
  apply Finset.prod_primes_dvd
  · intro p hp
    exact (Nat.prime_of_mem_primeFactors hp).prime
  · intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    rw [← Int.natCast_dvd]
    exact h p hpp (Nat.dvd_of_mem_primeFactors hp)

lemma modEq_of_squarefree {n x y : ℕ} (hn : Squarefree n)
    (h : ∀ p : ℕ, p.Prime → p ∣ n → x ≡ y [MOD p]) : x ≡ y [MOD n] := by
  rw [Nat.modEq_iff_dvd]
  apply int_dvd_of_squarefree hn
  intro p hp hpn
  exact Nat.modEq_iff_dvd.mp (h p hp hpn)

lemma modEq_one_of_neg_one {N q₀ : ℕ} (hN : Squarefree N)
    (h : ∀ p ∈ N.primeFactors, (p : ℤ) ≡ -1 [ZMOD q₀]) (he : Even N.primeFactors.card) :
    N ≡ 1 [MOD q₀] := by
  rw [← ZMod.natCast_eq_natCast_iff]
  have h1 := congrArg (Nat.cast : ℕ → ZMod q₀) (Nat.prod_primeFactors_of_squarefree hN)
  rw [Nat.cast_prod] at h1
  have h2 : ∀ p ∈ N.primeFactors, (p : ZMod q₀) = -1 := by
    intro p hp
    have := (ZMod.intCast_eq_intCast_iff _ _ _).mpr (h p hp)
    simpa using this
  rw [← h1, Finset.prod_congr rfl h2, Finset.prod_const, he.neg_one_pow]
  simp

/-- The local step: `n₁ N` is a base-`a` pseudoprime when `n₁` is, `n₁ N` is squarefree, `n₁ - 1 ∣ N - 1`
and `p - 1 ∣ n₁ N - 1` for every prime `p ∣ N`. -/
lemma pseudoprime_mul {a n₁ N : ℕ} (ha : 0 < a) (h₁ : IsPseudoprime a n₁) (hN : 0 < N)
    (hsq : Squarefree (n₁ * N)) (hdiv : (n₁ - 1) ∣ N - 1)
    (hNp : ∀ p ∈ N.primeFactors, ((p : ℤ) - 1) ∣ (n₁ : ℤ) * N - 1) :
    IsPseudoprime a (n₁ * N) := by
  obtain ⟨hn1, hnp, hmod⟩ := h₁
  have hn₁pos : 0 < n₁ := by omega
  have hnpos : 1 ≤ n₁ * N := Nat.mul_pos hn₁pos hN
  refine ⟨lt_of_lt_of_le hn1 (Nat.le_mul_of_pos_right _ hN), ?_, ?_⟩
  · intro hp
    rcases hp.eq_one_or_self_of_dvd n₁ (dvd_mul_right _ _) with h | h
    · omega
    · have h' : n₁ * N = n₁ * 1 := by rw [mul_one]; exact h.symm
      have := Nat.eq_of_mul_eq_mul_left hn₁pos h'
      subst this
      rw [mul_one] at hp
      exact hnp hp
  · apply modEq_of_squarefree hsq
    intro p hp hpn
    by_cases hpa : p ∣ a
    · have h0 : a ≡ 0 [MOD p] := (Nat.modEq_zero_iff_dvd).mpr hpa
      have := h0.pow (n₁ * N)
      rw [zero_pow (by omega)] at this
      exact this.trans h0.symm
    · have hcop : Nat.Coprime a p := ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpa).symm
      have key : a ^ (n₁ * N - 1) ≡ 1 [MOD p] := by
        rcases (Nat.Prime.dvd_mul hp).mp hpn with hp1 | hp2
        · have h1 : a ^ n₁ ≡ a [MOD p] := hmod.of_dvd hp1
          have h2 : a * a ^ (n₁ - 1) ≡ a * 1 [MOD p] := by
            rw [mul_one, ← pow_succ']
            rw [Nat.sub_add_cancel (by omega : 1 ≤ n₁)]
            exact h1
          have h3 : a ^ (n₁ - 1) ≡ 1 [MOD p] :=
            Nat.ModEq.cancel_left_of_coprime (by rw [Nat.gcd_comm]; exact hcop) h2
          obtain ⟨k, hk⟩ := hdiv
          have : n₁ * N - 1 = (n₁ - 1) * (N + k) := by
            zify [hn₁pos, hN, hnpos, (by omega : 1 ≤ n₁ - 1 + 1)] at hk ⊢
            have hN1 : 1 ≤ N := hN
            have hn1' : 1 ≤ n₁ := hn₁pos
            nlinarith [hk]
          rw [this, pow_mul]
          simpa using h3.pow (N + k)
        · have hdv := hNp p (Nat.mem_primeFactors.mpr ⟨hp, hp2, by omega⟩)
          have hdv' : p - 1 ∣ n₁ * N - 1 := by
            have : ((p - 1 : ℕ) : ℤ) ∣ ((n₁ * N - 1 : ℕ) : ℤ) := by
              push_cast [Nat.cast_sub hp.one_le, Nat.cast_sub hnpos]
              exact hdv
            exact_mod_cast this
          obtain ⟨t, ht⟩ := hdv'
          rw [ht, pow_mul]
          have := (Nat.ModEq.pow_totient hcop)
          rw [Nat.totient_prime hp] at this
          simpa using this.pow t
      have hpow : a ^ (n₁ * N) = a ^ (n₁ * N - 1) * a := by
        rw [← pow_succ, Nat.sub_add_cancel hnpos]
      rw [hpow]
      calc a ^ (n₁ * N - 1) * a ≡ 1 * a [MOD p] := key.mul_right a
        _ = a := one_mul a

/-- Proposition 10.1 of the paper for an odd squarefree `n₁`, from `thm_1_5` of paper 242 alone. -/
theorem prop101OddSqf : Prop101OddSqf := by
  intro a m r n₁ ha hm hr hps hodd hsq ε hε
  obtain ⟨hn1, hnp, hmod⟩ := hps
  have hn₁pos : 0 < n₁ := by omega
  have hn₁R : (0 : ℝ) < n₁ := by exact_mod_cast hn₁pos
  set ε₀ : ℝ := min ε (1 / 216) with hε₀
  have hε₀pos : 0 < ε₀ := lt_min hε (by norm_num)
  have hε₀le : ε₀ ≤ ε := min_le_left _ _
  have hε₀le' : ε₀ ≤ 1 / 216 := min_le_right _ _
  set q₀ : ℕ := 4 * a * m * (n₁ - 1) with hq₀
  have hq₀pos : 0 < q₀ := by
    rw [hq₀]
    have : 0 < n₁ - 1 := by omega
    positivity
  have hq₀dvd2 : 2 ∣ q₀ := ⟨2 * a * m * (n₁ - 1), by rw [hq₀]; ring⟩
  have hg1 : Int.gcd (-1) q₀ = 1 := by simp [Int.gcd_eq_natAbs]
  have hg2 : Int.gcd ((-1) - 1) q₀ = 2 := by
    have : ((-1 : ℤ) - 1) = -2 := by norm_num
    rw [this]
    simp only [Int.gcd_eq_natAbs, Int.natAbs_neg]
    exact Nat.gcd_eq_left hq₀dvd2 |>.symm ▸ rfl
  obtain ⟨X₁, hX₁⟩ := LarsenShiftedCarmichael.thm_1_5 n₁ hn₁pos hodd hsq 2 (by norm_num) (by omega)
    q₀ hq₀pos (-1) hg1 hg2 (ε₀ / 2) (by positivity)
  have hc' : 0 < (1 : ℝ) / 108 - ε₀ / 2 := by linarith
  obtain ⟨X₂, hX₂⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop (half_pos hε₀pos)).eventually_ge_atTop
      ((n₁ : ℝ) ^ ((1 : ℝ) / 108 - ε₀ / 2)))
  refine ⟨max (max ((n₁ : ℝ) * X₁) X₂) 1, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  have hx2 : X₂ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx3 : (n₁ : ℝ) * X₁ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx0 : 0 < x := by linarith
  have hxX₁ : X₁ ≤ x / n₁ := by
    rw [le_div_iff₀ hn₁R]; linarith
  have hS := hX₁ (x / n₁) hxX₁
  -- the growth estimate
  have hkey : x ^ ((1 : ℝ) / 108 - ε₀) * (n₁ : ℝ) ^ ((1 : ℝ) / 108 - ε₀ / 2) ≤
      x ^ ((1 : ℝ) / 108 - ε₀ / 2) := by
    have : x ^ ((1 : ℝ) / 108 - ε₀ / 2) =
        x ^ ((1 : ℝ) / 108 - ε₀) * x ^ (ε₀ / 2) := by
      rw [← Real.rpow_add hx0]; congr 1; ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (hX₂ x hx2) (Real.rpow_nonneg hx0.le _)
  have hpowS : x ^ ((1 : ℝ) / 108 - ε) ≤ (x / n₁) ^ ((1 : ℝ) / 108 - ε₀ / 2) := by
    calc x ^ ((1 : ℝ) / 108 - ε) ≤ x ^ ((1 : ℝ) / 108 - ε₀) :=
          Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      _ ≤ x ^ ((1 : ℝ) / 108 - ε₀ / 2) / (n₁ : ℝ) ^ ((1 : ℝ) / 108 - ε₀ / 2) := by
          rw [le_div_iff₀ (Real.rpow_pos_of_pos hn₁R _)]; exact hkey
      _ = (x / n₁) ^ ((1 : ℝ) / 108 - ε₀ / 2) := by
          rw [Real.div_rpow hx0.le hn₁R.le]
  refine lt_of_le_of_lt hpowS (lt_of_lt_of_le hS ?_)
  -- the injection
  set T : Set ℕ := {n : ℕ | (n : ℝ) ≤ x ∧ n ≡ r [MOD m] ∧ n₁ ∣ n ∧ IsPseudoprime a n} with hT
  have hfin : T.Finite :=
    (Set.finite_Iic ⌊x⌋₊).subset (fun n hn => Nat.le_floor hn.1)
  have := Set.ncard_le_ncard_of_injOn (fun N : ℕ => n₁ * N) (t := T) (s := {N : ℕ | Squarefree N ∧ (N : ℝ) ≤ x / n₁ ∧ Nat.Coprime N (2 * n₁) ∧
          N.primeFactors.card ≡ 2 [MOD 2] ∧
          ∀ p ∈ N.primeFactors, (p : ℤ) ≡ -1 [ZMOD q₀] ∧ ((p : ℤ) - 1) ∣ ((n₁ : ℤ) * N - 1)})
    ?_ ?_ hfin
  · exact_mod_cast this
  · rintro N ⟨hNsq, hNx, hNc, hNω, hNp⟩
    have hN0 : 0 < N := Nat.pos_of_ne_zero hNsq.ne_zero
    have hN1 : N ≡ 1 [MOD q₀] := by
      apply modEq_one_of_neg_one hNsq (fun p hp => (hNp p hp).1)
      have : N.primeFactors.card % 2 = 0 := hNω
      exact Nat.even_iff.mpr this
    have hm₀ : m ∣ q₀ := ⟨4 * a * (n₁ - 1), by rw [hq₀]; ring⟩
    have hd₀ : (n₁ - 1) ∣ q₀ := ⟨4 * a * m, by rw [hq₀]; ring⟩
    refine ⟨?_, ?_, dvd_mul_right _ _, ?_⟩
    · have : (n₁ : ℝ) * N ≤ x := by
        have := (le_div_iff₀ hn₁R).mp hNx
        linarith
      push_cast
      exact this
    · calc n₁ * N ≡ n₁ * 1 [MOD m] := (hN1.of_dvd hm₀).mul_left n₁
        _ = n₁ := mul_one n₁
        _ ≡ r [MOD m] := hr
    · apply pseudoprime_mul (by omega) ⟨hn1, hnp, hmod⟩ hN0
      · rw [Nat.squarefree_mul_iff]
        exact ⟨(Nat.coprime_mul_iff_right.mp hNc).2.symm, hsq, hNsq⟩
      · exact hd₀.trans ((Nat.modEq_iff_dvd' (by omega)).mp hN1.symm)
      · exact fun p hp => (hNp p hp).2
  · intro N₁ _ N₂ _ h
    exact Nat.eq_of_mul_eq_mul_left hn₁pos h

theorem control_341 : Control_341 := by
  refine ⟨⟨by norm_num, by norm_num, by decide +kernel⟩, by decide, ?_⟩
  decide +kernel

theorem control_lambda_15 : Control_lambda_15 := by
  unfold Control_lambda_15 carmichaelLambda
  apply Nat.dvd_antisymm
  · apply Monoid.exponent_dvd_of_forall_pow_eq_one
    decide +kernel
  · have h : orderOf (ZMod.unitOfCoprime 2 (by norm_num : Nat.Coprime 2 15)) = 4 := by
      rw [orderOf_eq_iff (by norm_num)]
      refine ⟨by decide +kernel, ?_⟩
      intro m hm hm0
      interval_cases m <;> decide +kernel
    rw [← h]
    exact Monoid.order_dvd_exponent _

end PW

#print axioms PW.prop101OddSqf
#print axioms PW.control_341
#print axioms PW.control_lambda_15
