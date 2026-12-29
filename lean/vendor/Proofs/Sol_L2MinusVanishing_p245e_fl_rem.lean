/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `L2MinusVanishing.p245e_fl_rem`, Prove2Me theorem 1da9425f-4517-5a99-a91a-7219635eac32
  https://prove2.me/theorems/1da9425f-4517-5a99-a91a-7219635eac32
Submission a44c1f75-2f5b-4da3-86ef-20104c7fbaff by vincentmele,
  submitted 2026-12-27 01:52 UTC, accepted 2026-12-27 01:55 UTC.
Statement by vincentmele, published 2026-12-27 01:40 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 01:55 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_L2MinusVanishing_p245e_fl_rem`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing

open L2MinusVanishing

namespace P245Er

open Classical in
private lemma rem_main (A : Multiset ℤ) (P : Set ℕ) (ω : ℕ → ℝ) (X L κ α A₀' U' C₀ K y : ℝ) (m : ℕ) (Mc : ℝ)
    (hX : 1 ≤ Real.log X) (hy2 : 2 ≤ y) (hyX : y ≤ X)
    (hyr : y < X ^ α * Real.log X ^ (-C₀)) (hL : 1 ≤ L) (hm : 9 * A₀' ≤ m) (hA₀' : 1 ≤ A₀')
    (hMc : ∀ y' : ℝ, 2 ≤ y' → ∀ D : Finset ℕ, (∀ d ∈ D, Squarefree d ∧ (d : ℝ) ≤ y') →
      ∑ d ∈ D, (m : ℝ) ^ d.primeFactors.card / d ≤ Mc * Real.log y' ^ m) (hMc0 : 0 < Mc)
    (hR0 : CondR0 A P ω X L A₀') (hR1 : CondR1 A P ω X κ α U' C₀ K)
    (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime ∧ p ∈ P) :
    ∑ d ∈ (∏ p ∈ Q, p).divisors,
        (if (d : ℝ) ≤ y then (3 : ℝ) ^ d.primeFactors.card * |sieveRem A ω X d| else 0) ≤
      Real.sqrt (K * X / Real.log X ^ (κ + U')) * Real.sqrt (2 * L * Mc * X * Real.log X ^ (m + 1)) := by
  have hLX : 0 < Real.log X := by linarith
  have hX0 : 0 < X := by
    by_contra h
    push_neg at h
    have : Real.log X ≤ 0 := by
      rcases h.lt_or_eq with h | h
      · exact (Real.log_neg_eq_log X ▸ Real.log_nonpos (by linarith) (by linarith))
      · simp [h]
    linarith
  have hsq : Squarefree (∏ p ∈ Q, p) := by
    refine Finset.squarefree_prod_of_pairwise_isCoprime ?_ fun p hp => (hQ p hp).1.squarefree
    intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes (hQ p hp).1 (hQ q hq).1).2 hpq)
  set D := (∏ p ∈ Q, p).divisors.filter (fun d : ℕ => (d : ℝ) ≤ y) with hD
  rw [← Finset.sum_filter]
  have hDmem : ∀ d ∈ D, Squarefree d ∧ (d : ℝ) ≤ y ∧ SupportedOn P d := by
    intro d hd
    rw [hD, Finset.mem_filter] at hd
    have hdP := (Nat.mem_divisors.1 hd.1).1
    refine ⟨Squarefree.squarefree_of_dvd hdP hsq, hd.2, ?_⟩
    intro p hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finset_prod_iff hpp.prime _).1 (hpd.trans hdP)
    have := (Nat.prime_dvd_prime_iff_eq hpp (hQ q hq).1).1 hpq
    rw [this]; exact (hQ q hq).2
  have hnn : ∀ d, 0 ≤ |sieveRem A ω X d| := fun d => abs_nonneg _
  -- first sum
  have hS1 : ∑ d ∈ D, |sieveRem A ω X d| ≤ K * X / Real.log X ^ (κ + U') := by
    refine le_trans ?_ hR1
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro d hd
      obtain ⟨hs, hdy, hsup⟩ := hDmem d hd
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.lt_ceil.2 (hdy.trans_lt hyr), hdy.trans_lt hyr, hs, hsup⟩
    · intro d _ _; exact hnn d
  -- second sum
  have hS2 : ∑ d ∈ D, (9 : ℝ) ^ d.primeFactors.card * |sieveRem A ω X d| ≤
      2 * L * Mc * X * Real.log X ^ (m + 1) := by
    have hterm : ∀ d ∈ D, (9 : ℝ) ^ d.primeFactors.card * |sieveRem A ω X d| ≤
        L * (X * Real.log X + y) * ((m : ℝ) ^ d.primeFactors.card / d) := by
      intro d hd
      obtain ⟨hs, hdy, hsup⟩ := hDmem d hd
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hs.ne_zero.bot_lt
      have h := hR0 d hs hsup
      have hν : (9 : ℝ) ^ d.primeFactors.card * A₀' ^ d.primeFactors.card ≤ (m : ℝ) ^ d.primeFactors.card := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) hm _
      have hmν : (0 : ℝ) ≤ (m : ℝ) ^ d.primeFactors.card := by positivity
      have h9 : (0 : ℝ) ≤ (9 : ℝ) ^ d.primeFactors.card := by positivity
      calc (9 : ℝ) ^ d.primeFactors.card * |sieveRem A ω X d|
          ≤ (9 : ℝ) ^ d.primeFactors.card * (L * (X * Real.log X / d + 1) * A₀' ^ d.primeFactors.card) :=
            mul_le_mul_of_nonneg_left h h9
        _ = L * (X * Real.log X / d + 1) * ((9 : ℝ) ^ d.primeFactors.card * A₀' ^ d.primeFactors.card) := by ring
        _ ≤ L * (X * Real.log X / d + 1) * (m : ℝ) ^ d.primeFactors.card :=
            mul_le_mul_of_nonneg_left hν (by positivity)
        _ ≤ L * (X * Real.log X + y) * ((m : ℝ) ^ d.primeFactors.card / d) := by
            have e : L * (X * Real.log X / d + 1) * (m : ℝ) ^ d.primeFactors.card =
                L * (X * Real.log X) * ((m : ℝ) ^ d.primeFactors.card / d) +
                L * (d * ((m : ℝ) ^ d.primeFactors.card / d)) := by
              field_simp
            rw [e]
            have h1 : d * ((m : ℝ) ^ d.primeFactors.card / d) ≤ y * ((m : ℝ) ^ d.primeFactors.card / d) :=
              mul_le_mul_of_nonneg_right hdy (by positivity)
            have h2 : L * (d * ((m : ℝ) ^ d.primeFactors.card / d)) ≤
                L * (y * ((m : ℝ) ^ d.primeFactors.card / d)) :=
              mul_le_mul_of_nonneg_left h1 (by linarith)
            nlinarith
    have hlogy : Real.log y ≤ Real.log X := Real.log_le_log (by linarith) hyX
    have hlogy0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
    have hMsum := hMc y hy2 D (fun d hd => ⟨(hDmem d hd).1, (hDmem d hd).2.1⟩)
    calc ∑ d ∈ D, (9 : ℝ) ^ d.primeFactors.card * |sieveRem A ω X d|
        ≤ ∑ d ∈ D, L * (X * Real.log X + y) * ((m : ℝ) ^ d.primeFactors.card / d) :=
          Finset.sum_le_sum hterm
      _ = L * (X * Real.log X + y) * ∑ d ∈ D, (m : ℝ) ^ d.primeFactors.card / d := by
          rw [Finset.mul_sum]
      _ ≤ L * (X * Real.log X + y) * (Mc * Real.log X ^ m) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          refine hMsum.trans ?_
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogy0 hlogy m) hMc0.le
      _ ≤ L * (2 * X * Real.log X) * (Mc * Real.log X ^ m) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          nlinarith
      _ = 2 * L * Mc * X * Real.log X ^ (m + 1) := by ring
  -- Cauchy-Schwarz
  have hCS := Real.sum_sqrt_mul_sqrt_le D (f := fun d => |sieveRem A ω X d|)
    (g := fun d => (9 : ℝ) ^ d.primeFactors.card * |sieveRem A ω X d|) hnn
    (fun d => mul_nonneg (by positivity) (hnn d))
  have heq : ∀ d ∈ D, (3 : ℝ) ^ d.primeFactors.card * |sieveRem A ω X d| =
      Real.sqrt (|sieveRem A ω X d|) * Real.sqrt ((9 : ℝ) ^ d.primeFactors.card * |sieveRem A ω X d|) := by
    intro d _
    have h9 : (9 : ℝ) ^ d.primeFactors.card = ((3 : ℝ) ^ d.primeFactors.card) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [Real.sqrt_mul (by positivity), h9, Real.sqrt_sq (by positivity)]
    have := Real.mul_self_sqrt (hnn d)
    calc (3 : ℝ) ^ d.primeFactors.card * |sieveRem A ω X d|
        = (3 : ℝ) ^ d.primeFactors.card * (Real.sqrt |sieveRem A ω X d| * Real.sqrt |sieveRem A ω X d|) := by
          rw [this]
      _ = _ := by ring
  rw [Finset.sum_congr rfl heq]
  refine hCS.trans ?_
  apply mul_le_mul (Real.sqrt_le_sqrt hS1) (Real.sqrt_le_sqrt hS2) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

end P245Er

open P245Er in
theorem _root_.P2MRelease.sol_L2MinusVanishing_p245e_fl_rem (A : Multiset ℤ) (P : Set ℕ) (ω : ℕ → ℝ) (X L κ α A₀' U' C₀ K y : ℝ) (m : ℕ) (Mc : ℝ)
    (hX : 1 ≤ Real.log X) (hy2 : 2 ≤ y) (hyX : y ≤ X)
    (hyr : y < X ^ α * Real.log X ^ (-C₀)) (hL : 1 ≤ L) (hm : 9 * A₀' ≤ m) (hA₀' : 1 ≤ A₀')
    (hMc : ∀ y' : ℝ, 2 ≤ y' → ∀ D : Finset ℕ, (∀ d ∈ D, Squarefree d ∧ (d : ℝ) ≤ y') →
      ∑ d ∈ D, (m : ℝ) ^ d.primeFactors.card / d ≤ Mc * Real.log y' ^ m) (hMc0 : 0 < Mc)
    (hR0 : CondR0 A P ω X L A₀') (hR1 : CondR1 A P ω X κ α U' C₀ K)
    (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime ∧ p ∈ P) :
    ∑ d ∈ (∏ p ∈ Q, p).divisors,
        (if (d : ℝ) ≤ y then (3 : ℝ) ^ d.primeFactors.card * |sieveRem A ω X d| else 0) ≤
      Real.sqrt (K * X / Real.log X ^ (κ + U')) * Real.sqrt (2 * L * Mc * X * Real.log X ^ (m + 1)) :=
  rem_main A P ω X L κ α A₀' U' C₀ K y m Mc hX hy2 hyX hyr hL hm hA₀' hMc hMc0 hR0 hR1 Q hQ
