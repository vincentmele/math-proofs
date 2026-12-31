/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246f_lam`, Prove2Me theorem 3a7ca00d-83c8-5379-87ef-a234dc3b8bad
  https://prove2.me/theorems/3a7ca00d-83c8-5379-87ef-a234dc3b8bad
Submission 3fadaf80-c8ec-4965-9e5e-51c76b5bab3d by vincentmele,
  submitted 2026-12-30 05:14 UTC, accepted 2026-12-30 05:15 UTC.
Statement by vincentmele, published 2026-12-30 04:58 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 05:15 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246f_lam`;
  3 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3
/-! The exponent `λ(L)` of `L = ∏_{q ∈ S} q`, `S = Q₁ ∪ Q₂`. By Mathlib's Carmichael function
(`ArithmeticFunction.carmichael_finsetProd`), `λ(L) = lcm_{q ∈ S} (q − 1)` for distinct odd primes.
Write `q − 1 = 2m_q` with `m_q = (q − 1)/2` odd and squarefree, and `U = ⋃ primeFactors m_q`.
* Upper: every `q − 1 = 2 ∏_{p ∣ m_q} p` divides `2∏_U p`, so `λ(L) ∣ 2∏_U p` with `∏_U p` odd; hence `4 ∤ λ(L)`,
  `λ(L) > 0`, and `log λ(L) ≤ log 2 + |U| log y` (every `p ∈ U` is at most `q ≤ y`).
* Lower: `q − 1 ∣ λ(L)`, so every `p ∈ U₁ = ⋃_{q ∈ Q₁} primeFactors m_q` divides `λ(L)` and `∏_{U₁} p ∣ λ(L)`.
  Double counting with `q ↦ minFac m_q` gives `|Q₁| ≤ ⌊y^ρ⌋|U₁|`, so `|U₁| ≥ y^θ/log^{21} y` (`θ = 1/6 − 2ι`), and
  `log λ(L) ≥ |U₁|(1/6 − ι) log y ≥ y^θ/(7 log^{20} y)`; this is positive, so `λ(L) ≥ 2`.
* `log L ≤ |S| log y ≤ y^{θ+ρ}/log^{19} y ≤ y^{θ+ρ}` (`log y ≥ 1`).
* `φ(L) = ∏ (q − 1)`, so its prime factors lie in `{2} ∪ U`. -/

open LarsenShiftedCarmichael

namespace P246fLam

/-- `λ` of a product of distinct odd primes is the lcm of the `q − 1`. -/
private lemma carLam_prod (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime ∧ q ≠ 2) :
    carLam (∏ q ∈ S, q) = S.lcm (fun q => q - 1) := by
  have hne : (∏ q ∈ S, q) ≠ 0 := Finset.prod_ne_zero_iff.2 (fun q hq => (hS q hq).1.ne_zero)
  unfold carLam
  rw [← ArithmeticFunction.carmichael_eq_exponent hne, ArithmeticFunction.carmichael_finsetProd]
  · apply Finset.lcm_congr rfl
    intro q hq
    have h := ArithmeticFunction.carmichael_pow_of_prime_ne_two 1 (hS q hq).1 (hS q hq).2
    rw [pow_one, Nat.totient_prime (hS q hq).1] at h
    exact h
  · intro a ha b hb hab
    exact (Nat.coprime_primes (hS a ha).1 (hS b hb).1).2 hab

/-- `φ` of a product of distinct primes. -/
private lemma totient_prod (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) :
    Nat.totient (∏ q ∈ S, q) = ∏ q ∈ S, (q - 1) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hpa := hS a (Finset.mem_insert_self a s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime a (∏ q ∈ s, q) := by
      apply Nat.Coprime.prod_right
      intro q hq
      exact (Nat.coprime_primes hpa (hs q hq)).2 (fun h => ha (by rw [h]; exact hq))
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Nat.totient_mul hcop, Nat.totient_prime hpa, ih hs]

/-- The logarithm of a product of primes. -/
private lemma log_prod (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) :
    Real.log ((∏ p ∈ T, p : ℕ) : ℝ) = ∑ p ∈ T, Real.log (p : ℝ) := by
  rw [Nat.cast_prod, Real.log_prod]
  intro p hp
  exact Nat.cast_ne_zero.2 (hT p hp).ne_zero

end P246fLam

open Classical in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246f_lam (y ι ρ : ℝ) (hy : 16 ≤ y) (hι : 0 < ι) (hι' : ι ≤ 1 / 100) (hρ : 0 < ρ)
    (Q₁ Q₂ : Finset ℕ) (hdisj : Disjoint Q₁ Q₂)
    (hQ : ∀ q ∈ Q₁ ∪ Q₂, q.Prime ∧ (q : ℝ) ≤ y ∧ Odd ((q - 1) / 2) ∧ Squarefree ((q - 1) / 2) ∧
      1 ≤ ((q - 1) / 2).primeFactors.card ∧ ∀ p ∈ ((q - 1) / 2).primeFactors, y ^ ((1 : ℝ) / 6 - ι) ≤ (p : ℝ))
    (hcard : y ^ (1 / 6 - 2 * ι + ρ) / Real.log y ^ 21 ≤ (Q₁.card : ℝ))
    (hcardU : (Q₁.card : ℝ) + Q₂.card ≤ y ^ (1 / 6 - 2 * ι + ρ) / Real.log y ^ 20)
    (hU : (((Q₁ ∪ Q₂).biUnion fun q => ((q - 1) / 2).primeFactors).card : ℝ) ≤ 30 * y ^ (1 / 6 - 2 * ι))
    (hmult : ∀ p : ℕ, p.Prime → (((Q₁ ∪ Q₂).filter fun q => p ∣ (q - 1) / 2).card : ℝ) ≤ y ^ ρ) :
    ¬ 4 ∣ carLam (∏ q ∈ Q₁ ∪ Q₂, q) ∧ 2 ≤ carLam (∏ q ∈ Q₁ ∪ Q₂, q) ∧
      y ^ (1 / 6 - 2 * ι) / (7 * Real.log y ^ 20) ≤ Real.log (carLam (∏ q ∈ Q₁ ∪ Q₂, q)) ∧
      Real.log (carLam (∏ q ∈ Q₁ ∪ Q₂, q)) ≤ Real.log 2 + 30 * y ^ (1 / 6 - 2 * ι) * Real.log y ∧
      Real.log ((∏ q ∈ Q₁ ∪ Q₂, q : ℕ) : ℝ) ≤ y ^ (1 / 6 - 2 * ι + ρ) ∧
      ((Nat.totient (∏ q ∈ Q₁ ∪ Q₂, q)).primeFactors.card : ℝ) ≤ 31 * y ^ (1 / 6 - 2 * ι) ∧
      ∀ r ∈ (Nat.totient (∏ q ∈ Q₁ ∪ Q₂, q)).primeFactors, r ≠ 2 → y ^ ((1 : ℝ) / 6 - ι) ≤ (r : ℝ) := by
  set S := Q₁ ∪ Q₂ with hSdef
  set U := S.biUnion (fun q => ((q - 1) / 2).primeFactors) with hUdef
  set U₁ := Q₁.biUnion (fun q => ((q - 1) / 2).primeFactors) with hU₁def
  set lam := carLam (∏ q ∈ S, q) with hlamdef
  -- the primes of `S`
  have hpr : ∀ q ∈ S, q.Prime := fun q hq => (hQ q hq).1
  have hm0 : ∀ q ∈ S, (q - 1) / 2 ≠ 0 := by
    intro q hq h
    have := Nat.odd_iff.1 (hQ q hq).2.2.1
    omega
  have hne2 : ∀ q ∈ S, q ≠ 2 := by
    intro q hq h
    have := hm0 q hq
    rw [h] at this
    exact this rfl
  have htwo : ∀ q ∈ S, q - 1 = 2 * ((q - 1) / 2) := by
    intro q hq
    rcases (hpr q hq).eq_two_or_odd with h | h
    · exact absurd h (hne2 q hq)
    · omega
  -- the primes of `U`
  have hUmem : ∀ p ∈ U, ∃ q ∈ S, p ∈ ((q - 1) / 2).primeFactors := fun p hp => Finset.mem_biUnion.1 hp
  have hUprime : ∀ p ∈ U, p.Prime := by
    intro p hp
    obtain ⟨q, -, hpq⟩ := hUmem p hp
    exact Nat.prime_of_mem_primeFactors hpq
  have hUodd : ∀ p ∈ U, ¬ 2 ∣ p := by
    intro p hp h2
    obtain ⟨q, hq, hpq⟩ := hUmem p hp
    have hodd : Odd p := (hQ q hq).2.2.1.of_dvd_nat (Nat.dvd_of_mem_primeFactors hpq)
    have := Nat.odd_iff.1 hodd
    omega
  have hUbd : ∀ p ∈ U, y ^ ((1 : ℝ) / 6 - ι) ≤ (p : ℝ) ∧ (p : ℝ) ≤ y := by
    intro p hp
    obtain ⟨q, hq, hpq⟩ := hUmem p hp
    refine ⟨(hQ q hq).2.2.2.2.2 p hpq, ?_⟩
    have h1 : p ≤ (q - 1) / 2 :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero (hm0 q hq)) (Nat.dvd_of_mem_primeFactors hpq)
    have h2 : p ≤ q := by omega
    exact le_trans (by exact_mod_cast h2) (hQ q hq).2.1
  have hU₁sub : U₁ ⊆ U := Finset.biUnion_subset_biUnion_of_subset_left _ Finset.subset_union_left
  -- `λ(L)` as an lcm
  have hlamS : lam = S.lcm (fun q => q - 1) :=
    P246fLam.carLam_prod S (fun q hq => ⟨hpr q hq, hne2 q hq⟩)
  have hPpos : 0 < ∏ p ∈ U, p := Finset.prod_pos (fun p hp => (hUprime p hp).pos)
  have hup : lam ∣ 2 * ∏ p ∈ U, p := by
    rw [hlamS]
    apply Finset.lcm_dvd
    intro q hq
    show q - 1 ∣ 2 * ∏ p ∈ U, p
    rw [htwo q hq]
    apply mul_dvd_mul_left
    calc (q - 1) / 2 = ∏ p ∈ ((q - 1) / 2).primeFactors, p :=
          (Nat.prod_primeFactors_of_squarefree (hQ q hq).2.2.2.1).symm
      _ ∣ ∏ p ∈ U, p := Finset.prod_dvd_prod_of_subset _ _ _
            (Finset.subset_biUnion_of_mem (fun q => ((q - 1) / 2).primeFactors) hq)
  have hlampos : 0 < lam := Nat.pos_of_dvd_of_pos hup (by omega)
  have hlow : ∀ q ∈ S, q - 1 ∣ lam := by
    intro q hq
    rw [hlamS]
    exact Finset.dvd_lcm (f := fun q => q - 1) hq
  have hUdvd : ∀ p ∈ U, p ∣ lam := by
    intro p hp
    obtain ⟨q, hq, hpq⟩ := hUmem p hp
    refine dvd_trans (Nat.dvd_of_mem_primeFactors hpq) (dvd_trans ?_ (hlow q hq))
    exact ⟨2, by have := htwo q hq; omega⟩
  have hU₁dvd : ∏ p ∈ U₁, p ∣ lam :=
    Finset.prod_primes_dvd _ (fun p hp => (hUprime p (hU₁sub hp)).prime) (fun p hp => hUdvd p (hU₁sub hp))
  have hU₁le : ∏ p ∈ U₁, p ≤ lam := Nat.le_of_dvd hlampos hU₁dvd
  have hlamle : lam ≤ 2 * ∏ p ∈ U, p := Nat.le_of_dvd (by omega) hup
  -- (1) `4 ∤ λ(L)`
  have h1 : ¬ 4 ∣ lam := by
    intro h4
    obtain ⟨k, hk⟩ := dvd_trans h4 hup
    exact (Prime.not_dvd_finsetProd Nat.prime_two.prime hUodd) ⟨k, by omega⟩
  -- real facts
  have hy0 : 0 < y := by linarith
  have hy1 : 1 ≤ y := by linarith
  have hl1 : 1 ≤ Real.log y := by
    rw [Real.le_log_iff_exp_le hy0]
    have := Real.exp_one_lt_d9
    linarith
  have hl0 : 0 < Real.log y := by linarith
  have hl0' : Real.log y ≠ 0 := ne_of_gt hl0
  have hlogp : ∀ p ∈ U, ((1 : ℝ) / 6 - ι) * Real.log y ≤ Real.log p ∧ Real.log p ≤ Real.log y := by
    intro p hp
    obtain ⟨h1, h2⟩ := hUbd p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hUprime p hp).pos
    constructor
    · rw [← Real.log_rpow hy0]
      exact Real.log_le_log (by positivity) h1
    · exact Real.log_le_log hp0 h2
  -- double counting: `|Q₁| ≤ ⌊y^ρ⌋ |U₁|`
  have hdc : Q₁.card ≤ ⌊y ^ ρ⌋₊ * U₁.card := by
    apply Finset.card_le_mul_card_image_of_maps_to (f := fun q => Nat.minFac ((q - 1) / 2))
    · intro q hq
      have hqS : q ∈ S := Finset.mem_union_left _ hq
      have hne1 : (q - 1) / 2 ≠ 1 := by
        intro h
        have := (hQ q hqS).2.2.2.2.1
        rw [h, Nat.primeFactors_one, Finset.card_empty] at this
        omega
      exact Finset.mem_biUnion.2
        ⟨q, hq, Nat.mem_primeFactors.2 ⟨Nat.minFac_prime hne1, Nat.minFac_dvd _, hm0 q hqS⟩⟩
    · intro p hp
      apply Nat.le_floor
      have hsub : (Q₁.filter fun q => Nat.minFac ((q - 1) / 2) = p) ⊆
          (S.filter fun q => p ∣ (q - 1) / 2) := by
        intro q hq
        rw [Finset.mem_filter] at hq ⊢
        obtain ⟨hq1, hq2⟩ := hq
        refine ⟨Finset.mem_union_left _ hq1, ?_⟩
        rw [← hq2]
        exact Nat.minFac_dvd _
      exact le_trans (by exact_mod_cast Finset.card_le_card hsub) (hmult p (hUprime p (hU₁sub hp)))
  have hU₁card : y ^ (1 / 6 - 2 * ι) / Real.log y ^ 21 ≤ (U₁.card : ℝ) := by
    have hfl : ((⌊y ^ ρ⌋₊ : ℕ) : ℝ) ≤ y ^ ρ := Nat.floor_le (by positivity)
    have hdc' : (Q₁.card : ℝ) ≤ y ^ ρ * U₁.card := by
      calc (Q₁.card : ℝ) ≤ ((⌊y ^ ρ⌋₊ * U₁.card : ℕ) : ℝ) := by exact_mod_cast hdc
        _ = (⌊y ^ ρ⌋₊ : ℝ) * U₁.card := by push_cast; ring
        _ ≤ y ^ ρ * U₁.card := mul_le_mul_of_nonneg_right hfl (Nat.cast_nonneg _)
    have hsplit : y ^ (1 / 6 - 2 * ι + ρ) = y ^ (1 / 6 - 2 * ι) * y ^ ρ := Real.rpow_add hy0 _ _
    have hyρ : 0 < y ^ ρ := by positivity
    have key : y ^ ρ * (y ^ (1 / 6 - 2 * ι) / Real.log y ^ 21) ≤ y ^ ρ * U₁.card := by
      calc y ^ ρ * (y ^ (1 / 6 - 2 * ι) / Real.log y ^ 21)
            = y ^ (1 / 6 - 2 * ι + ρ) / Real.log y ^ 21 := by rw [hsplit]; ring
        _ ≤ (Q₁.card : ℝ) := hcard
        _ ≤ y ^ ρ * U₁.card := hdc'
    exact le_of_mul_le_mul_left key hyρ
  have hlower : (U₁.card : ℝ) * (((1 : ℝ) / 6 - ι) * Real.log y) ≤ Real.log lam := by
    have hpos : (0 : ℝ) < ((∏ p ∈ U₁, p : ℕ) : ℝ) := by
      exact_mod_cast Finset.prod_pos (fun p hp => (hUprime p (hU₁sub hp)).pos)
    calc (U₁.card : ℝ) * (((1 : ℝ) / 6 - ι) * Real.log y)
          = ∑ p ∈ U₁, ((1 : ℝ) / 6 - ι) * Real.log y := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ U₁, Real.log (p : ℝ) := Finset.sum_le_sum (fun p hp => (hlogp p (hU₁sub hp)).1)
      _ = Real.log ((∏ p ∈ U₁, p : ℕ) : ℝ) :=
          (P246fLam.log_prod U₁ (fun p hp => hUprime p (hU₁sub hp))).symm
      _ ≤ Real.log lam := Real.log_le_log hpos (by exact_mod_cast hU₁le)
  -- (3) the lower bound
  have h3 : y ^ (1 / 6 - 2 * ι) / (7 * Real.log y ^ 20) ≤ Real.log lam := by
    have hι7 : (1 : ℝ) / 7 ≤ (1 : ℝ) / 6 - ι := by linarith
    have e1 : y ^ (1 / 6 - 2 * ι) / (7 * Real.log y ^ 20) =
        (y ^ (1 / 6 - 2 * ι) / Real.log y ^ 21) * (Real.log y / 7) := by
      field_simp
    rw [e1]
    calc (y ^ (1 / 6 - 2 * ι) / Real.log y ^ 21) * (Real.log y / 7)
          ≤ (U₁.card : ℝ) * (Real.log y / 7) := mul_le_mul_of_nonneg_right hU₁card (by positivity)
      _ ≤ (U₁.card : ℝ) * (((1 : ℝ) / 6 - ι) * Real.log y) := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          have := mul_le_mul_of_nonneg_right hι7 hl0.le
          linarith
      _ ≤ Real.log lam := hlower
  -- (2) `λ(L) ≥ 2`
  have h2 : 2 ≤ lam := by
    by_contra hc
    have hle : (lam : ℝ) ≤ 1 := by exact_mod_cast (by omega : lam ≤ 1)
    have := Real.log_nonpos (Nat.cast_nonneg _) hle
    have hpos : 0 < y ^ (1 / 6 - 2 * ι) / (7 * Real.log y ^ 20) := by positivity
    linarith
  -- (4) the upper bound
  have h4 : Real.log lam ≤ Real.log 2 + 30 * y ^ (1 / 6 - 2 * ι) * Real.log y := by
    have hPpos' : (0 : ℝ) < ((∏ p ∈ U, p : ℕ) : ℝ) := by exact_mod_cast hPpos
    have hlampos' : (0 : ℝ) < lam := by exact_mod_cast hlampos
    have hsum : ∑ p ∈ U, Real.log (p : ℝ) ≤ ∑ p ∈ U, Real.log y :=
      Finset.sum_le_sum (fun p hp => (hlogp p hp).2)
    have hU' : (U.card : ℝ) ≤ 30 * y ^ (1 / 6 - 2 * ι) := hU
    have hUl := mul_le_mul_of_nonneg_right hU' hl0.le
    calc Real.log lam ≤ Real.log ((2 * ∏ p ∈ U, p : ℕ) : ℝ) :=
          Real.log_le_log hlampos' (by exact_mod_cast hlamle)
      _ = Real.log 2 + Real.log ((∏ p ∈ U, p : ℕ) : ℝ) := by
          rw [Nat.cast_mul, Nat.cast_two, Real.log_mul (by norm_num) hPpos'.ne']
      _ = Real.log 2 + ∑ p ∈ U, Real.log (p : ℝ) := by rw [P246fLam.log_prod U hUprime]
      _ ≤ Real.log 2 + ∑ p ∈ U, Real.log y := by linarith
      _ = Real.log 2 + U.card * Real.log y := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Real.log 2 + 30 * y ^ (1 / 6 - 2 * ι) * Real.log y := by linarith
  -- (5) `log L`
  have h5 : Real.log ((∏ q ∈ S, q : ℕ) : ℝ) ≤ y ^ (1 / 6 - 2 * ι + ρ) := by
    have hSle : (S.card : ℝ) ≤ Q₁.card + Q₂.card := by exact_mod_cast Finset.card_union_le Q₁ Q₂
    have hl20 : Real.log y ≤ Real.log y ^ 20 := le_self_pow₀ hl1 (by norm_num)
    have hX : 0 ≤ y ^ (1 / 6 - 2 * ι + ρ) / Real.log y ^ 20 := by positivity
    calc Real.log ((∏ q ∈ S, q : ℕ) : ℝ) = ∑ q ∈ S, Real.log (q : ℝ) := P246fLam.log_prod S hpr
      _ ≤ ∑ q ∈ S, Real.log y :=
          Finset.sum_le_sum (fun q hq => Real.log_le_log (by exact_mod_cast (hpr q hq).pos) (hQ q hq).2.1)
      _ = S.card * Real.log y := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (y ^ (1 / 6 - 2 * ι + ρ) / Real.log y ^ 20) * Real.log y :=
          mul_le_mul_of_nonneg_right (le_trans hSle hcardU) hl0.le
      _ ≤ (y ^ (1 / 6 - 2 * ι + ρ) / Real.log y ^ 20) * Real.log y ^ 20 :=
          mul_le_mul_of_nonneg_left hl20 hX
      _ = y ^ (1 / 6 - 2 * ι + ρ) := by field_simp
  -- (6), (7) the prime factors of `φ(L)`
  have hφsub : (Nat.totient (∏ q ∈ S, q)).primeFactors ⊆ insert 2 U := by
    intro r hr
    have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hrd : r ∣ Nat.totient (∏ q ∈ S, q) := Nat.dvd_of_mem_primeFactors hr
    rw [P246fLam.totient_prod S hpr] at hrd
    obtain ⟨q, hq, hrq⟩ := (Prime.dvd_finsetProd_iff hrp.prime _).1 hrd
    rw [htwo q hq] at hrq
    rw [Finset.mem_insert]
    rcases (Nat.Prime.dvd_mul hrp).1 hrq with h | h
    · left
      exact (Nat.prime_dvd_prime_iff_eq hrp Nat.prime_two).1 h
    · right
      exact Finset.mem_biUnion.2 ⟨q, hq, Nat.mem_primeFactors.2 ⟨hrp, h, hm0 q hq⟩⟩
  have h6 : ((Nat.totient (∏ q ∈ S, q)).primeFactors.card : ℝ) ≤ 31 * y ^ (1 / 6 - 2 * ι) := by
    have hc : (Nat.totient (∏ q ∈ S, q)).primeFactors.card ≤ U.card + 1 :=
      le_trans (Finset.card_le_card hφsub) (Finset.card_insert_le 2 U)
    have hθ : 1 ≤ y ^ (1 / 6 - 2 * ι) := Real.one_le_rpow hy1 (by linarith)
    have hc' : ((Nat.totient (∏ q ∈ S, q)).primeFactors.card : ℝ) ≤ U.card + 1 := by exact_mod_cast hc
    have hU' : (U.card : ℝ) ≤ 30 * y ^ (1 / 6 - 2 * ι) := hU
    linarith
  have h7 : ∀ r ∈ (Nat.totient (∏ q ∈ S, q)).primeFactors, r ≠ 2 → y ^ ((1 : ℝ) / 6 - ι) ≤ (r : ℝ) := by
    intro r hr hr2
    have := hφsub hr
    rw [Finset.mem_insert] at this
    rcases this with h | h
    · exact absurd h hr2
    · exact (hUbd r h).1
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
