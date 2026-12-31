/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246f_poolprops`, Prove2Me theorem 385cfe47-914d-5a86-8e5c-48f91fe2e6b7
  https://prove2.me/theorems/385cfe47-914d-5a86-8e5c-48f91fe2e6b7
Submission 5c10b4ab-abb9-441a-b51c-3b944f820a4f by vincentmele,
  submitted 2026-12-30 05:17 UTC, accepted 2026-12-30 05:19 UTC.
Statement by vincentmele, published 2026-12-30 05:00 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 05:19 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246f_poolprops`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3
/-! Properties of the pool `p = |dk + a|`. A divisor `d` of the squarefree `∏_{q ∈ Q} q` with `w` prime
factors is the product of `w` primes of `Q`, so `√y^w ≤ d ≤ ⌊y⌋₊^w`. Since `d, k ≥ 1` and `a = ±1`,
`dk + a ≥ 0`, so `p = dk + a`; hence `d ↦ p` is injective (`k > 0`), `p ≥ √y^w k - 1 > x`,
`p ≤ ⌊y⌋₊^w ⌊x⌋₊ + 1`, and `p ≡ dstar·k + a ≡ a₀ (mod q₀)`. -/

namespace P246fPoolprops

/-- Size bounds for a divisor `d` of `∏ Q` with `w` prime factors. -/
private lemma d_bounds (y : ℝ) (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ Real.sqrt y ≤ q ∧ (q : ℝ) ≤ y)
    (w d : ℕ) (hd : d ∣ ∏ q ∈ Q, q) (hw : d.primeFactors.card = w) :
    Real.sqrt y ^ w ≤ (d : ℝ) ∧ d ≤ ⌊y⌋₊ ^ w := by
  have hQp : ∀ q ∈ Q, q.Prime := fun q hq => (hQ q hq).1
  have hP0 : ∏ q ∈ Q, q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq => (hQp q hq).ne_zero
  have hmem : ∀ p ∈ d.primeFactors, p ∈ Q := by
    intro p hp
    have h := Nat.primeFactors_mono hd hP0 hp
    rwa [Nat.primeFactors_prod hQp] at h
  have hsqP : Squarefree (∏ q ∈ Q, q) := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro p hp q hq hpq
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hQp p hp) (hQp q hq)).mpr hpq)
    · intro q hq
      exact (hQp q hq).prime.squarefree
  have hsqd : Squarefree d := Squarefree.squarefree_of_dvd hd hsqP
  have hdprod : ∏ p ∈ d.primeFactors, p = d := Nat.prod_primeFactors_of_squarefree hsqd
  constructor
  · calc Real.sqrt y ^ w = ∏ p ∈ d.primeFactors, Real.sqrt y := by rw [Finset.prod_const, hw]
      _ ≤ ∏ p ∈ d.primeFactors, (p : ℝ) := by
        apply Finset.prod_le_prod
        · intro p _
          exact Real.sqrt_nonneg y
        · intro p hp
          exact (hQ p (hmem p hp)).2.1
      _ = (d : ℝ) := by rw [← Nat.cast_prod, hdprod]
  · calc d = ∏ p ∈ d.primeFactors, p := hdprod.symm
      _ ≤ ∏ p ∈ d.primeFactors, ⌊y⌋₊ := by
        apply Finset.prod_le_prod'
        intro p hp
        exact Nat.le_floor (hQ p (hmem p hp)).2.2
      _ = ⌊y⌋₊ ^ w := by rw [Finset.prod_const, hw]

end P246fPoolprops

open Classical in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246f_poolprops (a : ℤ) (ha : a = 1 ∨ a = -1) (q₀ : ℕ) (a₀ : ℤ) (y x : ℝ) (hy : 1 ≤ y) (w : ℕ)
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ Real.sqrt y ≤ q ∧ (q : ℝ) ≤ y)
    (dstar k : ℕ) (hk : 0 < k) (hkx : (k : ℝ) ≤ x) (hbig : x + 1 < Real.sqrt y ^ w * k)
    (hres : ((dstar * k : ℕ) : ℤ) ≡ a₀ - a [ZMOD q₀]) :
    (((((Nat.divisors (∏ q ∈ Q, q)).filter fun d => d.primeFactors.card = w).filter fun d : ℕ => d ≡ dstar [MOD q₀] ∧ (((d * k : ℕ) : ℤ) + a).natAbs.Prime).image fun d => (((d * k : ℕ) : ℤ) + a).natAbs).card = (((Nat.divisors (∏ q ∈ Q, q)).filter fun d => d.primeFactors.card = w).filter fun d : ℕ => d ≡ dstar [MOD q₀] ∧ (((d * k : ℕ) : ℤ) + a).natAbs.Prime).card) ∧
    ∀ p ∈ (((Nat.divisors (∏ q ∈ Q, q)).filter fun d => d.primeFactors.card = w).filter fun d : ℕ => d ≡ dstar [MOD q₀] ∧ (((d * k : ℕ) : ℤ) + a).natAbs.Prime).image fun d => (((d * k : ℕ) : ℤ) + a).natAbs,
      p.Prime ∧ x < p ∧ p ≤ ⌊y⌋₊ ^ w * ⌊x⌋₊ + 1 ∧ (p : ℤ) ≡ a₀ [ZMOD q₀] ∧
        ∃ d : ℕ, d ∣ ∏ q ∈ Q, q ∧ (p : ℤ) = d * k + a := by
  have ha1 : -1 ≤ a := by rcases ha with h | h <;> omega
  have ha2 : a ≤ 1 := by rcases ha with h | h <;> omega
  set F := (((Nat.divisors (∏ q ∈ Q, q)).filter fun d => d.primeFactors.card = w).filter
    fun d : ℕ => d ≡ dstar [MOD q₀] ∧ (((d * k : ℕ) : ℤ) + a).natAbs.Prime) with hF
  have hmemF : ∀ d ∈ F, d ∣ ∏ q ∈ Q, q ∧ d.primeFactors.card = w ∧ d ≡ dstar [MOD q₀] ∧
      (((d * k : ℕ) : ℤ) + a).natAbs.Prime ∧ d ≠ 0 := by
    intro d hd
    rw [hF, Finset.mem_filter, Finset.mem_filter, Nat.mem_divisors] at hd
    refine ⟨hd.1.1.1, hd.1.2, hd.2.1, hd.2.2, ?_⟩
    rintro rfl
    exact hd.1.1.2 (zero_dvd_iff.mp hd.1.1.1)
  have hval : ∀ d ∈ F,
      (((((d * k : ℕ) : ℤ) + a).natAbs : ℕ) : ℤ) = ((d * k : ℕ) : ℤ) + a := by
    intro d hd
    apply Int.natAbs_of_nonneg
    have h1 : 1 ≤ d * k := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (hmemF d hd).2.2.2.2 (by omega))
    have h2 : (1 : ℤ) ≤ ((d * k : ℕ) : ℤ) := by exact_mod_cast h1
    omega
  have hinj : Set.InjOn (fun d => (((d * k : ℕ) : ℤ) + a).natAbs) (F : Set ℕ) := by
    intro d₁ h₁ d₂ h₂ heq
    have e1 := hval d₁ h₁
    have e2 := hval d₂ h₂
    simp only at heq
    have h3 : ((d₁ * k : ℕ) : ℤ) = ((d₂ * k : ℕ) : ℤ) := by
      rw [heq] at e1
      linarith
    have h4 : d₁ * k = d₂ * k := by exact_mod_cast h3
    exact Nat.eq_of_mul_eq_mul_right hk h4
  refine ⟨Finset.card_image_of_injOn hinj, ?_⟩
  intro p hp
  simp only [Finset.mem_image] at hp
  obtain ⟨d, hd, hpd⟩ := hp
  obtain ⟨hdQ, hdw, hdmod, hprime, hd0⟩ := hmemF d hd
  have hv := hval d hd
  rw [hpd] at hv hprime
  obtain ⟨hlow, hup⟩ := P246fPoolprops.d_bounds y Q hQ w d hdQ hdw
  refine ⟨hprime, ?_, ?_, ?_, d, hdQ, ?_⟩
  · have hpR : ((p : ℤ) : ℝ) = ((((d * k : ℕ) : ℤ) + a : ℤ) : ℝ) := by rw [hv]
    push_cast at hpR
    have hkpos : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h5 : Real.sqrt y ^ w * k ≤ (d : ℝ) * k := mul_le_mul_of_nonneg_right hlow hkpos
    have ha1' : (-1 : ℝ) ≤ a := by exact_mod_cast ha1
    linarith
  · have hkfl : k ≤ ⌊x⌋₊ := Nat.le_floor hkx
    have hdk : d * k ≤ ⌊y⌋₊ ^ w * ⌊x⌋₊ := Nat.mul_le_mul hup hkfl
    generalize d * k = M at hv hdk
    generalize ⌊y⌋₊ ^ w * ⌊x⌋₊ = B at hdk ⊢
    omega
  · rw [hv]
    have h1 : ((d * k : ℕ) : ℤ) ≡ ((dstar * k : ℕ) : ℤ) [ZMOD q₀] :=
      Int.natCast_modEq_iff.mpr (hdmod.mul_right k)
    have h2 := (h1.trans hres).add_right a
    rwa [sub_add_cancel] at h2
  · rw [hv, Nat.cast_mul]
