/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `ShuniaWilliams_G2b5_P01_FiniteGlue`, Prove2Me definition b9b32348-2545-5832-b0dd-2e22fa8ff13f
  https://prove2.me/api/v1/definitions/b9b32348-2545-5832-b0dd-2e22fa8ff13f
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By vincentmele, published 2026-12-22 01:20 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-22 01:20 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ShuniaAssembly
import Definitions.Def_ShuniaAssemblyIn



/-!
# G2b finite glue, part 1: constants, the class-constrained modulus `D'`,
and the CRT class `g'` of (6.11).

Clean-room: written from J. M. Shunia, *Infinitely many Williams numbers*
(revised 20 December 2026), Sections 3 and 6.1--6.3, and the project's
statement files only.
-/

open scoped BigOperators
open Classical

namespace ShuniaWilliams.G2b2

noncomputable section

/-! ## 1. Numerical constants of (6.3) -/

noncomputable def aConst : ℝ := 1 / (10 : ℝ) ^ 14
noncomputable def bConst : ℝ := 1 / (10 : ℝ) ^ 4
def KConst : ℕ := 2 * 10 ^ 15
noncomputable def CpConst : ℝ := (4 : ℝ) ^ KConst
noncomputable def epsConst : ℝ := 1 / CpConst
noncomputable def gammaSplit : ℝ := 3 / 4000
noncomputable def alphaConst : ℝ := 1 / 1000
noncomputable def deltaConst : ℝ := 2 / 1000
noncomputable def betaConst : ℝ := 5 / 1000
noncomputable def gammaCov : ℝ := 1 / 4

lemma aConst_eq_zpow : aConst = (10 : ℝ) ^ (-14 : ℤ) := by
  unfold aConst
  norm_num [zpow_neg]

lemma bConst_eq_zpow : bConst = (10 : ℝ) ^ (-4 : ℤ) := by
  unfold bConst
  norm_num [zpow_neg]

lemma aConst_pos : 0 < aConst := by unfold aConst; positivity
lemma bConst_pos : 0 < bConst := by unfold bConst; positivity
lemma aConst_lt_bConst : aConst < bConst := by unfold aConst bConst; norm_num
lemma bConst_lt_half_one_sub_a : bConst < (1 - aConst) / 2 := by
  unfold aConst bConst; norm_num
lemma aConst_lt_002 : aConst < 0.02 := by unfold aConst; norm_num
lemma KConst_ge_one : 1 ≤ KConst := by unfold KConst; norm_num
lemma KConst_ge_six : 6 ≤ KConst := by unfold KConst; norm_num
lemma KConst_pos : 0 < KConst := by unfold KConst; norm_num

lemma CpConst_pos : 0 < CpConst := by
  unfold CpConst
  exact pow_pos (by norm_num) KConst

lemma four_pow_le_CpConst : (4096 : ℝ) ≤ CpConst := by
  unfold CpConst
  calc (4096 : ℝ) = 4 ^ 6 := by norm_num
    _ ≤ 4 ^ KConst := by
      gcongr
      · norm_num
      · exact KConst_ge_six

lemma CpConst_ne_zero : CpConst ≠ 0 := CpConst_pos.ne'

lemma epsConst_pos : 0 < epsConst := by
  unfold epsConst
  exact one_div_pos.mpr CpConst_pos

lemma CpConst_mul_epsConst : CpConst * epsConst = 1 := by
  unfold epsConst
  field_simp [CpConst_ne_zero]

lemma epsConst_lt_gammaSplit : epsConst < gammaSplit := by
  have hle : epsConst ≤ (1 : ℝ) / 4096 := by
    unfold epsConst
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) four_pow_le_CpConst
  have hlt : ((1 : ℝ) / 4096) < gammaSplit := by unfold gammaSplit; norm_num
  linarith

lemma gammaSplit_pos : 0 < gammaSplit := by unfold gammaSplit; norm_num
lemma gammaSplit_lt_alpha : gammaSplit < alphaConst := by unfold gammaSplit alphaConst; norm_num
lemma alphaConst_pos : 0 < alphaConst := by unfold alphaConst; norm_num
lemma deltaConst_pos : 0 < deltaConst := by unfold deltaConst; norm_num
lemma betaConst_pos : 0 < betaConst := by unfold betaConst; norm_num
lemma gammaCov_pos : 0 < gammaCov := by unfold gammaCov; norm_num
lemma alphaConst_lt_delta : alphaConst < deltaConst := by unfold alphaConst deltaConst; norm_num
lemma two_alpha_lt_beta : 2 * alphaConst < betaConst := by unfold alphaConst betaConst; norm_num
lemma alphaConst_lt_004 : alphaConst < 0.04 := by unfold alphaConst; norm_num
lemma alphaConst_lt_049 : alphaConst < 0.49 := by unfold alphaConst; norm_num

lemma h_eps_small : 7 + CpConst * epsConst < aConst * (KConst : ℝ) / 2 := by
  rw [CpConst_mul_epsConst]
  have h : aConst * (KConst : ℝ) / 2 = 10 := by
    unfold aConst KConst
    norm_num
  linarith

lemma h32_first :
    4000 * (2 : ℝ) ^ (2 - 1) * Real.sqrt (aConst / bConst) ≤ 1 / 4 := by
  unfold aConst bConst
  norm_num

lemma aConst_div_two_Cp_lt_bConst :
    aConst / (2 * CpConst) < bConst := by
  have hCp : (1 : ℝ) ≤ CpConst := by
    have := four_pow_le_CpConst
    linarith
  have hden : (1 : ℝ) ≤ 2 * CpConst := by linarith
  have hle : aConst / (2 * CpConst) ≤ aConst := by
    exact div_le_self aConst_pos.le hden
  linarith [aConst_lt_bConst]

lemma CpConst_eq_two_pow_sq : CpConst = ((2 : ℝ) ^ KConst) ^ 2 := by
  unfold CpConst
  have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
  rw [h4, ← pow_mul, two_mul, pow_add, sq]

lemma h32_second :
    4000 * (2 : ℝ) ^ (KConst - 1) *
      Real.sqrt (aConst / (2 * CpConst) / bConst) ≤ 1 / 4 := by
  have hK : KConst = (KConst - 1) + 1 := by
    have h := KConst_ge_one
    omega
  have hsqrt : Real.sqrt (aConst / (2 * CpConst) / bConst) =
      (1 : ℝ) / (100000 * Real.sqrt 2 * (2 : ℝ) ^ KConst) := by
    have h2pos : (0 : ℝ) ≤ 2 := by norm_num
    have hsq : ((1 : ℝ) / (100000 * Real.sqrt 2 * (2 : ℝ) ^ KConst)) ^ 2
        = aConst / (2 * CpConst) / bConst := by
      rw [CpConst_eq_two_pow_sq]
      unfold aConst bConst
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt h2pos]
      norm_num
      have h2K : (2 : ℝ) ^ KConst ≠ 0 := by positivity
      field_simp [h2K]
      ring
    have hnn : 0 ≤ (1 : ℝ) / (100000 * Real.sqrt 2 * (2 : ℝ) ^ KConst) := by positivity
    rw [← hsq, Real.sqrt_sq hnn]
  rw [hsqrt]
  have hKpow : (2 : ℝ) ^ KConst = 2 * (2 : ℝ) ^ (KConst - 1) := by
    conv_lhs => rw [hK]
    rw [pow_succ]
    ring
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (KConst - 1) := by positivity
  have hsqrt2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hcalc : 4000 * (2 : ℝ) ^ (KConst - 1) *
      ((1 : ℝ) / (100000 * Real.sqrt 2 * (2 * (2 : ℝ) ^ (KConst - 1)))) =
      (4000 : ℝ) / (100000 * 2 * Real.sqrt 2) := by
    field_simp [h2pos.ne', hsqrt2pos.ne']
  rw [hKpow, hcalc]
  have hsqrt2 : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h1 : (4000 : ℝ) / (100000 * 2 * Real.sqrt 2) ≤ 1 / 4 := by
    have hpos : 0 < Real.sqrt 2 := hsqrt2pos
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  exact h1

end

/-! ## 2. The modulus `D'` and the class `g'` of (6.11) -/

/-- The primes `5 ≤ ℓ ≤ B` with `ℓ ∤ m`, as in the definition of `D'`. -/
def primeFilter (B m : ℕ) : Finset ℕ :=
  (Finset.Icc 5 B).filter (fun ℓ : ℕ => ℓ.Prime ∧ ¬ ℓ ∣ m)

/-- The product `∏_{5≤ℓ≤B, ℓ prime, ℓ∤m} ℓ`. -/
def Qprod (B m : ℕ) : ℕ := ∏ ℓ ∈ primeFilter B m, ℓ

/-- `D' = 24 m ∏_{5≤ℓ≤B, ℓ prime, ℓ∤m} ℓ`. -/
def Dprime (B m : ℕ) : ℕ := 24 * m * Qprod B m

lemma mem_primeFilter_iff {B m ℓ : ℕ} :
    ℓ ∈ primeFilter B m ↔ 5 ≤ ℓ ∧ ℓ ≤ B ∧ ℓ.Prime ∧ ¬ ℓ ∣ m := by
  simp [primeFilter, and_assoc]

lemma primeFilter_prime {B m ℓ : ℕ} (h : ℓ ∈ primeFilter B m) : ℓ.Prime :=
  (mem_primeFilter_iff.mp h).2.2.1

lemma primeFilter_ge_five {B m ℓ : ℕ} (h : ℓ ∈ primeFilter B m) : 5 ≤ ℓ :=
  (mem_primeFilter_iff.mp h).1

lemma primeFilter_le {B m ℓ : ℕ} (h : ℓ ∈ primeFilter B m) : ℓ ≤ B :=
  (mem_primeFilter_iff.mp h).2.1

lemma primeFilter_not_dvd_m {B m ℓ : ℕ} (h : ℓ ∈ primeFilter B m) : ¬ ℓ ∣ m :=
  (mem_primeFilter_iff.mp h).2.2.2

lemma Qprod_pos (B m : ℕ) : 0 < Qprod B m := by
  unfold Qprod
  apply Finset.prod_pos
  intro ℓ hℓ
  exact (primeFilter_prime hℓ).pos

lemma prime_coprime_48 {ℓ : ℕ} (hp : ℓ.Prime) (h5 : 5 ≤ ℓ) : Nat.Coprime ℓ 48 := by
  rw [Nat.Prime.coprime_iff_not_dvd hp]
  intro h48
  have hfac : (48 : ℕ) = 2 ^ 4 * 3 := by norm_num
  rw [hfac] at h48
  rcases hp.dvd_mul.mp h48 with h2 | h3
  · have h2dvd : ℓ ∣ 2 := hp.dvd_of_dvd_pow h2
    have hle : ℓ ≤ 2 := Nat.le_of_dvd (by norm_num) h2dvd
    omega
  · have hle : ℓ ≤ 3 := Nat.le_of_dvd (by norm_num) h3
    omega

lemma Qprod_coprime_48 (B m : ℕ) : Nat.Coprime (Qprod B m) 48 := by
  unfold Qprod
  apply Nat.Coprime.prod_left
  intro ℓ hℓ
  exact prime_coprime_48 (primeFilter_prime hℓ) (primeFilter_ge_five hℓ)

lemma Qprod_coprime_m (B m : ℕ) : Nat.Coprime (Qprod B m) m := by
  unfold Qprod
  apply Nat.Coprime.prod_left
  intro ℓ hℓ
  have hp := primeFilter_prime hℓ
  have hnot := primeFilter_not_dvd_m hℓ
  exact (Nat.Prime.coprime_iff_not_dvd hp).mpr hnot

/-- If a prime divides a product of primes, it is one of them. -/
lemma prime_eq_of_dvd_finset_prod_primes {ι : Type*} {s : Finset ι} {f : ι → ℕ} {ℓ : ℕ}
    (hf : ∀ i ∈ s, (f i).Prime) (hℓ : ℓ.Prime) (hdiv : ℓ ∣ ∏ i ∈ s, f i) :
    ∃ i ∈ s, f i = ℓ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp at hdiv
      have h2 := hℓ.two_le
      omega
  | insert a s ha ih =>
      rw [Finset.prod_insert ha] at hdiv
      rcases hℓ.dvd_mul.mp hdiv with hleft | hright
      · have hpa := hf a (Finset.mem_insert_self a s)
        have heq : ℓ = f a := (Nat.prime_dvd_prime_iff_eq hℓ hpa).mp hleft
        exact ⟨a, Finset.mem_insert_self a s, heq.symm⟩
      · obtain ⟨i, his, hfi⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) hright
        exact ⟨i, Finset.mem_insert_of_mem his, hfi⟩

lemma prime_dvd_Qprod_iff {B m ℓ : ℕ} (hℓ : ℓ.Prime) :
    ℓ ∣ Qprod B m ↔ ℓ ∈ primeFilter B m := by
  constructor
  · intro h
    obtain ⟨x, hx, hfx⟩ := prime_eq_of_dvd_finset_prod_primes
      (s := primeFilter B m) (f := fun x => x)
      (fun i hi => primeFilter_prime hi) hℓ (by simpa [Qprod] using h)
    simpa [hfx] using hx
  · intro hmem
    exact Finset.dvd_prod_of_mem (fun x => x) hmem

lemma prime_dvd_Dprime_le {B m ℓ : ℕ} (hB3 : 3 ≤ B) (hℓ : ℓ.Prime)
    (hmB : ∀ q : ℕ, q.Prime → q ∣ m → q ≤ B) (hdiv : ℓ ∣ Dprime B m) : ℓ ≤ B := by
  unfold Dprime at hdiv
  rcases hℓ.dvd_mul.mp hdiv with h24m | hQ
  · rcases hℓ.dvd_mul.mp h24m with h24 | hm
    · have hℓdvd24 : ℓ ∣ 24 := h24
      have hfac : (24 : ℕ) = 2 ^ 3 * 3 := by norm_num
      rw [hfac] at hℓdvd24
      rcases hℓ.dvd_mul.mp hℓdvd24 with h2 | h3
      · have h2dvd : ℓ ∣ 2 := hℓ.dvd_of_dvd_pow h2
        have hle2 : ℓ ≤ 2 := Nat.le_of_dvd (by norm_num) h2dvd
        omega
      · have hle3 : ℓ ≤ 3 := Nat.le_of_dvd (by norm_num) h3
        omega
    · exact hmB ℓ hℓ hm
  · exact primeFilter_le ((prime_dvd_Qprod_iff hℓ).mp hQ)

lemma prime_le_B_dvd_two_Dprime {B m ℓ : ℕ} (hℓ : ℓ.Prime) (hle : ℓ ≤ B) :
    ℓ ∣ 2 * Dprime B m := by
  by_cases h2 : ℓ = 2
  · subst h2
    unfold Dprime
    exact ⟨24 * m * Qprod B m, by ring⟩
  · by_cases h3 : ℓ = 3
    · subst h3
      unfold Dprime
      exact ⟨2 * (8 * m * Qprod B m), by ring⟩
    · have h4 : ℓ ≠ 4 := by
        rintro rfl
        exact absurd hℓ (by decide)
      have h5 : 5 ≤ ℓ := by
        have := hℓ.two_le
        omega
      by_cases hm : ℓ ∣ m
      · unfold Dprime
        obtain ⟨k, hk⟩ := hm
        exact ⟨24 * k * Qprod B m * 2, by rw [hk]; ring⟩
      · have hmem : ℓ ∈ primeFilter B m := mem_primeFilter_iff.mpr ⟨h5, hle, hℓ, hm⟩
        have hQ : ℓ ∣ Qprod B m := (prime_dvd_Qprod_iff hℓ).mpr hmem
        unfold Dprime
        obtain ⟨k, hk⟩ := hQ
        exact ⟨24 * m * k * 2, by rw [hk]; ring⟩

/-- `m` is coprime to `48` when `m` is odd and `m ∣ t² + 1`. -/
lemma coprime_48_of_odd_sq_add_one {m t : ℕ} (hodd : Odd m)
    (ht : (t ^ 2 + 1) % m = 0) : Nat.Coprime m 48 := by
  have hm2 : Nat.Coprime m 2 := Nat.coprime_two_right.mpr hodd
  have ht_dvd : m ∣ t ^ 2 + 1 := Nat.dvd_of_mod_eq_zero ht
  have hm3 : Nat.Coprime m 3 := by
    rw [Nat.coprime_comm]
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
    intro h3t
    have h3t2 : 3 ∣ t ^ 2 + 1 := dvd_trans h3t ht_dvd
    have htmod : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
    have hmod : (t ^ 2 + 1) % 3 = ((t % 3) ^ 2 + 1) % 3 := by
      rw [Nat.add_mod, Nat.pow_mod]
      norm_num
    rw [Nat.mod_eq_zero_of_dvd h3t2] at hmod
    rcases htmod with h | h | h <;> rw [h] at hmod <;> norm_num at hmod
  have h24 : Nat.Coprime m (2 ^ 4) := hm2.pow_right 4
  have h48 : m.Coprime (2 ^ 4 * 3) := Nat.Coprime.mul_right h24 hm3
  simpa using h48

/-- `t` is coprime to `m` when `m > 1` and `m ∣ t² + 1`. -/
lemma coprime_t_m_of_sq_add_one {m t : ℕ} (_hm : 1 < m) (ht : (t ^ 2 + 1) % m = 0) :
    Nat.Coprime t m := by
  have hdvd : m ∣ t ^ 2 + 1 := Nat.dvd_of_mod_eq_zero ht
  have hg : Nat.gcd t m = 1 := by
    let d := Nat.gcd t m
    have hdt : d ∣ t := Nat.gcd_dvd_left t m
    have hdm : d ∣ m := Nat.gcd_dvd_right t m
    have hd1 : d ∣ (t ^ 2 + 1) := dvd_trans hdm hdvd
    have hdt2 : d ∣ t ^ 2 := by
      obtain ⟨k, hk⟩ := hdt
      exact ⟨d * k ^ 2, by rw [hk]; ring⟩
    have hsub : d ∣ (t ^ 2 + 1) - t ^ 2 := Nat.dvd_sub hd1 hdt2
    have hone : (t ^ 2 + 1) - t ^ 2 = 1 := by omega
    rw [hone] at hsub
    exact Nat.dvd_one.mp hsub
  exact Nat.coprime_iff_gcd_eq_one.mpr hg

/-- From `a ≡ b (mod n)` and `gcd b n = 1`, get `gcd a n = 1`. -/
lemma coprime_of_modEq {a b n : ℕ} (h : a ≡ b [MOD n]) (hb : Nat.Coprime b n) :
    Nat.Coprime a n := by
  have hmod : a % n = b % n := h
  rw [Nat.coprime_iff_gcd_eq_one] at hb ⊢
  calc
    Nat.gcd a n = Nat.gcd n a := Nat.gcd_comm a n
    _ = Nat.gcd (a % n) n := Nat.gcd_rec n a
    _ = Nat.gcd (b % n) n := by rw [hmod]
    _ = Nat.gcd n b := (Nat.gcd_rec n b).symm
    _ = Nat.gcd b n := Nat.gcd_comm n b
    _ = 1 := hb

lemma coprime_2_Qprod (B m : ℕ) : Nat.Coprime 2 (Qprod B m) := by
  unfold Qprod
  apply Nat.Coprime.prod_right
  intro ℓ hℓ
  have hp := primeFilter_prime hℓ
  have h5 := primeFilter_ge_five hℓ
  rw [Nat.coprime_comm]
  rw [Nat.Prime.coprime_iff_not_dvd hp]
  intro h2
  have hle : ℓ ≤ 2 := Nat.le_of_dvd (by norm_num) h2
  omega

/-- The CRT class `g'` of (6.11): `g' ≡ 35 (mod 48)`, `g' ≡ t (mod m)`,
`g' ≡ 2 (mod ℓ)` for all primes `5 ≤ ℓ ≤ B`, `ℓ ∤ m`, and `g'` is a unit modulo `2 D'`. -/
theorem exists_class_g' {B m t : ℕ}
    (hm : 1 < m) (hodd : Odd m) (ht : (t ^ 2 + 1) % m = 0) :
    ∃ g' : ℕ,
      g' % 48 = 35 ∧ g' % m = t % m ∧
      (∀ ℓ ∈ primeFilter B m, g' % ℓ = 2) ∧
      Nat.Coprime g' (2 * Dprime B m) := by
  let Q := Qprod B m
  have hm48 : Nat.Coprime m 48 := coprime_48_of_odd_sq_add_one hodd ht
  have hQ48 : Nat.Coprime Q 48 := Qprod_coprime_48 B m
  have hQm : Nat.Coprime Q m := Qprod_coprime_m B m
  have hmQ : Nat.Coprime m Q := hQm.symm
  obtain ⟨x, hx⟩ := Nat.chineseRemainder (n := 48) (m := m) hm48.symm 35 t
  have hx48 : x % 48 = 35 % 48 := hx.1
  have hx48' : x % 48 = 35 := by simpa using hx48
  have hxm : x % m = t % m := hx.2
  have hcop : Nat.Coprime (48 * m) Q := by
    have h1 : Nat.Coprime 48 Q := hQ48.symm
    exact Nat.Coprime.mul_left h1 hmQ
  obtain ⟨g', hg'⟩ := Nat.chineseRemainder (n := 48 * m) (m := Q) hcop x 2
  have hgQ : g' % Q = 2 % Q := hg'.2
  have hg48 : g' % 48 = 35 := by
    have hmod : g' ≡ x [MOD 48] :=
      Nat.ModEq.of_dvd (show 48 ∣ 48 * m by exact dvd_mul_right 48 m) hg'.1
    have hmod' : g' ≡ 35 [MOD 48] := by
      refine hmod.trans ?_
      rw [Nat.ModEq]
      exact hx48'
    simpa [Nat.ModEq] using hmod'
  have hgm : g' % m = t % m := by
    have hmod : g' ≡ x [MOD m] :=
      Nat.ModEq.of_dvd (show m ∣ 48 * m by exact dvd_mul_left m 48) hg'.1
    have hmod' : g' ≡ t [MOD m] := by
      refine hmod.trans ?_
      rw [Nat.ModEq]
      exact hxm
    simpa [Nat.ModEq] using hmod'
  have hgℓ : ∀ ℓ ∈ primeFilter B m, g' % ℓ = 2 := by
    intro ℓ hℓ
    have hℓQ : ℓ ∣ Q := (prime_dvd_Qprod_iff (primeFilter_prime hℓ)).mpr hℓ
    have hmodQ : g' ≡ 2 [MOD Q] := by
      rw [Nat.ModEq]
      exact hgQ
    have hmodℓ : g' ≡ 2 [MOD ℓ] := Nat.ModEq.of_dvd hℓQ hmodQ
    have hmod : g' % ℓ = 2 % ℓ := hmodℓ
    have h2lt : 2 % ℓ = 2 := Nat.mod_eq_of_lt (by have := primeFilter_ge_five hℓ; omega)
    rw [h2lt] at hmod
    exact hmod
  have ht_m_coprime : Nat.Coprime t m := coprime_t_m_of_sq_add_one hm ht
  have hg48cop : Nat.Coprime g' 48 := by
    apply coprime_of_modEq (n := 48) (b := 35)
    · rw [Nat.ModEq]; exact hg48
    · norm_num
  have hgm_cop : Nat.Coprime g' m := by
    apply coprime_of_modEq (n := m) (b := t)
    · rw [Nat.ModEq]; exact hgm
    · exact ht_m_coprime
  have hgQ_cop : Nat.Coprime g' Q := by
    apply coprime_of_modEq (n := Q) (b := 2)
    · rw [Nat.ModEq]; exact hgQ
    · exact coprime_2_Qprod B m
  have h2D : 2 * Dprime B m = 48 * m * Q := by
    unfold Dprime Q
    ring
  refine ⟨g', hg48, hgm, hgℓ, ?_⟩
  rw [h2D]
  have hcop48m : Nat.Coprime g' (48 * m) := Nat.Coprime.mul_right hg48cop hgm_cop
  exact Nat.Coprime.mul_right hcop48m hgQ_cop

end ShuniaWilliams.G2b2
