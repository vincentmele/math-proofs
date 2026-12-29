/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichael.supply_corollary`, Prove2Me theorem 57eada38-4cac-5230-a3ab-07430fbec1e9
  https://prove2.me/theorems/57eada38-4cac-5230-a3ab-07430fbec1e9
Submission a3b65dba-eb33-4611-9487-f3a88cacca3a by vincentmele,
  submitted 2026-12-23 06:16 UTC, accepted 2026-12-23 08:05 UTC.
Statement by vincentmele, published 2026-12-22 20:42 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 08:05 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichael_supply_corollary`;
  6 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Theorems.Thm_ABCarmichael_supply_in_class
open Real Filter
open scoped Topology

namespace ABCarmichael
namespace P186SC

private lemma beta0_lt : beta0 < 9 / 20 := by
  unfold beta0
  have h : (6 / 5 : ℝ) < Real.exp (1 / 5) := by
    have := Real.add_one_lt_exp (x := (1 / 5 : ℝ)) (by norm_num)
    linarith
  have h2 : Real.exp (-(1 / 5 : ℝ)) = (Real.exp (1 / 5))⁻¹ := Real.exp_neg _
  rw [h2]
  have hpos : 0 < Real.exp (1 / 5) := Real.exp_pos _
  have h3 : (Real.exp (1 / 5))⁻¹ < 5 / 6 := by
    rw [inv_lt_comm₀ hpos (by norm_num)]
    have : ((5 : ℝ) / 6)⁻¹ = 6 / 5 := by norm_num
    rw [this]; exact h
  linarith

private lemma beta0_pos : 0 < beta0 := by unfold beta0; positivity

/-- a prime `q` dividing `c p - a` (with `p > |a|` prime, `gcd(c,a)=1`) divides neither `a` nor `c`. -/
private lemma prime_aux (c : ℤ) (a : ℤ) (ha : a ≠ 0) (hca : IsCoprime c a) (p : ℕ) (hp : p.Prime)
    (hpa : |a| < (p : ℤ)) (q : ℕ) (hq : q.Prime) (h1 : (q : ℤ) ∣ c * p - a) :
    ¬ (q : ℤ) ∣ a ∧ ¬ (q : ℤ) ∣ c := by
  have hqz : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have hunit : (q : ℤ) ∣ c → (q : ℤ) ∣ a → False := fun hc ha' =>
    hqz.not_unit (hca.isUnit_of_dvd' hc ha')
  constructor
  · intro hqa
    have h2 : (q : ℤ) ∣ c * p := by
      have : c * p = (c * p - a) + a := by ring
      rw [this]; exact dvd_add h1 hqa
    rcases hqz.dvd_or_dvd h2 with hc | hpp
    · exact hunit hc hqa
    · have hqp : q ∣ p := Int.natCast_dvd_natCast.1 hpp
      have : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).1 hqp
      subst this
      have hle : (q : ℤ) ≤ |a| := Int.le_of_dvd (abs_pos.2 ha) ((dvd_abs _ _).2 hqa)
      omega
  · intro hqc
    apply hunit hqc
    have h2 : (q : ℤ) ∣ c * p := Dvd.dvd.mul_right hqc _
    have : a = c * p - (c * p - a) := by ring
    rw [this]; exact dvd_sub h2 h1

private lemma key (c : ℕ) (hc : 1 ≤ c) (a : ℤ) (ha : a ≠ 0) (hca : IsCoprime (c : ℤ) a) (e : ℕ) (α : ℝ)
    (hα : beta0 < α) (k₁ : ℕ) (hk₁ : 1 ≤ k₁) (r : ℤ) (hr : IsCoprime r (k₁ : ℤ))
    (hg : ∀ p : ℕ, p.Prime → |a| < (p : ℤ) → (p : ℤ) ≡ r [ZMOD k₁] →
      Int.gcd ((c : ℤ) * p - a) e = 1) :
    Supply c a e α := by
  intro ε hε
  set β := min α (9 / 20) with hβ
  have hβ0 : beta0 < β := lt_min hα beta0_lt
  have hβα : β ≤ α := min_le_left _ _
  have hβpos : 0 < β := lt_trans beta0_pos hβ0
  have H := supply_in_class c hc a ha hca k₁ hk₁ r hr β hβ0 (ε / 2) (by positivity)
  have hT : Tendsto (fun x : ℝ => x / 2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  filter_upwards [hT.eventually H, eventually_ge_atTop (4 : ℝ),
    eventually_gt_atTop (2 * |(a : ℝ)|), eventually_ge_atTop ((2 : ℝ) ^ (2 / ε))] with x hx h4 hxa hx2
  have hx' : (x / 2) ^ (1 - ε / 2) ≤
      ({p : ℕ | p.Prime ∧ x / 2 < p ∧ (p : ℝ) ≤ 2 * (x / 2) ∧ (p : ℤ) ≡ r [ZMOD k₁] ∧
        ∀ q ∈ ((c : ℤ) * p - a).natAbs.primeFactors, (q : ℝ) ≤ (x / 2) ^ β}.ncard : ℝ) := hx
  have hx0 : 0 < x := by linarith
  have hsqrt : Real.sqrt x ≤ x / 2 := by
    rw [Real.sqrt_le_iff]
    constructor
    · linarith
    · nlinarith
  set S := {p : ℕ | p.Prime ∧ x / 2 < p ∧ (p : ℝ) ≤ 2 * (x / 2) ∧ (p : ℤ) ≡ r [ZMOD k₁] ∧
        ∀ q ∈ ((c : ℤ) * p - a).natAbs.primeFactors, (q : ℝ) ≤ (x / 2) ^ β} with hS
  set T := {p : ℕ | p.Prime ∧ Real.sqrt x < p ∧ (p : ℝ) ≤ x ∧
    (∀ q ∈ ((c : ℤ) * p - a).natAbs.primeFactors, (q : ℝ) ≤ x ^ α) ∧
    Int.gcd ((c : ℤ) * p - a) e = 1} with hTdef
  have hfin : T.Finite :=
    Set.Finite.subset (Set.finite_Iic ⌊x⌋₊) (fun p hp => Set.mem_Iic.2 (Nat.le_floor hp.2.2.1))
  have hsub : S ⊆ T := by
    rintro p ⟨hp, hxp, hp2, hmod, hq⟩
    refine ⟨hp, lt_of_le_of_lt hsqrt hxp, by linarith, ?_, ?_⟩
    · intro q hqm
      have h1 := hq q hqm
      have h2 : (x / 2) ^ β ≤ x ^ β :=
        Real.rpow_le_rpow (by linarith) (by linarith) hβpos.le
      have h3 : x ^ β ≤ x ^ α :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) hβα
      linarith
    · apply hg p hp _ hmod
      have : ((|a| : ℤ) : ℝ) < ((p : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
  have hcard : S.ncard ≤ T.ncard := Set.ncard_le_ncard hsub hfin
  have hsc : supplyCount c a e α x = T.ncard := rfl
  have hcardR : (S.ncard : ℝ) ≤ (supplyCount c a e α x : ℝ) := by
    rw [hsc]; exact_mod_cast hcard
  -- x^(1-ε) ≤ (x/2)^(1-ε/2)
  have hs1 : (1 - ε / 2) ≤ 1 := by linarith
  have h2s : (2 : ℝ) ^ (1 - ε / 2) ≤ 2 := by
    have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hs1
    simpa using this
  have h2pos : (0 : ℝ) < 2 ^ (1 - ε / 2) := by positivity
  have hxpow : (2 : ℝ) ≤ x ^ (ε / 2) := by
    have h1 : ((2 : ℝ) ^ (2 / ε)) ^ (ε / 2) ≤ x ^ (ε / 2) :=
      Real.rpow_le_rpow (by positivity) hx2 (by positivity)
    rw [← Real.rpow_mul (by norm_num)] at h1
    have : 2 / ε * (ε / 2) = 1 := by field_simp
    rw [this] at h1; simpa using h1
  have hsplit : x ^ (1 - ε / 2) = x ^ (1 - ε) * x ^ (ε / 2) := by
    rw [← Real.rpow_add hx0]; ring_nf
  have hdiv : (x / 2) ^ (1 - ε / 2) = x ^ (1 - ε / 2) / 2 ^ (1 - ε / 2) :=
    Real.div_rpow hx0.le (by norm_num) _
  have hxe : 0 < x ^ (1 - ε) := Real.rpow_pos_of_pos hx0 _
  have hmain : x ^ (1 - ε) ≤ (x / 2) ^ (1 - ε / 2) := by
    rw [hdiv, hsplit, le_div_iff₀ h2pos]
    nlinarith
  linarith

private lemma main (α : ℝ) (hα₀ : beta0 < α) (hα₁ : α < 1) :
    (∀ (a : ℤ) (e : ℕ), a ≠ 0 → 1 ≤ e → (Even a ∨ Odd e) → Supply 1 a e α) ∧
    (∀ (c : ℕ) (a : ℤ), 1 ≤ c → a ≠ 0 → IsCoprime (c : ℤ) a →
      Supply c a (a * c).natAbs α) := by
  constructor
  · intro a e ha he hae
    classical
    set F : Finset ℕ := e.primeFactors.filter (fun ℓ => ¬ ℓ ∣ a.natAbs) with hF
    set k₁ : ℕ := ∏ ℓ ∈ F, ℓ with hk₁def
    have hFp : ∀ ℓ ∈ F, ℓ.Prime ∧ ℓ ∣ e ∧ ¬ ℓ ∣ a.natAbs := by
      intro ℓ hℓ
      rw [hF, Finset.mem_filter, Nat.mem_primeFactors] at hℓ
      exact ⟨hℓ.1.1, hℓ.1.2.1, hℓ.2⟩
    have hF2 : ∀ ℓ ∈ F, ℓ ≠ 2 := by
      intro ℓ hℓ h2
      obtain ⟨_, hle, hna⟩ := hFp ℓ hℓ
      subst h2
      rcases hae with hev | hodd
      · apply hna
        have : (2 : ℤ) ∣ a := even_iff_two_dvd.1 hev
        exact Int.natCast_dvd.1 (by exact_mod_cast this)
      · have := (Nat.odd_iff.1 hodd)
        omega
    have hk₁pos : 1 ≤ k₁ :=
      Nat.one_le_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 (fun ℓ hℓ => (hFp ℓ hℓ).1.ne_zero))
    have hr : IsCoprime (2 * a) (k₁ : ℤ) := by
      rw [hk₁def, Nat.cast_prod]
      apply IsCoprime.prod_right
      intro ℓ hℓ
      obtain ⟨hlp, _, hna⟩ := hFp ℓ hℓ
      have hlz : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hlp
      have hnd : ¬ (ℓ : ℤ) ∣ 2 * a := by
        intro hd
        rcases hlz.dvd_or_dvd hd with h2 | h2
        · have : ℓ ∣ 2 := by exact_mod_cast h2
          have := (Nat.prime_dvd_prime_iff_eq hlp Nat.prime_two).1 this
          exact hF2 ℓ hℓ this
        · exact hna (Int.natCast_dvd.1 h2)
      exact ((Prime.coprime_iff_not_dvd hlz).2 hnd).symm
    refine key 1 le_rfl a ha isCoprime_one_left e α hα₀ k₁ hk₁pos (2 * a) hr ?_
    intro p hp hpa hmod
    by_contra hne
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
    have h1 : (q : ℤ) ∣ ((1 : ℕ) : ℤ) * p - a :=
      (Int.natCast_dvd_natCast.2 hqd).trans (Int.gcd_dvd_left _ _)
    have h2 : q ∣ e := Int.natCast_dvd_natCast.1
      ((Int.natCast_dvd_natCast.2 hqd).trans (Int.gcd_dvd_right _ _))
    have h1' : (q : ℤ) ∣ (p : ℤ) - a := by simpa using h1
    by_cases hqa : q ∣ a.natAbs
    · exact (prime_aux 1 a ha isCoprime_one_left p hp hpa q hq (by simpa using h1')).1
        (Int.natCast_dvd.2 hqa)
    · have hqF : q ∈ F := by
        rw [hF, Finset.mem_filter, Nat.mem_primeFactors]
        exact ⟨⟨hq, h2, by omega⟩, hqa⟩
      have hqk : (q : ℤ) ∣ (k₁ : ℤ) :=
        Int.natCast_dvd_natCast.2 (Finset.dvd_prod_of_mem _ hqF)
      have hm2 : (p : ℤ) ≡ 2 * a [ZMOD q] := Int.ModEq.of_dvd hqk hmod
      have h3 : (q : ℤ) ∣ 2 * a - p := (Int.modEq_iff_dvd.1 hm2)
      apply hqa
      apply Int.natCast_dvd.1
      have : a = (2 * a - p) + (p - a) := by ring
      rw [this]; exact dvd_add h3 h1'
  · intro c a hc ha hca
    refine key c hc a ha hca (a * c).natAbs α hα₀ 1 le_rfl 0 isCoprime_one_right ?_
    intro p hp hpa _
    by_contra hne
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
    have h1 : (q : ℤ) ∣ (c : ℤ) * p - a :=
      (Int.natCast_dvd_natCast.2 hqd).trans (Int.gcd_dvd_left _ _)
    have h2 : (q : ℤ) ∣ ((a * c).natAbs : ℤ) :=
      (Int.natCast_dvd_natCast.2 hqd).trans (Int.gcd_dvd_right _ _)
    have h2' : (q : ℤ) ∣ a * c := Int.natCast_dvd.2 (Int.natCast_dvd_natCast.1 h2)
    obtain ⟨hna, hnc⟩ := prime_aux c a ha hca p hp hpa q hq h1
    rcases (Nat.prime_iff_prime_int.mp hq).dvd_or_dvd h2' with h | h
    · exact hna h
    · exact hnc h

end P186SC
end ABCarmichael

private theorem p186_supply_corollary_main (α : ℝ) (hα₀ : ABCarmichael.beta0 < α) (hα₁ : α < 1) :
    (∀ (a : ℤ) (e : ℕ), a ≠ 0 → 1 ≤ e → (Even a ∨ Odd e) → ABCarmichael.Supply 1 a e α) ∧
    (∀ (c : ℕ) (a : ℤ), 1 ≤ c → a ≠ 0 → IsCoprime (c : ℤ) a →
      ABCarmichael.Supply c a (a * c).natAbs α) :=
  ABCarmichael.P186SC.main α hα₀ hα₁

theorem _root_.P2MRelease.sol_ABCarmichael_supply_corollary (α : ℝ) (hα₀ : ABCarmichael.beta0 < α) (hα₁ : α < 1) :
    (∀ (a : ℤ) (e : ℕ), a ≠ 0 → 1 ≤ e → (Even a ∨ Odd e) → ABCarmichael.Supply 1 a e α) ∧
    (∀ (c : ℕ) (a : ℤ), 1 ≤ c → a ≠ 0 → IsCoprime (c : ℤ) a →
      ABCarmichael.Supply c a (a * c).natAbs α) :=
  p186_supply_corollary_main α hα₀ hα₁
