/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246r_lemma_7_7`, Prove2Me theorem d7d45f2b-f7e6-58ac-96ad-1ca2475386bb
  https://prove2.me/theorems/d7d45f2b-f7e6-58ac-96ad-1ca2475386bb
Submission eca6063b-6e09-471c-8d1a-aa279bd4b1e0 by vincentmele,
  submitted 2026-12-30 01:02 UTC, accepted 2026-12-30 01:05 UTC.
Statement by vincentmele, published 2026-12-30 00:45 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 01:05 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246r_lemma_7_7`;
  7 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_LarsenShiftedCarmichael_lemma_7_2_jordan

/-!
# Lemma 7.7: Larsen's Lemma 10 from the variance form of Property 7

With `ε = w/|Q₁|`, `N = |Q₁| + 1` and `Φ_χ(t) = ∏_{q∈Q₁} ((1-ε) + ε e(t) χ(q))`,
`(1/N) Σ_{k<N} e(-kw/N) Φ_χ(k/N) = ε^w (1-ε)^{|Q₁|-w} Σ_{|U|=w} χ(∏U)`; summing against `χ(a⁻¹)` over the characters
modulo `L = L₂(p)` counts `d ∈ 𝒟₁` with `d ≡ a`. The principal character gives the main term, every other `χ`
contributes at most `exp(-8ε(1-ε) y^σ)` by Lemma 7.2 and (7^V), and the binomial mode bound
`C(ω,w) ε^w (1-ε)^{ω-w} ≥ 1/(ω+1)` finishes.
-/

namespace LarsenShiftedCarmichael

open Finset Asymptotics

/-- The binomial mode bound. -/
private theorem mode_bound (ω w : ℕ) (hw : 1 ≤ w) (h2w : 2 * w ≤ ω) :
    (1 : ℝ) ≤ (ω + 1) * ((ω.choose w : ℝ) * ((w : ℝ) / ω) ^ w * (1 - (w : ℝ) / ω) ^ (ω - w)) := by
  have hω : (0 : ℝ) < ω := by exact_mod_cast (show 0 < ω by omega)
  set ε : ℝ := (w : ℝ) / ω with hε
  have hε0 : 0 ≤ ε := by positivity
  have hε1 : ε ≤ 1 := by rw [hε, div_le_one hω]; exact_mod_cast (show w ≤ ω by omega)
  set term : ℕ → ℝ := fun j => (ω.choose j : ℝ) * ε ^ j * (1 - ε) ^ (ω - j) with hterm
  have htot : ∑ j ∈ Finset.range (ω + 1), term j = 1 := by
    have := add_pow ε (1 - ε) ω
    rw [show ε + (1 - ε) = 1 by ring, one_pow] at this
    rw [this]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hterm]; ring
  have hstep : ∀ j, j < ω → term (j + 1) * ((j + 1) * (1 - ε)) = term j * ((ω - j : ℕ) * ε) := by
    intro j hj
    simp only [hterm]
    have hc := Nat.choose_succ_right_eq ω j
    have hc' : ((ω.choose (j + 1) : ℕ) : ℝ) * (j + 1) = (ω.choose j : ℝ) * ((ω - j : ℕ) : ℝ) := by
      exact_mod_cast hc
    have hp : (1 - ε) ^ (ω - j) = (1 - ε) ^ (ω - (j + 1)) * (1 - ε) := by
      rw [← pow_succ]; congr 1; omega
    rw [hp, pow_succ]
    calc (ω.choose (j + 1) : ℝ) * (ε ^ j * ε) * (1 - ε) ^ (ω - (j + 1)) * ((j + 1) * (1 - ε))
        = (((ω.choose (j + 1) : ℕ) : ℝ) * (j + 1)) * ε ^ j * ε * (1 - ε) ^ (ω - (j + 1)) * (1 - ε) := by ring
      _ = ((ω.choose j : ℝ) * ((ω - j : ℕ) : ℝ)) * ε ^ j * ε * (1 - ε) ^ (ω - (j + 1)) * (1 - ε) := by rw [hc']
      _ = _ := by ring
  have hpos1 : 0 < 1 - ε := by
    rw [hε, sub_pos, div_lt_one hω]; exact_mod_cast (show w < ω by omega)
  have hterm0 : ∀ j, 0 ≤ term j := fun j => by simp only [hterm]; positivity
  have hmono : ∀ j, j < w → term j ≤ term (j + 1) := by
    intro j hj
    have h := hstep j (by omega)
    have hjc : ((ω - j : ℕ) : ℝ) = (ω : ℝ) - j := by rw [Nat.cast_sub (by omega)]
    rw [hjc] at h
    have key : ((j : ℝ) + 1) * (1 - ε) ≤ ((ω : ℝ) - j) * ε := by
      rw [hε]
      rw [show ((j : ℝ) + 1) * (1 - (w : ℝ) / ω) = ((j + 1) * (ω - w)) / ω by field_simp,
        show ((ω : ℝ) - j) * ((w : ℝ) / ω) = ((ω - j) * w) / ω by field_simp]
      apply div_le_div_of_nonneg_right _ hω.le
      have : ((j : ℝ) + 1) ≤ w := by exact_mod_cast hj
      nlinarith
    have hkpos : 0 < ((j : ℝ) + 1) * (1 - ε) := by positivity
    by_contra hcon
    push Not at hcon
    have : term (j + 1) * (((j : ℝ) + 1) * (1 - ε)) < term j * (((ω : ℝ) - j) * ε) := by
      calc term (j + 1) * (((j : ℝ) + 1) * (1 - ε)) < term j * (((j : ℝ) + 1) * (1 - ε)) :=
            mul_lt_mul_of_pos_right hcon hkpos
        _ ≤ term j * (((ω : ℝ) - j) * ε) := mul_le_mul_of_nonneg_left key (hterm0 j)
    push_cast at h
    linarith
  have hanti : ∀ j, w ≤ j → j < ω → term (j + 1) ≤ term j := by
    intro j hj hjω
    have h := hstep j hjω
    have hjc : ((ω - j : ℕ) : ℝ) = (ω : ℝ) - j := by rw [Nat.cast_sub (by omega)]
    rw [hjc] at h
    have key : ((ω : ℝ) - j) * ε ≤ ((j : ℝ) + 1) * (1 - ε) := by
      rw [hε]
      rw [show ((j : ℝ) + 1) * (1 - (w : ℝ) / ω) = ((j + 1) * (ω - w)) / ω by field_simp,
        show ((ω : ℝ) - j) * ((w : ℝ) / ω) = ((ω - j) * w) / ω by field_simp]
      apply div_le_div_of_nonneg_right _ hω.le
      have h1 : (w : ℝ) ≤ j := by exact_mod_cast hj
      have h2 : (j : ℝ) < ω := by exact_mod_cast hjω
      nlinarith
    have hkpos : 0 < ((j : ℝ) + 1) * (1 - ε) := by positivity
    have : term (j + 1) * (((j : ℝ) + 1) * (1 - ε)) ≤ term j * (((j : ℝ) + 1) * (1 - ε)) := by
      push_cast at h
      rw [h]
      exact mul_le_mul_of_nonneg_left key (hterm0 j)
    exact le_of_mul_le_mul_right this hkpos
  have hle_w : ∀ j, j ≤ ω → term j ≤ term w := by
    have hup : ∀ d, d ≤ w → term (w - d) ≤ term w := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        have := hmono (w - (d + 1)) (by omega)
        rw [show w - (d + 1) + 1 = w - d by omega] at this
        exact le_trans this (ih (by omega))
    have hdown : ∀ d, w + d ≤ ω → term (w + d) ≤ term w := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        have := hanti (w + d) (by omega) (by omega)
        rw [show w + d + 1 = w + (d + 1) by omega] at this
        exact le_trans this (ih (by omega))
    intro j hj
    rcases Nat.le_total j w with h | h
    · have := hup (w - j) (by omega); rwa [show w - (w - j) = j by omega] at this
    · have := hdown (j - w) (by omega); rwa [show w + (j - w) = j by omega] at this
  calc (1 : ℝ) = ∑ j ∈ Finset.range (ω + 1), term j := htot.symm
    _ ≤ ∑ j ∈ Finset.range (ω + 1), term w :=
        Finset.sum_le_sum fun j hj => hle_w j (by have := Finset.mem_range.1 hj; omega)
    _ = (ω + 1) * term w := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

/-- The geometric sum of `N`-th roots of unity. -/
private theorem geom_ephase (N : ℕ) (hN : 0 < N) (m : ℤ) (hm : |m| < N) :
    ∑ k ∈ Finset.range N, ephase ((k : ℝ) * m / N) = if m = 0 then (N : ℂ) else 0 := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set ζ : ℂ := ephase ((m : ℝ) / N) with hζ
  have hpow : ∀ k : ℕ, ephase ((k : ℝ) * m / N) = ζ ^ k := by
    intro k
    simp only [hζ, ephase, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp_rw [hpow]
  split_ifs with h0
  · rw [h0] at hζ
    simp only [Int.cast_zero, zero_div] at hζ
    have : ζ = 1 := by rw [hζ, ephase]; simp
    rw [this]; simp
  · have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    have hζN : ζ ^ N = 1 := by
      rw [hζ, ephase, ← Complex.exp_nat_mul]
      rw [show (N : ℂ) * (2 * Real.pi * Complex.I * (((m : ℝ) / N : ℝ) : ℂ)) = (m : ℂ) * (2 * Real.pi * Complex.I) by
        push_cast; field_simp]
      exact Complex.exp_int_mul_two_pi_mul_I m
    have hζ1 : ζ ≠ 1 := by
      intro h
      rw [hζ, ephase, Complex.exp_eq_one_iff] at h
      obtain ⟨n, hn⟩ := h
      have h2 : (((m : ℝ) / N : ℝ) : ℂ) = (n : ℂ) := by
        have hI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero]
        apply mul_left_cancel₀ hI
        rw [hn]; ring
      have h3 : (m : ℝ) / N = n := by exact_mod_cast h2
      have h4 : (m : ℝ) = n * N := by field_simp at h3; linarith
      have h5 : m = n * N := by exact_mod_cast h4
      have : |m| = |n| * N := by rw [h5, abs_mul]; simp
      rcases (abs_nonneg n).eq_or_lt with hz | hp
      · have : n = 0 := abs_eq_zero.1 hz.symm
        rw [this, zero_mul] at h5; exact h0 h5
      · have : (N : ℤ) ≤ |m| := by rw [this]; nlinarith
        linarith
    have := mul_geom_sum ζ N
    rw [hζN, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hζ1)


/-- Expansion of the product and the discrete Fourier average. -/
private theorem fourier_expand (Q₁ : Finset ℕ) (ε : ℝ) (ψ : ℕ → ℂ) (w : ℕ) (hw : w ≤ Q₁.card) :
    (1 / ((Q₁.card + 1 : ℕ) : ℂ)) * ∑ k ∈ Finset.range (Q₁.card + 1),
        ephase (-((k : ℝ) * w / (Q₁.card + 1 : ℕ))) *
          ∏ q ∈ Q₁, (((1 - ε : ℝ) : ℂ) + (ε : ℂ) * ephase ((k : ℝ) / (Q₁.card + 1 : ℕ)) * ψ q) =
      ((ε ^ w * (1 - ε) ^ (Q₁.card - w) : ℝ) : ℂ) * ∑ U ∈ Q₁.powersetCard w, ∏ q ∈ U, ψ q := by
  set N := Q₁.card + 1 with hN
  have hNpos : 0 < N := by omega
  have hNc : ((N : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
  have hexp : ∀ k : ℕ, ∏ q ∈ Q₁, (((1 - ε : ℝ) : ℂ) + (ε : ℂ) * ephase ((k : ℝ) / N) * ψ q) =
      ∑ U ∈ Q₁.powerset, ((ε ^ U.card * (1 - ε) ^ (Q₁.card - U.card) : ℝ) : ℂ) *
        ephase ((k : ℝ) * U.card / N) * ∏ q ∈ U, ψ q := by
    intro k
    simp_rw [add_comm (((1 - ε : ℝ) : ℂ))]
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun U hU => ?_
    have hUsub : U ⊆ Q₁ := Finset.mem_powerset.1 hU
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
      Finset.prod_const, Finset.card_sdiff_of_subset hUsub]
    have he : ephase ((k : ℝ) / N) ^ U.card = ephase ((k : ℝ) * U.card / N) := by
      simp only [ephase, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    rw [he]
    push_cast
    ring
  have hinner : ∀ U ∈ Q₁.powerset, ∑ k ∈ Finset.range N, ephase (-((k : ℝ) * w / N)) *
      (((ε ^ U.card * (1 - ε) ^ (Q₁.card - U.card) : ℝ) : ℂ) * ephase ((k : ℝ) * U.card / N) * ∏ q ∈ U, ψ q) =
      (((ε ^ U.card * (1 - ε) ^ (Q₁.card - U.card) : ℝ) : ℂ) * ∏ q ∈ U, ψ q) *
        (if (U.card : ℤ) - w = 0 then (N : ℂ) else 0) := by
    intro U hU
    have hUc : U.card ≤ Q₁.card := Finset.card_le_card (Finset.mem_powerset.1 hU)
    rw [← geom_ephase N hNpos ((U.card : ℤ) - w) (by rw [abs_lt]; constructor <;> omega),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : ephase (-((k : ℝ) * w / N)) * ephase ((k : ℝ) * U.card / N) =
        ephase ((k : ℝ) * (((U.card : ℤ) - w : ℤ) : ℝ) / N) := by
      simp only [ephase]
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    rw [← this]
    ring
  calc (1 / ((N : ℕ) : ℂ)) * ∑ k ∈ Finset.range N, ephase (-((k : ℝ) * w / N)) *
          ∏ q ∈ Q₁, (((1 - ε : ℝ) : ℂ) + (ε : ℂ) * ephase ((k : ℝ) / N) * ψ q)
      = (1 / ((N : ℕ) : ℂ)) * ∑ k ∈ Finset.range N, ∑ U ∈ Q₁.powerset, ephase (-((k : ℝ) * w / N)) *
          (((ε ^ U.card * (1 - ε) ^ (Q₁.card - U.card) : ℝ) : ℂ) * ephase ((k : ℝ) * U.card / N) *
            ∏ q ∈ U, ψ q) := by
        simp_rw [hexp, Finset.mul_sum]
    _ = (1 / ((N : ℕ) : ℂ)) * ∑ U ∈ Q₁.powerset, ∑ k ∈ Finset.range N, ephase (-((k : ℝ) * w / N)) *
          (((ε ^ U.card * (1 - ε) ^ (Q₁.card - U.card) : ℝ) : ℂ) * ephase ((k : ℝ) * U.card / N) *
            ∏ q ∈ U, ψ q) := by rw [Finset.sum_comm]
    _ = (1 / ((N : ℕ) : ℂ)) * ∑ U ∈ Q₁.powerset,
          (((ε ^ U.card * (1 - ε) ^ (Q₁.card - U.card) : ℝ) : ℂ) * ∏ q ∈ U, ψ q) *
            (if (U.card : ℤ) - w = 0 then (N : ℂ) else 0) := by rw [Finset.sum_congr rfl hinner]
    _ = ∑ U ∈ Q₁.powerset, if U.card = w then
          (((ε ^ U.card * (1 - ε) ^ (Q₁.card - U.card) : ℝ) : ℂ) * ∏ q ∈ U, ψ q) else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun U _ => ?_
        by_cases hU : U.card = w
        · rw [if_pos (by omega), if_pos hU]
          field_simp
        · rw [if_neg (by omega), if_neg hU]
          ring
    _ = ∑ U ∈ Q₁.powersetCard w,
          (((ε ^ U.card * (1 - ε) ^ (Q₁.card - U.card) : ℝ) : ℂ) * ∏ q ∈ U, ψ q) := by
        rw [← Finset.sum_filter, Finset.powersetCard_eq_filter]
    _ = ((ε ^ w * (1 - ε) ^ (Q₁.card - w) : ℝ) : ℂ) * ∑ U ∈ Q₁.powersetCard w, ∏ q ∈ U, ψ q := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun U hU => ?_
        rw [(Finset.mem_powersetCard.1 hU).2]

private theorem unit_eq_ephase (z : ℂ) (hz : ‖z‖ = 1) : z = ephase (Complex.arg z / (2 * Real.pi)) := by
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
  rw [hz, ephase]
  simp only [Complex.ofReal_one, one_mul]
  congr 1
  push_cast
  field_simp

/-- `∏ Q` is squarefree for a set of primes. -/
private theorem sqf_prod_primes (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime) : Squarefree (∏ q ∈ Q, q) := by
  refine Finset.squarefree_prod_of_pairwise_isCoprime (f := id) ?_ (fun q hq => (hQ q hq).squarefree)
  intro a ha b hb hab
  exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hQ a ha) (hQ b hb)).2 hab)

/-- The `w`-element divisors of `∏ Q` (with a side condition) are the products of `w`-subsets. -/
private theorem divisors_eq_image (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime) (w : ℕ) (P : ℕ → Prop)
    [DecidablePred P] :
    (Nat.divisors (∏ q ∈ Q, q)).filter (fun d => d.primeFactors.card = w ∧ P d) =
      ((Q.powersetCard w).filter (fun U => P (∏ q ∈ U, q))).image (fun U => ∏ q ∈ U, q) := by
  have hne : (∏ q ∈ Q, q) ≠ 0 := Finset.prod_ne_zero_iff.2 fun q hq => (hQ q hq).ne_zero
  have hpf : (∏ q ∈ Q, q).primeFactors = Q := Nat.primeFactors_prod hQ
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image, Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨hd, _⟩, hdw, hP⟩
    have hsq : Squarefree d := (sqf_prod_primes Q hQ).squarefree_of_dvd hd
    refine ⟨d.primeFactors, ⟨⟨?_, hdw⟩, ?_⟩, Nat.prod_primeFactors_of_squarefree hsq⟩
    · rw [← hpf]; exact Nat.primeFactors_mono hd hne
    · rw [Nat.prod_primeFactors_of_squarefree hsq]; exact hP
  · rintro ⟨U, ⟨⟨hUQ, hUw⟩, hP⟩, rfl⟩
    refine ⟨⟨Finset.prod_dvd_prod_of_subset _ _ _ hUQ, hne⟩, ?_, hP⟩
    rw [Nat.primeFactors_prod (fun p hp => hQ p (hUQ hp)), hUw]

private theorem prod_inj_on (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime) (w : ℕ) (T : Finset (Finset ℕ))
    (hT : T ⊆ Q.powersetCard w) : Set.InjOn (fun U : Finset ℕ => ∏ q ∈ U, q) T := by
  intro U hU U' hU' h
  have h1 := Nat.primeFactors_prod (fun p hp => hQ p ((Finset.mem_powersetCard.1 (hT hU)).1 hp))
  have h2 := Nat.primeFactors_prod (fun p hp => hQ p ((Finset.mem_powersetCard.1 (hT hU')).1 hp))
  simp only at h
  rw [← h1, ← h2, h]

end LarsenShiftedCarmichael

open LarsenShiftedCarmichael Finset Asymptotics

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246r_lemma_7_7 (ρ σ : ℝ) (hρ : 0 < ρ) (hσ : 2 * ρ < σ) :
    ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → ∀ (w : ℕ) (Q₁ Q₂ : Finset ℕ),
      (∀ q ∈ Q₁ ∪ Q₂, q.Prime ∧ (q : ℝ) ≤ y) → Disjoint Q₁ Q₂ →
      1 ≤ w → 2 * w ≤ Q₁.card → (Q₁.card : ℝ) ≤ y → (Q₁.card : ℝ) ≤ y ^ ρ * w →
      (∀ S ⊆ Q₂, (S.card : ℝ) ≤ y ^ ρ → ∀ χ : DirichletCharacter ℂ (∏ q ∈ S, q), χ ≠ 1 → ∀ β : ℝ,
        y ^ σ ≤ ∑ q ∈ Q₁, distNearestInt (Complex.arg (χ (q : ZMod (∏ q ∈ S, q))) / (2 * Real.pi) - β) ^ 2) →
      ∀ p : ℕ, ((Q₂.filter fun q => q ≡ 1 [MOD p]).card : ℝ) ≤ y ^ ρ →
      1 < ∏ q ∈ Q₂.filter (fun q => q ≡ 1 [MOD p]), q →
      ∀ a : ℕ, Nat.Coprime a (∏ q ∈ Q₂.filter (fun q => q ≡ 1 [MOD p]), q) →
        |(((Nat.divisors (∏ q ∈ Q₁, q)).filter fun d => d.primeFactors.card = w ∧
              d ≡ a [MOD ∏ q ∈ Q₂.filter (fun q => q ≡ 1 [MOD p]), q]).card : ℝ) -
            (((Nat.divisors (∏ q ∈ Q₁, q)).filter fun d => d.primeFactors.card = w).card : ℝ) /
              (Nat.totient (∏ q ∈ Q₂.filter (fun q => q ≡ 1 [MOD p]), q) : ℝ)| ≤
          (((Nat.divisors (∏ q ∈ Q₁, q)).filter fun d => d.primeFactors.card = w).card : ℝ) /
              (Nat.totient (∏ q ∈ Q₂.filter (fun q => q ≡ 1 [MOD p]), q) : ℝ) / y := by
  classical
  -- the asymptotic input
  have hr1 : 0 < σ - 2 * ρ := by linarith
  have hr2 : 0 < σ - ρ := by linarith
  have ev1 := (isLittleO_log_rpow_atTop hr1).bound (show (0 : ℝ) < 1 / 4 by norm_num)
  have ev2 := (isLittleO_log_rpow_atTop hr2).bound (show (0 : ℝ) < 1 / 4 by norm_num)
  have ev3 := (tendsto_rpow_atTop hr2).eventually_ge_atTop (Real.log 2)
  have ev4 := Filter.eventually_ge_atTop (1 : ℝ)
  obtain ⟨y₀, hy₀⟩ := Filter.eventually_atTop.1 (((ev1.and ev2).and ev3).and ev4)
  refine ⟨y₀, fun y hy w Q₁ Q₂ hQ hdisj hw h2w hQ1y hQ1w h7V p hS₂ hL a ha => ?_⟩
  obtain ⟨⟨⟨e1, e2⟩, e3⟩, hy1⟩ := hy₀ y hy
  have hy0 : 0 < y := by linarith
  have hlogy : 0 ≤ Real.log y := Real.log_nonneg hy1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlogy,
    abs_of_nonneg (Real.rpow_nonneg hy0.le _)] at e1 e2
  -- notation
  set S₂ := Q₂.filter fun q => q ≡ 1 [MOD p] with hS₂def
  set L := ∏ q ∈ S₂, q with hLdef
  haveI : NeZero L := ⟨by omega⟩
  set ω := Q₁.card with hω
  have hQ₁p : ∀ q ∈ Q₁, q.Prime := fun q hq => (hQ q (Finset.mem_union_left _ hq)).1
  have hS₂p : ∀ q ∈ S₂, q.Prime := fun q hq => (hQ q (Finset.mem_union_right _ (Finset.filter_subset _ _ hq))).1
  have hωpos : 0 < ω := by omega
  have hωr : (0 : ℝ) < ω := by exact_mod_cast hωpos
  set ε : ℝ := (w : ℝ) / ω with hεdef
  have hε0 : 0 < ε := by positivity
  have hε2 : ε ≤ 1 / 2 := by
    rw [hεdef, div_le_iff₀ hωr]
    have : (2 * w : ℝ) ≤ ω := by exact_mod_cast h2w
    linarith
  set P₀ : ℝ := ε ^ w * (1 - ε) ^ (ω - w) with hP₀
  have h1ε : 0 < 1 - ε := by linarith
  have hP₀pos : 0 < P₀ := mul_pos (pow_pos hε0 _) (pow_pos h1ε _)
  -- divisors as products
  have hD := divisors_eq_image Q₁ hQ₁p w (fun _ => True)
  simp only [and_true] at hD
  have hDa := divisors_eq_image Q₁ hQ₁p w (fun d => d ≡ a [MOD L])
  rw [hD, hDa, Finset.card_image_of_injOn (prod_inj_on Q₁ hQ₁p w _ (Finset.filter_subset _ _)),
    Finset.filter_true, Finset.card_image_of_injOn (prod_inj_on Q₁ hQ₁p w _ (Finset.Subset.refl _)),
    Finset.card_powersetCard]
  set cnt : ℕ := ((Q₁.powersetCard w).filter (fun U => (∏ q ∈ U, q) ≡ a [MOD L])).card with hcnt
  set B : ℕ := ω.choose w with hB
  -- units
  have hcopU : ∀ U ∈ Q₁.powersetCard w, IsUnit (((∏ q ∈ U, q : ℕ)) : ZMod L) := by
    intro U hU
    rw [ZMod.isUnit_iff_coprime]
    refine Nat.Coprime.prod_left fun q hq => Nat.Coprime.prod_right fun r hr => ?_
    have hqQ : q ∈ Q₁ := (Finset.mem_powersetCard.1 hU).1 hq
    have hrQ : r ∈ Q₂ := Finset.filter_subset _ _ hr
    refine (Nat.coprime_primes (hQ₁p q hqQ) (hS₂p r hr)).2 ?_
    rintro rfl
    exact Finset.disjoint_left.1 hdisj hqQ hrQ
  have hunitq : ∀ q ∈ Q₁, IsUnit ((q : ℕ) : ZMod L) := by
    intro q hq
    rw [ZMod.isUnit_iff_coprime]
    refine Nat.Coprime.prod_right fun r hr => ?_
    refine (Nat.coprime_primes (hQ₁p q hq) (hS₂p r hr)).2 ?_
    rintro rfl
    exact Finset.disjoint_left.1 hdisj hq (Finset.filter_subset _ _ hr)
  have haunit : IsUnit ((a : ℕ) : ZMod L) := (ZMod.isUnit_iff_coprime a L).2 ha
  -- the Fourier coefficient
  set N := ω + 1 with hN
  set F : DirichletCharacter ℂ L → ℂ := fun χ => (1 / ((N : ℕ) : ℂ)) * ∑ k ∈ Finset.range N,
      ephase (-((k : ℝ) * w / (N : ℕ))) *
        ∏ q ∈ Q₁, (((1 - ε : ℝ) : ℂ) + (ε : ℂ) * ephase ((k : ℝ) / (N : ℕ)) * χ (q : ZMod L)) with hF
  have hFval : ∀ χ : DirichletCharacter ℂ L, F χ =
      (P₀ : ℂ) * ∑ U ∈ Q₁.powersetCard w, χ (((∏ q ∈ U, q : ℕ)) : ZMod L) := by
    intro χ
    have := fourier_expand Q₁ ε (fun q => χ (q : ZMod L)) w (by omega)
    simp only [hF]
    rw [this]
    congr 1
    refine Finset.sum_congr rfl fun U _ => ?_
    rw [Nat.cast_prod, map_prod]
  -- orthogonality
  have horth : ∑ χ : DirichletCharacter ℂ L, χ ((a : ℕ) : ZMod L)⁻¹ * F χ = (P₀ : ℂ) * (L.totient : ℂ) * cnt := by
    simp_rw [hFval, Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ U ∈ Q₁.powersetCard w, ∑ χ : DirichletCharacter ℂ L,
        χ ((a : ℕ) : ZMod L)⁻¹ * ((P₀ : ℂ) * χ (((∏ q ∈ U, q : ℕ)) : ZMod L)) =
        (P₀ : ℂ) * (if (∏ q ∈ U, q) ≡ a [MOD L] then (L.totient : ℂ) else 0) := by
      intro U _
      have h := DirichletCharacter.sum_char_inv_mul_char_eq ℂ haunit (((∏ q ∈ U, q : ℕ)) : ZMod L)
      calc ∑ χ : DirichletCharacter ℂ L, χ ((a : ℕ) : ZMod L)⁻¹ * ((P₀ : ℂ) * χ (((∏ q ∈ U, q : ℕ)) : ZMod L))
          = (P₀ : ℂ) * ∑ χ : DirichletCharacter ℂ L, χ ((a : ℕ) : ZMod L)⁻¹ * χ (((∏ q ∈ U, q : ℕ)) : ZMod L) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun χ _ => ?_; ring
        _ = _ := by
            rw [h]
            congr 1
            by_cases hc : (∏ q ∈ U, q) ≡ a [MOD L]
            · rw [if_pos ((ZMod.natCast_eq_natCast_iff _ _ _).2 hc.symm), if_pos hc]
            · rw [if_neg (fun h' => hc ((ZMod.natCast_eq_natCast_iff _ _ _).1 h').symm), if_neg hc]
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum, ← Finset.sum_filter]
    rw [Finset.sum_const, nsmul_eq_mul, hcnt]
    ring
  -- the principal character
  have hF1 : F 1 = (P₀ : ℂ) * B := by
    rw [hFval 1, Finset.sum_congr rfl (fun U hU => MulChar.one_apply (hcopU U hU)), Finset.sum_const,
      Finset.card_powersetCard, nsmul_eq_mul, mul_one]
  have hainv : IsUnit (((a : ℕ) : ZMod L)⁻¹) := by
    rw [show ((a : ℕ) : ZMod L) = (haunit.unit : ZMod L) from rfl, ZMod.inv_coe_unit]
    exact Units.isUnit _
  -- the non-principal characters
  have hχq : ∀ (χ : DirichletCharacter ℂ L), ∀ q ∈ Q₁,
      χ (q : ZMod L) = ephase (Complex.arg (χ (q : ZMod L)) / (2 * Real.pi)) := by
    intro χ q hq
    have h1 : ‖χ (q : ZMod L)‖ = 1 := by
      have := DirichletCharacter.unit_norm_eq_one χ (hunitq q hq).unit
      simpa using this
    exact unit_eq_ephase _ h1
  set X : ℝ := Real.exp (-(8 * ε * (1 - ε) * y ^ σ)) with hX
  have hbound : ∀ χ : DirichletCharacter ℂ L, χ ≠ 1 → ‖F χ‖ ≤ X := by
    intro χ hχ
    have hk : ∀ k ∈ Finset.range N, ‖ephase (-((k : ℝ) * w / (N : ℕ))) *
        ∏ q ∈ Q₁, (((1 - ε : ℝ) : ℂ) + (ε : ℂ) * ephase ((k : ℝ) / (N : ℕ)) * χ (q : ZMod L))‖ ≤ X := by
      intro k _
      set t : ℝ := (k : ℝ) / (N : ℕ) with ht
      rw [norm_mul, show ‖ephase (-((k : ℝ) * w / (N : ℕ)))‖ = 1 by simp [ephase, Complex.norm_exp],
        one_mul, norm_prod]
      have hfac : ∀ q ∈ Q₁, ‖((1 - ε : ℝ) : ℂ) + (ε : ℂ) * ephase t * χ (q : ZMod L)‖ ≤
          Real.exp (-(8 * ε * (1 - ε) *
            distNearestInt (Complex.arg (χ (q : ZMod L)) / (2 * Real.pi) - (-t)) ^ 2)) := by
        intro q hq
        have he : (ε : ℂ) * ephase t * χ (q : ZMod L) =
            (ε : ℂ) * ephase (Complex.arg (χ (q : ZMod L)) / (2 * Real.pi) - (-t)) := by
          conv_lhs => rw [hχq χ q hq]
          rw [mul_assoc]
          congr 1
          simp only [ephase]
          rw [← Complex.exp_add]
          congr 1
          push_cast
          ring
        rw [he]
        exact lemma_7_2_jordan ε hε0.le (by linarith) _
      calc ∏ q ∈ Q₁, ‖((1 - ε : ℝ) : ℂ) + (ε : ℂ) * ephase t * χ (q : ZMod L)‖
          ≤ ∏ q ∈ Q₁, Real.exp (-(8 * ε * (1 - ε) *
              distNearestInt (Complex.arg (χ (q : ZMod L)) / (2 * Real.pi) - (-t)) ^ 2)) :=
            Finset.prod_le_prod (fun q _ => norm_nonneg _) hfac
        _ = Real.exp (-(8 * ε * (1 - ε) * ∑ q ∈ Q₁,
              distNearestInt (Complex.arg (χ (q : ZMod L)) / (2 * Real.pi) - (-t)) ^ 2)) := by
            rw [← Real.exp_sum]
            congr 1
            rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        _ ≤ X := by
            rw [hX]
            apply Real.exp_le_exp.2
            have h7 := h7V S₂ (Finset.filter_subset _ _) hS₂ χ hχ (-t)
            have hc : 0 ≤ 8 * ε * (1 - ε) := by nlinarith
            nlinarith
    calc ‖F χ‖ ≤ ‖(1 / ((N : ℕ) : ℂ))‖ * ∑ k ∈ Finset.range N, ‖ephase (-((k : ℝ) * w / (N : ℕ))) *
          ∏ q ∈ Q₁, (((1 - ε : ℝ) : ℂ) + (ε : ℂ) * ephase ((k : ℝ) / (N : ℕ)) * χ (q : ZMod L))‖ := by
          simp only [hF]
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
      _ ≤ ‖(1 / ((N : ℕ) : ℂ))‖ * ∑ k ∈ Finset.range N, X :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hk) (norm_nonneg _)
      _ = X := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, norm_div, norm_one,
            Complex.norm_natCast]
          have : ((N : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp
  -- assemble
  have hcardχ : ((Finset.univ : Finset (DirichletCharacter ℂ L)).card : ℝ) = L.totient := by
    rw [Finset.card_univ, Fintype.card_eq_nat_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ L]
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset (DirichletCharacter ℂ L))
    (fun χ => χ ((a : ℕ) : ZMod L)⁻¹ * F χ) (Finset.mem_univ 1)
  rw [horth, MulChar.one_apply hainv, one_mul, hF1] at hsplit
  set E : ℂ := ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ L)).erase 1, χ ((a : ℕ) : ZMod L)⁻¹ * F χ
    with hE
  have hEnorm : ‖E‖ ≤ L.totient * X := by
    calc ‖E‖ ≤ ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ L)).erase 1,
          ‖χ ((a : ℕ) : ZMod L)⁻¹ * F χ‖ := norm_sum_le _ _
      _ ≤ ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ L)).erase 1, X := by
          refine Finset.sum_le_sum fun χ hχ => ?_
          rw [norm_mul]
          have h1 : ‖χ ((a : ℕ) : ZMod L)⁻¹‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
          have h2 := hbound χ (Finset.ne_of_mem_erase hχ)
          calc ‖χ ((a : ℕ) : ZMod L)⁻¹‖ * ‖F χ‖ ≤ 1 * X :=
                mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
            _ = X := one_mul X
      _ ≤ ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ L)), X :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            (fun _ _ _ => (Real.exp_pos _).le)
      _ = L.totient * X := by rw [Finset.sum_const, nsmul_eq_mul, hcardχ]
  have hreal : |P₀ * L.totient * cnt - P₀ * B| ≤ L.totient * X := by
    have : ((P₀ * L.totient * cnt - P₀ * B : ℝ) : ℂ) = E := by
      push_cast
      rw [← hsplit]
      ring
    rw [← Real.norm_eq_abs, ← Complex.norm_real, this]
    exact hEnorm
  have hφpos : (0 : ℝ) < L.totient := by exact_mod_cast Nat.totient_pos.2 (by omega)
  have hmode := mode_bound ω w hw h2w
  rw [← hεdef] at hmode
  -- |cnt - B/φ| ≤ X/P₀ ≤ X (ω+1) B
  have hstep1 : |(cnt : ℝ) - B / L.totient| ≤ X / P₀ := by
    have : (cnt : ℝ) - B / L.totient = (P₀ * L.totient * cnt - P₀ * B) / (P₀ * L.totient) := by
      field_simp
    rw [this, abs_div, abs_of_pos (mul_pos hP₀pos hφpos), div_le_div_iff₀ (mul_pos hP₀pos hφpos) hP₀pos]
    calc |P₀ * L.totient * cnt - P₀ * B| * P₀ ≤ (L.totient * X) * P₀ :=
          mul_le_mul_of_nonneg_right hreal hP₀pos.le
      _ = X * (P₀ * L.totient) := by ring
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have hstep2 : X / P₀ ≤ X * (ω + 1) * B := by
    rw [div_le_iff₀ hP₀pos]
    have hX0 : 0 ≤ X := (Real.exp_pos _).le
    calc X = X * 1 := (mul_one X).symm
      _ ≤ X * (((ω : ℝ) + 1) * ((B : ℝ) * ε ^ w * (1 - ε) ^ (ω - w))) :=
          mul_le_mul_of_nonneg_left hmode hX0
      _ = X * (ω + 1) * B * P₀ := by rw [hP₀]; ring
  -- the final size estimate X (ω+1) φ(L) y ≤ 1
  have hεlow : y ^ (-ρ) ≤ ε := by
    rw [hεdef, Real.rpow_neg hy0.le, le_div_iff₀ hωr]
    have hρpos : 0 < y ^ ρ := Real.rpow_pos_of_pos hy0 ρ
    rw [inv_mul_le_iff₀ hρpos]
    linarith
  have hXle : X ≤ Real.exp (-(4 * y ^ (σ - ρ))) := by
    rw [hX]
    apply Real.exp_le_exp.2
    have h1 : 4 * ε ≤ 8 * ε * (1 - ε) := by nlinarith
    have h2 : y ^ (σ - ρ) = y ^ (-ρ) * y ^ σ := by
      rw [← Real.rpow_add hy0]; ring_nf
    have h3 : 0 ≤ y ^ σ := Real.rpow_nonneg hy0.le σ
    have h4 : 4 * y ^ (-ρ) * y ^ σ ≤ 8 * ε * (1 - ε) * y ^ σ :=
      mul_le_mul_of_nonneg_right (show 4 * y ^ (-ρ) ≤ 8 * ε * (1 - ε) by linarith) h3
    rw [h2]
    linarith
  have hLle : (L.totient : ℝ) ≤ Real.exp (y ^ ρ * Real.log y) := by
    have h1 : (L.totient : ℝ) ≤ L := by exact_mod_cast Nat.totient_le L
    have h2 : (L : ℝ) ≤ y ^ S₂.card := by
      rw [hLdef]; push_cast
      calc ∏ q ∈ S₂, (q : ℝ) ≤ ∏ q ∈ S₂, y := Finset.prod_le_prod (fun q _ => Nat.cast_nonneg q)
            (fun q hq => (hQ q (Finset.mem_union_right _ (Finset.filter_subset _ _ hq))).2)
        _ = y ^ S₂.card := Finset.prod_const _
    have h3 : y ^ S₂.card ≤ Real.exp (y ^ ρ * Real.log y) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hy0]
      apply Real.exp_le_exp.2
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hS₂ hlogy
    linarith
  have hωy : ((ω : ℝ) + 1) * y ≤ Real.exp (Real.log 2 + 2 * Real.log y) := by
    rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2), show 2 * Real.log y = Real.log y + Real.log y by ring,
      Real.exp_add, Real.exp_log hy0]
    calc ((ω : ℝ) + 1) * y ≤ (y + y) * y := mul_le_mul_of_nonneg_right (by linarith) hy0.le
      _ = 2 * (y * y) := by ring
  have hexpo : -(4 * y ^ (σ - ρ)) + y ^ ρ * Real.log y + (Real.log 2 + 2 * Real.log y) ≤ 0 := by
    have h1 : y ^ ρ * Real.log y ≤ y ^ ρ * (1 / 4 * y ^ (σ - 2 * ρ)) :=
      mul_le_mul_of_nonneg_left e1 (Real.rpow_nonneg hy0.le ρ)
    have h2 : y ^ ρ * y ^ (σ - 2 * ρ) = y ^ (σ - ρ) := by rw [← Real.rpow_add hy0]; ring_nf
    have h1' : y ^ ρ * Real.log y ≤ 1 / 4 * y ^ (σ - ρ) := by
      calc y ^ ρ * Real.log y ≤ y ^ ρ * (1 / 4 * y ^ (σ - 2 * ρ)) := h1
        _ = 1 / 4 * (y ^ ρ * y ^ (σ - 2 * ρ)) := by ring
        _ = 1 / 4 * y ^ (σ - ρ) := by rw [h2]
    linarith
  have hfinal : X * ((ω : ℝ) + 1) * L.totient * y ≤ 1 := by
    calc X * ((ω : ℝ) + 1) * L.totient * y = X * L.totient * (((ω : ℝ) + 1) * y) := by ring
      _ ≤ Real.exp (-(4 * y ^ (σ - ρ))) * Real.exp (y ^ ρ * Real.log y) *
            Real.exp (Real.log 2 + 2 * Real.log y) := by
          apply mul_le_mul (mul_le_mul hXle hLle (by positivity) (Real.exp_pos _).le) hωy
            (by positivity) (by positivity)
      _ = Real.exp (-(4 * y ^ (σ - ρ)) + y ^ ρ * Real.log y + (Real.log 2 + 2 * Real.log y)) := by
          rw [Real.exp_add (-(4 * y ^ (σ - ρ)) + y ^ ρ * Real.log y), Real.exp_add (-(4 * y ^ (σ - ρ)))]
      _ ≤ 1 := Real.exp_le_one_iff.2 hexpo
  calc |(cnt : ℝ) - B / L.totient| ≤ X * (ω + 1) * B := le_trans hstep1 hstep2
    _ ≤ B / L.totient / y := by
        rw [div_div, le_div_iff₀ (mul_pos hφpos hy0)]
        calc X * (ω + 1) * B * (L.totient * y) = B * (X * ((ω : ℝ) + 1) * L.totient * y) := by ring
          _ ≤ B * 1 := mul_le_mul_of_nonneg_left hfinal hB0
          _ = B := mul_one _
