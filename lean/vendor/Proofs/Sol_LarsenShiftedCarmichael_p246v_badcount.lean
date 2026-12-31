/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246v_badcount`, Prove2Me theorem f1c06194-8140-5f8a-85c9-f5ea94185f70
  https://prove2.me/theorems/f1c06194-8140-5f8a-85c9-f5ea94185f70
Submission 6cd56660-3834-42ee-a17a-dbf081c156ae by vincentmele,
  submitted 2026-12-29 21:24 UTC, accepted 2026-12-29 21:25 UTC.
Statement by vincentmele, published 2026-12-29 21:24 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-29 21:25 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246v_badcount`;
  2 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_LarsenShiftedCarmichael_p246v_divdensity

/-!
Few divisors `d ∣ N` with `ω(d) = w` share a large factor with a given modulus `q`.

If `(q, 2d) > 2q/L` then `g = (q, d)` (`d` is odd) is a divisor of `m = (q, N)` with `g > q/L`. There are at most
`L` such `g` (the map `g ↦ m/g` is injective into `[1, L)`), each `g` has `ω(g) ≥ log g / log P > log(q/L)/log P`
prime factors, and by the divisor density lemma at most `2^{-ω(g)} |𝒟|` divisors `d ∈ 𝒟` are multiples of `g`.
-/

open LarsenShiftedCarmichael Finset

namespace PaBadCount

private lemma gcd_two_mul_le (q d : ℕ) (hq : 1 ≤ q) : Nat.gcd q (2 * d) ≤ 2 * Nat.gcd q d := by
  have h1 : Nat.gcd q (2 * d) ∣ Nat.gcd (2 * q) (2 * d) :=
    Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (Dvd.intro_left 2 rfl)) (Nat.gcd_dvd_right _ _)
  rw [Nat.gcd_mul_left] at h1
  exact Nat.le_of_dvd (by have := Nat.gcd_pos_of_pos_left d hq; omega) h1

/-- A squarefree `g` whose prime factors are at most `P` is at most `P^{ω(g)}`. -/
private lemma le_pow_omega (g : ℕ) (hg : Squarefree g) (P : ℝ) (hNP : ∀ p ∈ g.primeFactors, (p : ℝ) ≤ P) :
    (g : ℝ) ≤ P ^ g.primeFactors.card := by
  have h : (g : ℝ) = ∏ p ∈ g.primeFactors, (p : ℝ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hg]
  rw [h, ← Finset.prod_const]
  exact Finset.prod_le_prod (fun p _ => Nat.cast_nonneg p) hNP

end PaBadCount

open PaBadCount in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246v_badcount (N w : ℕ) (hN : Squarefree N) (hodd : ¬ 2 ∣ N)
    (hw : 2 * w < N.primeFactors.card) (P : ℝ) (hP : 1 < P)
    (hNP : ∀ p ∈ N.primeFactors, (p : ℝ) ≤ P) (q : ℕ) (hq : 1 ≤ q) (L : ℝ) (hL : 1 ≤ L) :
    ((((Nat.divisors N).filter fun d => d.primeFactors.card = w).filter
        fun d => 2 * (q : ℝ) / L < (Nat.gcd q (2 * d) : ℝ)).card : ℝ) ≤
      L * (((Nat.divisors N).filter fun d => d.primeFactors.card = w).card : ℝ) *
        (1 / 2 : ℝ) ^ (Real.log (q / L) / Real.log P) := by
  classical
  have hN0 : N ≠ 0 := hN.ne_zero
  set D := (Nat.divisors N).filter fun d => d.primeFactors.card = w with hD
  set m := Nat.gcd q N with hm
  have hm0 : m ≠ 0 := by rw [hm]; exact (Nat.gcd_pos_of_pos_left N hq).ne'
  have hL0 : 0 < L := by linarith
  have hqL : 0 < (q : ℝ) / L := div_pos (by exact_mod_cast hq) hL0
  have hlogP : 0 < Real.log P := Real.log_pos hP
  set e := Real.log (q / L) / Real.log P with he
  set G := (Nat.divisors m).filter fun g : ℕ => (q : ℝ) / L < (g : ℝ) with hG
  -- each bad `d` is a multiple of some `g ∈ G`
  have hsub : D.filter (fun d => 2 * (q : ℝ) / L < (Nat.gcd q (2 * d) : ℝ)) ⊆
      G.biUnion fun g => (Nat.divisors N).filter fun d => d.primeFactors.card = w ∧ g ∣ d := by
    intro d hd
    rw [Finset.mem_filter, hD, Finset.mem_filter] at hd
    rw [Finset.mem_biUnion]
    refine ⟨Nat.gcd q d, ?_, ?_⟩
    · rw [hG, Finset.mem_filter, Nat.mem_divisors]
      refine ⟨⟨Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
        ((Nat.gcd_dvd_right _ _).trans (Nat.dvd_of_mem_divisors hd.1.1)), hm0⟩, ?_⟩
      have h1 := gcd_two_mul_le q d hq
      have h2 : (Nat.gcd q (2 * d) : ℝ) ≤ 2 * (Nat.gcd q d : ℝ) := by exact_mod_cast h1
      have h3 := hd.2
      rw [mul_div_assoc] at h3
      linarith
    · rw [Finset.mem_filter]
      exact ⟨hd.1.1, hd.1.2, Nat.gcd_dvd_right _ _⟩
  -- the bound for each `g ∈ G`
  have hterm : ∀ g ∈ G,
      ((((Nat.divisors N).filter fun d => d.primeFactors.card = w ∧ g ∣ d).card : ℕ) : ℝ) ≤
        (D.card : ℝ) * (1 / 2 : ℝ) ^ e := by
    intro g hg
    rw [hG, Finset.mem_filter, Nat.mem_divisors] at hg
    have hgN : g ∣ N := hg.1.1.trans (Nat.gcd_dvd_right _ _)
    have h1 := LarsenShiftedCarmichael.p246v_divdensity N w hN hw g hgN
    rw [← hD] at h1
    refine h1.trans ?_
    rw [div_eq_mul_one_div]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hgsq : Squarefree g := hN.squarefree_of_dvd hgN
    have hgP := le_pow_omega g hgsq P (fun p hp =>
      hNP p (Nat.primeFactors_mono hgN hN0 hp))
    have hgpos : 0 < (g : ℝ) := lt_trans hqL hg.2
    have hlog : Real.log ((q : ℝ) / L) ≤ (g.primeFactors.card : ℝ) * Real.log P := by
      have := Real.log_le_log hgpos hgP
      rw [Real.log_pow] at this
      linarith [Real.log_lt_log hqL hg.2]
    have hexp : e ≤ (g.primeFactors.card : ℝ) := by
      rw [he, div_le_iff₀ hlogP]; exact hlog
    rw [← one_div_pow, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hexp
  -- the number of `g ∈ G` is at most `L`
  have hGcard : (G.card : ℝ) ≤ L := by
    have hinj : Set.InjOn (fun g => m / g) (G : Set ℕ) := by
      intro a ha b hb hab
      simp only [hG, Finset.coe_filter, Nat.mem_divisors, Set.mem_setOf_eq] at ha hb
      simp only at hab
      rw [← Nat.div_div_self ha.1.1 hm0, hab, Nat.div_div_self hb.1.1 hm0]
    have hmaps : Set.MapsTo (fun g => m / g) (G : Set ℕ) (Finset.Ico 1 ⌈L⌉₊ : Set ℕ) := by
      intro g hg
      simp only [hG, Finset.coe_filter, Nat.mem_divisors, Set.mem_setOf_eq] at hg
      simp only [Finset.coe_Ico, Set.mem_Ico]
      have hgpos : 0 < g := Nat.pos_of_dvd_of_pos hg.1.1 (Nat.pos_of_ne_zero hm0)
      have hgm : g ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hg.1.1
      refine ⟨Nat.div_pos hgm hgpos, ?_⟩
      have hmq : (m : ℝ) ≤ q := by
        exact_mod_cast Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left q N)
      have hdiv : ((m / g : ℕ) : ℝ) = (m : ℝ) / g := by
        rw [Nat.cast_div hg.1.1 (by exact_mod_cast hgpos.ne')]
      have hgr : (0 : ℝ) < g := by exact_mod_cast hgpos
      have hlt : ((m / g : ℕ) : ℝ) < L := by
        rw [hdiv, div_lt_iff₀ hgr]
        have := hg.2
        rw [div_lt_iff₀ hL0] at this
        nlinarith
      have hceil : L ≤ (⌈L⌉₊ : ℝ) := Nat.le_ceil L
      exact_mod_cast lt_of_lt_of_le hlt hceil
    have hc := Finset.card_le_card_of_injOn _ hmaps hinj
    rw [Nat.card_Ico] at hc
    have hc' : (G.card : ℝ) ≤ ((⌈L⌉₊ - 1 : ℕ) : ℝ) := by exact_mod_cast hc
    have hceil1 : 1 ≤ ⌈L⌉₊ := Nat.one_le_iff_ne_zero.2 (by
      intro h; rw [Nat.ceil_eq_zero] at h; linarith)
    rw [Nat.cast_sub hceil1, Nat.cast_one] at hc'
    have := Nat.ceil_lt_add_one hL0.le
    linarith
  -- assemble
  calc ((D.filter fun d => 2 * (q : ℝ) / L < (Nat.gcd q (2 * d) : ℝ)).card : ℝ)
      ≤ ((G.biUnion fun g => (Nat.divisors N).filter fun d =>
          d.primeFactors.card = w ∧ g ∣ d).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ g ∈ G, ((((Nat.divisors N).filter fun d => d.primeFactors.card = w ∧ g ∣ d).card : ℕ) : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _g ∈ G, (D.card : ℝ) * (1 / 2 : ℝ) ^ e := Finset.sum_le_sum hterm
    _ = (G.card : ℝ) * ((D.card : ℝ) * (1 / 2 : ℝ) ^ e) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ L * ((D.card : ℝ) * (1 / 2 : ℝ) ^ e) :=
        mul_le_mul_of_nonneg_right hGcard (by positivity)
    _ = L * (D.card : ℝ) * (1 / 2 : ℝ) ^ e := by ring
