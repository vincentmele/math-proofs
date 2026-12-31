/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246u_lower`, Prove2Me theorem e06d67ff-d2b9-51a9-b0aa-35cf17ecaddb
  https://prove2.me/theorems/e06d67ff-d2b9-51a9-b0aa-35cf17ecaddb
Submission 5f440760-dd87-4b40-8a65-f1cb44bfacfe by vincentmele,
  submitted 2026-12-30 02:46 UTC, accepted 2026-12-30 02:49 UTC.
Statement by vincentmele, published 2026-12-30 02:15 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 02:49 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246u_lower`;
  4 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_LarsenShiftedCarmichael_larsen_lemma_2
import Theorems.Thm_LarsenShiftedCarmichael_lemma_4_2_minus
import Theorems.Thm_LarsenShiftedCarmichael_p246u_window
import Theorems.Thm_LarsenShiftedCarmichael_p246u_avgp
import Theorems.Thm_LarsenShiftedCarmichael_p246u_fiber
import Theorems.Thm_LarsenShiftedCarmichael_p246u_levels

/-!
# Many cofactors `k` for one modulus `d`

For a prime `p ∈ (x^ι, x^{5ι/4}]` put `d̃ = 2pd`, `x̃ = x/(2p)`, so that `d̃ x̃ = dx`. Larsen's Lemma 2 (Lemma 4.2 for
`a = −1`) with level `δ' = δ − 2ι − 7ι²`, roughness `ε' = ι(1 + 2ι)`, modulus `r = q₀/2` and a class `b_p` with
`p d* b_p ≡ (a₀ − a)/2 (mod r)` gives `≫ x̃ / log² x̃` values `k'` for which `k = 2pk'` has `dk + a` prime,
`P⁻(k/2) > x^ι`, `k/2` composite and `d* k ≡ a₀ − a (mod q₀)`, whenever the Bombieri–Vinogradov hypothesis of
Lemma 2 holds at `d̃`. By `p246u_avgp` that hypothesis fails only on a set of `p` with `Σ 1/p = O(log^{-5} x)`, and
`Σ_p 1/p ≥ 1/6` over the window (`p246u_window`); each `k` arises from at most `1/ι` primes `p`
(`p246u_fiber`).
-/

namespace P246uLower

open Finset

/-- Lemma 2 for both signs, with `natAbs`. -/
private lemma lemma2 (a : ℤ) (ha : a = 1 ∨ a = -1) (ι : ℝ) (hι : 0 < ι) (hι' : ι ≤ 1 / 10) (δ : ℝ) (hδ : 0 < δ)
    (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1 / 5) (C_r c_d : ℝ) (hc_d : 0 < c_d) :
    ∃ c : ℝ, 0 < c ∧ ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ (d r : ℕ) (b : ℤ),
      0 < d → Even d → (d : ℝ) ≤ x ^ δ → c_d * d ≤ (Nat.totient d : ℝ) →
      1 ≤ r → (r : ℝ) ≤ C_r * Real.log x → Int.gcd (b * d + a) r = 1 → Int.gcd b r = 1 →
      (∑ q ∈ (Finset.Icc 1 ⌊x ^ (δ + 2 * (1 + ι) * ε)⌋₊).filter (fun q => d ∣ q),
          LarsenShiftedCarmichael.apError (d * x) q) ≤ x / Real.log x ^ 5 →
      c * x / ((Nat.totient r : ℝ) * Real.log x ^ 2) ≤
        ({k : ℕ | 1 ≤ k ∧ (k : ℝ) ≤ x ∧ (k : ℤ) ≡ b [ZMOD r] ∧ (((d * k : ℕ) : ℤ) + a).natAbs.Prime ∧
          x ^ ε ≤ (k.minFac : ℝ)}.ncard : ℝ) := by
  rcases ha with rfl | rfl
  · obtain ⟨c, hc, x₀, h⟩ := LarsenShiftedCarmichael.larsen_lemma_2 ι hι hι' δ hδ ε hε hε' C_r c_d hc_d
    refine ⟨c, hc, x₀, fun x hx d r b hd hde hdx hphi hr hrx hg1 hg2 hBV => ?_⟩
    have e : {k : ℕ | 1 ≤ k ∧ (k : ℝ) ≤ x ∧ (k : ℤ) ≡ b [ZMOD r] ∧ (((d * k : ℕ) : ℤ) + 1).natAbs.Prime ∧
        x ^ ε ≤ (k.minFac : ℝ)} = {k : ℕ | 1 ≤ k ∧ (k : ℝ) ≤ x ∧ (k : ℤ) ≡ b [ZMOD r] ∧ (d * k + 1).Prime ∧
        x ^ ε ≤ (k.minFac : ℝ)} := by
      ext k; simp only [Set.mem_setOf_eq]
      have : (((d * k : ℕ) : ℤ) + 1).natAbs = d * k + 1 := by omega
      rw [this]
    rw [e]; exact h x hx d r b hd hde hdx hphi hr hrx hg1 hg2 hBV
  · obtain ⟨c, hc, x₀, h⟩ := LarsenShiftedCarmichael.lemma_4_2_minus ι hι hι' δ hδ ε hε hε' C_r c_d hc_d
    refine ⟨c, hc, x₀, fun x hx d r b hd hde hdx hphi hr hrx hg1 hg2 hBV => ?_⟩
    have e : {k : ℕ | 1 ≤ k ∧ (k : ℝ) ≤ x ∧ (k : ℤ) ≡ b [ZMOD r] ∧ (((d * k : ℕ) : ℤ) + -1).natAbs.Prime ∧
        x ^ ε ≤ (k.minFac : ℝ)} = {k : ℕ | 1 ≤ k ∧ (k : ℝ) ≤ x ∧ (k : ℤ) ≡ b [ZMOD r] ∧ (d * k - 1).Prime ∧
        x ^ ε ≤ (k.minFac : ℝ)} := by
      ext k; simp only [Set.mem_setOf_eq]
      have : (((d * k : ℕ) : ℤ) + -1).natAbs.Prime ↔ (d * k - 1).Prime := by
        rcases Nat.eq_zero_or_pos (d * k) with h | h
        · rw [h]; simp [Nat.not_prime_one, Nat.not_prime_zero]
        · have : (((d * k : ℕ) : ℤ) + -1).natAbs = d * k - 1 := by omega
          rw [this]
      rw [this]
    rw [e]
    have hg1' : Int.gcd (b * d - 1) r = 1 := by rw [sub_eq_add_neg]; exact hg1
    exact h x hx d r b hd hde hdx hphi hr hrx hg1' hg2 hBV

/-- The class `b` modulo `r = q₀/2`. -/
private lemma choose_b (q₀ : ℕ) (hq₀ : 0 < q₀) (hq₀e : Even q₀) (a a₀ : ℤ) (ha₀ : Int.gcd a₀ q₀ = 1)
    (ha₀' : Int.gcd (a₀ - a) q₀ = 2) (m : ℕ) (hm : Nat.Coprime m q₀) :
    ∃ b : ℤ, Int.gcd b (q₀ / 2 : ℕ) = 1 ∧ (2 * m * b : ℤ) ≡ a₀ - a [ZMOD q₀] := by
  obtain ⟨r, hr⟩ := hq₀e
  have hq2 : q₀ / 2 = r := by omega
  rw [hq2]
  have hr0 : 0 < r := by omega
  -- `a₀ − a = 2u` with `u` prime to `r`
  have h2 : (2 : ℤ) ∣ a₀ - a := by
    have : (Int.gcd (a₀ - a) q₀ : ℤ) ∣ a₀ - a := Int.gcd_dvd_left _ _
    rw [ha₀'] at this; exact_mod_cast this
  obtain ⟨u, hu⟩ := h2
  have hq : (q₀ : ℤ) = 2 * r := by rw [hr]; push_cast; ring
  have hur : Int.gcd u r = 1 := by
    have : Int.gcd (2 * u) (2 * r) = 2 := by rw [← hu, ← hq]; exact ha₀'
    rw [Int.gcd_mul_left] at this
    simp at this
    omega
  have hmr : Nat.Coprime m r := Nat.Coprime.coprime_dvd_right ⟨2, by omega⟩ hm
  have hcop : IsCoprime (m : ℤ) r := Nat.isCoprime_iff_coprime.2 hmr
  obtain ⟨s, t, hst⟩ := hcop
  refine ⟨s * u, ?_, ?_⟩
  · have h1 : IsCoprime s (r : ℤ) := ⟨m, t, by linarith⟩
    have h2 : IsCoprime u (r : ℤ) := Int.isCoprime_iff_gcd_eq_one.2 hur
    exact Int.isCoprime_iff_gcd_eq_one.1 (h1.mul_left h2)
  · rw [hu, hq]
    have : 2 * (m : ℤ) * (s * u) - 2 * u = 2 * r * (-(t * u)) := by linear_combination (2 * u) * hst
    exact (Int.modEq_iff_dvd.2 ⟨-(t * u), by linear_combination this⟩).symm

/-- `Int.gcd (2mdb + a) r = 1` when `d ≡ d* (mod q₀)` and `2 p d* b ≡ a₀ − a`. -/
private lemma gcd_shift (q₀ : ℕ) (a a₀ : ℤ) (ha₀ : Int.gcd a₀ q₀ = 1) (D Dstar : ℕ) (hD : (D : ℤ) ≡ Dstar [ZMOD q₀])
    (b : ℤ) (hb : (Dstar * b : ℤ) ≡ a₀ - a [ZMOD q₀]) (r : ℕ) (hr : r ∣ q₀) :
    Int.gcd (b * D + a) r = 1 := by
  have h1 : (b * D + a : ℤ) ≡ a₀ [ZMOD q₀] := by
    have h2 : (b * D : ℤ) ≡ b * Dstar [ZMOD q₀] := hD.mul_left b
    have h3 : (b * Dstar : ℤ) ≡ a₀ - a [ZMOD q₀] := by rw [mul_comm]; exact hb
    have := (h2.trans h3).add_right a
    simpa using this
  have h4 : Int.gcd (b * D + a) q₀ = 1 := by
    rw [← Int.gcd_emod, h1, Int.gcd_emod, ha₀]
  have h5 : Int.gcd (b * D + a) r ∣ Int.gcd (b * D + a) q₀ :=
    Int.gcd_dvd_gcd_of_dvd_right _ (by exact_mod_cast hr)
  rw [h4] at h5
  exact Nat.dvd_one.1 h5

private lemma apError_nonneg (X : ℝ) (q : ℕ) : 0 ≤ LarsenShiftedCarmichael.apError X q :=
  Real.iSup_nonneg fun _ => abs_nonneg _

end P246uLower

open P246uLower Finset in
open Classical in
set_option maxHeartbeats 2000000 in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246u_lower (a : ℤ) (ha : a = 1 ∨ a = -1) (q₀ : ℕ) (hq₀ : 0 < q₀) (hq₀e : Even q₀) (a₀ : ℤ)
    (ha₀ : Int.gcd a₀ q₀ = 1) (ha₀' : Int.gcd (a₀ - a) q₀ = 2) (ι δ : ℝ) (hι : 0 < ι)
    (hι' : ι ≤ 1 / 100) (hδ : 4 * ι < δ) (hδ' : δ ≤ 1 / 5) :
    ∃ c : ℝ, 0 < c ∧ ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ d dstar : ℕ, Odd d →
      (d : ℝ) ≤ x ^ (δ - 4 * ι) → d ≤ 2 * Nat.totient d → Nat.Coprime d q₀ → d ≡ dstar [MOD q₀] →
      ∑ q ∈ (Finset.Icc 1 ⌊x ^ δ⌋₊).filter (fun q => 2 * d ∣ q), LarsenShiftedCarmichael.apError ((d : ℝ) * x) q <
        x / Real.log x ^ 10 →
      c * x / Real.log x ^ 2 ≤
        (((Finset.Icc 1 ⌊x⌋₊).filter fun k => Even k ∧ x ^ ι < ((k / 2).minFac : ℝ) ∧
          ¬ (k / 2).Prime ∧ ((dstar * k : ℕ) : ℤ) ≡ a₀ - a [ZMOD q₀] ∧
          (((d * k : ℕ) : ℤ) + a).natAbs.Prime).card : ℝ) := by
  set δ' := δ - 2 * ι - 7 * ι ^ 2 with hδ'def
  set ε' := ι * (1 + 2 * ι) with hε'def
  have hδ'pos : 0 < δ' := by nlinarith
  have hε'pos : 0 < ε' := by positivity
  have hε'5 : ε' ≤ 1 / 5 := by rw [hε'def]; nlinarith
  obtain ⟨cL, hcL, xL, hL2⟩ := lemma2 a ha ι hι (by linarith) δ' hδ'pos ε' hε'pos hε'5 1 (1 / 8) (by norm_num)
  obtain ⟨xW, hW⟩ := LarsenShiftedCarmichael.p246u_window ι hι
  obtain ⟨L₀, hL₀1, hlev⟩ := LarsenShiftedCarmichael.p246u_levels ι δ hι hι' hδ hδ' (q₀ : ℝ) xL
  have hq₀R : (0 : ℝ) < q₀ := by exact_mod_cast hq₀
  refine ⟨ι * cL / (24 * q₀), by positivity,
    max (max xW (Real.exp L₀)) (Real.exp (5 / ι + Real.log q₀ / ι + 1)), ?_⟩
  intro x hx d dstar hodd hdx hdphi hdq hdd hBV
  -- basic sizes
  have hxW : xW ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxL0 : Real.exp L₀ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx2 : Real.exp (5 / ι + Real.log q₀ / ι + 1) ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hxL0
  set L := Real.log x with hLdef
  have hLL₀ : L₀ ≤ L := by have := Real.log_le_log (Real.exp_pos _) hxL0; rwa [Real.log_exp] at this
  have hLbig : 5 / ι + Real.log q₀ / ι + 1 ≤ L := by
    have := Real.log_le_log (Real.exp_pos _) hx2; rwa [Real.log_exp] at this
  have hlq₀ : 0 ≤ Real.log q₀ := Real.log_nonneg (by exact_mod_cast hq₀)
  have hL1 : 1 ≤ L := by
    have : 0 ≤ 5 / ι := by positivity
    have : 0 ≤ Real.log q₀ / ι := by positivity
    linarith
  have hx1 : 1 < x := by
    have : Real.exp 0 < x := lt_of_lt_of_le (Real.exp_lt_exp.2 (by linarith)) (le_trans (Real.exp_le_exp.2 hL₀1) hxL0)
    rwa [Real.exp_zero] at this
  have hd1 : 1 ≤ d := hodd.pos
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hιL5 : 5 ≤ ι * L := by
    have h1 : 5 / ι ≤ L := by have : 0 ≤ Real.log q₀ / ι := by positivity
                              linarith
    rw [div_le_iff₀ hι] at h1; linarith
  have hZ : 1 < x ^ ι := Real.one_lt_rpow hx1 hι
  have hxιq : (q₀ : ℝ) < x ^ ι := by
    have h1 : Real.log q₀ / ι + 1 ≤ L := by have : 0 ≤ 5 / ι := by positivity
                                            linarith
    have h2 : Real.log q₀ < ι * L := by
      rw [div_add_one hι.ne', div_le_iff₀ hι] at h1; linarith
    rw [← Real.log_lt_log_iff hq₀R (Real.rpow_pos_of_pos hx0 _), Real.log_rpow hx0]; exact h2
  set r := q₀ / 2 with hr
  have hr1 : 1 ≤ r := by obtain ⟨t, ht⟩ := hq₀e; omega
  have hrq : r ∣ q₀ := Nat.div_dvd_of_dvd (even_iff_two_dvd.1 hq₀e)
  have hrle : r ≤ q₀ := Nat.div_le_self _ _
  have hdstar : Nat.Coprime dstar q₀ := by
    have := Nat.ModEq.gcd_eq hdd; rw [Nat.Coprime, ← this]; exact hdq
  -- the window of primes
  set P := (Finset.Icc 1 ⌊x ^ (5 * ι / 4)⌋₊).filter (fun p : ℕ => p.Prime ∧ x ^ ι < (p : ℝ)) with hP
  have hPmem : ∀ p ∈ P, p.Prime ∧ x ^ ι < (p : ℝ) ∧ (p : ℝ) ≤ x ^ (5 * ι / 4) := by
    intro p hp
    rw [hP, Finset.mem_filter, Finset.mem_Icc] at hp
    exact ⟨hp.2.1, hp.2.2, le_trans (by exact_mod_cast hp.1.2) (Nat.floor_le (by positivity))⟩
  -- the classes `b_p`
  have hbex : ∀ p ∈ P, ∃ b : ℤ, Int.gcd b r = 1 ∧ (2 * (p * dstar : ℕ) * b : ℤ) ≡ a₀ - a [ZMOD q₀] := by
    intro p hp
    have hpp := hPmem p hp
    have hpq : Nat.Coprime p q₀ := by
      rw [Nat.Prime.coprime_iff_not_dvd hpp.1]
      intro h
      have := Nat.le_of_dvd hq₀ h
      have : (p : ℝ) ≤ q₀ := by exact_mod_cast this
      linarith [hpp.2.1]
    obtain ⟨b, hb1, hb2⟩ := choose_b q₀ hq₀ hq₀e a a₀ ha₀ ha₀' (p * dstar) (Nat.Coprime.mul hpq hdstar)
    exact ⟨b, hb1, hb2⟩
  choose! bf hbf using hbex
  -- per `p`: the modulus `2pd`, the length `x/(2p)`, the sets
  set N : ℕ → Finset ℕ := fun p => (Finset.Icc 1 ⌊x / (2 * (p : ℝ))⌋₊).filter (fun k' : ℕ =>
    (k' : ℤ) ≡ bf p [ZMOD r] ∧ ((((2 * p * d) * k' : ℕ) : ℤ) + a).natAbs.Prime ∧
      (x / (2 * (p : ℝ))) ^ ε' ≤ (k'.minFac : ℝ)) with hN
  set F : ℕ → ℝ := fun p => ∑ q ∈ (Finset.Icc 1 ⌊x ^ δ⌋₊).filter (fun q => 2 * p * d ∣ q),
    LarsenShiftedCarmichael.apError ((d : ℝ) * x) q with hF
  set good := P.filter (fun p : ℕ => (∑ q ∈ (Finset.Icc 1 ⌊(x / (2 * (p : ℝ))) ^ (δ' + 2 * (1 + ι) * ε')⌋₊).filter
      (fun q => 2 * p * d ∣ q), LarsenShiftedCarmichael.apError (((2 * p * d : ℕ) : ℝ) * (x / (2 * (p : ℝ)))) q) ≤
        (x / (2 * (p : ℝ))) / Real.log (x / (2 * (p : ℝ))) ^ 5) with hgood
  -- bad primes see a large sum `F p`
  set B := 2 * L ^ 5 with hB
  have hBpos : 0 < B := by positivity
  have hbad : ∀ p ∈ P, p ∉ good → x / (p * B) < F p := by
    intro p hp hng
    have hpp := hPmem p hp
    obtain ⟨_, hE, _, _, _, hlog, hlogpos⟩ := hlev x hx1 hLL₀ d p hd1 hdx hpp.2.1 hpp.2.2
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.1.pos
    rw [hgood, Finset.mem_filter] at hng
    push Not at hng
    have h1 := hng hp
    -- the Lemma 2 sum is at most `F p`
    have hsub : (Finset.Icc 1 ⌊(x / (2 * (p : ℝ))) ^ (δ' + 2 * (1 + ι) * ε')⌋₊).filter (fun q => 2 * p * d ∣ q) ⊆
        (Finset.Icc 1 ⌊x ^ δ⌋₊).filter (fun q => 2 * p * d ∣ q) := by
      intro q hq
      rw [Finset.mem_filter, Finset.mem_Icc] at hq ⊢
      exact ⟨⟨hq.1.1, le_trans hq.1.2 (Nat.floor_le_floor hE)⟩, hq.2⟩
    have heq : ((2 * p * d : ℕ) : ℝ) * (x / (2 * (p : ℝ))) = (d : ℝ) * x := by
      push_cast; field_simp
    have h2 : (∑ q ∈ (Finset.Icc 1 ⌊(x / (2 * (p : ℝ))) ^ (δ' + 2 * (1 + ι) * ε')⌋₊).filter
        (fun q => 2 * p * d ∣ q), LarsenShiftedCarmichael.apError (((2 * p * d : ℕ) : ℝ) * (x / (2 * (p : ℝ)))) q) ≤
        F p := by
      rw [heq, hF]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => apError_nonneg _ _)
    have h3 : x / (p * B) ≤ (x / (2 * (p : ℝ))) / Real.log (x / (2 * (p : ℝ))) ^ 5 := by
      have h5 : Real.log (x / (2 * (p : ℝ))) ^ 5 ≤ L ^ 5 := pow_le_pow_left₀ hlogpos.le hlog 5
      have e : x / (p * B) = (x / (2 * (p : ℝ))) / L ^ 5 := by rw [hB]; field_simp
      rw [e]
      exact div_le_div_of_nonneg_left (by positivity) (pow_pos hlogpos 5) h5
    exact lt_of_le_of_lt h3 (lt_of_lt_of_le h1 h2)
  -- the exceptional primes have small reciprocal sum
  have havg := LarsenShiftedCarmichael.p246u_avgp (fun q => LarsenShiftedCarmichael.apError ((d : ℝ) * x) q)
    (fun q => apError_nonneg _ _) ⌊x ^ δ⌋₊ d (x ^ ι) hZ P (fun p hp => ⟨(hPmem p hp).1, (hPmem p hp).2.1⟩) B x
    hBpos hx0
  have hbadsum : ∑ p ∈ P.filter (fun p => p ∉ good), (1 : ℝ) / p ≤ 1 / 12 := by
    have h1 : ∑ p ∈ P.filter (fun p => p ∉ good), (1 : ℝ) / p ≤
        ∑ p ∈ P.filter (fun p => x / (p * B) < ∑ q ∈ (Finset.Icc 1 ⌊x ^ δ⌋₊).filter (fun q => 2 * p * d ∣ q),
          LarsenShiftedCarmichael.apError ((d : ℝ) * x) q), (1 : ℝ) / p := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        rw [Finset.mem_filter] at hp ⊢
        exact ⟨hp.1, hbad p hp.1 hp.2⟩
      · intro _ _ _; positivity
    have hlogX : Real.log (⌊x ^ δ⌋₊ : ℝ) ≤ δ * L := by
      rcases Nat.eq_zero_or_pos ⌊x ^ δ⌋₊ with h0 | h0
      · rw [h0]; simp only [Nat.cast_zero, Real.log_zero]; exact mul_nonneg (by linarith) (by linarith)
      · have := Real.log_le_log (by exact_mod_cast h0) (Nat.floor_le (Real.rpow_nonneg hx0.le δ))
        rwa [Real.log_rpow hx0] at this
    have hlogZ : Real.log (x ^ ι) = ι * L := Real.log_rpow hx0 _
    have hratio : Real.log (⌊x ^ δ⌋₊ : ℝ) / Real.log (x ^ ι) ≤ 1 / (5 * ι) := by
      rw [hlogZ, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hS0 : 0 ≤ ∑ q ∈ (Finset.Icc 1 ⌊x ^ δ⌋₊).filter (fun q => 2 * d ∣ q),
        LarsenShiftedCarmichael.apError ((d : ℝ) * x) q := Finset.sum_nonneg fun q _ => apError_nonneg _ _
    have hlogX0 : 0 ≤ Real.log (⌊x ^ δ⌋₊ : ℝ) := Real.log_natCast_nonneg _
    calc _ ≤ _ := h1
      _ ≤ _ := havg
      _ ≤ B * (1 / (5 * ι)) / x * (x / L ^ 10) := by
          apply mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hratio hBpos.le) hx0.le)
            hBV.le hS0 (by positivity)
      _ = 2 / (5 * ι * L ^ 5) := by rw [hB]; field_simp
      _ ≤ 1 / 12 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have hL5 : L ≤ L ^ 5 := le_self_pow₀ hL1 (by norm_num)
          nlinarith
  -- the good primes have reciprocal sum at least `1/12`
  have hgoodsum : 1 / 12 ≤ ∑ p ∈ good, (1 : ℝ) / p := by
    have h1 := hW x hxW
    have h2 := Finset.sum_filter_add_sum_filter_not P (fun p => p ∈ good) (fun p => (1 : ℝ) / p)
    have h3 : P.filter (fun p => p ∈ good) = good := by
      ext p; rw [Finset.mem_filter]
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨(Finset.mem_filter.1 (hgood ▸ h)).1, h⟩
    rw [h3] at h2
    have : ∑ p ∈ P, (1 : ℝ) / p = ∑ p ∈ (Finset.Icc 1 ⌊x ^ (5 * ι / 4)⌋₊).filter
        (fun p : ℕ => p.Prime ∧ x ^ ι < (p : ℝ)), (1 : ℝ) / p := rfl
    linarith
  -- for a good `p`, Lemma 2 at `2pd` and `x/(2p)`
  have hNp : ∀ p ∈ good, cL * x / (2 * q₀ * L ^ 2) * (1 / (p : ℝ)) ≤ ((N p).card : ℝ) := by
    intro p hp
    have hpP : p ∈ P := (Finset.mem_filter.1 hp).1
    have hBVp := (Finset.mem_filter.1 hp).2
    have hpp := hPmem p hpP
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.1.pos
    obtain ⟨h2pd, _, _, hM, hX0, hlog, hlogpos⟩ := hlev x hx1 hLL₀ d p hd1 hdx hpp.2.1 hpp.2.2
    obtain ⟨hb1, hb2⟩ := hbf p hpP
    have hpos : 0 < 2 * p * d := by have := hpp.1.pos; positivity
    have hev2 : Even (2 * p * d) := ⟨p * d, by ring⟩
    have hphi : 1 / 8 * ((2 * p * d : ℕ) : ℝ) ≤ (Nat.totient (2 * p * d) : ℝ) := by
      have h1 : Nat.totient (2 * p) * Nat.totient d ≤ Nat.totient (2 * p * d) :=
        Nat.totient_super_multiplicative _ _
      have h2 : Nat.totient 2 * Nat.totient p ≤ Nat.totient (2 * p) := Nat.totient_super_multiplicative _ _
      rw [Nat.totient_two, Nat.totient_prime hpp.1, one_mul] at h2
      have h3 : (p - 1) * Nat.totient d ≤ Nat.totient (2 * p * d) :=
        le_trans (Nat.mul_le_mul_right _ h2) h1
      have hp2 := hpp.1.two_le
      have h4 : p * d ≤ 4 * ((p - 1) * Nat.totient d) := by
        have : p ≤ 2 * (p - 1) := by omega
        calc p * d ≤ (2 * (p - 1)) * (2 * Nat.totient d) := Nat.mul_le_mul this hdphi
          _ = 4 * ((p - 1) * Nat.totient d) := by ring
      have h5 : p * d ≤ 4 * Nat.totient (2 * p * d) := le_trans h4 (Nat.mul_le_mul_left _ h3)
      have : ((p * d : ℕ) : ℝ) ≤ 4 * (Nat.totient (2 * p * d) : ℝ) := by exact_mod_cast h5
      push_cast at this ⊢
      linarith
    have hrlog : (r : ℝ) ≤ 1 * Real.log (x / (2 * (p : ℝ))) := by
      have : (r : ℝ) ≤ q₀ := by exact_mod_cast hrle
      linarith
    have hD : ((2 * p * d : ℕ) : ℤ) ≡ ((2 * p * dstar : ℕ) : ℤ) [ZMOD q₀] :=
      Int.natCast_modEq_iff.2 (Nat.ModEq.mul_left (2 * p) hdd)
    have hb : (((2 * p * dstar : ℕ) : ℤ) * bf p : ℤ) ≡ a₀ - a [ZMOD q₀] := by
      have e : (((2 * p * dstar : ℕ) : ℤ) * bf p : ℤ) = (2 * (p * dstar : ℕ) * bf p : ℤ) := by push_cast; ring
      rw [e]; exact hb2
    have hg1 := gcd_shift q₀ a a₀ ha₀ (2 * p * d) (2 * p * dstar) hD (bf p) hb r hrq
    have hL2p := hL2 (x / (2 * (p : ℝ))) hX0 (2 * p * d) r (bf p) hpos hev2 h2pd hphi hr1 hrlog hg1 hb1 hBVp
    have hset : {k : ℕ | 1 ≤ k ∧ (k : ℝ) ≤ x / (2 * (p : ℝ)) ∧ (k : ℤ) ≡ bf p [ZMOD r] ∧
        ((((2 * p * d) * k : ℕ) : ℤ) + a).natAbs.Prime ∧ (x / (2 * (p : ℝ))) ^ ε' ≤ (k.minFac : ℝ)} = ↑(N p) := by
      ext k
      rw [hN]
      simp only [Set.mem_setOf_eq, Finset.coe_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨⟨h1, Nat.le_floor h2⟩, h3, h4, h5⟩
      · rintro ⟨⟨h1, h2⟩, h3, h4, h5⟩
        exact ⟨h1, le_trans (by exact_mod_cast h2) (Nat.floor_le (by positivity)), h3, h4, h5⟩
    rw [hset, Set.ncard_coe_finset] at hL2p
    have hphr : (Nat.totient r : ℝ) ≤ q₀ := by exact_mod_cast (Nat.totient_le r).trans hrle
    have hphr0 : (0 : ℝ) < Nat.totient r := by exact_mod_cast Nat.totient_pos.2 hr1
    have hlog2 : Real.log (x / (2 * (p : ℝ))) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hlogpos.le hlog 2
    calc cL * x / (2 * q₀ * L ^ 2) * (1 / (p : ℝ)) = cL * (x / (2 * (p : ℝ))) / (q₀ * L ^ 2) := by
          field_simp
      _ ≤ cL * (x / (2 * (p : ℝ))) / ((Nat.totient r : ℝ) * Real.log (x / (2 * (p : ℝ))) ^ 2) := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          exact mul_le_mul hphr hlog2 (by positivity) (by positivity)
      _ ≤ _ := hL2p
  -- summing over the good primes
  have hsumN : cL * x / (24 * q₀ * L ^ 2) ≤ ∑ p ∈ good, ((N p).card : ℝ) := by
    calc cL * x / (24 * q₀ * L ^ 2) = cL * x / (2 * q₀ * L ^ 2) * (1 / 12) := by field_simp; ring
      _ ≤ cL * x / (2 * q₀ * L ^ 2) * ∑ p ∈ good, (1 : ℝ) / p :=
          mul_le_mul_of_nonneg_left hgoodsum (by positivity)
      _ = ∑ p ∈ good, cL * x / (2 * q₀ * L ^ 2) * (1 / (p : ℝ)) := by rw [Finset.mul_sum]
      _ ≤ _ := Finset.sum_le_sum hNp
  -- the fibres
  have hNmem : ∀ p ∈ good, ∀ k' ∈ N p, 1 ≤ k' ∧ ((2 * p * k' : ℕ) : ℝ) ≤ x := by
    intro p hp k' hk'
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hPmem p (Finset.mem_filter.1 hp).1).1.pos
    rw [hN, Finset.mem_filter, Finset.mem_Icc] at hk'
    refine ⟨hk'.1.1, ?_⟩
    have h1 : (k' : ℝ) ≤ x / (2 * (p : ℝ)) := le_trans (by exact_mod_cast hk'.1.2) (Nat.floor_le (by positivity))
    push_cast
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hfib := LarsenShiftedCarmichael.p246u_fiber x (x ^ ι) hZ good
    (fun p hp => ⟨(hPmem p (Finset.mem_filter.1 hp).1).1, (hPmem p (Finset.mem_filter.1 hp).1).2.1⟩) N hNmem
  have hlogZ : Real.log x / Real.log (x ^ ι) = 1 / ι := by
    have hLne : Real.log x ≠ 0 := by rw [← hLdef]; linarith
    rw [Real.log_rpow hx0]; field_simp
  rw [hlogZ] at hfib
  -- the products lie in the target set
  set U := good.biUnion fun p => (N p).image fun k' => 2 * p * k' with hU
  have hUsub : U ⊆ (Finset.Icc 1 ⌊x⌋₊).filter fun k => Even k ∧ x ^ ι < ((k / 2).minFac : ℝ) ∧
      ¬ (k / 2).Prime ∧ ((dstar * k : ℕ) : ℤ) ≡ a₀ - a [ZMOD q₀] ∧ (((d * k : ℕ) : ℤ) + a).natAbs.Prime := by
    intro n hn
    rw [hU, Finset.mem_biUnion] at hn
    obtain ⟨p, hp, hn⟩ := hn
    rw [Finset.mem_image] at hn
    obtain ⟨k', hk', rfl⟩ := hn
    have hpP : p ∈ P := (Finset.mem_filter.1 hp).1
    have hpp := hPmem p hpP
    obtain ⟨_, _, hrough, _, _, _, _⟩ := hlev x hx1 hLL₀ d p hd1 hdx hpp.2.1 hpp.2.2
    obtain ⟨hk1, hkx⟩ := hNmem p hp k' hk'
    have hk'' := hk'
    rw [hN, Finset.mem_filter] at hk''
    obtain ⟨_, hmod, hprime, hmin⟩ := hk''
    have hxι1 : (1 : ℝ) < x ^ ι := hZ
    have hk'ne : k' ≠ 1 := by
      rintro rfl
      simp only [Nat.minFac_one, Nat.cast_one] at hmin
      linarith
    have hdiv : 2 * p * k' / 2 = p * k' := by
      rw [mul_assoc]; exact Nat.mul_div_cancel_left _ (by norm_num)
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨Nat.mul_pos (Nat.mul_pos two_pos hpp.1.pos) hk1, Nat.le_floor hkx⟩, ⟨p * k', by ring⟩, ?_, ?_, ?_, ?_⟩
    · rw [hdiv]
      have hpk1 : p * k' ≠ 1 := by
        intro h; exact hpp.1.one_lt.ne' (Nat.eq_one_of_mul_eq_one_right h)
      have hq := Nat.minFac_prime hpk1
      rcases (Nat.Prime.dvd_mul hq).1 (Nat.minFac_dvd (p * k')) with h | h
      · have : (p * k').minFac = p := (Nat.prime_dvd_prime_iff_eq hq hpp.1).1 h
        rw [this]; exact hpp.2.1
      · have : k'.minFac ≤ (p * k').minFac := Nat.minFac_le_of_dvd hq.two_le h
        have : (k'.minFac : ℝ) ≤ ((p * k').minFac : ℝ) := by exact_mod_cast this
        linarith
    · rw [hdiv]; exact Nat.not_prime_mul hpp.1.one_lt.ne' hk'ne
    · -- the class modulo `q₀`
      obtain ⟨hb1, hb2⟩ := hbf p hpP
      have hq2 : (q₀ : ℤ) = 2 * (r : ℤ) := by
        obtain ⟨t, ht⟩ := hq₀e; rw [hr, ht]; push_cast; omega
      have h1 : (2 * (k' : ℤ)) ≡ 2 * bf p [ZMOD 2 * r] := hmod.mul_left' (c := 2)
      rw [← hq2] at h1
      have h2 := h1.mul_left ((p * dstar : ℕ) : ℤ)
      have e : ((dstar * (2 * p * k') : ℕ) : ℤ) = ((p * dstar : ℕ) : ℤ) * (2 * (k' : ℤ)) := by push_cast; ring
      rw [e]
      refine h2.trans ?_
      have e2 : ((p * dstar : ℕ) : ℤ) * (2 * bf p) = 2 * ((p * dstar : ℕ) : ℤ) * bf p := by ring
      rw [e2]; exact hb2
    · have e : d * (2 * p * k') = 2 * p * d * k' := by ring
      rw [e]; exact hprime
  have hUcard := Finset.card_le_card hUsub
  have hfin : ι * (cL * x / (24 * q₀ * L ^ 2)) ≤ (U.card : ℝ) := by
    have h1 : ι * ∑ p ∈ good, ((N p).card : ℝ) ≤ U.card := by
      have := mul_le_mul_of_nonneg_left hfib hι.le
      rw [← mul_assoc, mul_one_div_cancel hι.ne', one_mul] at this
      exact this
    exact le_trans (mul_le_mul_of_nonneg_left hsumN hι.le) h1
  calc ι * cL / (24 * q₀) * x / L ^ 2 = ι * (cL * x / (24 * q₀ * L ^ 2)) := by field_simp
    _ ≤ (U.card : ℝ) := hfin
    _ ≤ _ := by exact_mod_cast hUcard
