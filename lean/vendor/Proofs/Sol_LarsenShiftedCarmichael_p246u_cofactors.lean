/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246u_cofactors`, Prove2Me theorem 4d439c5f-8680-510c-a2b4-f2a74456ad65
  https://prove2.me/theorems/4d439c5f-8680-510c-a2b4-f2a74456ad65
Submission 02f1629b-d7c2-4a45-a2b6-f3a18dd0f549 by vincentmele,
  submitted 2026-12-30 02:58 UTC, accepted 2026-12-30 03:04 UTC.
Statement by vincentmele, published 2026-12-30 02:13 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 03:04 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246u_cofactors`;
  2 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_LarsenShiftedCarmichael_p246u_s5
import Theorems.Thm_LarsenShiftedCarmichael_p246u_kstar
import Theorems.Thm_LarsenShiftedCarmichael_p246u_divisors
import Theorems.Thm_LarsenShiftedCarmichael_p246u_scale
import Theorems.Thm_LarsenShiftedCarmichael_p246u_kernel

/-!
# The cofactors `𝒦ᵢ*` (Lemma 6.2 and Fact K* in the parametrization of Section 2.1)

With `w = ⌊y^{θ+ιρ}⌋`, `t = y^w`, `x = t^{1/(δ−4ι)}` and `𝒟 = {d ∣ L₁ : ω(d) = w}`: `p246u_divisors` gives the size and
shape of `𝒟`; the odd primes of `φ(L)` have reciprocal sum `≤ 2C₄ y^{−θι}` (Properties 4 and 5); `p246u_s5` gives `d*` and
`≫ x/(log x log log x)` cofactors `k`; the `k < x/log³ x` are discarded; and `p246u_kstar` (with
`α = θ(1+ι)`, `γ = θ + ιρ + (θ−ρ)ι/2 < α`) shows that no proper subgroup of odd index of `(ℤ/L₂)ˣ` holds a quarter of
`|𝒟|/(log x log log x)` of the primes `dk + a`.
-/

namespace P246uCof

open Finset

/-- `φ(∏ Q) = ∏ (q − 1)` for a set of primes. -/
private lemma phi_prod (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime) : Nat.totient (∏ q ∈ Q, q) = ∏ q ∈ Q, (q - 1) := by
  have h := Nat.totient_mul_prod_primeFactors (∏ q ∈ Q, q)
  rw [Nat.primeFactors_prod hQ] at h
  have hpos : 0 < ∏ q ∈ Q, q := Finset.prod_pos fun q hq => (hQ q hq).pos
  exact Nat.eq_of_mul_eq_mul_right hpos (h.trans (mul_comm _ _))

/-- An odd prime dividing `φ(∏ Q)` divides some `q − 1`. -/
private lemma dvd_phi (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime) (r : ℕ) (hr : r.Prime) (h : r ∣ Nat.totient (∏ q ∈ Q, q)) :
    ∃ q ∈ Q, r ∣ q - 1 := by
  rw [phi_prod Q hQ] at h
  exact (Prime.dvd_finsetProd_iff hr.prime _).1 h

end P246uCof

open P246uCof Finset in
open Classical in
set_option maxHeartbeats 4000000 in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246u_cofactors (a : ℤ) (ha : a = 1 ∨ a = -1) (q₀ : ℕ) (hq₀ : 0 < q₀) (hq₀e : Even q₀)
    (a₀ : ℤ) (ha₀ : Int.gcd a₀ q₀ = 1) (ha₀' : Int.gcd (a₀ - a) q₀ = 2) (ι δ ρ : ℝ) (hι : 0 < ι)
    (hι' : ι ≤ 1 / 100) (hδ : 4 * ι < δ) (hδ' : δ ≤ 1 / 5 - ι) (hρ : 0 < ρ)
    (hρ' : ρ < 1 / 6 - 2 * ι) (C₄ : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T → ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y →
    ∀ (w : ℕ) (t x R₁ R₂ : ℝ) (Q₁ Q₂ : Finset ℕ),
      w = ⌊y ^ (1 / 6 - 2 * ι + ι * ρ)⌋₊ → t = y ^ w → x = t ^ (1 / (δ - 4 * ι)) →
      Real.log x / Real.log (Real.log x) ^ 3 ≤ R₁ → R₂ ≤ Real.log x * Real.log (Real.log x) ^ 3 →
      (∀ q ∈ Q₁ ∪ Q₂, q.Prime ∧ Real.sqrt y ≤ q ∧ (q : ℝ) ≤ y) → Disjoint Q₁ Q₂ →
      2 * w < Q₁.card →
      (((Nat.totient (∏ q ∈ Q₁ ∪ Q₂, q)).primeFactors.card : ℝ) ≤ C₄ * y ^ (1 / 6 - 2 * ι)) →
      (∀ r ∈ (Nat.totient (∏ q ∈ Q₁ ∪ Q₂, q)).primeFactors, r ≠ 2 →
        y ^ ((1 / 6 - 2 * ι) * (1 + ι)) ≤ (r : ℝ)) →
      (∀ p : ℕ, p.Prime → p ≠ 2 → 1 < ∏ q ∈ Q₂.filter (fun q => q ≡ 1 [MOD p]), q →
        ∀ c' : ℕ, Nat.Coprime c' (∏ q ∈ Q₂.filter (fun q => q ≡ 1 [MOD p]), q) →
          ((((Nat.divisors (∏ q ∈ Q₁, q)).filter fun d => d.primeFactors.card = w).filter fun d : ℕ =>
              d ≡ c' [MOD ∏ q ∈ Q₂.filter (fun q => q ≡ 1 [MOD p]), q]).card : ℝ) ≤
            2 * (((Nat.divisors (∏ q ∈ Q₁, q)).filter fun d => d.primeFactors.card = w).card : ℝ) /
              Nat.totient (∏ q ∈ Q₂.filter (fun q => q ≡ 1 [MOD p]), q)) →
      ((((Nat.divisors (∏ q ∈ Q₁, q)).filter fun d => d.primeFactors.card = w).filter fun d : ℕ =>
          ¬ (∑ q ∈ (Finset.Icc 1 ⌊x ^ δ⌋₊).filter (fun q => 2 * d ∣ q), LarsenShiftedCarmichael.apError ((d : ℝ) * x) q <
            x / Real.log x ^ 10)).card : ℝ) ≤
        (((Nat.divisors (∏ q ∈ Q₁, q)).filter fun d => d.primeFactors.card = w).card : ℝ) / 2 →
      ∃ dstar : ℕ, Nat.Coprime dstar q₀ ∧ ∃ K : Finset ℕ,
        c * x / (Real.log x * Real.log (Real.log x)) ≤ K.card ∧
        ∀ k ∈ K, x / Real.log x ^ 3 ≤ k ∧ (k : ℝ) ≤ x ∧ Even k ∧ x ^ ι < ((k / 2).minFac : ℝ) ∧
          ¬ (k / 2).Prime ∧ ((dstar * k : ℕ) : ℤ) ≡ a₀ - a [ZMOD q₀] ∧
          (∀ ℓ ∈ k.primeFactors, ℓ ≠ 2 →
            (∀ r : ℕ, r.Prime → R₁ ≤ (r : ℝ) → (r : ℝ) ≤ R₂ → ¬ r ∣ ℓ - 1) ∧ ¬ 2 ^ T ∣ ℓ - 1 ∧
              ∀ r ∈ (Nat.totient (∏ q ∈ Q₁ ∪ Q₂, q)).primeFactors, r ≠ 2 → ¬ r ∣ ℓ - 1) ∧
          (((Nat.divisors (∏ q ∈ Q₁, q)).filter fun d => d.primeFactors.card = w).card : ℝ) /
              (Real.log x * Real.log (Real.log x)) ≤
            ((((Nat.divisors (∏ q ∈ Q₁, q)).filter fun d => d.primeFactors.card = w).filter fun d : ℕ =>
              d ≡ dstar [MOD q₀] ∧ (((d * k : ℕ) : ℤ) + a).natAbs.Prime).card : ℝ) ∧
          (∀ H : Subgroup (ZMod (∏ q ∈ Q₂, q))ˣ, H ≠ ⊤ → Odd H.index →
            ((((Nat.divisors (∏ q ∈ Q₁, q)).filter fun d => d.primeFactors.card = w).filter fun d : ℕ =>
              d ≡ dstar [MOD q₀] ∧ (((d * k : ℕ) : ℤ) + a).natAbs.Prime ∧
                ∃ u ∈ H, (u : ZMod (∏ q ∈ Q₂, q)) = ((((d * k : ℕ) : ℤ) + a : ℤ) : ZMod (∏ q ∈ Q₂, q))).card : ℝ) <
              (((Nat.divisors (∏ q ∈ Q₁, q)).filter fun d => d.primeFactors.card = w).card : ℝ) /
                (8 * (Real.log x * Real.log (Real.log x)))) ∧
          ∀ C : Finset ℕ, C ⊆ ((((Nat.divisors (∏ q ∈ Q₁, q)).filter fun d => d.primeFactors.card = w).filter
              fun d : ℕ => d ≡ dstar [MOD q₀] ∧ (((d * k : ℕ) : ℤ) + a).natAbs.Prime).image
                fun d => (((d * k : ℕ) : ℤ) + a).natAbs) →
            (((Nat.divisors (∏ q ∈ Q₁, q)).filter fun d => d.primeFactors.card = w).filter fun d : ℕ =>
              d ≡ dstar [MOD q₀] ∧ (((d * k : ℕ) : ℤ) + a).natAbs.Prime).card ≤ 2 * C.card →
            ∀ χ : DirichletCharacter ℂ (∏ q ∈ Q₂, q), χ ≠ 1 → Odd (orderOf χ) →
              (((C.filter fun p : ℕ => χ (p : ZMod (∏ q ∈ Q₂, q)) = 1).card : ℕ) : ℝ) ≤ (C.card : ℝ) / 4 := by
  set θ := 1 / 6 - 2 * ι with hθ
  have hθpos : 0 < θ := by rw [hθ]; linarith
  set γ := θ + ι * ρ + (θ - ρ) * ι / 2 with hγ
  have hγα : γ < θ * (1 + ι) := by
    have : 0 < (θ - ρ) * ι := mul_pos (by linarith) hι
    rw [hγ]; nlinarith
  have hγe : 1 / 6 - 2 * ι + ι * ρ < γ := by
    have : 0 < (θ - ρ) * ι := mul_pos (by linarith) hι
    rw [hγ]; linarith
  obtain ⟨c, η₀, hc, hη₀, T₀, hs5⟩ := LarsenShiftedCarmichael.p246u_s5 a ha q₀ hq₀ hq₀e a₀ ha₀ ha₀' ι δ hι hι'
    hδ (by linarith)
  obtain ⟨yK, hK⟩ := LarsenShiftedCarmichael.p246u_kstar (θ * (1 + ι)) γ (1 / 8) hγα (by norm_num)
  obtain ⟨yD, hDiv⟩ := LarsenShiftedCarmichael.p246u_divisors q₀ hq₀
  refine ⟨c / 2, by positivity, T₀, fun T hT => ?_⟩
  obtain ⟨x₀, hx₀⟩ := hs5 T hT
  obtain ⟨y₁, hy₁1, hsc⟩ := LarsenShiftedCarmichael.p246u_scale ι δ ρ hι hι' hδ hδ' hρ hρ' x₀ η₀ C₄ c hη₀ hc γ hγe
  refine ⟨max (max yK yD) y₁, fun y hy w t x R₁ R₂ Q₁ Q₂ hw ht hx hR₁ hR₂ hQ hdisj hQ1 hP4 hP5 hequi hBV => ?_⟩
  have hyK : yK ≤ y := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hy
  have hyD : yD ≤ y := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hy
  have hy1 : y₁ ≤ y := le_trans (le_max_right _ _) hy
  obtain ⟨hw1, hw4, hxX, hx1, hLe, hLγ, hyx, htx, hL2w, hLL, hRLs, hy2⟩ := hsc y hy1 w t x hw ht hx
  have hy1₁ : 1 ≤ y := le_trans hy₁1 hy1
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  set L := Real.log x with hLdef
  have hLpos : 0 < L := lt_of_lt_of_le (Real.exp_pos 1) hLe
  have hL1 : 1 < L := lt_of_lt_of_le (by linarith [Real.add_one_le_exp (1 : ℝ)]) hLe
  have hLLpos : 0 < Real.log L := Real.log_pos hL1
  -- the divisors
  have hQ1p : ∀ q ∈ Q₁, q.Prime ∧ Real.sqrt y ≤ q ∧ (q : ℝ) ≤ y := fun q hq => hQ q (Finset.mem_union_left _ hq)
  obtain ⟨hD2w, hDmem⟩ := hDiv y hyD w Q₁ hQ1p hw1 hw4 hQ1
  set D := (Nat.divisors (∏ q ∈ Q₁, q)).filter fun d => d.primeFactors.card = w with hD
  have hDpos : (0 : ℝ) < D.card := lt_of_lt_of_le (by positivity) hD2w
  have hDL : L ≤ D.card := le_trans hL2w hD2w
  -- the odd primes of `φ(L)`
  have hQp : ∀ q ∈ Q₁ ∪ Q₂, q.Prime := fun q hq => (hQ q hq).1
  set RL := (Nat.totient (∏ q ∈ Q₁ ∪ Q₂, q)).primeFactors.filter (fun r => r ≠ 2) with hRL
  have hRLmem : ∀ r ∈ RL, r.Prime ∧ r ≠ 2 ∧ (r : ℝ) ≤ x ^ (ι / 2) := by
    intro r hr
    rw [hRL, Finset.mem_filter] at hr
    have hrp := Nat.prime_of_mem_primeFactors hr.1
    obtain ⟨q, hq, hrq⟩ := dvd_phi (Q₁ ∪ Q₂) hQp r hrp (Nat.dvd_of_mem_primeFactors hr.1)
    have hq2 := (hQp q hq).two_le
    have hle : r ≤ q - 1 := Nat.le_of_dvd (by omega) hrq
    have : (r : ℝ) ≤ y := by
      have h1 : (r : ℝ) ≤ ((q - 1 : ℕ) : ℝ) := by exact_mod_cast hle
      have h2 : ((q - 1 : ℕ) : ℝ) ≤ q := by exact_mod_cast Nat.sub_le q 1
      linarith [(hQ q hq).2.2]
    exact ⟨hrp, hr.2, le_trans this hyx⟩
  have hRLsum : ∑ r ∈ RL, (1 : ℝ) / ((r : ℝ) - 1) ≤ η₀ := by
    have hterm : ∀ r ∈ RL, (1 : ℝ) / ((r : ℝ) - 1) ≤ 2 / y ^ ((1 / 6 - 2 * ι) * (1 + ι)) := by
      intro r hr
      rw [hRL, Finset.mem_filter] at hr
      have hr5 := hP5 r hr.1 hr.2
      have hY : 0 < y ^ ((1 / 6 - 2 * ι) * (1 + ι)) := by linarith
      rw [div_le_div_iff₀ (by linarith) hY]
      linarith
    have hcard : (RL.card : ℝ) ≤ C₄ * y ^ (1 / 6 - 2 * ι) := by
      have : RL.card ≤ (Nat.totient (∏ q ∈ Q₁ ∪ Q₂, q)).primeFactors.card := Finset.card_filter_le _ _
      have : (RL.card : ℝ) ≤ ((Nat.totient (∏ q ∈ Q₁ ∪ Q₂, q)).primeFactors.card : ℝ) := by exact_mod_cast this
      linarith
    calc ∑ r ∈ RL, (1 : ℝ) / ((r : ℝ) - 1) ≤ ∑ r ∈ RL, 2 / y ^ ((1 / 6 - 2 * ι) * (1 + ι)) :=
          Finset.sum_le_sum hterm
      _ = RL.card * (2 / y ^ ((1 / 6 - 2 * ι) * (1 + ι))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ C₄ * y ^ (1 / 6 - 2 * ι) * (2 / y ^ ((1 / 6 - 2 * ι) * (1 + ι))) :=
          mul_le_mul_of_nonneg_right hcard (div_nonneg (by norm_num) (by linarith))
      _ ≤ η₀ := hRLs
  -- Lemma 6.2
  have hDfacts : ∀ d ∈ D, Odd d ∧ (d : ℝ) ≤ x ^ (δ - 4 * ι) ∧ d ≤ 2 * Nat.totient d ∧ Nat.Coprime d q₀ := by
    intro d hd
    obtain ⟨hodd, hdy, hdphi, hdq, -, -⟩ := hDmem d hd
    refine ⟨hodd, ?_, hdphi, hdq⟩
    rw [← htx, ht]; exact hdy
  have hD3 : ∀ d ∈ D, ∀ d' ∈ D, ∏ p ∈ (d * d').primeFactors, (1 + 6 / (p : ℝ)) ≤ 3 :=
    fun d hd d' hd' => (hDmem d hd).2.2.2.2.2 d' hd'
  obtain ⟨dstar, hdstar, hS⟩ := hx₀ x hxX R₁ R₂ RL D hR₁ hR₂ hRLmem hRLsum hDfacts hD3 hDL hBV
  refine ⟨dstar, hdstar, ?_⟩
  set S := (Finset.Icc 1 ⌊x⌋₊).filter fun k => Even k ∧ x ^ ι < ((k / 2).minFac : ℝ) ∧
      ¬ (k / 2).Prime ∧ ((dstar * k : ℕ) : ℤ) ≡ a₀ - a [ZMOD q₀] ∧
      (∀ ℓ ∈ k.primeFactors, ℓ ≠ 2 →
        (∀ r : ℕ, r.Prime → R₁ ≤ (r : ℝ) → (r : ℝ) ≤ R₂ → ¬ r ∣ ℓ - 1) ∧ ¬ 2 ^ T ∣ ℓ - 1 ∧
          ∀ r ∈ RL, ¬ r ∣ ℓ - 1) ∧
      (D.card : ℝ) / (L * Real.log L) ≤
        ((D.filter fun d => d ≡ dstar [MOD q₀] ∧ (((d * k : ℕ) : ℤ) + a).natAbs.Prime).card : ℝ) with hSdef
  set K := S.filter fun k : ℕ => x / L ^ 3 ≤ (k : ℝ) with hKdef
  -- `|K| ≥ (c/2) x/(L log L)`
  have hsmall : ((S.filter fun k : ℕ => ¬ x / L ^ 3 ≤ (k : ℝ)).card : ℝ) ≤ x / L ^ 3 := by
    have hsub : (S.filter fun k : ℕ => ¬ x / L ^ 3 ≤ (k : ℝ)) ⊆ Finset.Icc 1 ⌊x / L ^ 3⌋₊ := by
      intro k hk
      rw [Finset.mem_filter, hSdef, Finset.mem_filter, Finset.mem_Icc] at hk
      rw [Finset.mem_Icc]
      exact ⟨hk.1.1.1, Nat.le_floor (le_of_lt (not_le.1 hk.2))⟩
    have h1 := Finset.card_le_card hsub
    rw [Nat.card_Icc, Nat.add_sub_cancel] at h1
    have h2 : ((S.filter fun k : ℕ => ¬ x / L ^ 3 ≤ (k : ℝ)).card : ℝ) ≤ (⌊x / L ^ 3⌋₊ : ℝ) := by exact_mod_cast h1
    exact le_trans h2 (Nat.floor_le (div_nonneg hx0.le (pow_nonneg hLpos.le 3)))
  have hsplit : (S.card : ℝ) = K.card + ((S.filter fun k : ℕ => ¬ x / L ^ 3 ≤ (k : ℝ)).card : ℝ) := by
    have := Finset.card_filter_add_card_filter_not (s := S) (fun k : ℕ => x / L ^ 3 ≤ (k : ℝ))
    rw [hKdef]; exact_mod_cast this.symm
  have hxL3 : x / L ^ 3 ≤ c / 2 * x / (L * Real.log L) := by
    rw [div_le_div_iff₀ (pow_pos hLpos 3) (mul_pos hLpos hLLpos)]
    have h1 : x * (L * (2 * Real.log L)) ≤ x * (L * (c * L ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLL hLpos.le) hx0.le
    calc x * (L * Real.log L) = x * (L * (2 * Real.log L)) / 2 := by ring
      _ ≤ x * (L * (c * L ^ 2)) / 2 := by linarith
      _ = c / 2 * x * L ^ 3 := by ring
  have hKcard : c / 2 * x / (L * Real.log L) ≤ K.card := by
    have : c * x / (L * Real.log L) = 2 * (c / 2 * x / (L * Real.log L)) := by ring
    linarith
  -- facts for Fact K*
  have hy16 : (16 : ℝ) ≤ y := by
    have h1 : y ^ ((1 / 6 - 2 * ι) * (1 + ι)) ≤ y ^ ((1 : ℝ) / 4) :=
      Real.rpow_le_rpow_of_exponent_le hy1₁ (by nlinarith)
    have h2 : (2 : ℝ) ≤ y ^ ((1 : ℝ) / 4) := le_trans hy2 h1
    have h3 := pow_le_pow_left₀ (by norm_num) h2 4
    have e : (y ^ ((1 : ℝ) / 4)) ^ 4 = y := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hy0.le]; norm_num
    rw [e] at h3; norm_num at h3; linarith
  have hQ2odd : ∀ q ∈ Q₂, q ≠ 2 := by
    intro q hq h2
    have h1 := (hQ q (Finset.mem_union_right _ hq)).2.1
    rw [h2] at h1
    have : (4 : ℝ) ≤ Real.sqrt y := by
      rw [show (4 : ℝ) = Real.sqrt 16 by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hy16
    push_cast at h1; linarith
  have hP5' : ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ q ∈ Q₂, q ≡ 1 [MOD p] → y ^ (θ * (1 + ι)) ≤ (p : ℝ) := by
    intro p hp hp2 q hq hmod
    have hq1 : 1 ≤ q := (hQp q (Finset.mem_union_right _ hq)).one_lt.le
    have hdvd : p ∣ q - 1 := (Nat.modEq_iff_dvd' hq1).1 hmod.symm
    have hphi : p ∣ Nat.totient (∏ q ∈ Q₁ ∪ Q₂, q) := by
      rw [phi_prod (Q₁ ∪ Q₂) hQp]
      exact hdvd.trans (Finset.dvd_prod_of_mem _ (Finset.mem_union_right _ hq))
    have hne : Nat.totient (∏ q ∈ Q₁ ∪ Q₂, q) ≠ 0 :=
      (Nat.totient_pos.2 (Finset.prod_pos fun q hq => (hQp q hq).pos)).ne'
    exact hP5 p (Nat.mem_primeFactors.2 ⟨hp, hphi, hne⟩) hp2
  have hDcop : ∀ d ∈ D, Nat.Coprime d (∏ q ∈ Q₂, q) := by
    intro d hd
    apply Nat.Coprime.prod_right
    intro q hq
    have hqp := hQp q (Finset.mem_union_right _ hq)
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hqp]
    intro hqd
    have hd0 : d ≠ 0 := (hDmem d hd).1.pos.ne'
    have : q ∈ Q₁ := (hDmem d hd).2.2.2.2.1 (Nat.mem_primeFactors.2 ⟨hqp, hqd, hd0⟩)
    exact Finset.disjoint_left.1 hdisj this hq
  refine ⟨K, by rw [hLdef] at hKcard; exact hKcard, fun k hk => ?_⟩
  rw [hKdef, Finset.mem_filter, hSdef, Finset.mem_filter, Finset.mem_Icc] at hk
  obtain ⟨⟨⟨hk1, hkx⟩, hev, hmin, hnp, hcong, hR, hpool⟩, hk3⟩ := hk
  have hkcop : Nat.Coprime k (∏ q ∈ Q₂, q) := by
    apply Nat.Coprime.prod_right
    intro q hq
    have hqp := hQp q (Finset.mem_union_right _ hq)
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hqp]
    intro hqk
    have hk2 : k = 2 * (k / 2) := (Nat.two_mul_div_two_of_even hev).symm
    have hq2 : Nat.Coprime q 2 := (Nat.coprime_primes hqp Nat.prime_two).2 (hQ2odd q hq)
    have hqk2 : q ∣ k / 2 := hq2.dvd_of_dvd_mul_left (hk2 ▸ hqk)
    have hk20 : k / 2 ≠ 0 := by omega
    have hmq : (k / 2).minFac ≤ q := Nat.minFac_le_of_dvd hqp.two_le hqk2
    have h1 : ((k / 2).minFac : ℝ) ≤ y := le_trans (by exact_mod_cast hmq) (hQ q (Finset.mem_union_right _ hq)).2.2
    have h2 : x ^ (ι / 2) ≤ x ^ ι := Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)
    linarith
  have hsubgrp : ∀ H : Subgroup (ZMod (∏ q ∈ Q₂, q))ˣ, H ≠ ⊤ → Odd H.index →
      ((D.filter fun d : ℕ => d ≡ dstar [MOD q₀] ∧ (((d * k : ℕ) : ℤ) + a).natAbs.Prime ∧
        ∃ u ∈ H, (u : ZMod (∏ q ∈ Q₂, q)) = ((((d * k : ℕ) : ℤ) + a : ℤ) : ZMod (∏ q ∈ Q₂, q))).card : ℝ) <
        (D.card : ℝ) / (8 * (L * Real.log L)) := by
    intro H hH hodd
    have hKs := hK y hyK x hLe hLγ Q₂ (fun q hq => hQp q (Finset.mem_union_right _ hq)) hP5' D
      (Finset.card_pos.1 (by exact_mod_cast hDpos)) hDcop hequi k hkcop a H hH hodd
    have hsub : (D.filter fun d : ℕ => d ≡ dstar [MOD q₀] ∧ (((d * k : ℕ) : ℤ) + a).natAbs.Prime ∧
        ∃ u ∈ H, (u : ZMod (∏ q ∈ Q₂, q)) = ((((d * k : ℕ) : ℤ) + a : ℤ) : ZMod (∏ q ∈ Q₂, q))) ⊆
        D.filter fun d => ∃ u ∈ H, (u : ZMod (∏ q ∈ Q₂, q)) = ((((d * k : ℕ) : ℤ) + a : ℤ) : ZMod (∏ q ∈ Q₂, q)) := by
      intro d hd
      rw [Finset.mem_filter] at hd ⊢
      exact ⟨hd.1, hd.2.2.2⟩
    have h1 := Finset.card_le_card hsub
    have h2 : ((D.filter fun d : ℕ => d ≡ dstar [MOD q₀] ∧ (((d * k : ℕ) : ℤ) + a).natAbs.Prime ∧
        ∃ u ∈ H, (u : ZMod (∏ q ∈ Q₂, q)) = ((((d * k : ℕ) : ℤ) + a : ℤ) : ZMod (∏ q ∈ Q₂, q))).card : ℝ) ≤
        ((D.filter fun d => ∃ u ∈ H, (u : ZMod (∏ q ∈ Q₂, q)) =
          ((((d * k : ℕ) : ℤ) + a : ℤ) : ZMod (∏ q ∈ Q₂, q))).card : ℝ) := by exact_mod_cast h1
    have e : 1 / 8 * (D.card : ℝ) / (L * Real.log L) = (D.card : ℝ) / (8 * (L * Real.log L)) := by ring
    rw [← e]
    exact lt_of_le_of_lt h2 hKs
  refine ⟨hk3, le_trans (by exact_mod_cast hkx) (Nat.floor_le hx0.le), hev, hmin, hnp, hcong, ?_, hpool,
    hsubgrp, ?_⟩
  · intro ℓ hℓ hℓ2
    obtain ⟨h1, h2, h3⟩ := hR ℓ hℓ hℓ2
    refine ⟨h1, h2, fun r hr hr2 => h3 r ?_⟩
    rw [hRL, Finset.mem_filter]; exact ⟨hr, hr2⟩
  · -- the character form, for every sub-pool of at least half the pool
    intro C hCsub hC2 χ hχ hχodd
    have hL2pos : 0 < ∏ q ∈ Q₂, q := Finset.prod_pos fun q hq => (hQp q (Finset.mem_union_right _ hq)).pos
    obtain ⟨H, hH, hHodd, hiff⟩ := LarsenShiftedCarmichael.p246u_kernel _ hL2pos χ hχ hχodd
    set pool := D.filter fun d : ℕ => d ≡ dstar [MOD q₀] ∧ (((d * k : ℕ) : ℤ) + a).natAbs.Prime with hpooldef
    have hsub : (C.filter fun p : ℕ => χ (p : ZMod (∏ q ∈ Q₂, q)) = 1) ⊆
        (D.filter fun d : ℕ => d ≡ dstar [MOD q₀] ∧ (((d * k : ℕ) : ℤ) + a).natAbs.Prime ∧
          ∃ u ∈ H, (u : ZMod (∏ q ∈ Q₂, q)) = ((((d * k : ℕ) : ℤ) + a : ℤ) : ZMod (∏ q ∈ Q₂, q))).image
          fun d => (((d * k : ℕ) : ℤ) + a).natAbs := by
      intro p hp
      rw [Finset.mem_filter] at hp
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 (hCsub hp.1)
      rw [hpooldef, Finset.mem_filter] at hd
      refine Finset.mem_image.2 ⟨d, Finset.mem_filter.2 ⟨hd.1, hd.2.1, hd.2.2, ?_⟩, rfl⟩
      have hpos : 0 ≤ (((d * k : ℕ) : ℤ) + a) := by
        have h2 := hd.2.2.two_le
        by_contra hneg
        push Not at hneg
        have : (((d * k : ℕ) : ℤ) + a).natAbs ≤ 1 := by
          rcases ha with rfl | rfl <;> omega
        omega
      have hcast : ((((((d * k : ℕ) : ℤ) + a).natAbs : ℕ) : ZMod (∏ q ∈ Q₂, q))) =
          ((((d * k : ℕ) : ℤ) + a : ℤ) : ZMod (∏ q ∈ Q₂, q)) := by
        rw [← Int.cast_natCast, Int.natAbs_of_nonneg hpos]
      rw [← hcast]
      exact (hiff _).1 hp.2
    have h1 := (Finset.card_le_card hsub).trans Finset.card_image_le
    have h2 := hsubgrp H hH hHodd
    have h3 : (D.card : ℝ) / (8 * (L * Real.log L)) ≤ (pool.card : ℝ) / 8 := by
      rw [show (D.card : ℝ) / (8 * (L * Real.log L)) = (D.card : ℝ) / (L * Real.log L) / 8 by ring]
      exact div_le_div_of_nonneg_right hpool (by norm_num)
    have h4 : (pool.card : ℝ) ≤ 2 * C.card := by exact_mod_cast hC2
    have h1' : ((C.filter fun p : ℕ => χ (p : ZMod (∏ q ∈ Q₂, q)) = 1).card : ℝ) ≤
        ((D.filter fun d : ℕ => d ≡ dstar [MOD q₀] ∧ (((d * k : ℕ) : ℤ) + a).natAbs.Prime ∧
          ∃ u ∈ H, (u : ZMod (∏ q ∈ Q₂, q)) = ((((d * k : ℕ) : ℤ) + a : ℤ) : ZMod (∏ q ∈ Q₂, q))).card : ℝ) := by
      exact_mod_cast h1
    linarith
