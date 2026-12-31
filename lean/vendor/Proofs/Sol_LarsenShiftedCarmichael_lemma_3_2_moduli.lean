/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.lemma_3_2_moduli`, Prove2Me theorem 1519f1ab-aad0-54a3-8057-c30be4333fd4
  https://prove2.me/theorems/1519f1ab-aad0-54a3-8057-c30be4333fd4
Submission b4acc55b-1180-4ed6-89ad-d9c67e11eef4 by vincentmele,
  submitted 2026-12-29 18:04 UTC, accepted 2026-12-29 18:06 UTC.
Statement by vincentmele, published 2026-12-26 22:02 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-29 18:06 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_lemma_3_2_moduli`;
  7 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_LarsenShiftedCarmichael_larsen_lemma_2
import Theorems.Thm_LarsenShiftedCarmichael_lemma_3_1_targets
import Theorems.Thm_LarsenShiftedCarmichael_p246m_goodp
import Theorems.Thm_LarsenShiftedCarmichael_p246m_exc
import Theorems.Thm_LarsenShiftedCarmichael_p246m_cong
import Theorems.Thm_LarsenShiftedCarmichael_p246m_fiber
import Theorems.Thm_LarsenShiftedCarmichael_p246m_member

open LarsenShiftedCarmichael Filter Topology

namespace M32i

private lemma rpow_nat (y a : ℝ) (hy : 0 ≤ y) (n : ℕ) : (y ^ a) ^ n = y ^ (a * n) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hy]

/-- `2 z ≤ (z^5/4)^δ` for large `z`, when `δ > 1/5`. -/
private lemma ev_delta (δ : ℝ) (hδ : 1 / 5 < δ) : ∀ᶠ z : ℝ in atTop, 2 * z ≤ (z ^ 5 / 4) ^ δ := by
  have h1 : ∀ᶠ z : ℝ in atTop, 2 * (4 : ℝ) ^ δ ≤ z ^ (5 * δ - 1) :=
    (tendsto_rpow_atTop (by linarith)).eventually_ge_atTop _
  filter_upwards [h1, eventually_gt_atTop 0] with z hz hz0
  have h4 : (0 : ℝ) < (4 : ℝ) ^ δ := Real.rpow_pos_of_pos (by norm_num) _
  have e1 : (z ^ 5 / 4) ^ δ = z ^ (5 * δ) / (4 : ℝ) ^ δ := by
    rw [Real.div_rpow (by positivity) (by norm_num)]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hz0.le]; norm_num
  have e2 : z ^ (5 * δ) = z * z ^ (5 * δ - 1) := by
    rw [← Real.rpow_one_add' hz0.le (by linarith)]; congr 1; ring
  rw [e1, e2, le_div_iff₀ h4]
  calc 2 * z * (4 : ℝ) ^ δ = z * (2 * (4 : ℝ) ^ δ) := by ring
    _ ≤ z * z ^ (5 * δ - 1) := by gcongr

private lemma xeps (y z W ι₁ ε x : ℝ) (hypos : 0 < y) (hz5 : z ^ 5 = y ^ ((5 : ℝ) / 6))
    (hε : ε = 1 / 5 - ι₁ / 2) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hW : W = y ^ ((1 : ℝ) / 6 - ι₁))
    (h4ι : 4 ≤ y ^ (7 * ι₁ / 12)) (hzpos : 0 < z) (hWpos : 0 < W) (hxlo : z ^ 5 / 4 ≤ x) :
    W ≤ x ^ ε := by
  have h1 : (z ^ 5 / 4) ^ ε ≤ x ^ ε := Real.rpow_le_rpow (by positivity) hxlo hε0.le
  have h2 : (z ^ 5 / 4) ^ ε = y ^ ((5 : ℝ) / 6 * ε) / (4 : ℝ) ^ ε := by
    rw [Real.div_rpow (by positivity) (by norm_num), hz5, ← Real.rpow_mul hypos.le]
  have h3 : (4 : ℝ) ^ ε ≤ 4 := by
    calc (4 : ℝ) ^ ε ≤ (4 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hε1
      _ = 4 := Real.rpow_one 4
  have h4 : y ^ ((5 : ℝ) / 6 * ε) = W * y ^ (7 * ι₁ / 12) := by
    rw [hW, ← Real.rpow_add hypos]; congr 1; rw [hε]; ring
  have h5 : W ≤ y ^ ((5 : ℝ) / 6 * ε) / (4 : ℝ) ^ ε := by
    rw [le_div_iff₀ (by positivity), h4]
    have : W * 4 ≤ W * y ^ (7 * ι₁ / 12) := by gcongr
    nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) ε]
  linarith

private lemma count_arith (c₂ x K L W p Z lx φ N Tc xe : ℝ) (hc₂ : 0 < c₂) (hKr : 0 < K) (hL : 1 ≤ L)
    (hx : 0 < x) (hxlo : Z / 4 ≤ x) (hW : 0 < W) (hWp : W ≤ p) (hWx : W ≤ x) (hxe : W ≤ xe)
    (hWbig : 20 * K * L ^ 2 / c₂ ≤ W) (hlx : 1 ≤ lx) (hlxL : lx ≤ L) (hφ : 0 < φ)
    (hφK : φ ≤ 2 * K) (hl2 : c₂ * x / (φ * lx ^ 2) ≤ N)
    (hTc : N ≤ Tc + 1 + x / p + 2 * x / xe) :
    c₂ * Z / (16 * K * L ^ 2) ≤ Tc := by
  have hLpos : 0 < L := by linarith
  have hden : φ * lx ^ 2 ≤ 2 * K * L ^ 2 := by
    have h1 : lx ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (by linarith) hlxL 2
    have h2 : (0 : ℝ) ≤ lx ^ 2 := by positivity
    calc φ * lx ^ 2 ≤ 2 * K * lx ^ 2 := by gcongr
      _ ≤ 2 * K * L ^ 2 := by gcongr
  have hmain : c₂ * x / (2 * K * L ^ 2) ≤ c₂ * x / (φ * lx ^ 2) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hden
  have hE1 : x / p ≤ x / W := div_le_div_of_nonneg_left hx.le hW hWp
  have hE2 : 2 * x / xe ≤ 2 * x / W := div_le_div_of_nonneg_left (by positivity) hW hxe
  have hE0 : 1 ≤ x / W := by rw [le_div_iff₀ hW]; linarith
  have hE : 1 + x / p + 2 * x / xe ≤ c₂ * x / (4 * K * L ^ 2) := by
    have h1 : 1 + x / p + 2 * x / xe ≤ 4 * x / W := by
      have : 4 * x / W = x / W + x / W + 2 * x / W := by ring
      linarith
    refine h1.trans ?_
    rw [div_le_div_iff₀ hW (by positivity)]
    have h2 : 20 * K * L ^ 2 ≤ W * c₂ := by
      have := hWbig; rwa [div_le_iff₀ hc₂] at this
    have h3 := mul_le_mul_of_nonneg_left h2 hx.le
    have h4 : 0 ≤ x * K * L ^ 2 := by positivity
    nlinarith [h3, h4]
  have e : c₂ * x / (2 * K * L ^ 2) = c₂ * x / (4 * K * L ^ 2) * 2 := by field_simp; ring
  have hlow : c₂ * (Z / 4) / (4 * K * L ^ 2) ≤ c₂ * x / (4 * K * L ^ 2) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left hxlo hc₂.le
  have e2 : c₂ * (Z / 4) / (4 * K * L ^ 2) = c₂ * Z / (16 * K * L ^ 2) := by
    field_simp; ring
  linarith

private lemma phi2p (p : ℕ) (hpr : p.Prime) (h2 : 2 < p) :
    (1 / 4 : ℝ) * ((2 * p : ℕ) : ℝ) ≤ (Nat.totient (2 * p) : ℝ) := by
  have hco : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hpr).2 (by omega)
  rw [Nat.totient_mul hco, Nat.totient_two, Nat.totient_prime hpr, one_mul]
  have : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
  rw [Nat.cast_sub hpr.one_le]
  push_cast
  linarith

private lemma xbounds (y z p : ℝ) (hy : 2 ≤ y) (hz : 0 < z) (hpl : z / 2 ≤ p) (hpu : p ≤ z)
    (hy6 : z ^ 6 = y) : z ^ 5 / 4 ≤ (y - 1) / (2 * p) ∧ (y - 1) / (2 * p) ≤ z ^ 5 := by
  have hp0 : 0 < p := by linarith
  have hyz : y / z = z ^ 5 := by rw [← hy6]; field_simp
  constructor
  · have e : z ^ 5 / 4 = (y / 2) / (2 * z) := by rw [← hy6]; field_simp <;> norm_num
    rw [e]
    exact div_le_div₀ (by linarith) (by linarith) (by positivity) (by linarith)
  · rw [← hyz]
    exact div_le_div₀ (by linarith) (by linarith) hz (by linarith)

private lemma perp (K : ℕ) (hKpos : 0 < K) (c : ℤ) (hc4 : c % 4 = 3)
    (hcK : ∀ ℓ ∈ K.primeFactors, ¬ (ℓ : ℤ) ∣ c ∧ ¬ (ℓ : ℤ) ∣ c - 1)
    (ι ι₁ ε δ ιL : ℝ) (hι₁ι : ι₁ ≤ ι) (hι₁pos : 0 < ι₁) (hε : ε = 1 / 5 - ι₁ / 2)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ : δ = 1 / 5 + ι₁ / 4) (c₂ x₀ : ℝ) (hc₂ : 0 < c₂)
    (hx₀ : ∀ x : ℝ, x₀ ≤ x → ∀ (d r : ℕ) (b : ℤ), 0 < d → Even d → (d : ℝ) ≤ x ^ δ →
      (1 / 4 : ℝ) * d ≤ (Nat.totient d : ℝ) → 1 ≤ r → (r : ℝ) ≤ 2 * (K : ℝ) * Real.log x →
      Int.gcd (b * d + 1) r = 1 → Int.gcd b r = 1 →
      (∑ q ∈ (Finset.Icc 1 ⌊x ^ (δ + 2 * (1 + ιL) * ε)⌋₊).filter (fun q => d ∣ q),
          apError (d * x) q) ≤ x / Real.log x ^ 5 →
      c₂ * x / ((Nat.totient r : ℝ) * Real.log x ^ 2) ≤
        ({k : ℕ | 1 ≤ k ∧ (k : ℝ) ≤ x ∧ (k : ℤ) ≡ b [ZMOD r] ∧ (d * k + 1).Prime ∧
          x ^ ε ≤ (k.minFac : ℝ)}.ncard : ℝ))
    (y z L W : ℝ) (hypos : 0 < y) (hy4 : 4 ≤ y) (hL : L = Real.log y)
    (hzA : 65 ≤ z) (hzB : 4 * (K : ℝ) + 2 ≤ z) (hzC : 4 * max x₀ (Real.exp 1) ≤ z)
    (hzD : 2 * z ≤ (z ^ 5 / 4) ^ δ) (h4ι : 4 ≤ y ^ (7 * ι₁ / 12))
    (hWbig : 20 * K * L ^ 2 / c₂ ≤ W) (hL1 : 1 ≤ L) (hW2 : 2 ≤ W) (hWpos : 0 < W)
    (hy6 : z ^ 6 = y) (hz5 : z ^ 5 = y ^ ((5 : ℝ) / 6)) (hz5y : z ^ 5 ≤ y)
    (hWz : W ≤ z / 2) (hWι : y ^ ((1 : ℝ) / 6 - ι) ≤ W) (hW : W = y ^ ((1 : ℝ) / 6 - ι₁))
    (p : ℕ) (hpr : p.Prime) (hpl : z / 2 ≤ (p : ℝ)) (hpu : (p : ℝ) ≤ z)
    (hhyp : ∑ q ∈ (Finset.Icc 1 ⌊((y - 1) / (2 * (p : ℝ))) ^ (δ + 2 * (1 + ιL) * ε)⌋₊).filter
          (fun q => 2 * p ∣ q), apError (((2 * p : ℕ) : ℝ) * ((y - 1) / (2 * (p : ℝ)))) q ≤
        ((y - 1) / (2 * (p : ℝ))) / Real.log ((y - 1) / (2 * (p : ℝ))) ^ 5) :
    ∃ T : Finset ℕ, (∀ k ∈ T, 1 ≤ k ∧ 2 * p * k + 1 ∈
        {q : ℕ | q.Prime ∧ (q : ℝ) ≤ y ∧ (q : ℤ) ≡ c [ZMOD ((4 * K : ℕ) : ℤ)] ∧
          Odd ((q - 1) / 2) ∧ Squarefree ((q - 1) / 2) ∧ 2 ≤ ((q - 1) / 2).primeFactors.card ∧
          ∀ ℓ ∈ ((q - 1) / 2).primeFactors, y ^ ((1 : ℝ) / 6 - ι) ≤ (ℓ : ℝ)}) ∧
      c₂ * z ^ 5 / (16 * K * L ^ 2) ≤ (T.card : ℝ) := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hKpos
  have hzpos : 0 < z := by linarith
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hpr.pos
  have hpK : 2 * K < p := by
    have : (2 * (K : ℝ)) < p := by linarith
    exact_mod_cast this
  obtain ⟨b, hbc, hbg1, hbg2⟩ := LarsenShiftedCarmichael.p246m_cong K hKpos c hc4 hcK p hpr hpK
  obtain ⟨hxlo, hxup⟩ := xbounds y z p (by linarith) hzpos hpl hpu hy6
  set x : ℝ := (y - 1) / (2 * (p : ℝ)) with hx
  have hz4 : z ≤ z ^ 5 / 4 := by
    have h4 : (65 : ℝ) ^ 4 ≤ z ^ 4 := pow_le_pow_left₀ (by norm_num) hzA 4
    have h4' : (4 : ℝ) ≤ z ^ 4 := by norm_num at h4; linarith
    have h5 : z * 4 ≤ z * z ^ 4 := mul_le_mul_of_nonneg_left h4' hzpos.le
    have h6 : z * z ^ 4 = z ^ 5 := by ring
    linarith
  have hmax1 : x₀ ≤ max x₀ (Real.exp 1) := le_max_left _ _
  have hmax2 : Real.exp 1 ≤ max x₀ (Real.exp 1) := le_max_right _ _
  have hexp0 := Real.exp_pos 1
  have hx₀x : x₀ ≤ x := by linarith
  have hexpx : Real.exp 1 ≤ x := by linarith
  have hxpos : 0 < x := by linarith
  have hlogx1 : 1 ≤ Real.log x := by rw [Real.le_log_iff_exp_le hxpos]; exact hexpx
  have hlogxL : Real.log x ≤ L := by rw [hL]; exact Real.log_le_log hxpos (by linarith)
  have hxW : W ≤ x := by linarith
  have hxε : W ≤ x ^ ε := xeps y z W ι₁ ε x hypos hz5 hε hε0 hε1 hW h4ι hzpos hWpos hxlo
  have hxε2 : 2 ≤ x ^ ε := by linarith
  have hd1 : ((2 * p : ℕ) : ℝ) ≤ x ^ δ := by
    have h1 : (z ^ 5 / 4) ^ δ ≤ x ^ δ :=
      Real.rpow_le_rpow (by positivity) hxlo (by rw [hδ]; linarith)
    push_cast
    linarith
  have hφ := phi2p p hpr (by omega)
  have hr2 : ((2 * K : ℕ) : ℝ) ≤ 2 * (K : ℝ) * Real.log x := by
    push_cast; nlinarith
  have hl2 := hx₀ x hx₀x (2 * p) (2 * K) b (by omega) (even_two_mul p) hd1 hφ (by omega) hr2
    hbg1 hbg2 hhyp
  obtain ⟨T, hT, hTc⟩ := LarsenShiftedCarmichael.p246m_exc x ε p K b (by linarith) hε0 hxε2 hpr
  refine ⟨T, ?_, ?_⟩
  · intro k hk
    obtain ⟨hk1, hkx, hkb, hkpr, hkmin, hk1', hkp, hksq⟩ := hT k hk
    refine ⟨hk1, ?_⟩
    have hcong := hbc k hkb
    have hy' : ((2 * p * k + 1 : ℕ) : ℝ) ≤ y := by
      push_cast
      have h1 : (2 * (p : ℝ)) * k ≤ 2 * p * x := by gcongr
      have h2 : 2 * (p : ℝ) * x = y - 1 := by rw [hx]; field_simp
      linarith
    have hpW : y ^ ((1 : ℝ) / 6 - ι) ≤ (p : ℝ) := hWι.trans (hWz.trans hpl)
    have hkW : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ k → y ^ ((1 : ℝ) / 6 - ι) ≤ (ℓ : ℝ) := by
      intro ℓ hℓ hℓk
      have h1 : k.minFac ≤ ℓ := Nat.minFac_le_of_dvd hℓ.two_le hℓk
      have h2 : (k.minFac : ℝ) ≤ ℓ := by exact_mod_cast h1
      linarith
    exact LarsenShiftedCarmichael.p246m_member K c hc4 y ι p k hpr hk1' hkp hksq hkpr hcong hy'
      hpW hkW
  · have hφle : (Nat.totient (2 * K) : ℝ) ≤ 2 * K := by exact_mod_cast Nat.totient_le (2 * K)
    have hφpos : (0 : ℝ) < Nat.totient (2 * K) := by
      exact_mod_cast Nat.totient_pos.2 (by omega)
    exact count_arith c₂ x K L W p (z ^ 5) (Real.log x) (Nat.totient (2 * K))
      _ T.card (x ^ ε) hc₂ hKr hL1 hxpos hxlo hWpos (hWz.trans hpl) hxW hxε hWbig
      hlogx1 hlogxL hφpos hφle hl2 hTc

end M32i

open M32i in
open M32i in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_lemma_3_2_moduli (t : ℤ) (ht : Odd t) (htE : ¬ InE t) (c : ℤ) (hc4 : c % 4 = 3)
    (hcK : ∀ ℓ ∈ (Klcm t).primeFactors, ¬ (ℓ : ℤ) ∣ c ∧ ¬ (ℓ : ℤ) ∣ c - 1)
    (hct : ∀ q : ℕ, q.Prime → (q : ℤ) ≡ c [ZMOD (4 * Klcm t : ℕ)] → jacobiSym t q = 1)
    (ι : ℝ) (hι : 0 < ι) :
    (∃ C : ℝ, 0 < C ∧ ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y →
      C * y / Real.log y ^ 3 ≤
        ({q : ℕ | q.Prime ∧ (q : ℝ) ≤ y ∧ (q : ℤ) ≡ c [ZMOD (4 * Klcm t : ℕ)] ∧
          Odd ((q - 1) / 2) ∧ Squarefree ((q - 1) / 2) ∧ 2 ≤ ((q - 1) / 2).primeFactors.card ∧
          ∀ ℓ ∈ ((q - 1) / 2).primeFactors, y ^ ((1 : ℝ) / 6 - ι) ≤ (ℓ : ℝ)}.ncard : ℝ)) ∧
    ∀ q : ℕ, q.Prime → (q : ℤ) ≡ c [ZMOD (4 * Klcm t : ℕ)] →
      jacobiSym t q = 1 ∧ Odd (orderOf (t : ZMod q)) := by
  refine ⟨?_, ?_⟩
  swap
  · intro q hq hqc
    have hj := hct q hq hqc
    refine ⟨hj, ?_⟩
    have h4 : (q : ℤ) ≡ c [ZMOD 4] := Int.ModEq.of_dvd ⟨Klcm t, by push_cast; ring⟩ hqc
    have hq4 : q % 4 = 3 := by
      have := h4; unfold Int.ModEq at this; omega
    have hnd : ¬ (q : ℤ) ∣ t := by
      intro h
      have h0 : jacobiSym t q = 0 := by
        rw [jacobiSym.eq_zero_iff]
        refine ⟨hq.ne_zero, ?_⟩
        have : Int.gcd t q = q := by
          rw [Int.gcd_eq_natAbs]
          exact Nat.gcd_eq_right (Int.natCast_dvd.1 h)
        rw [this]; exact hq.one_lt.ne'
      rw [h0] at hj; exact absurd hj (by norm_num)
    exact (((lemma_3_1_targets t ht).1 q hq hq4 hnd).1).2 hj
  -- the first conjunct
  set K := Klcm t with hK
  have hKpos : 0 < K := by
    rw [hK]; unfold Klcm rad
    exact Nat.lcm_pos (by norm_num)
      (Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos))
  have hKr : (0 : ℝ) < K := by exact_mod_cast hKpos
  -- the parameters of Lemma 2 and of the good-prime lemma
  set ι₁ : ℝ := min ι (1 / 10) with hι₁
  have hι₁pos : 0 < ι₁ := lt_min hι (by norm_num)
  have hι₁ι : ι₁ ≤ ι := min_le_left _ _
  have hι₁10 : ι₁ ≤ 1 / 10 := min_le_right _ _
  set ιL : ℝ := ι₁ / 4 with hιL
  set ε : ℝ := 1 / 5 - ι₁ / 2 with hε
  set δ : ℝ := 1 / 5 + ι₁ / 4 with hδ
  have hε0 : 0 < ε := by rw [hε]; linarith
  have hε1 : ε ≤ 1 / 5 := by rw [hε]; linarith
  have hβ0 : 0 < δ + 2 * (1 + ιL) * ε := by rw [hδ, hιL, hε]; nlinarith
  have hβ1 : δ + 2 * (1 + ιL) * ε < 3 / 5 := by rw [hδ, hιL, hε]; nlinarith
  obtain ⟨c₂, hc₂, x₀, hx₀⟩ := larsen_lemma_2 ιL (by rw [hιL]; positivity) (by rw [hιL]; linarith)
    δ (by rw [hδ]; positivity) ε hε0 hε1 (2 * (K : ℝ)) (1 / 4) (by norm_num)
  obtain ⟨c₀, y₁, hc₀, hgood⟩ := LarsenShiftedCarmichael.p246m_goodp (δ + 2 * (1 + ιL) * ε) hβ0 hβ1
  -- the "large y" conditions
  have hevz : ∀ᶠ z : ℝ in atTop, 65 ≤ z ∧ 4 * (K : ℝ) + 2 ≤ z ∧ 4 * max x₀ (Real.exp 1) ≤ z ∧
      2 * z ≤ (z ^ 5 / 4) ^ δ :=
    (eventually_ge_atTop _).and ((eventually_ge_atTop _).and ((eventually_ge_atTop _).and
      (ev_delta δ (by rw [hδ]; linarith))))
  have hevz' : ∀ᶠ y : ℝ in atTop, 65 ≤ y ^ ((1 : ℝ) / 6) ∧ 4 * (K : ℝ) + 2 ≤ y ^ ((1 : ℝ) / 6) ∧
      4 * max x₀ (Real.exp 1) ≤ y ^ ((1 : ℝ) / 6) ∧
      2 * y ^ ((1 : ℝ) / 6) ≤ ((y ^ ((1 : ℝ) / 6)) ^ 5 / 4) ^ δ :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)).eventually hevz
  have hev1 : ∀ᶠ y : ℝ in atTop, max y₁ (max 4 (Real.exp 1)) ≤ y := eventually_ge_atTop _
  have hev2 : ∀ᶠ y : ℝ in atTop, 2 ≤ y ^ ι₁ := (tendsto_rpow_atTop hι₁pos).eventually_ge_atTop 2
  have hev3 : ∀ᶠ y : ℝ in atTop, 4 ≤ y ^ (7 * ι₁ / 12) :=
    (tendsto_rpow_atTop (by positivity)).eventually_ge_atTop 4
  have hev4 : ∀ᶠ y : ℝ in atTop, 2 ≤ y ^ ((1 : ℝ) / 6 - ι₁) ∧
      20 * K * Real.log y ^ 2 / c₂ ≤ y ^ ((1 : ℝ) / 6 - ι₁) := by
    have ha : (0 : ℝ) < 1 / 6 - ι₁ := by linarith
    have h1 := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) ha).bound (c := c₂ / (20 * K))
      (by positivity)
    refine ((tendsto_rpow_atTop ha).eventually_ge_atTop 2).and ?_
    filter_upwards [h1, eventually_gt_atTop 1] with y hy hy1
    have h0 : 0 ≤ Real.log y := (Real.log_pos hy1).le
    rw [Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), Real.rpow_two] at hy
    rw [div_le_iff₀ hc₂]
    have h2 := mul_le_mul_of_nonneg_left hy (by positivity : (0 : ℝ) ≤ 20 * K)
    have e : 20 * (K : ℝ) * (c₂ / (20 * K) * y ^ ((1 : ℝ) / 6 - ι₁)) =
        y ^ ((1 : ℝ) / 6 - ι₁) * c₂ := by field_simp
    linarith
  obtain ⟨y₀, hy₀⟩ := eventually_atTop.1 (hev1.and (hevz'.and (hev2.and (hev3.and hev4))))
  refine ⟨c₀ * c₂ / (96 * K), div_pos (mul_pos hc₀ hc₂) (by positivity), y₀, fun y hy => ?_⟩
  obtain ⟨hyA, ⟨hzA, hzB, hzC, hzD⟩, hι2, h4ι, hW2, hWbig⟩ := hy₀ y hy
  have hyy₁ : y₁ ≤ y := (le_max_left _ _).trans hyA
  have hy4 : 4 ≤ y := ((le_max_left _ _).trans (le_max_right _ _)).trans hyA
  have hyexp : Real.exp 1 ≤ y := ((le_max_right _ _).trans (le_max_right _ _)).trans hyA
  have hypos : 0 < y := by linarith
  obtain ⟨G, hGcard, hG⟩ := hgood y hyy₁
  set z := y ^ ((1 : ℝ) / 6) with hz
  have hzpos : 0 < z := by linarith
  set L := Real.log y with hL
  have hL1 : 1 ≤ L := by rw [hL, Real.le_log_iff_exp_le hypos]; exact hyexp
  have hLpos : 0 < L := by linarith
  set W := y ^ ((1 : ℝ) / 6 - ι₁) with hW
  have hWpos : 0 < W := by linarith
  have hy6 : z ^ 6 = y := by rw [hz, rpow_nat y _ hypos.le 6]; norm_num
  have hz5 : z ^ 5 = y ^ ((5 : ℝ) / 6) := by rw [hz, rpow_nat y _ hypos.le 5]; norm_num
  have hyz : y / z = z ^ 5 := by rw [← hy6]; field_simp
  have hz1 : 1 ≤ z := by linarith
  have hz5y : z ^ 5 ≤ y := by rw [← hy6]; exact pow_le_pow_right₀ hz1 (by norm_num)
  have hWz : W ≤ z / 2 := by
    have : W = z / y ^ ι₁ := by rw [hW, hz, Real.rpow_sub hypos]
    rw [this, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hWιy : y ^ ((1 : ℝ) / 6 - ι) ≤ W :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  -- the target set
  set Sset : Set ℕ := {q : ℕ | q.Prime ∧ (q : ℝ) ≤ y ∧ (q : ℤ) ≡ c [ZMOD ((4 * K : ℕ) : ℤ)] ∧
          Odd ((q - 1) / 2) ∧ Squarefree ((q - 1) / 2) ∧ 2 ≤ ((q - 1) / 2).primeFactors.card ∧
          ∀ ℓ ∈ ((q - 1) / 2).primeFactors, y ^ ((1 : ℝ) / 6 - ι) ≤ (ℓ : ℝ)} with hSdef
  have hper : ∀ p ∈ G, ∃ T : Finset ℕ, (∀ k ∈ T, 1 ≤ k ∧ 2 * p * k + 1 ∈ Sset) ∧
      c₂ * z ^ 5 / (16 * K * L ^ 2) ≤ (T.card : ℝ) := by
    intro p hp
    obtain ⟨hpr, hpl, hpu, hhyp⟩ := hG p hp
    exact perp K hKpos c hc4 hcK ι ι₁ ε δ ιL hι₁ι hι₁pos hε hε0 (hε1.trans (by norm_num)) hδ c₂ x₀ hc₂ hx₀ y z L W
      hypos hy4 hL hzA hzB hzC hzD h4ι hWbig hL1 hW2 hWpos hy6 hz5 hz5y hWz hWιy hW p hpr hpl hpu
      hhyp
  choose! T hT1 hT2 using hper
  have hSfin : Sset.Finite :=
    (Set.finite_Iic ⌊y⌋₊).subset (fun q hq => Nat.le_floor hq.2.1)
  have hy7 : y < 2 * (z / 2) ^ 7 := by
    have e : 2 * (z / 2) ^ 7 = z ^ 6 * z / 64 := by ring
    rw [e, hy6]
    have := mul_lt_mul_of_pos_left (show (64 : ℝ) < z by linarith) hypos
    linarith
  have hfiber := LarsenShiftedCarmichael.p246m_fiber y z hzpos hy7 G
    (fun p hp => ⟨(hG p hp).1, (hG p hp).2.1⟩) T (fun p hp k hk => (hT1 p hp k hk).1)
    hSfin.toFinset (fun p hp k hk => hSfin.mem_toFinset.2 (hT1 p hp k hk).2)
    (fun q hq => (hSfin.mem_toFinset.1 hq).2.1)
  have hAp : 0 < c₂ * z ^ 5 / (16 * K * L ^ 2) := by positivity
  have hsumT : (G.card : ℝ) * (c₂ * z ^ 5 / (16 * K * L ^ 2)) ≤ ∑ p ∈ G, ((T p).card : ℝ) := by
    calc (G.card : ℝ) * (c₂ * z ^ 5 / (16 * K * L ^ 2))
        = ∑ p ∈ G, (c₂ * z ^ 5 / (16 * K * L ^ 2)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum (fun p hp => hT2 p hp)
  have hcardS : (Sset.ncard : ℝ) = (hSfin.toFinset.card : ℝ) := by
    rw [Set.ncard_eq_toFinset_card _ hSfin]
  have hfiberR : ∑ p ∈ G, ((T p).card : ℝ) ≤ 6 * (hSfin.toFinset.card : ℝ) := by
    exact_mod_cast hfiber
  have h1 := mul_le_mul_of_nonneg_right hGcard hAp.le
  have e : c₀ * c₂ / (96 * K) * y / L ^ 3 =
      (c₀ * z / L * (c₂ * z ^ 5 / (16 * K * L ^ 2))) / 6 := by
    rw [← hy6]; field_simp; ring
  rw [e, hcardS]
  linarith
