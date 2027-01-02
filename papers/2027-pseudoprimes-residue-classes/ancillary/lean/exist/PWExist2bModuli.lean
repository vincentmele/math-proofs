/-
  Stage 2b of the existence chain (1 Jan 2027): the moduli of Proposition 7.4 of the paper for even m.
  Copies of paper 242's accepted proofs of `lemma_3_2_moduli`, `p246r_base`, `p246r_prop_7_6` and `p246r_moduli`
  (Prove2Me theorems of mission `LarsenShiftedCarmichael`, by vincentmele, Apache-2.0), with ONE change, made by
  `gen_2b_moduli.py`: the modulus `4 * Klcm t` of the class of the primes `q` is replaced by `4 * K` for an arbitrary
  positive `K`, and the hypothesis on the prime factors of `Klcm t` by the conclusion `CongOK K c` of the lemma
  `p246m_cong` (the class of the cofactor `k` modulo `2K`).  With `K := 2 * Klcm t` this gives `q ≡ c (mod 8 Klcm t)`,
  so `q ≡ 7 (mod 8)` when `c ≡ 7 (mod 8)`; the formal moduli lemmas of 242 only fix `q` modulo `4 Klcm t`.
  New here: `PW.Two.CongOK` (definition) and `PW.Two.cong8` (the analogue of `p246m_cong` modulo `8 K`), and the
  generalised copies `PW.Two.lemma32gen`, `PW.Two.base`, `PW.Two.prop76`, `PW.Two.moduli`.
  This module states no theorem of the paper; it is a helper for `PWExist2bChain.lean`.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_LarsenShiftedCarmichael_larsen_lemma_2
import Theorems.Thm_LarsenShiftedCarmichael_lemma_3_1_targets
import Theorems.Thm_LarsenShiftedCarmichael_p246m_goodp
import Theorems.Thm_LarsenShiftedCarmichael_p246m_exc
import Theorems.Thm_LarsenShiftedCarmichael_p246m_fiber
import Theorems.Thm_LarsenShiftedCarmichael_p246m_member
import Theorems.Thm_LarsenShiftedCarmichael_p246r_prop8
import Theorems.Thm_LarsenShiftedCarmichael_p246r_asymp
import Theorems.Thm_LarsenShiftedCarmichael_p246r_qrand
import Theorems.Thm_LarsenShiftedCarmichael_p246r_qsplit
import Theorems.Thm_LarsenShiftedCarmichael_p246r_lemma_7_7
import Theorems.Thm_LarsenShiftedCarmichael_p246r_lemma_11

namespace PW.Two

/-- The conclusion of `p246m_cong` of paper 242 for the modulus `K` and the class `c`: for every prime `p > 2K` there is
a class `b` of the cofactor `k` modulo `2K` such that `2pk + 1 ≡ c (mod 4K)` for `k ≡ b (mod 2K)`, with `b` and
`b·2p + 1` prime to `2K`. -/
def CongOK (K : ℕ) (c : ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → 2 * K < p → ∃ b : ℤ, (∀ k : ℕ, (k : ℤ) ≡ b [ZMOD ((2 * K : ℕ) : ℤ)] →
        ((2 * p * k + 1 : ℕ) : ℤ) ≡ c [ZMOD ((4 * K : ℕ) : ℤ)]) ∧
      Int.gcd (b * ((2 * p : ℕ) : ℤ) + 1) ((2 * K : ℕ) : ℤ) = 1 ∧
      Int.gcd b ((2 * K : ℕ) : ℤ) = 1

private lemma gcd_one4 (a : ℤ) (K : ℕ) (hK : 0 < K) (h : ∀ ℓ ∈ K.primeFactors, ¬ (ℓ : ℤ) ∣ a)
    (ha2 : ¬ (2 : ℤ) ∣ a) : Int.gcd a ((2 * (2 * K) : ℕ) : ℤ) = 1 := by
  show Nat.gcd a.natAbs (((2 * (2 * K) : ℕ) : ℤ)).natAbs = 1
  rw [Int.natAbs_natCast]
  apply Nat.coprime_of_dvd
  intro r hr hra hr2
  rcases (Nat.Prime.dvd_mul hr).1 hr2 with h2 | h2'
  · have : r = 2 := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 h2
    subst this
    exact ha2 (Int.natCast_dvd.2 hra)
  · rcases (Nat.Prime.dvd_mul hr).1 h2' with h3 | hK'
    · have : r = 2 := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 h3
      subst this
      exact ha2 (Int.natCast_dvd.2 hra)
    · exact h r (Nat.mem_primeFactors.2 ⟨hr, hK', by omega⟩) (Int.natCast_dvd.2 hra)

/-- The analogue of `p246m_cong` modulo `8K`: for `c ≡ 7 (mod 8)` prime to the primes of `K` (and `c - 1` too), the
cofactors `k ≡ b (mod 4K)` give `2pk + 1 ≡ c (mod 8K)`. -/
theorem cong8 (K : ℕ) (hK : 0 < K) (c : ℤ) (hc8 : c % 8 = 7)
    (hcK : ∀ ℓ ∈ K.primeFactors, ¬ (ℓ : ℤ) ∣ c ∧ ¬ (ℓ : ℤ) ∣ c - 1) : CongOK (2 * K) c := by
  intro p hp hpK
  have hcop : Nat.Coprime p (4 * K) := by
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro h
    have := Nat.le_of_dvd (by omega) h
    omega
  have hcopZ : IsCoprime (p : ℤ) ((4 * K : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.2 hcop
  obtain ⟨u, v, huv⟩ := hcopZ
  obtain ⟨m, hm⟩ : ∃ m : ℤ, c = 8 * m + 7 := ⟨c / 8, by omega⟩
  have hK4 : ((4 * K : ℕ) : ℤ) = 4 * (K : ℤ) := by push_cast; ring
  have hK4' : ((2 * (2 * K) : ℕ) : ℤ) = 4 * (K : ℤ) := by push_cast; ring
  have hK8' : ((4 * (2 * K) : ℕ) : ℤ) = 8 * (K : ℤ) := by push_cast; ring
  have hp' : ((2 * p : ℕ) : ℤ) = 2 * (p : ℤ) := by push_cast; ring
  rw [hK4] at huv
  have key : c - 1 = 2 * (p : ℤ) * ((4 * m + 3) * u) + 8 * (K : ℤ) * v * (4 * m + 3) := by
    rw [hm]; linear_combination (-2 * (4 * m + 3)) * huv
  have hodd : ¬ (2 : ℤ) ∣ ((4 * m + 3) * u) := by
    intro h
    rcases Int.prime_two.dvd_or_dvd h with h1 | h1
    · omega
    · have : (2 : ℤ) ∣ u * p + v * (4 * K) := by
        apply dvd_add (Dvd.dvd.mul_right h1 _) ⟨v * (2 * K), by ring⟩
      rw [huv] at this; omega
  refine ⟨(4 * m + 3) * u, ?_, ?_, ?_⟩
  · intro k hk
    rw [Int.modEq_iff_dvd] at hk ⊢
    obtain ⟨j, hj⟩ := hk
    rw [hK4'] at hj
    rw [hK8']
    push_cast
    refine ⟨p * j + v * (4 * m + 3), ?_⟩
    linear_combination key + (2 * (p : ℤ)) * hj
  · apply gcd_one4 _ K hK
    · intro ℓ hℓ hdiv
      have hℓK : (ℓ : ℤ) ∣ (K : ℤ) := Int.natCast_dvd_natCast.2 (Nat.dvd_of_mem_primeFactors hℓ)
      have : (ℓ : ℤ) ∣ c := by
        have e : c = ((4 * m + 3) * u * ((2 * p : ℕ) : ℤ) + 1) + 8 * (K : ℤ) * v * (4 * m + 3) := by
          rw [hp']; linear_combination key
        rw [e]
        exact dvd_add hdiv (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left hℓK _) _) _)
      exact (hcK ℓ hℓ).1 this
    · intro h
      have e : ((4 * m + 3) * u * ((2 * p : ℕ) : ℤ) + 1) = 2 * ((4 * m + 3) * u * p) + 1 := by
        rw [hp']; ring
      rw [e] at h
      omega
  · apply gcd_one4 _ K hK
    · intro ℓ hℓ hdiv
      have hℓK : (ℓ : ℤ) ∣ (K : ℤ) := Int.natCast_dvd_natCast.2 (Nat.dvd_of_mem_primeFactors hℓ)
      have : (ℓ : ℤ) ∣ c - 1 := by
        rw [key]
        exact dvd_add (Dvd.dvd.mul_left hdiv _)
          (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left hℓK _) _) _)
      exact (hcK ℓ hℓ).2 this
    · exact hodd

end PW.Two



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
    (hcong : PW.Two.CongOK K c)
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
  obtain ⟨b, hbc, hbg1, hbg2⟩ := hcong p hpr hpK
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
theorem _root_.PW.Two.lemma32gen (t : ℤ) (ht : Odd t) (htE : ¬ InE t) (c : ℤ) (hc4 : c % 4 = 3)
    (K : ℕ) (hKpos : 0 < K) (hcong : PW.Two.CongOK K c)
    (hct : ∀ q : ℕ, q.Prime → (q : ℤ) ≡ c [ZMOD (4 * K : ℕ)] → jacobiSym t q = 1)
    (ι : ℝ) (hι : 0 < ι) :
    (∃ C : ℝ, 0 < C ∧ ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y →
      C * y / Real.log y ^ 3 ≤
        ({q : ℕ | q.Prime ∧ (q : ℝ) ≤ y ∧ (q : ℤ) ≡ c [ZMOD (4 * K : ℕ)] ∧
          Odd ((q - 1) / 2) ∧ Squarefree ((q - 1) / 2) ∧ 2 ≤ ((q - 1) / 2).primeFactors.card ∧
          ∀ ℓ ∈ ((q - 1) / 2).primeFactors, y ^ ((1 : ℝ) / 6 - ι) ≤ (ℓ : ℝ)}.ncard : ℝ)) ∧
    ∀ q : ℕ, q.Prime → (q : ℤ) ≡ c [ZMOD (4 * K : ℕ)] →
      jacobiSym t q = 1 ∧ Odd (orderOf (t : ZMod q)) := by
  refine ⟨?_, ?_⟩
  swap
  · intro q hq hqc
    have hj := hct q hq hqc
    refine ⟨hj, ?_⟩
    have h4 : (q : ℤ) ≡ c [ZMOD 4] := Int.ModEq.of_dvd ⟨K, by push_cast; ring⟩ hqc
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
    exact perp K hKpos c hc4 hcong ι ι₁ ε δ ιL hι₁ι hι₁pos hε hε0 (hε1.trans (by norm_num)) hδ c₂ x₀ hc₂ hx₀ y z L W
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




/-!
# The set `𝒬⁽¹⁾`: Lemma 3.2 restricted to `q ≥ y/log⁴ y` and to one value of `ℓ = ω((q-1)/2)`

Lemma 3.2 gives `≥ C₀ y/log³ y` primes; at most `y/log⁴ y + 1` of them are below `y/log⁴ y`; every `(q-1)/2 < y` has
at most six prime factors `≥ y^{1/6-ι}` (as `7(1/6 - ι) > 1`); pigeonhole over `ℓ ∈ [2, 6]`.
-/

namespace LarsenShiftedCarmichael

open Finset Filter

end LarsenShiftedCarmichael

open LarsenShiftedCarmichael Finset Filter

theorem _root_.PW.Two.base (t : ℤ) (ht : Odd t) (htE : ¬ InE t) (c : ℤ) (hc4 : c % 4 = 3)
    (K : ℕ) (hKpos : 0 < K) (hcong : PW.Two.CongOK K c)
    (hct : ∀ q : ℕ, q.Prime → (q : ℤ) ≡ c [ZMOD (4 * K : ℕ)] → jacobiSym t q = 1)
    (ι : ℝ) (hι : 0 < ι) (hι' : ι ≤ 1 / 100) :
    ∃ C : ℝ, 0 < C ∧ ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → ∃ (ℓ : ℕ) (Q₀ : Finset ℕ), 2 ≤ ℓ ∧ ℓ ≤ 6 ∧
      C * y / Real.log y ^ 3 ≤ (Q₀.card : ℝ) ∧
      ∀ q ∈ Q₀, q.Prime ∧ y / Real.log y ^ 4 ≤ (q : ℝ) ∧ (q : ℝ) ≤ y ∧
        (q : ℤ) ≡ c [ZMOD (4 * K : ℕ)] ∧ Odd ((q - 1) / 2) ∧ Squarefree ((q - 1) / 2) ∧
        ((q - 1) / 2).primeFactors.card = ℓ ∧
        ∀ p ∈ ((q - 1) / 2).primeFactors, y ^ ((1 : ℝ) / 6 - ι) ≤ (p : ℝ) := by
  classical
  obtain ⟨C₀, hC₀, y₁, hy₁⟩ := (PW.Two.lemma32gen t ht htE c hc4 K hKpos hcong hct ι hι).1
  -- y/log⁴ y + 1 ≤ (C₀/2) y/log³ y for large y
  have hev : ∀ᶠ y : ℝ in atTop, y / Real.log y ^ 4 + 1 ≤ C₀ / 2 * y / Real.log y ^ 3 := by
    have h1 := (Real.tendsto_log_atTop.eventually_ge_atTop (4 / C₀))
    have h2 := (isLittleO_log_rpow_rpow_atTop 3 (show (0 : ℝ) < 1 by norm_num)).bound
      (show (0 : ℝ) < C₀ / 4 by positivity)
    filter_upwards [h1, h2, eventually_ge_atTop (Real.exp 1)] with y hy1 hy2 hy3
    have hy0 : 0 < y := lt_of_lt_of_le (Real.exp_pos 1) hy3
    have hlog1 : 1 ≤ Real.log y := by rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hy3
    have hlpos : 0 < Real.log y := by linarith
    have hl3 : 0 < Real.log y ^ 3 := by positivity
    have hy2' : Real.log y ^ 3 ≤ C₀ / 4 * y := by
      have h := hy2
      rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.rpow_one, abs_of_pos hy0,
        show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, abs_of_pos hl3] at h
      exact h
    have h4 : 4 ≤ C₀ * Real.log y := by
      have := (div_le_iff₀ hC₀).1 hy1; linarith
    have e1 : y / Real.log y ^ 4 ≤ C₀ / 4 * y / Real.log y ^ 3 := by
      calc y / Real.log y ^ 4 = (y / Real.log y ^ 3) * (1 / Real.log y) := by field_simp
        _ ≤ (y / Real.log y ^ 3) * (C₀ / 4) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [div_le_iff₀ hlpos]; linarith
        _ = C₀ / 4 * y / Real.log y ^ 3 := by ring
    have e2 : (1 : ℝ) ≤ C₀ / 4 * y / Real.log y ^ 3 := by
      rw [le_div_iff₀ hl3]; linarith
    have e3 : C₀ / 2 * y / Real.log y ^ 3 = C₀ / 4 * y / Real.log y ^ 3 + C₀ / 4 * y / Real.log y ^ 3 := by
      ring
    linarith
  obtain ⟨y₂, hy₂⟩ := eventually_atTop.1 hev
  refine ⟨C₀ / 10, by positivity, max (max y₁ y₂) (Real.exp 1), fun y hy => ?_⟩
  have hyy₁ : y₁ ≤ y := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hy)
  have hyy₂ : y₂ ≤ y := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hy)
  have hye : Real.exp 1 ≤ y := le_trans (le_max_right _ _) hy
  have hy0 : 0 < y := lt_of_lt_of_le (Real.exp_pos 1) hye
  have hy1 : 1 < y := lt_of_lt_of_le (by have := Real.add_one_lt_exp (one_ne_zero); linarith) hye
  -- the set of Lemma 3.2 as a finset
  set P : ℕ → Prop := fun q => q.Prime ∧ (q : ℝ) ≤ y ∧ (q : ℤ) ≡ c [ZMOD (4 * K : ℕ)] ∧
      Odd ((q - 1) / 2) ∧ Squarefree ((q - 1) / 2) ∧ 2 ≤ ((q - 1) / 2).primeFactors.card ∧
      ∀ ℓ ∈ ((q - 1) / 2).primeFactors, y ^ ((1 : ℝ) / 6 - ι) ≤ (ℓ : ℝ) with hP
  set S : Finset ℕ := (Finset.range (⌊y⌋₊ + 1)).filter P with hS
  have hSset : {q : ℕ | P q} = ↑S := by
    ext q
    simp only [Set.mem_setOf_eq, hS, Finset.coe_filter, Finset.mem_range]
    constructor
    · intro h; exact ⟨Nat.lt_succ_of_le (Nat.le_floor h.2.1), h⟩
    · intro h; exact h.2
  have hScard : C₀ * y / Real.log y ^ 3 ≤ (S.card : ℝ) := by
    have := hy₁ y hyy₁
    rw [show ({q : ℕ | q.Prime ∧ (q : ℝ) ≤ y ∧ (q : ℤ) ≡ c [ZMOD (4 * K : ℕ)] ∧
        Odd ((q - 1) / 2) ∧ Squarefree ((q - 1) / 2) ∧ 2 ≤ ((q - 1) / 2).primeFactors.card ∧
        ∀ ℓ ∈ ((q - 1) / 2).primeFactors, y ^ ((1 : ℝ) / 6 - ι) ≤ (ℓ : ℝ)} : Set ℕ) = ↑S from hSset,
      Set.ncard_coe_finset] at this
    exact this
  -- discard the small q
  set S' := S.filter (fun q : ℕ => y / Real.log y ^ 4 ≤ (q : ℝ)) with hS'
  have hsmall : ((S.filter (fun q : ℕ => ¬ y / Real.log y ^ 4 ≤ (q : ℝ))).card : ℝ) ≤ y / Real.log y ^ 4 + 1 := by
    have hsub : S.filter (fun q : ℕ => ¬ y / Real.log y ^ 4 ≤ (q : ℝ)) ⊆ Finset.range (⌊y / Real.log y ^ 4⌋₊ + 1) := by
      intro q hq
      have h := (Finset.mem_filter.1 hq).2
      push Not at h
      exact Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor h.le))
    have := Finset.card_le_card hsub
    rw [Finset.card_range] at this
    have hfl : (⌊y / Real.log y ^ 4⌋₊ : ℝ) ≤ y / Real.log y ^ 4 :=
      Nat.floor_le (by have := Real.log_nonneg hy1.le; positivity)
    calc ((S.filter (fun q : ℕ => ¬ y / Real.log y ^ 4 ≤ (q : ℝ))).card : ℝ) ≤ (⌊y / Real.log y ^ 4⌋₊ + 1 : ℕ) := by
          exact_mod_cast this
      _ ≤ y / Real.log y ^ 4 + 1 := by push_cast; linarith
  have hS'card : C₀ / 2 * y / Real.log y ^ 3 ≤ (S'.card : ℝ) := by
    have h := Finset.card_filter_add_card_filter_not (s := S) (fun q : ℕ => y / Real.log y ^ 4 ≤ (q : ℝ))
    have h' : (S'.card : ℝ) + ((S.filter (fun q : ℕ => ¬ y / Real.log y ^ 4 ≤ (q : ℝ))).card : ℝ) = S.card := by
      exact_mod_cast h
    have := hy₂ y hyy₂
    have e : C₀ * y / Real.log y ^ 3 = 2 * (C₀ / 2 * y / Real.log y ^ 3) := by ring
    linarith
  -- ω((q-1)/2) ≤ 6
  have hω6 : ∀ q ∈ S', ((q - 1) / 2).primeFactors.card ≤ 6 := by
    intro q hq
    obtain ⟨hqS, _⟩ := Finset.mem_filter.1 hq
    obtain ⟨_, hPq⟩ := Finset.mem_filter.1 hqS
    obtain ⟨hqp, hqy, _, _, hsq, _, hbig⟩ := hPq
    by_contra h7
    push Not at h7
    have hm0 : (q - 1) / 2 ≠ 0 := by
      intro h0; rw [h0] at h7; simp at h7
    have hprod : ∏ p ∈ ((q - 1) / 2).primeFactors, p = (q - 1) / 2 := Nat.prod_primeFactors_of_squarefree hsq
    have hge : (y ^ ((1 : ℝ) / 6 - ι)) ^ ((q - 1) / 2).primeFactors.card ≤ (((q - 1) / 2 : ℕ) : ℝ) := by
      calc (y ^ ((1 : ℝ) / 6 - ι)) ^ ((q - 1) / 2).primeFactors.card
          = ∏ p ∈ ((q - 1) / 2).primeFactors, y ^ ((1 : ℝ) / 6 - ι) := by rw [Finset.prod_const]
        _ ≤ ∏ p ∈ ((q - 1) / 2).primeFactors, (p : ℝ) :=
            Finset.prod_le_prod (fun _ _ => by positivity) (fun p hp => hbig p hp)
        _ = (((q - 1) / 2 : ℕ) : ℝ) := by rw [← Nat.cast_prod, hprod]
    have hyb : 1 ≤ y ^ ((1 : ℝ) / 6 - ι) := Real.one_le_rpow hy1.le (by linarith)
    have h7' : (y ^ ((1 : ℝ) / 6 - ι)) ^ 7 ≤ (y ^ ((1 : ℝ) / 6 - ι)) ^ ((q - 1) / 2).primeFactors.card :=
      pow_le_pow_right₀ hyb h7
    have hpow : (y ^ ((1 : ℝ) / 6 - ι)) ^ 7 = y ^ (7 * ((1 : ℝ) / 6 - ι)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hy0.le]; ring_nf
    have hlt : y < y ^ (7 * ((1 : ℝ) / 6 - ι)) := by
      calc y = y ^ (1 : ℝ) := (Real.rpow_one y).symm
        _ < y ^ (7 * ((1 : ℝ) / 6 - ι)) := Real.rpow_lt_rpow_of_exponent_lt hy1 (by linarith)
    have hmq : (((q - 1) / 2 : ℕ) : ℝ) ≤ y := by
      have : (q - 1) / 2 ≤ q := by omega
      calc (((q - 1) / 2 : ℕ) : ℝ) ≤ q := by exact_mod_cast this
        _ ≤ y := hqy
    linarith
  -- pigeonhole over ℓ ∈ [2, 6]
  have hmaps : ∀ q ∈ S', ((q - 1) / 2).primeFactors.card ∈ Finset.Icc 2 6 := by
    intro q hq
    have h2 := (Finset.mem_filter.1 (Finset.mem_filter.1 hq).1).2.2.2.2.2.2.1
    exact Finset.mem_Icc.2 ⟨h2, hω6 q hq⟩
  have hb : (Finset.Icc 2 6).card • (C₀ / 10 * y / Real.log y ^ 3) ≤ (S'.card : ℝ) := by
    rw [Nat.card_Icc, nsmul_eq_mul]
    have : ((6 + 1 - 2 : ℕ) : ℝ) * (C₀ / 10 * y / Real.log y ^ 3) = C₀ / 2 * y / Real.log y ^ 3 := by
      norm_num; ring
    rw [this]; exact hS'card
  obtain ⟨ℓ, hℓ, hfib⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to hmaps
    ⟨2, by simp⟩ hb
  refine ⟨ℓ, S'.filter (fun q => ((q - 1) / 2).primeFactors.card = ℓ), (Finset.mem_Icc.1 hℓ).1,
    (Finset.mem_Icc.1 hℓ).2, hfib, fun q hq => ?_⟩
  obtain ⟨hqS', hqℓ⟩ := Finset.mem_filter.1 hq
  obtain ⟨hqS, hqbig⟩ := Finset.mem_filter.1 hqS'
  obtain ⟨_, hqp, hqy, hqc, hodd, hsq, _, hpf⟩ := Finset.mem_filter.1 hqS
  exact ⟨hqp, hqbig, hqy, hqc, hodd, hsq, hqℓ, hpf⟩




/-!
# Proposition 7.6: the sets `𝒬₁, 𝒬₂` with Properties (2′), (3)–(6), 8 and (7^V)

For large `y`: `𝒬⁽¹⁾` from Lemma 3.2 (`p246r_base`), minus the `O(log)` primes of Property 8 (`p246r_prop8`);
Steps 1–2 (`p246r_qrand`) give `𝒬`, Steps 3–4 (`p246r_qsplit`) give `𝒬₁, 𝒬₂`; the numerical conditions hold for
large `y` (`p246r_asymp`).
-/

namespace LarsenShiftedCarmichael

open Finset Filter

end LarsenShiftedCarmichael

open LarsenShiftedCarmichael Finset Filter

set_option maxHeartbeats 800000 in
theorem _root_.PW.Two.prop76 (t : ℤ) (ht : Odd t) (htE : ¬ InE t) (c : ℤ) (hc4 : c % 4 = 3)
    (K : ℕ) (hKpos : 0 < K) (hcong : PW.Two.CongOK K c)
    (hct : ∀ q : ℕ, q.Prime → (q : ℤ) ≡ c [ZMOD (4 * K : ℕ)] → jacobiSym t q = 1)
    (ι : ℝ) (hι : 0 < ι) (hι' : ι ≤ 1 / 100) (ρ : ℝ) (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 18 - 3 * ι)
    (κ : ℕ) (hκ : 20 ≤ κ) (s : ℕ → ℕ) (Z : ℝ → ℕ) (G : ℝ → ℝ)
    (hG : ∀ᶠ y in Filter.atTop, 1 ≤ G y ∧ G y < s (Z y) ∧ Real.logb 2 (G y) ≤ y ^ ((1 : ℝ) / 2)) :
    ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → ∃ (ℓ : ℕ) (Q₁ Q₂ : Finset ℕ), 2 ≤ ℓ ∧ ℓ ≤ 6 ∧
      (∀ q ∈ Q₁ ∪ Q₂, q.Prime ∧ y / (2 ^ ℓ * Real.log y ^ 10) ≤ (q : ℝ) ∧ (q : ℝ) ≤ y ∧
        (q : ℤ) ≡ c [ZMOD (4 * K : ℕ)] ∧ jacobiSym t q = 1 ∧ Odd (orderOf (t : ZMod q)) ∧
        Odd ((q - 1) / 2) ∧ Squarefree ((q - 1) / 2) ∧ ((q - 1) / 2).primeFactors.card = ℓ ∧
        ∀ p ∈ ((q - 1) / 2).primeFactors, y ^ ((1 : ℝ) / 6 - ι) ≤ (p : ℝ)) ∧
      y ^ (1 / 6 - 2 * ι + ρ) / Real.log y ^ (κ + 1) ≤ (Q₁.card : ℝ) ∧
      y ^ (1 / 6 - 2 * ι + ρ) / Real.log y ^ (κ + 1) ≤ (Q₂.card : ℝ) ∧
      (Q₁.card : ℝ) + Q₂.card ≤ y ^ (1 / 6 - 2 * ι + ρ) / Real.log y ^ κ ∧
      (((Q₁ ∪ Q₂).biUnion fun q => ((q - 1) / 2).primeFactors).card : ℝ) ≤ 30 * y ^ (1 / 6 - 2 * ι) ∧
      (∀ p : ℕ, p.Prime → (((Q₁ ∪ Q₂).filter fun q => p ∣ (q - 1) / 2).card : ℝ) ≤ y ^ ρ) ∧
      Disjoint Q₁ Q₂ ∧ (∀ q₁ ∈ Q₁, ∀ q₂ ∈ Q₂, Nat.Coprime ((q₁ - 1) / 2) ((q₂ - 1) / 2)) ∧
      (Nat.gcd (s (Z y)) (∏ q ∈ Q₁, q) : ℝ) < (s (Z y) : ℝ) / G y ∧
      (Nat.gcd (s (Z y)) (∏ q ∈ Q₂, q) : ℝ) < (s (Z y) : ℝ) / G y ∧
      (∀ S ⊆ Q₁, (S.card : ℝ) ≤ y ^ ρ → ∀ χ : DirichletCharacter ℂ (∏ q ∈ S, q), χ ≠ 1 → ∀ β : ℝ,
        y ^ (1 / 6 - 4 * ι) ≤ ∑ q ∈ Q₂, distNearestInt (Complex.arg (χ (q : ZMod (∏ q ∈ S, q))) /
          (2 * Real.pi) - β) ^ 2) ∧
      (∀ S ⊆ Q₂, (S.card : ℝ) ≤ y ^ ρ → ∀ χ : DirichletCharacter ℂ (∏ q ∈ S, q), χ ≠ 1 → ∀ β : ℝ,
        y ^ (1 / 6 - 4 * ι) ≤ ∑ q ∈ Q₁, distNearestInt (Complex.arg (χ (q : ZMod (∏ q ∈ S, q))) /
          (2 * Real.pi) - β) ^ 2) := by
  classical
  obtain ⟨C, hC, y₁, hy₁⟩ := PW.Two.base t ht htE c hc4 K hKpos hcong hct ι hι hι'
  have hev := p246r_asymp ι ρ (C / 2) κ hι hι' hρ hρ' (by positivity) hκ
  obtain ⟨y₀, hy₀⟩ := eventually_atTop.1 ((hev.and hG).and (eventually_ge_atTop y₁))
  refine ⟨y₀, fun y hy => ?_⟩
  obtain ⟨⟨⟨hy1, hL, hL5120, H2, H3, H4, H5, H6, H7, H8, H10, H11, H12, Hrem, Hsplit, H512, H2L⟩,
    hG1, hG2, hG3⟩, hyy₁⟩ := hy₀ y hy
  obtain ⟨ℓ, Q₀', hℓ2, hℓ6, hcard', hQ₀'⟩ := hy₁ y hyy₁
  have hy0 : 0 < y := by linarith
  have hL0 : 0 < Real.log y := by linarith
  -- Property 8
  obtain ⟨R, hRsub, hRcard, hR8⟩ := p246r_prop8 (s (Z y)) (G y) hG1 hG2 Q₀' (fun q hq => (hQ₀' q hq).1)
  have hQ₀ : ∀ q ∈ Q₀' \ R, q.Prime ∧ y / Real.log y ^ 4 ≤ (q : ℝ) ∧ (q : ℝ) ≤ y ∧ Odd ((q - 1) / 2) ∧
      Squarefree ((q - 1) / 2) ∧ ((q - 1) / 2).primeFactors.card = ℓ ∧
      ∀ p ∈ ((q - 1) / 2).primeFactors, y ^ ((1 : ℝ) / 6 - ι) ≤ (p : ℝ) := by
    intro q hq
    obtain ⟨h1, h2, h3, _, h5, h6, h7, h8⟩ := hQ₀' q (Finset.mem_sdiff.1 hq).1
    exact ⟨h1, h2, h3, h5, h6, h7, h8⟩
  have hcard : C / 2 * y / Real.log y ^ 3 ≤ ((Q₀' \ R).card : ℝ) := by
    rw [Finset.card_sdiff_of_subset hRsub, Nat.cast_sub (Finset.card_le_card hRsub)]
    have h1 : (R.card : ℝ) ≤ 1 + y ^ ((1 : ℝ) / 2) := by linarith
    have h2 : C * y / Real.log y ^ 3 = C / 2 * y / Real.log y ^ 3 + C / 2 * y / Real.log y ^ 3 := by ring
    linarith
  -- Steps 1–2
  obtain ⟨Q, hQsub, oQlow, oQup, oP4, oP6, oF⟩ := p246r_qrand ι ρ (C / 2) y κ hι hι' hρ hρ' (by positivity)
    hy1 hL H2 H3 H4 H5 H6 H7 H8 H10 H11 H12 ℓ hℓ2 hℓ6 (Q₀' \ R) hQ₀ hcard
  have hQQ : ∀ q ∈ Q, q ∈ Q₀' := fun q hq => (Finset.mem_sdiff.1 (hQsub hq)).1
  -- Steps 3–4
  have hyρ1 : 1 ≤ y ^ ρ := Real.one_le_rpow hy1 hρ.le
  have hm1 : 1 ≤ ⌊y ^ ρ⌋₊ := Nat.one_le_iff_ne_zero.2 (by
    have := Nat.floor_pos.2 hyρ1; omega)
  have hNn : 1 ≤ ⌈y⌉₊ := Nat.one_le_iff_ne_zero.2 (by
    intro h; have := Nat.ceil_eq_zero.1 h; linarith)
  have hQcard : (Q.card : ℝ) ≤ y := by
    have hsub : Q ⊆ Finset.Icc 1 ⌊y⌋₊ := fun q hq => Finset.mem_Icc.2
      ⟨(hQ₀' q (hQQ q hq)).1.one_lt.le, Nat.le_floor (hQ₀' q (hQQ q hq)).2.2.1⟩
    have := Finset.card_le_card hsub
    rw [Nat.card_Icc] at this
    calc (Q.card : ℝ) ≤ ((⌊y⌋₊ + 1 - 1 : ℕ) : ℝ) := by exact_mod_cast this
      _ = (⌊y⌋₊ : ℝ) := by simp
      _ ≤ y := Nat.floor_le (by linarith)
  have hX₁Q : y ^ (1 / 6 - 2 * ι) / Real.log y ^ (κ + 8) ≤ (Q.card : ℝ) := by
    have hyθρ : y ^ (1 / 6 - 2 * ι + ρ) = y ^ (1 / 6 - 2 * ι) * y ^ ρ := Real.rpow_add hy0 _ ρ
    refine le_trans ?_ oQlow.le
    rw [hyθρ, div_le_div_iff₀ (by positivity) (by positivity), pow_add]
    have h8 : (256 : ℝ) ≤ Real.log y ^ 8 := by
      calc (256 : ℝ) = 2 ^ 8 := by norm_num
        _ ≤ Real.log y ^ 8 := pow_le_pow_left₀ (by norm_num) hL 8
    have hθ0 : 0 ≤ y ^ (1 / 6 - 2 * ι) := by positivity
    have hLk : 0 ≤ Real.log y ^ κ := by positivity
    calc y ^ (1 / 6 - 2 * ι) * (40 * Real.log y ^ κ) ≤ y ^ (1 / 6 - 2 * ι) * (y ^ ρ * (Real.log y ^ κ * Real.log y ^ 8)) := by
          apply mul_le_mul_of_nonneg_left _ hθ0
          calc 40 * Real.log y ^ κ ≤ 256 * Real.log y ^ κ := by linarith
            _ ≤ Real.log y ^ 8 * Real.log y ^ κ := mul_le_mul_of_nonneg_right h8 hLk
            _ = 1 * (Real.log y ^ κ * Real.log y ^ 8) := by ring
            _ ≤ y ^ ρ * (Real.log y ^ κ * Real.log y ^ 8) := mul_le_mul_of_nonneg_right hyρ1 (by positivity)
      _ = y ^ (1 / 6 - 2 * ι) * y ^ ρ * (Real.log y ^ κ * Real.log y ^ 8) := by ring
  have hsum : 2 * (((Q.card : ℝ) + 1) ^ ⌊y ^ ρ⌋₊ * y ^ ⌊y ^ ρ⌋₊ * (⌈y⌉₊ : ℕ) + 1) *
      Real.exp (-(y ^ (1 / 6 - 2 * ι) / Real.log y ^ (κ + 8) / 2 ^ ℓ) / (8 * ℓ * (⌊y ^ ρ⌋₊ : ℕ))) < 1 := by
    have hNn1 : ((⌈y⌉₊ : ℕ) : ℝ) ≤ y + 1 := (Nat.ceil_lt_add_one (by linarith)).le
    have hc1 : ((Q.card : ℝ) + 1) ^ ⌊y ^ ρ⌋₊ ≤ (y + 1) ^ ⌊y ^ ρ⌋₊ :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    have hpre : ((Q.card : ℝ) + 1) ^ ⌊y ^ ρ⌋₊ * y ^ ⌊y ^ ρ⌋₊ * (⌈y⌉₊ : ℕ) + 1 ≤
        (y + 1) ^ ⌊y ^ ρ⌋₊ * y ^ ⌊y ^ ρ⌋₊ * (y + 1) + 1 := by
      have := mul_le_mul (mul_le_mul_of_nonneg_right hc1 (show (0 : ℝ) ≤ y ^ ⌊y ^ ρ⌋₊ by positivity)) hNn1
        (by positivity) (by positivity)
      linarith
    have hm : ((⌊y ^ ρ⌋₊ : ℕ) : ℝ) ≤ y ^ ρ := Nat.floor_le (by linarith)
    have hden : (2 : ℝ) ^ ℓ * (8 * ℓ * (⌊y ^ ρ⌋₊ : ℕ)) ≤ 3072 * y ^ ρ := by
      have h1 : (2 : ℝ) ^ ℓ ≤ 64 := by
        calc (2 : ℝ) ^ ℓ ≤ 2 ^ 6 := pow_le_pow_right₀ (by norm_num) hℓ6
          _ = 64 := by norm_num
      have h2 : (ℓ : ℝ) ≤ 6 := by exact_mod_cast hℓ6
      have h3 : 8 * (ℓ : ℝ) * (⌊y ^ ρ⌋₊ : ℕ) ≤ 48 * y ^ ρ := by
        have := mul_le_mul (show 8 * (ℓ : ℝ) ≤ 48 by linarith) hm (Nat.cast_nonneg _) (by norm_num)
        linarith
      calc (2 : ℝ) ^ ℓ * (8 * ℓ * (⌊y ^ ρ⌋₊ : ℕ)) ≤ 64 * (48 * y ^ ρ) :=
            mul_le_mul h1 h3 (by positivity) (by norm_num)
        _ = 3072 * y ^ ρ := by ring
    have hexp : Real.exp (-(y ^ (1 / 6 - 2 * ι) / Real.log y ^ (κ + 8) / 2 ^ ℓ) / (8 * ℓ * (⌊y ^ ρ⌋₊ : ℕ))) ≤
        Real.exp (-(y ^ (1 / 6 - 2 * ι) / (3072 * y ^ ρ * Real.log y ^ (κ + 8)))) := by
      apply Real.exp_le_exp.2
      rw [neg_div, neg_le_neg_iff, div_div, div_div]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      have hℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast (show 1 ≤ ℓ by omega)
      have hm1' : (1 : ℝ) ≤ (⌊y ^ ρ⌋₊ : ℕ) := by exact_mod_cast hm1
      calc Real.log y ^ (κ + 8) * (2 ^ ℓ * (8 * ℓ * (⌊y ^ ρ⌋₊ : ℕ))) ≤ Real.log y ^ (κ + 8) * (3072 * y ^ ρ) :=
            mul_le_mul_of_nonneg_left hden (by positivity)
        _ = 3072 * y ^ ρ * Real.log y ^ (κ + 8) := by ring
    calc _ ≤ 2 * ((y + 1) ^ ⌊y ^ ρ⌋₊ * y ^ ⌊y ^ ρ⌋₊ * (y + 1) + 1) *
          Real.exp (-(y ^ (1 / 6 - 2 * ι) / (3072 * y ^ ρ * Real.log y ^ (κ + 8)))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpre (by norm_num)) hexp (Real.exp_pos _).le (by positivity)
      _ < 1 := Hsplit
  obtain ⟨Q₁, Q₂, h1, h2, hdisj, hAdisj, hQ₁, hQ₂, V12, V21⟩ := p246r_qsplit y (y ^ ρ)
    (y ^ (1 / 6 - 2 * ι) / Real.log y ^ (κ + 8)) hy1 Q
    (fun q hq => ⟨(hQ₀' q (hQQ q hq)).1, (hQ₀' q (hQQ q hq)).2.2.1⟩) ℓ ⌊y ^ ρ⌋₊ ⌈y⌉₊ (by omega)
    (fun q hq => (hQ₀' q (hQQ q hq)).2.2.2.2.2.2.1) oP6 hNn oF hX₁Q hsum
  -- the conclusions
  have hU : ∀ q ∈ Q₁ ∪ Q₂, q ∈ Q := fun q hq => by
    rcases Finset.mem_union.1 hq with h | h
    · exact h1 h
    · exact h2 h
  have hV : y ^ (1 / 6 - 4 * ι) ≤ y ^ (1 / 6 - 2 * ι) / Real.log y ^ (κ + 8) / 2 ^ (ℓ + 3) := by
    have h512 : (2 : ℝ) ^ (ℓ + 3) ≤ 512 := by
      calc (2 : ℝ) ^ (ℓ + 3) ≤ 2 ^ 9 := pow_le_pow_right₀ (by norm_num) (by omega)
        _ = 512 := by norm_num
    have e : y ^ (1 / 6 - 4 * ι) = y ^ (1 / 6 - 2 * ι) / y ^ (2 * ι) := by
      rw [← Real.rpow_sub hy0]; ring_nf
    rw [e, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc Real.log y ^ (κ + 8) * 2 ^ (ℓ + 3) ≤ Real.log y ^ (κ + 8) * 512 :=
          mul_le_mul_of_nonneg_left h512 (by positivity)
      _ = 512 * Real.log y ^ (κ + 8) := by ring
      _ ≤ y ^ (2 * ι) := H512
  have hlowQ : y ^ (1 / 6 - 2 * ι + ρ) / Real.log y ^ (κ + 1) ≤ (Q.card : ℝ) / 2 ^ ℓ / 2 := by
    have h64 : (2 : ℝ) ^ ℓ ≤ 64 := by
      calc (2 : ℝ) ^ ℓ ≤ 2 ^ 6 := pow_le_pow_right₀ (by norm_num) hℓ6
        _ = 64 := by norm_num
    have hpos : 0 < y ^ (1 / 6 - 2 * ι + ρ) := by positivity
    calc y ^ (1 / 6 - 2 * ι + ρ) / Real.log y ^ (κ + 1) ≤ y ^ (1 / 6 - 2 * ι + ρ) / (40 * Real.log y ^ κ) / 64 / 2 := by
          rw [div_div, div_div, div_le_div_iff₀ (by positivity) (by positivity), pow_succ]
          apply mul_le_mul_of_nonneg_left _ hpos.le
          calc 40 * Real.log y ^ κ * (64 * 2) = Real.log y ^ κ * 5120 := by ring
            _ ≤ Real.log y ^ κ * Real.log y := mul_le_mul_of_nonneg_left hL5120 (by positivity)
      _ ≤ (Q.card : ℝ) / 64 / 2 := by
          apply div_le_div_of_nonneg_right _ (by norm_num)
          exact div_le_div_of_nonneg_right oQlow.le (by norm_num)
      _ ≤ (Q.card : ℝ) / 2 ^ ℓ / 2 := by
          apply div_le_div_of_nonneg_right _ (by norm_num)
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) h64
  refine ⟨ℓ, Q₁, Q₂, hℓ2, hℓ6, fun q hq => ?_, le_trans hlowQ hQ₁.le, le_trans hlowQ hQ₂.le, ?_, ?_, ?_,
    hdisj, ?_, hR8 Q₁ (h1.trans hQsub), hR8 Q₂ (h2.trans hQsub), fun S hS hSR χ hχ β =>
      le_trans hV (V12 S hS hSR χ hχ β), fun S hS hSR χ hχ β => le_trans hV (V21 S hS hSR χ hχ β)⟩
  · obtain ⟨hqp, hqy4, hqy, hqc, hodd, hsq, hℓq, hpf⟩ := hQ₀' q (hQQ q (hU q hq))
    have hjac := ((PW.Two.lemma32gen t ht htE c hc4 K hKpos hcong hct ι hι).2 q hqp hqc)
    refine ⟨hqp, le_trans ?_ hqy4, hqy, hqc, hjac.1, hjac.2, hodd, hsq, hℓq, hpf⟩
    apply div_le_div_of_nonneg_left (by linarith) (by positivity)
    have h1 : (1 : ℝ) ≤ 2 ^ ℓ := one_le_pow₀ (by norm_num)
    have h2 : Real.log y ^ 4 ≤ Real.log y ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
    calc Real.log y ^ 4 = 1 * Real.log y ^ 4 := (one_mul _).symm
      _ ≤ 2 ^ ℓ * Real.log y ^ 10 := mul_le_mul h1 h2 (by positivity) (by positivity)
  · have hcu : (Q₁.card : ℝ) + Q₂.card ≤ Q.card := by
      have := Finset.card_union_of_disjoint hdisj
      have h3 := Finset.card_le_card (Finset.union_subset h1 h2)
      rw [this] at h3
      exact_mod_cast h3
    have h1' : 1 ≤ y ^ (1 / 6 - 2 * ι + ρ) / (2 * Real.log y ^ κ) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    calc (Q₁.card : ℝ) + Q₂.card ≤ Q.card := hcu
      _ ≤ y ^ (1 / 6 - 2 * ι + ρ) / (2 * Real.log y ^ κ) + 1 := oQup.le
      _ ≤ y ^ (1 / 6 - 2 * ι + ρ) / (2 * Real.log y ^ κ) + y ^ (1 / 6 - 2 * ι + ρ) / (2 * Real.log y ^ κ) := by
          linarith
      _ = y ^ (1 / 6 - 2 * ι + ρ) / Real.log y ^ κ := by field_simp; ring
  · refine le_trans ?_ oP4
    exact_mod_cast Finset.card_le_card (Finset.biUnion_subset_biUnion_of_subset_left _
      (Finset.union_subset h1 h2))
  · intro p hp
    have hsub : (Q₁ ∪ Q₂).filter (fun q => p ∣ (q - 1) / 2) ⊆
        Q.filter (fun q => p ∈ ((q - 1) / 2).primeFactors) := by
      intro q hq
      obtain ⟨hq1, hq2⟩ := Finset.mem_filter.1 hq
      have hq3 := hU q hq1
      have hm0 : (q - 1) / 2 ≠ 0 := by
        obtain ⟨j, hj⟩ := (hQ₀' q (hQQ q hq3)).2.2.2.2.1
        omega
      exact Finset.mem_filter.2 ⟨hq3, Nat.mem_primeFactors.2 ⟨hp, hq2, hm0⟩⟩
    have := Finset.card_le_card hsub
    calc (((Q₁ ∪ Q₂).filter fun q => p ∣ (q - 1) / 2).card : ℝ) ≤ (⌊y ^ ρ⌋₊ : ℕ) := by
          exact_mod_cast le_trans this (oP6 p)
      _ ≤ y ^ ρ := Nat.floor_le (by linarith)
  · intro q₁ hq₁ q₂ hq₂
    have hm1 : (q₁ - 1) / 2 ≠ 0 := by
      obtain ⟨j, hj⟩ := (hQ₀' q₁ (hQQ q₁ (h1 hq₁))).2.2.2.2.1
      omega
    have hm2 : (q₂ - 1) / 2 ≠ 0 := by
      obtain ⟨j, hj⟩ := (hQ₀' q₂ (hQQ q₂ (h2 hq₂))).2.2.2.2.1
      omega
    exact (Nat.disjoint_primeFactors hm1 hm2).1 (hAdisj q₁ hq₁ q₂ hq₂)




/-!
# The moduli `𝒬₁, 𝒬₂` of Larsen's construction (Fact P3, Fact P8, Proposition 7.6, Lemma 7.7)

Proposition 7.6 with `Z(y) = ⌊t x⌋`, `G(y) = log^B x` (`w = ⌊y^{θ+ιρ}⌋`, `t = y^w`, `x = t^{1/(δ-4ι)}`), whose hypotheses
follow from Lemma 6's growth `s(X) > log^A X`; then Lemma 7.7 (Larsen's Lemma 10) with `σ = θ - 2ι` and Larsen's
Lemma 11 (`p246r_lemma_11`), for both orders of `𝒬₁, 𝒬₂`.
-/

namespace LarsenShiftedCarmichael

open Finset Filter

private theorem ev_pow_le' (n : ℕ) (s c : ℝ) (hs : 0 < s) (hc : 0 < c) :
    ∀ᶠ y : ℝ in atTop, Real.log y ^ n ≤ c * y ^ s := by
  have h := (isLittleO_log_rpow_rpow_atTop (n : ℝ) hs).bound hc
  filter_upwards [h, eventually_ge_atTop 1] with y hy hy1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hy1) _),
    abs_of_nonneg (Real.rpow_nonneg (by linarith) _), Real.rpow_natCast] at hy
  exact hy

end LarsenShiftedCarmichael

open LarsenShiftedCarmichael Finset Filter

set_option maxHeartbeats 1600000 in
theorem _root_.PW.Two.moduli (t : ℤ) (ht : Odd t) (htE : ¬ InE t) (c : ℤ) (hc4 : c % 4 = 3)
    (K : ℕ) (hKpos : 0 < K) (hcong : PW.Two.CongOK K c)
    (hct : ∀ q : ℕ, q.Prime → (q : ℤ) ≡ c [ZMOD (4 * K : ℕ)] → jacobiSym t q = 1)
    (ι : ℝ) (hι : 0 < ι) (hι' : ι ≤ 1 / 100) (ρ : ℝ) (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 18 - 3 * ι)
    (κ : ℕ) (hκ : 20 ≤ κ) (δ : ℝ) (hδ : 4 * ι < δ) (hδ' : δ ≤ 1) (B : ℕ) (s : ℕ → ℕ)
    (hs : ∀ A : ℝ, ∀ᶠ x : ℕ in Filter.atTop, Real.log x ^ A < (s x : ℝ)) :
    ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → ∃ (ℓ : ℕ) (Q₁ Q₂ : Finset ℕ), 2 ≤ ℓ ∧ ℓ ≤ 6 ∧
      (∀ q ∈ Q₁ ∪ Q₂, q.Prime ∧ y / (2 ^ ℓ * Real.log y ^ 10) ≤ (q : ℝ) ∧ (q : ℝ) ≤ y ∧
        (q : ℤ) ≡ c [ZMOD (4 * K : ℕ)] ∧ jacobiSym t q = 1 ∧ Odd (orderOf (t : ZMod q)) ∧
        Odd ((q - 1) / 2) ∧ Squarefree ((q - 1) / 2) ∧ ((q - 1) / 2).primeFactors.card = ℓ ∧
        ∀ p ∈ ((q - 1) / 2).primeFactors, y ^ ((1 : ℝ) / 6 - ι) ≤ (p : ℝ)) ∧
      y ^ (1 / 6 - 2 * ι + ρ) / Real.log y ^ (κ + 1) ≤ (Q₁.card : ℝ) ∧
      y ^ (1 / 6 - 2 * ι + ρ) / Real.log y ^ (κ + 1) ≤ (Q₂.card : ℝ) ∧
      (Q₁.card : ℝ) + Q₂.card ≤ y ^ (1 / 6 - 2 * ι + ρ) / Real.log y ^ κ ∧
      2 * ⌊y ^ (1 / 6 - 2 * ι + ι * ρ)⌋₊ < Q₁.card ∧ 2 * ⌊y ^ (1 / 6 - 2 * ι + ι * ρ)⌋₊ < Q₂.card ∧
      (((Q₁ ∪ Q₂).biUnion fun q => ((q - 1) / 2).primeFactors).card : ℝ) ≤ 30 * y ^ (1 / 6 - 2 * ι) ∧
      (∀ p : ℕ, p.Prime → (((Q₁ ∪ Q₂).filter fun q => p ∣ (q - 1) / 2).card : ℝ) ≤ y ^ ρ) ∧
      Disjoint Q₁ Q₂ ∧ (∀ q₁ ∈ Q₁, ∀ q₂ ∈ Q₂, Nat.Coprime ((q₁ - 1) / 2) ((q₂ - 1) / 2)) ∧
      (∀ (w : ℕ) (T X : ℝ), w = ⌊y ^ (1 / 6 - 2 * ι + ι * ρ)⌋₊ → T = y ^ w → X = T ^ (1 / (δ - 4 * ι)) →
        (Nat.gcd (s ⌊T * X⌋₊) (∏ q ∈ Q₁, q) : ℝ) < (s ⌊T * X⌋₊ : ℝ) / Real.log X ^ B ∧
        (Nat.gcd (s ⌊T * X⌋₊) (∏ q ∈ Q₂, q) : ℝ) < (s ⌊T * X⌋₊ : ℝ) / Real.log X ^ B) ∧
      (∀ S ⊆ Q₁, (S.card : ℝ) ≤ y ^ ρ → ∀ χ : DirichletCharacter ℂ (∏ q ∈ S, q), χ ≠ 1 → ∀ β : ℝ,
        y ^ (1 / 6 - 4 * ι) ≤ ∑ q ∈ Q₂, distNearestInt (Complex.arg (χ (q : ZMod (∏ q ∈ S, q))) /
          (2 * Real.pi) - β) ^ 2) ∧
      (∀ S ⊆ Q₂, (S.card : ℝ) ≤ y ^ ρ → ∀ χ : DirichletCharacter ℂ (∏ q ∈ S, q), χ ≠ 1 → ∀ β : ℝ,
        y ^ (1 / 6 - 4 * ι) ≤ ∑ q ∈ Q₁, distNearestInt (Complex.arg (χ (q : ZMod (∏ q ∈ S, q))) /
          (2 * Real.pi) - β) ^ 2) ∧
      (∀ p : ℕ, p.Prime → p ≠ 2 → 1 < ∏ q ∈ Q₂.filter (fun q => q ≡ 1 [MOD p]), q →
        ∀ a : ℕ, Nat.Coprime a (∏ q ∈ Q₂.filter (fun q => q ≡ 1 [MOD p]), q) →
          |(((Nat.divisors (∏ q ∈ Q₁, q)).filter fun d =>
                d.primeFactors.card = ⌊y ^ (1 / 6 - 2 * ι + ι * ρ)⌋₊ ∧
                d ≡ a [MOD ∏ q ∈ Q₂.filter (fun q => q ≡ 1 [MOD p]), q]).card : ℝ) -
              (((Nat.divisors (∏ q ∈ Q₁, q)).filter fun d =>
                d.primeFactors.card = ⌊y ^ (1 / 6 - 2 * ι + ι * ρ)⌋₊).card : ℝ) /
                (Nat.totient (∏ q ∈ Q₂.filter (fun q => q ≡ 1 [MOD p]), q) : ℝ)| ≤
            (((Nat.divisors (∏ q ∈ Q₁, q)).filter fun d =>
                d.primeFactors.card = ⌊y ^ (1 / 6 - 2 * ι + ι * ρ)⌋₊).card : ℝ) /
                (Nat.totient (∏ q ∈ Q₂.filter (fun q => q ≡ 1 [MOD p]), q) : ℝ) / y) ∧
      (∀ p : ℕ, p.Prime → p ≠ 2 → 1 < ∏ q ∈ Q₁.filter (fun q => q ≡ 1 [MOD p]), q →
        ∀ a : ℕ, Nat.Coprime a (∏ q ∈ Q₁.filter (fun q => q ≡ 1 [MOD p]), q) →
          |(((Nat.divisors (∏ q ∈ Q₂, q)).filter fun d =>
                d.primeFactors.card = ⌊y ^ (1 / 6 - 2 * ι + ι * ρ)⌋₊ ∧
                d ≡ a [MOD ∏ q ∈ Q₁.filter (fun q => q ≡ 1 [MOD p]), q]).card : ℝ) -
              (((Nat.divisors (∏ q ∈ Q₂, q)).filter fun d =>
                d.primeFactors.card = ⌊y ^ (1 / 6 - 2 * ι + ι * ρ)⌋₊).card : ℝ) /
                (Nat.totient (∏ q ∈ Q₁.filter (fun q => q ≡ 1 [MOD p]), q) : ℝ)| ≤
            (((Nat.divisors (∏ q ∈ Q₂, q)).filter fun d =>
                d.primeFactors.card = ⌊y ^ (1 / 6 - 2 * ι + ι * ρ)⌋₊).card : ℝ) /
                (Nat.totient (∏ q ∈ Q₁.filter (fun q => q ≡ 1 [MOD p]), q) : ℝ) / y) ∧
      (∀ p : ℕ, (1 - 1 / y ^ ((1 : ℝ) / 2)) * ((∏ q ∈ Q₁.filter (fun q => q ≡ 1 [MOD p]), q : ℕ) : ℝ) ≤
        ((∏ q ∈ Q₁.filter (fun q => q ≡ 1 [MOD p]), q).totient : ℝ)) ∧
      (∀ p : ℕ, (1 - 1 / y ^ ((1 : ℝ) / 2)) * ((∏ q ∈ Q₂.filter (fun q => q ≡ 1 [MOD p]), q : ℕ) : ℝ) ≤
        ((∏ q ∈ Q₂.filter (fun q => q ≡ 1 [MOD p]), q).totient : ℝ)) := by
  classical
  set θ : ℝ := 1 / 6 - 2 * ι with hθ
  have hθ0 : 0 < θ := by rw [hθ]; linarith
  have hδ0 : 0 < δ - 4 * ι := by linarith
  have hδ1 : δ - 4 * ι ≤ 1 := by linarith
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hs (B : ℝ))
  -- the parameters of Property 8 as functions of y
  set W : ℝ → ℕ := fun y => ⌊y ^ (1 / 6 - 2 * ι + ι * ρ)⌋₊ with hW
  set Xf : ℝ → ℝ := fun y => (y ^ W y) ^ (1 / (δ - 4 * ι)) with hXf
  set Z : ℝ → ℕ := fun y => ⌊y ^ W y * Xf y⌋₊ with hZ
  set G : ℝ → ℝ := fun y => Real.log (Xf y) ^ B with hGdef
  have hexpo : 0 < 1 / 2 - (1 / 6 - 2 * ι + ι * ρ) := by nlinarith
  have hcB : 0 < (δ - 4 * ι) / (2 * B + 1) := by positivity
  have hG : ∀ᶠ y in Filter.atTop, 1 ≤ G y ∧ G y < s (Z y) ∧ Real.logb 2 (G y) ≤ y ^ ((1 : ℝ) / 2) := by
    filter_upwards [eventually_ge_atTop (max (max 2 (N₀ : ℝ)) (Real.exp 1)),
      ev_pow_le' 1 (1 / 2 - (1 / 6 - 2 * ι + ι * ρ)) ((δ - 4 * ι) / (2 * B + 1)) hexpo hcB] with y hy hyL
    have hy2 : 2 ≤ y := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hy)
    have hyN : (N₀ : ℝ) ≤ y := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hy)
    have hye : Real.exp 1 ≤ y := le_trans (le_max_right _ _) hy
    have hy0 : 0 < y := by linarith
    have hy1 : 1 ≤ y := by linarith
    have hL1 : 1 ≤ Real.log y := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hye
    have hrw : 1 ≤ y ^ (1 / 6 - 2 * ι + ι * ρ) := Real.one_le_rpow hy1 (by nlinarith)
    have hW1 : 1 ≤ W y := Nat.one_le_iff_ne_zero.2 (by have := Nat.floor_pos.2 hrw; simp only [hW]; omega)
    have hWle : (W y : ℝ) ≤ y ^ (1 / 6 - 2 * ι + ι * ρ) := Nat.floor_le (by positivity)
    have hT1 : y ≤ y ^ W y := by
      calc y = y ^ 1 := (pow_one y).symm
        _ ≤ y ^ W y := pow_le_pow_right₀ hy1 hW1
    have hTpos : 0 < y ^ W y := by positivity
    have hlogX : Real.log (Xf y) = W y * Real.log y / (δ - 4 * ι) := by
      simp only [hXf]
      rw [Real.log_rpow hTpos, Real.log_pow]; ring
    have hlogXge : Real.log y ≤ Real.log (Xf y) := by
      rw [hlogX, le_div_iff₀ hδ0]
      have hW1' : (1 : ℝ) ≤ W y := by exact_mod_cast hW1
      calc Real.log y * (δ - 4 * ι) ≤ Real.log y * 1 := mul_le_mul_of_nonneg_left hδ1 (by linarith)
        _ = 1 * Real.log y := by ring
        _ ≤ W y * Real.log y := mul_le_mul_of_nonneg_right hW1' (by linarith)
    have hXpos : 0 < Xf y := by simp only [hXf]; positivity
    have hXy : y ≤ Xf y := (Real.log_le_log_iff hy0 hXpos).1 hlogXge
    have hZX : Xf y ≤ (Z y : ℝ) := by
      have h1 := Nat.lt_floor_add_one (y ^ W y * Xf y)
      have h2 : 2 * Xf y ≤ y ^ W y * Xf y := mul_le_mul_of_nonneg_right (by linarith) hXpos.le
      simp only [hZ]
      linarith
    have hZN : N₀ ≤ Z y := by
      have : (N₀ : ℝ) ≤ Z y := by linarith
      exact_mod_cast this
    have hlogX1 : 1 ≤ Real.log (Xf y) := le_trans hL1 hlogXge
    have hlogZ : Real.log (Xf y) ≤ Real.log (Z y) := Real.log_le_log hXpos hZX
    refine ⟨one_le_pow₀ hlogX1, ?_, ?_⟩
    · have h1 := hN₀ (Z y) hZN
      rw [Real.rpow_natCast] at h1
      calc G y = Real.log (Xf y) ^ B := rfl
        _ ≤ Real.log (Z y) ^ B := pow_le_pow_left₀ (by linarith) hlogZ B
        _ < s (Z y) := h1
    · have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
      have hlogG : Real.log (G y) ≤ B * Real.log (Xf y) := by
        simp only [hGdef]
        rw [Real.log_pow]
        have := Real.log_le_sub_one_of_pos (by linarith : 0 < Real.log (Xf y))
        exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg B)
      have hlogG0 : 0 ≤ Real.log (G y) := Real.log_nonneg (one_le_pow₀ hlogX1)
      have hL' : Real.log y ≤ (δ - 4 * ι) / (2 * B + 1) * y ^ (1 / 2 - (1 / 6 - 2 * ι + ι * ρ)) := by
        simpa using hyL
      have e : y ^ (1 / 6 - 2 * ι + ι * ρ) * y ^ (1 / 2 - (1 / 6 - 2 * ι + ι * ρ)) = y ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_add hy0]; ring_nf
      have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
      calc Real.logb 2 (G y) = Real.log (G y) / Real.log 2 := rfl
        _ ≤ Real.log (G y) / (1 / 2) := div_le_div_of_nonneg_left hlogG0 (by norm_num) hlog2
        _ = 2 * Real.log (G y) := by ring
        _ ≤ 2 * (B * Real.log (Xf y)) := by linarith
        _ = 2 * B * (W y * Real.log y / (δ - 4 * ι)) := by rw [hlogX]; ring
        _ ≤ 2 * B * (y ^ (1 / 6 - 2 * ι + ι * ρ) * ((δ - 4 * ι) / (2 * B + 1) *
              y ^ (1 / 2 - (1 / 6 - 2 * ι + ι * ρ))) / (δ - 4 * ι)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply div_le_div_of_nonneg_right _ hδ0.le
            exact mul_le_mul hWle hL' (by linarith) (by positivity)
        _ = 2 * B / (2 * B + 1) * (y ^ (1 / 6 - 2 * ι + ι * ρ) * y ^ (1 / 2 - (1 / 6 - 2 * ι + ι * ρ))) := by
            have hne : δ - 4 * ι ≠ 0 := hδ0.ne'
            have hne2 : (2 * (B : ℝ) + 1) ≠ 0 := by positivity
            field_simp
            exact mul_div_cancel_right₀ _ (show δ - ι * 4 ≠ 0 by linarith)
        _ = 2 * B / (2 * B + 1) * y ^ ((1 : ℝ) / 2) := by rw [e]
        _ ≤ 1 * y ^ ((1 : ℝ) / 2) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            rw [div_le_one (by positivity)]; linarith
        _ = y ^ ((1 : ℝ) / 2) := one_mul _
  obtain ⟨y₁, hy₁⟩ := PW.Two.prop76 t ht htE c hc4 K hKpos hcong hct ι hι hι' ρ hρ hρ' κ hκ s Z G hG
  obtain ⟨y₂, hy₂⟩ := p246r_lemma_7_7 ρ (1 / 6 - 4 * ι) hρ (by linarith)
  have hρι : 0 < ρ - ι * ρ := by nlinarith
  have eE2 := ev_pow_le' (κ + 1) (ρ - ι * ρ) (1 / 4) hρι (by norm_num)
  have eW2 := (tendsto_rpow_atTop (show 0 < 1 / 6 - 2 * ι + ι * ρ by nlinarith)).eventually_ge_atTop 2
  obtain ⟨y₃, hy₃⟩ := eventually_atTop.1 (((eE2.and eW2).and (eventually_ge_atTop (Real.exp 2))).and
    (eventually_ge_atTop (max y₁ y₂)))
  refine ⟨y₃, fun y hy => ?_⟩
  obtain ⟨⟨⟨hE2, hW2⟩, hye2⟩, hymax⟩ := hy₃ y hy
  have hy0 : 0 < y := lt_of_lt_of_le (Real.exp_pos 2) hye2
  have hL2 : 2 ≤ Real.log y := by rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) hye2
  have hy1 : 1 ≤ y := by
    have : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
    linarith
  obtain ⟨ℓ, Q₁, Q₂, hℓ2, hℓ6, hQ, hs1, hs2, hs12, hP4, hP6, hdisj, hcop, hP8a, hP8b, V12, V21⟩ :=
    hy₁ y (le_trans (le_max_left _ _) hymax)
  have hL0 : 0 < Real.log y := by linarith
  -- the w-conditions
  have hWge : y ^ (1 / 6 - 2 * ι + ι * ρ) / 2 ≤ (W y : ℝ) := by
    have := Nat.lt_floor_add_one (y ^ (1 / 6 - 2 * ι + ι * ρ))
    simp only [hW]; linarith
  have hWle : (W y : ℝ) ≤ y ^ (1 / 6 - 2 * ι + ι * ρ) := Nat.floor_le (by positivity)
  have hW1 : 1 ≤ W y := by
    have : (1 : ℝ) ≤ W y := by linarith
    exact_mod_cast this
  have hθρ : y ^ (1 / 6 - 2 * ι + ρ) = y ^ (1 / 6 - 2 * ι + ι * ρ) * y ^ (ρ - ι * ρ) := by
    rw [← Real.rpow_add hy0]; ring_nf
  have h2W : ∀ Q : Finset ℕ, y ^ (1 / 6 - 2 * ι + ρ) / Real.log y ^ (κ + 1) ≤ (Q.card : ℝ) →
      2 * W y < Q.card := by
    intro Q hQc
    have h1 : 2 * y ^ (1 / 6 - 2 * ι + ι * ρ) < y ^ (1 / 6 - 2 * ι + ρ) / Real.log y ^ (κ + 1) := by
      rw [lt_div_iff₀ (by positivity), hθρ]
      have hpos : 0 < y ^ (1 / 6 - 2 * ι + ι * ρ) := by positivity
      have hρpos : 0 < y ^ (ρ - ι * ρ) := by positivity
      calc 2 * y ^ (1 / 6 - 2 * ι + ι * ρ) * Real.log y ^ (κ + 1) ≤
            2 * y ^ (1 / 6 - 2 * ι + ι * ρ) * (1 / 4 * y ^ (ρ - ι * ρ)) :=
            mul_le_mul_of_nonneg_left hE2 (by positivity)
        _ = 1 / 2 * (y ^ (1 / 6 - 2 * ι + ι * ρ) * y ^ (ρ - ι * ρ)) := by ring
        _ < y ^ (1 / 6 - 2 * ι + ι * ρ) * y ^ (ρ - ι * ρ) := by
            have := mul_pos hpos hρpos; linarith
    have : (2 * W y : ℝ) < Q.card := by linarith
    exact_mod_cast this
  have hQW : (Q₁.card : ℝ) + Q₂.card ≤ y ^ ρ * W y := by
    refine le_trans hs12 ?_
    have hLk : (2 : ℝ) ≤ Real.log y ^ κ := by
      calc (2 : ℝ) ≤ Real.log y := hL2
        _ = Real.log y ^ 1 := (pow_one _).symm
        _ ≤ Real.log y ^ κ := pow_le_pow_right₀ (by linarith) (by omega)
    have hyιρ : 1 ≤ y ^ (ι * ρ) := Real.one_le_rpow hy1 (by positivity)
    have e : y ^ ρ * y ^ (1 / 6 - 2 * ι + ι * ρ) = y ^ (1 / 6 - 2 * ι + ρ) * y ^ (ι * ρ) := by
      rw [← Real.rpow_add hy0, ← Real.rpow_add hy0]; ring_nf
    rw [div_le_iff₀ (by positivity)]
    calc y ^ (1 / 6 - 2 * ι + ρ) = y ^ (1 / 6 - 2 * ι + ρ) * 1 := (mul_one _).symm
      _ ≤ y ^ (1 / 6 - 2 * ι + ρ) * (y ^ (ι * ρ) * (Real.log y ^ κ / 2)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have : 1 ≤ Real.log y ^ κ / 2 := by linarith
          calc (1 : ℝ) = 1 * 1 := by ring
            _ ≤ y ^ (ι * ρ) * (Real.log y ^ κ / 2) := mul_le_mul hyιρ this (by norm_num) (by positivity)
      _ = (y ^ ρ * (y ^ (1 / 6 - 2 * ι + ι * ρ) / 2)) * Real.log y ^ κ := by
          rw [show y ^ ρ * (y ^ (1 / 6 - 2 * ι + ι * ρ) / 2) * Real.log y ^ κ =
            (y ^ ρ * y ^ (1 / 6 - 2 * ι + ι * ρ)) * (Real.log y ^ κ / 2) by ring, e]; ring
      _ ≤ y ^ ρ * W y * Real.log y ^ κ := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left hWge (by positivity)
  have hcard_le_y : ∀ Q : Finset ℕ, Q ⊆ Q₁ ∪ Q₂ → (Q.card : ℝ) ≤ y := by
    intro Q hQs
    have hsub : Q ⊆ Finset.Icc 1 ⌊y⌋₊ := fun q hq => Finset.mem_Icc.2
      ⟨(hQ q (hQs hq)).1.one_lt.le, Nat.le_floor (hQ q (hQs hq)).2.2.1⟩
    have := Finset.card_le_card hsub
    rw [Nat.card_Icc] at this
    calc (Q.card : ℝ) ≤ ((⌊y⌋₊ + 1 - 1 : ℕ) : ℝ) := by exact_mod_cast this
      _ = (⌊y⌋₊ : ℝ) := by simp
      _ ≤ y := Nat.floor_le (by linarith)
  -- Property 6 for odd primes in the form "q ≡ 1 (mod p)"
  have hcnt : ∀ Qb : Finset ℕ, Qb ⊆ Q₁ ∪ Q₂ → ∀ p : ℕ, p.Prime → p ≠ 2 →
      ((Qb.filter fun q => q ≡ 1 [MOD p]).card : ℝ) ≤ y ^ ρ := by
    intro Qb hQb p hp hp2
    refine le_trans ?_ (hP6 p hp)
    have hsub : Qb.filter (fun q => q ≡ 1 [MOD p]) ⊆ (Q₁ ∪ Q₂).filter fun q => p ∣ (q - 1) / 2 := by
      intro q hq
      obtain ⟨hq1, hq2⟩ := Finset.mem_filter.1 hq
      refine Finset.mem_filter.2 ⟨hQb hq1, ?_⟩
      have hqp := (hQ q (hQb hq1)).1
      have hq1' : 1 ≤ q := hqp.one_lt.le
      have hdvd : p ∣ q - 1 := (Nat.modEq_iff_dvd' hq1').1 hq2.symm
      have hoddm := (hQ q (hQb hq1)).2.2.2.2.2.2.1
      have e : q - 1 = 2 * ((q - 1) / 2) := by
        have hq2' : q ≠ 2 := by rintro rfl; simp at hoddm
        obtain ⟨j, hj⟩ := hqp.odd_of_ne_two hq2'
        omega
      rw [e] at hdvd
      exact Nat.Coprime.dvd_of_dvd_mul_left ((Nat.coprime_primes hp Nat.prime_two).2 hp2) hdvd
    exact_mod_cast Finset.card_le_card hsub
  -- Lemma 11
  have hL11 : ∀ Qa : Finset ℕ, Qa ⊆ Q₁ ∪ Q₂ → ∀ p : ℕ,
      (1 - 1 / y ^ ((1 : ℝ) / 2)) * ((∏ q ∈ Qa.filter (fun q => q ≡ 1 [MOD p]), q : ℕ) : ℝ) ≤
        ((∏ q ∈ Qa.filter (fun q => q ≡ 1 [MOD p]), q).totient : ℝ) := by
    intro Qa hQa p
    have hSsub : Qa.filter (fun q => q ≡ 1 [MOD p]) ⊆ Q₁ ∪ Q₂ := (Finset.filter_subset _ _).trans hQa
    have hm : 0 < y / (2 ^ ℓ * Real.log y ^ 10) := by positivity
    have h11 := p246r_lemma_11 (Qa.filter (fun q => q ≡ 1 [MOD p])) (fun q hq => (hQ q (hSsub hq)).1) _ hm
      (fun q hq => (hQ q (hSsub hq)).2.1)
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)) h11
    have hScard : ((Qa.filter (fun q => q ≡ 1 [MOD p])).card : ℝ) ≤
        y ^ (1 / 6 - 2 * ι + ρ) / Real.log y ^ κ := by
      refine le_trans ?_ hs12
      have := Finset.card_le_card hSsub
      rw [Finset.card_union_of_disjoint hdisj] at this
      exact_mod_cast this
    have h64 : (2 : ℝ) ^ ℓ ≤ 64 := by
      calc (2 : ℝ) ^ ℓ ≤ 2 ^ 6 := pow_le_pow_right₀ (by norm_num) hℓ6
        _ = 64 := by norm_num
    have hL10 : 64 * Real.log y ^ 10 ≤ Real.log y ^ κ := by
      have h1 : (64 : ℝ) ≤ Real.log y ^ 10 := by
        calc (64 : ℝ) ≤ 2 ^ 10 := by norm_num
          _ ≤ Real.log y ^ 10 := pow_le_pow_left₀ (by norm_num) hL2 10
      calc 64 * Real.log y ^ 10 ≤ Real.log y ^ 10 * Real.log y ^ 10 :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = Real.log y ^ 20 := by ring
        _ ≤ Real.log y ^ κ := pow_le_pow_right₀ (by linarith) hκ
    have hyexp : y ^ (1 / 6 - 2 * ι + ρ) * y ^ ((1 : ℝ) / 2) ≤ y := by
      rw [← Real.rpow_add hy0]
      calc y ^ (1 / 6 - 2 * ι + ρ + 1 / 2) ≤ y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hy1 (by linarith)
        _ = y := Real.rpow_one y
    have hs0 : 0 < y ^ ((1 : ℝ) / 2) := by positivity
    have key : ((Qa.filter (fun q => q ≡ 1 [MOD p])).card : ℝ) / (y / (2 ^ ℓ * Real.log y ^ 10)) ≤
        1 / y ^ ((1 : ℝ) / 2) := by
      rw [div_div_eq_mul_div, div_le_div_iff₀ hy0 hs0, one_mul]
      calc ((Qa.filter (fun q => q ≡ 1 [MOD p])).card : ℝ) * (2 ^ ℓ * Real.log y ^ 10) * y ^ ((1 : ℝ) / 2)
          ≤ (y ^ (1 / 6 - 2 * ι + ρ) / Real.log y ^ κ) * (64 * Real.log y ^ 10) * y ^ ((1 : ℝ) / 2) := by
            apply mul_le_mul_of_nonneg_right _ hs0.le
            exact mul_le_mul hScard (mul_le_mul_of_nonneg_right h64 (by positivity)) (by positivity)
              (by positivity)
        _ = (y ^ (1 / 6 - 2 * ι + ρ) * y ^ ((1 : ℝ) / 2)) * (64 * Real.log y ^ 10 / Real.log y ^ κ) := by ring
        _ ≤ y * 1 := by
            apply mul_le_mul hyexp _ (by positivity) hy0.le
            rw [div_le_one (by positivity)]; exact hL10
        _ = y := mul_one y
    linarith
  have hQ21 : ∀ q ∈ Q₂ ∪ Q₁, q.Prime ∧ (q : ℝ) ≤ y := fun q hq => by
    have : q ∈ Q₁ ∪ Q₂ := by rw [Finset.union_comm]; exact hq
    exact ⟨(hQ q this).1, (hQ q this).2.2.1⟩
  have hQ1W : (Q₁.card : ℝ) ≤ y ^ ρ * W y := by
    have := Nat.cast_nonneg (α := ℝ) Q₂.card; linarith
  have hQ2W : (Q₂.card : ℝ) ≤ y ^ ρ * W y := by
    have := Nat.cast_nonneg (α := ℝ) Q₁.card; linarith
  refine ⟨ℓ, Q₁, Q₂, hℓ2, hℓ6, hQ, hs1, hs2, hs12, h2W Q₁ hs1, h2W Q₂ hs2, hP4, hP6, hdisj, hcop,
    fun w T X hw hT hX => ?_, V12, V21, ?_, ?_, hL11 Q₁ Finset.subset_union_left,
    hL11 Q₂ Finset.subset_union_right⟩
  · subst hw hT hX
    exact ⟨hP8a, hP8b⟩
  · intro p hp hp2 hLp a ha
    exact hy₂ y (le_trans (le_max_right _ _) hymax) (W y) Q₁ Q₂
      (fun q hq => ⟨(hQ q hq).1, (hQ q hq).2.2.1⟩) hdisj hW1 (h2W Q₁ hs1).le
      (hcard_le_y Q₁ Finset.subset_union_left) hQ1W V21 p
      (hcnt Q₂ Finset.subset_union_right p hp hp2) hLp a ha
  · intro p hp hp2 hLp a ha
    exact hy₂ y (le_trans (le_max_right _ _) hymax) (W y) Q₂ Q₁ hQ21
      hdisj.symm hW1 (h2W Q₂ hs2).le (hcard_le_y Q₂ Finset.subset_union_right) hQ2W V12 p
      (hcnt Q₁ Finset.subset_union_left p hp hp2) hLp a ha
