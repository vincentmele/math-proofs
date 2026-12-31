/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246f_config`, Prove2Me theorem f9dcd105-953b-51b5-9c74-5b4b173d8c08
  https://prove2.me/theorems/f9dcd105-953b-51b5-9c74-5b4b173d8c08
Submission bbeaa2ee-a4b9-4ec8-af67-3c4704085798 by vincentmele,
  submitted 2026-12-30 05:39 UTC, accepted 2026-12-30 11:02 UTC.
Statement by vincentmele, published 2026-12-30 04:44 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 11:02 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246f_config`;
  5 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3
import Theorems.Thm_LarsenShiftedCarmichael_p246f_stage2
import Theorems.Thm_LarsenShiftedCarmichael_p246r_moduli
import Theorems.Thm_LarsenShiftedCarmichael_p246u_cofactors
import Theorems.Thm_LarsenShiftedCarmichael_lemma_3_1_targets
import Theorems.Thm_LarsenShiftedCarmichael_larsen_lemma_6
import Theorems.Thm_LarsenShiftedCarmichael_p246v_prop_6_1
import Theorems.Thm_LarsenShiftedCarmichael_p246f_lam
import Theorems.Thm_LarsenShiftedCarmichael_p246f_sizes_y

/-!
# The configuration at the scale `y` (glue)

Parameters `δ = 1/5 − ι`, `ρ = 1/18 − 3ι`, `κ = 20`, `B = 2·10`, `A = 10`, `ε = 1/2`, `C₄ = 31`, `n = 400`.

* `t₀ = b m` is odd and not in `E`; Lemma 3.1 (second conjunct) gives the residue `c₀ ≡ 3 (mod 4)` of the moduli.
* Lemma 6 gives `c₆` and `s` (growth and the Vaughan bound).
* The cofactors theorem (P-c) gives `cK > 0` and `T₀`; put `T = max T₀ 2`.
* Stage 2, the moduli (P-b), Proposition 6.1 and `p246f_sizes_y` give thresholds; `y₀` is their maximum.
* For `y ≥ y₀`, P-b gives `ℓ, Q₁, Q₂`. The hypotheses of the cofactors theorem for `(Q₁, Q₂)` and `(Q₂, Q₁)`
  come from P-b (primes `≥ y/(2^ℓ log^10 y) ≥ y/(2^6 log^10 y) ≥ √y`; Lemma 10 with the factor `1 + 1/y ≤ 2`),
  from `p246f_lam` (the two bounds on the primes of `φ(∏ Q₁ ∪ Q₂)`, using `(1/6 − 2ι)(1 + ι) ≤ 1/6 − ι`) and from
  Proposition 6.1 at `N = ∏ Q_i` (Property 8 of P-b gives its gcd condition).
* Stage 2 at `(Q₁, Q₂, K₁, K₂)` gives the conclusion.
-/

namespace P246fConfig

/-- A product of distinct primes is squarefree. -/
private theorem squarefree_prod_primes (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime) : Squarefree (∏ q ∈ Q, q) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hQ p hp) (hQ q hq)).mpr hpq)
  · intro q hq
    exact (hQ q hq).prime.squarefree

/-- Lemma 10 with relative error `1/y` gives the bound with factor `2`. -/
private theorem lemma10_two (A X φ : ℕ) (y : ℝ) (hy : 1 ≤ y)
    (h : |(A : ℝ) - (X : ℝ) / (φ : ℝ)| ≤ (X : ℝ) / (φ : ℝ) / y) : (A : ℝ) ≤ 2 * (X : ℝ) / φ := by
  have hB : 0 ≤ (X : ℝ) / (φ : ℝ) := by positivity
  have hBy : (X : ℝ) / (φ : ℝ) / y ≤ (X : ℝ) / (φ : ℝ) := div_le_self hB hy
  have h2 := (abs_le.mp h).2
  rw [mul_div_assoc]
  linarith

/-- The lower bound of the primes of P-b against the one of stage 2. -/
private theorem q_lower (y : ℝ) (ℓ q : ℕ) (hy : 16 ≤ y) (hℓ : ℓ ≤ 6)
    (hq : y / (2 ^ ℓ * Real.log y ^ 10) ≤ (q : ℝ)) : y / (2 ^ 6 * Real.log y ^ 10) ≤ (q : ℝ) := by
  have hlog : 0 < Real.log y := Real.log_pos (by linarith)
  have hpow : (2 : ℝ) ^ ℓ ≤ 2 ^ 6 := pow_le_pow_right₀ (by norm_num) hℓ
  refine le_trans (div_le_div_of_nonneg_left (by linarith) (by positivity) ?_) hq
  exact mul_le_mul_of_nonneg_right hpow (by positivity)

/-- `q ≡ c (mod 4K)` and `c ≡ 3 (mod 4)` give `q ≡ 3 (mod 4)`. -/
private theorem mod4 (q K : ℕ) (c : ℤ) (hc : c % 4 = 3) (h : (q : ℤ) ≡ c [ZMOD ((4 * K : ℕ) : ℤ)]) :
    q % 4 = 3 := by
  have h4 : (q : ℤ) ≡ c [ZMOD 4] := Int.ModEq.of_dvd ⟨K, by push_cast; ring⟩ h
  unfold Int.ModEq at h4
  omega

/-- The exponent of P-c's Property 5 is below the one of `p246f_lam`. -/
private theorem rpow_exp (y ι : ℝ) (hy : 1 ≤ y) (hι : 0 < ι) (r : ℕ) (hr : y ^ ((1 : ℝ) / 6 - ι) ≤ (r : ℝ)) :
    y ^ ((1 / 6 - 2 * ι) * (1 + ι)) ≤ (r : ℝ) :=
  le_trans (Real.rpow_le_rpow_of_exponent_le hy (by nlinarith)) hr

end P246fConfig

set_option maxHeartbeats 1600000 in
open Classical LarsenShiftedCarmichael in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246f_config (a b : ℤ) (m q₀ : ℕ) (a₀ : ℤ) (ℓ₀ : ℕ) (ha : a = 1 ∨ a = -1) (hb : Odd b)
    (hm : 0 < m) (hmo : Odd m) (hms : Squarefree m) (hbm : Int.gcd b m = 1) (hE : ¬ InE (b * m))
    (hq₀ : 0 < q₀) (hq₀e : Even q₀) (ha₀ : Int.gcd a₀ q₀ = 1) (ha₀' : Int.gcd (a₀ - a) q₀ = 2)
    (hℓ₀ : 0 < ℓ₀) (hpar : a = -1 → Even ℓ₀)
    (ι : ℝ) (hι : 0 < ι) (hι' : ι ≤ 1 / 1000) :
    ∃ T n : ℕ, 2 ≤ T ∧ n = 400 ∧ ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → ∀ (w : ℕ) (t x : ℝ),
      w = ⌊y ^ (1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι))⌋₊ → t = y ^ w → x = t ^ (1 / (1 / 5 - 5 * ι)) →
      ∃ (L₁ L₂ k₁ k₂ τ mo₁ mo₂ : ℕ) (C₁ C₂ A₁ A₂ : Finset ℕ),
        0 < L₁ ∧ 0 < L₂ ∧ Nat.Coprime L₁ L₂ ∧ ¬ 4 ∣ carLam (L₁ * L₂) ∧
        y ^ (1 / 6 - 2 * ι) / (7 * Real.log y ^ 20) ≤ Real.log (carLam (L₁ * L₂)) ∧
        Real.log (carLam (L₁ * L₂)) ≤ Real.log 2 + 30 * y ^ (1 / 6 - 2 * ι) * Real.log y ∧
        Real.log ((L₁ * L₂ : ℕ) : ℝ) ≤ y ^ (1 / 6 - 2 * ι + (1 / 18 - 3 * ι)) ∧
        0 < k₁ ∧ 0 < k₂ ∧ (k₁ : ℝ) ≤ x ∧ (k₂ : ℝ) ≤ x ∧
        Nat.Coprime k₁ (L₁ * L₂) ∧ Nat.Coprime k₂ (L₁ * L₂) ∧
        (∀ r ∈ (Nat.totient (L₁ * L₂)).primeFactors, r ≠ 2 →
          ¬ r ∣ Nat.totient k₁ * ℓ₀ ∧ ¬ r ∣ Nat.totient k₂ * ℓ₀) ∧
        2 ^ padicValNat 2 (Nat.totient k₁) ≤ 2 ^ ((T - 1) * ⌊1 / ι⌋₊) ∧ 2 ^ padicValNat 2 (Nat.totient k₂) ≤ 2 ^ ((T - 1) * ⌊1 / ι⌋₊) ∧
        ((b.natAbs + m + q₀ + 2 : ℕ) : ℝ) < x ∧ 16 ≤ y ∧ y ≤ x ∧
        Disjoint C₁ C₂ ∧
        (∀ p ∈ C₁, p.Prime ∧ x < p ∧ p ≤ ⌊y⌋₊ ^ w * ⌊x⌋₊ + 1 ∧ (p : ℤ) ≡ a₀ [ZMOD q₀] ∧
          (∃ d : ℕ, d ∣ L₁ ∧ (p : ℤ) = d * k₁ + a) ∧ Nat.Coprime p (L₁ * L₂) ∧ Nat.Coprime p k₂) ∧
        (∀ p ∈ C₂, p.Prime ∧ x < p ∧ p ≤ ⌊y⌋₊ ^ w * ⌊x⌋₊ + 1 ∧ (p : ℤ) ≡ a₀ [ZMOD q₀] ∧
          (∃ d : ℕ, d ∣ L₂ ∧ (p : ℤ) = d * k₂ + a) ∧ Nat.Coprime p (L₁ * L₂) ∧ Nat.Coprime p k₁) ∧
        ((y ^ (1 / 6 - 2 * ι + (1 / 18 - 3 * ι)) / Real.log y ^ 21) / w) ^ w ≤ (C₁.card : ℝ) * (Real.log x * Real.log (Real.log x)) ∧
        ((y ^ (1 / 6 - 2 * ι + (1 / 18 - 3 * ι)) / Real.log y ^ 21) / w) ^ w ≤ (C₂.card : ℝ) * (Real.log x * Real.log (Real.log x)) ∧
        Real.log (C₁.card : ℝ) ≤ y ∧ Real.log (C₂.card : ℝ) ≤ y ∧
        (∀ s : ℕ, s.Prime → 3 ≤ s → (s : ℝ) < Real.log x * Real.log (Real.log x) ^ 3 → ∀ χ : DirichletCharacter ℂ k₂, χ ≠ 1 →
          χ ^ s = 1 → ∀ z : ℂ, (C₁.card : ℝ) ≤ Real.log x * ((C₁.filter fun p : ℕ => χ (p : ZMod k₂) ≠ z).card : ℝ)) ∧
        (∀ s : ℕ, s.Prime → 3 ≤ s → (s : ℝ) < Real.log x * Real.log (Real.log x) ^ 3 → ∀ χ : DirichletCharacter ℂ k₁, χ ≠ 1 →
          χ ^ s = 1 → ∀ z : ℂ, (C₂.card : ℝ) ≤ Real.log x * ((C₂.filter fun p : ℕ => χ (p : ZMod k₁) ≠ z).card : ℝ)) ∧
        (∀ S ⊆ Finset.range k₂, Real.log x * Real.log (Real.log x) ^ 3 / ℓ₀ * (S.card : ℝ) ≤ k₂ →
          ((((C₁.powersetCard n).image fun T => ∏ p ∈ T, p).filter fun b => b % k₂ ∈ S).card : ℝ) <
            (Real.sqrt (Real.log (Real.log x)))⁻¹ * (((C₁.powersetCard n).image fun T => ∏ p ∈ T, p).card : ℝ)) ∧
        (∀ S ⊆ Finset.range k₁, Real.log x * Real.log (Real.log x) ^ 3 / ℓ₀ * (S.card : ℝ) ≤ k₁ →
          ((((C₂.powersetCard n).image fun T => ∏ p ∈ T, p).filter fun b => b % k₁ ∈ S).card : ℝ) <
            (Real.sqrt (Real.log (Real.log x)))⁻¹ * (((C₂.powersetCard n).image fun T => ∏ p ∈ T, p).card : ℝ)) ∧
        Nat.Coprime τ k₁ ∧ Nat.Coprime τ k₂ ∧ (m : ℤ) * τ ≡ b [ZMOD ((k₁ * L₁ : ℕ) : ℤ)] ∧
        (m : ℤ) * τ ≡ b [ZMOD ((k₂ * L₂ : ℕ) : ℤ)] ∧
        A₁ ⊆ C₁ ∧ A₂ ⊆ C₂ ∧ A₁.card ≤ 2 ^ ((T - 1) * ⌊1 / ι⌋₊) * carLam (L₁ * L₂) ^ 10 ∧
        A₂.card ≤ 2 ^ ((T - 1) * ⌊1 / ι⌋₊) * carLam (L₁ * L₂) ^ 10 ∧
        (∏ p ∈ A₁, p) ≡ 1 [MOD L₁] ∧ (∏ p ∈ A₁, p) ≡ τ [MOD L₂] ∧ A₁.card ≡ 2 [MOD ℓ₀] ∧
        (∏ p ∈ A₂, p) ≡ τ [MOD L₁] ∧ (∏ p ∈ A₂, p) ≡ 1 [MOD L₂] ∧ A₂.card ≡ 0 [MOD ℓ₀] ∧
        Odd mo₁ ∧ (∏ p ∈ A₁, p) ^ mo₁ ≡ τ ^ mo₁ [MOD k₂] ∧ Odd mo₂ ∧ (∏ p ∈ A₂, p) ^ mo₂ ≡ τ ^ mo₂ [MOD k₁] := by
  have hι100 : ι ≤ 1 / 100 := by linarith
  have hρ : (0 : ℝ) < 1 / 18 - 3 * ι := by linarith
  have hδ : 4 * ι < 1 / 5 - ι := by linarith
  -- the residue `c₀` of the moduli (Lemma 3.1 at `t₀ = b m`)
  have hodd : Odd (b * (m : ℤ)) := hb.mul ((Int.odd_coe_nat m).mpr hmo)
  obtain ⟨c₀, hc₀4, hc₀K, hc₀t⟩ := (lemma_3_1_targets (b * m) hodd).2.1 hE
  -- Lemma 6
  obtain ⟨c₆, hc₆, s, hsg, hsv⟩ := larsen_lemma_6
  -- the cofactors (P-c), then `T`
  obtain ⟨cK, hcK, T₀, hT₀⟩ := p246u_cofactors a ha q₀ hq₀ hq₀e a₀ ha₀ ha₀' ι (1 / 5 - ι) (1 / 18 - 3 * ι)
    hι hι100 hδ le_rfl hρ (by linarith) 31
  obtain ⟨y₀C, hC⟩ := hT₀ (max T₀ 2) (le_max_left _ _)
  -- stage 2
  obtain ⟨y₀S, hS⟩ := p246f_stage2 a b m q₀ a₀ ℓ₀ ha hb hm hmo hms hbm hE hq₀ hq₀e ha₀ ha₀' hℓ₀ hpar ι hι hι'
    (max T₀ 2) 400 (le_max_right _ _) rfl cK hcK
  -- the moduli (P-b), Proposition 6.1, the sizes
  obtain ⟨y₀M, hM⟩ := p246r_moduli (b * m) hodd hE c₀ hc₀4 hc₀K hc₀t ι hι hι100 (1 / 18 - 3 * ι) hρ le_rfl
    20 le_rfl (1 / 5 - ι) hδ (by linarith) (2 * 10) s hsg
  obtain ⟨y₀V, hV⟩ := p246v_prop_6_1 ι hι hι100 (1 / 5 - ι) hδ le_rfl (1 / 18 - 3 * ι) hρ.le (by linarith)
    10 (by norm_num) c₆ hc₆ s hsv (1 / 2) (by norm_num)
  obtain ⟨y₀Z, hZ⟩ := p246f_sizes_y ι hι hι' ℓ₀ 400 0 1 0 one_pos
  refine ⟨max T₀ 2, 400, le_max_right _ _, rfl, max (max y₀C y₀S) (max (max y₀M y₀V) y₀Z), ?_⟩
  intro y hy w t x hw ht hx
  simp only [max_le_iff] at hy
  obtain ⟨⟨hyC, hyS⟩, ⟨hyM, hyV⟩, hyZ⟩ := hy
  subst hw
  obtain ⟨hy16, -, -, -, -, -, hsqrt, -⟩ := hZ y hyZ _ t x rfl ht hx
  have hy1 : (1 : ℝ) ≤ y := by linarith
  have e5 : (1 : ℝ) / 5 - ι - 4 * ι = 1 / 5 - 5 * ι := by ring
  have hx' : x = t ^ (1 / (1 / 5 - ι - 4 * ι)) := by rw [e5]; exact hx
  obtain ⟨ℓ, Q₁, Q₂, hℓ2, hℓ6, hQ, hc1, hc2, hcU, h2w1, h2w2, hU, hmult, hdisj, hcop, hP8, -, -,
    hL10a, hL10b, -⟩ := hM y hyM
  have hQp : ∀ q ∈ Q₁ ∪ Q₂, q.Prime := fun q hq => (hQ q hq).1
  have hQsqrt : ∀ q ∈ Q₁ ∪ Q₂, q.Prime ∧ Real.sqrt y ≤ q ∧ (q : ℝ) ≤ y := fun q hq =>
    ⟨(hQ q hq).1, le_trans hsqrt (P246fConfig.q_lower y ℓ q hy16 hℓ6 (hQ q hq).2.1), (hQ q hq).2.2.1⟩
  -- the bounds on `φ(∏ Q₁ ∪ Q₂)` (p246f_lam)
  obtain ⟨-, -, -, -, -, hφc, hφr⟩ := p246f_lam y ι (1 / 18 - 3 * ι) hy16 hι hι100 hρ Q₁ Q₂ hdisj
    (fun q hq => by
      obtain ⟨hp, -, hhi, -, -, -, hodd', hsq, hcard, hpf⟩ := hQ q hq
      exact ⟨hp, hhi, hodd', hsq, by rw [hcard]; omega, hpf⟩)
    hc1 hcU hU hmult
  have hφr' : ∀ r ∈ (Nat.totient (∏ q ∈ Q₁ ∪ Q₂, q)).primeFactors, r ≠ 2 →
      y ^ ((1 / 6 - 2 * ι) * (1 + ι)) ≤ (r : ℝ) := fun r hr hr2 =>
    P246fConfig.rpow_exp y ι hy1 hι r (hφr r hr hr2)
  -- Proposition 6.1 at `N = ∏ Q₁` and `N = ∏ Q₂`
  have hQ₁p : ∀ q ∈ Q₁, q.Prime := fun q hq => hQp q (Finset.mem_union_left _ hq)
  have hQ₂p : ∀ q ∈ Q₂, q.Prime := fun q hq => hQp q (Finset.mem_union_right _ hq)
  have hpf1 : (∏ q ∈ Q₁, q).primeFactors = Q₁ := Nat.primeFactors_prod hQ₁p
  have hpf2 : (∏ q ∈ Q₂, q).primeFactors = Q₂ := Nat.primeFactors_prod hQ₂p
  have h61a := hV y hyV ℓ (∏ q ∈ Q₁, q) _ t x rfl ht hx' hℓ6
    (P246fConfig.squarefree_prod_primes Q₁ hQ₁p)
    (by
      rw [hpf1]
      intro p hp
      exact ⟨(hQ p (Finset.mem_union_left _ hp)).2.1, (hQ p (Finset.mem_union_left _ hp)).2.2.1⟩)
    (by rw [hpf1]; exact h2w1)
    (hP8 _ t x rfl ht hx').1
  have h61b := hV y hyV ℓ (∏ q ∈ Q₂, q) _ t x rfl ht hx' hℓ6
    (P246fConfig.squarefree_prod_primes Q₂ hQ₂p)
    (by
      rw [hpf2]
      intro p hp
      exact ⟨(hQ p (Finset.mem_union_right _ hp)).2.1, (hQ p (Finset.mem_union_right _ hp)).2.2.1⟩)
    (by rw [hpf2]; exact h2w2)
    (hP8 _ t x rfl ht hx').2
  -- the cofactors for `(Q₁, Q₂)`
  obtain ⟨dstar₁, -, K₁, hK₁c, hK₁⟩ := hC y hyC _ t x (Real.log x / Real.log (Real.log x) ^ 3)
      (Real.log x * Real.log (Real.log x) ^ 3) Q₁ Q₂ rfl ht hx' le_rfl le_rfl hQsqrt hdisj h2w1 hφc hφr'
      (by
        intro p hp hp2 h1 c' hc'
        rw [Finset.filter_filter]
        exact P246fConfig.lemma10_two _ _ _ y hy1 (hL10a p hp hp2 h1 c' hc'))
      (h61a.trans_eq (by ring))
  -- the cofactors for `(Q₂, Q₁)`
  obtain ⟨dstar₂, -, K₂, hK₂c, hK₂⟩ := hC y hyC _ t x (Real.log x / Real.log (Real.log x) ^ 3)
      (Real.log x * Real.log (Real.log x) ^ 3) Q₂ Q₁ rfl ht hx' le_rfl le_rfl
      (by rw [Finset.union_comm Q₂ Q₁]; exact hQsqrt) hdisj.symm h2w2
      (by rw [Finset.union_comm Q₂ Q₁]; exact hφc)
      (by rw [Finset.union_comm Q₂ Q₁]; exact hφr')
      (by
        intro p hp hp2 h1 c' hc'
        rw [Finset.filter_filter]
        exact P246fConfig.lemma10_two _ _ _ y hy1 (hL10b p hp hp2 h1 c' hc'))
      (h61b.trans_eq (by ring))
  -- stage 2
  refine hS y hyS _ t x Q₁ Q₂ K₁ K₂ dstar₁ dstar₂ rfl ht hx ?_ hdisj hcop hc1 hc2 hcU hU hmult h2w1 h2w2
    hK₁c ?_ hK₂c ?_
  · intro q hq
    obtain ⟨hp, hlo, hhi, hmod, -, hord, hodd', hsq, hcard, hpf⟩ := hQ q hq
    exact ⟨hp, P246fConfig.q_lower y ℓ q hy16 hℓ6 hlo, hhi, P246fConfig.mod4 q _ c₀ hc₀4 hmod, hord, hodd',
      hsq, by rw [hcard]; omega, hpf⟩
  · intro k hk
    obtain ⟨h1, h2, h3, h4, -, h6, h7, h8, -, h10⟩ := hK₁ k hk
    exact ⟨h1, h2, h3, h4, h6, h7, h8, h10⟩
  · intro k hk
    obtain ⟨h1, h2, h3, h4, -, h6, h7, h8, -, h10⟩ := hK₂ k hk
    rw [Finset.union_comm Q₂ Q₁] at h7
    exact ⟨h1, h2, h3, h4, h6, h7, h8, h10⟩
