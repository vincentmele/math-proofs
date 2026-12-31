/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246r_moduli`, Prove2Me theorem 58516efe-93a7-509c-8ddf-6572b76d141d
  https://prove2.me/theorems/58516efe-93a7-509c-8ddf-6572b76d141d
Submission b60f5870-499a-4577-8287-0714e9833cf2 by vincentmele,
  submitted 2026-12-30 01:26 UTC, accepted 2026-12-30 01:28 UTC.
Statement by vincentmele, published 2026-12-30 00:57 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 01:28 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246r_moduli`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_LarsenShiftedCarmichael_p246r_prop_7_6
import Theorems.Thm_LarsenShiftedCarmichael_p246r_lemma_7_7
import Theorems.Thm_LarsenShiftedCarmichael_p246r_lemma_11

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
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246r_moduli (t : ℤ) (ht : Odd t) (htE : ¬ InE t) (c : ℤ) (hc4 : c % 4 = 3)
    (hcK : ∀ ℓ ∈ (Klcm t).primeFactors, ¬ (ℓ : ℤ) ∣ c ∧ ¬ (ℓ : ℤ) ∣ c - 1)
    (hct : ∀ q : ℕ, q.Prime → (q : ℤ) ≡ c [ZMOD (4 * Klcm t : ℕ)] → jacobiSym t q = 1)
    (ι : ℝ) (hι : 0 < ι) (hι' : ι ≤ 1 / 100) (ρ : ℝ) (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 18 - 3 * ι)
    (κ : ℕ) (hκ : 20 ≤ κ) (δ : ℝ) (hδ : 4 * ι < δ) (hδ' : δ ≤ 1) (B : ℕ) (s : ℕ → ℕ)
    (hs : ∀ A : ℝ, ∀ᶠ x : ℕ in Filter.atTop, Real.log x ^ A < (s x : ℝ)) :
    ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → ∃ (ℓ : ℕ) (Q₁ Q₂ : Finset ℕ), 2 ≤ ℓ ∧ ℓ ≤ 6 ∧
      (∀ q ∈ Q₁ ∪ Q₂, q.Prime ∧ y / (2 ^ ℓ * Real.log y ^ 10) ≤ (q : ℝ) ∧ (q : ℝ) ≤ y ∧
        (q : ℤ) ≡ c [ZMOD (4 * Klcm t : ℕ)] ∧ jacobiSym t q = 1 ∧ Odd (orderOf (t : ZMod q)) ∧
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
  obtain ⟨y₁, hy₁⟩ := p246r_prop_7_6 t ht htE c hc4 hcK hct ι hι hι' ρ hρ hρ' κ hκ s Z G hG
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
