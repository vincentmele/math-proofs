/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichaelOmega.p217a_arith`, Prove2Me theorem 5c7ff860-d813-5b32-a69f-c5c1b40abcb2
  https://prove2.me/theorems/5c7ff860-d813-5b32-a69f-c5c1b40abcb2
Submission 8e680699-a3f2-479d-abd6-e0a4e03edaab by vincentmele,
  submitted 2026-12-25 04:44 UTC, accepted 2026-12-25 04:45 UTC.
Statement by vincentmele, published 2026-12-25 04:34 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-25 04:45 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichaelOmega_p217a_arith`;
  8 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Theorems.Thm_ABCarmichael_p186cp_rel
import Theorems.Thm_ABCarmichael_p186cp_lprime
import Theorems.Thm_ABCarmichael_p186cp_PP
import Theorems.Thm_ABCarmichaelOmega_p212e_numk
import Theorems.Thm_ABCarmichaelOmega_p212e_numl
open ABCarmichael

namespace ABCarmichaelOmega

private theorem p217a_arith_gcd_iff (z : ℤ) (w : ℕ) : Int.gcd z w = 1 ↔ Nat.Coprime z.natAbs w := by
  first
  | exact Iff.rfl
  | simp [Int.gcd, Nat.Coprime]

private theorem p217a_arith_gcd_natAbs (z m : ℤ) : Int.gcd z m = Int.gcd z (m.natAbs : ℤ) := by
  first
  | rfl
  | simp [Int.gcd]

private theorem p217a_arith_prime_dvd_lcm (P : Finset ℕ) (f : ℕ → ℕ) (r : ℕ) (hr : r.Prime)
    (h : r ∣ P.lcm f) : ∃ p ∈ P, r ∣ f p := by
  have h1 : r ∣ ∏ p ∈ P, f p := h.trans (Finset.lcm_dvd_prod _ _)
  exact (Prime.dvd_finset_prod_iff hr.prime _).1 h1

private theorem p217a_arith_supplyP (c : ℕ) (a : ℤ) (w : ℕ) (α x : ℝ) :
    ∃ P : Finset ℕ, (P.card : ℝ) = (supplyCount c a w α x : ℝ) ∧
      ∀ p, p ∈ P ↔ (p.Prime ∧ Real.sqrt x < p ∧ (p : ℝ) ≤ x ∧
        (∀ q ∈ ((c : ℤ) * p - a).natAbs.primeFactors, (q : ℝ) ≤ x ^ α) ∧
        Int.gcd ((c : ℤ) * p - a) w = 1) := by
  classical
  let Pset : Set ℕ := {p : ℕ | p.Prime ∧ Real.sqrt x < p ∧ (p : ℝ) ≤ x ∧
    (∀ q ∈ ((c : ℤ) * p - a).natAbs.primeFactors, (q : ℝ) ≤ x ^ α) ∧
    Int.gcd ((c : ℤ) * p - a) w = 1}
  let P : Finset ℕ := (Finset.range (⌊x⌋₊ + 1)).filter (fun p => p ∈ Pset)
  have hmem : ∀ p, p ∈ P ↔ p ∈ Pset := by
    intro p
    simp only [P, Finset.mem_filter, Finset.mem_range]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      have h1 : p ≤ ⌊x⌋₊ := Nat.le_floor h.2.2.1
      omega
  refine ⟨P, ?_, hmem⟩
  have hset : (P : Set ℕ) = Pset := by
    ext p
    exact hmem p
  show (P.card : ℝ) = ((Pset.ncard : ℕ) : ℝ)
  rw [← hset, Set.ncard_coe_finset]

private theorem p217a_arith_unit_int (w : ℕ) (z : ℤ) : IsUnit (z : ZMod w) ↔ Nat.Coprime z.natAbs w := by
  rw [← ZMod.isUnit_iff_coprime]
  rcases Int.natAbs_eq z with h | h
  · conv_lhs => rw [h]
    simp
  · conv_lhs => rw [h]
    simp

private theorem p217a_arith_adm_iff (c : ℕ) (a : ℤ) (w : ℕ) (hw : 1 ≤ w) (p : ℕ) (hp : p.Prime)
    (hpw : w < p) :
    IsAdmissible w {t : ZMod w | IsUnit t ∧ IsUnit ((c : ZMod w) * t - (a : ZMod w))} p ↔
      Int.gcd ((c : ℤ) * p - a) w = 1 := by
  have hnd : ¬ p ∣ w := fun h => absurd (Nat.le_of_dvd hw h) (by omega)
  have hu : IsUnit (p : ZMod w) := (ZMod.isUnit_prime_iff_not_dvd hp).2 hnd
  have h2 : IsUnit ((c : ZMod w) * p - a) ↔ Int.gcd ((c : ℤ) * p - a) w = 1 := by
    have := p217a_arith_unit_int w ((c : ℤ) * p - a)
    push_cast at this
    exact this.trans (p217a_arith_gcd_iff _ _).symm
  unfold IsAdmissible
  constructor
  · rintro ⟨_, _, _, h⟩
    exact h2.1 h
  · intro h
    exact ⟨hp, hnd, hu, h2.2 h⟩

private theorem p217a_arith_g (L' : ℕ) (u v : ℤ) (h : Nat.Coprime (u * v).natAbs L') :
    ∃ g : ℤ, IsCoprime g (L' : ℤ) ∧ (L' : ℤ) ∣ v * g - u := by
  have h1 : IsCoprime (u * v) (L' : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    exact (p217a_arith_gcd_iff _ _).2 h
  have hu : IsCoprime u (L' : ℤ) := h1.of_mul_left_left
  have hv : IsCoprime v (L' : ℤ) := h1.of_mul_left_right
  obtain ⟨s, t, hst⟩ := hv
  refine ⟨s * u, ?_, ?_⟩
  · exact IsCoprime.mul_left ⟨v, t, by linear_combination hst⟩ hu
  · refine ⟨-(u * t), ?_⟩
    linear_combination u * hst

/-- Sizes of `m`, `n'`, `N` at one scale. -/
private theorem p217a_arith_sizes (k m n' R N : ℕ) (Z W Y2 : ℝ)
    (hk1 : 1 ≤ k) (hsup : Z ≤ N) (h36 : 36 * (k : ℝ) ≤ Z) (hZ : 4 * W ≤ Z / 2)
    (h13 : 16 * (k : ℝ) * W ≤ 0.09 * Z) (hR2 : (R : ℝ) ≤ W) (hn' : n' + 4 * k = N)
    (hm : m = R - k / 2) (hR1 : Y2 ≤ R) (h4 : 4 ≤ Y2) (h2k : 2 * (k : ℝ) ≤ Y2) :
    1 ≤ m ∧ Y2 / 2 ≤ m ∧ 4 * m ≤ n' ∧ 16 * (k : ℝ) * m ≤ 0.18 * n' ∧ 36 * k ≤ N ∧
      n' ≤ N := by
  have hkd : ((k / 2 : ℕ) : ℝ) ≤ (k : ℝ) / 2 := by
    have h := Nat.cast_div_le (α := ℝ) (m := k) (n := 2)
    rw [Nat.cast_ofNat] at h
    exact h
  have hkR : k / 2 ≤ R := by
    have : ((k / 2 : ℕ) : ℝ) ≤ R := by linarith
    exact_mod_cast this
  have hmk : m + k / 2 = R := by omega
  have hmkR : (m : ℝ) + ((k / 2 : ℕ) : ℝ) = R := by exact_mod_cast hmk
  have hnR : (n' : ℝ) + 4 * k = N := by exact_mod_cast hn'
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hm0 : (0 : ℝ) ≤ ((k / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hmY : Y2 / 2 ≤ m := by linarith
  have hm1 : (1 : ℝ) ≤ m := by linarith
  have hmW : (m : ℝ) ≤ W := by linarith
  have hn2 : Z / 2 ≤ n' := by linarith
  refine ⟨by exact_mod_cast hm1, hmY, ?_, ?_, ?_, by omega⟩
  · have : 4 * (m : ℝ) ≤ n' := by linarith
    exact_mod_cast this
  · have h1 : 16 * (k : ℝ) * m ≤ 16 * k * W :=
      mul_le_mul_of_nonneg_left hmW (by positivity)
    linarith
  · have : 36 * (k : ℝ) ≤ N := by linarith
    exact_mod_cast this

end ABCarmichaelOmega

open ABCarmichaelOmega

set_option maxHeartbeats 2000000 in
theorem _root_.P2MRelease.sol_ABCarmichaelOmega_p217a_arith (c : ℕ) (hc : 1 ≤ c) (a u v : ℤ) (ha : a ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (M₀ : ℕ) (hM₀ : 1 ≤ M₀) (hM₀uv : Nat.Coprime M₀ (u * v).natAbs)
    (α : ℝ) (hα₀ : 0 < α) (hα₁ : α < 1 / 2) (η : ℝ) (e₁ C X₀ CL : ℝ) (he₁ : 0 < e₁)
    (hC : 1 ≤ C) (hCL : 0 ≤ CL)
    (heng : ∀ X : ℝ, X₀ ≤ X →
    ∀ k₀ : ℕ, 1 ≤ k₀ → ∀ A : Set (ZMod k₀), A.Nonempty → (∀ t ∈ A, IsUnit t) →
    ∀ P : Finset ℕ, (∀ p ∈ P, IsAdmissible k₀ A p ∧ Real.sqrt X < p ∧ (p : ℝ) ≤ X) →
    ∀ D : ℝ, X ≤ D →
    10 ^ 4 * C * (Nat.totient k₀ : ℝ) *
        (Real.sqrt X * (Real.log X) ^ 2 * Real.log (3 * D * k₀)) ≤ (1 / 3 : ℝ) ^ 2 * P.card →
    ∀ k : ℕ, 1 ≤ k → 18 * (k : ℝ) ^ 2 * (Nat.totient k₀ : ℝ) * Real.log X ≤ X →
    ∀ rel : ℕ → ℕ → Prop,
      (∀ q q' : ℕ, IsAdmissible k₀ A q → 0.55 * X < q → (q : ℝ) < 0.95 * X →
        IsAdmissible k₀ A q' → 0.55 * X < q' → (q' : ℝ) < 0.95 * X → rel q q' → rel q' q) →
      (∀ q : ℕ, IsAdmissible k₀ A q → 0.55 * X < q → (q : ℝ) < 0.95 * X →
        {q' : ℕ | IsAdmissible k₀ A q' ∧ 0.55 * X < q' ∧ (q' : ℝ) < 0.95 * X ∧
          q' ≠ q ∧ rel q q'}.ncard ≤ 2) →
    ∀ n' m : ℕ, 1 ≤ m → 4 * m ≤ n' → n' ≤ P.card →
    ((1 - 2 * ((m : ℝ) / n')) ^ (P.card - n'))⁻¹ *
      (3 / 2 * (0.71 : ℝ) ^ k * (15 * X / ((1 / 3 : ℝ) ^ 2 * P.card * Real.log X)) *
        Real.sqrt (Real.pi / (6 * m))) ≤ 1 / (40 * ((k : ℝ) + 1) * Real.sqrt m) →
    40 * ((k : ℝ) + 1) * D * Real.sqrt m *
      Real.exp (-(((m : ℝ) / n') * (1 - (m : ℝ) / n') *
        ((n' : ℝ) - (1 / 3 : ℝ) * P.card - ((P.card - n' : ℕ) : ℝ)))) ≤ 1 →
    ∃ qs : Fin k → ℕ, Function.Injective qs ∧
      (∀ j, IsAdmissible k₀ A (qs j) ∧ 0.55 * X < qs j ∧ (qs j : ℝ) < 0.95 * X) ∧
      (∀ i j, i ≠ j → ¬ rel (qs i) (qs j)) ∧
      ∀ L' : ℕ, 1 ≤ L' → (L' : ℝ) ≤ D →
      ∀ P' : Finset ℕ, P' ⊆ P → P'.card = n' → (∀ j, qs j ∉ P') →
      (∀ p ∈ P', Nat.Coprime p L') → (∀ j, Nat.Coprime (qs j) L') →
      Nat.gcd L' k₀ = 1 →
      ∀ g : ℤ, IsCoprime g (L' : ℤ) →
        1 / (10 * (Nat.totient L' : ℝ) * ((k : ℝ) + 1) * Real.sqrt m) ≤
          subsetProductSizeProb P' qs ((m : ℝ) / n') L' g (m + k / 2))
    (x : ℝ) (hF : (X₀ ≤ x ∧ 3 ≤ x ∧ 60 ≤ Real.log x ∧
      ((u * v).natAbs : ℝ) + M₀ + c + |(a : ℝ)| + 3 ≤ x ^ α ∧
      (c : ℝ) + |(a : ℝ)| + 1 ≤ Real.sqrt x ∧
      4 * ((c : ℝ) + |(a : ℝ)| + 1) ≤ x ∧
      ((⌈8 * (Real.log 40500 + e₁ * Real.log x)⌉₊ + 1 : ℕ) : ℝ) ≤ Real.log x ∧
      18 * (Real.log x) ^ 3 * ((u * v).natAbs : ℝ) ≤ x ∧
      (∀ L : ℕ, 1 ≤ L → Real.log L ≤ CL * x ^ α →
        Real.log ((M₀ : ℝ) * L * ((c : ℝ) * x + |(a : ℝ)|) ^ (⌈8 * (Real.log 40500 + e₁ * Real.log x)⌉₊ + 1)) ≤ (CL + 1) * x ^ α) ∧
      (∀ N : ℕ, x ^ (1 - e₁) ≤ N → ∀ D : ℝ, 0 < D → Real.log D ≤ (CL + 1) * x ^ α →
        10 ^ 4 * C * (Nat.totient (u * v).natAbs : ℝ) *
          (Real.sqrt x * (Real.log x) ^ 2 * Real.log (3 * D * ((u * v).natAbs : ℝ))) ≤ (1 / 3 : ℝ) ^ 2 * N) ∧
      (∀ N : ℝ, x ^ (1 - e₁) ≤ N →
        60 * (((⌈8 * (Real.log 40500 + e₁ * Real.log x)⌉₊ + 1 : ℕ) : ℝ) + 1) * (135 * x / (N * Real.log x)) * (0.71 : ℝ) ^ (⌈8 * (Real.log 40500 + e₁ * Real.log x)⌉₊ + 1) ≤ 1) ∧
      4 ≤ x ^ α * Real.log x ∧
      2 * ((⌈8 * (Real.log 40500 + e₁ * Real.log x)⌉₊ + 1 : ℕ) : ℝ) ≤ x ^ α * Real.log x ∧
      36 * ((⌈8 * (Real.log 40500 + e₁ * Real.log x)⌉₊ + 1 : ℕ) : ℝ) ≤ x ^ (1 - e₁) ∧
      4 * x ^ (1 - η) ≤ x ^ (1 - e₁) / 2 ∧
      16 * ((⌈8 * (Real.log 40500 + e₁ * Real.log x)⌉₊ + 1 : ℕ) : ℝ) * x ^ (1 - η) ≤ 0.09 * x ^ (1 - e₁) ∧
      Real.log (40 * (((⌈8 * (Real.log 40500 + e₁ * Real.log x)⌉₊ + 1 : ℕ) : ℝ) + 1)) + (CL + 1) * x ^ α + 1 ≤ x ^ α * Real.log x / 16))
    (hsup : x ^ (1 - e₁) ≤ (supplyCount c a (u * v).natAbs α x : ℝ))
    (hlcm : ∀ P : Finset ℕ, (∀ p ∈ P, ((c : ℤ) * p - a) ≠ 0 ∧ (p : ℝ) ≤ x ∧
        ∀ q ∈ ((c : ℤ) * p - a).natAbs.primeFactors, (q : ℝ) ≤ x ^ α) →
      Real.log (P.lcm (fun p : ℕ => ((c : ℤ) * p - a).natAbs) : ℕ) ≤ CL * x ^ α)
    (R k m n' : ℕ) (hk : k = ⌈8 * (Real.log 40500 + e₁ * Real.log x)⌉₊ + 1)
    (hm : m = R - k / 2) (hn' : n' + 4 * k = supplyCount c a (u * v).natAbs α x)
    (hR1 : x ^ α * Real.log x ≤ R) (hR2 : (R : ℝ) ≤ x ^ (1 - η)) :
    ∃ (P' : Finset ℕ) (qs : Fin k → ℕ) (L' : ℕ) (g : ℤ),
      P'.card = n' ∧ Function.Injective qs ∧ (∀ p ∈ P', p.Prime) ∧ (∀ j, (qs j).Prime) ∧
      (∀ j, qs j ∉ P') ∧
      (∀ r : ℕ, (r ∈ P' ∨ ∃ j, qs j = r) →
        Real.sqrt x < r ∧ (r : ℝ) ≤ x ∧ Int.gcd ((c : ℤ) * r - a) (u * v) = 1 ∧
          ((c : ℤ) * r - a) ∣ (L' : ℤ)) ∧
      M₀ ∣ L' ∧ (L' : ℤ) ∣ v * g - u ∧ 1 ≤ L' ∧ Real.log L' ≤ (CL + 1) * x ^ α ∧
      1 / (10 * (Nat.totient L' : ℝ) * ((k : ℝ) + 1) * Real.sqrt m) ≤
        subsetProductSizeProb P' qs ((m : ℝ) / n') L' g (m + k / 2) := by
  classical
  obtain ⟨hX0, hx3, hlam60, hy, hsqrtc, hx4, hk_lam, hF8, hF9, hF10, hF11, hF12, hF13, hF14,
    hF15, hF16, hF17⟩ := hF
  rw [← hk] at hk_lam hF9 hF11 hF13 hF14 hF16 hF17
  have hk1 : 1 ≤ k := by omega
  have hw1 : 1 ≤ (u * v).natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.2 (mul_ne_zero hu hv))
  have hx0 : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  have hlam0 : 0 < Real.log x := by linarith
  have hy0 : 0 < x ^ α := Real.rpow_pos_of_pos hx0 _
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hax := abs_nonneg (a : ℝ)
  have hx4' : 4 ≤ x := by linarith
  have hysq : x ^ α < Real.sqrt x := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_lt_rpow_of_exponent_lt hx1 hα₁
  have hsq055 : Real.sqrt x ≤ 0.55 * x := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have h4x := mul_le_mul_of_nonneg_left hx4' hx0.le
    have e55 : (0.55 * x) ^ 2 = 0.3025 * (x * x) := by ring
    rw [e55]
    linarith
  have hM0R : (1 : ℝ) ≤ M₀ := by exact_mod_cast hM₀
  have hw0 : (0 : ℝ) ≤ ((u * v).natAbs : ℝ) := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have hbig : ∀ r : ℕ, x ^ α < r → (((u * v).natAbs : ℕ) : ℝ) < r ∧ (M₀ : ℝ) < r ∧ (c : ℝ) < r ∧
      |(a : ℝ)| < r := by
    intro r hr
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hposof : ∀ r : ℕ, |(a : ℝ)| < r → (0 : ℤ) < (c : ℤ) * r - a := by
    intro r hr
    have h1 : (r : ℝ) ≤ (c : ℝ) * r := by
      have := mul_le_mul_of_nonneg_right hc1 (by positivity : (0 : ℝ) ≤ r)
      linarith
    have h2 := le_abs_self (a : ℝ)
    have h3 : (0 : ℝ) < (c : ℝ) * r - a := by linarith
    exact_mod_cast h3
  set w := (u * v).natAbs with hw
  set lam := Real.log x with hlam
  set y := x ^ α with hyd
  -- the supply
  obtain ⟨P, hPcard, hPmem⟩ := p217a_arith_supplyP c a w α x
  have hPcardN : P.card = supplyCount c a w α x := by exact_mod_cast hPcard
  have hN : x ^ (1 - e₁) ≤ (P.card : ℝ) := by rw [hPcard]; exact hsup
  have hN1 : (1 : ℝ) ≤ P.card := by
    have : (1 : ℝ) ≤ x ^ (1 - e₁) := by
      have h36 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      have := hF14
      linarith
    linarith
  have hNpos : 0 < P.card := by exact_mod_cast (by linarith : (0 : ℝ) < P.card)
  have hPd : ∀ p ∈ P, p.Prime ∧ Real.sqrt x < p ∧ (p : ℝ) ≤ x ∧
      (∀ q ∈ ((c : ℤ) * p - a).natAbs.primeFactors, (q : ℝ) ≤ y) ∧
      Int.gcd ((c : ℤ) * p - a) w = 1 := fun p hp => (hPmem p).1 hp
  have hPy : ∀ p ∈ P, y < p := fun p hp => lt_trans hysq (hPd p hp).2.1
  have hPpos : ∀ p ∈ P, (0 : ℤ) < (c : ℤ) * p - a := fun p hp =>
    hposof p (hbig p (hPy p hp)).2.2.2
  -- admissibility
  set A : Set (ZMod w) := {t : ZMod w | IsUnit t ∧ IsUnit ((c : ZMod w) * t - (a : ZMod w))}
    with hA
  have hAu : ∀ t ∈ A, IsUnit t := fun t ht => ht.1
  have hPadm : ∀ p ∈ P, IsAdmissible w A p ∧ Real.sqrt x < p ∧ (p : ℝ) ≤ x := by
    intro p hp
    obtain ⟨hpp, hsp, hpx, hsm, hg⟩ := hPd p hp
    have hwp : w < p := by exact_mod_cast (hbig p (hPy p hp)).1
    exact ⟨(p217a_arith_adm_iff c a w hw1 p hpp hwp).2 hg, hsp, hpx⟩
  have hAne : A.Nonempty := by
    have : P.Nonempty := by
      rw [← Finset.card_pos]; exact hNpos
    obtain ⟨p, hp⟩ := this
    exact ⟨(p : ZMod w), ((hPadm p hp).1).2.2⟩
  -- L, D
  set L := P.lcm (fun p : ℕ => ((c : ℤ) * p - a).natAbs) with hL
  have hL0 : L ≠ 0 := by
    rw [hL, Ne, Finset.lcm_eq_zero_iff]
    rintro ⟨p, hp, hp0⟩
    exact (hPpos p hp).ne' (Int.natAbs_eq_zero.1 hp0)
  have hL1 : 1 ≤ L := Nat.pos_of_ne_zero hL0
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hlogL : Real.log L ≤ CL * y := hlcm P (fun p hp =>
    ⟨(hPpos p hp).ne', (hPd p hp).2.2.1, (hPd p hp).2.2.2.1⟩)
  set Y : ℝ := (c : ℝ) * x + |(a : ℝ)| with hYd
  have hY1 : x ≤ Y := by
    have : (1 : ℝ) * x ≤ c * x := mul_le_mul_of_nonneg_right hc1 hx0.le
    linarith
  have hY0 : 0 < Y := by linarith
  set D : ℝ := (M₀ : ℝ) * L * Y ^ k with hD
  have hD0 : 0 < D := by
    rw [hD]
    exact mul_pos (mul_pos (by linarith) (by linarith)) (pow_pos hY0 k)
  have hlogD : Real.log D ≤ (CL + 1) * y := hF9 L hL1 hlogL
  have hxD : x ≤ D := by
    have h1 : Y ≤ Y ^ k := by
      calc Y = Y ^ 1 := (pow_one Y).symm
        _ ≤ Y ^ k := pow_le_pow_right₀ (by linarith) hk1
    have h2 : (1 : ℝ) ≤ (M₀ : ℝ) * L := by
      have := mul_le_mul hM0R hLR zero_le_one (by linarith)
      linarith
    calc x ≤ Y := hY1
      _ ≤ Y ^ k := h1
      _ = 1 * Y ^ k := (one_mul _).symm
      _ ≤ (M₀ : ℝ) * L * Y ^ k := mul_le_mul_of_nonneg_right h2 (pow_nonneg hY0.le k)
  have hhyp := hF10 P.card hN D hD0 hlogD
  have hφw : (Nat.totient w : ℝ) ≤ w := by exact_mod_cast Nat.totient_le w
  have hE6 : 18 * (k : ℝ) ^ 2 * (Nat.totient w : ℝ) * lam ≤ x := by
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have hk2 : (k : ℝ) ^ 2 ≤ lam ^ 2 := pow_le_pow_left₀ hk0 hk_lam 2
    calc 18 * (k : ℝ) ^ 2 * (Nat.totient w : ℝ) * lam ≤ 18 * lam ^ 2 * (w : ℝ) * lam := by
          gcongr
      _ = 18 * lam ^ 3 * w := by ring
      _ ≤ x := hF8
  -- sizes
  have hn'P : n' + 4 * k = P.card := hn'.trans hPcardN.symm
  obtain ⟨hm1, hmy, h4mn, hρ, h36N, hn'N⟩ := p217a_arith_sizes k m n' R P.card (x ^ (1 - e₁))
    (x ^ (1 - η)) (y * lam) hk1 hN hF14 hF15 hF16 hR2 hn'P hm hR1 hF12 hF13
  have hK := p212e_numk x P.card k n' m hx1 hlam0 hNpos hk1 hm1 hn'P h4mn hρ (hF11 _ hN)
  have hLam := p212e_numl P.card k n' m D hD0 hk1 hm1 hn'P h4mn h36N (by
    have : (y * lam) / 2 ≤ m := hmy
    linarith)
  -- the relation
  set rel : ℕ → ℕ → Prop := fun q q' =>
    ((q' : ℤ) ∣ (c : ℤ) * q - a) ∨ ((q : ℤ) ∣ (c : ℤ) * q' - a) with hrel
  have hsymm : ∀ q q' : ℕ, IsAdmissible w A q → 0.55 * x < q → (q : ℝ) < 0.95 * x →
      IsAdmissible w A q' → 0.55 * x < q' → (q' : ℝ) < 0.95 * x → rel q q' → rel q' q :=
    fun q q' _ _ _ _ _ _ h => Or.symm h
  have hcardrel : ∀ q : ℕ, IsAdmissible w A q → 0.55 * x < q → (q : ℝ) < 0.95 * x →
      {q' : ℕ | IsAdmissible w A q' ∧ 0.55 * x < q' ∧ (q' : ℝ) < 0.95 * x ∧
        q' ≠ q ∧ rel q q'}.ncard ≤ 2 := by
    intro q hq hq1 hq2
    refine p186cp_rel c hc a x hx0 ?_ ?_ ?_ q hq.1 hq1 hq2 _ ?_
    · have e1 := mul_le_mul_of_nonneg_left hx4 hx0.le
      have e2 := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ x by linarith) hax
      have e3 := mul_nonneg hc0 hx0.le
      first | linarith [e1, e2, e3] | nlinarith [e1, e2, e3]
    · linarith
    · linarith
    · intro r hr
      exact ⟨hr.1.1, hr.2.1, hr.2.2.1, hr.2.2.2.2⟩
  obtain ⟨qs, hqinj, hqprops, hqrel, hconc⟩ := heng x hX0 w hw1 A hAne hAu P hPadm D hxD hhyp k
    hk1 hE6 rel hsymm hcardrel n' m hm1 h4mn hn'N hK hLam
  obtain ⟨hqadm, hq1, hq2⟩ : (∀ j, IsAdmissible w A (qs j)) ∧ (∀ j, 0.55 * x < qs j) ∧
      (∀ j, (qs j : ℝ) < 0.95 * x) :=
    ⟨fun j => (hqprops j).1, fun j => (hqprops j).2.1, fun j => (hqprops j).2.2⟩
  have hqy : ∀ j, y < qs j := fun j => by
    have := hq1 j
    linarith
  have hqprime : ∀ j, (qs j).Prime := fun j => (hqadm j).1
  have hqgcd : ∀ j, Int.gcd ((c : ℤ) * qs j - a) w = 1 := fun j => by
    have hwq : w < qs j := by exact_mod_cast (hbig (qs j) (hqy j)).1
    exact (p217a_arith_adm_iff c a w hw1 (qs j) (hqprime j) hwq).1 (hqadm j)
  have hqpos : ∀ j, (0 : ℤ) < (c : ℤ) * qs j - a := fun j =>
    hposof (qs j) (hbig (qs j) (hqy j)).2.2.2
  have hqY : ∀ j, (((c : ℤ) * qs j - a : ℤ) : ℝ) ≤ Y := by
    intro j
    push_cast
    have h1 : (c : ℝ) * qs j ≤ c * x :=
      mul_le_mul_of_nonneg_left (by linarith [hq2 j]) (by positivity)
    have h2 := neg_le_abs (a : ℝ)
    rw [hYd]
    linarith
  have hq32 : ∀ j, (((c : ℤ) * qs j - a : ℤ) : ℝ) ≤ x ^ ((3 : ℝ) / 2) := by
    intro j
    refine (hqY j).trans ?_
    have h3 : x ^ ((3 : ℝ) / 2) = x * Real.sqrt x := by
      rw [Real.sqrt_eq_rpow, show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add hx0,
        Real.rpow_one]
    rw [h3, hYd]
    calc (c : ℝ) * x + |(a : ℝ)| ≤ x * ((c : ℝ) + |(a : ℝ)| + 1) := by
          first | linarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ x by linarith) hax] | nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ x by linarith) hax]
      _ ≤ x * Real.sqrt x := mul_le_mul_of_nonneg_left hsqrtc hx0.le
  -- the modulus L'
  set L' := Nat.lcm (Nat.lcm M₀ L)
    ((Finset.univ : Finset (Fin k)).lcm (fun j => ((c : ℤ) * qs j - a).natAbs)) with hL'd
  have hPcop : ∀ p ∈ P, ((c : ℤ) * p - a) ≠ 0 ∧ Nat.Coprime ((c : ℤ) * p - a).natAbs w :=
    fun p hp => ⟨(hPpos p hp).ne', (p217a_arith_gcd_iff _ _).1 (hPd p hp).2.2.2.2⟩
  have hqcop : ∀ j, ((c : ℤ) * qs j - a) ≠ 0 ∧ Nat.Coprime ((c : ℤ) * qs j - a).natAbs w :=
    fun j => ⟨(hqpos j).ne', (p217a_arith_gcd_iff _ _).1 (hqgcd j)⟩
  obtain ⟨hL'0, hL'w, hML', hdvdP, hdvdq, hL'le, hcopr⟩ :=
    p186cp_lprime c a w M₀ hM₀ hM₀uv P qs hPcop hqcop L L' hL hL'd
  have hL'R : (0 : ℝ) < L' := by exact_mod_cast hL'0
  -- the set P'
  set P'' := P.filter (fun p => ∀ j, p ≠ qs j ∧ ¬ ((p : ℤ) ∣ (c : ℤ) * qs j - a)) with hP''d
  have hP''P : P'' ⊆ P := Finset.filter_subset _ _
  have hPP : (P \ P'').card ≤ 4 * k :=
    p186cp_PP c a x hx1 P qs (fun p hp => (hPd p hp).1) (fun p hp => (hPd p hp).2.1)
      (fun j => ⟨hqpos j, hq32 j⟩)
  have hsum : (P \ P'').card + P''.card = P.card := Finset.card_sdiff_add_card_eq_card hP''P
  have hP''card : n' ≤ P''.card := by omega
  obtain ⟨P', hP'P'', hP'card⟩ := Finset.exists_subset_card_eq hP''card
  have hP'P : P' ⊆ P := hP'P''.trans hP''P
  have hP'mem : ∀ p ∈ P', p ∈ P ∧ ∀ j, p ≠ qs j ∧ ¬ ((p : ℤ) ∣ (c : ℤ) * qs j - a) :=
    fun p hp => Finset.mem_filter.1 (hP'P'' hp)
  have hqP' : ∀ j, qs j ∉ P' := by
    intro j hj
    exact (((hP'mem _ hj).2 j).1) rfl
  have hLprime : ∀ r : ℕ, r.Prime → r ∣ L → (r : ℝ) ≤ y := by
    intro r hr hrL
    obtain ⟨p, hp, hrp⟩ := p217a_arith_prime_dvd_lcm P (fun p : ℕ => ((c : ℤ) * p - a).natAbs) r hr hrL
    exact (hPd p hp).2.2.2.1 r
      (Nat.mem_primeFactors.2 ⟨hr, hrp, Int.natAbs_ne_zero.2 (hPpos p hp).ne'⟩)
  have hcopP : ∀ p ∈ P', Nat.Coprime p L' := by
    intro p hp
    obtain ⟨hpP, hpj⟩ := hP'mem p hp
    have hpy := hPy p hpP
    refine hcopr p (hPd p hpP).1 ?_ ?_ ?_
    · intro h
      have h1 := (hbig p hpy).2.1
      have h2 : p ≤ M₀ := Nat.le_of_dvd (by omega) h
      have : (p : ℝ) ≤ M₀ := by exact_mod_cast h2
      linarith
    · intro h
      have := hLprime p (hPd p hpP).1 h
      linarith
    · intro j h
      exact (hpj j).2 (Int.natCast_dvd.2 h)
  have hcopQ : ∀ j, Nat.Coprime (qs j) L' := by
    intro j
    have hyj := hqy j
    refine hcopr (qs j) (hqprime j) ?_ ?_ ?_
    · intro h
      have h1 := (hbig (qs j) hyj).2.1
      have h2 : qs j ≤ M₀ := Nat.le_of_dvd (by omega) h
      have : (qs j : ℝ) ≤ M₀ := by exact_mod_cast h2
      linarith
    · intro h
      have := hLprime _ (hqprime j) h
      linarith
    · intro j' h
      by_cases hjj : j' = j
      · subst hjj
        have h1 : (qs j' : ℤ) ∣ (c : ℤ) * qs j' - a := Int.natCast_dvd.2 h
        have h2 : (qs j' : ℤ) ∣ a := by
          have h4 : (qs j' : ℤ) ∣ (c : ℤ) * qs j' := dvd_mul_left _ _
          have := dvd_sub h4 h1
          simpa using this
        have h3 : (qs j' : ℤ) ≤ |a| := Int.le_of_dvd (abs_pos.2 ha) ((dvd_abs _ _).2 h2)
        have h5 : (qs j' : ℝ) ≤ |(a : ℝ)| := by exact_mod_cast h3
        have := (hbig (qs j') hyj).2.2.2
        linarith
      · exact hqrel j' j hjj (Or.inl (Int.natCast_dvd.2 h))
  have hnatY : ∀ j, (((c : ℤ) * qs j - a).natAbs : ℝ) ≤ Y := by
    intro j
    have h1 : (((c : ℤ) * qs j - a).natAbs : ℝ) = (((c : ℤ) * qs j - a : ℤ) : ℝ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg (hqpos j).le]
    rw [h1]
    exact hqY j
  have hL'D : (L' : ℝ) ≤ D := by
    have h1 : (L' : ℝ) ≤ (M₀ : ℝ) * L * ∏ j, (((c : ℤ) * qs j - a).natAbs : ℝ) := by
      exact_mod_cast hL'le
    have h2 : ∏ j, (((c : ℤ) * qs j - a).natAbs : ℝ) ≤ Y ^ k := by
      calc ∏ j, (((c : ℤ) * qs j - a).natAbs : ℝ) ≤ ∏ _j : Fin k, Y :=
            Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun j _ => hnatY j)
        _ = Y ^ k := by simp
    calc (L' : ℝ) ≤ (M₀ : ℝ) * L * ∏ j, (((c : ℤ) * qs j - a).natAbs : ℝ) := h1
      _ ≤ (M₀ : ℝ) * L * Y ^ k := mul_le_mul_of_nonneg_left h2 (by positivity)
  obtain ⟨g, hgcop, hgdvd⟩ := p217a_arith_g L' u v hL'w.symm
  have hbound := hconc L' hL'0 hL'D P' hP'P hP'card hqP' hcopP hcopQ hL'w g hgcop
  have hr : ∀ r : ℕ, (r ∈ P' ∨ ∃ j, qs j = r) →
      Real.sqrt x < r ∧ (r : ℝ) ≤ x ∧ Int.gcd ((c : ℤ) * r - a) (u * v) = 1 ∧
        (((c : ℤ) * r - a) ∣ (L' : ℤ)) := by
    rintro r (hr | ⟨j, rfl⟩)
    · have hrP := hP'P hr
      refine ⟨(hPd r hrP).2.1, (hPd r hrP).2.2.1, ?_, hdvdP r hrP⟩
      rw [p217a_arith_gcd_natAbs]
      exact (hPd r hrP).2.2.2.2
    · refine ⟨by linarith [hq1 j], by linarith [hq2 j], ?_, hdvdq j⟩
      rw [p217a_arith_gcd_natAbs]
      exact hqgcd j
  exact ⟨P', qs, L', g, hP'card, hqinj, fun p hp => (hPd p (hP'P hp)).1, hqprime, hqP', hr, hML',
    hgdvd, hL'0, (Real.log_le_log hL'R hL'D).trans hlogD, hbound⟩
