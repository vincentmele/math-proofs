/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichael.p186cp_key_at`, Prove2Me theorem e267d558-23b4-51f1-ab1e-26937b2b7178
  https://prove2.me/theorems/e267d558-23b4-51f1-ab1e-26937b2b7178
Submission e3703433-2031-4288-a856-621acf503471 by vincentmele,
  submitted 2026-12-23 04:59 UTC, accepted 2026-12-23 05:02 UTC.
Statement by vincentmele, published 2026-12-23 04:43 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 05:02 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichael_p186cp_key_at`;
  14 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Theorems.Thm_ABCarmichael_p186cp_Kbound
import Theorems.Thm_ABCarmichael_p186cp_final
import Theorems.Thm_ABCarmichael_p186cp_count
import Theorems.Thm_ABCarmichael_p186cp_pairs
import Theorems.Thm_ABCarmichael_p186cp_rel
import Theorems.Thm_ABCarmichael_p186cp_lprime
import Theorems.Thm_ABCarmichael_p186cp_PP
open Real Filter
open scoped Topology

namespace ABCarmichael

private noncomputable def p186_k (e₁ x : ℝ) : ℕ := ⌈3 * (Real.log 1620 + e₁ * Real.log x)⌉₊ + 1

private noncomputable def p186_m (α x : ℝ) : ℕ := ⌈x ^ α * Real.log x⌉₊

private noncomputable def p186_δ (x : ℝ) : ℝ := (Real.log x) ^ (-(1 : ℝ) / 3)

private def p186_Facts (c : ℕ) (a : ℤ) (w M₀ : ℕ) (B₀ α e e₁ C X₀ CL : ℝ) (x : ℝ) : Prop :=
  X₀ ≤ x ∧ 3 ≤ x ∧ 60 ≤ Real.log x ∧
  B₀ + (w : ℝ) + M₀ + c + |(a : ℝ)| + 3 ≤ x ^ α ∧
  (c : ℝ) + |(a : ℝ)| + 1 ≤ Real.sqrt x ∧
  4 * ((c : ℝ) + |(a : ℝ)| + 1) ≤ x ∧
  (p186_k e₁ x : ℝ) ≤ Real.log x ∧
  18 * (Real.log x) ^ 3 * w ≤ x ∧
  (∀ L : ℕ, 1 ≤ L → Real.log L ≤ CL * x ^ α →
    Real.log ((M₀ : ℝ) * L * ((c : ℝ) * x + |(a : ℝ)|) ^ (p186_k e₁ x)) ≤ (CL + 1) * x ^ α) ∧
  (∀ N : ℕ, x ^ (1 - e₁) ≤ N → ∀ D : ℝ, 0 < D → Real.log D ≤ (CL + 1) * x ^ α →
    10 ^ 4 * C * (Nat.totient w : ℝ) *
      (Real.sqrt x * (Real.log x) ^ 2 * Real.log (3 * D * w)) ≤ (1 / 3 : ℝ) ^ 2 * N) ∧
  p186_δ x ≤ 1 / 2 ∧ p186_δ x ≤ e / 12 ∧
  4 ≤ x ^ α * Real.log x ∧
  (p186_k e₁ x : ℝ) ≤ p186_δ x * (x ^ α * Real.log x) ∧
  48 * (p186_k e₁ x : ℝ) ≤ x ^ (1 - e₁) ∧ 8 * (x ^ α * Real.log x) ≤ x ^ (1 - e₁) ∧
  Real.log 8 + (CL + 1) * x ^ α ≤ x ^ α * Real.log x / 4 ∧
  Real.log 8 + (CL + 1) * x ^ α ≤ (p186_δ x) ^ 2 * (x ^ α * Real.log x) / 3 ∧
  (1 - α - e / 2) * Real.log x ≤
    Real.log (x ^ (1 - e₁) / 2 / (2 * (x ^ α * Real.log x))) ∧
  Real.log 2 + (CL + 1) * x ^ α ≤ e / 4 * (x ^ α * Real.log x) * Real.log x

private def p186_EngineProp (C₁ X₀ : ℝ) : Prop :=
    ∀ X : ℝ, X₀ ≤ X →
    ∀ k₀ : ℕ, 1 ≤ k₀ → ∀ A : Set (ZMod k₀), A.Nonempty → (∀ t ∈ A, IsUnit t) →
    ∀ P : Finset ℕ, (∀ p ∈ P, IsAdmissible k₀ A p ∧ Real.sqrt X < p ∧ (p : ℝ) ≤ X) →
    ∀ D : ℝ, X ≤ D →
    10 ^ 4 * C₁ * (Nat.totient k₀ : ℝ) *
        (Real.sqrt X * (Real.log X) ^ 2 * Real.log (3 * D * k₀)) ≤ (1 / 3 : ℝ) ^ 2 * P.card →
    ∀ k : ℕ, 1 ≤ k → 18 * (k : ℝ) ^ 2 * (Nat.totient k₀ : ℝ) * Real.log X ≤ X →
    3 / 2 * (15 * X / ((1 / 3 : ℝ) ^ 2 * P.card * Real.log X)) * (0.71 : ℝ) ^ k ≤ 1 / 8 →
    ∀ rel : ℕ → ℕ → Prop,
      (∀ q q' : ℕ, IsAdmissible k₀ A q → 0.55 * X < q → (q : ℝ) < 0.95 * X →
        IsAdmissible k₀ A q' → 0.55 * X < q' → (q' : ℝ) < 0.95 * X → rel q q' → rel q' q) →
      (∀ q : ℕ, IsAdmissible k₀ A q → 0.55 * X < q → (q : ℝ) < 0.95 * X →
        {q' : ℕ | IsAdmissible k₀ A q' ∧ 0.55 * X < q' ∧ (q' : ℝ) < 0.95 * X ∧
          q' ≠ q ∧ rel q q'}.ncard ≤ 2) →
    ∃ qs : Fin k → ℕ, Function.Injective qs ∧
      (∀ j, IsAdmissible k₀ A (qs j) ∧ 0.55 * X < qs j ∧ (qs j : ℝ) < 0.95 * X) ∧
      (∀ i j, i ≠ j → ¬ rel (qs i) (qs j)) ∧
      ∀ L' : ℕ, 1 ≤ L' → (L' : ℝ) ≤ D →
      ∀ P' : Finset ℕ, P' ⊆ P → (∀ j, qs j ∉ P') →
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 2 →
      (∀ p ∈ P', Nat.Coprime p L') → (∀ j, Nat.Coprime (qs j) L') →
      Real.log (8 * D) ≤
        ρ * (1 - ρ) * ((P'.card : ℝ) - (1 / 3 : ℝ) * P.card - ((P \ P').card : ℝ)) →
      Nat.gcd L' k₀ = 1 →
      ∀ g : ℤ, IsCoprime g (L' : ℤ) →
        3 / (4 * (Nat.totient L' : ℝ)) ≤ subsetProductProb P' qs ρ L' g

private theorem p186_prod_le (x : ℝ) (hx : 1 ≤ x) (P' : Finset ℕ) {k : ℕ} (qs : Fin k → ℕ)
    (hP : ∀ p ∈ P', (p : ℝ) ≤ x) (hq : ∀ j, (qs j : ℝ) ≤ x) (B : Finset ℕ) (hB : B ⊆ P')
    (K : Finset (Fin k)) :
    ((((∏ p ∈ B, p) * ∏ j ∈ K, qs j : ℕ)) : ℝ) ≤ x ^ ((B.card : ℝ) + k) := by
  have h1 : ∏ p ∈ B, (p : ℝ) ≤ x ^ B.card := by
    calc ∏ p ∈ B, (p : ℝ) ≤ ∏ p ∈ B, x :=
          Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun p hp => hP p (hB hp))
      _ = x ^ B.card := by rw [Finset.prod_const]
  have h2 : ∏ j ∈ K, (qs j : ℝ) ≤ x ^ k := by
    calc ∏ j ∈ K, (qs j : ℝ) ≤ ∏ j ∈ K, x :=
          Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun j _ => hq j)
      _ = x ^ K.card := by rw [Finset.prod_const]
      _ ≤ x ^ k := by
        apply pow_le_pow_right₀ hx
        calc K.card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ K
          _ = k := by simp
  push_cast
  calc (∏ p ∈ B, (p : ℝ)) * ∏ j ∈ K, (qs j : ℝ) ≤ x ^ B.card * x ^ k :=
        mul_le_mul h1 h2 (Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _))
          (by positivity)
    _ = x ^ ((B.card : ℝ) + k) := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_add (by linarith)]

private theorem p186_gcd_iff (z : ℤ) (w : ℕ) : Int.gcd z w = 1 ↔ Nat.Coprime z.natAbs w := by
  first
  | exact Iff.rfl
  | simp [Int.gcd, Nat.Coprime]

private theorem p186_gcd_natAbs (z m : ℤ) : Int.gcd z m = Int.gcd z (m.natAbs : ℤ) := by
  first
  | rfl
  | simp [Int.gcd]

private theorem p186_prime_dvd_lcm (P : Finset ℕ) (f : ℕ → ℕ) (r : ℕ) (hr : r.Prime)
    (h : r ∣ P.lcm f) : ∃ p ∈ P, r ∣ f p := by
  have h1 : r ∣ ∏ p ∈ P, f p := h.trans (Finset.lcm_dvd_prod _ _)
  exact (Prime.dvd_finset_prod_iff hr.prime _).1 h1

private theorem p186_supplyP (c : ℕ) (a : ℤ) (w : ℕ) (α x : ℝ) :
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

private theorem p186_unit_int (w : ℕ) (z : ℤ) : IsUnit (z : ZMod w) ↔ Nat.Coprime z.natAbs w := by
  rw [← ZMod.isUnit_iff_coprime]
  rcases Int.natAbs_eq z with h | h
  · conv_lhs => rw [h]
    simp
  · conv_lhs => rw [h]
    simp

private theorem p186_adm_iff (c : ℕ) (a : ℤ) (w : ℕ) (hw : 1 ≤ w) (p : ℕ) (hp : p.Prime)
    (hpw : w < p) :
    IsAdmissible w {t : ZMod w | IsUnit t ∧ IsUnit ((c : ZMod w) * t - (a : ZMod w))} p ↔
      Int.gcd ((c : ℤ) * p - a) w = 1 := by
  have hnd : ¬ p ∣ w := fun h => absurd (Nat.le_of_dvd hw h) (by omega)
  have hu : IsUnit (p : ZMod w) := (ZMod.isUnit_prime_iff_not_dvd hp).2 hnd
  have h2 : IsUnit ((c : ZMod w) * p - a) ↔ Int.gcd ((c : ℤ) * p - a) w = 1 := by
    have := p186_unit_int w ((c : ℤ) * p - a)
    push_cast at this
    exact this.trans (p186_gcd_iff _ _).symm
  unfold IsAdmissible
  constructor
  · rintro ⟨_, _, _, h⟩
    exact h2.1 h
  · intro h
    exact ⟨hp, hnd, hu, h2.2 h⟩

private theorem p186_g (L' : ℕ) (u v : ℤ) (h : Nat.Coprime (u * v).natAbs L') :
    ∃ g : ℤ, IsCoprime g (L' : ℤ) ∧ (L' : ℤ) ∣ v * g - u := by
  have h1 : IsCoprime (u * v) (L' : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    exact (p186_gcd_iff _ _).2 h
  have hu : IsCoprime u (L' : ℤ) := h1.of_mul_left_left
  have hv : IsCoprime v (L' : ℤ) := h1.of_mul_left_right
  obtain ⟨s, t, hst⟩ := hv
  refine ⟨s * u, ?_, ?_⟩
  · exact IsCoprime.mul_left ⟨v, t, by linear_combination hst⟩ hu
  · refine ⟨-(u * t), ?_⟩
    linear_combination u * hst

set_option maxHeartbeats 4000000 in
private theorem p186_key_at (c : ℕ) (hc : 1 ≤ c) (a u v : ℤ) (ha : a ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (M₀ : ℕ) (hM₀ : 1 ≤ M₀) (hM₀uv : Nat.Coprime M₀ (u * v).natAbs) (B₀ : ℝ) (hB₀ : 1 ≤ B₀)
    (α : ℝ) (hα₀ : 0 < α) (hα₁ : α < 1 / 2) (e e₁ C X₀ CL : ℝ) (he : 0 < e) (he₁ : 0 < e₁)
    (he₁8 : e₁ ≤ 1 / 8) (hC : 1 ≤ C) (hCL : 0 ≤ CL)
    (heng : p186_EngineProp C X₀)
    (x : ℝ) (hF : p186_Facts c a (u * v).natAbs M₀ B₀ α e e₁ C X₀ CL x)
    (hsup : x ^ (1 - e₁) ≤ (supplyCount c a (u * v).natAbs α x : ℝ))
    (hlcm : ∀ P : Finset ℕ, (∀ p ∈ P, ((c : ℤ) * p - a) ≠ 0 ∧ (p : ℝ) ≤ x ∧
        ∀ q ∈ ((c : ℤ) * p - a).natAbs.primeFactors, (q : ℝ) ≤ x ^ α) →
      Real.log (P.lcm (fun p : ℕ => ((c : ℤ) * p - a).natAbs) : ℕ) ≤ CL * x ^ α) :
    (x ^ ((1 + 2 * p186_δ x) * (p186_m α x : ℝ))) ^ (1 - α - e) ≤
      ({n : ℕ | Squarefree n ∧ (n : ℝ) ≤ x ^ ((1 + 2 * p186_δ x) * (p186_m α x : ℝ)) ∧
        2 ≤ n.primeFactors.card ∧
        ∀ p ∈ n.primeFactors, B₀ < p ∧ Int.gcd ((c : ℤ) * p - a) (u * v) = 1 ∧
          ((Nat.lcm M₀ ((c : ℤ) * p - a).natAbs : ℕ) : ℤ) ∣ v * n - u}.ncard : ℝ) := by
  classical
  obtain ⟨hX0, hx3, hlam60, hy, hsqrtc, hx4, hk_lam, hF8, hF9, hF10, hδ12, hδe, hyl4, hkδ, h48,
    h8yl, hF16, hF17, hF18, hF19⟩ := hF
  have hw1 : 1 ≤ (u * v).natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.2 (mul_ne_zero hu hv))
  have hx0 : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  have hlam0 : 0 < Real.log x := by linarith
  have hy0 : 0 < x ^ α := Real.rpow_pos_of_pos hx0 _
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hax := abs_nonneg (a : ℝ)
  have hx4' : 4 ≤ x := by linarith
  have hk1' : 1 ≤ p186_k e₁ x := by unfold p186_k; omega
  have hk3' : 3 * (Real.log 1620 + e₁ * Real.log x) ≤ (p186_k e₁ x : ℝ) := by
    have h1 : 3 * (Real.log 1620 + e₁ * Real.log x) ≤
        ((⌈3 * (Real.log 1620 + e₁ * Real.log x)⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
    unfold p186_k
    push_cast
    linarith
  have hm1' : x ^ α * Real.log x ≤ (p186_m α x : ℝ) := Nat.le_ceil _
  have hm2' : (p186_m α x : ℝ) ≤ x ^ α * Real.log x + 1 :=
    (Nat.ceil_lt_add_one (mul_nonneg hy0.le hlam0.le)).le
  set w := (u * v).natAbs with hw
  set lam := Real.log x with hlam
  set y := x ^ α with hyd
  set k := p186_k e₁ x with hkd
  set m := p186_m α x with hmd
  set δ := p186_δ x with hδd
  have hδ0 : 0 < δ := Real.rpow_pos_of_pos hlam0 _
  have hysq : y < Real.sqrt x := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_lt_rpow_of_exponent_lt hx1 hα₁
  have hsq055 : Real.sqrt x ≤ 0.55 * x := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have h4x := mul_le_mul_of_nonneg_left hx4' hx0.le
    have e55 : (0.55 * x) ^ 2 = 0.3025 * (x * x) := by ring
    rw [e55]
    linarith
  have hw0 : (0 : ℝ) < w := by exact_mod_cast hw1
  have hM0R : (1 : ℝ) ≤ M₀ := by exact_mod_cast hM₀
  have hbig : ∀ r : ℕ, y < r → B₀ < r ∧ (w : ℝ) < r ∧ (M₀ : ℝ) < r ∧ (c : ℝ) < r ∧
      |(a : ℝ)| < r := by
    intro r hr
    have : (0 : ℝ) ≤ w := hw0.le
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hposof : ∀ r : ℕ, |(a : ℝ)| < r → (0 : ℤ) < (c : ℤ) * r - a := by
    intro r hr
    have h1 : (r : ℝ) ≤ (c : ℝ) * r := by
      have := mul_le_mul_of_nonneg_right hc1 (by positivity : (0 : ℝ) ≤ r)
      linarith
    have h2 := le_abs_self (a : ℝ)
    have h3 : (0 : ℝ) < (c : ℝ) * r - a := by linarith
    exact_mod_cast h3
  -- the supply
  obtain ⟨P, hPcard, hPmem⟩ := p186_supplyP c a w α x
  have hN : x ^ (1 - e₁) ≤ (P.card : ℝ) := by rw [hPcard]; exact hsup
  have hN1 : (1 : ℝ) ≤ P.card := by
    have : (1 : ℝ) ≤ x ^ (1 - e₁) := Real.one_le_rpow hx1.le (by linarith)
    linarith
  have hPd : ∀ p ∈ P, p.Prime ∧ Real.sqrt x < p ∧ (p : ℝ) ≤ x ∧
      (∀ q ∈ ((c : ℤ) * p - a).natAbs.primeFactors, (q : ℝ) ≤ y) ∧
      Int.gcd ((c : ℤ) * p - a) w = 1 := fun p hp => (hPmem p).1 hp
  have hPy : ∀ p ∈ P, y < p := fun p hp => lt_trans hysq (hPd p hp).2.1
  have hPpos : ∀ p ∈ P, (0 : ℤ) < (c : ℤ) * p - a := fun p hp =>
    hposof p (hbig p (hPy p hp)).2.2.2.2
  -- admissibility
  set A : Set (ZMod w) := {t : ZMod w | IsUnit t ∧ IsUnit ((c : ZMod w) * t - (a : ZMod w))}
    with hA
  have hAu : ∀ t ∈ A, IsUnit t := fun t ht => ht.1
  have hPadm : ∀ p ∈ P, IsAdmissible w A p ∧ Real.sqrt x < p ∧ (p : ℝ) ≤ x := by
    intro p hp
    obtain ⟨hpp, hsp, hpx, hsm, hg⟩ := hPd p hp
    have hwp : w < p := by exact_mod_cast (hbig p (hPy p hp)).2.1
    exact ⟨(p186_adm_iff c a w hw1 p hpp hwp).2 hg, hsp, hpx⟩
  have hAne : A.Nonempty := by
    have : P.Nonempty := by
      rw [← Finset.card_pos]; exact_mod_cast (by linarith : (0 : ℝ) < P.card)
    obtain ⟨p, hp⟩ := this
    exact ⟨(p : ZMod w), ((hPadm p hp).1).2.2⟩
  -- L, D, k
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
  have hk1 : 1 ≤ k := hk1'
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
  have hNle : x ^ (1 - e₁) ≤ ((P.card : ℕ) : ℝ) := hN
  have hhyp := hF10 P.card hN D hD0 hlogD
  have hφw : (Nat.totient w : ℝ) ≤ w := by exact_mod_cast Nat.totient_le w
  have hE6 : 18 * (k : ℝ) ^ 2 * (Nat.totient w : ℝ) * lam ≤ x := by
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have hk2 : (k : ℝ) ^ 2 ≤ lam ^ 2 := pow_le_pow_left₀ hk0 hk_lam 2
    calc 18 * (k : ℝ) ^ 2 * (Nat.totient w : ℝ) * lam ≤ 18 * lam ^ 2 * (w : ℝ) * lam := by
          gcongr
      _ = 18 * lam ^ 3 * w := by ring
      _ ≤ x := hF8
  have hk3 : 3 * (Real.log 1620 + e₁ * lam) ≤ k := hk3'
  have hE7 := p186cp_Kbound x e₁ hx1 (by linarith) he₁ P.card hN k hk3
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
      have e3 := mul_nonneg (show (0 : ℝ) ≤ c by positivity) hx0.le
      first | linarith [e1, e2, e3] | nlinarith [e1, e2, e3]
    · linarith
    · linarith
    · intro r hr
      exact ⟨hr.1.1, hr.2.1, hr.2.2.1, hr.2.2.2.2⟩
  obtain ⟨qs, hqinj, hqprops, hqrel, hconc⟩ := heng x hX0 w hw1 A hAne hAu P hPadm D hxD hhyp k hk1
    hE6 hE7 rel hsymm hcardrel
  obtain ⟨hqadm, hq1, hq2⟩ : (∀ j, IsAdmissible w A (qs j)) ∧ (∀ j, 0.55 * x < qs j) ∧
      (∀ j, (qs j : ℝ) < 0.95 * x) :=
    ⟨fun j => (hqprops j).1, fun j => (hqprops j).2.1, fun j => (hqprops j).2.2⟩
  have hqy : ∀ j, y < qs j := fun j => by
    have := hq1 j
    linarith
  have hqprime : ∀ j, (qs j).Prime := fun j => (hqadm j).1
  have hqgcd : ∀ j, Int.gcd ((c : ℤ) * qs j - a) w = 1 := fun j => by
    have hwq : w < qs j := by exact_mod_cast (hbig (qs j) (hqy j)).2.1
    exact (p186_adm_iff c a w hw1 (qs j) (hqprime j) hwq).1 (hqadm j)
  have hqpos : ∀ j, (0 : ℤ) < (c : ℤ) * qs j - a := fun j =>
    hposof (qs j) (hbig (qs j) (hqy j)).2.2.2.2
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
    fun p hp => ⟨(hPpos p hp).ne', (p186_gcd_iff _ _).1 (hPd p hp).2.2.2.2⟩
  have hqcop : ∀ j, ((c : ℤ) * qs j - a) ≠ 0 ∧ Nat.Coprime ((c : ℤ) * qs j - a).natAbs w :=
    fun j => ⟨(hqpos j).ne', (p186_gcd_iff _ _).1 (hqgcd j)⟩
  obtain ⟨hL'0, hL'w, hML', hdvdP, hdvdq, hL'le, hcopr⟩ :=
    p186cp_lprime c a w M₀ hM₀ hM₀uv P qs hPcop hqcop L L' hL hL'd
  have hL'R : (0 : ℝ) < L' := by exact_mod_cast hL'0
  -- the set P'
  set P' := P.filter (fun p => ∀ j, p ≠ qs j ∧ ¬ ((p : ℤ) ∣ (c : ℤ) * qs j - a)) with hP'd
  have hP'P : P' ⊆ P := Finset.filter_subset _ _
  have hqP' : ∀ j, qs j ∉ P' := by
    intro j hj
    exact (((Finset.mem_filter.1 hj).2 j).1) rfl
  have hP'mem : ∀ p ∈ P', p ∈ P ∧ ∀ j, p ≠ qs j ∧ ¬ ((p : ℤ) ∣ (c : ℤ) * qs j - a) :=
    fun p hp => Finset.mem_filter.1 hp
  have hLprime : ∀ r : ℕ, r.Prime → r ∣ L → (r : ℝ) ≤ y := by
    intro r hr hrL
    obtain ⟨p, hp, hrp⟩ := p186_prime_dvd_lcm P (fun p : ℕ => ((c : ℤ) * p - a).natAbs) r hr hrL
    exact (hPd p hp).2.2.2.1 r
      (Nat.mem_primeFactors.2 ⟨hr, hrp, Int.natAbs_ne_zero.2 (hPpos p hp).ne'⟩)
  have hcopP : ∀ p ∈ P', Nat.Coprime p L' := by
    intro p hp
    obtain ⟨hpP, hpj⟩ := hP'mem p hp
    have hpy := hPy p hpP
    refine hcopr p (hPd p hpP).1 ?_ ?_ ?_
    · intro h
      have h1 := (hbig p hpy).2.2.1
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
      have h1 := (hbig (qs j) hyj).2.2.1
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
        have := (hbig (qs j') hyj).2.2.2.2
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
  -- cardinalities
  have hPP : (P \ P').card ≤ 4 * k :=
    p186cp_PP c a x hx1 P qs (fun p hp => (hPd p hp).1) (fun p hp => (hPd p hp).2.1)
      (fun j => ⟨hqpos j, hq32 j⟩)
  set n' := P'.card with hn'
  have hsum : (P \ P').card + n' = P.card := Finset.card_sdiff_add_card_eq_card hP'P
  have hsR : ((P \ P').card : ℝ) ≤ 4 * k := by exact_mod_cast hPP
  have hsumR : ((P \ P').card : ℝ) + n' = P.card := by exact_mod_cast hsum
  have h48N : 48 * (k : ℝ) ≤ P.card := le_trans h48 hN
  have hn'ge : (P.card : ℝ) / 2 ≤ n' := by linarith
  have hn'N : (n' : ℝ) ≤ P.card := by
    have : (0 : ℝ) ≤ ((P \ P').card : ℝ) := Nat.cast_nonneg _
    linarith
  have hm1 : y * lam ≤ (m : ℝ) := hm1'
  have hm2 : (m : ℝ) ≤ y * lam + 1 := hm2'
  have hmpos : (0 : ℝ) < m := by linarith
  have hm0 : 0 < m := by exact_mod_cast hmpos
  have h2mn : 2 * (m : ℝ) ≤ n' := by
    have h8 : 8 * (y * lam) ≤ P.card := le_trans h8yl hN
    linarith
  have hn'pos : (0 : ℝ) < n' := by linarith
  set ρ : ℝ := (m : ℝ) / n' with hρd
  have hρ0 : 0 < ρ := div_pos hmpos hn'pos
  have hn'ne : (n' : ℝ) ≠ 0 := hn'pos.ne'
  have hρn : ρ * n' = m := by rw [hρd]; field_simp
  have hρhalf : ρ ≤ 1 / 2 := by
    rw [hρd, div_le_iff₀ hn'pos]; linarith
  have hmn : m ≤ n' := by
    have : (m : ℝ) ≤ n' := by linarith
    exact_mod_cast this
  -- the decay hypothesis
  have hdec : Real.log (8 * D) ≤
      ρ * (1 - ρ) * ((n' : ℝ) - (1 / 3 : ℝ) * P.card - ((P \ P').card : ℝ)) := by
    have hQ : (P.card : ℝ) / 2 ≤ (n' : ℝ) - (1 / 3 : ℝ) * P.card - ((P \ P').card : ℝ) := by
      linarith
    have h0 : 0 ≤ ρ * (1 - ρ) := mul_nonneg hρ0.le (by linarith)
    have h1 : ρ / 2 ≤ ρ * (1 - ρ) := by
      have := mul_nonneg hρ0.le (sub_nonneg.2 hρhalf)
      calc ρ / 2 = ρ * (1 - ρ) - ρ * (1 / 2 - ρ) := by ring
        _ ≤ ρ * (1 - ρ) := by linarith
    have h2 : ρ / 2 * ((P.card : ℝ) / 2) ≤
        ρ * (1 - ρ) * ((n' : ℝ) - (1 / 3 : ℝ) * P.card - ((P \ P').card : ℝ)) :=
      mul_le_mul h1 hQ (div_nonneg (Nat.cast_nonneg _) (by norm_num)) h0
    have h3 : (m : ℝ) / 4 ≤ ρ / 2 * ((P.card : ℝ) / 2) := by
      have h6 : ρ * n' ≤ ρ * P.card := mul_le_mul_of_nonneg_left hn'N hρ0.le
      have h5 : (m : ℝ) ≤ ρ * P.card := by rw [← hρn]; exact h6
      calc (m : ℝ) / 4 ≤ (ρ * P.card) / 4 := div_le_div_of_nonneg_right h5 (by norm_num)
        _ = ρ / 2 * ((P.card : ℝ) / 2) := by ring
    have h4 : Real.log (8 * D) = Real.log 8 + Real.log D :=
      Real.log_mul (by norm_num) hD0.ne'
    have h5 : Real.log 8 + Real.log D ≤ (m : ℝ) / 4 := by
      have := hF16
      linarith
    linarith
  have hprob := hconc L' hL'0 hL'D P' hP'P hqP' ρ hρ0 hρhalf hcopP hcopQ hdec hL'w
  obtain ⟨g, hgcop, hgdvd⟩ := p186_g L' u v hL'w.symm
  have hprob' : 3 / (4 * (L' : ℝ)) ≤ subsetProductProb P' qs ρ L' g := by
    refine le_trans ?_ (hprob g hgcop)
    have hφ : (Nat.totient L' : ℝ) ≤ L' := by exact_mod_cast Nat.totient_le L'
    have hφ0 : (0 : ℝ) < Nat.totient L' := by exact_mod_cast Nat.totient_pos.2 hL'0
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    first | linarith | nlinarith
  have hδ1 : δ < 1 := by linarith
  have hch : 8 * (L' : ℝ) * Real.exp (-(δ ^ 2 * m / 3)) ≤ 1 := by
    have h1 : Real.log 8 + Real.log D ≤ δ ^ 2 * m / 3 := by
      have : δ ^ 2 * (y * lam) / 3 ≤ δ ^ 2 * m / 3 := by
        have := mul_le_mul_of_nonneg_left hm1 (sq_nonneg δ)
        linarith
      linarith [hF17, hlogD]
    have h2 : 8 * (L' : ℝ) ≤ Real.exp (δ ^ 2 * m / 3) := by
      calc 8 * (L' : ℝ) ≤ 8 * D := by linarith
        _ = Real.exp (Real.log 8 + Real.log D) := by
            rw [Real.exp_add, Real.exp_log (by norm_num), Real.exp_log hD0]
        _ ≤ _ := Real.exp_le_exp.2 h1
    calc 8 * (L' : ℝ) * Real.exp (-(δ ^ 2 * m / 3))
        ≤ Real.exp (δ ^ 2 * m / 3) * Real.exp (-(δ ^ 2 * m / 3)) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have hcount := p186cp_count P' qs m hm0 hmn δ hδ0 hδ1.le L' hL'0 g hprob' hch
  -- the pairs give elements of the set
  have hr : ∀ r : ℕ, (r ∈ P' ∨ ∃ j, qs j = r) →
      B₀ < r ∧ Int.gcd ((c : ℤ) * r - a) (u * v) = 1 ∧ (((c : ℤ) * r - a) ∣ (L' : ℤ)) := by
    rintro r (hr | ⟨j, rfl⟩)
    · have hrP := hP'P hr
      refine ⟨(hbig r (hPy r hrP)).1, ?_, hdvdP r hrP⟩
      rw [p186_gcd_natAbs]
      exact (hPd r hrP).2.2.2.2
    · refine ⟨(hbig (qs j) (hqy j)).1, ?_, hdvdq j⟩
      rw [p186_gcd_natAbs]
      exact hqgcd j
  have hkδm : (k : ℝ) ≤ δ * m := by
    have := mul_le_mul_of_nonneg_left hm1 hδ0.le
    linarith
  have hmr : 2 ≤ (1 - δ) * (m : ℝ) := by
    have h4 : (4 : ℝ) ≤ m := by linarith
    first | linarith [mul_nonneg (sub_nonneg.2 hδ12) hmpos.le] | nlinarith [mul_nonneg (sub_nonneg.2 hδ12) hmpos.le]
  have hpairs := p186cp_pairs c a u v M₀ B₀ P' qs hqinj L' g
    (x ^ ((1 + 2 * δ) * (m : ℝ))) (fun p hp => (hPd p (hP'P hp)).1) hqprime hqP' hr hML' hgdvd
    ((P'.powerset ×ˢ (Finset.univ : Finset (Fin k)).powerset).filter
        (fun BK : Finset ℕ × Finset (Fin k) =>
          ((((∏ p ∈ BK.1, p) * ∏ j ∈ BK.2, qs j : ℕ)) : ZMod L') = (g : ZMod L') ∧
          (1 - δ) * m ≤ (BK.1.card : ℝ) ∧ (BK.1.card : ℝ) ≤ (1 + δ) * m)) (by
      intro BK hBK
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hBK
      obtain ⟨⟨hB, -⟩, hmod, hlo, hhi⟩ := hBK
      refine ⟨hB, ?_, hmod, ?_⟩
      · have : (2 : ℝ) ≤ BK.1.card := le_trans hmr hlo
        exact_mod_cast this
      · refine (p186_prod_le x hx1.le P' qs (fun p hp => (hPd p (hP'P hp)).2.2.1)
          (fun j => by have := hq2 j; linarith) BK.1 hB BK.2).trans ?_
        apply Real.rpow_le_rpow_of_exponent_le hx1.le
        linarith)
  -- the final numerical inequality
  have hq : (1 - α - e / 2) * lam ≤ Real.log ((n' : ℝ) / m) := by
    refine hF18.trans (Real.log_le_log (by positivity) ?_)
    rw [div_le_div_iff₀ (by positivity) hmpos]
    have h1 : x ^ (1 - e₁) / 2 ≤ n' := by linarith
    have h2 : (m : ℝ) ≤ 2 * (y * lam) := by
      have : (1 : ℝ) ≤ y * lam := by linarith
      linarith
    exact mul_le_mul h1 h2 hmpos.le (by linarith)
  have hDlog : Real.log (2 * D) ≤ e / 4 * m * lam := by
    rw [Real.log_mul (by norm_num) hD0.ne']
    have hlog2 := hF19
    have : e / 4 * (y * lam) * lam ≤ e / 4 * m * lam := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm1 (by linarith : 0 ≤ e / 4))
        hlam0.le
      linarith
    linarith [hlogD]
  have hfin := p186cp_final x α e δ m n' L' D k hx1 he hα₀.le hmpos hδ0 hδ1 hδe
    hn'pos hq hL'R hL'D hDlog
  calc (x ^ ((1 + 2 * δ) * (m : ℝ))) ^ (1 - α - e)
      ≤ (2 : ℝ) ^ k / (2 * (L' : ℝ)) * ((n' : ℝ) / m) ^ ((1 - δ) * m) := hfin
    _ ≤ _ := hcount
    _ ≤ _ := hpairs

end ABCarmichael

open ABCarmichael

theorem _root_.P2MRelease.sol_ABCarmichael_p186cp_key_at (c : ℕ) (hc : 1 ≤ c) (a u v : ℤ) (ha : a ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (M₀ : ℕ) (hM₀ : 1 ≤ M₀) (hM₀uv : Nat.Coprime M₀ (u * v).natAbs) (B₀ : ℝ) (hB₀ : 1 ≤ B₀)
    (α : ℝ) (hα₀ : 0 < α) (hα₁ : α < 1 / 2) (e e₁ C X₀ CL : ℝ) (he : 0 < e) (he₁ : 0 < e₁)
    (he₁8 : e₁ ≤ 1 / 8) (hC : 1 ≤ C) (hCL : 0 ≤ CL)
    (heng : (∀ X : ℝ, X₀ ≤ X →
    ∀ k₀ : ℕ, 1 ≤ k₀ → ∀ A : Set (ZMod k₀), A.Nonempty → (∀ t ∈ A, IsUnit t) →
    ∀ P : Finset ℕ, (∀ p ∈ P, IsAdmissible k₀ A p ∧ Real.sqrt X < p ∧ (p : ℝ) ≤ X) →
    ∀ D : ℝ, X ≤ D →
    10 ^ 4 * C * (Nat.totient k₀ : ℝ) *
        (Real.sqrt X * (Real.log X) ^ 2 * Real.log (3 * D * k₀)) ≤ (1 / 3 : ℝ) ^ 2 * P.card →
    ∀ k : ℕ, 1 ≤ k → 18 * (k : ℝ) ^ 2 * (Nat.totient k₀ : ℝ) * Real.log X ≤ X →
    3 / 2 * (15 * X / ((1 / 3 : ℝ) ^ 2 * P.card * Real.log X)) * (0.71 : ℝ) ^ k ≤ 1 / 8 →
    ∀ rel : ℕ → ℕ → Prop,
      (∀ q q' : ℕ, IsAdmissible k₀ A q → 0.55 * X < q → (q : ℝ) < 0.95 * X →
        IsAdmissible k₀ A q' → 0.55 * X < q' → (q' : ℝ) < 0.95 * X → rel q q' → rel q' q) →
      (∀ q : ℕ, IsAdmissible k₀ A q → 0.55 * X < q → (q : ℝ) < 0.95 * X →
        {q' : ℕ | IsAdmissible k₀ A q' ∧ 0.55 * X < q' ∧ (q' : ℝ) < 0.95 * X ∧
          q' ≠ q ∧ rel q q'}.ncard ≤ 2) →
    ∃ qs : Fin k → ℕ, Function.Injective qs ∧
      (∀ j, IsAdmissible k₀ A (qs j) ∧ 0.55 * X < qs j ∧ (qs j : ℝ) < 0.95 * X) ∧
      (∀ i j, i ≠ j → ¬ rel (qs i) (qs j)) ∧
      ∀ L' : ℕ, 1 ≤ L' → (L' : ℝ) ≤ D →
      ∀ P' : Finset ℕ, P' ⊆ P → (∀ j, qs j ∉ P') →
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 2 →
      (∀ p ∈ P', Nat.Coprime p L') → (∀ j, Nat.Coprime (qs j) L') →
      Real.log (8 * D) ≤
        ρ * (1 - ρ) * ((P'.card : ℝ) - (1 / 3 : ℝ) * P.card - ((P \ P').card : ℝ)) →
      Nat.gcd L' k₀ = 1 →
      ∀ g : ℤ, IsCoprime g (L' : ℤ) →
        3 / (4 * (Nat.totient L' : ℝ)) ≤ subsetProductProb P' qs ρ L' g))
    (x : ℝ) (hF : (X₀ ≤ x ∧ 3 ≤ x ∧ 60 ≤ Real.log x ∧
  B₀ + ((u * v).natAbs : ℝ) + M₀ + c + |(a : ℝ)| + 3 ≤ x ^ α ∧
  (c : ℝ) + |(a : ℝ)| + 1 ≤ Real.sqrt x ∧
  4 * ((c : ℝ) + |(a : ℝ)| + 1) ≤ x ∧
  ((⌈3 * (Real.log 1620 + e₁ * Real.log x)⌉₊ + 1 : ℕ) : ℝ) ≤ Real.log x ∧
  18 * (Real.log x) ^ 3 * (u * v).natAbs ≤ x ∧
  (∀ L : ℕ, 1 ≤ L → Real.log L ≤ CL * x ^ α →
    Real.log ((M₀ : ℝ) * L * ((c : ℝ) * x + |(a : ℝ)|) ^ ((⌈3 * (Real.log 1620 + e₁ * Real.log x)⌉₊ + 1))) ≤ (CL + 1) * x ^ α) ∧
  (∀ N : ℕ, x ^ (1 - e₁) ≤ N → ∀ D : ℝ, 0 < D → Real.log D ≤ (CL + 1) * x ^ α →
    10 ^ 4 * C * (Nat.totient (u * v).natAbs : ℝ) *
      (Real.sqrt x * (Real.log x) ^ 2 * Real.log (3 * D * (u * v).natAbs)) ≤ (1 / 3 : ℝ) ^ 2 * N) ∧
  ((Real.log x) ^ (-(1 : ℝ) / 3)) ≤ 1 / 2 ∧ ((Real.log x) ^ (-(1 : ℝ) / 3)) ≤ e / 12 ∧
  4 ≤ x ^ α * Real.log x ∧
  ((⌈3 * (Real.log 1620 + e₁ * Real.log x)⌉₊ + 1 : ℕ) : ℝ) ≤ ((Real.log x) ^ (-(1 : ℝ) / 3)) * (x ^ α * Real.log x) ∧
  48 * ((⌈3 * (Real.log 1620 + e₁ * Real.log x)⌉₊ + 1 : ℕ) : ℝ) ≤ x ^ (1 - e₁) ∧ 8 * (x ^ α * Real.log x) ≤ x ^ (1 - e₁) ∧
  Real.log 8 + (CL + 1) * x ^ α ≤ x ^ α * Real.log x / 4 ∧
  Real.log 8 + (CL + 1) * x ^ α ≤ (((Real.log x) ^ (-(1 : ℝ) / 3))) ^ 2 * (x ^ α * Real.log x) / 3 ∧
  (1 - α - e / 2) * Real.log x ≤
    Real.log (x ^ (1 - e₁) / 2 / (2 * (x ^ α * Real.log x))) ∧
  Real.log 2 + (CL + 1) * x ^ α ≤ e / 4 * (x ^ α * Real.log x) * Real.log x))
    (hsup : x ^ (1 - e₁) ≤ (supplyCount c a (u * v).natAbs α x : ℝ))
    (hlcm : ∀ P : Finset ℕ, (∀ p ∈ P, ((c : ℤ) * p - a) ≠ 0 ∧ (p : ℝ) ≤ x ∧
        ∀ q ∈ ((c : ℤ) * p - a).natAbs.primeFactors, (q : ℝ) ≤ x ^ α) →
      Real.log (P.lcm (fun p : ℕ => ((c : ℤ) * p - a).natAbs) : ℕ) ≤ CL * x ^ α) :
    (x ^ ((1 + 2 * ((Real.log x) ^ (-(1 : ℝ) / 3))) * (⌈x ^ α * Real.log x⌉₊ : ℝ))) ^ (1 - α - e) ≤
      ({n : ℕ | Squarefree n ∧ (n : ℝ) ≤ x ^ ((1 + 2 * ((Real.log x) ^ (-(1 : ℝ) / 3))) * (⌈x ^ α * Real.log x⌉₊ : ℝ)) ∧
        2 ≤ n.primeFactors.card ∧
        ∀ p ∈ n.primeFactors, B₀ < p ∧ Int.gcd ((c : ℤ) * p - a) (u * v) = 1 ∧
          ((Nat.lcm M₀ ((c : ℤ) * p - a).natAbs : ℕ) : ℤ) ∣ v * n - u}.ncard : ℝ) :=
  p186_key_at c hc a u v ha hu hv M₀ hM₀ hM₀uv B₀ hB₀ α hα₀ hα₁ e e₁ C X₀ CL he he₁ he₁8 hC hCL heng x hF hsup hlcm
