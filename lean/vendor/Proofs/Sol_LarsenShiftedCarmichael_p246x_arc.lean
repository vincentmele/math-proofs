/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246x_arc`, Prove2Me theorem ded67b7e-ad1d-5036-ba4b-5a1ec25167ff
  https://prove2.me/theorems/ded67b7e-ad1d-5036-ba4b-5a1ec25167ff
Submission dab9f7c3-1027-4087-93b3-9da6a82aadcf by vincentmele,
  submitted 2026-12-30 00:36 UTC, accepted 2026-12-30 00:36 UTC.
Statement by vincentmele, published 2026-12-30 00:32 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 00:36 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246x_arc`;
  7 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

/-!
Characters of a finite abelian group `G` with values in `ℂ`. Let `V = ψ(G)` and `r = |V|`.
(i) Multiplication by `ψ g` permutes `V`, so `∏_{v ∈ V} v = ψ(g)^r ∏_{v ∈ V} v` and `ψ(g)^r = 1`.
(ii) Each fibre `ψ⁻¹(ψ g₀)` is `g₀ · ker ψ`, so `|G| = r |ker ψ|`.
(iii) If every value is an `N`-th root of unity then `V` lies among the at most `N` roots of `X^N - 1`.
(iv) Membership in the arc set `A = {g : ψ g = e^{iφ}, |φ| ≤ θ}` depends only on `ψ g`, so `|A| = |ψ(A)| |ker ψ|`;
for `θ < π` a value `v ∈ ψ(A)` has `arg v ∈ [-θ, θ]` and `r arg v ∈ 2π ℤ`, so `v ↦ r arg v / 2π` maps `ψ(A)`
injectively into the integers of `[-rθ/2π, rθ/2π]`, and `|ψ(A)| ≤ rθ/π + 1`; for `θ ≥ π`, `|ψ(A)| ≤ r ≤ rθ/π`.
-/

open LarsenShiftedCarmichael Finset

namespace P246xArc

private lemma ne_zero {G : Type} [CommGroup G] (ψ : G →* ℂ) (g : G) : ψ g ≠ 0 := by
  intro h
  have : ψ g * ψ g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  rw [h, zero_mul] at this
  exact zero_ne_one this

private lemma pow_card_image {G : Type} [CommGroup G] [Fintype G] [DecidableEq ℂ] (ψ : G →* ℂ) (g : G) :
    ψ g ^ (univ.image ψ).card = 1 := by
  set V := univ.image ψ with hV
  have hinj : Set.InjOn (fun v => ψ g * v) (V : Set ℂ) := by
    intro v _ w _ h
    exact mul_left_cancel₀ (ne_zero ψ g) h
  have himg : V.image (fun v => ψ g * v) = V := by
    apply eq_of_subset_of_card_le
    · intro w hw
      rw [mem_image] at hw
      obtain ⟨v, hv, rfl⟩ := hw
      rw [hV, mem_image] at hv
      obtain ⟨h, _, rfl⟩ := hv
      rw [hV, mem_image]
      exact ⟨g * h, mem_univ _, by rw [map_mul]⟩
    · rw [card_image_of_injOn hinj]
  have hprod : ∏ v ∈ V, v = ψ g ^ V.card * ∏ v ∈ V, v := by
    calc ∏ v ∈ V, v = ∏ v ∈ V.image (fun v => ψ g * v), v := by rw [himg]
      _ = ∏ v ∈ V, (ψ g * v) := prod_image (fun x hx y hy h => hinj hx hy h)
      _ = ψ g ^ V.card * ∏ v ∈ V, v := by rw [prod_mul_distrib, prod_const]
  have hne : ∏ v ∈ V, v ≠ 0 := by
    rw [prod_ne_zero_iff]
    intro v hv
    rw [hV, mem_image] at hv
    obtain ⟨h, _, rfl⟩ := hv
    exact ne_zero ψ h
  have := hprod
  nth_rewrite 1 [← one_mul (∏ v ∈ V, v)] at this
  exact (mul_right_cancel₀ hne this).symm

private lemma fiber_card {G : Type} [CommGroup G] [Fintype G] [DecidableEq ℂ] (ψ : G →* ℂ) (g₀ : G) :
    (univ.filter fun g : G => ψ g = ψ g₀).card = (univ.filter fun g : G => ψ g = 1).card := by
  apply card_nbij' (fun g => g₀⁻¹ * g) (fun h => g₀ * h)
  · intro g hg
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hg ⊢
    rw [map_mul, hg, ← map_mul, inv_mul_cancel, map_one]
  · intro h hh
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hh ⊢
    rw [map_mul, hh, mul_one]
  · intro g _; simp
  · intro h _; simp

private lemma card_eq {G : Type} [CommGroup G] [Fintype G] [DecidableEq ℂ] (ψ : G →* ℂ) :
    (univ.filter fun g : G => ψ g = 1).card * (univ.image ψ).card = Fintype.card G := by
  have h := card_eq_sum_card_image ψ (univ : Finset G)
  rw [card_univ] at h
  rw [h]
  have : ∀ v ∈ univ.image ψ, (univ.filter fun g : G => ψ g = v).card =
      (univ.filter fun g : G => ψ g = 1).card := by
    intro v hv
    rw [mem_image] at hv
    obtain ⟨g₀, _, rfl⟩ := hv
    exact fiber_card ψ g₀
  rw [sum_congr rfl this, sum_const, smul_eq_mul, mul_comm]

private lemma card_le_of_pow {G : Type} [CommGroup G] [Fintype G] [DecidableEq ℂ] (ψ : G →* ℂ) (N : ℕ) (hN : 0 < N)
    (hpow : ∀ g : G, ψ g ^ N = 1) : (univ.image ψ).card ≤ N := by
  have hsub : univ.image ψ ⊆ (Polynomial.nthRoots N (1 : ℂ)).toFinset := by
    intro v hv
    rw [mem_image] at hv
    obtain ⟨g, _, rfl⟩ := hv
    rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots hN]
    exact hpow g
  calc (univ.image ψ).card ≤ (Polynomial.nthRoots N (1 : ℂ)).toFinset.card := card_le_card hsub
    _ ≤ Multiset.card (Polynomial.nthRoots N (1 : ℂ)) := Multiset.toFinset_card_le _
    _ ≤ N := Polynomial.card_nthRoots N 1

/-- For `|φ| ≤ θ < π`, `arg (exp (φ i)) = φ`. -/
private lemma arg_exp (φ : ℝ) (h1 : -Real.pi < φ) (h2 : φ ≤ Real.pi) : Complex.arg (Complex.exp (φ * Complex.I)) = φ := by
  rw [Complex.exp_mul_I]
  exact Complex.arg_cos_add_sin_mul_I ⟨h1, h2⟩

/-- The number of values in the arc. -/
private lemma card_arc_values {G : Type} [CommGroup G] [Fintype G] [DecidableEq ℂ] (ψ : G →* ℂ) (θ : ℝ)
    (hθ : 0 ≤ θ) (W : Finset ℂ) (hWV : W ⊆ univ.image ψ)
    (hW : ∀ v ∈ W, ∃ φ : ℝ, |φ| ≤ θ ∧ v = Complex.exp (φ * Complex.I)) :
    (W.card : ℝ) ≤ ((univ.image ψ).card : ℝ) * θ / Real.pi + 1 := by
  set r := (univ.image ψ).card with hr
  have hpi := Real.pi_pos
  rcases le_or_gt Real.pi θ with hθpi | hθpi
  · have h1 : (W.card : ℝ) ≤ r := by exact_mod_cast card_le_card hWV
    have h2 : (r : ℝ) ≤ r * θ / Real.pi := by
      rw [le_div_iff₀ hpi]; exact mul_le_mul_of_nonneg_left hθpi (Nat.cast_nonneg r)
    linarith
  -- θ < π
  have hrpos : 0 < r := by
    rw [hr, card_pos]; exact ⟨ψ 1, mem_image_of_mem _ (mem_univ _)⟩
  set t := (r : ℝ) * θ / (2 * Real.pi) with ht
  have ht0 : 0 ≤ t := by positivity
  -- each value in W: arg v ∈ [-θ, θ] and r arg v = 2π j
  have hval : ∀ v ∈ W, ‖v‖ = 1 ∧ |Complex.arg v| ≤ θ ∧
      ∃ j : ℤ, (r : ℝ) * Complex.arg v = j * (2 * Real.pi) := by
    intro v hv
    obtain ⟨φ, hφ, hvφ⟩ := hW v hv
    have hφ1 : -Real.pi < φ := by linarith [neg_abs_le φ]
    have hφ2 : φ ≤ Real.pi := by linarith [le_abs_self φ]
    have harg : Complex.arg v = φ := by rw [hvφ]; exact arg_exp φ hφ1 hφ2
    have hnorm : ‖v‖ = 1 := by rw [hvφ, Complex.norm_exp_ofReal_mul_I]
    refine ⟨hnorm, by rw [harg]; exact hφ, ?_⟩
    have hvV := hWV hv
    rw [mem_image] at hvV
    obtain ⟨g, _, hg⟩ := hvV
    have hpow : v ^ r = 1 := by rw [← hg]; exact pow_card_image ψ g
    have hexp : Complex.exp (((r : ℝ) * φ : ℝ) * Complex.I) = 1 := by
      rw [← hpow, hvφ, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    obtain ⟨j, hj⟩ := Complex.exp_eq_one_iff.mp hexp
    refine ⟨j, ?_⟩
    rw [harg]
    have h3 : ((r : ℂ) * (φ : ℂ)) * Complex.I = ((j : ℂ) * (2 * (Real.pi : ℂ))) * Complex.I := by
      push_cast at hj; rw [hj]; ring
    have h4 := mul_right_cancel₀ Complex.I_ne_zero h3
    exact_mod_cast h4
  -- the map v ↦ ⌊r arg v / 2π⌋
  have hmaps : ∀ v ∈ W, ⌊(r : ℝ) * Complex.arg v / (2 * Real.pi)⌋ ∈ Finset.Icc (-⌊t⌋) ⌊t⌋ := by
    intro v hv
    obtain ⟨_, harg, j, hj⟩ := hval v hv
    have hq : (r : ℝ) * Complex.arg v / (2 * Real.pi) = j := by
      rw [hj]; field_simp
    rw [hq, Int.floor_intCast, Finset.mem_Icc]
    have hjt : |(j : ℝ)| ≤ t := by
      rw [← hq, ht, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi),
        Nat.abs_cast]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left harg (Nat.cast_nonneg r)
    rw [abs_le] at hjt
    constructor
    · have : -t ≤ (j : ℝ) := hjt.1
      have h5 : ((-j : ℤ) : ℝ) ≤ t := by push_cast; linarith
      have := Int.le_floor.mpr h5
      omega
    · exact Int.le_floor.mpr hjt.2
  have hinj : Set.InjOn (fun v => ⌊(r : ℝ) * Complex.arg v / (2 * Real.pi)⌋) (W : Set ℂ) := by
    intro v hv w hw hvw
    obtain ⟨hnv, _, j, hj⟩ := hval v hv
    obtain ⟨hnw, _, j', hj'⟩ := hval w hw
    simp only at hvw
    have hqv : (r : ℝ) * Complex.arg v / (2 * Real.pi) = j := by rw [hj]; field_simp
    have hqw : (r : ℝ) * Complex.arg w / (2 * Real.pi) = j' := by rw [hj']; field_simp
    rw [hqv, hqw, Int.floor_intCast, Int.floor_intCast] at hvw
    have hrne : (r : ℝ) ≠ 0 := by exact_mod_cast hrpos.ne'
    have hargs : Complex.arg v = Complex.arg w := by
      have : (r : ℝ) * Complex.arg v = (r : ℝ) * Complex.arg w := by rw [hj, hj', hvw]
      exact mul_left_cancel₀ hrne this
    have ev := Complex.norm_mul_exp_arg_mul_I v
    have ew := Complex.norm_mul_exp_arg_mul_I w
    rw [hnv] at ev; rw [hnw] at ew
    rw [← ev, ← ew, hargs]
  have hcard := card_le_card_of_injOn _ hmaps hinj
  rw [Int.card_Icc] at hcard
  have hfl : (0 : ℤ) ≤ ⌊t⌋ := Int.floor_nonneg.mpr ht0
  have h6 : ((⌊t⌋ + 1 - -⌊t⌋).toNat : ℝ) = 2 * (⌊t⌋ : ℝ) + 1 := by
    have : (⌊t⌋ + 1 - -⌊t⌋).toNat = (2 * ⌊t⌋ + 1).toNat := by congr 1; ring
    rw [this]
    have h7 : ((2 * ⌊t⌋ + 1).toNat : ℤ) = 2 * ⌊t⌋ + 1 := Int.toNat_of_nonneg (by omega)
    have h8 : (((2 * ⌊t⌋ + 1).toNat : ℤ) : ℝ) = ((2 * ⌊t⌋ + 1 : ℤ) : ℝ) := by rw [h7]
    rw [Int.cast_natCast] at h8
    rw [h8]; push_cast; ring
  have h9 : (W.card : ℝ) ≤ 2 * (⌊t⌋ : ℝ) + 1 := by
    rw [← h6]; exact_mod_cast hcard
  have h10 : (⌊t⌋ : ℝ) ≤ t := Int.floor_le t
  have h11 : 2 * t = (r : ℝ) * θ / Real.pi := by rw [ht]; field_simp
  linarith

end P246xArc

open Classical in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246x_arc {G : Type} [CommGroup G] [Fintype G] (ψ : G →* ℂ) (θ : ℝ) (hθ : 0 ≤ θ) :
    (∀ g : G, ψ g ^ (Finset.univ.image ψ).card = 1) ∧
    ((Finset.univ.filter fun g : G => ψ g = 1).card * (Finset.univ.image ψ).card = Fintype.card G) ∧
    (∀ N : ℕ, 0 < N → (∀ g : G, ψ g ^ N = 1) → (Finset.univ.image ψ).card ≤ N) ∧
    ((Finset.univ.filter fun g : G => ∃ φ : ℝ, |φ| ≤ θ ∧ ψ g = Complex.exp (φ * Complex.I)).card : ℝ) *
        ((Finset.univ.image ψ).card : ℝ) ≤
      (Fintype.card G : ℝ) * (((Finset.univ.image ψ).card : ℝ) * θ / Real.pi + 2) := by
  refine ⟨fun g => P246xArc.pow_card_image ψ g, P246xArc.card_eq ψ,
    fun N hN h => P246xArc.card_le_of_pow ψ N hN h, ?_⟩
  set A := Finset.univ.filter fun g : G => ∃ φ : ℝ, |φ| ≤ θ ∧ ψ g = Complex.exp (φ * Complex.I) with hA
  set κ := (Finset.univ.filter fun g : G => ψ g = 1).card with hκ
  set r := (Finset.univ.image ψ).card with hr
  -- |A| = |ψ(A)| κ
  have hAcard : A.card = (A.image ψ).card * κ := by
    rw [card_eq_sum_card_image ψ A]
    have : ∀ v ∈ A.image ψ, (A.filter fun g => ψ g = v).card = κ := by
      intro v hv
      rw [mem_image] at hv
      obtain ⟨g₀, hg₀, rfl⟩ := hv
      rw [hκ, ← P246xArc.fiber_card ψ g₀]
      congr 1
      ext g
      simp only [hA, mem_filter, mem_univ, true_and]
      constructor
      · intro h; exact h.2
      · intro h
        refine ⟨?_, h⟩
        rw [h]
        rw [hA, mem_filter] at hg₀
        exact hg₀.2
    rw [sum_congr rfl this, sum_const, smul_eq_mul]
  have hW := P246xArc.card_arc_values ψ θ hθ (A.image ψ)
    (by
      intro v hv
      rw [mem_image] at hv ⊢
      obtain ⟨g, _, hg⟩ := hv
      exact ⟨g, mem_univ _, hg⟩)
    (by
      intro v hv
      rw [mem_image] at hv
      obtain ⟨g, hg, rfl⟩ := hv
      rw [hA, mem_filter] at hg
      exact hg.2)
  have hG : (κ : ℝ) * r = Fintype.card G := by exact_mod_cast P246xArc.card_eq ψ
  have hκ0 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  calc (A.card : ℝ) * r = ((A.image ψ).card : ℝ) * (κ * r) := by
        rw [hAcard]; push_cast; ring
    _ = ((A.image ψ).card : ℝ) * Fintype.card G := by rw [hG]
    _ ≤ ((r : ℝ) * θ / Real.pi + 1) * Fintype.card G :=
        mul_le_mul_of_nonneg_right hW (Nat.cast_nonneg _)
    _ ≤ (Fintype.card G : ℝ) * ((r : ℝ) * θ / Real.pi + 2) := by
        have : (0 : ℝ) ≤ Fintype.card G := Nat.cast_nonneg _
        nlinarith
