/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246h_sieve_lower_half`, Prove2Me theorem 9f966d3b-53dd-596b-8559-0c8dd83b23a3
  https://prove2.me/theorems/9f966d3b-53dd-596b-8559-0c8dd83b23a3
Submission d0b1851c-3a64-42ac-9516-f0129d54a4dc by vincentmele,
  submitted 2026-12-29 21:49 UTC, accepted 2026-12-29 21:55 UTC.
Statement by vincentmele, published 2026-12-29 21:48 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-29 21:55 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246h_sieve_lower_half`;
  224 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Theorems.Thm_LarsenShiftedCarmichael_p246g_l2_sieve_lower
import Theorems.Thm_LarsenShiftedCarmichael_p246h_rosser_cert_half

-- ===== bundle definitions (copy of Def_LarsenShiftedCarmichaelHalfSieve, renamed) =====
/-!
# The half-dimensional sieve: definitions for the lemmas under `lemma_9_5_split`

Definitions for a formalisation of the lower bound of H. Iwaniec, *The half dimensional sieve*, Acta Arith. 29
(1976), 69–95, Theorem 1, in the form that the proof of Lemma 9.5 of V. Mele, *Larsen's method for
$(\pm1,b)$-Carmichael numbers, Carmichael numbers in every compatible progression, and the exponent $1/108$*
(preprint, version of 28 December 2026) uses. Every name is new, in the namespace
`P246hTree.HalfSieve`. Only Mathlib is imported.

Contents.
* `eulerProd`, `eulerBelow`: the products `∏ (1 - ν p)` over a finite set of primes, and over its elements below `p`.
* `HalfDimBound Q ν K`: the half-dimensional local product bound
  `∏_{z₁ ≤ p < z₂} (1 - ν p)⁻¹ ≤ (log z₂ / log z₁)^{1/2} (1 + K / log z₁)` for `2 ≤ z₁ ≤ z₂`; it is the upper half
  of Iwaniec's condition `(Ω₂)` in multiplicative form (the only half that the lower bound sieve uses).
* `LowerAdm y t`: the β-sieve truncation with `β = 1` (Iwaniec's `𝒟⁻`): writing `t = {p₁ > p₂ > ⋯}`,
  `p₁ ⋯ p₂ₗ · p₂ₗ < y` for every even position `2l`. `lowerSum ν y Q` is the main term `∑_{t ⊆ Q, LowerAdm y t}
  (-1)^{|t|} ∏_{p ∈ t} ν p` of the lower sieve.
* `bsum Q ν W j y z`: Iwaniec's boundary sums `d_{i,y}`, `g_{i,y}` (with `i = j + 1`), defined by peeling the largest
  prime (his Lemma 3). A tuple `p₁ > ⋯ > p_i` of length `i` is of *upper* type if `i` is odd and of *lower* type if
  `i` is even; the sum runs over the tuples with `p₁ < z` that meet the conditions of their type at every position
  before the last and fail it at the last, weighted by `ν p₁ ⋯ ν p_i · W p_i`.
* `gfun j`: Iwaniec's function `g_{j+1}` of §4; `fLower = ∑ g_{2i}` (his `f`), `FUpper = ∑ g_{2i-1}` (his `F`);
  `lam0 t = √2 √(t - 1) / t`, a lower bound for his lower sieve function `1 - f(t)/√t` on `[1, 3]`.
* `Genv`, `GalphaTo`: Iwaniec's `G` and `G_α` of §4 (Lemma 5), the latter truncated at `R`.
-/

namespace P246hTree.HalfSieve

/-- `∏_{p ∈ Q} (1 - ν p)`. -/
private noncomputable def eulerProd (Q : Finset ℕ) (ν : ℕ → ℝ) : ℝ :=
  ∏ p ∈ Q, (1 - ν p)

/-- `∏_{q ∈ Q, q < p} (1 - ν q)`: Iwaniec's `Ω(p)` for the sifting set `Q`. -/
private noncomputable def eulerBelow (Q : Finset ℕ) (ν : ℕ → ℝ) (p : ℕ) : ℝ :=
  ∏ q ∈ Q.filter (fun q : ℕ => q < p), (1 - ν q)

/-- The half-dimensional local product bound with constant `K`. -/
private def HalfDimBound (Q : Finset ℕ) (ν : ℕ → ℝ) (K : ℝ) : Prop :=
  ∀ z₁ z₂ : ℝ, 2 ≤ z₁ → z₁ ≤ z₂ →
    ∏ p ∈ Q.filter (fun p : ℕ => z₁ ≤ (p : ℝ) ∧ (p : ℝ) < z₂), (1 - ν p)⁻¹ ≤
      Real.sqrt (Real.log z₂ / Real.log z₁) * (1 + K / Real.log z₁)

/-- The lower β-sieve condition with `β = 1` on a finite set `t` of positive integers: for every `p ∈ t` whose
position from the top (`#{q ∈ t : p ≤ q}`) is even, the product of the elements `≥ p`, times `p`, is below `y`. -/
private def LowerAdm (y : ℝ) (t : Finset ℕ) : Prop :=
  ∀ p ∈ t, Even (t.filter (fun q => p ≤ q)).card →
    ((∏ q ∈ t.filter (fun q => p ≤ q), q : ℕ) : ℝ) * p < y

open Classical in
/-- The main term of the lower half-dimensional sieve on the set `Q` at level `y`. -/
private noncomputable def lowerSum (ν : ℕ → ℝ) (y : ℝ) (Q : Finset ℕ) : ℝ :=
  ∑ t ∈ Q.powerset.filter (fun t : Finset ℕ => LowerAdm y t), (-1 : ℝ) ^ t.card * ∏ p ∈ t, ν p

/-- Iwaniec's boundary sums, by peeling the largest prime: `bsum Q ν W j y z` sums over tuples of length `j + 1`
from `Q` below `z`, with the room `y`. Length one (upper type, last position failing): `y ≤ p²`. Length `j + 2`:
the top prime `p < z` must satisfy the upper condition `p² < y` when the length is odd (`j` odd); the rest is a
tuple of length `j + 1` below `p` with the room `y / p`. -/
private noncomputable def bsum (Q : Finset ℕ) (ν W : ℕ → ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, y, z => ∑ p ∈ Q.filter (fun p : ℕ => (p : ℝ) < z ∧ y ≤ (p : ℝ) ^ 2), ν p * W p
  | j + 1, y, z => ∑ p ∈ Q.filter (fun p : ℕ => (p : ℝ) < z ∧ (Odd j → (p : ℝ) ^ 2 < y)),
      ν p * bsum Q ν W j (y / p) p

/-- Iwaniec's functions of §4: `gfun j = g_{j+1}`. `g₁(s) = √2 - √s` for `s ≤ 2` and `0` after;
`g_{i+1}(s) = ½ ∫_s^∞ g_i(t - 1) / √(t (t - 1)) dt` for `s ≥ 1` (`i` odd) or `s ≥ 2` (`i` even), constant below. The
integrand vanishes for `t ≥ j + 3`. -/
private noncomputable def gfun : ℕ → ℝ → ℝ
  | 0, s => if s ≤ 2 then Real.sqrt 2 - Real.sqrt s else 0
  | j + 1, s => (1 / 2) * ∫ t in (max s (if Even j then (1 : ℝ) else 2))..((j : ℝ) + 3),
      gfun j (t - 1) / Real.sqrt (t * (t - 1))

/-- Iwaniec's `f = ∑_{i ≥ 1} g_{2i}`. -/
private noncomputable def fLower (s : ℝ) : ℝ :=
  ∑' j : ℕ, gfun (2 * j + 1) s

/-- Iwaniec's `F = ∑_{i ≥ 1} g_{2i-1}`. -/
private noncomputable def FUpper (s : ℝ) : ℝ :=
  ∑' j : ℕ, gfun (2 * j) s

/-- `√2 √(t - 1) / t`. -/
private noncomputable def lam0 (t : ℝ) : ℝ :=
  Real.sqrt 2 * Real.sqrt (t - 1) / t

/-- Iwaniec's `G(u)`: `e^{-u}` for `u ≥ 1` and `e^{-2}` below. -/
private noncomputable def Genv (u : ℝ) : ℝ :=
  if 1 ≤ u then Real.exp (-u) else Real.exp (-2)

/-- Iwaniec's `G_α(s) = ½ ∫_s^∞ t⁻¹ (1 - 1/t)^{-α} G(t - 1) dt`, truncated at `R`: `½ ∫_s^R`. Every use has an
integrand supported below some `R`, so the truncation avoids improper integrals; Lemma 5 is then a bound uniform
in `R`. -/
private noncomputable def GalphaTo (α s R : ℝ) : ℝ :=
  (1 / 2) * ∫ t in s..R, t⁻¹ * (1 - t⁻¹) ^ (-α) * Genv (t - 1)

end P246hTree.HalfSieve

-- ===== P246hTree.p246h_hd_sum =====
section S_hd_sum
private theorem P246hTree.p246h_hd_sum (Q : Finset ℕ) (ν : ℕ → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hν : ∀ p ∈ Q, 0 ≤ ν p ∧ ν p < 1) (hB : P246hTree.HalfSieve.HalfDimBound Q ν K)
    (w z : ℝ) (hw : 2 ≤ w) (hwz : w ≤ z) :
    ∑ p ∈ Q.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z), ν p ≤
      (1 / 2) * Real.log (Real.log z / Real.log w) + K / Real.log w := by
  set F := Q.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z) with hF
  have hlw : 0 < Real.log w := Real.log_pos (by linarith)
  have hlz : Real.log w ≤ Real.log z := Real.log_le_log (by linarith) hwz
  have hL : 0 < Real.log z / Real.log w := div_pos (by linarith) hlw
  have hc : 0 ≤ K / Real.log w := div_nonneg hK hlw.le
  have hνF : ∀ p ∈ F, 0 ≤ ν p ∧ ν p < 1 := fun p hp => hν p (Finset.mem_of_mem_filter p hp)
  have hpos : ∀ p ∈ F, 0 < (1 - ν p)⁻¹ := fun p hp => inv_pos.mpr (by linarith [(hνF p hp).2])
  have hprod_pos : 0 < ∏ p ∈ F, (1 - ν p)⁻¹ := Finset.prod_pos hpos
  have h1 : ∑ p ∈ F, ν p ≤ ∑ p ∈ F, Real.log ((1 - ν p)⁻¹) := by
    apply Finset.sum_le_sum
    intro p hp
    have h0 : 0 < 1 - ν p := by linarith [(hνF p hp).2]
    rw [Real.log_inv]
    have := Real.log_le_sub_one_of_pos h0
    linarith
  have h2 : ∑ p ∈ F, Real.log ((1 - ν p)⁻¹) = Real.log (∏ p ∈ F, (1 - ν p)⁻¹) :=
    (Real.log_prod (fun p hp => ne_of_gt (hpos p hp))).symm
  have h3 : Real.log (∏ p ∈ F, (1 - ν p)⁻¹) ≤
      Real.log (Real.sqrt (Real.log z / Real.log w) * (1 + K / Real.log w)) :=
    Real.log_le_log hprod_pos (hB w z hw hwz)
  have h4 : Real.log (Real.sqrt (Real.log z / Real.log w) * (1 + K / Real.log w)) =
      (1 / 2) * Real.log (Real.log z / Real.log w) + Real.log (1 + K / Real.log w) := by
    rw [Real.log_mul (ne_of_gt (Real.sqrt_pos.mpr hL)) (by linarith), Real.log_sqrt hL.le]
    ring
  have h5 : Real.log (1 + K / Real.log w) ≤ K / Real.log w := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + K / Real.log w by linarith)
    linarith
  linarith
end S_hd_sum

-- ===== P246hTree.p246h_partial_summation =====
section S_partial_summation
namespace P246hPartial

open MeasureTheory Set

/-- The density `1 / (2 t log t)` of the half-dimensional comparison measure. -/
private noncomputable def phi (t : ℝ) : ℝ := 1 / (2 * (t * Real.log t))

private lemma phi_nonneg {t : ℝ} (ht : 1 ≤ t) : 0 ≤ phi t := by
  unfold phi
  have : 0 ≤ Real.log t := Real.log_nonneg ht
  positivity

private lemma phi_contOn {w : ℝ} (hw : 1 < w) : ContinuousOn phi (Ici w) := by
  intro t ht
  have ht1 : 1 < t := lt_of_lt_of_le hw ht
  have hl : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
  have h0 : t ≠ 0 := by linarith
  unfold phi
  refine ContinuousAt.continuousWithinAt ?_
  refine continuousAt_const.div (continuousAt_const.mul (continuousAt_id.mul
    (Real.continuousAt_log h0))) ?_
  simp [h0, hl]

private lemma phi_integrable {w a b : ℝ} (hw : 1 < w) (ha : w ≤ a) (hb : w ≤ b) :
    IntervalIntegrable phi volume a b :=
  ((phi_contOn hw).mono (fun t ht => by
    rcases le_total a b with h | h
    · rw [uIcc_of_le h] at ht; exact le_trans ha ht.1
    · rw [uIcc_of_ge h] at ht; exact le_trans hb ht.1)).intervalIntegrable

private lemma integral_phi {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    ∫ t in a..b, phi t = (1 / 2) * (Real.log (Real.log b) - Real.log (Real.log a)) := by
  have hderiv : ∀ x ∈ uIcc a b, HasDerivAt (fun t => (1 / 2) * Real.log (Real.log t)) (phi x) x := by
    intro x hx
    rw [uIcc_of_le hab] at hx
    have hx1 : 1 < x := lt_of_lt_of_le ha hx.1
    have hx0 : x ≠ 0 := by linarith
    have hl : Real.log x ≠ 0 := (Real.log_pos hx1).ne'
    have h : HasDerivAt (fun t => (1 / 2) * Real.log (Real.log t))
        ((1 / 2) * ((Real.log x)⁻¹ * x⁻¹)) x :=
      ((Real.hasDerivAt_log hl).comp x (Real.hasDerivAt_log hx0)).const_mul (1 / 2)
    have he : phi x = (1 / 2) * ((Real.log x)⁻¹ * x⁻¹) := by
      unfold phi; rw [one_div, mul_inv, mul_inv]; ring
    rw [he]; exact h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (phi_integrable ha le_rfl hab)]
  ring

/-- Dominance for antitone weights, by removing the largest point. -/
private lemma dom_anti (a : ℕ → ℝ) (c₀ : ℝ) (hc₀ : 0 ≤ c₀) (w : ℝ) (hw : 1 < w) (F : Finset ℕ) :
    ∀ z : ℝ, w ≤ z → (∀ p ∈ F, 0 ≤ a p) → (∀ p ∈ F, w ≤ (p : ℝ) ∧ (p : ℝ) < z) →
    (∀ t : ℝ, w ≤ t → t < z →
      ∑ p ∈ F.filter (fun p : ℕ => (p : ℝ) ≤ t), a p ≤ c₀ + ∫ x in w..t, phi x) →
    ∀ B : ℝ → ℝ, AntitoneOn B (Icc w z) → (∀ t ∈ Icc w z, 0 ≤ B t) →
    ∑ p ∈ F, a p * B p ≤ c₀ * B w + ∫ x in w..z, B x * phi x := by
  induction F using Finset.induction_on_max with
  | empty =>
    intro z hwz _ _ _ B _ hB0
    rw [Finset.sum_empty]
    have h1 : 0 ≤ c₀ * B w := mul_nonneg hc₀ (hB0 w ⟨le_rfl, hwz⟩)
    have h2 : 0 ≤ ∫ x in w..z, B x * phi x :=
      intervalIntegral.integral_nonneg hwz (fun x hx => mul_nonneg (hB0 x hx)
        (phi_nonneg (by linarith [hx.1])))
    linarith
  | insert m F hFm ih =>
    intro z hwz ha hF hcum B hanti hB0
    have hmF : m ∉ F := fun h => lt_irrefl m (hFm m h)
    have hm := hF m (Finset.mem_insert_self m F)
    have hwm : w ≤ (m : ℝ) := hm.1
    have hmz : (m : ℝ) ≤ z := hm.2.le
    have hBm : 0 ≤ B m := hB0 m ⟨hwm, hmz⟩
    have hint : ∀ u v : ℝ, w ≤ u → u ≤ v → v ≤ z → IntervalIntegrable (fun x => B x * phi x) volume u v :=
      fun u v hu huv hv => by
        have hBi : IntervalIntegrable B volume u v := by
          refine AntitoneOn.intervalIntegrable (hanti.mono ?_)
          rw [uIcc_of_le huv]; exact Icc_subset_Icc hu hv
        refine hBi.mul_continuousOn ((phi_contOn hw).mono ?_)
        rw [uIcc_of_le huv]; intro x hx; exact le_trans hu hx.1
    -- the induction hypothesis on `[w, m]` with `B - B m`
    have ih' := ih (m : ℝ) hwm (fun p hp => ha p (Finset.mem_insert_of_mem hp))
      (fun p hp => ⟨(hF p (Finset.mem_insert_of_mem hp)).1, by exact_mod_cast hFm p hp⟩)
      (fun t ht htm => by
        have h := hcum t ht (lt_of_lt_of_le htm hmz)
        rw [Finset.filter_insert, if_neg (not_le.mpr htm)] at h
        exact h)
      (fun x => B x - B m)
      (fun x hx y hy hxy => by
        have := hanti ⟨hx.1, le_trans hx.2 hmz⟩ ⟨hy.1, le_trans hy.2 hmz⟩ hxy
        show B y - B m ≤ B x - B m; linarith)
      (fun x hx => by
        have := hanti ⟨hx.1, le_trans hx.2 hmz⟩ ⟨hwm, hmz⟩ hx.2
        show 0 ≤ B x - B m; linarith)
    have hall : ∑ p ∈ insert m F, a p ≤ c₀ + ∫ x in w..(m : ℝ), phi x := by
      have h := hcum m hwm hm.2
      have hf : (insert m F).filter (fun p : ℕ => (p : ℝ) ≤ (m : ℝ)) = insert m F := by
        refine Finset.filter_true_of_mem fun p hp => ?_
        rcases Finset.mem_insert.mp hp with rfl | hp
        · exact le_rfl
        · exact_mod_cast (hFm p hp).le
      rwa [hf] at h
    have hsplit : ∑ p ∈ insert m F, a p * B p =
        ∑ p ∈ F, a p * (B p - B m) + B m * ∑ p ∈ insert m F, a p := by
      rw [Finset.sum_insert hmF, Finset.sum_insert hmF, mul_add, Finset.mul_sum]
      have : ∑ p ∈ F, a p * B p = ∑ p ∈ F, a p * (B p - B m) + ∑ p ∈ F, B m * a p := by
        rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro p _; ring
      rw [this]; ring
    have hBtint : ∫ x in w..(m : ℝ), (B x - B m) * phi x =
        (∫ x in w..(m : ℝ), B x * phi x) - B m * ∫ x in w..(m : ℝ), phi x := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
        (hint w m le_rfl hwm hmz) ((phi_integrable hw le_rfl hwm).const_mul _)]
      apply intervalIntegral.integral_congr; intro x _; simp only; ring
    have hmono : ∫ x in w..(m : ℝ), B x * phi x ≤ ∫ x in w..z, B x * phi x := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hint w m le_rfl hwm hmz)
        (hint m z hwm hmz le_rfl)]
      have : 0 ≤ ∫ x in (m : ℝ)..z, B x * phi x :=
        intervalIntegral.integral_nonneg hmz (fun x hx => mul_nonneg (hB0 x ⟨le_trans hwm hx.1, hx.2⟩)
          (phi_nonneg (by linarith [hx.1])))
      linarith
    rw [hsplit]
    have h3 : B m * ∑ p ∈ insert m F, a p ≤ B m * (c₀ + ∫ x in w..(m : ℝ), phi x) :=
      mul_le_mul_of_nonneg_left hall hBm
    beta_reduce at ih'
    rw [hBtint] at ih'
    nlinarith

/-- Dominance for monotone weights, by removing the smallest point. -/
private lemma dom_mono (a : ℕ → ℝ) (c₀ : ℝ) (hc₀ : 0 ≤ c₀) (z : ℝ) (F : Finset ℕ) :
    ∀ w : ℝ, 1 < w → w ≤ z → (∀ p ∈ F, 0 ≤ a p) → (∀ p ∈ F, w ≤ (p : ℝ) ∧ (p : ℝ) < z) →
    (∀ t : ℝ, w ≤ t → t < z →
      ∑ p ∈ F.filter (fun p : ℕ => t ≤ (p : ℝ)), a p ≤ c₀ + ∫ x in t..z, phi x) →
    ∀ B : ℝ → ℝ, MonotoneOn B (Icc w z) → (∀ t ∈ Icc w z, 0 ≤ B t) →
    ∑ p ∈ F, a p * B p ≤ c₀ * B z + ∫ x in w..z, B x * phi x := by
  induction F using Finset.induction_on_min with
  | empty =>
    intro w hw hwz _ _ _ B _ hB0
    rw [Finset.sum_empty]
    have h1 : 0 ≤ c₀ * B z := mul_nonneg hc₀ (hB0 z ⟨hwz, le_rfl⟩)
    have h2 : 0 ≤ ∫ x in w..z, B x * phi x :=
      intervalIntegral.integral_nonneg hwz (fun x hx => mul_nonneg (hB0 x hx)
        (phi_nonneg (by linarith [hx.1])))
    linarith
  | insert m F hFm ih =>
    intro w hw hwz ha hF hcum B hmon hB0
    have hmF : m ∉ F := fun h => lt_irrefl m (hFm m h)
    have hm := hF m (Finset.mem_insert_self m F)
    have hwm : w ≤ (m : ℝ) := hm.1
    have hmz : (m : ℝ) ≤ z := hm.2.le
    have hm1 : 1 < (m : ℝ) := lt_of_lt_of_le hw hwm
    have hBm : 0 ≤ B m := hB0 m ⟨hwm, hmz⟩
    have hint : ∀ u v : ℝ, w ≤ u → u ≤ v → v ≤ z → IntervalIntegrable (fun x => B x * phi x) volume u v :=
      fun u v hu huv hv => by
        have hBi : IntervalIntegrable B volume u v := by
          refine MonotoneOn.intervalIntegrable (hmon.mono ?_)
          rw [uIcc_of_le huv]; exact Icc_subset_Icc hu hv
        refine hBi.mul_continuousOn ((phi_contOn hw).mono ?_)
        rw [uIcc_of_le huv]; intro x hx; exact le_trans hu hx.1
    have ih' := ih (m : ℝ) hm1 hmz (fun p hp => ha p (Finset.mem_insert_of_mem hp))
      (fun p hp => ⟨by exact_mod_cast (hFm p hp).le, (hF p (Finset.mem_insert_of_mem hp)).2⟩)
      (fun t ht htz => by
        have h := hcum t (le_trans hwm ht) htz
        refine le_trans ?_ h
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro p hp
          rw [Finset.mem_filter] at hp ⊢
          exact ⟨Finset.mem_insert_of_mem hp.1, hp.2⟩
        · intro p hp _
          exact ha p (Finset.mem_of_mem_filter p hp))
      (fun x => B x - B m)
      (fun x hx y hy hxy => by
        have := hmon ⟨le_trans hwm hx.1, hx.2⟩ ⟨le_trans hwm hy.1, hy.2⟩ hxy
        show B x - B m ≤ B y - B m; linarith)
      (fun x hx => by
        have := hmon ⟨hwm, hmz⟩ ⟨le_trans hwm hx.1, hx.2⟩ hx.1
        show 0 ≤ B x - B m; linarith)
    have hall : ∑ p ∈ insert m F, a p ≤ c₀ + ∫ x in (m : ℝ)..z, phi x := by
      have h := hcum m hwm hm.2
      have hf : (insert m F).filter (fun p : ℕ => (m : ℝ) ≤ (p : ℝ)) = insert m F := by
        refine Finset.filter_true_of_mem fun p hp => ?_
        rcases Finset.mem_insert.mp hp with rfl | hp
        · exact le_rfl
        · exact_mod_cast (hFm p hp).le
      rwa [hf] at h
    have hsplit : ∑ p ∈ insert m F, a p * B p =
        ∑ p ∈ F, a p * (B p - B m) + B m * ∑ p ∈ insert m F, a p := by
      rw [Finset.sum_insert hmF, Finset.sum_insert hmF, mul_add, Finset.mul_sum]
      have : ∑ p ∈ F, a p * B p = ∑ p ∈ F, a p * (B p - B m) + ∑ p ∈ F, B m * a p := by
        rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro p _; ring
      rw [this]; ring
    have hBtint : ∫ x in (m : ℝ)..z, (B x - B m) * phi x =
        (∫ x in (m : ℝ)..z, B x * phi x) - B m * ∫ x in (m : ℝ)..z, phi x := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
        (hint m z hwm hmz le_rfl) ((phi_integrable hw hwm (le_trans hwm hmz)).const_mul _)]
      apply intervalIntegral.integral_congr; intro x _; simp only; ring
    have hmono : ∫ x in (m : ℝ)..z, B x * phi x ≤ ∫ x in w..z, B x * phi x := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hint w m le_rfl hwm hmz)
        (hint m z hwm hmz le_rfl)]
      have : 0 ≤ ∫ x in w..(m : ℝ), B x * phi x :=
        intervalIntegral.integral_nonneg hwm (fun x hx => mul_nonneg (hB0 x ⟨hx.1, le_trans hx.2 hmz⟩)
          (phi_nonneg (by linarith [hx.1])))
      linarith
    rw [hsplit]
    have h3 : B m * ∑ p ∈ insert m F, a p ≤ B m * (c₀ + ∫ x in (m : ℝ)..z, phi x) :=
      mul_le_mul_of_nonneg_left hall hBm
    have hBz : B (m : ℝ) ≤ B z := hmon ⟨hwm, hmz⟩ ⟨hwz, le_rfl⟩ hmz
    beta_reduce at ih'
    rw [hBtint] at ih'
    nlinarith

end P246hPartial

open P246hPartial MeasureTheory Set

private theorem P246hTree.p246h_partial_summation (Q : Finset ℕ) (ν : ℕ → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hν : ∀ p ∈ Q, 0 ≤ ν p ∧ ν p < 1) (hB : P246hTree.HalfSieve.HalfDimBound Q ν K)
    (w z : ℝ) (hw : 2 ≤ w) (hwz : w ≤ z) (B : ℝ → ℝ) (hB0 : ∀ t ∈ Set.Icc w z, 0 ≤ B t)
    (hmono : AntitoneOn B (Set.Icc w z) ∨ MonotoneOn B (Set.Icc w z)) :
    ∑ p ∈ Q.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z), ν p * B p ≤
      (1 / 2) * (∫ t in w..z, B t / (t * Real.log t)) + K * max (B w) (B z) / Real.log w := by
  set F := Q.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z) with hF
  have hw1 : (1 : ℝ) < w := by linarith
  have hlw : 0 < Real.log w := Real.log_pos hw1
  have hc₀ : 0 ≤ K / Real.log w := div_nonneg hK hlw.le
  have haF : ∀ p ∈ F, 0 ≤ ν p := fun p hp => (hν p (Finset.mem_of_mem_filter p hp)).1
  have hFin : ∀ p ∈ F, w ≤ (p : ℝ) ∧ (p : ℝ) < z := fun p hp => (Finset.mem_filter.mp hp).2
  -- the comparison integral
  have hcomp : ∫ x in w..z, B x * phi x = (1 / 2) * ∫ t in w..z, B t / (t * Real.log t) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr; intro x _; simp only [phi]; ring
  have hmax : K / Real.log w * B w ≤ K * max (B w) (B z) / Real.log w ∧
      K / Real.log w * B z ≤ K * max (B w) (B z) / Real.log w := by
    constructor
    · rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) hK) hlw.le
    · rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) hK) hlw.le
  rcases hmono with hanti | hmon
  · -- head sums, by a limit from the right
    have hcum : ∀ t : ℝ, w ≤ t → t < z →
        ∑ p ∈ F.filter (fun p : ℕ => (p : ℝ) ≤ t), ν p ≤ K / Real.log w + ∫ x in w..t, phi x := by
      intro t hwt htz
      rw [integral_phi hw1 hwt]
      set f : ℝ → ℝ := fun u => (1 / 2) * Real.log (Real.log u / Real.log w) + K / Real.log w with hf
      have hlt : 0 < Real.log t := Real.log_pos (by linarith)
      have hfcont : ContinuousAt f t := by
        have h1 : ContinuousAt (fun u => Real.log u / Real.log w) t :=
          (Real.continuousAt_log (by linarith)).div_const _
        have h2 : (Real.log t / Real.log w) ≠ 0 := (div_pos hlt hlw).ne'
        exact ((h1.log h2).const_mul _).add continuousAt_const
      have hev : ∀ᶠ u in nhdsWithin t (Ioi t),
          ∑ p ∈ F.filter (fun p : ℕ => (p : ℝ) ≤ t), ν p ≤ f u := by
        have hmem : Ioo t (min z ((⌊t⌋₊ : ℝ) + 1)) ∈ nhdsWithin t (Ioi t) := by
          apply Ioo_mem_nhdsGT
          refine lt_min htz ?_
          exact Nat.lt_floor_add_one t
        filter_upwards [hmem] with u hu
        have hsub : F.filter (fun p : ℕ => (p : ℝ) ≤ t) =
            Q.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < u) := by
          ext p
          simp only [hF, Finset.mem_filter]
          constructor
          · rintro ⟨⟨hpQ, hwp, _⟩, hpt⟩; exact ⟨hpQ, hwp, lt_of_le_of_lt hpt hu.1⟩
          · rintro ⟨hpQ, hwp, hpu⟩
            have hpt : (p : ℝ) ≤ t := by
              have h1 : (p : ℝ) < (⌊t⌋₊ : ℝ) + 1 := lt_of_lt_of_le hpu (le_trans hu.2.le (min_le_right _ _))
              have h2 : p < ⌊t⌋₊ + 1 := by exact_mod_cast h1
              have h3 : p ≤ ⌊t⌋₊ := Nat.lt_succ_iff.mp h2
              exact le_trans (by exact_mod_cast h3) (Nat.floor_le (by linarith))
            exact ⟨⟨hpQ, hwp, lt_of_le_of_lt hpt htz⟩, hpt⟩
        rw [hsub]
        exact P246hTree.p246h_hd_sum Q ν K hK hν hB w u hw (by linarith [hu.1])
      have hlim := ge_of_tendsto (hfcont.tendsto.mono_left nhdsWithin_le_nhds) hev
      have hrw : f t = K / Real.log w + 1 / 2 * (Real.log (Real.log t) - Real.log (Real.log w)) := by
        simp only [hf]
        rw [Real.log_div hlt.ne' hlw.ne']; ring
      rw [← hrw]; exact hlim
    have h := dom_anti ν (K / Real.log w) hc₀ w hw1 F z hwz haF hFin hcum B hanti hB0
    rw [hcomp] at h
    refine le_trans h ?_
    rw [add_comm]
    exact add_le_add le_rfl hmax.1
  · -- tail sums
    have hcum : ∀ t : ℝ, w ≤ t → t < z →
        ∑ p ∈ F.filter (fun p : ℕ => t ≤ (p : ℝ)), ν p ≤ K / Real.log w + ∫ x in t..z, phi x := by
      intro t hwt htz
      have ht2 : 2 ≤ t := le_trans hw hwt
      have hlt : 0 < Real.log t := Real.log_pos (by linarith)
      rw [integral_phi (by linarith) htz.le]
      have hsub : F.filter (fun p : ℕ => t ≤ (p : ℝ)) = Q.filter (fun p : ℕ => t ≤ (p : ℝ) ∧ (p : ℝ) < z) := by
        ext p
        simp only [hF, Finset.mem_filter]
        constructor
        · rintro ⟨⟨hpQ, _, hpz⟩, htp⟩; exact ⟨hpQ, htp, hpz⟩
        · rintro ⟨hpQ, htp, hpz⟩; exact ⟨⟨hpQ, le_trans hwt htp, hpz⟩, htp⟩
      rw [hsub]
      have h := P246hTree.p246h_hd_sum Q ν K hK hν hB t z ht2 htz.le
      have hKt : K / Real.log t ≤ K / Real.log w :=
        div_le_div_of_nonneg_left hK hlw (Real.log_le_log (by linarith) hwt)
      have hlz : 0 < Real.log z := Real.log_pos (by linarith)
      rw [Real.log_div hlz.ne' hlt.ne'] at h
      linarith
    have h := dom_mono ν (K / Real.log w) hc₀ z F w hw1 hwz haF hFin hcum B hmon hB0
    rw [hcomp] at h
    refine le_trans h ?_
    rw [add_comm]
    exact add_le_add le_rfl hmax.2
end S_partial_summation

-- ===== P246hTree.p246h_g_basic =====
section S_g_basic
namespace P246hGBasic

open P246hTree.HalfSieve MeasureTheory Set

/-- The integrand of Iwaniec's recursion. -/
private noncomputable def ker (g : ℝ → ℝ) (t : ℝ) : ℝ := g (t - 1) / Real.sqrt (t * (t - 1))

private lemma inv_sqrt_le {t : ℝ} (ht : 1 ≤ t) :
    1 / Real.sqrt (t * (t - 1)) ≤ (t - 1) ^ (-(1 / 2 : ℝ)) := by
  rcases eq_or_lt_of_le ht with rfl | ht'
  · rw [sub_self, mul_zero, Real.sqrt_zero, div_zero]; exact Real.rpow_nonneg le_rfl _
  · have h1 : 0 < t - 1 := by linarith
    rw [Real.rpow_neg h1.le, ← Real.sqrt_eq_rpow, Real.sqrt_mul (by linarith), inv_eq_one_div]
    apply one_div_le_one_div_of_le (Real.sqrt_pos.mpr h1)
    have : 1 ≤ Real.sqrt t := Real.one_le_sqrt.mpr ht
    nlinarith [Real.sqrt_nonneg (t - 1)]

private lemma rpow_integrable (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => (t - 1) ^ (-(1 / 2 : ℝ))) volume a b := by
  have h := (intervalIntegral.intervalIntegrable_rpow' (a := a - 1) (b := b - 1)
    (r := -(1 / 2 : ℝ)) (by norm_num)).comp_sub_right 1
  simpa using h

private lemma ker_integrable {g : ℝ → ℝ} (hg : Continuous g) {M : ℝ} (hM : ∀ s, |g s| ≤ M)
    {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) : IntervalIntegrable (ker g) volume a b := by
  have hdom : IntervalIntegrable (fun t : ℝ => M * (t - 1) ^ (-(1 / 2 : ℝ))) volume a b :=
    (rpow_integrable a b).const_mul M
  refine hdom.mono_fun ?_ ?_
  · refine Measurable.aestronglyMeasurable ?_
    unfold ker
    exact (hg.measurable.comp (measurable_id.sub_const 1)).div
      (Real.continuous_sqrt.measurable.comp (measurable_id.mul (measurable_id.sub_const 1)))
  · refine (ae_restrict_iff' measurableSet_uIoc).mpr (Filter.Eventually.of_forall fun t ht => ?_)
    have ht1 : 1 ≤ t := by
      have := ht.1
      rcases le_total a b with h | h
      · rw [min_eq_left h] at this; linarith
      · rw [min_eq_right h] at this; linarith
    have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
    have hr : 0 ≤ (t - 1) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by linarith) _
    simp only [Real.norm_eq_abs, ker]
    rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (mul_nonneg hM0 hr)]
    calc |g (t - 1)| / Real.sqrt (t * (t - 1)) = |g (t - 1)| * (1 / Real.sqrt (t * (t - 1))) := by ring
      _ ≤ M * (t - 1) ^ (-(1 / 2 : ℝ)) :=
        mul_le_mul (hM _) (inv_sqrt_le ht1) (div_nonneg zero_le_one (Real.sqrt_nonneg _)) hM0

/-- The properties carried through the recursion. -/
private def Good (g : ℝ → ℝ) (c : ℝ) : Prop :=
  Continuous g ∧ Antitone g ∧ (∀ s, 0 ≤ g s) ∧ (∀ s, c ≤ s → g s = 0) ∧ (∃ M : ℝ, ∀ s, g s ≤ M)

private lemma ker_nonneg {g : ℝ → ℝ} (hg : ∀ s, 0 ≤ g s) (t : ℝ) : 0 ≤ ker g t :=
  div_nonneg (hg _) (Real.sqrt_nonneg _)

/-- One step of the recursion preserves `Good`. -/
private lemma step {g : ℝ → ℝ} {B c : ℝ} (hgood : Good g (B - 1)) (hc : 1 ≤ c) (hcB : c ≤ B) :
    Good (fun s => (1 / 2) * ∫ t in (max s c)..B, ker g t) B := by
  obtain ⟨hcont, hanti, hnn, hsupp, M, hM⟩ := hgood
  have habs : ∀ s, |g s| ≤ M := fun s => by rw [abs_of_nonneg (hnn s)]; exact hM s
  have hint : ∀ a b, 1 ≤ a → 1 ≤ b → IntervalIntegrable (ker g) volume a b :=
    fun a b ha hb => ker_integrable hcont habs ha hb
  have hzero : ∀ t, B ≤ t → ker g t = 0 := fun t ht => by
    unfold ker; rw [hsupp (t - 1) (by linarith), zero_div]
  set I : ℝ → ℝ := fun u => ∫ t in u..B, ker g t with hI
  have hB1 : 1 ≤ B := le_trans hc hcB
  -- `I u = 0` above `B`
  have hIzero : ∀ u, B ≤ u → I u = 0 := fun u hu => by
    simp only [hI]
    rw [intervalIntegral.integral_symm, neg_eq_zero]
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun t ht => by
      rw [uIcc_of_le hu] at ht; exact hzero t ht.1)]
    simp
  have hInn : ∀ u, 1 ≤ u → 0 ≤ I u := fun u hu => by
    rcases le_total u B with h | h
    · exact intervalIntegral.integral_nonneg h (fun t _ => ker_nonneg hnn t)
    · rw [hIzero u h]
  have hIanti : ∀ u v, 1 ≤ u → u ≤ v → I v ≤ I u := fun u v hu huv => by
    have hsplit : I u = (∫ t in u..v, ker g t) + I v := by
      simp only [hI]
      rw [intervalIntegral.integral_add_adjacent_intervals (hint u v hu (by linarith))
        (hint v B (by linarith) hB1)]
    have : 0 ≤ ∫ t in u..v, ker g t := intervalIntegral.integral_nonneg huv (fun t _ => ker_nonneg hnn t)
    linarith
  -- continuity of `I` on `[1, B]`
  have hIcont : ContinuousOn I (Icc 1 B) := by
    have h := intervalIntegral.continuousOn_primitive_interval_left (μ := volume) (f := ker g)
      (a := 1) (b := B) (by
        rw [uIcc_of_le hB1]
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le hB1).mp (hint 1 B le_rfl hB1))
    rwa [uIcc_of_le hB1] at h
  have hclamp : ∀ s, I (max s c) = I (min (max s c) B) := fun s => by
    rcases le_total (max s c) B with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, hIzero _ h, hIzero B le_rfl]
  refine ⟨?_, ?_, ?_, ?_, ⟨(1 / 2) * I 1, ?_⟩⟩
  · -- continuity
    have : (fun s => (1 / 2) * ∫ t in (max s c)..B, ker g t) = fun s => (1 / 2) * I (min (max s c) B) := by
      funext s; rw [← hclamp s]
    rw [this]
    refine continuous_const.mul (hIcont.comp_continuous ((continuous_id.max continuous_const).min
      continuous_const) fun s => ⟨?_, min_le_right _ _⟩)
    exact le_min (le_trans hc (le_max_right _ _)) hB1
  · intro s s' hss'
    exact mul_le_mul_of_nonneg_left (hIanti _ _ (le_trans hc (le_max_right _ _)) (max_le_max hss' le_rfl))
      (by norm_num)
  · intro s
    exact mul_nonneg (by norm_num) (hInn _ (le_trans hc (le_max_right _ _)))
  · intro s hs
    show (1 / 2) * I (max s c) = 0
    rw [hIzero _ (le_trans hs (le_max_left _ _)), mul_zero]
  · intro s
    exact mul_le_mul_of_nonneg_left (hIanti 1 _ le_rfl (le_trans hc (le_max_right _ _))) (by norm_num)

private lemma good_zero : Good (gfun 0) 2 := by
  have hdef : gfun 0 = fun s => if s ≤ 2 then Real.sqrt 2 - Real.sqrt s else 0 := by
    funext s; simp [gfun]
  rw [hdef]
  refine ⟨?_, ?_, ?_, ?_, ⟨Real.sqrt 2, ?_⟩⟩
  · exact Continuous.if_le (continuous_const.sub Real.continuous_sqrt) continuous_const continuous_id
      continuous_const (fun x (hx : x = 2) => by rw [hx, sub_self])
  · intro s s' hss'
    dsimp only
    split_ifs with h1 h2 h2
    · linarith [Real.sqrt_le_sqrt hss']
    · exact absurd (le_trans hss' h1) h2
    · linarith [Real.sqrt_le_sqrt h2]
    · exact le_rfl
  · intro s
    dsimp only
    split_ifs with h1
    · linarith [Real.sqrt_le_sqrt h1]
    · exact le_rfl
  · intro s hs
    dsimp only
    split_ifs with h1
    · rw [le_antisymm h1 hs, sub_self]
    · rfl
  · intro s
    dsimp only
    split_ifs
    · linarith [Real.sqrt_nonneg s]
    · exact Real.sqrt_nonneg 2

private lemma good_all (j : ℕ) : Good (gfun j) ((j : ℝ) + 2) := by
  induction j with
  | zero => simpa using good_zero
  | succ j ih =>
    have hc1 : (1 : ℝ) ≤ (if Even j then (1 : ℝ) else 2) := by split_ifs <;> norm_num
    have hcB : (if Even j then (1 : ℝ) else 2) ≤ (j : ℝ) + 3 := by
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      split_ifs <;> linarith
    have hih : Good (gfun j) (((j : ℝ) + 3) - 1) := by
      have : ((j : ℝ) + 3) - 1 = (j : ℝ) + 2 := by ring
      rw [this]; exact ih
    have h := step hih hc1 hcB
    have hdef : gfun (j + 1) = fun s => (1 / 2) * ∫ t in (max s (if Even j then (1 : ℝ) else 2))..((j : ℝ) + 3),
        ker (gfun j) t := by
      funext s; simp only [gfun, ker]
    rw [hdef]
    have hcast : ((j + 1 : ℕ) : ℝ) + 2 = (j : ℝ) + 3 := by push_cast; ring
    rw [hcast]
    exact h

end P246hGBasic

open P246hGBasic

private theorem P246hTree.p246h_g_basic (j : ℕ) :
    Continuous (P246hTree.HalfSieve.gfun j) ∧
    Antitone (P246hTree.HalfSieve.gfun j) ∧
    (∀ s, 0 ≤ P246hTree.HalfSieve.gfun j s) ∧
    (∀ s, (j : ℝ) + 2 ≤ s → P246hTree.HalfSieve.gfun j s = 0) ∧
    (∃ M : ℝ, ∀ s, P246hTree.HalfSieve.gfun j s ≤ M) ∧
    (∀ a b : ℝ, 1 ≤ a → 1 ≤ b →
      IntervalIntegrable (fun t => P246hTree.HalfSieve.gfun j (t - 1) / Real.sqrt (t * (t - 1)))
        MeasureTheory.volume a b) := by
  obtain ⟨hcont, hanti, hnn, hsupp, M, hM⟩ := good_all j
  refine ⟨hcont, hanti, hnn, hsupp, ⟨M, hM⟩, fun a b ha hb => ?_⟩
  have habs : ∀ s, |P246hTree.HalfSieve.gfun j s| ≤ M := fun s => by
    rw [abs_of_nonneg (hnn s)]; exact hM s
  exact ker_integrable hcont habs ha hb
end S_g_basic

-- ===== P246hTree.p246h_galpha_bound =====
section S_galpha_bound
namespace P246hGalpha

open P246hTree.HalfSieve MeasureTheory Set

/-- The kernel `t⁻¹ (1 - 1/t)^{-α}`. -/
private noncomputable def kα (α t : ℝ) : ℝ := t⁻¹ * (1 - t⁻¹) ^ (-α)

/-- The kernel at `α = 3/5`. -/
private noncomputable def κ (t : ℝ) : ℝ := kα (3 / 5) t

private lemma one_sub_inv_pos {t : ℝ} (ht : 1 < t) : 0 < 1 - t⁻¹ := by
  have : t⁻¹ < 1 := inv_lt_one_of_one_lt₀ ht
  linarith

private lemma kα_nonneg (α : ℝ) {t : ℝ} (ht : 1 ≤ t) : 0 ≤ kα α t := by
  unfold kα
  have h0 : 0 < t := by linarith
  have : 0 ≤ 1 - t⁻¹ := by
    have : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht
    linarith
  exact mul_nonneg (inv_nonneg.mpr h0.le) (Real.rpow_nonneg this _)

private lemma kα_le {α t : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (ht : 1 ≤ t) : kα α t ≤ (t - 1) ^ (-α) := by
  rcases eq_or_lt_of_le ht with rfl | ht'
  · simp [kα]
  · have ht0 : 0 < t := by linarith
    have h1 : 0 < t - 1 := by linarith
    have hfrac : 1 - t⁻¹ = (t - 1) / t := by field_simp
    unfold kα
    rw [hfrac, Real.div_rpow h1.le ht0.le, Real.rpow_neg ht0.le α, div_inv_eq_mul]
    have hta : t ^ α ≤ t := by
      calc t ^ α ≤ t ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le ht hα1
        _ = t := Real.rpow_one t
    have hpos : 0 ≤ (t - 1) ^ (-α) := Real.rpow_nonneg h1.le _
    have hq : t ^ α * t⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one ht0]; exact hta
    calc t⁻¹ * ((t - 1) ^ (-α) * t ^ α) = (t - 1) ^ (-α) * (t ^ α * t⁻¹) := by ring
      _ ≤ (t - 1) ^ (-α) * 1 := mul_le_mul_of_nonneg_left hq hpos
      _ = (t - 1) ^ (-α) := mul_one _

private lemma kα_mono {α t : ℝ} (hα0 : 0 < α) (hα : α ≤ 3 / 5) (ht : 1 ≤ t) : kα α t ≤ κ t := by
  unfold κ kα
  rcases eq_or_lt_of_le ht with rfl | ht'
  · have h1 : (0 : ℝ) ^ (-α) = 0 := Real.zero_rpow (neg_ne_zero.mpr hα0.ne')
    have h2 : (0 : ℝ) ^ (-(3 / 5 : ℝ)) = 0 := Real.zero_rpow (by norm_num)
    simp only [inv_one, sub_self, one_mul, h1, h2, le_refl]
  · have h1 := one_sub_inv_pos ht'
    have h2 : 1 - t⁻¹ ≤ 1 := by
      have : 0 < t⁻¹ := inv_pos.mpr (by linarith)
      linarith
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge h1 h2 (by linarith))
      (inv_nonneg.mpr (by linarith))

private lemma κ_anti {t t' : ℝ} (ht : 1 < t) (htt' : t ≤ t') : κ t' ≤ κ t := by
  unfold κ kα
  have h0 : 0 < t := by linarith
  have h1 := one_sub_inv_pos ht
  have h1' := one_sub_inv_pos (lt_of_lt_of_le ht htt')
  have hinv : t'⁻¹ ≤ t⁻¹ := inv_anti₀ h0 htt'
  have hbase : 1 - t⁻¹ ≤ 1 - t'⁻¹ := by linarith
  have hr : (1 - t'⁻¹) ^ (-(3 / 5 : ℝ)) ≤ (1 - t⁻¹) ^ (-(3 / 5 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos h1 hbase (by norm_num)
  exact mul_le_mul hinv hr (Real.rpow_nonneg h1'.le _) (inv_nonneg.mpr h0.le)

private lemma κ_contOn : ContinuousOn κ (Ioi 1) := by
  intro t ht
  have ht1 : (1 : ℝ) < t := ht
  have h0 : t ≠ 0 := by linarith
  have hb : 1 - t⁻¹ ≠ 0 := (one_sub_inv_pos ht1).ne'
  unfold κ kα
  refine ContinuousAt.continuousWithinAt ?_
  exact (continuousAt_inv₀ h0).mul ((continuousAt_const.sub (continuousAt_inv₀ h0)).rpow_const
    (Or.inl hb))

private lemma pow_bound {x c : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) (h : (x ^ (3 / 5 : ℝ)) ^ 5 ≤ c ^ 5) :
    x ^ (3 / 5 : ℝ) ≤ c :=
  (pow_le_pow_iff_left₀ (Real.rpow_nonneg hx _) hc (by norm_num)).mp h

private lemma rpow35_pow5 {x : ℝ} (hx : 0 ≤ x) : (x ^ (3 / 5 : ℝ)) ^ 5 = x ^ 3 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

private lemma κ_two : κ 2 ≤ 19 / 25 := by
  unfold κ kα
  have e1 : (1 : ℝ) - 2⁻¹ = 2⁻¹ := by norm_num
  rw [e1, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv]
  have hle : (2 : ℝ) ^ (3 / 5 : ℝ) ≤ 38 / 25 :=
    pow_bound (by norm_num) (by norm_num) (by rw [rpow35_pow5 (by norm_num)]; norm_num)
  linarith

private lemma κ_three : κ 3 ≤ 43 / 100 := by
  unfold κ kα
  have e1 : (1 : ℝ) - 3⁻¹ = (3 / 2)⁻¹ := by norm_num
  rw [e1, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 3 / 2), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3 / 2),
    inv_inv]
  have hle : (3 / 2 : ℝ) ^ (3 / 5 : ℝ) ≤ 129 / 100 :=
    pow_bound (by norm_num) (by norm_num) (by rw [rpow35_pow5 (by norm_num)]; norm_num)
  linarith

private lemma Genv_ge {u : ℝ} (hu : 1 ≤ u) : Genv u = Real.exp (-u) := by simp [Genv, hu]

private lemma Genv_lt {u : ℝ} (hu : u < 1) : Genv u = Real.exp (-2) := by simp [Genv, not_le.mpr hu]

private lemma Genv_nonneg (u : ℝ) : 0 ≤ Genv u := by
  unfold Genv; split_ifs <;> exact (Real.exp_pos _).le

private lemma Genv_le_one (u : ℝ) (hu : 0 ≤ u) : Genv u ≤ 1 := by
  unfold Genv
  split_ifs
  · exact Real.exp_le_one_iff.mpr (by linarith)
  · exact Real.exp_le_one_iff.mpr (by norm_num)

private lemma Genv_meas : Measurable Genv := by
  unfold Genv
  exact Measurable.ite (measurableSet_le measurable_const measurable_id)
    (Real.measurable_exp.comp measurable_neg) measurable_const

private lemma rpow_shift_integrable {r : ℝ} (hr : -1 < r) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => (t - 1) ^ r) volume a b := by
  have h := (intervalIntegral.intervalIntegrable_rpow' (a := a - 1) (b := b - 1) hr).comp_sub_right 1
  simpa using h

private lemma fα_integrable {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    IntervalIntegrable (fun t => kα α t * Genv (t - 1)) volume a b := by
  refine (rpow_shift_integrable (r := -α) (by linarith) a b).mono_fun ?_ ?_
  · refine Measurable.aestronglyMeasurable ?_
    unfold kα
    exact (measurable_inv.mul ((measurable_const.sub measurable_inv).pow_const _)).mul
      (Genv_meas.comp (measurable_id.sub_const 1))
  · refine (ae_restrict_iff' measurableSet_uIoc).mpr (Filter.Eventually.of_forall fun t ht => ?_)
    have ht1 : 1 ≤ t := by
      have := ht.1
      rcases le_total a b with h | h
      · rw [min_eq_left h] at this; linarith
      · rw [min_eq_right h] at this; linarith
    have hk := kα_nonneg α ht1
    have hG0 := Genv_nonneg (t - 1)
    have hG1 := Genv_le_one (t - 1) (by linarith)
    have hr : 0 ≤ (t - 1) ^ (-α) := Real.rpow_nonneg (by linarith) _
    simp only [Real.norm_eq_abs]
    rw [abs_of_nonneg (mul_nonneg hk hG0), abs_of_nonneg hr]
    calc kα α t * Genv (t - 1) ≤ kα α t * 1 := mul_le_mul_of_nonneg_left hG1 hk
      _ ≤ (t - 1) ^ (-α) := by rw [mul_one]; exact kα_le hα0 hα1.le ht1

private lemma int_exp (a b : ℝ) :
    ∫ t in a..b, Real.exp (-(t - 1)) = Real.exp (-(a - 1)) - Real.exp (-(b - 1)) := by
  have hderiv : ∀ x ∈ uIcc a b, HasDerivAt (fun t => -Real.exp (-(t - 1))) (Real.exp (-(x - 1))) x := by
    intro x _
    have h : HasDerivAt (fun t => -Real.exp (-(t - 1))) (-(Real.exp (-(x - 1)) * (-1))) x :=
      (((hasDerivAt_id x).sub_const 1).neg.exp).neg
    rwa [mul_neg_one, neg_neg] at h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun t : ℝ => Real.exp (-(t - 1))).intervalIntegrable a b)]
  ring

private lemma κexp_integrable {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t => κ t * Real.exp (-(t - 1))) volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le hab]
  refine (κ_contOn.mono fun t ht => lt_of_lt_of_le ha ht.1).mul ?_
  exact (by fun_prop : Continuous fun t : ℝ => Real.exp (-(t - 1))).continuousOn

/-- The tail above `s ≥ 2`, in two pieces. -/
private lemma tail {s R : ℝ} (hs : 2 ≤ s) (hsR : s ≤ R) :
    ∫ t in s..R, κ t * Genv (t - 1) ≤
      Real.exp (-(s - 1)) * (κ s * (1 - Real.exp (-1)) + κ (s + 1) * Real.exp (-1)) := by
  have hcongr : ∫ t in s..R, κ t * Genv (t - 1) = ∫ t in s..R, κ t * Real.exp (-(t - 1)) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hsR] at ht
    show κ t * Genv (t - 1) = κ t * Real.exp (-(t - 1))
    rw [Genv_ge (by linarith [ht.1])]
  rw [hcongr]
  have key : ∀ a b : ℝ, s ≤ a → a ≤ b →
      ∫ t in a..b, κ t * Real.exp (-(t - 1)) ≤ κ a * (Real.exp (-(a - 1)) - Real.exp (-(b - 1))) := by
    intro a b ha hab
    have ha1 : 1 < a := by linarith
    calc ∫ t in a..b, κ t * Real.exp (-(t - 1)) ≤ ∫ t in a..b, κ a * Real.exp (-(t - 1)) := by
          apply intervalIntegral.integral_mono_on hab (κexp_integrable ha1 hab)
            (((by fun_prop : Continuous fun t : ℝ => Real.exp (-(t - 1))).intervalIntegrable a b).const_mul _)
          intro t ht
          exact mul_le_mul_of_nonneg_right (κ_anti ha1 ht.1) (Real.exp_pos _).le
      _ = κ a * (Real.exp (-(a - 1)) - Real.exp (-(b - 1))) := by
          rw [intervalIntegral.integral_const_mul, int_exp]
  have hκs : 0 ≤ κ s := kα_nonneg _ (by linarith)
  have hκs1 : 0 ≤ κ (s + 1) := kα_nonneg _ (by linarith)
  have hE1 : 0 < Real.exp (-1) := Real.exp_pos _
  have hes : Real.exp (-s) = Real.exp (-(s - 1)) * Real.exp (-1) := by
    rw [← Real.exp_add]; ring_nf
  have hpos : 0 < Real.exp (-(s - 1)) := Real.exp_pos _
  rcases le_or_gt R (s + 1) with hR | hR
  · have h1 := key s R le_rfl hsR
    have hRe : Real.exp (-s) ≤ Real.exp (-(R - 1)) := Real.exp_le_exp.mpr (by linarith)
    have : κ s * (Real.exp (-(s - 1)) - Real.exp (-(R - 1))) ≤
        κ s * (Real.exp (-(s - 1)) - Real.exp (-s)) := mul_le_mul_of_nonneg_left (by linarith) hκs
    rw [hes] at this
    nlinarith [mul_nonneg (mul_nonneg hpos.le hκs1) hE1.le]
  · have h1 := key s (s + 1) le_rfl (by linarith)
    have h2 := key (s + 1) R (by linarith) hR.le
    rw [← intervalIntegral.integral_add_adjacent_intervals (κexp_integrable (by linarith) (by linarith))
      (κexp_integrable (by linarith) hR.le)]
    have h3 : κ (s + 1) * (Real.exp (-(s + 1 - 1)) - Real.exp (-(R - 1))) ≤
        κ (s + 1) * Real.exp (-s) := by
      apply mul_le_mul_of_nonneg_left _ hκs1
      have : Real.exp (-(s + 1 - 1)) = Real.exp (-s) := by ring_nf
      rw [this]; linarith [Real.exp_pos (-(R - 1))]
    have e2 : Real.exp (-(s + 1 - 1)) = Real.exp (-s) := by ring_nf
    rw [e2, hes] at h1
    rw [hes] at h3
    nlinarith

private lemma exp_one_bounds : 2.7182818283 < Real.exp 1 ∧ Real.exp 1 < 2.7182818286 :=
  ⟨Real.exp_one_gt_d9, Real.exp_one_lt_d9⟩

/-- The constant `e (κ₂ (1 - e⁻¹) + κ₃ e⁻¹) = κ₂ (e - 1) + κ₃`. -/
private lemma tailconst : Real.exp 1 * (κ 2 * (1 - Real.exp (-1)) + κ 3 * Real.exp (-1)) ≤ 1.7359 := by
  have h1 : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; norm_num
  have hk2 := κ_two
  have hk3 := κ_three
  have hk20 : 0 ≤ κ 2 := kα_nonneg _ (by norm_num)
  have he := exp_one_bounds
  have : Real.exp 1 * (κ 2 * (1 - Real.exp (-1)) + κ 3 * Real.exp (-1)) =
      κ 2 * (Real.exp 1 - 1) + κ 3 := by
    have : Real.exp 1 * (κ 2 * (1 - Real.exp (-1)) + κ 3 * Real.exp (-1)) =
        κ 2 * (Real.exp 1 - Real.exp 1 * Real.exp (-1)) + κ 3 * (Real.exp 1 * Real.exp (-1)) := by ring
    rw [this, h1]; ring
  rw [this]
  nlinarith

/-- `α = 3/5`, `s ≥ 2`. -/
private lemma main_ge2 {s R : ℝ} (hs : 2 ≤ s) (hsR : s ≤ R) :
    Real.exp s * GalphaTo (3 / 5) s R ≤ 9 / 10 := by
  have ht := tail hs hsR
  have hk2 : κ s ≤ κ 2 := κ_anti (by norm_num) hs
  have hk3 : κ (s + 1) ≤ κ 3 := κ_anti (by norm_num) (by linarith)
  have hE1 : 0 < Real.exp (-1) := Real.exp_pos _
  have hE1' : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hcomb : κ s * (1 - Real.exp (-1)) + κ (s + 1) * Real.exp (-1) ≤
      κ 2 * (1 - Real.exp (-1)) + κ 3 * Real.exp (-1) := by
    nlinarith
  have hss : Real.exp s * Real.exp (-(s - 1)) = Real.exp 1 := by rw [← Real.exp_add]; ring_nf
  have hG : GalphaTo (3 / 5) s R = (1 / 2) * ∫ t in s..R, κ t * Genv (t - 1) := rfl
  rw [hG]
  have hc := tailconst
  have hes : 0 < Real.exp s := Real.exp_pos s
  have hpos : 0 < Real.exp (-(s - 1)) := Real.exp_pos _
  calc Real.exp s * ((1 / 2) * ∫ t in s..R, κ t * Genv (t - 1))
      ≤ Real.exp s * ((1 / 2) * (Real.exp (-(s - 1)) *
          (κ s * (1 - Real.exp (-1)) + κ (s + 1) * Real.exp (-1)))) := by gcongr
    _ = (1 / 2) * (Real.exp s * Real.exp (-(s - 1))) *
          (κ s * (1 - Real.exp (-1)) + κ (s + 1) * Real.exp (-1)) := by ring
    _ ≤ (1 / 2) * Real.exp 1 * (κ 2 * (1 - Real.exp (-1)) + κ 3 * Real.exp (-1)) := by
        rw [hss]; gcongr
    _ ≤ 9 / 10 := by nlinarith

/-- The piece on `[s, 2]`. -/
private lemma low_piece {s : ℝ} (hs1 : 1 ≤ s) (hs2 : s < 2) :
    ∫ t in s..2, κ t * Genv (t - 1) ≤ Real.exp (-2) * ((5 / 2) * (1 - (s - 1) ^ (2 / 5 : ℝ))) := by
  have hint : IntervalIntegrable (fun t => κ t * Genv (t - 1)) volume s 2 :=
    fα_integrable (α := 3 / 5) (by norm_num) (by norm_num) hs1 (by norm_num)
  have hrint : IntervalIntegrable (fun t : ℝ => Real.exp (-2) * (t - 1) ^ (-(3 / 5 : ℝ))) volume s 2 :=
    (rpow_shift_integrable (by norm_num) s 2).const_mul _
  calc ∫ t in s..2, κ t * Genv (t - 1) ≤ ∫ t in s..2, Real.exp (-2) * (t - 1) ^ (-(3 / 5 : ℝ)) := by
        apply intervalIntegral.integral_mono_on_of_le_Ioo hs2.le hint hrint
        intro t ht
        have ht1 : 1 ≤ t := le_trans hs1 ht.1.le
        have hk : κ t ≤ (t - 1) ^ (-(3 / 5 : ℝ)) := kα_le (by norm_num) (by norm_num) ht1
        rw [Genv_lt (by linarith [ht.2])]
        nlinarith [hk, Real.exp_pos (-2)]
    _ = Real.exp (-2) * ((5 / 2) * (1 - (s - 1) ^ (2 / 5 : ℝ))) := by
        rw [intervalIntegral.integral_const_mul]
        congr 1
        rw [intervalIntegral.integral_comp_sub_right (fun x : ℝ => x ^ (-(3 / 5 : ℝ))) 1,
          integral_rpow (r := -(3 / 5 : ℝ)) (Or.inl (by norm_num))]
        norm_num <;> ring

/-- The whole integral for `1 ≤ s < 2`. -/
private lemma int_lt2 {s R : ℝ} (hs1 : 1 ≤ s) (hs2 : s < 2) (hsR : s ≤ R) :
    ∫ t in s..R, κ t * Genv (t - 1) ≤ Real.exp (-2) * ((5 / 2) * (1 - (s - 1) ^ (2 / 5 : ℝ))) +
      Real.exp (-1) * (κ 2 * (1 - Real.exp (-1)) + κ 3 * Real.exp (-1)) := by
  have hint : ∀ a b : ℝ, 1 ≤ a → 1 ≤ b → IntervalIntegrable (fun t => κ t * Genv (t - 1)) volume a b :=
    fun a b ha hb => fα_integrable (α := 3 / 5) (by norm_num) (by norm_num) ha hb
  have hnn : ∀ t, 1 ≤ t → 0 ≤ κ t * Genv (t - 1) := fun t ht => mul_nonneg (kα_nonneg _ ht) (Genv_nonneg _)
  have hR'2 : 2 ≤ max R 2 := le_max_right _ _
  have hRR' : R ≤ max R 2 := le_max_left _ _
  have hext : ∫ t in s..R, κ t * Genv (t - 1) ≤ ∫ t in s..(max R 2), κ t * Genv (t - 1) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint s R hs1 (le_trans hs1 hsR))
      (hint R (max R 2) (le_trans hs1 hsR) (by linarith))]
    have : 0 ≤ ∫ t in R..(max R 2), κ t * Genv (t - 1) :=
      intervalIntegral.integral_nonneg hRR' (fun t ht => hnn t (by linarith [ht.1]))
    linarith
  have hsplit : ∫ t in s..(max R 2), κ t * Genv (t - 1) =
      (∫ t in s..2, κ t * Genv (t - 1)) + ∫ t in (2 : ℝ)..(max R 2), κ t * Genv (t - 1) :=
    (intervalIntegral.integral_add_adjacent_intervals (hint s 2 hs1 (by norm_num))
      (hint 2 (max R 2) (by norm_num) (by linarith))).symm
  have htail := tail (le_refl (2 : ℝ)) hR'2
  have e21 : Real.exp (-((2 : ℝ) - 1)) = Real.exp (-1) := by norm_num
  rw [e21, show (2 : ℝ) + 1 = 3 by norm_num] at htail
  have hlow := low_piece hs1 hs2
  linarith

/-- The cubic in `w`, with a sum-of-squares certificate. -/
private lemma poly_bound {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    (0.36788 * (1 - w ^ 2) + w ^ 2) * (4.2359 - 2.5 * w) ≤ 1.8 := by
  nlinarith [mul_nonneg hw0 (sq_nonneg (w - 0.9)), sq_nonneg (w - 1.07924)]

/-- Convexity of `exp` on `[−1, 0]` and `u ≤ w²`. -/
private lemma exp_bound {u w : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hw1 : w ≤ 1) (hw0 : 0 ≤ w) (huw : u ≤ w ^ 2) :
    Real.exp (u - 1) ≤ 0.36788 * (1 - w ^ 2) + w ^ 2 := by
  have hconv : Real.exp (u - 1) ≤ (1 - u) * Real.exp (-1) + u := by
    have h := convexOn_exp.2 (mem_univ (-1 : ℝ)) (mem_univ (0 : ℝ)) (sub_nonneg.mpr hu1) hu0
      (by ring : (1 - u) + u = 1)
    simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one, mul_neg] at h
    have e : -(1 - u) = u - 1 := by ring
    rw [e] at h
    exact h
  have he := exp_one_bounds
  have hE1 : Real.exp (-1) ≤ 0.36788 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
    norm_num
    linarith [he.1]
  have hE1lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have h1 : (1 - u) * Real.exp (-1) + u ≤ Real.exp (-1) + (1 - Real.exp (-1)) * w ^ 2 := by
    nlinarith
  have hw2 : 0 ≤ 1 - w ^ 2 := by nlinarith
  have h2 : Real.exp (-1) + (1 - Real.exp (-1)) * w ^ 2 ≤ 0.36788 * (1 - w ^ 2) + w ^ 2 := by
    nlinarith
  linarith

/-- `α = 3/5`, `1 ≤ s < 2`. -/
private lemma main_lt2 {s R : ℝ} (hs1 : 1 ≤ s) (hs2 : s < 2) (hsR : s ≤ R) :
    Real.exp s * GalphaTo (3 / 5) s R ≤ 9 / 10 := by
  have hu0 : 0 ≤ s - 1 := by linarith
  have hu1 : s - 1 ≤ 1 := by linarith
  have hw0 : 0 ≤ (s - 1) ^ (2 / 5 : ℝ) := Real.rpow_nonneg hu0 _
  have hw1 : (s - 1) ^ (2 / 5 : ℝ) ≤ 1 := Real.rpow_le_one hu0 hu1 (by norm_num)
  have huw : s - 1 ≤ ((s - 1) ^ (2 / 5 : ℝ)) ^ 2 := by
    have h1 : ((s - 1) ^ (2 / 5 : ℝ)) ^ 2 = (s - 1) ^ (4 / 5 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hu0]; norm_num
    rw [h1]
    calc s - 1 = (s - 1) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (s - 1) ^ (4 / 5 : ℝ) := Real.rpow_le_rpow_of_exponent_ge' hu0 hu1 (by norm_num) (by norm_num)
  have hexp := exp_bound hu0 hu1 hw1 hw0 huw
  have hpoly := poly_bound hw0 hw1
  have hint := int_lt2 hs1 hs2 hsR
  have hc := tailconst
  have hes2 : Real.exp s * Real.exp (-2) = Real.exp ((s - 1) - 1) := by rw [← Real.exp_add]; ring_nf
  have hes1 : Real.exp s * Real.exp (-1) = Real.exp ((s - 1) - 1) * Real.exp 1 := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  have hE1pos : 0 < Real.exp (-1) := Real.exp_pos _
  have hE1lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hA0 : 0 ≤ κ 2 * (1 - Real.exp (-1)) + κ 3 * Real.exp (-1) :=
    add_nonneg (mul_nonneg (kα_nonneg _ (by norm_num)) (by linarith))
      (mul_nonneg (kα_nonneg _ (by norm_num)) hE1pos.le)
  generalize hA : κ 2 * (1 - Real.exp (-1)) + κ 3 * Real.exp (-1) = A at hint hc hA0
  generalize hw : (s - 1) ^ (2 / 5 : ℝ) = w at hint hw0 hw1 hexp hpoly
  have hG : GalphaTo (3 / 5) s R = (1 / 2) * ∫ t in s..R, κ t * Genv (t - 1) := rfl
  rw [hG]
  have hexp_pos : 0 < Real.exp ((s - 1) - 1) := Real.exp_pos _
  have hfac : (5 / 2) * (1 - w) + Real.exp 1 * A ≤ 4.2359 - 2.5 * w := by linarith
  have hQ : 0 ≤ 4.2359 - 2.5 * w := by linarith
  have hstep : Real.exp ((s - 1) - 1) * ((5 / 2) * (1 - w) + Real.exp 1 * A) ≤
      (0.36788 * (1 - w ^ 2) + w ^ 2) * (4.2359 - 2.5 * w) :=
    le_trans (mul_le_mul_of_nonneg_left hfac hexp_pos.le) (mul_le_mul_of_nonneg_right hexp hQ)
  have hes : 0 ≤ Real.exp s := (Real.exp_pos s).le
  calc Real.exp s * ((1 / 2) * ∫ t in s..R, κ t * Genv (t - 1))
      ≤ Real.exp s * ((1 / 2) * (Real.exp (-2) * ((5 / 2) * (1 - w)) + Real.exp (-1) * A)) := by
        apply mul_le_mul_of_nonneg_left _ hes
        exact mul_le_mul_of_nonneg_left hint (by norm_num)
    _ = (1 / 2) * (Real.exp ((s - 1) - 1) * ((5 / 2) * (1 - w) + Real.exp 1 * A)) := by
        have : Real.exp s * ((1 / 2) * (Real.exp (-2) * ((5 / 2) * (1 - w)) + Real.exp (-1) * A)) =
            (1 / 2) * ((Real.exp s * Real.exp (-2)) * ((5 / 2) * (1 - w)) +
              (Real.exp s * Real.exp (-1)) * A) := by ring
        rw [this, hes2, hes1]; ring
    _ ≤ (1 / 2) * ((0.36788 * (1 - w ^ 2) + w ^ 2) * (4.2359 - 2.5 * w)) :=
        mul_le_mul_of_nonneg_left hstep (by norm_num)
    _ ≤ 9 / 10 := by linarith

end P246hGalpha

open P246hGalpha

private theorem P246hTree.p246h_galpha_bound (α s R : ℝ) (hα1 : 1 / 2 ≤ α) (hα : α ≤ 3 / 5) (hs : 1 ≤ s) (hsR : s ≤ R) :
    Real.exp s * P246hTree.HalfSieve.GalphaTo α s R ≤ 9 / 10 := by
  have hα0 : 0 < α := by linarith
  have hmono : P246hTree.HalfSieve.GalphaTo α s R ≤
      P246hTree.HalfSieve.GalphaTo (3 / 5) s R := by
    unfold P246hTree.HalfSieve.GalphaTo
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply intervalIntegral.integral_mono_on hsR
      (fα_integrable (α := α) hα0 (by linarith) hs (le_trans hs hsR))
      (fα_integrable (α := 3 / 5) (by norm_num) (by norm_num) hs (le_trans hs hsR))
    intro t ht
    exact mul_le_mul_of_nonneg_right (kα_mono hα0 hα (le_trans hs ht.1)) (Genv_nonneg _)
  have h35 : Real.exp s * P246hTree.HalfSieve.GalphaTo (3 / 5) s R ≤ 9 / 10 := by
    rcases le_or_gt 2 s with h2 | h2
    · exact main_ge2 h2 hsR
    · exact main_lt2 hs h2 hsR
  calc Real.exp s * P246hTree.HalfSieve.GalphaTo α s R
      ≤ Real.exp s * P246hTree.HalfSieve.GalphaTo (3 / 5) s R :=
        mul_le_mul_of_nonneg_left hmono (Real.exp_pos s).le
    _ ≤ 9 / 10 := h35
end S_galpha_bound

-- ===== P246hTree.p246h_g_decay =====
section S_g_decay
namespace P246hGDecay

open P246hTree.HalfSieve MeasureTheory Set

private lemma Genv_nonneg (u : ℝ) : 0 ≤ Genv u := by
  unfold Genv; split_ifs <;> exact (Real.exp_pos _).le

private lemma Genv_ge {u : ℝ} (hu : 1 ≤ u) : Genv u = Real.exp (-u) := by simp [Genv, hu]

private lemma Genv_le_one (u : ℝ) (hu : 0 ≤ u) : Genv u ≤ 1 := by
  unfold Genv
  split_ifs
  · exact Real.exp_le_one_iff.mpr (by linarith)
  · exact Real.exp_le_one_iff.mpr (by norm_num)

/-- `G(u) ≥ e^{-2}` for `u ≤ 2`. -/
private lemma Genv_ge_exp2 {u : ℝ} (hu : u ≤ 2) : Real.exp (-2) ≤ Genv u := by
  unfold Genv
  split_ifs
  · exact Real.exp_le_exp.mpr (by linarith)
  · exact le_rfl

private lemma Genv_meas : Measurable Genv := by
  unfold Genv
  exact Measurable.ite (measurableSet_le measurable_const measurable_id)
    (Real.measurable_exp.comp measurable_neg) measurable_const

/-- `1/√(t(t-1)) = t⁻¹ (1 - 1/t)^{-1/2}` for `t ≥ 1`. -/
private lemma ker_eq {t : ℝ} (ht : 1 ≤ t) :
    1 / Real.sqrt (t * (t - 1)) = t⁻¹ * (1 - t⁻¹) ^ (-(1 / 2 : ℝ)) := by
  rcases eq_or_lt_of_le ht with rfl | ht'
  · have h0 : (0 : ℝ) ^ (-(1 / 2 : ℝ)) = 0 := Real.zero_rpow (by norm_num)
    simp [h0]
  · have ht0 : 0 < t := by linarith
    have h1 : 0 < t - 1 := by linarith
    have hfrac : 1 - t⁻¹ = (t - 1) / t := by field_simp
    have hs : Real.sqrt (t * (t - 1)) = Real.sqrt t * Real.sqrt (t - 1) := Real.sqrt_mul ht0.le _
    have hr : (1 - t⁻¹) ^ (-(1 / 2 : ℝ)) = Real.sqrt t / Real.sqrt (t - 1) := by
      rw [hfrac, Real.rpow_neg (div_nonneg h1.le ht0.le), ← Real.sqrt_eq_rpow, Real.sqrt_div h1.le,
        inv_div]
    have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
    have hst1 : 0 < Real.sqrt (t - 1) := Real.sqrt_pos.mpr h1
    have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht0.le
    rw [hs, hr]
    calc 1 / (Real.sqrt t * Real.sqrt (t - 1))
        = (Real.sqrt t * Real.sqrt t)⁻¹ * (Real.sqrt t / Real.sqrt (t - 1)) := by
          field_simp
      _ = t⁻¹ * (Real.sqrt t / Real.sqrt (t - 1)) := by rw [hsq]

private lemma rpow_shift_integrable {r : ℝ} (hr : -1 < r) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => (t - 1) ^ r) volume a b := by
  have h := (intervalIntegral.intervalIntegrable_rpow' (a := a - 1) (b := b - 1) hr).comp_sub_right 1
  simpa using h

/-- The `α = 1/2` kernel times `G(t - 1)` is integrable on `[a, b] ⊂ [1, ∞)`. -/
private lemma half_integrable {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    IntervalIntegrable (fun t => t⁻¹ * (1 - t⁻¹) ^ (-(1 / 2 : ℝ)) * Genv (t - 1)) volume a b := by
  refine (rpow_shift_integrable (r := -(1 / 2 : ℝ)) (by norm_num) a b).mono_fun ?_ ?_
  · refine Measurable.aestronglyMeasurable ?_
    exact (measurable_inv.mul ((measurable_const.sub measurable_inv).pow_const _)).mul
      (Genv_meas.comp (measurable_id.sub_const 1))
  · refine (ae_restrict_iff' measurableSet_uIoc).mpr (Filter.Eventually.of_forall fun t ht => ?_)
    have ht1 : 1 ≤ t := by
      have := ht.1
      rcases le_total a b with h | h
      · rw [min_eq_left h] at this; linarith
      · rw [min_eq_right h] at this; linarith
    have ht0 : 0 < t := by linarith
    have hG0 := Genv_nonneg (t - 1)
    have hG1 := Genv_le_one (t - 1) (by linarith)
    have hr : 0 ≤ (t - 1) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by linarith) _
    have hk0 : 0 ≤ t⁻¹ * (1 - t⁻¹) ^ (-(1 / 2 : ℝ)) := by
      rw [← ker_eq ht1]; exact div_nonneg zero_le_one (Real.sqrt_nonneg _)
    have hk : t⁻¹ * (1 - t⁻¹) ^ (-(1 / 2 : ℝ)) ≤ (t - 1) ^ (-(1 / 2 : ℝ)) := by
      rw [← ker_eq ht1]
      rcases eq_or_lt_of_le ht1 with h | h
      · subst h; norm_num
      · have h1 : 0 < t - 1 := by linarith
        rw [Real.rpow_neg h1.le, ← Real.sqrt_eq_rpow, inv_eq_one_div]
        apply one_div_le_one_div_of_le (Real.sqrt_pos.mpr h1)
        rw [Real.sqrt_mul ht0.le]
        have : 1 ≤ Real.sqrt t := Real.one_le_sqrt.mpr ht1
        nlinarith [Real.sqrt_nonneg (t - 1)]
    simp only [Real.norm_eq_abs]
    rw [abs_of_nonneg (mul_nonneg hk0 hG0), abs_of_nonneg hr]
    calc t⁻¹ * (1 - t⁻¹) ^ (-(1 / 2 : ℝ)) * Genv (t - 1)
        ≤ t⁻¹ * (1 - t⁻¹) ^ (-(1 / 2 : ℝ)) * 1 := mul_le_mul_of_nonneg_left hG1 hk0
      _ ≤ (t - 1) ^ (-(1 / 2 : ℝ)) := by rw [mul_one]; exact hk

private lemma exp_neg_two_ge : (0.1353 : ℝ) ≤ Real.exp (-2) := by
  have h := Real.exp_one_lt_d9
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have hpos : 0 < Real.exp 1 := Real.exp_pos 1
  have h3 : Real.exp 2 < 7.39 := by rw [h2]; nlinarith
  rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos 2)]
  norm_num
  linarith

end P246hGDecay

open P246hGDecay

private theorem P246hTree.p246h_g_decay (j : ℕ) (u : ℝ) (hu : (if Odd j then (1 : ℝ) else 0) ≤ u) :
    P246hTree.HalfSieve.gfun j u ≤
      11 * (9 / 10 : ℝ) ^ j * P246hTree.HalfSieve.Genv u := by
  induction j generalizing u with
  | zero =>
    have hu0 : 0 ≤ u := by simpa using hu
    simp only [pow_zero, mul_one]
    unfold P246hTree.HalfSieve.gfun
    split_ifs with h2
    · have hs2 : Real.sqrt 2 ≤ 1.4143 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hsu : 0 ≤ Real.sqrt u := Real.sqrt_nonneg u
      have hG := Genv_ge_exp2 h2
      have he := exp_neg_two_ge
      nlinarith
    · nlinarith [Genv_nonneg u]
  | succ j ih =>
    obtain ⟨_, _, hnn, hsupp, _, hint⟩ := P246hTree.p246h_g_basic j
    set c : ℝ := if Even j then (1 : ℝ) else 2 with hc
    have hc1 : 1 ≤ c := by rw [hc]; split_ifs <;> norm_num
    have hc2 : c ≤ 2 := by rw [hc]; split_ifs <;> norm_num
    set m := max u c with hm
    have hm1 : 1 ≤ m := le_trans hc1 (le_max_right _ _)
    have hdef : P246hTree.HalfSieve.gfun (j + 1) u =
        (1 / 2) * ∫ t in m..((j : ℝ) + 3),
          P246hTree.HalfSieve.gfun j (t - 1) / Real.sqrt (t * (t - 1)) := by
      simp only [P246hTree.HalfSieve.gfun, hm, hc]
    have hj3 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    -- `e^{-m} ≤ G(u)`
    have hem : Real.exp (-m) ≤ P246hTree.HalfSieve.Genv u := by
      by_cases hje : Even j
      · have hc' : c = 1 := by rw [hc, if_pos hje]
        have hodd : Odd (j + 1) := hje.add_one
        have hu1 : 1 ≤ u := by simpa [hodd] using hu
        have : m = u := by rw [hm, hc']; exact max_eq_left hu1
        rw [this, Genv_ge hu1]
      · have hc' : c = 2 := by rw [hc, if_neg hje]
        rcases le_total 2 u with h | h
        · have : m = u := by rw [hm, hc']; exact max_eq_left h
          rw [this, Genv_ge (by linarith)]
        · have : m = 2 := by rw [hm, hc']; exact max_eq_right h
          rw [this]; exact Genv_ge_exp2 h
    have hG0 := Genv_nonneg u
    have hpow : (0 : ℝ) ≤ 11 * (9 / 10 : ℝ) ^ j := by positivity
    rcases le_or_gt m ((j : ℝ) + 3) with hmj | hmj
    · -- the integrand bound
      have hbd : ∀ t ∈ Set.Icc m ((j : ℝ) + 3),
          P246hTree.HalfSieve.gfun j (t - 1) / Real.sqrt (t * (t - 1)) ≤
            11 * (9 / 10 : ℝ) ^ j *
              (t⁻¹ * (1 - t⁻¹) ^ (-(1 / 2 : ℝ)) * P246hTree.HalfSieve.Genv (t - 1)) := by
        intro t ht
        have htm : m ≤ t := ht.1
        have ht1 : 1 ≤ t := le_trans hm1 htm
        have htc : c ≤ t := le_trans (le_max_right _ _) htm
        have hdom : (if Odd j then (1 : ℝ) else 0) ≤ t - 1 := by
          split_ifs with hoj
          · have : ¬ Even j := Nat.not_even_iff_odd.mpr hoj
            have hc' : c = 2 := by rw [hc, if_neg this]
            linarith
          · linarith
        have hg := ih (t - 1) hdom
        have hk0 : 0 ≤ 1 / Real.sqrt (t * (t - 1)) := div_nonneg zero_le_one (Real.sqrt_nonneg _)
        rw [← ker_eq ht1]
        calc P246hTree.HalfSieve.gfun j (t - 1) / Real.sqrt (t * (t - 1))
            = P246hTree.HalfSieve.gfun j (t - 1) * (1 / Real.sqrt (t * (t - 1))) := by
              rw [div_eq_mul_one_div]
          _ ≤ 11 * (9 / 10 : ℝ) ^ j * P246hTree.HalfSieve.Genv (t - 1) *
                (1 / Real.sqrt (t * (t - 1))) := mul_le_mul_of_nonneg_right hg hk0
          _ = 11 * (9 / 10 : ℝ) ^ j *
              ((1 / Real.sqrt (t * (t - 1))) * P246hTree.HalfSieve.Genv (t - 1)) := by ring
      have hI := intervalIntegral.integral_mono_on hmj (hint m ((j : ℝ) + 3) hm1 (by linarith))
        ((half_integrable hm1 (by linarith)).const_mul (11 * (9 / 10 : ℝ) ^ j)) hbd
      rw [intervalIntegral.integral_const_mul] at hI
      have hGa := P246hTree.p246h_galpha_bound (1 / 2) m ((j : ℝ) + 3) le_rfl
        (by norm_num) hm1 hmj
      unfold P246hTree.HalfSieve.GalphaTo at hGa
      set J := ∫ t in m..((j : ℝ) + 3),
        t⁻¹ * (1 - t⁻¹) ^ (-(1 / 2 : ℝ)) * P246hTree.HalfSieve.Genv (t - 1) with hJ
      have hJb : (1 / 2) * J ≤ (9 / 10) * Real.exp (-m) := by
        have h' := mul_le_mul_of_nonneg_left hGa (Real.exp_pos (-m)).le
        have e : Real.exp (-m) * (Real.exp m * ((1 / 2) * J)) = (1 / 2) * J := by
          rw [← mul_assoc, show Real.exp (-m) * Real.exp m = 1 by rw [← Real.exp_add]; simp, one_mul]
        rw [e] at h'
        linarith
      rw [hdef]
      have hemG : (9 / 10) * Real.exp (-m) ≤ (9 / 10) * P246hTree.HalfSieve.Genv u :=
        mul_le_mul_of_nonneg_left hem (by norm_num)
      calc (1 / 2) * ∫ t in m..((j : ℝ) + 3),
            P246hTree.HalfSieve.gfun j (t - 1) / Real.sqrt (t * (t - 1))
          ≤ (1 / 2) * (11 * (9 / 10 : ℝ) ^ j * J) := by
            apply mul_le_mul_of_nonneg_left hI (by norm_num)
        _ = 11 * (9 / 10 : ℝ) ^ j * ((1 / 2) * J) := by ring
        _ ≤ 11 * (9 / 10 : ℝ) ^ j * ((9 / 10) * P246hTree.HalfSieve.Genv u) :=
            mul_le_mul_of_nonneg_left (le_trans hJb hemG) hpow
        _ = 11 * (9 / 10 : ℝ) ^ (j + 1) * P246hTree.HalfSieve.Genv u := by ring
    · -- above the support
      have hu3 : ((j + 1 : ℕ) : ℝ) + 2 ≤ u := by
        have : (j : ℝ) + 3 < u := by
          rcases le_total u c with h | h
          · rw [hm, max_eq_right h] at hmj; linarith
          · rw [hm, max_eq_left h] at hmj; exact hmj
        push_cast; linarith
      obtain ⟨_, _, _, hsupp', _, _⟩ := P246hTree.p246h_g_basic (j + 1)
      rw [hsupp' u hu3]
      exact mul_nonneg (by positivity) hG0
end S_g_decay

-- ===== P246hTree.p246h_phi_two =====
section S_phi_two
namespace P246hPhiTwo

open P246hTree.HalfSieve MeasureTheory Set

private lemma sum_two_mul (f : ℕ → ℝ) (N : ℕ) :
    ∑ j ∈ Finset.range (2 * N), f j =
      ∑ i ∈ Finset.range N, f (2 * i) + ∑ i ∈ Finset.range N, f (2 * i + 1) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, Finset.sum_range_succ]
    ring

private lemma unfold_odd (i : ℕ) (x : ℝ) : gfun (2 * i + 1) x =
    (1 / 2) * ∫ t in (max x 1)..(((2 * i : ℕ) : ℝ) + 3),
      gfun (2 * i) (t - 1) / Real.sqrt (t * (t - 1)) := by
  have h : gfun (2 * i + 1) x =
      (1 / 2) * ∫ t in (max x (if Even (2 * i) then (1 : ℝ) else 2))..(((2 * i : ℕ) : ℝ) + 3),
        gfun (2 * i) (t - 1) / Real.sqrt (t * (t - 1)) := rfl
  rw [h, if_pos (even_two_mul i)]

private lemma unfold_even (i : ℕ) (x : ℝ) : gfun (2 * i + 1 + 1) x =
    (1 / 2) * ∫ t in (max x 2)..(((2 * i + 1 : ℕ) : ℝ) + 3),
      gfun (2 * i + 1) (t - 1) / Real.sqrt (t * (t - 1)) := by
  have h : gfun (2 * i + 1 + 1) x =
      (1 / 2) * ∫ t in (max x (if Even (2 * i + 1) then (1 : ℝ) else 2))..(((2 * i + 1 : ℕ) : ℝ) + 3),
        gfun (2 * i + 1) (t - 1) / Real.sqrt (t * (t - 1)) := rfl
  have hne : ¬ Even (2 * i + 1) := Nat.not_even_iff_odd.mpr (odd_two_mul_add_one i)
  rw [h, if_neg hne]

private lemma gfun0_eq {u : ℝ} (hu : u ≤ 2) : gfun 0 u = Real.sqrt 2 - Real.sqrt u := by
  show (if u ≤ 2 then Real.sqrt 2 - Real.sqrt u else 0) = _
  rw [if_pos hu]

private lemma even_const (i : ℕ) {x : ℝ} (hx : x ≤ 2) : gfun (2 * i + 1 + 1) x = gfun (2 * i + 1 + 1) 2 := by
  rw [unfold_even, unfold_even, max_eq_right hx, max_self]

/-- The even sum on `(-∞, 2]`. -/
private lemma E_eq (n : ℕ) {x : ℝ} (hx : x ≤ 2) :
    ∑ i ∈ Finset.range (n + 1), gfun (2 * i) x =
      (Real.sqrt 2 - Real.sqrt x) + ∑ i ∈ Finset.range (n + 1), gfun (2 * i) 2 := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [mul_zero]
  rw [gfun0_eq hx, gfun0_eq le_rfl, sub_self, add_zero]
  have h : ∀ i ∈ Finset.range n, gfun (2 * (i + 1)) x = gfun (2 * (i + 1)) 2 := fun i _ => by
    rw [show 2 * (i + 1) = 2 * i + 1 + 1 by ring]; exact even_const i hx
  rw [Finset.sum_congr rfl h]
  ring

private lemma rpow_shift_integrable {r : ℝ} (hr : -1 < r) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => (t - 1) ^ r) volume a b := by
  have h := (intervalIntegral.intervalIntegrable_rpow' (a := a - 1) (b := b - 1) hr).comp_sub_right 1
  simpa using h

private lemma inv_sqrt_le {t : ℝ} (ht : 1 ≤ t) :
    1 / Real.sqrt (t * (t - 1)) ≤ (t - 1) ^ (-(1 / 2 : ℝ)) := by
  rcases eq_or_lt_of_le ht with rfl | ht'
  · rw [sub_self, mul_zero, Real.sqrt_zero, div_zero]; exact Real.rpow_nonneg le_rfl _
  · have h1 : 0 < t - 1 := by linarith
    rw [Real.rpow_neg h1.le, ← Real.sqrt_eq_rpow, Real.sqrt_mul (by linarith), inv_eq_one_div]
    apply one_div_le_one_div_of_le (Real.sqrt_pos.mpr h1)
    have : 1 ≤ Real.sqrt t := Real.one_le_sqrt.mpr ht
    nlinarith [Real.sqrt_nonneg (t - 1)]

private lemma k_integrable {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    IntervalIntegrable (fun t : ℝ => 1 / Real.sqrt (t * (t - 1))) volume a b := by
  refine (rpow_shift_integrable (r := -(1 / 2 : ℝ)) (by norm_num) a b).mono_fun ?_ ?_
  · exact (measurable_const.div (Real.continuous_sqrt.measurable.comp
      (measurable_id.mul (measurable_id.sub_const 1)))).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_uIoc).mpr (Filter.Eventually.of_forall fun t ht => ?_)
    have ht1 : 1 ≤ t := by
      have := ht.1
      rcases le_total a b with h | h
      · rw [min_eq_left h] at this; linarith
      · rw [min_eq_right h] at this; linarith
    simp only [Real.norm_eq_abs]
    rw [abs_of_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg _)),
      abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
    exact inv_sqrt_le ht1

private lemma k_contOn : ContinuousOn (fun t : ℝ => 1 / Real.sqrt (t * (t - 1))) (Ioi 1) := by
  intro t ht
  have ht1 : (1 : ℝ) < t := ht
  have hpos : 0 < t * (t - 1) := mul_pos (by linarith) (by linarith)
  refine ContinuousAt.continuousWithinAt ?_
  refine continuousAt_const.div ?_ (Real.sqrt_pos.mpr hpos).ne'
  exact (Real.continuous_sqrt.comp (continuous_id.mul (continuous_id.sub continuous_const))).continuousAt

/-- `J(x) = ∫_x^2 dt/√(t(t-1))`. -/
private noncomputable def J (x : ℝ) : ℝ := ∫ t in x..2, 1 / Real.sqrt (t * (t - 1))

private lemma int_inv_sqrt {x : ℝ} (hx : 1 ≤ x) (hx2 : x ≤ 2) :
    ∫ t in x..2, 1 / Real.sqrt t = 2 * (Real.sqrt 2 - Real.sqrt x) := by
  have hcongr : ∫ t in x..2, 1 / Real.sqrt t = ∫ t in x..2, t ^ (-(1 / 2 : ℝ)) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hx2] at ht
    have ht0 : 0 ≤ t := by linarith [ht.1]
    beta_reduce
    rw [Real.rpow_neg ht0, ← Real.sqrt_eq_rpow, one_div]
  rw [hcongr, integral_rpow (r := -(1 / 2 : ℝ)) (Or.inl (by norm_num)), Real.sqrt_eq_rpow,
    Real.sqrt_eq_rpow]
  norm_num <;> ring

/-- `∫_1^2 J(x)/√x dx = 4 - 2 J(1)`, by parts. -/
private lemma int_J (hJ : True) : ∫ x in (1 : ℝ)..2, J x * (1 / Real.sqrt x) = 4 - 2 * J 1 := by
  have hkint := k_integrable (le_refl (1 : ℝ)) (by norm_num : (1 : ℝ) ≤ 2)
  have hJc : ContinuousOn J (uIcc 1 2) := by
    have h := intervalIntegral.continuousOn_primitive_interval_left (μ := volume)
      (f := fun t : ℝ => 1 / Real.sqrt (t * (t - 1))) (a := 1) (b := 2) (by
        rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)]
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mp hkint)
    exact h
  have hvc : ContinuousOn (fun x : ℝ => 2 * Real.sqrt x) (uIcc 1 2) :=
    (continuous_const.mul Real.continuous_sqrt).continuousOn
  have hJd : ∀ x ∈ Ioo (min (1 : ℝ) 2) (max 1 2),
      HasDerivAt J (-(1 / Real.sqrt (x * (x - 1)))) x := by
    intro x hx
    rw [min_eq_left (by norm_num), max_eq_right (by norm_num)] at hx
    have hx1 : 1 < x := hx.1
    exact intervalIntegral.integral_hasDerivAt_left (k_integrable hx1.le (by norm_num))
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi k_contOn x hx1)
      (k_contOn.continuousAt (Ioi_mem_nhds hx1))
  have hvd : ∀ x ∈ Ioo (min (1 : ℝ) 2) (max 1 2),
      HasDerivAt (fun x : ℝ => 2 * Real.sqrt x) (1 / Real.sqrt x) x := by
    intro x hx
    rw [min_eq_left (by norm_num), max_eq_right (by norm_num)] at hx
    have hx0 : x ≠ 0 := by linarith [hx.1]
    have h := (Real.hasDerivAt_sqrt hx0).const_mul 2
    have e : (2 : ℝ) * (1 / (2 * Real.sqrt x)) = 1 / Real.sqrt x := by ring
    rw [e] at h
    exact h
  have hvint : IntervalIntegrable (fun x : ℝ => 1 / Real.sqrt x) volume 1 2 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (by norm_num)]
    intro x hx
    have : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith [hx.1])
    exact (continuousAt_const.div Real.continuous_sqrt.continuousAt this.ne').continuousWithinAt
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hJc hvc hJd hvd
    hkint.neg hvint
  rw [hparts]
  have hJ2 : J 2 = 0 := by unfold J; simp
  have hrest : ∫ x in (1 : ℝ)..2, (-(1 / Real.sqrt (x * (x - 1)))) * (2 * Real.sqrt x) = -4 := by
    have hcongr : ∫ x in (1 : ℝ)..2, (-(1 / Real.sqrt (x * (x - 1)))) * (2 * Real.sqrt x) =
        ∫ x in (1 : ℝ)..2, -2 * (x - 1) ^ (-(1 / 2 : ℝ)) := by
      apply intervalIntegral.integral_congr_ae
      refine Filter.Eventually.of_forall fun x hx => ?_
      rw [uIoc_of_le (by norm_num)] at hx
      have hx1 : 1 < x := hx.1
      have hx0 : 0 < x := by linarith
      have h1 : 0 < x - 1 := by linarith
      beta_reduce
      rw [Real.rpow_neg h1.le, ← Real.sqrt_eq_rpow, Real.sqrt_mul hx0.le]
      have := Real.sqrt_pos.mpr hx0
      have := Real.sqrt_pos.mpr h1
      field_simp
    rw [hcongr, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) 1,
      integral_rpow (r := -(1 / 2 : ℝ)) (Or.inl (by norm_num))]
    norm_num
  rw [hrest, hJ2, Real.sqrt_one]
  ring

/-- The odd functions on `[1, 2]`. -/
private lemma O_step (i : ℕ) {x : ℝ} (hx1 : 1 ≤ x) (hx2 : x ≤ 2) :
    gfun (2 * i + 1) x = gfun (2 * i + 1) 2 +
      (1 / 2) * ∫ t in x..2, gfun (2 * i) (t - 1) / Real.sqrt (t * (t - 1)) := by
  have hint := (P246hTree.p246h_g_basic (2 * i)).2.2.2.2.2
  have hB : (1 : ℝ) ≤ ((2 * i : ℕ) : ℝ) + 3 := by
    have : (0 : ℝ) ≤ ((2 * i : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  rw [unfold_odd, unfold_odd, max_eq_left hx1, max_eq_left (by norm_num : (1 : ℝ) ≤ 2),
    ← intervalIntegral.integral_add_adjacent_intervals (hint x 2 hx1 (by norm_num))
      (hint 2 _ (by norm_num) hB)]
  ring

end P246hPhiTwo

open P246hPhiTwo P246hTree.HalfSieve MeasureTheory Set

private theorem P246hTree.p246h_phi_two (N : ℕ) (hN : 1 ≤ N) :
    2 * Real.sqrt 2 * (∑ j ∈ Finset.range (2 * N), P246hTree.HalfSieve.gfun j 2) -
      (∫ x in (1 : ℝ)..2, (∑ j ∈ Finset.range (2 * N), P246hTree.HalfSieve.gfun j x) /
        Real.sqrt x) =
      2 * (∑ i ∈ Finset.range N, P246hTree.HalfSieve.gfun (2 * i + 1) 1 - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  set E2 := ∑ i ∈ Finset.range (n + 1), gfun (2 * i) 2 with hE2
  set O2 := ∑ i ∈ Finset.range (n + 1), gfun (2 * i + 1) 2 with hO2
  set β := (Real.sqrt 2 + E2) / 2 with hβ
  -- the odd sum on `[1, 2]`
  have hO : ∀ x : ℝ, 1 ≤ x → x ≤ 2 →
      ∑ i ∈ Finset.range (n + 1), gfun (2 * i + 1) x = O2 + β * J x - (Real.sqrt 2 - Real.sqrt x) := by
    intro x hx1 hx2
    have hint := fun i => (P246hTree.p246h_g_basic (2 * i)).2.2.2.2.2 x 2 hx1 (by norm_num)
    rw [Finset.sum_congr rfl (fun i _ => O_step i hx1 hx2), Finset.sum_add_distrib, ← hO2, ← Finset.mul_sum,
      ← intervalIntegral.integral_finset_sum (fun i _ => hint i)]
    have hcongr : ∫ t in x..2, ∑ i ∈ Finset.range (n + 1), gfun (2 * i) (t - 1) / Real.sqrt (t * (t - 1)) =
        ∫ t in x..2, ((Real.sqrt 2 + E2) * (1 / Real.sqrt (t * (t - 1))) - 1 / Real.sqrt t) := by
      apply intervalIntegral.integral_congr_ae
      refine Filter.Eventually.of_forall fun t ht => ?_
      rw [uIoc_of_le hx2] at ht
      have ht1 : 1 < t := lt_of_le_of_lt hx1 ht.1
      have ht0 : 0 < t := by linarith
      have h1 : 0 < t - 1 := by linarith
      beta_reduce
      rw [← Finset.sum_div, E_eq n (by linarith [ht.2]), ← hE2]
      rw [Real.sqrt_mul ht0.le]
      have := Real.sqrt_pos.mpr ht0
      have := Real.sqrt_pos.mpr h1
      field_simp
      ring
    rw [hcongr, intervalIntegral.integral_sub ((k_integrable hx1 (by norm_num)).const_mul _)
      (by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hx2]
        intro t ht
        have : 0 < Real.sqrt t := Real.sqrt_pos.mpr (by linarith [ht.1])
        exact (continuousAt_const.div Real.continuous_sqrt.continuousAt this.ne').continuousWithinAt),
      intervalIntegral.integral_const_mul, int_inv_sqrt hx1 hx2]
    unfold J
    rw [hβ]
    ring
  -- the whole sum on `[1, 2]`
  have hH : ∀ x : ℝ, 1 ≤ x → x ≤ 2 →
      ∑ j ∈ Finset.range (2 * (n + 1)), gfun j x = (E2 + O2) + β * J x := by
    intro x hx1 hx2
    rw [sum_two_mul, E_eq n hx2, ← hE2, hO x hx1 hx2]
    ring
  have hH2 := hH 2 (by norm_num) le_rfl
  have hJ2 : J 2 = 0 := by unfold J; simp
  rw [hJ2, mul_zero, add_zero] at hH2
  have hint_eq : ∫ x in (1 : ℝ)..2, (∑ j ∈ Finset.range (2 * (n + 1)), gfun j x) / Real.sqrt x =
      ∫ x in (1 : ℝ)..2, ((E2 + O2) * (1 / Real.sqrt x) + β * (J x * (1 / Real.sqrt x))) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num)] at hx
    beta_reduce
    rw [hH x hx.1 hx.2]
    ring
  have hsqrt_int : IntervalIntegrable (fun x : ℝ => 1 / Real.sqrt x) volume 1 2 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (by norm_num)]
    intro x hx
    have : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith [hx.1])
    exact (continuousAt_const.div Real.continuous_sqrt.continuousAt this.ne').continuousWithinAt
  have hJint : IntervalIntegrable (fun x : ℝ => J x * (1 / Real.sqrt x)) volume 1 2 := by
    have hkint := k_integrable (le_refl (1 : ℝ)) (by norm_num : (1 : ℝ) ≤ 2)
    have hJc : ContinuousOn J (uIcc 1 2) := by
      have h := intervalIntegral.continuousOn_primitive_interval_left (μ := volume)
        (f := fun t : ℝ => 1 / Real.sqrt (t * (t - 1))) (a := 1) (b := 2) (by
          rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)]
          exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mp hkint)
      exact h
    refine ContinuousOn.intervalIntegrable (hJc.mul ?_)
    rw [uIcc_of_le (by norm_num)]
    intro x hx
    have : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith [hx.1])
    exact (continuousAt_const.div Real.continuous_sqrt.continuousAt this.ne').continuousWithinAt
  rw [hint_eq, intervalIntegral.integral_add (hsqrt_int.const_mul _) (hJint.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, int_J trivial,
    int_inv_sqrt le_rfl (by norm_num), Real.sqrt_one, hH2, hO 1 le_rfl (by norm_num), Real.sqrt_one]
  rw [hβ]
  ring
end S_phi_two

-- ===== P246hTree.p246h_phi_nonpos =====
section S_phi_nonpos
namespace P246hPhiNonpos

open P246hTree.HalfSieve MeasureTheory Set Filter Topology

/-- The integrand of the recursion. -/
private noncomputable def f (j : ℕ) (t : ℝ) : ℝ := gfun j (t - 1) / Real.sqrt (t * (t - 1))

private lemma f_contOn (j : ℕ) : ContinuousOn (f j) (Ioi 1) := by
  obtain ⟨hcont, -⟩ := P246hTree.p246h_g_basic j
  intro t ht
  have ht1 : (1 : ℝ) < t := ht
  have hpos : 0 < t * (t - 1) := mul_pos (by linarith) (by linarith)
  refine ContinuousAt.continuousWithinAt ?_
  unfold f
  refine ((hcont.comp (continuous_id.sub continuous_const)).continuousAt).div ?_ (Real.sqrt_pos.mpr hpos).ne'
  exact (Real.continuous_sqrt.comp (continuous_id.mul (continuous_id.sub continuous_const))).continuousAt

private lemma unfold_succ (j : ℕ) (x : ℝ) : gfun (j + 1) x =
    (1 / 2) * ∫ t in (max x (if Even j then (1 : ℝ) else 2))..((j : ℝ) + 3), f j t := rfl

/-- `g_{j+1}` has derivative `-½ f_j` at every `s > 2`. -/
private lemma hasDerivAt_succ (j : ℕ) {s : ℝ} (hs : 2 < s) :
    HasDerivAt (gfun (j + 1)) ((1 / 2) * (-f j s)) s := by
  have hc : (if Even j then (1 : ℝ) else 2) ≤ 2 := by split_ifs <;> norm_num
  have hint := (P246hTree.p246h_g_basic j).2.2.2.2.2
  have hB : (1 : ℝ) ≤ (j : ℝ) + 3 := by have := Nat.cast_nonneg (α := ℝ) j; linarith
  have hd : HasDerivAt (fun x => (1 / 2) * ∫ t in x..((j : ℝ) + 3), f j t) ((1 / 2) * (-f j s)) s :=
    (intervalIntegral.integral_hasDerivAt_left (hint s _ (by linarith) hB)
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi (f_contOn j) s (by show (1 : ℝ) < s; linarith))
      ((f_contOn j).continuousAt (Ioi_mem_nhds (by linarith)))).const_mul (1 / 2)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds (show (2 : ℝ) < s from hs)] with x hx
  rw [unfold_succ, max_eq_left (le_trans hc (le_of_lt hx))]

/-- `g_0` is locally zero above `2`. -/
private lemma hasDerivAt_zero {s : ℝ} (hs : 2 < s) : HasDerivAt (gfun 0) 0 s := by
  have hsupp := (P246hTree.p246h_g_basic 0).2.2.2.1
  refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds (show (2 : ℝ) < s from hs)] with x hx
  have hx' : (2 : ℝ) < x := hx
  exact hsupp x (by norm_num; linarith)

end P246hPhiNonpos

open P246hPhiNonpos P246hTree.HalfSieve MeasureTheory Set Filter Topology

private theorem P246hTree.p246h_phi_nonpos (N : ℕ) :
    2 * Real.sqrt 2 * (∑ j ∈ Finset.range (2 * N), P246hTree.HalfSieve.gfun j 2) -
      (∫ x in (1 : ℝ)..2, (∑ j ∈ Finset.range (2 * N), P246hTree.HalfSieve.gfun j x) /
        Real.sqrt x) ≤ 0 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  set M := 2 * n + 1 with hM
  have h2N : 2 * (n + 1) = M + 1 := by omega
  set H : ℝ → ℝ := fun x => ∑ j ∈ Finset.range (2 * (n + 1)), gfun j x with hHdef
  have hHc : Continuous H := by
    refine continuous_finsetSum _ fun j _ => (P246hTree.p246h_g_basic j).1
  set h : ℝ → ℝ := fun x => H x / Real.sqrt x with hhdef
  have hh_contOn : ContinuousOn h (Ioi 0) := by
    intro x hx
    have : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
    exact (hHc.continuousAt.div Real.continuous_sqrt.continuousAt this.ne').continuousWithinAt
  have hh_int : ∀ a b : ℝ, 1 ≤ a → 1 ≤ b → IntervalIntegrable h volume a b := fun a b ha hb =>
    ContinuousOn.intervalIntegrable (hh_contOn.mono fun x hx => by
      rcases le_total a b with hab | hab
      · rw [uIcc_of_le hab] at hx; exact (show (0 : ℝ) < x by linarith [hx.1])
      · rw [uIcc_of_ge hab] at hx; exact (show (0 : ℝ) < x by linarith [hx.1]))
  set P : ℝ → ℝ := fun u => ∫ x in (1 : ℝ)..u, h x with hPdef
  set T : ℝ := 2 * ((n + 1 : ℕ) : ℝ) + 2 with hT
  have hT2 : (2 : ℝ) ≤ T := by have := Nat.cast_nonneg (α := ℝ) (n + 1); rw [hT]; linarith
  set Φ : ℝ → ℝ := fun s => 2 * Real.sqrt s * H s - (P s - P (s - 1)) with hΦdef
  -- continuity of `P` on `[1, T]`
  have hPc : ContinuousOn P (Icc 1 T) := by
    have h := intervalIntegral.continuousOn_primitive_interval (μ := volume) (f := h) (a := 1) (b := T)
      (by
        rw [uIcc_of_le (by linarith)]
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mp (hh_int 1 T le_rfl (by linarith)))
    rwa [uIcc_of_le (by linarith)] at h
  have hΦc : ContinuousOn Φ (Icc 2 T) := by
    refine ((continuous_const.mul Real.continuous_sqrt).mul hHc).continuousOn.sub
      ((hPc.mono fun x hx => ⟨by linarith [hx.1], hx.2⟩).sub ?_)
    exact hPc.comp (continuous_sub_right (1 : ℝ)).continuousOn
      fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  -- the derivative on `(2, T)`
  have hderiv : ∀ s ∈ Ioo (2 : ℝ) T, HasDerivAt Φ (gfun M (s - 1) / Real.sqrt (s - 1)) s := by
    intro s hs
    have hs2 : 2 < s := hs.1
    have hs0 : 0 < s := by linarith
    have hs1 : 0 < s - 1 := by linarith
    -- `H` and its derivative
    have hHsplit : ∀ x, H x = gfun 0 x + ∑ j ∈ Finset.range M, gfun (j + 1) x := fun x => by
      simp only [hHdef]; rw [h2N, Finset.sum_range_succ', add_comm]
    have hHd : HasDerivAt H (0 + ∑ j ∈ Finset.range M, (1 / 2) * (-f j s)) s := by
      have h1 := (hasDerivAt_zero hs2).add (HasDerivAt.sum (u := Finset.range M)
        (A := fun j x => gfun (j + 1) x) (fun j _ => hasDerivAt_succ j hs2))
      refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
      rw [hHsplit x]
      simp only [Pi.add_apply, Finset.sum_apply]
    have hsq := Real.hasDerivAt_sqrt hs0.ne'
    have hprod := (hsq.const_mul 2).mul hHd
    -- `P` and `P (· - 1)`
    have hPd : HasDerivAt P (h s) s :=
      intervalIntegral.integral_hasDerivAt_right (hh_int 1 s le_rfl (by linarith))
        (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hh_contOn s hs0)
        (hh_contOn.continuousAt (Ioi_mem_nhds hs0))
    have hPd1 : HasDerivAt (fun x => P (x - 1)) (h (s - 1)) s := by
      have h1 : HasDerivAt P (h (s - 1)) (s - 1) :=
        intervalIntegral.integral_hasDerivAt_right (hh_int 1 (s - 1) le_rfl (by linarith))
          (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hh_contOn (s - 1) hs1)
          (hh_contOn.continuousAt (Ioi_mem_nhds hs1))
      exact HasDerivAt.comp_sub_const s 1 h1
    have hall := hprod.sub (hPd.sub hPd1)
    refine hall.congr_deriv ?_
    -- simplify the derivative
    have hHs1 : H (s - 1) = ∑ j ∈ Finset.range M, gfun j (s - 1) + gfun M (s - 1) := by
      simp only [hHdef]; rw [h2N, Finset.sum_range_succ]
    have hfsum : ∑ j ∈ Finset.range M, (1 / 2) * (-f j s) =
        -(1 / 2) * (∑ j ∈ Finset.range M, gfun j (s - 1)) / Real.sqrt (s * (s - 1)) := by
      simp only [f]
      rw [Finset.mul_sum, Finset.sum_div]
      apply Finset.sum_congr rfl; intro j _
      ring
    simp only [hhdef]
    rw [hfsum, hHs1]
    have hsq1 : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs0
    have hsq2 : 0 < Real.sqrt (s - 1) := Real.sqrt_pos.mpr hs1
    rw [Real.sqrt_mul hs0.le]
    field_simp
    ring
  -- `Φ T = 0`
  have hΦT : Φ T = 0 := by
    have hHzero : ∀ x, T - 1 ≤ x → H x = 0 := fun x hx => by
      simp only [hHdef]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hj' : j < 2 * (n + 1) := Finset.mem_range.mp hj
      have hjr : (j : ℝ) + 2 ≤ x := by
        have hj2 : ((j + 1 : ℕ) : ℝ) ≤ ((2 * (n + 1) : ℕ) : ℝ) := by
          exact_mod_cast (show j + 1 ≤ 2 * (n + 1) by omega)
        rw [hT] at hx
        push_cast at hj2 hx ⊢
        linarith
      exact (P246hTree.p246h_g_basic j).2.2.2.1 x hjr
    have hint0 : P T - P (T - 1) = 0 := by
      simp only [hPdef]
      rw [intervalIntegral.integral_interval_sub_left (hh_int 1 T le_rfl (by linarith))
        (hh_int 1 (T - 1) le_rfl (by linarith))]
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun x hx => by
        rw [uIcc_of_le (by linarith)] at hx
        simp only [hhdef]; rw [hHzero x hx.1, zero_div])]
      simp
    simp only [hΦdef]
    rw [hHzero T (by linarith), mul_zero, hint0, sub_zero]
  -- monotonicity
  have hmono : MonotoneOn Φ (Icc 2 T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 2 T) hΦc
    · intro x hx
      rw [interior_Icc] at hx
      exact (hderiv x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hderiv x hx).deriv]
      exact div_nonneg ((P246hTree.p246h_g_basic M).2.2.1 _) (Real.sqrt_nonneg _)
  have hle := hmono ⟨le_rfl, hT2⟩ ⟨hT2, le_rfl⟩ hT2
  rw [hΦT] at hle
  have hΦ2 : Φ 2 = 2 * Real.sqrt 2 * H 2 - ∫ x in (1 : ℝ)..2, h x := by
    simp only [hΦdef, hPdef]
    norm_num
  rw [hΦ2] at hle
  simpa [hHdef, hhdef] using hle
end S_phi_nonpos

-- ===== P246hTree.p246h_f_one =====
section S_f_one
private theorem P246hTree.p246h_f_one : P246hTree.HalfSieve.fLower 1 ≤ 1 := by
  unfold P246hTree.HalfSieve.fLower
  have hnn : ∀ j : ℕ, 0 ≤ P246hTree.HalfSieve.gfun (2 * j + 1) 1 :=
    fun j => (P246hTree.p246h_g_basic _).2.2.1 1
  have hpart : ∀ N : ℕ, ∑ i ∈ Finset.range N, P246hTree.HalfSieve.gfun (2 * i + 1) 1 ≤ 1 := by
    intro N
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    have h2 := P246hTree.p246h_phi_two N hN
    have h1 := P246hTree.p246h_phi_nonpos N
    rw [h2] at h1
    linarith
  exact Real.tsum_le_of_sum_range_le hnn hpart
end S_f_one

-- ===== P246hTree.p246h_lambda_bound =====
section S_lambda_bound
namespace P246hLambda

open P246hTree.HalfSieve MeasureTheory Set

private lemma Genv_le_one (u : ℝ) (hu : 0 ≤ u) : Genv u ≤ 1 := by
  unfold Genv
  split_ifs
  · exact Real.exp_le_one_iff.mpr (by linarith)
  · exact Real.exp_le_one_iff.mpr (by norm_num)

/-- The even-indexed functions `g_{2j+2} = gfun (2j+1)` are summable at every `s ≥ 1`. -/
private lemma summable_odd {s : ℝ} (hs : 1 ≤ s) : Summable (fun j : ℕ => gfun (2 * j + 1) s) := by
  refine Summable.of_nonneg_of_le (fun j => (P246hTree.p246h_g_basic _).2.2.1 s)
    (fun j => ?_) ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 81 / 100)
      (by norm_num)).mul_left (11 * (9 / 10)))
  have hodd : Odd (2 * j + 1) := ⟨j, rfl⟩
  have h := P246hTree.p246h_g_decay (2 * j + 1) s (by simpa [hodd] using hs)
  have hG := Genv_le_one s (by linarith)
  have hp : (9 / 10 : ℝ) ^ (2 * j + 1) = (9 / 10) * (81 / 100) ^ j := by
    rw [pow_succ, pow_mul, mul_comm]; norm_num
  have h0 : (0 : ℝ) ≤ 11 * (9 / 10 : ℝ) ^ (2 * j + 1) := by positivity
  calc gfun (2 * j + 1) s ≤ 11 * (9 / 10 : ℝ) ^ (2 * j + 1) * Genv s := h
    _ ≤ 11 * (9 / 10 : ℝ) ^ (2 * j + 1) * 1 := mul_le_mul_of_nonneg_left hG h0
    _ = 11 * (9 / 10) * (81 / 100) ^ j := by rw [hp]; ring

private lemma gfun_one_eq (x : ℝ) : gfun 1 x =
    (1 / 2) * ∫ t in (max x 1)..3, gfun 0 (t - 1) / Real.sqrt (t * (t - 1)) := by
  have h : gfun 1 x = (1 / 2) * ∫ t in (max x (if Even 0 then (1 : ℝ) else 2))..(((0 : ℕ) : ℝ) + 3),
      gfun 0 (t - 1) / Real.sqrt (t * (t - 1)) := rfl
  have he : Even (0 : ℕ) := ⟨0, rfl⟩
  rw [h, if_pos he]
  norm_num

private lemma gfun_zero_eq {u : ℝ} (hu : u ≤ 2) : gfun 0 u = Real.sqrt 2 - Real.sqrt u := by
  show (if u ≤ 2 then Real.sqrt 2 - Real.sqrt u else 0) = _
  rw [if_pos hu]

private lemma rpow_shift_integrable {r : ℝ} (hr : -1 < r) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => (t - 1) ^ r) volume a b := by
  have h := (intervalIntegral.intervalIntegrable_rpow' (a := a - 1) (b := b - 1) hr).comp_sub_right 1
  simpa using h

/-- `½ ∫_1^s (√2 - √(t-1))/√(t(t-1)) dt ≥ √2 √(s-1)/√s - (√s - 1)` for `1 ≤ s`. -/
private lemma first_term {s : ℝ} (hs1 : 1 ≤ s) (hs3 : s ≤ 3) :
    Real.sqrt 2 * Real.sqrt (s - 1) / Real.sqrt s - (Real.sqrt s - 1) ≤
      (1 / 2) * ∫ t in (1 : ℝ)..s, gfun 0 (t - 1) / Real.sqrt (t * (t - 1)) := by
  have hs0 : 0 < s := by linarith
  have hsq : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs0
  set c := Real.sqrt 2 / Real.sqrt s with hc
  have hc0 : 0 ≤ c := div_nonneg (Real.sqrt_nonneg 2) hsq.le
  -- the lower function and its integral
  set low : ℝ → ℝ := fun t => c * (t - 1) ^ (-(1 / 2 : ℝ)) - t ^ (-(1 / 2 : ℝ)) with hlow
  have hlowint : IntervalIntegrable low volume 1 s :=
    ((rpow_shift_integrable (by norm_num) 1 s).const_mul c).sub
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
  have hint := (P246hTree.p246h_g_basic 0).2.2.2.2.2 1 s le_rfl hs1
  have hmono : ∫ t in (1 : ℝ)..s, low t ≤ ∫ t in (1 : ℝ)..s, gfun 0 (t - 1) / Real.sqrt (t * (t - 1)) := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo hs1 hlowint hint
    intro t ht
    have ht1 : 1 < t := ht.1
    have ht0 : 0 < t := by linarith
    have h1 : 0 < t - 1 := by linarith
    have hts : t ≤ s := ht.2.le
    have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
    have hst1 : 0 < Real.sqrt (t - 1) := Real.sqrt_pos.mpr h1
    have hsts : Real.sqrt t ≤ Real.sqrt s := Real.sqrt_le_sqrt hts
    rw [gfun_zero_eq (by linarith), Real.sqrt_mul ht0.le]
    simp only [hlow]
    rw [Real.rpow_neg h1.le, ← Real.sqrt_eq_rpow, Real.rpow_neg ht0.le, ← Real.sqrt_eq_rpow, hc]
    have hne1 := hst.ne'
    have hne2 := hst1.ne'
    have e : (Real.sqrt 2 - Real.sqrt (t - 1)) / (Real.sqrt t * Real.sqrt (t - 1)) =
        Real.sqrt 2 / (Real.sqrt t * Real.sqrt (t - 1)) - (Real.sqrt t)⁻¹ := by
      rw [sub_div]
      congr 1
      first | (field_simp; ring) | field_simp
    rw [e]
    have hle : Real.sqrt 2 / Real.sqrt s * (Real.sqrt (t - 1))⁻¹ ≤
        Real.sqrt 2 / (Real.sqrt t * Real.sqrt (t - 1)) := by
      have h1' : Real.sqrt 2 / Real.sqrt s * (Real.sqrt (t - 1))⁻¹ =
          Real.sqrt 2 / (Real.sqrt s * Real.sqrt (t - 1)) := by
        have hne3 := hsq.ne'
        field_simp
      rw [h1']
      exact div_le_div_of_nonneg_left (Real.sqrt_nonneg 2) (by positivity)
        (mul_le_mul_of_nonneg_right hsts hst1.le)
    linarith
  have hval : ∫ t in (1 : ℝ)..s, low t = c * (2 * Real.sqrt (s - 1)) - 2 * (Real.sqrt s - 1) := by
    simp only [hlow]
    rw [intervalIntegral.integral_sub ((rpow_shift_integrable (by norm_num) 1 s).const_mul c)
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num)), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) 1,
      integral_rpow (r := -(1 / 2 : ℝ)) (Or.inl (by norm_num)),
      integral_rpow (r := -(1 / 2 : ℝ)) (Or.inl (by norm_num))]
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
    norm_num <;> ring
  have hgoal : Real.sqrt 2 * Real.sqrt (s - 1) / Real.sqrt s - (Real.sqrt s - 1) =
      (1 / 2) * (c * (2 * Real.sqrt (s - 1)) - 2 * (Real.sqrt s - 1)) := by
    rw [hc]; ring
  rw [hgoal, ← hval]
  exact mul_le_mul_of_nonneg_left hmono (by norm_num)

end P246hLambda

open P246hLambda

private theorem P246hTree.p246h_lambda_bound (s : ℝ) (hs1 : 1 ≤ s) (hs3 : s ≤ 3) :
    P246hTree.HalfSieve.fLower s ≤ Real.sqrt s * (1 - P246hTree.HalfSieve.lam0 s) := by
  have hf1 := P246hTree.p246h_f_one
  have hS1 := summable_odd (le_refl (1 : ℝ))
  have hSs := summable_odd hs1
  have hdiff : P246hTree.HalfSieve.gfun 1 1 - P246hTree.HalfSieve.gfun 1 s ≤
      P246hTree.HalfSieve.fLower 1 - P246hTree.HalfSieve.fLower s := by
    unfold P246hTree.HalfSieve.fLower
    rw [← hS1.tsum_sub hSs]
    have hnn : ∀ j : ℕ, 0 ≤ P246hTree.HalfSieve.gfun (2 * j + 1) 1 -
        P246hTree.HalfSieve.gfun (2 * j + 1) s :=
      fun j => sub_nonneg.mpr ((P246hTree.p246h_g_basic _).2.1 hs1)
    have h := (hS1.sub hSs).le_tsum 0 (fun j _ => hnn j)
    simpa using h
  have hg1 : P246hTree.HalfSieve.gfun 1 1 - P246hTree.HalfSieve.gfun 1 s =
      (1 / 2) * ∫ t in (1 : ℝ)..s,
        P246hTree.HalfSieve.gfun 0 (t - 1) / Real.sqrt (t * (t - 1)) := by
    have hint := (P246hTree.p246h_g_basic 0).2.2.2.2.2
    rw [gfun_one_eq, gfun_one_eq, max_self, max_eq_left hs1, ← mul_sub,
      ← intervalIntegral.integral_add_adjacent_intervals (hint 1 s le_rfl hs1) (hint s 3 hs1 (by norm_num))]
    ring
  have hft := first_term hs1 hs3
  rw [← hg1] at hft
  have hs0 : 0 < s := by linarith
  have hsq : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs0
  have hss : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs0.le
  have htarget : Real.sqrt s * (1 - P246hTree.HalfSieve.lam0 s) =
      Real.sqrt s - Real.sqrt 2 * Real.sqrt (s - 1) / Real.sqrt s := by
    unfold P246hTree.HalfSieve.lam0
    have hq : Real.sqrt s / s = 1 / Real.sqrt s := by
      rw [div_eq_div_iff hs0.ne' hsq.ne', one_mul, hss]
    calc Real.sqrt s * (1 - Real.sqrt 2 * Real.sqrt (s - 1) / s)
        = Real.sqrt s - Real.sqrt 2 * Real.sqrt (s - 1) * (Real.sqrt s / s) := by ring
      _ = Real.sqrt s - Real.sqrt 2 * Real.sqrt (s - 1) * (1 / Real.sqrt s) := by rw [hq]
      _ = Real.sqrt s - Real.sqrt 2 * Real.sqrt (s - 1) / Real.sqrt s := by ring
  rw [htarget]
  linarith
end S_lambda_bound

-- ===== P246hTree.p246h_mainsum_subsets =====
section S_mainsum_subsets
namespace P246hMainSum

open P246hTree.HalfSieve

/-- The β = 1 lower test in `ℕ`. -/
private def admN (D : ℕ) (s : Finset ℕ) : Prop :=
  ∀ p ∈ s, Even (s.filter (fun q => p ≤ q)).card → (s.filter (fun q => p ≤ q)).prod id * p < D

private lemma admN_iff (D : ℕ) (s : Finset ℕ) : admN D s ↔ LowerAdm (D : ℝ) s := by
  unfold admN LowerAdm
  refine forall₂_congr fun p _ => imp_congr_right fun _ => ?_
  constructor
  · intro h; exact_mod_cast h
  · intro h; exact_mod_cast h

/-- An admissible set of positive integers below the level has product below the level. -/
private lemma prod_lt {D : ℕ} (hD : 2 ≤ D) {s : Finset ℕ} (hs : ∀ p ∈ s, 0 < p ∧ p < D)
    (ha : admN D s) : s.prod id < D := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp only [Finset.prod_empty]; omega
  set q := s.min' hne with hq
  have hqs : q ∈ s := Finset.min'_mem s hne
  have hqmin : ∀ r ∈ s, q ≤ r := fun r hr => Finset.min'_le s r hr
  have hfq : s.filter (fun r => q ≤ r) = s := Finset.filter_eq_self.mpr hqmin
  by_cases heven : Even s.card
  · have h := ha q hqs (by rw [hfq]; exact heven)
    rw [hfq] at h
    calc s.prod id ≤ s.prod id * q := Nat.le_mul_of_pos_right _ (hs q hqs).1
      _ < D := h
  · set s' := s.erase q with hs'
    have hqs' : q ∉ s' := by simp [hs']
    have hins : insert q s' = s := Finset.insert_erase hqs
    rcases s'.eq_empty_or_nonempty with he | hne'
    · rw [← hins, he]; simpa using (hs q hqs).2
    set q' := s'.min' hne' with hq'
    have hq's' : q' ∈ s' := Finset.min'_mem s' hne'
    have hq's : q' ∈ s := Finset.mem_of_mem_erase hq's'
    have hq'min : ∀ r ∈ s', q' ≤ r := fun r hr => Finset.min'_le s' r hr
    have hqq' : q < q' := lt_of_le_of_ne (hqmin q' hq's) (fun h => hqs' (h ▸ hq's'))
    have hf' : s.filter (fun r => q' ≤ r) = s' := by
      ext r
      simp only [Finset.mem_filter, hs', Finset.mem_erase]
      constructor
      · rintro ⟨hr, hle⟩; exact ⟨fun h => by omega, hr⟩
      · rintro ⟨hne, hr⟩
        refine ⟨hr, hq'min r ?_⟩
        simp [hs', Finset.mem_erase, hne, hr]
    have hcard : s'.card + 1 = s.card := by rw [← hins, Finset.card_insert_of_notMem hqs']
    have heven' : Even s'.card := by
      rcases Nat.even_or_odd s'.card with h | h
      · exact h
      · exact absurd (by rw [← hcard]; exact h.add_one) heven
    have h := ha q' hq's (by rw [hf']; exact heven')
    rw [hf'] at h
    rw [← hins, Finset.prod_insert hqs']
    calc q * s'.prod id ≤ q' * s'.prod id := Nat.mul_le_mul_right _ hqq'.le
      _ = s'.prod id * q' := by ring
      _ < D := h

private lemma sum_divisors_eq_powerset {n : ℕ} (hn : Squarefree n) (f : ℕ → ℝ) :
    ∑ d ∈ n.divisors, f d = ∑ s ∈ n.primeFactors.powerset, f (s.prod id) := by
  simpa only [Nat.divisors_filter_squarefree_of_squarefree hn, Nat.factors_eq,
    List.toFinset_coe, Nat.toFinset_factors, Finset.prod_val] using
    (Nat.sum_divisors_filter_squarefree (f := f) hn.ne_zero)

end P246hMainSum

open P246hMainSum

private theorem P246hTree.p246h_mainsum_subsets (S : BoundingSieve) (D : ℕ) (hD : 2 ≤ D)
    (hP : ∀ p ∈ S.prodPrimes.primeFactors, p < D) :
    S.mainSum (fun d : ℕ => if d ∈ S.prodPrimes.divisors ∧ d < D ∧
          ∀ p ∈ d.primeFactors, Even (d.primeFactors.filter (fun q => p ≤ q)).card →
            (d.primeFactors.filter (fun q => p ≤ q)).prod id * p < D
        then (-1 : ℝ) ^ d.primeFactors.card else 0) =
      P246hTree.HalfSieve.lowerSum (fun p => S.nu p) (D : ℝ)
        S.prodPrimes.primeFactors := by
  classical
  unfold BoundingSieve.mainSum P246hTree.HalfSieve.lowerSum
  rw [sum_divisors_eq_powerset S.prodPrimes_squarefree, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro s hs
  have hsub := Finset.mem_powerset.mp hs
  have hpr : ∀ p ∈ s, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hsub hp)
  have hdiv : s.prod id ∈ S.prodPrimes.divisors := by
    rw [Nat.mem_divisors]
    refine ⟨?_, S.prodPrimes_squarefree.ne_zero⟩
    rw [← Nat.prod_primeFactors_of_squarefree S.prodPrimes_squarefree]
    simpa only [id_eq] using Finset.prod_dvd_prod_of_subset s S.prodPrimes.primeFactors id hsub
  have hpf : (s.prod id).primeFactors = s := by
    simpa only [id_eq] using Nat.primeFactors_prod hpr
  have hnu : S.nu (s.prod id) = ∏ p ∈ s, S.nu p := by
    rw [← S.prod_primeFactors_nu (Nat.dvd_of_mem_divisors hdiv), hpf]
  have hsD : ∀ p ∈ s, 0 < p ∧ p < D := fun p hp => ⟨(hpr p hp).pos, hP p (hsub hp)⟩
  dsimp only
  rw [hnu, hpf]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd ((admN_iff D s).mp h1.2.2) h2
  · exact absurd ⟨hdiv, prod_lt hD hsD ((admN_iff D s).mpr h2), (admN_iff D s).mpr h2⟩ h1
  · rw [zero_mul]
end S_mainsum_subsets

-- ===== P246hTree.p246h_buchstab_identity =====
section S_buchstab_identity
namespace P246hBuchstab

open P246hTree.HalfSieve
open Finset

/-- The upper β-sieve condition with `β = 1` (odd positions). -/
private def UpperAdm (y : ℝ) (t : Finset ℕ) : Prop :=
  ∀ p ∈ t, Odd (t.filter (fun q => p ≤ q)).card →
    ((∏ q ∈ t.filter (fun q => p ≤ q), q : ℕ) : ℝ) * p < y

open Classical in
/-- The main term of the upper sieve. -/
private noncomputable def upperSum (ν : ℕ → ℝ) (y : ℝ) (Q : Finset ℕ) : ℝ :=
  ∑ t ∈ Q.powerset.filter (fun t : Finset ℕ => UpperAdm y t), (-1 : ℝ) ^ t.card * ∏ p ∈ t, ν p

private lemma filt_below {p q : ℕ} {t : Finset ℕ} (ht : ∀ r ∈ t, r < p) (hq : q ∈ t) :
    (insert p t).filter (fun r => q ≤ r) = insert p (t.filter (fun r => q ≤ r)) := by
  rw [Finset.filter_insert, if_pos (ht q hq).le]

private lemma filt_top {p : ℕ} {t : Finset ℕ} (ht : ∀ r ∈ t, r < p) :
    (insert p t).filter (fun r => p ≤ r) = {p} := by
  ext r
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | hr, hle⟩
    · rfl
    · exact absurd hle (not_le.mpr (ht r hr))
  · rintro rfl; exact ⟨Or.inl rfl, le_rfl⟩

private lemma not_mem_filt {p q : ℕ} {t : Finset ℕ} (ht : ∀ r ∈ t, r < p) :
    p ∉ t.filter (fun r => q ≤ r) := fun h => lt_irrefl p (ht p (Finset.mem_of_mem_filter p h))

private lemma lower_insert_iff {p : ℕ} (hp : 0 < p) {t : Finset ℕ} (ht : ∀ r ∈ t, r < p) (y : ℝ) :
    LowerAdm y (insert p t) ↔ UpperAdm (y / p) t := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  constructor
  · intro h q hq hodd
    have hc := h q (Finset.mem_insert_of_mem hq) (by
      rw [filt_below ht hq, Finset.card_insert_of_notMem (not_mem_filt ht)]; exact hodd.add_one)
    rw [filt_below ht hq, Finset.prod_insert (not_mem_filt ht)] at hc
    rw [lt_div_iff₀ hp']
    push_cast at hc ⊢
    linarith
  · intro h r hr heven
    rcases Finset.mem_insert.mp hr with rfl | hq
    · rw [filt_top ht] at heven; simp at heven
    · rw [filt_below ht hq, Finset.card_insert_of_notMem (not_mem_filt ht)] at heven
      have hodd : Odd (t.filter (fun s => r ≤ s)).card :=
        Nat.not_even_iff_odd.mp (fun he => (Nat.even_add_one.mp heven) he)
      have hc := h r hq hodd
      rw [lt_div_iff₀ hp'] at hc
      rw [filt_below ht hq, Finset.prod_insert (not_mem_filt ht)]
      push_cast at hc ⊢
      linarith

private lemma upper_insert_iff {p : ℕ} (hp : 0 < p) {t : Finset ℕ} (ht : ∀ r ∈ t, r < p) (y : ℝ) :
    UpperAdm y (insert p t) ↔ ((p : ℝ) ^ 2 < y ∧ LowerAdm (y / p) t) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have hc := h p (Finset.mem_insert_self p t) (by rw [filt_top ht]; simp)
      rw [filt_top ht] at hc
      simp only [Finset.prod_singleton] at hc
      nlinarith
    · intro q hq heven
      have hc := h q (Finset.mem_insert_of_mem hq) (by
        rw [filt_below ht hq, Finset.card_insert_of_notMem (not_mem_filt ht)]; exact heven.add_one)
      rw [filt_below ht hq, Finset.prod_insert (not_mem_filt ht)] at hc
      rw [lt_div_iff₀ hp']
      push_cast at hc ⊢
      linarith
  · rintro ⟨h2, h⟩ r hr hodd
    rcases Finset.mem_insert.mp hr with rfl | hq
    · rw [filt_top ht]
      simp only [Finset.prod_singleton]
      nlinarith
    · rw [filt_below ht hq, Finset.card_insert_of_notMem (not_mem_filt ht)] at hodd
      have heven : Even (t.filter (fun s => r ≤ s)).card := by
        rcases Nat.even_or_odd (t.filter (fun s => r ≤ s)).card with he | ho
        · exact he
        · exact absurd hodd (Nat.not_odd_iff_even.mpr ho.add_one)
      have hc := h r hq heven
      rw [lt_div_iff₀ hp'] at hc
      rw [filt_below ht hq, Finset.prod_insert (not_mem_filt ht)]
      push_cast at hc ⊢
      linarith

private lemma lowerSum_insert (ν : ℕ → ℝ) {p : ℕ} (hp : 0 < p) {Q : Finset ℕ} (hQ : ∀ r ∈ Q, r < p) (y : ℝ) :
    lowerSum ν y (insert p Q) = lowerSum ν y Q - ν p * upperSum ν (y / p) Q := by
  classical
  have hpQ : p ∉ Q := fun h => lt_irrefl p (hQ p h)
  unfold lowerSum upperSum
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, Finset.sum_powerset_insert hpQ,
    Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro t ht
  have htQ : t ⊆ Q := Finset.mem_powerset.mp ht
  have htp : ∀ r ∈ t, r < p := fun r hr => hQ r (htQ hr)
  have hpt : p ∉ t := fun h => hpQ (htQ h)
  rw [Finset.card_insert_of_notMem hpt, Finset.prod_insert hpt]
  by_cases h : UpperAdm (y / p) t
  · rw [if_pos ((lower_insert_iff hp htp y).mpr h), if_pos h]; ring
  · rw [if_neg (fun h' => h ((lower_insert_iff hp htp y).mp h')), if_neg h]; ring

private lemma upperSum_insert (ν : ℕ → ℝ) {p : ℕ} (hp : 0 < p) {Q : Finset ℕ} (hQ : ∀ r ∈ Q, r < p) (y : ℝ) :
    upperSum ν y (insert p Q) =
      upperSum ν y Q - (if (p : ℝ) ^ 2 < y then ν p * lowerSum ν (y / p) Q else 0) := by
  classical
  have hpQ : p ∉ Q := fun h => lt_irrefl p (hQ p h)
  unfold lowerSum upperSum
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_powerset_insert hpQ]
  by_cases h2 : (p : ℝ) ^ 2 < y
  · rw [if_pos h2, Finset.sum_filter, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro t ht
    have htQ : t ⊆ Q := Finset.mem_powerset.mp ht
    have htp : ∀ r ∈ t, r < p := fun r hr => hQ r (htQ hr)
    have hpt : p ∉ t := fun h => hpQ (htQ h)
    rw [Finset.card_insert_of_notMem hpt, Finset.prod_insert hpt]
    by_cases h : LowerAdm (y / p) t
    · rw [if_pos ((upper_insert_iff hp htp y).mpr ⟨h2, h⟩), if_pos h]; ring
    · rw [if_neg (fun h' => h ((upper_insert_iff hp htp y).mp h').2), if_neg h]; ring
  · rw [if_neg h2, sub_zero]
    refine add_eq_left.mpr (Finset.sum_eq_zero fun t ht => ?_)
    have htp : ∀ r ∈ t, r < p := fun r hr => hQ r (Finset.mem_powerset.mp ht hr)
    exact if_neg (fun h' => h2 ((upper_insert_iff hp htp y).mp h').1)

private lemma bsum_congr (ν : ℕ → ℝ) : ∀ (j : ℕ) (Q Q' : Finset ℕ) (W W' : ℕ → ℝ) (y z : ℝ),
    (∀ q : ℕ, (q : ℝ) < z → (q ∈ Q ↔ q ∈ Q')) → (∀ q ∈ Q, (q : ℝ) < z → W q = W' q) →
    bsum Q ν W j y z = bsum Q' ν W' j y z := by
  intro j
  induction j with
  | zero =>
    intro Q Q' W W' y z hQ hW
    simp only [bsum]
    have hf : Q.filter (fun p : ℕ => (p : ℝ) < z ∧ y ≤ (p : ℝ) ^ 2) =
        Q'.filter (fun p : ℕ => (p : ℝ) < z ∧ y ≤ (p : ℝ) ^ 2) := by
      ext q; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hq, h1, h2⟩; exact ⟨(hQ q h1).mp hq, h1, h2⟩
      · rintro ⟨hq, h1, h2⟩; exact ⟨(hQ q h1).mpr hq, h1, h2⟩
    rw [hf]
    apply Finset.sum_congr rfl
    intro q hq
    have hq' := Finset.mem_filter.mp hq
    rw [hW q ((hQ q hq'.2.1).mpr hq'.1) hq'.2.1]
  | succ j ih =>
    intro Q Q' W W' y z hQ hW
    simp only [bsum]
    have hf : Q.filter (fun p : ℕ => (p : ℝ) < z ∧ (Odd j → (p : ℝ) ^ 2 < y)) =
        Q'.filter (fun p : ℕ => (p : ℝ) < z ∧ (Odd j → (p : ℝ) ^ 2 < y)) := by
      ext q; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hq, h1, h2⟩; exact ⟨(hQ q h1).mp hq, h1, h2⟩
      · rintro ⟨hq, h1, h2⟩; exact ⟨(hQ q h1).mpr hq, h1, h2⟩
    rw [hf]
    apply Finset.sum_congr rfl
    intro q hq
    have hq' := Finset.mem_filter.mp hq
    rw [ih Q Q' W W' (y / q) q (fun r hr => hQ r (hr.trans hq'.2.1))
      (fun r hr hrq => hW r hr (hrq.trans hq'.2.1))]

private lemma bsum_vanish (ν W : ℕ → ℝ) (Q : Finset ℕ) : ∀ (j : ℕ) (y z : ℝ),
    (Q.filter (fun q : ℕ => (q : ℝ) < z)).card ≤ j → bsum Q ν W j y z = 0 := by
  intro j
  induction j with
  | zero =>
    intro y z hc
    simp only [bsum]
    apply Finset.sum_eq_zero
    intro q hq
    have hq' := Finset.mem_filter.mp hq
    have : q ∈ Q.filter (fun q : ℕ => (q : ℝ) < z) := Finset.mem_filter.mpr ⟨hq'.1, hq'.2.1⟩
    rw [Finset.card_eq_zero.mp (Nat.le_zero.mp hc)] at this
    exact absurd this (Finset.notMem_empty q)
  | succ j ih =>
    intro y z hc
    simp only [bsum]
    apply Finset.sum_eq_zero
    intro q hq
    have hq' := Finset.mem_filter.mp hq
    have hsub : Q.filter (fun r : ℕ => (r : ℝ) < q) ⊂ Q.filter (fun r : ℕ => (r : ℝ) < z) := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
      · intro r hr
        have hr' := Finset.mem_filter.mp hr
        exact Finset.mem_filter.mpr ⟨hr'.1, hr'.2.trans hq'.2.1⟩
      · intro heq
        have : q ∈ Q.filter (fun r : ℕ => (r : ℝ) < z) := Finset.mem_filter.mpr ⟨hq'.1, hq'.2.1⟩
        rw [← heq] at this
        exact lt_irrefl _ (Finset.mem_filter.mp this).2
    have hcard := Finset.card_lt_card hsub
    rw [ih (y / q) q (by omega), mul_zero]

private lemma eulerBelow_insert_of_lt (ν : ℕ → ℝ) {p : ℕ} {Q : Finset ℕ} (hQ : ∀ r ∈ Q, r < p) {q : ℕ}
    (hq : q ≤ p) : eulerBelow (insert p Q) ν q = eulerBelow Q ν q := by
  unfold eulerBelow
  rw [Finset.filter_insert, if_neg (not_lt.mpr hq)]

private lemma eulerBelow_top (ν : ℕ → ℝ) {p : ℕ} {Q : Finset ℕ} (hQ : ∀ r ∈ Q, r < p) :
    eulerBelow (insert p Q) ν p = eulerProd Q ν := by
  rw [eulerBelow_insert_of_lt ν hQ le_rfl]
  unfold eulerBelow eulerProd
  rw [Finset.filter_true_of_mem hQ]

private lemma bsum_insert_zero (ν : ℕ → ℝ) {p : ℕ} {Q : Finset ℕ} (hQ : ∀ r ∈ Q, r < p) (y z : ℝ) :
    bsum (insert p Q) ν (eulerBelow (insert p Q) ν) 0 y z =
      bsum Q ν (eulerBelow Q ν) 0 y z +
        (if (p : ℝ) < z ∧ y ≤ (p : ℝ) ^ 2 then ν p * eulerProd Q ν else 0) := by
  have hpQ : p ∉ Q := fun h => lt_irrefl p (hQ p h)
  simp only [bsum]
  rw [Finset.filter_insert]
  have hrest : ∑ q ∈ Q.filter (fun q : ℕ => (q : ℝ) < z ∧ y ≤ (q : ℝ) ^ 2),
      ν q * eulerBelow (insert p Q) ν q =
      ∑ q ∈ Q.filter (fun q : ℕ => (q : ℝ) < z ∧ y ≤ (q : ℝ) ^ 2), ν q * eulerBelow Q ν q := by
    apply Finset.sum_congr rfl
    intro q hq
    rw [eulerBelow_insert_of_lt ν hQ (hQ q (Finset.mem_of_mem_filter q hq)).le]
  split_ifs with h
  · rw [Finset.sum_insert (fun hm => hpQ (Finset.mem_of_mem_filter p hm)), hrest,
      eulerBelow_top ν hQ, add_comm]
  · rw [hrest, add_zero]

private lemma bsum_insert_succ (ν : ℕ → ℝ) {p : ℕ} {Q : Finset ℕ} (hQ : ∀ r ∈ Q, r < p) (j : ℕ) (y z : ℝ) :
    bsum (insert p Q) ν (eulerBelow (insert p Q) ν) (j + 1) y z =
      bsum Q ν (eulerBelow Q ν) (j + 1) y z +
        (if (p : ℝ) < z ∧ (Odd j → (p : ℝ) ^ 2 < y) then
          ν p * bsum Q ν (eulerBelow Q ν) j (y / p) p else 0) := by
  have hpQ : p ∉ Q := fun h => lt_irrefl p (hQ p h)
  have hcongr : ∀ (q : ℕ), q ≤ p → ∀ y' : ℝ,
      bsum (insert p Q) ν (eulerBelow (insert p Q) ν) j y' q =
        bsum Q ν (eulerBelow Q ν) j y' q := by
    intro q hq y'
    apply bsum_congr
    · intro r hr
      have hrq : r < q := by exact_mod_cast hr
      simp only [Finset.mem_insert]
      constructor
      · rintro (rfl | h)
        · omega
        · exact h
      · exact Or.inr
    · intro r _ hrq
      have : r < q := by exact_mod_cast hrq
      exact eulerBelow_insert_of_lt ν hQ (by omega)
  simp only [bsum]
  rw [Finset.filter_insert]
  have hrest : ∑ q ∈ Q.filter (fun q : ℕ => (q : ℝ) < z ∧ (Odd j → (q : ℝ) ^ 2 < y)),
      ν q * bsum (insert p Q) ν (eulerBelow (insert p Q) ν) j (y / q) q =
      ∑ q ∈ Q.filter (fun q : ℕ => (q : ℝ) < z ∧ (Odd j → (q : ℝ) ^ 2 < y)),
        ν q * bsum Q ν (eulerBelow Q ν) j (y / q) q := by
    apply Finset.sum_congr rfl
    intro q hq
    rw [hcongr q (hQ q (Finset.mem_of_mem_filter q hq)).le]
  split_ifs with h
  · rw [Finset.sum_insert (fun hm => hpQ (Finset.mem_of_mem_filter p hm)), hrest,
      hcongr p le_rfl, add_comm]
  · rw [hrest, add_zero]

private lemma bsum_empty (ν W : ℕ → ℝ) (j : ℕ) (y z : ℝ) : bsum ∅ ν W j y z = 0 := by
  cases j <;> simp [bsum]

/-- The joint identity for the lower and the upper main terms. -/
private theorem key (ν : ℕ → ℝ) (Q : Finset ℕ) : (∀ p ∈ Q, 0 < p) → ∀ (y z : ℝ), (∀ p ∈ Q, (p : ℝ) < z) →
    ∀ N : ℕ, Q.card ≤ N →
    lowerSum ν y Q = eulerProd Q ν -
        ∑ j ∈ Finset.range N, (if Odd j then bsum Q ν (eulerBelow Q ν) j y z else 0) ∧
    upperSum ν y Q = eulerProd Q ν +
        ∑ j ∈ Finset.range N, (if Even j then bsum Q ν (eulerBelow Q ν) j y z else 0) := by
  classical
  induction Q using Finset.induction_on_max with
  | empty =>
    intro _ y z _ N _
    simp only [bsum_empty, ite_self, Finset.sum_const_zero, sub_zero, add_zero]
    have hL : lowerSum ν y ∅ = 1 := by
      unfold lowerSum
      rw [Finset.powerset_empty, Finset.sum_filter, Finset.sum_singleton,
        if_pos (show LowerAdm y ∅ from fun p hp => absurd hp (Finset.notMem_empty p))]
      simp
    have hU : upperSum ν y ∅ = 1 := by
      unfold upperSum
      rw [Finset.powerset_empty, Finset.sum_filter, Finset.sum_singleton,
        if_pos (show UpperAdm y ∅ from fun p hp => absurd hp (Finset.notMem_empty p))]
      simp
    unfold eulerProd
    rw [hL, hU, Finset.prod_empty]
    exact ⟨rfl, rfl⟩
  | insert p Q hQp ih =>
    intro hpos y z hz N hN
    have hpQ : p ∉ Q := fun h => lt_irrefl p (hQp p h)
    have hp : 0 < p := hpos p (Finset.mem_insert_self p Q)
    have hposQ : ∀ q ∈ Q, 0 < q := fun q hq => hpos q (Finset.mem_insert_of_mem hq)
    have hzQ : ∀ q ∈ Q, (q : ℝ) < z := fun q hq => hz q (Finset.mem_insert_of_mem hq)
    have hpz : (p : ℝ) < z := hz p (Finset.mem_insert_self p Q)
    have hcard : (insert p Q).card = Q.card + 1 := Finset.card_insert_of_notMem hpQ
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    have hM : Q.card ≤ M := by omega
    obtain ⟨hA1, hA2⟩ := ih hposQ y z hzQ (M + 1) (by omega)
    obtain ⟨hB1, hB2⟩ := ih hposQ (y / p) (p : ℝ)
      (fun q hq => by exact_mod_cast hQp q hq) M hM
    have hV : eulerProd (insert p Q) ν = (1 - ν p) * eulerProd Q ν := by
      unfold eulerProd; rw [Finset.prod_insert hpQ]
    set V := eulerProd Q ν with hVdef
    -- the shifted sums for `insert p Q`
    have hodd : ∑ j ∈ Finset.range (M + 1),
        (if Odd j then bsum (insert p Q) ν (eulerBelow (insert p Q) ν) j y z else 0) =
        ∑ j ∈ Finset.range (M + 1), (if Odd j then bsum Q ν (eulerBelow Q ν) j y z else 0) +
        ν p * ∑ j ∈ Finset.range M, (if Even j then bsum Q ν (eulerBelow Q ν) j (y / p) p else 0) := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ' (fun j =>
        if Odd j then bsum Q ν (eulerBelow Q ν) j y z else 0), Finset.mul_sum]
      simp only [Nat.odd_add_one, Nat.not_odd_iff_even, Nat.not_odd_zero, if_false, add_zero]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [bsum_insert_succ ν hQp j y z]
      by_cases hj : Even j
      · have hnj : ¬ Odd j := Nat.not_odd_iff_even.mpr hj
        rw [if_pos hj, if_pos hj, if_pos hj, if_pos ⟨hpz, fun h => absurd h hnj⟩]
      · rw [if_neg hj, if_neg hj, if_neg hj, mul_zero, add_zero]
    have heven : ∑ j ∈ Finset.range (M + 1),
        (if Even j then bsum (insert p Q) ν (eulerBelow (insert p Q) ν) j y z else 0) =
        ∑ j ∈ Finset.range (M + 1), (if Even j then bsum Q ν (eulerBelow Q ν) j y z else 0) +
        ν p * ((if (p : ℝ) ^ 2 < y then
          ∑ j ∈ Finset.range M, (if Odd j then bsum Q ν (eulerBelow Q ν) j (y / p) p else 0)
          else 0) + (if y ≤ (p : ℝ) ^ 2 then V else 0)) := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ' (fun j =>
        if Even j then bsum Q ν (eulerBelow Q ν) j y z else 0)]
      have he0 : Even (0 : ℕ) := ⟨0, rfl⟩
      rw [if_pos he0, if_pos he0]
      simp only [Nat.even_add_one]
      rw [bsum_insert_zero ν hQp y z]
      have hsum : ∑ j ∈ Finset.range M, (if ¬ Even j then
          bsum (insert p Q) ν (eulerBelow (insert p Q) ν) (j + 1) y z else 0) =
          ∑ j ∈ Finset.range M, (if ¬ Even j then bsum Q ν (eulerBelow Q ν) (j + 1) y z else 0) +
          (if (p : ℝ) ^ 2 < y then ν p *
            ∑ j ∈ Finset.range M, (if Odd j then bsum Q ν (eulerBelow Q ν) j (y / p) p else 0)
            else 0) := by
        split_ifs with h2
        · rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro j _
          rw [bsum_insert_succ ν hQp j y z]
          by_cases hj : Even j
          · have hnj : ¬ Odd j := Nat.not_odd_iff_even.mpr hj
            rw [if_neg (not_not.mpr hj), if_neg (not_not.mpr hj), if_neg hnj, mul_zero, add_zero]
          · have hoj : Odd j := Nat.not_even_iff_odd.mp hj
            rw [if_pos hj, if_pos hj, if_pos hoj, if_pos ⟨hpz, fun _ => h2⟩]
        · rw [add_zero]
          apply Finset.sum_congr rfl
          intro j _
          rw [bsum_insert_succ ν hQp j y z]
          by_cases hj : Even j
          · rw [if_neg (not_not.mpr hj), if_neg (not_not.mpr hj)]
          · have hoj : Odd j := Nat.not_even_iff_odd.mp hj
            rw [if_pos hj, if_pos hj, if_neg (fun h => h2 (h.2 hoj)), add_zero]
      rw [hsum]
      by_cases h2 : (p : ℝ) ^ 2 < y
      · have h2' : ¬ y ≤ (p : ℝ) ^ 2 := not_le.mpr h2
        rw [if_pos h2, if_pos h2, if_neg h2',
          if_neg (show ¬ ((p : ℝ) < z ∧ y ≤ (p : ℝ) ^ 2) from fun h => h2' h.2)]
        ring
      · have h2' : y ≤ (p : ℝ) ^ 2 := not_lt.mp h2
        rw [if_neg h2, if_neg h2, if_pos h2',
          if_pos (show (p : ℝ) < z ∧ y ≤ (p : ℝ) ^ 2 from ⟨hpz, h2'⟩)]
        ring
    refine ⟨?_, ?_⟩
    · rw [lowerSum_insert ν hp hQp y, hA1, hB2, hodd, hV]
      ring
    · rw [upperSum_insert ν hp hQp y, hA2, heven, hV]
      by_cases h2 : (p : ℝ) ^ 2 < y
      · have h2' : ¬ y ≤ (p : ℝ) ^ 2 := not_le.mpr h2
        rw [if_pos h2, if_pos h2, if_neg h2', hB1]
        ring
      · have h2' : y ≤ (p : ℝ) ^ 2 := not_lt.mp h2
        rw [if_neg h2, if_neg h2, if_pos h2']
        ring

end P246hBuchstab

private theorem P246hTree.p246h_buchstab_identity (Q : Finset ℕ) (ν : ℕ → ℝ) (hQ : ∀ p ∈ Q, 0 < p) (y z : ℝ)
    (hz : ∀ p ∈ Q, (p : ℝ) < z) (N : ℕ) (hN : Q.card ≤ N) :
    P246hTree.HalfSieve.lowerSum ν y Q = P246hTree.HalfSieve.eulerProd Q ν -
      ∑ j ∈ (Finset.range N).filter (fun j : ℕ => Odd j),
        P246hTree.HalfSieve.bsum Q ν (P246hTree.HalfSieve.eulerBelow Q ν)
          j y z := by
  rw [Finset.sum_filter]
  exact (P246hBuchstab.key ν Q hQ y z hz N hN).1
end S_buchstab_identity

-- ===== P246hTree.p246h_bsum_support =====
section S_bsum_support
open P246hTree.HalfSieve

private theorem P246hTree.p246h_bsum_support (Q : Finset ℕ) (ν W : ℕ → ℝ) (hQ : ∀ p ∈ Q, 1 ≤ p) (j : ℕ) (y z : ℝ)
    (hz : 1 ≤ z) (hy : z ^ (j + 2) ≤ y) : bsum Q ν W j y z = 0 := by
  induction j generalizing y z with
  | zero =>
    simp only [bsum]
    apply Finset.sum_eq_zero
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hQ p hp'.1
    have hlt : (p : ℝ) ^ 2 < z ^ 2 := by
      exact pow_lt_pow_left₀ hp'.2.1 (by linarith) (by norm_num)
    have : y ≤ (p : ℝ) ^ 2 := hp'.2.2
    simp at hy
    exfalso
    linarith
  | succ j ih =>
    simp only [bsum]
    apply Finset.sum_eq_zero
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hQ p hp'.1
    have hpz : (p : ℝ) < z := hp'.2.1
    rw [ih (y / p) p hp1 ?_, mul_zero]
    rw [le_div_iff₀ (by linarith)]
    calc (p : ℝ) ^ (j + 2) * p = (p : ℝ) ^ (j + 1 + 2) := by ring
      _ ≤ z ^ (j + 1 + 2) := pow_le_pow_left₀ (by linarith) hpz.le _
      _ ≤ y := hy
end S_bsum_support

-- ===== P246hTree.p246h_dsum_split =====
section S_dsum_split
namespace P246hDsumSplit

open P246hTree.HalfSieve

private lemma bsum_mono (Q : Finset ℕ) (ν : ℕ → ℝ) (hν : ∀ p ∈ Q, 0 ≤ ν p) (W W' : ℕ → ℝ)
    (hW : ∀ p ∈ Q, W p ≤ W' p) : ∀ (j : ℕ) (y z : ℝ), bsum Q ν W j y z ≤ bsum Q ν W' j y z := by
  intro j
  induction j with
  | zero =>
    intro y z
    simp only [bsum]
    apply Finset.sum_le_sum
    intro p hp
    have hpQ := (Finset.mem_filter.mp hp).1
    exact mul_le_mul_of_nonneg_left (hW p hpQ) (hν p hpQ)
  | succ j ih =>
    intro y z
    simp only [bsum]
    apply Finset.sum_le_sum
    intro p hp
    have hpQ := (Finset.mem_filter.mp hp).1
    exact mul_le_mul_of_nonneg_left (ih _ _) (hν p hpQ)

private lemma bsum_lin (Q : Finset ℕ) (ν : ℕ → ℝ) (a b : ℝ) (W₁ W₂ : ℕ → ℝ) :
    ∀ (j : ℕ) (y z : ℝ), bsum Q ν (fun p => a * W₁ p + b * W₂ p) j y z =
      a * bsum Q ν W₁ j y z + b * bsum Q ν W₂ j y z := by
  intro j
  induction j with
  | zero =>
    intro y z
    simp only [bsum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro p _; ring
  | succ j ih =>
    intro y z
    simp only [bsum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro p _
    rw [ih]; ring

end P246hDsumSplit

open P246hDsumSplit P246hTree.HalfSieve

private theorem P246hTree.p246h_dsum_split (Q : Finset ℕ) (ν : ℕ → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hQ : ∀ p ∈ Q, p.Prime ∧ 0 < ν p ∧ ν p < 1) (hB : P246hTree.HalfSieve.HalfDimBound Q ν K)
    (z : ℝ) (hz : ∀ p ∈ Q, (p : ℝ) < z) (j : ℕ) (y : ℝ) :
    bsum Q ν (eulerBelow Q ν) j y z ≤
      eulerProd Q ν * Real.sqrt (Real.log z) *
        (bsum Q ν (fun p => Real.log p ^ (-(1 / 2 : ℝ))) j y z +
          K * bsum Q ν (fun p => Real.log p ^ (-(3 / 2 : ℝ))) j y z) := by
  set V := eulerProd Q ν with hV
  set c := V * Real.sqrt (Real.log z) with hc
  -- the weight bound
  have hW : ∀ p ∈ Q, eulerBelow Q ν p ≤
      c * Real.log p ^ (-(1 / 2 : ℝ)) + (c * K) * Real.log p ^ (-(3 / 2 : ℝ)) := by
    intro p hp
    obtain ⟨hpr, hν0, hν1⟩ := hQ p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
    have hpz : (p : ℝ) < z := hz p hp
    have hlp : 0 < Real.log p := Real.log_pos (by linarith)
    have hlz : Real.log p ≤ Real.log z := Real.log_le_log (by linarith) hpz.le
    -- `V = eulerBelow · ∏_{q ≥ p} (1 - ν q)`
    have hsplit : V = eulerBelow Q ν p * ∏ q ∈ Q.filter (fun q : ℕ => p ≤ q), (1 - ν q) := by
      rw [hV]; unfold eulerProd eulerBelow
      rw [← Finset.prod_filter_mul_prod_filter_not Q (fun q : ℕ => q < p)]
      congr 1
      apply Finset.prod_congr (by ext q; simp [not_lt]) (fun _ _ => rfl)
    have hpos : ∀ q ∈ Q, 0 < 1 - ν q := fun q hq => by linarith [(hQ q hq).2.2]
    have hP : 0 < ∏ q ∈ Q.filter (fun q : ℕ => p ≤ q), (1 - ν q) :=
      Finset.prod_pos fun q hq => hpos q (Finset.mem_of_mem_filter q hq)
    have hfilt : Q.filter (fun q : ℕ => p ≤ q) = Q.filter (fun q : ℕ => (p : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) < z) := by
      ext q; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hq, hpq⟩; exact ⟨hq, by exact_mod_cast hpq, hz q hq⟩
      · rintro ⟨hq, hpq, _⟩; exact ⟨hq, by exact_mod_cast hpq⟩
    have hbound := hB p z hp2 hpz.le
    rw [← hfilt, Finset.prod_inv_distrib] at hbound
    -- eulerBelow = V / ∏
    have heb : eulerBelow Q ν p = V * (∏ q ∈ Q.filter (fun q : ℕ => p ≤ q), (1 - ν q))⁻¹ := by
      rw [hsplit, mul_assoc, mul_inv_cancel₀ hP.ne', mul_one]
    have hV0 : 0 ≤ V := by
      rw [hV]; unfold eulerProd; exact Finset.prod_nonneg fun q hq => (hpos q hq).le
    rw [heb]
    calc V * (∏ q ∈ Q.filter (fun q : ℕ => p ≤ q), (1 - ν q))⁻¹
        ≤ V * (Real.sqrt (Real.log z / Real.log p) * (1 + K / Real.log p)) :=
          mul_le_mul_of_nonneg_left hbound hV0
      _ = c * Real.log p ^ (-(1 / 2 : ℝ)) + (c * K) * Real.log p ^ (-(3 / 2 : ℝ)) := by
          rw [hc, Real.sqrt_div' _ hlp.le, Real.sqrt_eq_rpow (Real.log p),
            show (-(3 / 2 : ℝ)) = -(1 / 2) + (-1) by norm_num, Real.rpow_add hlp, Real.rpow_neg_one,
            Real.rpow_neg hlp.le]
          have : 0 < Real.log p ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hlp _
          first | (field_simp; ring) | field_simp
  have hν : ∀ p ∈ Q, 0 ≤ ν p := fun p hp => (hQ p hp).2.1.le
  have h1 := bsum_mono Q ν hν _ _ hW j y z
  rw [bsum_lin Q ν c (c * K) _ _ j y z] at h1
  calc bsum Q ν (eulerBelow Q ν) j y z
      ≤ c * bsum Q ν (fun p => Real.log p ^ (-(1 / 2 : ℝ))) j y z +
          (c * K) * bsum Q ν (fun p => Real.log p ^ (-(3 / 2 : ℝ))) j y z := h1
    _ = V * Real.sqrt (Real.log z) *
          (bsum Q ν (fun p => Real.log p ^ (-(1 / 2 : ℝ))) j y z +
            K * bsum Q ν (fun p => Real.log p ^ (-(3 / 2 : ℝ))) j y z) := by rw [hc]; ring
end S_dsum_split

-- ===== P246hTree.p246h_main_step =====
section S_main_step
namespace P246hMainStep

open P246hTree.HalfSieve MeasureTheory Set

/-- `u⁻¹ (1 - 1/u)^{-1/2} = 1/√(u(u-1))` for `u > 1`. -/
private lemma ker_eq {u : ℝ} (hu : 1 < u) : (1 - u⁻¹) ^ (-(1 / 2 : ℝ)) / u = 1 / Real.sqrt (u * (u - 1)) := by
  have hu0 : 0 < u := by linarith
  have h1 : 0 < u - 1 := by linarith
  have hfrac : 1 - u⁻¹ = (u - 1) / u := by field_simp
  have hsu : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu0
  have hsu1 : 0 < Real.sqrt (u - 1) := Real.sqrt_pos.mpr h1
  have hsq : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu0.le
  rw [hfrac, Real.rpow_neg (div_nonneg h1.le hu0.le), ← Real.sqrt_eq_rpow, Real.sqrt_div h1.le, inv_div,
    Real.sqrt_mul hu0.le]
  calc Real.sqrt u / Real.sqrt (u - 1) / u
      = Real.sqrt u / Real.sqrt (u - 1) / (Real.sqrt u * Real.sqrt u) := by rw [hsq]
    _ = 1 / (Real.sqrt u * Real.sqrt (u - 1)) := by field_simp

/-- The comparison function `B(t) = g_j(log(y/t)/log t) · log(3y/t)^{-1/2}`. -/
private noncomputable def Bf (j : ℕ) (y t : ℝ) : ℝ :=
  gfun j (Real.log (y / t) / Real.log t) * Real.log (3 * (y / t)) ^ (-(1 / 2 : ℝ))

private lemma log3_pos {y t : ℝ} (ht0 : 0 < t) (hty : t ≤ y) : Real.log 3 ≤ Real.log (3 * (y / t)) := by
  apply Real.log_le_log (by norm_num)
  have : 1 ≤ y / t := by rw [le_div_iff₀ ht0]; linarith
  linarith

private lemma Bf_nonneg (j : ℕ) {y t : ℝ} (ht0 : 0 < t) (hty : t ≤ y) : 0 ≤ Bf j y t := by
  have hl : 0 < Real.log (3 * (y / t)) :=
    lt_of_lt_of_le (Real.log_pos (by norm_num)) (log3_pos ht0 hty)
  exact mul_nonneg ((P246hTree.p246h_g_basic j).2.2.1 _) (Real.rpow_nonneg hl.le _)

/-- `B` is increasing on `[2, y]`. -/
private lemma Bf_mono (j : ℕ) {y a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) (hby : b ≤ y) : Bf j y a ≤ Bf j y b := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hla : 0 < Real.log a := Real.log_pos (by linarith)
  have hlab : Real.log a ≤ Real.log b := Real.log_le_log ha0 hab
  have hly : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  have hs : Real.log (y / b) / Real.log b ≤ Real.log (y / a) / Real.log a := by
    rw [Real.log_div (by linarith) hb0.ne', Real.log_div (by linarith) ha0.ne', sub_div, sub_div,
      div_self (by linarith), div_self hla.ne']
    have : Real.log y / Real.log b ≤ Real.log y / Real.log a :=
      div_le_div_of_nonneg_left hly hla hlab
    linarith
  have hg := (P246hTree.p246h_g_basic j).2.1 hs
  have hLa := log3_pos ha0 (le_trans hab hby)
  have hLb := log3_pos hb0 hby
  have hLab : Real.log (3 * (y / b)) ≤ Real.log (3 * (y / a)) := by
    apply Real.log_le_log (by have : 0 < y / b := div_pos (by linarith) hb0; linarith)
    have : y / b ≤ y / a := div_le_div_of_nonneg_left (by linarith) ha0 hab
    linarith
  have hlb : 0 < Real.log (3 * (y / b)) := lt_of_lt_of_le (Real.log_pos (by norm_num)) hLb
  have hr : Real.log (3 * (y / a)) ^ (-(1 / 2 : ℝ)) ≤ Real.log (3 * (y / b)) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hlb hLab (by norm_num)
  unfold Bf
  exact mul_le_mul hg hr (Real.rpow_nonneg (le_trans hlb.le hLab) _)
    ((P246hTree.p246h_g_basic j).2.2.1 _)

/-- The substitution `t = e^{ℓ/u}` for `∫ B(t) / (t log t) dt`. -/
private lemma subst {j : ℕ} {y a b : ℝ} (hy : 1 < y) (ha : 1 < a) (hab : a ≤ b) (hby : b ≤ y) :
    ∫ t in a..b, Bf j y t / (t * Real.log t) =
      ∫ u in (Real.log y / Real.log b)..(Real.log y / Real.log a),
        gfun j (u - 1) * (Real.log 3 + Real.log y - Real.log y / u) ^ (-(1 / 2 : ℝ)) / u := by
  set ℓ := Real.log y with hℓ
  have hℓ0 : 0 < ℓ := Real.log_pos hy
  have hla : 0 < Real.log a := Real.log_pos ha
  have hlb : 0 < Real.log b := Real.log_pos (by linarith)
  set ua := ℓ / Real.log a with hua
  set ub := ℓ / Real.log b with hub
  have hub0 : 0 < ub := div_pos hℓ0 hlb
  have hua0 : 0 < ua := div_pos hℓ0 hla
  have hubua : ub ≤ ua := div_le_div_of_nonneg_left hℓ0.le hla (Real.log_le_log (by linarith) hab)
  set φ : ℝ → ℝ := fun u => Real.exp (ℓ * u⁻¹) with hφ
  set φ' : ℝ → ℝ := fun u => Real.exp (ℓ * u⁻¹) * (ℓ * -(u ^ 2)⁻¹) with hφ'
  have hpos : ∀ u ∈ uIcc ub ua, 0 < u := fun u hu => by
    rw [uIcc_of_le hubua] at hu; linarith [hu.1]
  have hderiv : ∀ u ∈ uIcc ub ua, HasDerivAt φ (φ' u) u := by
    intro u hu
    have hu0 := hpos u hu
    exact ((hasDerivAt_inv hu0.ne').const_mul ℓ).exp
  have hφ'c : ContinuousOn φ' (uIcc ub ua) := by
    intro u hu
    have hu0 := hpos u hu
    refine ContinuousAt.continuousWithinAt ?_
    exact ((continuousAt_const.mul (continuousAt_inv₀ hu0.ne')).rexp).mul
      (continuousAt_const.mul ((continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 hu0.ne')).neg)
  have hφa : φ ua = a := by
    have : ℓ * ua⁻¹ = Real.log a := by rw [hua]; field_simp
    simp only [hφ]; rw [this, Real.exp_log (by linarith)]
  have hφb : φ ub = b := by
    have : ℓ * ub⁻¹ = Real.log b := by rw [hub]; field_simp
    simp only [hφ]; rw [this, Real.exp_log (by linarith)]
  have himage : φ '' uIcc ub ua ⊆ Icc a b := by
    rintro t ⟨u, hu, rfl⟩
    rw [uIcc_of_le hubua] at hu
    have hu0 : 0 < u := by linarith [hu.1]
    constructor
    · rw [← hφa]; simp only [hφ]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (inv_anti₀ hu0 hu.2) hℓ0.le)
    · rw [← hφb]; simp only [hφ]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (inv_anti₀ hub0 hu.1) hℓ0.le)
  -- continuity of the integrand on `[a, b]`
  have hgc : ContinuousOn (fun t => Bf j y t / (t * Real.log t)) (φ '' uIcc ub ua) := by
    refine ContinuousOn.mono ?_ himage
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have hlt : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
    have hyt : 0 < y / t := div_pos (by linarith) ht0
    have hL : 0 < Real.log (3 * (y / t)) :=
      lt_of_lt_of_le (Real.log_pos (by norm_num)) (log3_pos ht0 (le_trans ht.2 hby))
    refine ContinuousAt.continuousWithinAt ?_
    unfold Bf
    have hg := (P246hTree.p246h_g_basic j).1
    have h1 : ContinuousAt (fun t => Real.log (y / t) / Real.log t) t :=
      ((Real.continuousAt_log hyt.ne').comp (continuousAt_const.div continuousAt_id ht0.ne')).div
        (Real.continuousAt_log ht0.ne') hlt.ne'
    have h2 : ContinuousAt (fun t => Real.log (3 * (y / t))) t :=
      (Real.continuousAt_log (by positivity)).comp
        (continuousAt_const.mul (continuousAt_const.div continuousAt_id ht0.ne'))
    exact ((hg.continuousAt.comp h1).mul (h2.rpow_const (Or.inl hL.ne'))).div
      (continuousAt_id.mul (Real.continuousAt_log ht0.ne')) (mul_pos ht0 hlt).ne'
  have hsub := intervalIntegral.integral_comp_mul_deriv' hderiv hφ'c hgc
  rw [hφa, hφb] at hsub
  rw [intervalIntegral.integral_symm, ← hsub, ← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro u hu
  have hu0 := hpos u hu
  have hφu : 0 < φ u := Real.exp_pos _
  have hlogφ : Real.log (φ u) = ℓ / u := by simp only [hφ]; rw [Real.log_exp, div_eq_mul_inv]
  have e1 : Real.log (y / φ u) = ℓ - ℓ / u := by rw [Real.log_div (by linarith) hφu.ne', hlogφ]
  have e2 : Real.log (3 * (y / φ u)) = Real.log 3 + ℓ - ℓ / u := by
    rw [Real.log_mul (by norm_num) (div_pos (by linarith) hφu).ne', e1]; ring
  have e3 : (ℓ - ℓ / u) / (ℓ / u) = u - 1 := by field_simp
  have hφ'u : φ' u = φ u * (ℓ * -(u ^ 2)⁻¹) := rfl
  simp only [Function.comp, Bf]
  rw [e1, e2, hlogφ, e3, hφ'u]
  have hφne : φ u ≠ 0 := hφu.ne'
  first | (field_simp; ring) | field_simp

end P246hMainStep

open P246hMainStep P246hTree.HalfSieve MeasureTheory Set

private theorem P246hTree.p246h_main_step (Q : Finset ℕ) (ν : ℕ → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hQ2 : ∀ p ∈ Q, 2 ≤ p) (hν : ∀ p ∈ Q, 0 ≤ ν p ∧ ν p < 1) (hB : P246hTree.HalfSieve.HalfDimBound Q ν K)
    (j : ℕ) (y z : ℝ)
    (hz : 2 ≤ z) (hy : 1 ≤ y) (hs : (if Odd (j + 1) then (1 : ℝ) else 0) ≤ Real.log y / Real.log z) :
    ∑ p ∈ Q.filter (fun p : ℕ => (p : ℝ) < z ∧ (Odd j → (p : ℝ) ^ 2 < y)),
        ν p * (if y < (p : ℝ) ^ (j + 3) then
          gfun j (Real.log (y / p) / Real.log p) * Real.log (3 * (y / p)) ^ (-(1 / 2 : ℝ))
          else 0) ≤
      gfun (j + 1) (Real.log y / Real.log z) * Real.log (3 * y) ^ (-(1 / 2 : ℝ)) +
        K * ((j : ℝ) + 3) * gfun j (Real.log y / Real.log z - 1) / Real.log y := by
  have hg := fun (i : ℕ) => P246hTree.p246h_g_basic i
  set ℓ := Real.log y with hℓ
  have hlz : 0 < Real.log z := Real.log_pos (by linarith)
  have hℓ0 : 0 ≤ ℓ := Real.log_nonneg hy
  set s := ℓ / Real.log z with hsdef
  have hj3 : (0 : ℝ) < (j : ℝ) + 3 := by positivity
  have hRHS : 0 ≤ gfun (j + 1) s * Real.log (3 * y) ^ (-(1 / 2 : ℝ)) +
      K * ((j : ℝ) + 3) * gfun j (s - 1) / ℓ := by
    have h3y : 0 ≤ Real.log (3 * y) := Real.log_nonneg (by linarith)
    exact add_nonneg (mul_nonneg ((hg _).2.2.1 _) (Real.rpow_nonneg h3y _))
      (div_nonneg (mul_nonneg (mul_nonneg hK hj3.le) ((hg _).2.2.1 _)) hℓ0)
  -- the summand as `B`
  have hsum_eq : ∑ p ∈ Q.filter (fun p : ℕ => (p : ℝ) < z ∧ (Odd j → (p : ℝ) ^ 2 < y)),
      ν p * (if y < (p : ℝ) ^ (j + 3) then
        gfun j (Real.log (y / p) / Real.log p) * Real.log (3 * (y / p)) ^ (-(1 / 2 : ℝ)) else 0) =
      ∑ p ∈ (Q.filter (fun p : ℕ => (p : ℝ) < z ∧ (Odd j → (p : ℝ) ^ 2 < y))).filter
        (fun p : ℕ => y < (p : ℝ) ^ (j + 3)), ν p * Bf j y p := by
    symm
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    split_ifs <;> simp [Bf]
  rw [hsum_eq]
  rcases eq_or_lt_of_le hℓ0 with hℓz | hℓpos
  · -- `y = 1`: the sum is empty
    have hy1 : y = 1 := by
      have h := Real.log_eq_zero.mp hℓz.symm
      rcases h with h | h | h
      · linarith
      · exact h
      · linarith
    rw [Finset.sum_eq_zero]
    · exact hRHS
    intro p hp
    have hp' := Finset.mem_filter.mp (Finset.mem_of_mem_filter p hp)
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hQ2 p hp'.1
    by_cases hj : Odd j
    · have := hp'.2.2 hj
      rw [hy1] at this; nlinarith
    · have hje : Odd (j + 1) := (Nat.not_odd_iff_even.mp hj).add_one
      rw [if_pos hje, hsdef, ← hℓz, zero_div] at hs
      norm_num at hs
  have hy1 : 1 < y := by
    by_contra h
    push_neg at h
    have : y = 1 := le_antisymm h hy
    rw [hℓ, this, Real.log_one] at hℓpos
    exact lt_irrefl _ hℓpos
  have hsy : 1 ≤ Real.sqrt y := Real.one_le_sqrt.mpr hy
  have hsqy : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt (by linarith)
  -- the cut `z*`
  set zs : ℝ := if Odd j then min z (Real.sqrt y) else z with hzs
  have hzs_le_z : zs ≤ z := by rw [hzs]; split_ifs <;> simp
  have hz_le_y : Odd (j + 1) → z ≤ y := by
    intro hje
    rw [if_pos hje] at hs
    have : Real.log z ≤ ℓ := by rw [hsdef, le_div_iff₀ hlz, one_mul] at hs; exact hs
    exact (Real.log_le_log_iff (by linarith) (by linarith)).mp this
  have hzs_le_y : zs ≤ y := by
    rw [hzs]
    split_ifs with hj
    · exact le_trans (min_le_right _ _) (by nlinarith)
    · exact hz_le_y (Nat.not_odd_iff_even.mp hj).add_one
  -- `w' = max(y^{1/(j+3)}, 2)`
  set w : ℝ := Real.exp (ℓ / ((j : ℝ) + 3)) with hw
  set w' : ℝ := max w 2 with hw'
  have hw'2 : 2 ≤ w' := le_max_right _ _
  have hlogw' : ℓ / ((j : ℝ) + 3) ≤ Real.log w' := by
    rw [hw']
    calc ℓ / ((j : ℝ) + 3) = Real.log w := by rw [hw, Real.log_exp]
      _ ≤ Real.log (max w 2) := Real.log_le_log (Real.exp_pos _) (le_max_left _ _)
  have hlw'pos : 0 < Real.log w' := Real.log_pos (by linarith)
  -- the summation range
  have hsubset : (Q.filter (fun p : ℕ => (p : ℝ) < z ∧ (Odd j → (p : ℝ) ^ 2 < y))).filter
      (fun p : ℕ => y < (p : ℝ) ^ (j + 3)) ⊆ Q.filter (fun p : ℕ => w' ≤ (p : ℝ) ∧ (p : ℝ) < zs) := by
    intro p hp
    have hp1 := Finset.mem_filter.mp hp
    have hp2 := Finset.mem_filter.mp hp1.1
    have hpQ := hp2.1
    have hp2' : (2 : ℝ) ≤ p := by exact_mod_cast hQ2 p hpQ
    refine Finset.mem_filter.mpr ⟨hpQ, ?_, ?_⟩
    · refine max_le ?_ hp2'
      have hpp : 0 < (p : ℝ) := by linarith
      have h1 : ℓ < ((j : ℝ) + 3) * Real.log p := by
        have := Real.log_lt_log (by linarith) hp1.2
        rw [Real.log_pow] at this
        push_cast at this
        linarith
      rw [hw]
      calc Real.exp (ℓ / ((j : ℝ) + 3)) ≤ Real.exp (Real.log p) :=
            Real.exp_le_exp.mpr ((div_le_iff₀ hj3).mpr (by linarith))
        _ = p := Real.exp_log hpp
    · rw [hzs]
      split_ifs with hj
      · refine lt_min hp2.2.1 ?_
        have := hp2.2.2 hj
        rw [Real.lt_sqrt (by linarith)]
        exact this
      · exact hp2.2.1
  have hnn : ∀ p ∈ Q.filter (fun p : ℕ => w' ≤ (p : ℝ) ∧ (p : ℝ) < zs), 0 ≤ ν p * Bf j y p := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    exact mul_nonneg (hν p hp'.1).1 (Bf_nonneg j (by linarith [hp'.2.1]) (by linarith [hp'.2.2]))
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun p hp _ => hnn p hp)) ?_
  rcases le_or_gt zs w' with hzw | hzw
  · -- empty range
    rw [Finset.sum_eq_zero]
    · exact hRHS
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    linarith [hp'.2.1, hp'.2.2]
  -- Lemma 8 on `[w', z*]`
  have hmono : MonotoneOn (Bf j y) (Icc w' zs) := fun a ha b hb hab =>
    Bf_mono j (le_trans hw'2 ha.1) hab (le_trans hb.2 hzs_le_y)
  have hB0 : ∀ t ∈ Icc w' zs, 0 ≤ Bf j y t := fun t ht =>
    Bf_nonneg j (by linarith [ht.1]) (le_trans ht.2 hzs_le_y)
  have hL8 := P246hTree.p246h_partial_summation Q ν K hK hν hB w' zs hw'2 hzw.le (Bf j y)
    hB0 (Or.inr hmono)
  refine le_trans hL8 ?_
  -- the error term
  have hmax : max (Bf j y w') (Bf j y zs) = Bf j y zs :=
    max_eq_right (hmono ⟨le_rfl, hzw.le⟩ ⟨hzw.le, le_rfl⟩ hzw.le)
  have hzs_pos : 0 < Real.log zs := Real.log_pos (by linarith)
  have hBzs : Bf j y zs ≤ gfun j (s - 1) := by
    unfold Bf
    have harg : s - 1 ≤ Real.log (y / zs) / Real.log zs := by
      rw [Real.log_div (by linarith) (by linarith), sub_div, div_self hzs_pos.ne', hsdef]
      have : ℓ / Real.log z ≤ ℓ / Real.log zs :=
        div_le_div_of_nonneg_left hℓ0 hzs_pos (Real.log_le_log (by linarith) hzs_le_z)
      linarith
    have hg1 := (hg j).2.1 harg
    have hL1 : 1 ≤ Real.log (3 * (y / zs)) := by
      have h3 := log3_pos (y := y) (t := zs) (by linarith) hzs_le_y
      have : (1 : ℝ) ≤ Real.log 3 := by
        rw [Real.le_log_iff_exp_le (by norm_num)]
        have := Real.exp_one_lt_d9; linarith
      linarith
    have hr : Real.log (3 * (y / zs)) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num)
    calc gfun j (Real.log (y / zs) / Real.log zs) * Real.log (3 * (y / zs)) ^ (-(1 / 2 : ℝ))
        ≤ gfun j (s - 1) * 1 :=
          mul_le_mul hg1 hr (Real.rpow_nonneg (by linarith) _) ((hg j).2.2.1 _)
      _ = gfun j (s - 1) := mul_one _
  have herr : K * max (Bf j y w') (Bf j y zs) / Real.log w' ≤ K * ((j : ℝ) + 3) * gfun j (s - 1) / ℓ := by
    rw [hmax]
    have h1 : 1 / Real.log w' ≤ ((j : ℝ) + 3) / ℓ := by
      rw [div_le_div_iff₀ hlw'pos hℓpos, one_mul]
      rw [div_le_iff₀ hj3] at hlogw'
      linarith
    have hB0' : 0 ≤ Bf j y zs := hB0 zs ⟨hzw.le, le_rfl⟩
    calc K * Bf j y zs / Real.log w' = K * Bf j y zs * (1 / Real.log w') := by ring
      _ ≤ K * gfun j (s - 1) * (((j : ℝ) + 3) / ℓ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hBzs hK) h1 (by positivity)
            (mul_nonneg hK ((hg j).2.2.1 _))
      _ = K * ((j : ℝ) + 3) * gfun j (s - 1) / ℓ := by ring
  -- the main integral
  have hmain : (1 / 2) * (∫ t in w'..zs, Bf j y t / (t * Real.log t)) ≤
      gfun (j + 1) s * Real.log (3 * y) ^ (-(1 / 2 : ℝ)) := by
    rw [subst hy1 (by linarith) hzw.le hzs_le_y]
    set us := ℓ / Real.log zs with hus
    set Us := ℓ / Real.log w' with hUs
    have husUs : us ≤ Us := div_le_div_of_nonneg_left hℓ0 hlw'pos (Real.log_le_log (by linarith) hzw.le)
    have hUs3 : Us ≤ (j : ℝ) + 3 := by
      rw [hUs, div_le_iff₀ hlw'pos]
      rw [div_le_iff₀ hj3] at hlogw'
      linarith
    -- `us = max s c_j`
    have hus_eq : us = max s (if Even j then (1 : ℝ) else 2) := by
      rw [hus, hzs]
      by_cases hj : Odd j
      · have hne : ¬ Even j := Nat.not_even_iff_odd.mpr hj
        rw [if_pos hj, if_neg hne]
        rcases le_total z (Real.sqrt y) with hzy | hzy
        · rw [min_eq_left hzy]
          have hle : (2 : ℝ) ≤ ℓ / Real.log z := by
            rw [le_div_iff₀ hlz]
            have := Real.log_le_log (by linarith) hzy
            rw [Real.log_sqrt (by linarith)] at this
            linarith
          rw [max_eq_left (by rw [hsdef]; exact hle)]
        · rw [min_eq_right hzy, Real.log_sqrt (by linarith)]
          have hle : ℓ / Real.log z ≤ 2 := by
            rw [div_le_iff₀ hlz]
            have := Real.log_le_log (by linarith) hzy
            rw [Real.log_sqrt (by linarith)] at this
            linarith
          rw [max_eq_right (by rw [hsdef]; exact hle), ← hℓ]
          field_simp
      · have he : Even j := Nat.not_odd_iff_even.mp hj
        rw [if_neg hj, if_pos he]
        have hje : Odd (j + 1) := he.add_one
        have : 1 ≤ s := by have := hs; rw [if_pos hje] at this; exact this
        rw [max_eq_left this]
    have hus1 : 1 ≤ us := by rw [hus_eq]; refine le_trans ?_ (le_max_right _ _); split_ifs <;> norm_num
    have hint_g := (hg j).2.2.2.2.2
    have hL : 0 < Real.log (3 * y) := Real.log_pos (by linarith)
    have hL3 : Real.log (3 * y) = Real.log 3 + ℓ := Real.log_mul (by norm_num) (by linarith)
    -- integrability of the substituted integrand
    have hcont : ContinuousOn (fun u => gfun j (u - 1) * (Real.log 3 + ℓ - ℓ / u) ^ (-(1 / 2 : ℝ)) / u)
        (uIcc us Us) := by
      intro u hu
      rw [uIcc_of_le husUs] at hu
      have hu1 : 1 ≤ u := le_trans hus1 hu.1
      have hu0 : 0 < u := by linarith
      have hpos : 0 < Real.log 3 + ℓ - ℓ / u := by
        have : ℓ / u ≤ ℓ := div_le_self hℓ0 hu1
        have : 0 < Real.log 3 := Real.log_pos (by norm_num)
        linarith
      refine ContinuousAt.continuousWithinAt ?_
      exact (((hg j).1.continuousAt.comp (continuousAt_id.sub continuousAt_const)).mul
        ((continuousAt_const.sub (continuousAt_const.div continuousAt_id hu0.ne')).rpow_const
          (Or.inl hpos.ne'))).div continuousAt_id hu0.ne'
    have hle1 : ∫ u in us..Us, gfun j (u - 1) * (Real.log 3 + ℓ - ℓ / u) ^ (-(1 / 2 : ℝ)) / u ≤
        ∫ u in us..Us, Real.log (3 * y) ^ (-(1 / 2 : ℝ)) * (gfun j (u - 1) / Real.sqrt (u * (u - 1))) := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo husUs (hcont.intervalIntegrable)
        ((hint_g us Us hus1 (le_trans hus1 husUs)).const_mul _)
      intro u hu
      have hu1 : 1 < u := lt_of_le_of_lt hus1 hu.1
      have hu0 : 0 < u := by linarith
      have hfac : (1 - u⁻¹) * Real.log (3 * y) ≤ Real.log 3 + ℓ - ℓ / u := by
        rw [hL3]
        have : 0 ≤ Real.log 3 / u := div_nonneg (Real.log_nonneg (by norm_num)) hu0.le
        have e : (1 - u⁻¹) * (Real.log 3 + ℓ) = Real.log 3 + ℓ - ℓ / u - Real.log 3 / u := by
          field_simp
          ring
        linarith
      have h1u : 0 < 1 - u⁻¹ := by
        have : u⁻¹ < 1 := inv_lt_one_of_one_lt₀ hu1
        linarith
      have hpow : (Real.log 3 + ℓ - ℓ / u) ^ (-(1 / 2 : ℝ)) ≤
          (1 - u⁻¹) ^ (-(1 / 2 : ℝ)) * Real.log (3 * y) ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.mul_rpow h1u.le hL.le]
        exact Real.rpow_le_rpow_of_nonpos (mul_pos h1u hL) hfac (by norm_num)
      have hgn := (hg j).2.2.1 (u - 1)
      calc gfun j (u - 1) * (Real.log 3 + ℓ - ℓ / u) ^ (-(1 / 2 : ℝ)) / u
          ≤ gfun j (u - 1) * ((1 - u⁻¹) ^ (-(1 / 2 : ℝ)) * Real.log (3 * y) ^ (-(1 / 2 : ℝ))) / u := by
            apply div_le_div_of_nonneg_right _ hu0.le
            exact mul_le_mul_of_nonneg_left hpow hgn
        _ = Real.log (3 * y) ^ (-(1 / 2 : ℝ)) * (gfun j (u - 1) * ((1 - u⁻¹) ^ (-(1 / 2 : ℝ)) / u)) := by ring
        _ = Real.log (3 * y) ^ (-(1 / 2 : ℝ)) * (gfun j (u - 1) / Real.sqrt (u * (u - 1))) := by
            rw [ker_eq hu1, mul_one_div]
    have hle2 : ∫ u in us..Us, gfun j (u - 1) / Real.sqrt (u * (u - 1)) ≤
        ∫ u in us..((j : ℝ) + 3), gfun j (u - 1) / Real.sqrt (u * (u - 1)) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hint_g us Us hus1 (le_trans hus1 husUs))
        (hint_g Us ((j : ℝ) + 3) (le_trans hus1 husUs) (by linarith))]
      have : 0 ≤ ∫ u in Us..((j : ℝ) + 3), gfun j (u - 1) / Real.sqrt (u * (u - 1)) :=
        intervalIntegral.integral_nonneg hUs3 (fun u _ => div_nonneg ((hg j).2.2.1 _) (Real.sqrt_nonneg _))
      linarith
    have hgj1 : gfun (j + 1) s = (1 / 2) * ∫ u in us..((j : ℝ) + 3), gfun j (u - 1) / Real.sqrt (u * (u - 1)) := by
      rw [hus_eq]; rfl
    rw [intervalIntegral.integral_const_mul] at hle1
    have hLpow : 0 ≤ Real.log (3 * y) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hL.le _
    rw [hgj1]
    calc (1 / 2) * ∫ u in us..Us, gfun j (u - 1) * (Real.log 3 + ℓ - ℓ / u) ^ (-(1 / 2 : ℝ)) / u
        ≤ (1 / 2) * (Real.log (3 * y) ^ (-(1 / 2 : ℝ)) *
            ∫ u in us..Us, gfun j (u - 1) / Real.sqrt (u * (u - 1))) :=
          mul_le_mul_of_nonneg_left hle1 (by norm_num)
      _ ≤ (1 / 2) * (Real.log (3 * y) ^ (-(1 / 2 : ℝ)) *
            ∫ u in us..((j : ℝ) + 3), gfun j (u - 1) / Real.sqrt (u * (u - 1))) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact mul_le_mul_of_nonneg_left hle2 hLpow
      _ = (1 / 2) * (∫ u in us..((j : ℝ) + 3), gfun j (u - 1) / Real.sqrt (u * (u - 1))) *
            Real.log (3 * y) ^ (-(1 / 2 : ℝ)) := by ring
  linarith [hmain, herr]
end S_main_step

-- ===== P246hTree.p246h_env_step =====
section S_env_step
namespace P246hEnvStep

open P246hTree.HalfSieve MeasureTheory Set

private lemma Genv_ge {u : ℝ} (hu : 1 ≤ u) : Genv u = Real.exp (-u) := by simp [Genv, hu]

private lemma Genv_lt {u : ℝ} (hu : u < 1) : Genv u = Real.exp (-2) := by simp [Genv, not_le.mpr hu]

private lemma Genv_nonneg (u : ℝ) : 0 ≤ Genv u := by
  unfold Genv; split_ifs <;> exact (Real.exp_pos _).le

private lemma Genv_le_exp1 (u : ℝ) : Genv u ≤ Real.exp (-1) := by
  unfold Genv
  split_ifs with h
  · exact Real.exp_le_exp.mpr (by linarith)
  · exact Real.exp_le_exp.mpr (by norm_num)

private lemma Genv_ge_exp2 {u : ℝ} (hu : u ≤ 2) : Real.exp (-2) ≤ Genv u := by
  unfold Genv
  split_ifs
  · exact Real.exp_le_exp.mpr (by linarith)
  · exact le_rfl

private lemma Genv_meas : Measurable Genv := by
  unfold Genv
  exact Measurable.ite (measurableSet_le measurable_const measurable_id)
    (Real.measurable_exp.comp measurable_neg) measurable_const

/-- `e^{-max(s-1,1)} ≤ e·G(s)`. -/
private lemma exp_max_le {s : ℝ} : Real.exp (-max (s - 1) 1) ≤ Real.exp 1 * Genv s := by
  rcases le_total 2 s with h | h
  · rw [max_eq_left (by linarith), Genv_ge (by linarith), ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  · rw [max_eq_right (by linarith)]
    calc Real.exp (-1) = Real.exp 1 * Real.exp (-2) := by rw [← Real.exp_add]; norm_num
      _ ≤ Real.exp 1 * Genv s := mul_le_mul_of_nonneg_left (Genv_ge_exp2 h) (Real.exp_pos 1).le

private lemma log3_pos {y t : ℝ} (ht0 : 0 < t) (hty : t ≤ y) : Real.log 3 ≤ Real.log (3 * (y / t)) := by
  apply Real.log_le_log (by norm_num)
  have : 1 ≤ y / t := by rw [le_div_iff₀ ht0]; linarith
  linarith

private lemma one_le_log3 : (1 : ℝ) ≤ Real.log 3 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have := Real.exp_one_lt_d9; linarith

private lemma Lpow_le_one {y t α : ℝ} (hα : 0 ≤ α) (ht0 : 0 < t) (hty : t ≤ y) :
    Real.log (3 * (y / t)) ^ (-α) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (le_trans one_le_log3 (log3_pos ht0 hty)) (by linarith)

private lemma Lpow_nonneg {y t α : ℝ} (ht0 : 0 < t) (hty : t ≤ y) : 0 ≤ Real.log (3 * (y / t)) ^ (-α) :=
  Real.rpow_nonneg (le_trans (by linarith [one_le_log3]) (log3_pos ht0 hty)) _

/-- `t ↦ log(3y/t)^{-α}` is increasing on `(0, y]`. -/
private lemma Lpow_mono {y a b α : ℝ} (hα : 0 ≤ α) (ha0 : 0 < a) (hab : a ≤ b) (hby : b ≤ y) :
    Real.log (3 * (y / a)) ^ (-α) ≤ Real.log (3 * (y / b)) ^ (-α) := by
  have hb0 : 0 < b := by linarith
  have hLb := log3_pos hb0 hby
  have hlb : 0 < Real.log (3 * (y / b)) := lt_of_lt_of_le (by linarith [one_le_log3]) hLb
  have hLab : Real.log (3 * (y / b)) ≤ Real.log (3 * (y / a)) := by
    apply Real.log_le_log (by have : 0 < y / b := div_pos (by linarith) hb0; linarith)
    have : y / b ≤ y / a := div_le_div_of_nonneg_left (by linarith) ha0 hab
    linarith
  exact Real.rpow_le_rpow_of_nonpos hlb hLab (by linarith)

/-- The ratio `log(y/t)/log t` is decreasing on `[2, ∞)` (for `y ≥ 1`). -/
private lemma ratio_anti {y a b : ℝ} (hy : 1 ≤ y) (ha : 2 ≤ a) (hab : a ≤ b) :
    Real.log (y / b) / Real.log b ≤ Real.log (y / a) / Real.log a := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hla : 0 < Real.log a := Real.log_pos (by linarith)
  have hlab : Real.log a ≤ Real.log b := Real.log_le_log ha0 hab
  have hly : 0 ≤ Real.log y := Real.log_nonneg hy
  rw [Real.log_div (by linarith) hb0.ne', Real.log_div (by linarith) ha0.ne', sub_div, sub_div,
    div_self (by linarith), div_self hla.ne']
  have : Real.log y / Real.log b ≤ Real.log y / Real.log a := div_le_div_of_nonneg_left hly hla hlab
  linarith

/-- The substitution `t = e^{ℓ/u}` for a continuous `G`. -/
private lemma substG (G : ℝ → ℝ) (hG : Continuous G) (α : ℝ) {y a b : ℝ} (hy : 1 < y) (ha : 1 < a)
    (hab : a ≤ b) (hby : b ≤ y) :
    ∫ t in a..b, G (Real.log (y / t) / Real.log t) * Real.log (3 * (y / t)) ^ (-α) / (t * Real.log t) =
      ∫ u in (Real.log y / Real.log b)..(Real.log y / Real.log a),
        G (u - 1) * (Real.log 3 + Real.log y - Real.log y / u) ^ (-α) / u := by
  set ℓ := Real.log y with hℓ
  have hℓ0 : 0 < ℓ := Real.log_pos hy
  have hla : 0 < Real.log a := Real.log_pos ha
  have hlb : 0 < Real.log b := Real.log_pos (by linarith)
  set ua := ℓ / Real.log a with hua
  set ub := ℓ / Real.log b with hub
  have hub0 : 0 < ub := div_pos hℓ0 hlb
  have hua0 : 0 < ua := div_pos hℓ0 hla
  have hubua : ub ≤ ua := div_le_div_of_nonneg_left hℓ0.le hla (Real.log_le_log (by linarith) hab)
  set φ : ℝ → ℝ := fun u => Real.exp (ℓ * u⁻¹) with hφ
  set φ' : ℝ → ℝ := fun u => Real.exp (ℓ * u⁻¹) * (ℓ * -(u ^ 2)⁻¹) with hφ'
  have hpos : ∀ u ∈ uIcc ub ua, 0 < u := fun u hu => by
    rw [uIcc_of_le hubua] at hu; linarith [hu.1]
  have hderiv : ∀ u ∈ uIcc ub ua, HasDerivAt φ (φ' u) u := by
    intro u hu
    have hu0 := hpos u hu
    exact ((hasDerivAt_inv hu0.ne').const_mul ℓ).exp
  have hφ'c : ContinuousOn φ' (uIcc ub ua) := by
    intro u hu
    have hu0 := hpos u hu
    refine ContinuousAt.continuousWithinAt ?_
    exact ((continuousAt_const.mul (continuousAt_inv₀ hu0.ne')).rexp).mul
      (continuousAt_const.mul ((continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 hu0.ne')).neg)
  have hφa : φ ua = a := by
    have : ℓ * ua⁻¹ = Real.log a := by rw [hua]; field_simp
    simp only [hφ]; rw [this, Real.exp_log (by linarith)]
  have hφb : φ ub = b := by
    have : ℓ * ub⁻¹ = Real.log b := by rw [hub]; field_simp
    simp only [hφ]; rw [this, Real.exp_log (by linarith)]
  have himage : φ '' uIcc ub ua ⊆ Icc a b := by
    rintro t ⟨u, hu, rfl⟩
    rw [uIcc_of_le hubua] at hu
    have hu0 : 0 < u := by linarith [hu.1]
    constructor
    · rw [← hφa]; simp only [hφ]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (inv_anti₀ hu0 hu.2) hℓ0.le)
    · rw [← hφb]; simp only [hφ]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (inv_anti₀ hub0 hu.1) hℓ0.le)
  have hgc : ContinuousOn (fun t => G (Real.log (y / t) / Real.log t) * Real.log (3 * (y / t)) ^ (-α) /
      (t * Real.log t)) (φ '' uIcc ub ua) := by
    refine ContinuousOn.mono ?_ himage
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have hlt : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
    have hyt : 0 < y / t := div_pos (by linarith) ht0
    have hL : 0 < Real.log (3 * (y / t)) :=
      lt_of_lt_of_le (by linarith [one_le_log3]) (log3_pos ht0 (le_trans ht.2 hby))
    refine ContinuousAt.continuousWithinAt ?_
    have h1 : ContinuousAt (fun t => Real.log (y / t) / Real.log t) t :=
      ((Real.continuousAt_log hyt.ne').comp (continuousAt_const.div continuousAt_id ht0.ne')).div
        (Real.continuousAt_log ht0.ne') hlt.ne'
    have h2 : ContinuousAt (fun t => Real.log (3 * (y / t))) t :=
      (Real.continuousAt_log (by positivity)).comp
        (continuousAt_const.mul (continuousAt_const.div continuousAt_id ht0.ne'))
    exact ((hG.continuousAt.comp h1).mul (h2.rpow_const (Or.inl hL.ne'))).div
      (continuousAt_id.mul (Real.continuousAt_log ht0.ne')) (mul_pos ht0 hlt).ne'
  have hsub := intervalIntegral.integral_comp_mul_deriv' hderiv hφ'c hgc
  rw [hφa, hφb] at hsub
  rw [intervalIntegral.integral_symm, ← hsub, ← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro u hu
  have hu0 := hpos u hu
  have hφu : 0 < φ u := Real.exp_pos _
  have hlogφ : Real.log (φ u) = ℓ / u := by simp only [hφ]; rw [Real.log_exp, div_eq_mul_inv]
  have e1 : Real.log (y / φ u) = ℓ - ℓ / u := by rw [Real.log_div (by linarith) hφu.ne', hlogφ]
  have e2 : Real.log (3 * (y / φ u)) = Real.log 3 + ℓ - ℓ / u := by
    rw [Real.log_mul (by norm_num) (div_pos (by linarith) hφu).ne', e1]; ring
  have e3 : (ℓ - ℓ / u) / (ℓ / u) = u - 1 := by field_simp
  have hφ'u : φ' u = φ u * (ℓ * -(u ^ 2)⁻¹) := rfl
  simp only [Function.comp]
  rw [e1, e2, hlogφ, e3, hφ'u]
  have hφne : φ u ≠ 0 := hφu.ne'
  first | (field_simp; ring) | field_simp

/-- The pointwise comparison in the `u` variable. -/
private lemma upoint {α ℓ u c : ℝ} (hα : 0 ≤ α) (hℓ : 0 < ℓ) (hu : 1 < u) (hc : 0 ≤ c) :
    c * (Real.log 3 + ℓ - ℓ / u) ^ (-α) / u ≤
      (Real.log 3 + ℓ) ^ (-α) * (c * (u⁻¹ * (1 - u⁻¹) ^ (-α))) := by
  have hu0 : 0 < u := by linarith
  have h1u : 0 < 1 - u⁻¹ := by have : u⁻¹ < 1 := inv_lt_one_of_one_lt₀ hu; linarith
  have hL : 0 < Real.log 3 + ℓ := by linarith [one_le_log3]
  have hfac : (1 - u⁻¹) * (Real.log 3 + ℓ) ≤ Real.log 3 + ℓ - ℓ / u := by
    have : 0 ≤ Real.log 3 / u := div_nonneg (by linarith [one_le_log3]) hu0.le
    have e : (1 - u⁻¹) * (Real.log 3 + ℓ) = Real.log 3 + ℓ - ℓ / u - Real.log 3 / u := by
      field_simp; ring
    linarith
  have hpow : (Real.log 3 + ℓ - ℓ / u) ^ (-α) ≤ (1 - u⁻¹) ^ (-α) * (Real.log 3 + ℓ) ^ (-α) := by
    rw [← Real.mul_rpow h1u.le hL.le]
    exact Real.rpow_le_rpow_of_nonpos (mul_pos h1u hL) hfac (by linarith)
  calc c * (Real.log 3 + ℓ - ℓ / u) ^ (-α) / u ≤ c * ((1 - u⁻¹) ^ (-α) * (Real.log 3 + ℓ) ^ (-α)) / u :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hc) hu0.le
    _ = (Real.log 3 + ℓ) ^ (-α) * (c * (u⁻¹ * (1 - u⁻¹) ^ (-α))) := by field_simp

private lemma rpow_shift_integrable {r : ℝ} (hr : -1 < r) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => (t - 1) ^ r) volume a b := by
  have h := (intervalIntegral.intervalIntegrable_rpow' (a := a - 1) (b := b - 1) hr).comp_sub_right 1
  simpa using h

/-- The `G_α` integrand is integrable on `[a, b] ⊂ [1, ∞)` for `0 < α < 1`. -/
private lemma ga_integrable {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    IntervalIntegrable (fun t => t⁻¹ * (1 - t⁻¹) ^ (-α) * Genv (t - 1)) volume a b := by
  refine (rpow_shift_integrable (r := -α) (by linarith) a b).mono_fun ?_ ?_
  · refine Measurable.aestronglyMeasurable ?_
    exact (measurable_inv.mul ((measurable_const.sub measurable_inv).pow_const _)).mul
      (Genv_meas.comp (measurable_id.sub_const 1))
  · refine (ae_restrict_iff' measurableSet_uIoc).mpr (Filter.Eventually.of_forall fun t ht => ?_)
    have ht1 : 1 ≤ t := by
      have := ht.1
      rcases le_total a b with h | h
      · rw [min_eq_left h] at this; linarith
      · rw [min_eq_right h] at this; linarith
    have ht0 : 0 < t := by linarith
    have h1t : 0 ≤ 1 - t⁻¹ := by have : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht1; linarith
    have hk0 : 0 ≤ t⁻¹ * (1 - t⁻¹) ^ (-α) := mul_nonneg (inv_nonneg.mpr ht0.le) (Real.rpow_nonneg h1t _)
    have hG0 := Genv_nonneg (t - 1)
    have hG1 : Genv (t - 1) ≤ 1 := le_trans (Genv_le_exp1 _) (Real.exp_le_one_iff.mpr (by norm_num))
    have hr : 0 ≤ (t - 1) ^ (-α) := Real.rpow_nonneg (by linarith) _
    have hk : t⁻¹ * (1 - t⁻¹) ^ (-α) ≤ (t - 1) ^ (-α) := by
      rcases eq_or_lt_of_le ht1 with h | h
      · subst h
        simp [Real.zero_rpow (neg_ne_zero.mpr hα0.ne')]
      · have h1 : 0 < t - 1 := by linarith
        have hfrac : 1 - t⁻¹ = (t - 1) / t := by field_simp
        rw [hfrac, Real.div_rpow h1.le ht0.le, Real.rpow_neg ht0.le α, div_inv_eq_mul]
        have hta : t ^ α ≤ t := by
          calc t ^ α ≤ t ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h.le hα1.le
            _ = t := Real.rpow_one t
        have hq : t ^ α * t⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one ht0]; exact hta
        calc t⁻¹ * ((t - 1) ^ (-α) * t ^ α) = (t - 1) ^ (-α) * (t ^ α * t⁻¹) := by ring
          _ ≤ (t - 1) ^ (-α) * 1 := mul_le_mul_of_nonneg_left hq hr
          _ = (t - 1) ^ (-α) := mul_one _
    simp only [Real.norm_eq_abs]
    rw [abs_of_nonneg (mul_nonneg hk0 hG0), abs_of_nonneg hr]
    calc t⁻¹ * (1 - t⁻¹) ^ (-α) * Genv (t - 1) ≤ t⁻¹ * (1 - t⁻¹) ^ (-α) * 1 :=
          mul_le_mul_of_nonneg_left hG1 hk0
      _ ≤ (t - 1) ^ (-α) := by rw [mul_one]; exact hk

private lemma ga_nonneg_pt {α t : ℝ} (ht : 1 ≤ t) : 0 ≤ t⁻¹ * (1 - t⁻¹) ^ (-α) * Genv (t - 1) := by
  have ht0 : 0 < t := by linarith
  have h1t : 0 ≤ 1 - t⁻¹ := by have : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht; linarith
  exact mul_nonneg (mul_nonneg (inv_nonneg.mpr ht0.le) (Real.rpow_nonneg h1t _)) (Genv_nonneg _)

private lemma GalphaTo_add {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {a b c : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hc : 1 ≤ c) : GalphaTo α a b + GalphaTo α b c = GalphaTo α a c := by
  unfold GalphaTo
  rw [← mul_add, intervalIntegral.integral_add_adjacent_intervals (ga_integrable hα0 hα1 ha hb)
    (ga_integrable hα0 hα1 hb hc)]

private lemma GalphaTo_nonneg {α a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) : 0 ≤ GalphaTo α a b := by
  unfold GalphaTo
  exact mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg hab
    (fun t ht => ga_nonneg_pt (le_trans ha ht.1)))

private lemma GalphaTo_mono_right {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {a b c : ℝ} (ha : 1 ≤ a)
    (hab : a ≤ b) (hbc : b ≤ c) : GalphaTo α a b ≤ GalphaTo α a c := by
  rw [← GalphaTo_add hα0 hα1 ha (le_trans ha hab) (le_trans ha (le_trans hab hbc))]
  linarith [GalphaTo_nonneg (α := α) (le_trans ha hab) hbc]

private lemma GalphaTo_le {α u R : ℝ} (hα1 : 1 / 2 ≤ α) (hα : α ≤ 3 / 5) (hu : 1 ≤ u) (huR : u ≤ R) :
    GalphaTo α u R ≤ 9 / 10 * Real.exp (-u) := by
  have h := P246hTree.p246h_galpha_bound α u R hα1 hα hu huR
  have he : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add]; simp
  calc GalphaTo α u R = Real.exp (-u) * (Real.exp u * GalphaTo α u R) := by
        rw [← mul_assoc, he, one_mul]
    _ ≤ Real.exp (-u) * (9 / 10) := mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ = 9 / 10 * Real.exp (-u) := mul_comm _ _

private lemma exp_le_Genv {s u : ℝ} (hsu : s ≤ u) (h2 : 2 ≤ u) : Real.exp (-u) ≤ Genv s := by
  unfold Genv
  split_ifs
  · exact Real.exp_le_exp.mpr (by linarith)
  · exact Real.exp_le_exp.mpr (by linarith)

/-- The comparison function `E(t) = G(s_t) · log(3y/t)^{-α}`, `s_t = log(y/t)/log t`. -/
private noncomputable def Ef (G : ℝ → ℝ) (α y t : ℝ) : ℝ :=
  G (Real.log (y / t) / Real.log t) * Real.log (3 * (y / t)) ^ (-α)

private lemma Ef_nonneg {G : ℝ → ℝ} (hG0 : ∀ x, 0 ≤ G x) {α y t : ℝ} (ht0 : 0 < t) (hty : t ≤ y) :
    0 ≤ Ef G α y t := mul_nonneg (hG0 _) (Lpow_nonneg ht0 hty)

private lemma sp_eq {y p : ℝ} (hp : 1 < p) (hy : 0 < y) :
    Real.log (y / p) / Real.log p = Real.log y / Real.log p - 1 := by
  have hlp : 0 < Real.log p := Real.log_pos hp
  rw [Real.log_div hy.ne' (by linarith), sub_div, div_self hlp.ne']

private lemma sp_ge {y p : ℝ} (hp : 1 < p) (hpy : p ^ 2 ≤ y) : 1 ≤ Real.log (y / p) / Real.log p := by
  have hlp : 0 < Real.log p := Real.log_pos hp
  have hy : 0 < y := lt_of_lt_of_le (by positivity) hpy
  rw [sp_eq hp hy, le_sub_iff_add_le, le_div_iff₀ hlp]
  have := Real.log_le_log (by positivity) hpy
  rw [Real.log_pow] at this
  push_cast at this
  linarith

private lemma sp_lt {y p : ℝ} (hp : 1 < p) (hy : 0 < y) (hpy : y < p ^ 2) :
    Real.log (y / p) / Real.log p < 1 := by
  have hlp : 0 < Real.log p := Real.log_pos hp
  rw [sp_eq hp hy, sub_lt_iff_lt_add, div_lt_iff₀ hlp]
  have := Real.log_lt_log hy hpy
  rw [Real.log_pow] at this
  push_cast at this
  linarith

private lemma sp_one {y p : ℝ} (hp : 1 < p) (hpy : p ^ 2 = y) : Real.log (y / p) / Real.log p = 1 := by
  have hlp : 0 < Real.log p := Real.log_pos hp
  have hy : 0 < y := by rw [← hpy]; positivity
  rw [sp_eq hp hy, ← hpy, Real.log_pow]
  push_cast
  rw [mul_div_assoc, div_self hlp.ne']
  norm_num

private lemma Ef_Genv_exp {α y t : ℝ} (h : 1 ≤ Real.log (y / t) / Real.log t) :
    Ef Genv α y t = Ef (fun x => Real.exp (-x)) α y t := by
  unfold Ef; rw [Genv_ge h]

private lemma Ef_Genv_const {α y t : ℝ} (h : Real.log (y / t) / Real.log t < 1) :
    Ef Genv α y t = Ef (fun _ => Real.exp (-2)) α y t := by
  unfold Ef; rw [Genv_lt h]

/-- One application of Lemma 8 with the comparison function `E = G(s_t)·log(3y/t)^{-α}`, `G`
antitone, followed by the substitution `t = y^{1/u}`. -/
private lemma piece (Q : Finset ℕ) (ν : ℕ → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hν : ∀ p ∈ Q, 0 ≤ ν p ∧ ν p < 1) (hB : HalfDimBound Q ν K)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (G : ℝ → ℝ) (hGc : Continuous G) (hGa : Antitone G)
    (hG0 : ∀ x, 0 ≤ G x) {y a b : ℝ} (hy : 1 < y) (ha : 2 ≤ a) (hab : a ≤ b) (hby : b ≤ y)
    (hGG : ∀ u, Real.log y / Real.log b ≤ u → u ≤ Real.log y / Real.log a →
      G (u - 1) ≤ Genv (u - 1)) :
    ∑ p ∈ Q.filter (fun p : ℕ => a ≤ (p : ℝ) ∧ (p : ℝ) < b), ν p * Ef G α y p ≤
      GalphaTo α (Real.log y / Real.log b) (Real.log y / Real.log a) * Real.log (3 * y) ^ (-α) +
        K * G (Real.log y / Real.log b - 1) / Real.log a := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hla : 0 < Real.log a := Real.log_pos (by linarith)
  have hlb : 0 < Real.log b := Real.log_pos (by linarith)
  have hℓ : 0 < Real.log y := Real.log_pos hy
  have hB0 : ∀ t ∈ Icc a b, 0 ≤ Ef G α y t := fun t ht =>
    Ef_nonneg hG0 (by linarith [ht.1]) (le_trans ht.2 hby)
  have hmono : MonotoneOn (Ef G α y) (Icc a b) := by
    intro t₁ ht₁ t₂ ht₂ h12
    have ht₁0 : 0 < t₁ := by linarith [ht₁.1]
    have hG12 : G (Real.log (y / t₁) / Real.log t₁) ≤ G (Real.log (y / t₂) / Real.log t₂) :=
      hGa (ratio_anti hy.le (le_trans ha ht₁.1) h12)
    have hL12 := Lpow_mono (y := y) hα0.le ht₁0 h12 (le_trans ht₂.2 hby)
    unfold Ef
    exact mul_le_mul hG12 hL12 (Lpow_nonneg ht₁0 (le_trans h12 (le_trans ht₂.2 hby))) (hG0 _)
  have hL8 := P246hTree.p246h_partial_summation Q ν K hK hν hB a b ha hab (Ef G α y)
    hB0 (Or.inr hmono)
  refine le_trans hL8 ?_
  have hmax : max (Ef G α y a) (Ef G α y b) = Ef G α y b :=
    max_eq_right (hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab)
  have hsb : Real.log (y / b) / Real.log b = Real.log y / Real.log b - 1 := sp_eq (by linarith) (by linarith)
  have hEb : Ef G α y b ≤ G (Real.log y / Real.log b - 1) := by
    unfold Ef
    rw [hsb]
    calc G (Real.log y / Real.log b - 1) * Real.log (3 * (y / b)) ^ (-α)
        ≤ G (Real.log y / Real.log b - 1) * 1 :=
          mul_le_mul_of_nonneg_left (Lpow_le_one hα0.le hb0 hby) (hG0 _)
      _ = G (Real.log y / Real.log b - 1) := mul_one _
  have herr : K * max (Ef G α y a) (Ef G α y b) / Real.log a ≤
      K * G (Real.log y / Real.log b - 1) / Real.log a := by
    rw [hmax]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hEb hK) hla.le
  have hub1 : 1 ≤ Real.log y / Real.log b := by
    rw [le_div_iff₀ hlb, one_mul]; exact Real.log_le_log hb0 hby
  have hubua : Real.log y / Real.log b ≤ Real.log y / Real.log a :=
    div_le_div_of_nonneg_left hℓ.le hla (Real.log_le_log ha0 hab)
  have hua1 : 1 ≤ Real.log y / Real.log a := le_trans hub1 hubua
  have hmain : (1 / 2) * (∫ t in a..b, Ef G α y t / (t * Real.log t)) ≤
      GalphaTo α (Real.log y / Real.log b) (Real.log y / Real.log a) * Real.log (3 * y) ^ (-α) := by
    have hsub := substG G hGc α hy (by linarith) hab hby
    unfold Ef
    rw [hsub]
    have hL3 : Real.log (3 * y) = Real.log 3 + Real.log y := Real.log_mul (by norm_num) (by linarith)
    have hcont : ContinuousOn
        (fun u => G (u - 1) * (Real.log 3 + Real.log y - Real.log y / u) ^ (-α) / u)
        (uIcc (Real.log y / Real.log b) (Real.log y / Real.log a)) := by
      intro u hu
      rw [uIcc_of_le hubua] at hu
      have hu1 : 1 ≤ u := le_trans hub1 hu.1
      have hu0 : 0 < u := by linarith
      have hpos : 0 < Real.log 3 + Real.log y - Real.log y / u := by
        have : Real.log y / u ≤ Real.log y := div_le_self hℓ.le hu1
        linarith [one_le_log3]
      refine ContinuousAt.continuousWithinAt ?_
      exact ((hGc.continuousAt.comp (continuousAt_id.sub continuousAt_const)).mul
        ((continuousAt_const.sub (continuousAt_const.div continuousAt_id hu0.ne')).rpow_const
          (Or.inl hpos.ne'))).div continuousAt_id hu0.ne'
    have hle : ∫ u in (Real.log y / Real.log b)..(Real.log y / Real.log a),
          G (u - 1) * (Real.log 3 + Real.log y - Real.log y / u) ^ (-α) / u ≤
        ∫ u in (Real.log y / Real.log b)..(Real.log y / Real.log a),
          Real.log (3 * y) ^ (-α) * (u⁻¹ * (1 - u⁻¹) ^ (-α) * Genv (u - 1)) := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo hubua hcont.intervalIntegrable
        ((ga_integrable hα0 hα1 hub1 hua1).const_mul _)
      intro u hu
      have hu1 : 1 < u := lt_of_le_of_lt hub1 hu.1
      have hu0 : 0 < u := by linarith
      have hk : 0 ≤ u⁻¹ * (1 - u⁻¹) ^ (-α) := mul_nonneg (inv_nonneg.mpr hu0.le)
        (Real.rpow_nonneg (by have : u⁻¹ < 1 := inv_lt_one_of_one_lt₀ hu1; linarith) _)
      have hGu := hGG u hu.1.le hu.2.le
      have hp := upoint hα0.le hℓ hu1 (hG0 (u - 1))
      have hL0 : 0 ≤ (Real.log 3 + Real.log y) ^ (-α) :=
        Real.rpow_nonneg (by linarith [one_le_log3]) _
      calc G (u - 1) * (Real.log 3 + Real.log y - Real.log y / u) ^ (-α) / u
          ≤ (Real.log 3 + Real.log y) ^ (-α) * (G (u - 1) * (u⁻¹ * (1 - u⁻¹) ^ (-α))) := hp
        _ ≤ (Real.log 3 + Real.log y) ^ (-α) * (Genv (u - 1) * (u⁻¹ * (1 - u⁻¹) ^ (-α))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hGu hk) hL0
        _ = Real.log (3 * y) ^ (-α) * (u⁻¹ * (1 - u⁻¹) ^ (-α) * Genv (u - 1)) := by
            rw [hL3]; ring
    rw [intervalIntegral.integral_const_mul] at hle
    unfold GalphaTo
    calc _ ≤ (1 / 2) * (Real.log (3 * y) ^ (-α) *
          ∫ u in (Real.log y / Real.log b)..(Real.log y / Real.log a),
            u⁻¹ * (1 - u⁻¹) ^ (-α) * Genv (u - 1)) := mul_le_mul_of_nonneg_left hle (by norm_num)
      _ = _ := by ring
  linarith [hmain, herr]


private lemma exp_neg_one_le_half : Real.exp (-1) ≤ 1 / 2 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have h1 : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos (-1)]

private lemma numB {K E j : ℝ} (hK : 1 ≤ K) (hE0 : 0 < E) (hEh : E ≤ 1 / 2) :
    K * E * (j + 3) + E * (1 / 4 + 2 * K) + K * (E * E) * 2 ≤ K * (j + 7) * E := by
  have ha := mul_le_mul_of_nonneg_left hEh (mul_nonneg (by linarith : (0:ℝ) ≤ K) hE0.le)
  have hb := mul_le_mul_of_nonneg_right hK hE0.le
  nlinarith [ha, hb]

end P246hEnvStep

open P246hEnvStep P246hTree.HalfSieve MeasureTheory Set

private theorem P246hTree.p246h_env_step (Q : Finset ℕ) (ν : ℕ → ℝ) (K : ℝ) (hK : 1 ≤ K)
    (hQ2 : ∀ p ∈ Q, 2 ≤ p) (hν : ∀ p ∈ Q, 0 ≤ ν p ∧ ν p < 1)
    (hB : P246hTree.HalfSieve.HalfDimBound Q ν K)
    (α : ℝ) (hα1 : 1 / 2 ≤ α) (hα : α ≤ 3 / 5) (j : ℕ) (y z : ℝ)
    (hz : 2 ≤ z) (hy : 1 ≤ y) (hs : (if Odd (j + 1) then (1 : ℝ) else 0) ≤ Real.log y / Real.log z) :
    ∑ p ∈ Q.filter (fun p : ℕ => (p : ℝ) < z ∧ (Odd j → (p : ℝ) ^ 2 < y)),
        ν p * (if y < (p : ℝ) ^ (j + 3) then
          Genv (Real.log (y / p) / Real.log p) * Real.log (3 * (y / p)) ^ (-α) else 0) ≤
      (9 / 10) * Genv (Real.log y / Real.log z) * Real.log (3 * y) ^ (-α) +
        K * ((j : ℝ) + 7) * Real.exp 1 * Genv (Real.log y / Real.log z) / Real.log y := by
  have hα0 : 0 < α := by linarith
  have hα1' : α < 1 := by linarith
  have hK0 : 0 ≤ K := by linarith
  set ℓ := Real.log y with hℓ
  have hlz : 0 < Real.log z := Real.log_pos (by linarith)
  have hℓ0 : 0 ≤ ℓ := Real.log_nonneg hy
  set s := ℓ / Real.log z with hsdef
  have hj3 : (0 : ℝ) < (j : ℝ) + 3 := by positivity
  have hGs0 := Genv_nonneg s
  have hL0 : 0 ≤ Real.log (3 * y) ^ (-α) := Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
  have hRHS : 0 ≤ (9 / 10) * Genv s * Real.log (3 * y) ^ (-α) +
      K * ((j : ℝ) + 7) * Real.exp 1 * Genv s / ℓ := by
    have : (0 : ℝ) ≤ (j : ℝ) + 7 := by positivity
    exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hGs0) hL0)
      (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hK0 this) (Real.exp_pos 1).le) hGs0) hℓ0)
  -- the summand as `E`
  have hsum_eq : ∑ p ∈ Q.filter (fun p : ℕ => (p : ℝ) < z ∧ (Odd j → (p : ℝ) ^ 2 < y)),
      ν p * (if y < (p : ℝ) ^ (j + 3) then
        Genv (Real.log (y / p) / Real.log p) * Real.log (3 * (y / p)) ^ (-α) else 0) =
      ∑ p ∈ (Q.filter (fun p : ℕ => (p : ℝ) < z ∧ (Odd j → (p : ℝ) ^ 2 < y))).filter
        (fun p : ℕ => y < (p : ℝ) ^ (j + 3)), ν p * Ef Genv α y p := by
    symm
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    split_ifs <;> simp [Ef]
  rw [hsum_eq]
  rcases eq_or_lt_of_le hℓ0 with hℓz | hℓpos
  · -- `y = 1`: the sum is empty
    have hy1 : y = 1 := by
      have h := Real.log_eq_zero.mp hℓz.symm
      rcases h with h | h | h
      · linarith
      · exact h
      · linarith
    rw [Finset.sum_eq_zero]
    · exact hRHS
    intro p hp
    have hp' := Finset.mem_filter.mp (Finset.mem_of_mem_filter p hp)
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hQ2 p hp'.1
    by_cases hj : Odd j
    · have := hp'.2.2 hj
      rw [hy1] at this
      have h4 : (2 : ℝ) ^ 2 ≤ (p : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hp2 2
      linarith
    · have hje : Odd (j + 1) := (Nat.not_odd_iff_even.mp hj).add_one
      rw [if_pos hje, hsdef, ← hℓz, zero_div] at hs
      norm_num at hs
  have hy1 : 1 < y := by
    by_contra h
    push_neg at h
    have : y = 1 := le_antisymm h hy
    rw [hℓ, this, Real.log_one] at hℓpos
    exact lt_irrefl _ hℓpos
  have hsy : 1 ≤ Real.sqrt y := Real.one_le_sqrt.mpr hy
  have hsqy : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt (by linarith)
  have hsqy0 : 0 < Real.sqrt y := by linarith
  have hsqy_le : Real.sqrt y ≤ y :=
    calc Real.sqrt y = Real.sqrt y * 1 := (mul_one _).symm
      _ ≤ Real.sqrt y * Real.sqrt y := mul_le_mul_of_nonneg_left hsy hsqy0.le
      _ = y := hsqy
  have hlsq : Real.log (Real.sqrt y) = ℓ / 2 := Real.log_sqrt (by linarith)
  -- the cut `z*`
  set zs : ℝ := if Odd j then min z (Real.sqrt y) else z with hzs
  have hzs_le_z : zs ≤ z := by rw [hzs]; split_ifs <;> simp
  have hz_le_y : Odd (j + 1) → z ≤ y := by
    intro hje
    rw [if_pos hje] at hs
    have : Real.log z ≤ ℓ := by rw [hsdef, le_div_iff₀ hlz, one_mul] at hs; exact hs
    exact (Real.log_le_log_iff (by linarith) (by linarith)).mp this
  have hzs_le_y : zs ≤ y := by
    rw [hzs]
    split_ifs with hj
    · exact le_trans (min_le_right _ _) hsqy_le
    · exact hz_le_y (Nat.not_odd_iff_even.mp hj).add_one
  -- `w' = max(y^{1/(j+3)}, 2)`
  set w : ℝ := Real.exp (ℓ / ((j : ℝ) + 3)) with hw
  set w' : ℝ := max w 2 with hw'
  have hw'2 : 2 ≤ w' := le_max_right _ _
  have hlogw' : ℓ / ((j : ℝ) + 3) ≤ Real.log w' := by
    rw [hw']
    calc ℓ / ((j : ℝ) + 3) = Real.log w := by rw [hw, Real.log_exp]
      _ ≤ Real.log (max w 2) := Real.log_le_log (Real.exp_pos _) (le_max_left _ _)
  have hlw'pos : 0 < Real.log w' := Real.log_pos (by linarith)
  have hUs3 : ℓ / Real.log w' ≤ (j : ℝ) + 3 := by
    rw [div_le_iff₀ hlw'pos]; rw [div_le_iff₀ hj3] at hlogw'; linarith
  have hinvw' : 1 / Real.log w' ≤ ((j : ℝ) + 3) / ℓ := by
    rw [div_le_div_iff₀ hlw'pos hℓpos, one_mul]; rw [div_le_iff₀ hj3] at hlogw'; linarith
  -- the summation range
  have hsubset : (Q.filter (fun p : ℕ => (p : ℝ) < z ∧ (Odd j → (p : ℝ) ^ 2 < y))).filter
      (fun p : ℕ => y < (p : ℝ) ^ (j + 3)) ⊆ Q.filter (fun p : ℕ => w' ≤ (p : ℝ) ∧ (p : ℝ) < zs) := by
    intro p hp
    have hp1 := Finset.mem_filter.mp hp
    have hp2 := Finset.mem_filter.mp hp1.1
    have hpQ := hp2.1
    have hp2' : (2 : ℝ) ≤ p := by exact_mod_cast hQ2 p hpQ
    refine Finset.mem_filter.mpr ⟨hpQ, ?_, ?_⟩
    · refine max_le ?_ hp2'
      have hpp : 0 < (p : ℝ) := by linarith
      have h1 : ℓ < ((j : ℝ) + 3) * Real.log p := by
        have := Real.log_lt_log (by linarith) hp1.2
        rw [Real.log_pow] at this
        push_cast at this
        linarith
      rw [hw]
      calc Real.exp (ℓ / ((j : ℝ) + 3)) ≤ Real.exp (Real.log p) :=
            Real.exp_le_exp.mpr ((div_le_iff₀ hj3).mpr (by linarith))
        _ = p := Real.exp_log hpp
    · rw [hzs]
      split_ifs with hj
      · refine lt_min hp2.2.1 ?_
        have := hp2.2.2 hj
        rw [Real.lt_sqrt (by linarith)]
        exact this
      · exact hp2.2.1
  have hnn : ∀ p ∈ Q.filter (fun p : ℕ => w' ≤ (p : ℝ) ∧ (p : ℝ) < zs), 0 ≤ ν p * Ef Genv α y p := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    exact mul_nonneg (hν p hp'.1).1 (Ef_nonneg Genv_nonneg (by linarith [hp'.2.1]) (by linarith [hp'.2.2]))
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun p hp _ => hnn p hp)) ?_
  rcases le_or_gt zs w' with hzw | hzw
  · -- empty range
    rw [Finset.sum_eq_zero]
    · exact hRHS
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    linarith [hp'.2.1, hp'.2.2]
  have hzs2 : 2 < zs := lt_of_le_of_lt hw'2 hzw
  have hlzs : 0 < Real.log zs := Real.log_pos (by linarith)
  have hexp_anti : Antitone (fun x : ℝ => Real.exp (-x)) := fun a b h => Real.exp_le_exp.mpr (by linarith)
  have hexp_c : Continuous (fun x : ℝ => Real.exp (-x)) := by fun_prop
  rcases le_or_gt zs (Real.sqrt y) with hA | hBc
  · ------------------------------------------------------------------ Case A: `z* ≤ √y`
    have hus2 : 2 ≤ ℓ / Real.log zs := by
      rw [le_div_iff₀ hlzs]
      have := Real.log_le_log (by linarith) hA
      rw [hlsq] at this; linarith
    have hsus : s ≤ ℓ / Real.log zs :=
      div_le_div_of_nonneg_left hℓ0 hlzs (Real.log_le_log (by linarith) hzs_le_z)
    have husUs : ℓ / Real.log zs ≤ ℓ / Real.log w' :=
      div_le_div_of_nonneg_left hℓ0 hlw'pos (Real.log_le_log (by linarith) hzw.le)
    have heq : ∑ p ∈ Q.filter (fun p : ℕ => w' ≤ (p : ℝ) ∧ (p : ℝ) < zs), ν p * Ef Genv α y p =
        ∑ p ∈ Q.filter (fun p : ℕ => w' ≤ (p : ℝ) ∧ (p : ℝ) < zs),
          ν p * Ef (fun x => Real.exp (-x)) α y p := by
      apply Finset.sum_congr rfl
      intro p hp
      have hp' := (Finset.mem_filter.mp hp).2
      have hp1 : (1 : ℝ) < p := by linarith [hp'.1]
      have hpy : (p : ℝ) ^ 2 ≤ y := by
        have h1 : (p : ℝ) ≤ Real.sqrt y := by linarith [hp'.2]
        calc (p : ℝ) ^ 2 ≤ Real.sqrt y ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
          _ = y := Real.sq_sqrt (by linarith)
      rw [Ef_Genv_exp (sp_ge hp1 hpy)]
    rw [heq]
    have hP := piece Q ν K hK0 hν hB hα0 hα1' (fun x => Real.exp (-x)) hexp_c hexp_anti
      (fun x => (Real.exp_pos _).le) hy1 hw'2 hzw.le hzs_le_y
      (fun u hu _ => by
        rw [← hℓ] at hu
        exact le_of_eq (Genv_ge (by linarith)).symm)
    beta_reduce at hP
    rw [← hℓ] at hP
    refine le_trans hP ?_
    have hG1 : GalphaTo α (ℓ / Real.log zs) (ℓ / Real.log w') ≤ 9 / 10 * Genv s :=
      calc GalphaTo α (ℓ / Real.log zs) (ℓ / Real.log w')
          ≤ GalphaTo α (ℓ / Real.log zs) ((j : ℝ) + 3) :=
            GalphaTo_mono_right hα0 hα1' (by linarith) husUs hUs3
        _ ≤ 9 / 10 * Real.exp (-(ℓ / Real.log zs)) :=
            GalphaTo_le hα1 hα (by linarith) (le_trans husUs hUs3)
        _ ≤ 9 / 10 * Genv s := mul_le_mul_of_nonneg_left (exp_le_Genv hsus hus2) (by norm_num)
    have hE1 : Real.exp (-(ℓ / Real.log zs - 1)) ≤ Real.exp 1 * Genv s := by
      refine le_trans (Real.exp_le_exp.mpr ?_) exp_max_le
      have : max (s - 1) 1 ≤ ℓ / Real.log zs - 1 := max_le (by linarith) (by linarith)
      linarith
    have herr : K * Real.exp (-(ℓ / Real.log zs - 1)) / Real.log w' ≤
        K * ((j : ℝ) + 7) * Real.exp 1 * Genv s / ℓ := by
      have hE0 : 0 ≤ Real.exp 1 * Genv s := mul_nonneg (Real.exp_pos 1).le hGs0
      calc K * Real.exp (-(ℓ / Real.log zs - 1)) / Real.log w'
          = K * Real.exp (-(ℓ / Real.log zs - 1)) * (1 / Real.log w') := by ring
        _ ≤ K * (Real.exp 1 * Genv s) * (((j : ℝ) + 3) / ℓ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hE1 hK0) hinvw'
              (div_nonneg zero_le_one hlw'pos.le) (mul_nonneg hK0 hE0)
        _ ≤ K * (Real.exp 1 * Genv s) * (((j : ℝ) + 7) / ℓ) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) hℓ0)
              (mul_nonneg hK0 hE0)
        _ = K * ((j : ℝ) + 7) * Real.exp 1 * Genv s / ℓ := by ring
    have := mul_le_mul_of_nonneg_right hG1 hL0
    linarith
  · ------------------------------------------------------------------ Case B: `√y < z*`
    have hjo : ¬ Odd j := by
      intro hj
      have : zs ≤ Real.sqrt y := by rw [hzs, if_pos hj]; exact min_le_right _ _
      linarith
    have hje : Even j := Nat.not_odd_iff_even.mp hjo
    have hzs_eq : zs = z := by rw [hzs, if_neg hjo]
    have hs1 : 1 ≤ s := by have := hs; rw [if_pos hje.add_one] at this; exact this
    have hzy : z ≤ y := hz_le_y hje.add_one
    have hsqz : Real.sqrt y < z := by rw [← hzs_eq]; exact hBc
    have hs2 : s ≤ 2 := by
      rw [hsdef, div_le_iff₀ hlz]
      have := Real.log_le_log hsqy0 hsqz.le
      rw [hlsq] at this; linarith
    have hGs : Genv s = Real.exp (-s) := Genv_ge hs1
    have h2eq : ℓ / (ℓ / 2) = 2 := by
      rw [eq_comm, eq_div_iff (by linarith : (0 : ℝ) < ℓ / 2).ne']; ring
    -- the primes below `√y`
    have h1 : ∑ p ∈ (Q.filter (fun p : ℕ => w' ≤ (p : ℝ) ∧ (p : ℝ) < zs)).filter
          (fun p : ℕ => (p : ℝ) ^ 2 < y), ν p * Ef Genv α y p ≤
        GalphaTo α 2 ((j : ℝ) + 3) * Real.log (3 * y) ^ (-α) +
          K * Real.exp (-1) * ((j : ℝ) + 3) / ℓ := by
      have hb0 : 0 ≤ GalphaTo α 2 ((j : ℝ) + 3) * Real.log (3 * y) ^ (-α) +
          K * Real.exp (-1) * ((j : ℝ) + 3) / ℓ :=
        add_nonneg (mul_nonneg (GalphaTo_nonneg (by norm_num) (by linarith)) hL0)
          (div_nonneg (mul_nonneg (mul_nonneg hK0 (Real.exp_pos _).le) hj3.le) hℓ0)
      by_cases hwy : w' < Real.sqrt y
      · have heq : ∑ p ∈ (Q.filter (fun p : ℕ => w' ≤ (p : ℝ) ∧ (p : ℝ) < zs)).filter
              (fun p : ℕ => (p : ℝ) ^ 2 < y), ν p * Ef Genv α y p =
            ∑ p ∈ (Q.filter (fun p : ℕ => w' ≤ (p : ℝ) ∧ (p : ℝ) < zs)).filter
              (fun p : ℕ => (p : ℝ) ^ 2 < y), ν p * Ef (fun x => Real.exp (-x)) α y p := by
          apply Finset.sum_congr rfl
          intro p hp
          have hp' := Finset.mem_filter.mp hp
          have hp1 : (1 : ℝ) < p := by linarith [(Finset.mem_filter.mp hp'.1).2.1]
          rw [Ef_Genv_exp (sp_ge hp1 hp'.2.le)]
        rw [heq]
        have hsub : (Q.filter (fun p : ℕ => w' ≤ (p : ℝ) ∧ (p : ℝ) < zs)).filter
              (fun p : ℕ => (p : ℝ) ^ 2 < y) ⊆
            Q.filter (fun p : ℕ => w' ≤ (p : ℝ) ∧ (p : ℝ) < Real.sqrt y) := by
          intro p hp
          have hp' := Finset.mem_filter.mp hp
          have hp'' := Finset.mem_filter.mp hp'.1
          exact Finset.mem_filter.mpr ⟨hp''.1, hp''.2.1, (Real.lt_sqrt (by positivity)).mpr hp'.2⟩
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ => ?_)) ?_
        · have hp' := (Finset.mem_filter.mp hp).2
          exact mul_nonneg (hν p (Finset.mem_filter.mp hp).1).1
            (Ef_nonneg (fun x => (Real.exp_pos _).le) (by linarith [hp'.1]) (by linarith [hp'.2]))
        have hP := piece Q ν K hK0 hν hB hα0 hα1' (fun x => Real.exp (-x)) hexp_c hexp_anti
          (fun x => (Real.exp_pos _).le) hy1 hw'2 hwy.le hsqy_le
          (fun u hu _ => by
            rw [← hℓ, hlsq, h2eq] at hu
            exact le_of_eq (Genv_ge (by linarith)).symm)
        beta_reduce at hP
        rw [← hℓ, hlsq, h2eq] at hP
        refine le_trans hP ?_
        have hUs2 : 2 ≤ ℓ / Real.log w' := by
          rw [le_div_iff₀ hlw'pos]
          have := Real.log_lt_log (by linarith) hwy
          rw [hlsq] at this; linarith
        have hGa := GalphaTo_mono_right hα0 hα1' (by norm_num : (1 : ℝ) ≤ 2) hUs2 hUs3
        have herr : K * Real.exp (-(2 - 1 : ℝ)) / Real.log w' ≤
            K * Real.exp (-1) * ((j : ℝ) + 3) / ℓ := by
          rw [show (-(2 - 1 : ℝ)) = -1 by norm_num]
          have hKe : 0 ≤ K * Real.exp (-1) := mul_nonneg hK0 (Real.exp_pos _).le
          calc K * Real.exp (-1) / Real.log w' = K * Real.exp (-1) * (1 / Real.log w') := by ring
            _ ≤ K * Real.exp (-1) * (((j : ℝ) + 3) / ℓ) := mul_le_mul_of_nonneg_left hinvw' hKe
            _ = K * Real.exp (-1) * ((j : ℝ) + 3) / ℓ := by ring
        have := mul_le_mul_of_nonneg_right hGa hL0
        linarith
      · rw [Finset.sum_eq_zero]
        · exact hb0
        intro p hp
        exfalso
        have hp' := Finset.mem_filter.mp hp
        have hp'' := (Finset.mem_filter.mp hp'.1).2
        have hle : Real.sqrt y ≤ p := le_trans (not_lt.mp hwy) hp''.1
        have h2 : y ≤ (p : ℝ) ^ 2 := by
          calc y = Real.sqrt y ^ 2 := (Real.sq_sqrt (by linarith)).symm
            _ ≤ (p : ℝ) ^ 2 := pow_le_pow_left₀ hsqy0.le hle 2
        linarith [hp'.2]
    -- a prime equal to `√y`
    have h0 : ∑ p ∈ ((Q.filter (fun p : ℕ => w' ≤ (p : ℝ) ∧ (p : ℝ) < zs)).filter
          (fun p : ℕ => ¬ (p : ℝ) ^ 2 < y)).filter (fun p : ℕ => (p : ℝ) ^ 2 = y),
          ν p * Ef Genv α y p ≤ Real.exp (-1) * (1 / 4 + 2 * K) / ℓ := by
      have hb0 : 0 ≤ Real.exp (-1) * (1 / 4 + 2 * K) / ℓ :=
        div_nonneg (mul_nonneg (Real.exp_pos _).le (by linarith)) hℓ0
      by_cases h2y : 2 ≤ Real.sqrt y
      · have hterm : ∀ p ∈ ((Q.filter (fun p : ℕ => w' ≤ (p : ℝ) ∧ (p : ℝ) < zs)).filter
              (fun p : ℕ => ¬ (p : ℝ) ^ 2 < y)).filter (fun p : ℕ => (p : ℝ) ^ 2 = y),
            ν p * Ef Genv α y p ≤ Real.exp (-1) * ν p := by
          intro p hp
          have hp' := Finset.mem_filter.mp hp
          have hpQ := Finset.mem_filter.mp (Finset.mem_filter.mp hp'.1).1
          have hp2 : (2 : ℝ) ≤ p := le_trans hw'2 hpQ.2.1
          have hp0 : (0 : ℝ) < p := by linarith
          unfold Ef
          rw [sp_one (by linarith) hp'.2, Genv_ge le_rfl]
          have hpy : (p : ℝ) ≤ y :=
            calc (p : ℝ) = p * 1 := (mul_one _).symm
              _ ≤ p * p := mul_le_mul_of_nonneg_left (by linarith) hp0.le
              _ = y := by rw [← hp'.2, sq]
          have hL1 := Lpow_le_one (α := α) hα0.le hp0 hpy
          have hν0 := (hν p hpQ.1).1
          calc ν p * (Real.exp (-1) * Real.log (3 * (y / p)) ^ (-α))
              ≤ ν p * (Real.exp (-1) * 1) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL1 (Real.exp_pos _).le) hν0
            _ = Real.exp (-1) * ν p := by ring
        refine le_trans (Finset.sum_le_sum hterm) ?_
        rw [← Finset.mul_sum]
        have hsub : ((Q.filter (fun p : ℕ => w' ≤ (p : ℝ) ∧ (p : ℝ) < zs)).filter
              (fun p : ℕ => ¬ (p : ℝ) ^ 2 < y)).filter (fun p : ℕ => (p : ℝ) ^ 2 = y) ⊆
            Q.filter (fun p : ℕ => Real.sqrt y ≤ (p : ℝ) ∧ (p : ℝ) < Real.sqrt y + 1 / 2) := by
          intro p hp
          have hp' := Finset.mem_filter.mp hp
          have hpQ := Finset.mem_filter.mp (Finset.mem_filter.mp hp'.1).1
          have hpe : Real.sqrt y = p := by rw [← hp'.2]; exact Real.sqrt_sq (by positivity)
          exact Finset.mem_filter.mpr ⟨hpQ.1, le_of_eq hpe, by rw [hpe]; linarith⟩
        have hsum1 : ∑ p ∈ ((Q.filter (fun p : ℕ => w' ≤ (p : ℝ) ∧ (p : ℝ) < zs)).filter
              (fun p : ℕ => ¬ (p : ℝ) ^ 2 < y)).filter (fun p : ℕ => (p : ℝ) ^ 2 = y), ν p ≤
            ∑ p ∈ Q.filter (fun p : ℕ => Real.sqrt y ≤ (p : ℝ) ∧ (p : ℝ) < Real.sqrt y + 1 / 2), ν p :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun p hp _ => (hν p (Finset.mem_filter.mp hp).1).1)
        have hhd := P246hTree.p246h_hd_sum Q ν K hK0 hν hB (Real.sqrt y)
          (Real.sqrt y + 1 / 2) h2y (by linarith)
        have hla0 : 0 < Real.log (Real.sqrt y) := Real.log_pos (by linarith)
        have hdiff : Real.log (Real.sqrt y + 1 / 2) - Real.log (Real.sqrt y) ≤ 1 / 4 := by
          rw [← Real.log_div (by positivity) hsqy0.ne']
          have h1 := Real.log_le_sub_one_of_pos
            (show 0 < (Real.sqrt y + 1 / 2) / Real.sqrt y by positivity)
          have h2 : (Real.sqrt y + 1 / 2) / Real.sqrt y - 1 ≤ 1 / 4 := by
            rw [div_sub_one hsqy0.ne', div_le_iff₀ hsqy0]; linarith
          linarith
        have hloglog : Real.log (Real.log (Real.sqrt y + 1 / 2) / Real.log (Real.sqrt y)) ≤
            (1 / 4) / Real.log (Real.sqrt y) := by
          have hpos : 0 < Real.log (Real.sqrt y + 1 / 2) / Real.log (Real.sqrt y) :=
            div_pos (Real.log_pos (by linarith)) hla0
          refine le_trans (Real.log_le_sub_one_of_pos hpos) ?_
          rw [div_sub_one hla0.ne']
          exact div_le_div_of_nonneg_right hdiff hla0.le
        have hℓne : ℓ ≠ 0 := hℓpos.ne'
        have hval : (1 / 2) * ((1 / 4) / Real.log (Real.sqrt y)) + K / Real.log (Real.sqrt y) =
            (1 / 4 + 2 * K) / ℓ := by
          rw [hlsq]; field_simp
        have hE0 : 0 ≤ Real.exp (-1) := (Real.exp_pos _).le
        calc _ ≤ Real.exp (-1) * ((1 / 4 + 2 * K) / ℓ) := by
              apply mul_le_mul_of_nonneg_left _ hE0
              refine le_trans hsum1 (le_trans hhd ?_)
              linarith
          _ = Real.exp (-1) * (1 / 4 + 2 * K) / ℓ := by ring
      · rw [Finset.sum_eq_zero]
        · exact hb0
        intro p hp
        exfalso
        have hp' := Finset.mem_filter.mp hp
        have hpQ := Finset.mem_filter.mp (Finset.mem_filter.mp hp'.1).1
        have hp2 : (2 : ℝ) ≤ p := le_trans hw'2 hpQ.2.1
        have hpe : Real.sqrt y = p := by rw [← hp'.2]; exact Real.sqrt_sq (by positivity)
        exact h2y (hpe ▸ hp2)
    -- the primes above `√y`
    have h2 : ∑ p ∈ ((Q.filter (fun p : ℕ => w' ≤ (p : ℝ) ∧ (p : ℝ) < zs)).filter
          (fun p : ℕ => ¬ (p : ℝ) ^ 2 < y)).filter (fun p : ℕ => ¬ (p : ℝ) ^ 2 = y),
          ν p * Ef Genv α y p ≤
        GalphaTo α s 2 * Real.log (3 * y) ^ (-α) + K * Real.exp (-2) * 2 / ℓ := by
      have hb0 : 0 ≤ GalphaTo α s 2 * Real.log (3 * y) ^ (-α) + K * Real.exp (-2) * 2 / ℓ :=
        add_nonneg (mul_nonneg (GalphaTo_nonneg hs1 hs2) hL0)
          (div_nonneg (mul_nonneg (mul_nonneg hK0 (Real.exp_pos _).le) (by norm_num)) hℓ0)
      set w₂ := max w' (Real.sqrt y) with hw₂
      have hw₂2 : 2 ≤ w₂ := le_trans hw'2 (le_max_left _ _)
      have hw₂s : Real.sqrt y ≤ w₂ := le_max_right _ _
      have hlw₂ : ℓ / 2 ≤ Real.log w₂ := by rw [← hlsq]; exact Real.log_le_log hsqy0 hw₂s
      have hlw₂0 : 0 < Real.log w₂ := Real.log_pos (by linarith)
      have hmem : ∀ p ∈ ((Q.filter (fun p : ℕ => w' ≤ (p : ℝ) ∧ (p : ℝ) < zs)).filter
          (fun p : ℕ => ¬ (p : ℝ) ^ 2 < y)).filter (fun p : ℕ => ¬ (p : ℝ) ^ 2 = y),
          p ∈ Q ∧ w₂ ≤ (p : ℝ) ∧ (p : ℝ) < z ∧ y < (p : ℝ) ^ 2 := by
        intro p hp
        have hp' := Finset.mem_filter.mp hp
        have hp'' := Finset.mem_filter.mp hp'.1
        have hpQ := Finset.mem_filter.mp hp''.1
        have hlt : y < (p : ℝ) ^ 2 := lt_of_le_of_ne (not_lt.mp hp''.2) (Ne.symm hp'.2)
        have hp2 : (2 : ℝ) ≤ p := le_trans hw'2 hpQ.2.1
        have hps : Real.sqrt y < p := (Real.sqrt_lt' (by linarith)).mpr hlt
        refine ⟨hpQ.1, max_le hpQ.2.1 hps.le, ?_, hlt⟩
        rw [← hzs_eq]; exact hpQ.2.2
      by_cases hwz : w₂ < z
      · have heq : ∑ p ∈ ((Q.filter (fun p : ℕ => w' ≤ (p : ℝ) ∧ (p : ℝ) < zs)).filter
              (fun p : ℕ => ¬ (p : ℝ) ^ 2 < y)).filter (fun p : ℕ => ¬ (p : ℝ) ^ 2 = y),
              ν p * Ef Genv α y p =
            ∑ p ∈ ((Q.filter (fun p : ℕ => w' ≤ (p : ℝ) ∧ (p : ℝ) < zs)).filter
              (fun p : ℕ => ¬ (p : ℝ) ^ 2 < y)).filter (fun p : ℕ => ¬ (p : ℝ) ^ 2 = y),
              ν p * Ef (fun _ => Real.exp (-2)) α y p := by
          apply Finset.sum_congr rfl
          intro p hp
          have hm := hmem p hp
          have hp1 : (1 : ℝ) < p := by linarith [hm.2.1]
          rw [Ef_Genv_const (sp_lt hp1 (by linarith) hm.2.2.2)]
        rw [heq]
        have hsub : ((Q.filter (fun p : ℕ => w' ≤ (p : ℝ) ∧ (p : ℝ) < zs)).filter
              (fun p : ℕ => ¬ (p : ℝ) ^ 2 < y)).filter (fun p : ℕ => ¬ (p : ℝ) ^ 2 = y) ⊆
            Q.filter (fun p : ℕ => w₂ ≤ (p : ℝ) ∧ (p : ℝ) < z) := by
          intro p hp
          have hm := hmem p hp
          exact Finset.mem_filter.mpr ⟨hm.1, hm.2.1, hm.2.2.1⟩
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ => ?_)) ?_
        · have hp' := Finset.mem_filter.mp hp
          exact mul_nonneg (hν p hp'.1).1
            (Ef_nonneg (fun _ => (Real.exp_pos _).le) (by linarith [hp'.2.1]) (by linarith [hp'.2.2]))
        have hu22 : ℓ / Real.log w₂ ≤ 2 := by rw [div_le_iff₀ hlw₂0]; linarith
        have hP := piece Q ν K hK0 hν hB hα0 hα1' (fun _ => Real.exp (-2)) continuous_const
          (fun _ _ _ => le_rfl) (fun _ => (Real.exp_pos _).le) hy1 hw₂2 hwz.le hzy
          (fun u _ hu => by
            rw [← hℓ] at hu
            exact Genv_ge_exp2 (by linarith))
        beta_reduce at hP
        rw [← hℓ, ← hsdef] at hP
        refine le_trans hP ?_
        have hsu2 : s ≤ ℓ / Real.log w₂ :=
          div_le_div_of_nonneg_left hℓ0 hlw₂0 (Real.log_le_log (by linarith) hwz.le)
        have hGa := GalphaTo_mono_right hα0 hα1' hs1 hsu2 hu22
        have herr : K * Real.exp (-2) / Real.log w₂ ≤ K * Real.exp (-2) * 2 / ℓ := by
          have hKe : 0 ≤ K * Real.exp (-2) := mul_nonneg hK0 (Real.exp_pos _).le
          have hinv : 1 / Real.log w₂ ≤ 2 / ℓ := by
            rw [div_le_div_iff₀ hlw₂0 hℓpos]; linarith
          calc K * Real.exp (-2) / Real.log w₂ = K * Real.exp (-2) * (1 / Real.log w₂) := by ring
            _ ≤ K * Real.exp (-2) * (2 / ℓ) := mul_le_mul_of_nonneg_left hinv hKe
            _ = K * Real.exp (-2) * 2 / ℓ := by ring
        have := mul_le_mul_of_nonneg_right hGa hL0
        linarith
      · rw [Finset.sum_eq_zero]
        · exact hb0
        intro p hp
        exfalso
        have hm := hmem p hp
        exact hwz (lt_of_le_of_lt hm.2.1 hm.2.2.1)
    -- assembly
    have hsp1 := Finset.sum_filter_add_sum_filter_not
      (Q.filter (fun p : ℕ => w' ≤ (p : ℝ) ∧ (p : ℝ) < zs)) (fun p : ℕ => (p : ℝ) ^ 2 < y)
      (fun p => ν p * Ef Genv α y p)
    have hsp2 := Finset.sum_filter_add_sum_filter_not
      ((Q.filter (fun p : ℕ => w' ≤ (p : ℝ) ∧ (p : ℝ) < zs)).filter (fun p : ℕ => ¬ (p : ℝ) ^ 2 < y))
      (fun p : ℕ => (p : ℝ) ^ 2 = y) (fun p => ν p * Ef Genv α y p)
    rw [← hsp1, ← hsp2]
    refine le_trans (add_le_add h1 (add_le_add h0 h2)) ?_
    have hGsum : GalphaTo α 2 ((j : ℝ) + 3) + GalphaTo α s 2 ≤ 9 / 10 * Genv s := by
      rw [add_comm (GalphaTo α 2 ((j : ℝ) + 3)) (GalphaTo α s 2),
        GalphaTo_add (a := s) (b := 2) (c := (j : ℝ) + 3) hα0 hα1' hs1 (by norm_num) (by linarith),
        hGs]
      exact GalphaTo_le hα1 hα hs1 (by linarith)
    have hE : Real.exp (-1) ≤ Real.exp 1 * Genv s := by
      rw [hGs, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    have hE2 : Real.exp (-2) = Real.exp (-1) * Real.exp (-1) := by rw [← Real.exp_add]; norm_num
    have hEh : Real.exp (-1) ≤ 1 / 2 := exp_neg_one_le_half
    have hE0 : 0 < Real.exp (-1) := Real.exp_pos _
    have hnum : K * Real.exp (-1) * ((j : ℝ) + 3) + Real.exp (-1) * (1 / 4 + 2 * K) +
        K * Real.exp (-2) * 2 ≤ K * ((j : ℝ) + 7) * Real.exp (-1) := by
      rw [hE2]; exact numB hK hE0 hEh
    have herrs : K * Real.exp (-1) * ((j : ℝ) + 3) / ℓ + Real.exp (-1) * (1 / 4 + 2 * K) / ℓ +
        K * Real.exp (-2) * 2 / ℓ ≤ K * ((j : ℝ) + 7) * Real.exp 1 * Genv s / ℓ := by
      rw [← add_div, ← add_div]
      apply div_le_div_of_nonneg_right _ hℓ0
      refine le_trans hnum ?_
      have : 0 ≤ K * ((j : ℝ) + 7) := mul_nonneg hK0 (by positivity)
      calc K * ((j : ℝ) + 7) * Real.exp (-1) ≤ K * ((j : ℝ) + 7) * (Real.exp 1 * Genv s) :=
          mul_le_mul_of_nonneg_left hE this
        _ = K * ((j : ℝ) + 7) * Real.exp 1 * Genv s := by ring
    have hmainB := mul_le_mul_of_nonneg_right hGsum hL0
    linarith [herrs, hmainB]
end S_env_step

-- ===== P246hTree.p246h_g_shift =====
section S_g_shift
namespace P246hGShift

open P246hTree.HalfSieve

private lemma Genv_ge_exp2 {u : ℝ} (hu : u ≤ 2) : Real.exp (-2) ≤ Genv u := by
  unfold Genv
  split_ifs
  · exact Real.exp_le_exp.mpr (by linarith)
  · exact le_rfl

/-- `G(s - 1) ≤ e·G(s)` for every `s`. -/
private lemma Genv_shift (s : ℝ) : Genv (s - 1) ≤ Real.exp 1 * Genv s := by
  have he1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  rcases le_or_gt 2 s with h | h
  · have e1 : Genv (s - 1) = Real.exp (-(s - 1)) := by simp [Genv, show (1 : ℝ) ≤ s - 1 by linarith]
    have e2 : Genv s = Real.exp (-s) := by simp [Genv, show (1 : ℝ) ≤ s by linarith]
    rw [e1, e2, ← Real.exp_add]
    exact le_of_eq (congrArg Real.exp (by ring))
  · have e1 : Genv (s - 1) = Real.exp (-2) := by
      simp [Genv, show ¬ (1 : ℝ) ≤ s - 1 by intro h'; linarith] 
    rw [e1]
    have := Genv_ge_exp2 h.le
    have h0 : 0 ≤ Genv s := le_trans (Real.exp_pos _).le this
    nlinarith

private lemma e11 : 11 * Real.exp 1 ≤ 30 := by have := Real.exp_one_lt_d9; linarith

end P246hGShift

open P246hGShift P246hTree.HalfSieve

private theorem P246hTree.p246h_g_shift (j : ℕ) (s : ℝ) (hs : (if Odd (j + 1) then (1 : ℝ) else 0) ≤ s) :
    P246hTree.HalfSieve.gfun j (s - 1) ≤
      30 * (9 / 10 : ℝ) ^ j * P246hTree.HalfSieve.Genv s := by
  have hp : (0 : ℝ) ≤ (9 / 10 : ℝ) ^ j := by positivity
  have hG0 : 0 ≤ Genv s := by unfold Genv; split_ifs <;> exact (Real.exp_pos _).le
  -- `g_j(s - 1) ≤ 11 (9/10)^j e G(s)`
  have key : gfun j (s - 1) ≤ 11 * (9 / 10 : ℝ) ^ j * (Real.exp 1 * Genv s) := by
    by_cases hj : Odd j
    · rcases le_total 1 (s - 1) with h1 | h1
      · have hd := P246hTree.p246h_g_decay j (s - 1) (by rw [if_pos hj]; exact h1)
        exact le_trans hd (mul_le_mul_of_nonneg_left (Genv_shift s) (by positivity))
      · -- `g_j` is constant on `(-∞, 1]` for odd `j`
        obtain ⟨m, rfl⟩ := hj
        have hconst : gfun (2 * m + 1) (s - 1) = gfun (2 * m + 1) 1 := by
          simp only [gfun, if_pos (even_two_mul m), max_eq_right h1, max_self]
        rw [hconst]
        have hd := P246hTree.p246h_g_decay (2 * m + 1) 1
          (le_of_eq (if_pos (odd_two_mul_add_one m)))
        have hG1 : Genv 1 = Real.exp (-1) := by simp [Genv]
        rw [hG1] at hd
        have hs2 : s ≤ 2 := by linarith
        have he : Real.exp (-1) = Real.exp 1 * Real.exp (-2) := by rw [← Real.exp_add]; norm_num
        have hG2 := Genv_ge_exp2 hs2
        calc gfun (2 * m + 1) 1 ≤ 11 * (9 / 10 : ℝ) ^ (2 * m + 1) * Real.exp (-1) := hd
          _ = 11 * (9 / 10 : ℝ) ^ (2 * m + 1) * (Real.exp 1 * Real.exp (-2)) := by rw [he]
          _ ≤ 11 * (9 / 10 : ℝ) ^ (2 * m + 1) * (Real.exp 1 * Genv s) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul_of_nonneg_left hG2 (Real.exp_pos 1).le
    · have hje : Odd (j + 1) := (Nat.not_odd_iff_even.mp hj).add_one
      rw [if_pos hje] at hs
      have hd := P246hTree.p246h_g_decay j (s - 1) (by rw [if_neg hj]; linarith)
      exact le_trans hd (mul_le_mul_of_nonneg_left (Genv_shift s) (by positivity))
  calc gfun j (s - 1) ≤ 11 * (9 / 10 : ℝ) ^ j * (Real.exp 1 * Genv s) := key
    _ = (11 * Real.exp 1) * ((9 / 10 : ℝ) ^ j * Genv s) := by ring
    _ ≤ 30 * ((9 / 10 : ℝ) ^ j * Genv s) := mul_le_mul_of_nonneg_right e11 (mul_nonneg hp hG0)
    _ = 30 * (9 / 10 : ℝ) ^ j * Genv s := by ring
end S_g_shift

-- ===== P246hTree.p246h_crude =====
section S_crude
namespace P246hCrude

/-- `Λ^{k+1} + (k+1) b Λ^k ≤ (Λ + b)^{k+1}` for `Λ, b ≥ 0`. -/
private lemma bern (Λ b : ℝ) (hΛ : 0 ≤ Λ) (hb : 0 ≤ b) (k : ℕ) :
    Λ ^ (k + 1) + ((k : ℝ) + 1) * b * Λ ^ k ≤ (Λ + b) ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : 0 ≤ ((k : ℝ) + 1) * b ^ 2 * Λ ^ k := by positivity
    have hpos : 0 ≤ Λ + b := by linarith
    have e : (Λ + b) * (Λ ^ (k + 1) + ((k : ℝ) + 1) * b * Λ ^ k) =
        Λ ^ (k + 1 + 1) + (((k + 1 : ℕ) : ℝ) + 1) * b * Λ ^ (k + 1) +
          ((k : ℝ) + 1) * b ^ 2 * Λ ^ k := by
      push_cast; ring
    calc Λ ^ (k + 1 + 1) + (((k + 1 : ℕ) : ℝ) + 1) * b * Λ ^ (k + 1)
        ≤ (Λ + b) * (Λ ^ (k + 1) + ((k : ℝ) + 1) * b * Λ ^ k) := by rw [e]; linarith
      _ ≤ (Λ + b) * (Λ + b) ^ (k + 1) := mul_le_mul_of_nonneg_left ih hpos
      _ = (Λ + b) ^ (k + 1 + 1) := by ring

/-- `∑_p f(p) (∑_{q<p} f(q))^k ≤ (∑ f)^{k+1}/(k+1)`. -/
private lemma telescope (S : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ p ∈ S, 0 ≤ f p) (k : ℕ) :
    ∑ p ∈ S, f p * (∑ q ∈ S.filter (fun q => q < p), f q) ^ k ≤
      (∑ p ∈ S, f p) ^ (k + 1) / ((k : ℝ) + 1) := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a s has ih =>
    have ha : a ∉ s := fun h => lt_irrefl a (has a h)
    have hfs : ∀ p ∈ s, 0 ≤ f p := fun p hp => hf p (Finset.mem_insert_of_mem hp)
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have ih' := ih hfs
    have e1 : (insert a s).filter (fun q => q < a) = s := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨h | h, hq⟩
        · rw [h] at hq; exact absurd hq (lt_irrefl a)
        · exact h
      · intro h; exact ⟨Or.inr h, has q h⟩
    have e2 : ∀ p ∈ s, (insert a s).filter (fun q => q < p) = s.filter (fun q => q < p) := by
      intro p hp
      ext q
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨h | h, hq⟩
        · rw [h] at hq; exact absurd (has p hp) (lt_asymm hq)
        · exact ⟨h, hq⟩
      · rintro ⟨h, hq⟩; exact ⟨Or.inr h, hq⟩
    have e3 : ∑ p ∈ s, f p * (∑ q ∈ (insert a s).filter (fun q => q < p), f q) ^ k =
        ∑ p ∈ s, f p * (∑ q ∈ s.filter (fun q => q < p), f q) ^ k :=
      Finset.sum_congr rfl (fun p hp => by rw [e2 p hp])
    rw [Finset.sum_insert ha, Finset.sum_insert ha, e1, e3]
    have hΛ0 : 0 ≤ ∑ p ∈ s, f p := Finset.sum_nonneg hfs
    have hb := bern (∑ p ∈ s, f p) (f a) hΛ0 hfa k
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [le_div_iff₀ hk]
    have ih2 : (∑ p ∈ s, f p * (∑ q ∈ s.filter (fun q => q < p), f q) ^ k) * ((k : ℝ) + 1) ≤
        (∑ p ∈ s, f p) ^ (k + 1) := (le_div_iff₀ hk).mp ih'
    have e4 : (f a + ∑ p ∈ s, f p) ^ (k + 1) = (∑ p ∈ s, f p + f a) ^ (k + 1) := by ring
    rw [e4]
    nlinarith [ih2, hb]

end P246hCrude

open P246hCrude P246hTree.HalfSieve

private theorem P246hTree.p246h_crude (Q : Finset ℕ) (ν W : ℕ → ℝ) (Wm : ℝ) (hν : ∀ p ∈ Q, 0 ≤ ν p)
    (hW : ∀ p ∈ Q, 0 ≤ W p ∧ W p ≤ Wm) (j : ℕ) (y z : ℝ) :
    P246hTree.HalfSieve.bsum Q ν W j y z ≤
      Wm * (∑ p ∈ Q.filter (fun p : ℕ => (p : ℝ) < z), ν p) ^ (j + 1) / ((j + 1).factorial : ℝ) := by
  have hWm : ∀ p ∈ Q, 0 ≤ Wm := fun p hp => le_trans (hW p hp).1 (hW p hp).2
  induction j generalizing y z with
  | zero =>
    have h0 : bsum Q ν W 0 y z =
        ∑ p ∈ Q.filter (fun p : ℕ => (p : ℝ) < z ∧ y ≤ (p : ℝ) ^ 2), ν p * W p := by
      simp only [bsum]
    rw [h0]
    simp only [zero_add, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
    calc ∑ p ∈ Q.filter (fun p : ℕ => (p : ℝ) < z ∧ y ≤ (p : ℝ) ^ 2), ν p * W p
        ≤ ∑ p ∈ Q.filter (fun p : ℕ => (p : ℝ) < z), ν p * W p := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro p hp
            have h := Finset.mem_filter.mp hp
            exact Finset.mem_filter.mpr ⟨h.1, h.2.1⟩
          · intro p hp _
            have h := (Finset.mem_filter.mp hp).1
            exact mul_nonneg (hν p h) (hW p h).1
      _ ≤ ∑ p ∈ Q.filter (fun p : ℕ => (p : ℝ) < z), ν p * Wm := by
          apply Finset.sum_le_sum
          intro p hp
          have h := (Finset.mem_filter.mp hp).1
          exact mul_le_mul_of_nonneg_left (hW p h).2 (hν p h)
      _ = Wm * ∑ p ∈ Q.filter (fun p : ℕ => (p : ℝ) < z), ν p := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; ring
  | succ j ih =>
    have hstep : bsum Q ν W (j + 1) y z =
        ∑ p ∈ Q.filter (fun p : ℕ => (p : ℝ) < z ∧ (Odd j → (p : ℝ) ^ 2 < y)),
          ν p * bsum Q ν W j (y / p) p := by
      simp only [bsum]
    rw [hstep]
    have hf0 : (0 : ℝ) < ((j + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have h1 : ∑ p ∈ Q.filter (fun p : ℕ => (p : ℝ) < z ∧ (Odd j → (p : ℝ) ^ 2 < y)),
          ν p * bsum Q ν W j (y / p) p ≤
        ∑ p ∈ Q.filter (fun p : ℕ => (p : ℝ) < z), ν p * (Wm * (∑ q ∈ Q.filter
          (fun q : ℕ => (q : ℝ) < (p : ℝ)), ν q) ^ (j + 1) / ((j + 1).factorial : ℝ)) := by
      refine le_trans (Finset.sum_le_sum (fun p hp => mul_le_mul_of_nonneg_left (ih (y / p) p)
        (hν p (Finset.mem_filter.mp hp).1))) ?_
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        have h := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨h.1, h.2.1⟩
      · intro p hp _
        have h := (Finset.mem_filter.mp hp).1
        exact mul_nonneg (hν p h) (div_nonneg (mul_nonneg (hWm p h) (pow_nonneg
          (Finset.sum_nonneg (fun q hq => hν q (Finset.mem_filter.mp hq).1)) _)) hf0.le)
    refine le_trans h1 ?_
    have hinner : ∀ p ∈ Q.filter (fun p : ℕ => (p : ℝ) < z),
        Q.filter (fun q : ℕ => (q : ℝ) < (p : ℝ)) =
          (Q.filter (fun p : ℕ => (p : ℝ) < z)).filter (fun q => q < p) := by
      intro p hp
      have hpz := (Finset.mem_filter.mp hp).2
      ext q
      simp only [Finset.mem_filter, Nat.cast_lt]
      constructor
      · rintro ⟨hq, hqp⟩; exact ⟨⟨hq, lt_trans (Nat.cast_lt.mpr hqp) hpz⟩, hqp⟩
      · rintro ⟨⟨hq, _⟩, hqp⟩; exact ⟨hq, hqp⟩
    have e : ∑ p ∈ Q.filter (fun p : ℕ => (p : ℝ) < z), ν p * (Wm * (∑ q ∈ Q.filter
          (fun q : ℕ => (q : ℝ) < (p : ℝ)), ν q) ^ (j + 1) / ((j + 1).factorial : ℝ)) =
        Wm / ((j + 1).factorial : ℝ) * ∑ p ∈ Q.filter (fun p : ℕ => (p : ℝ) < z),
          ν p * (∑ q ∈ (Q.filter (fun p : ℕ => (p : ℝ) < z)).filter (fun q => q < p), ν q) ^ (j + 1) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      rw [hinner p hp]
      ring
    rw [e]
    have ht := telescope (Q.filter (fun p : ℕ => (p : ℝ) < z)) ν
      (fun p hp => hν p (Finset.mem_filter.mp hp).1) (j + 1)
    have hfact : (((j + 1 + 1).factorial : ℕ) : ℝ) = ((j : ℝ) + 2) * ((j + 1).factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    by_cases hQe : Q.filter (fun p : ℕ => (p : ℝ) < z) = ∅
    · rw [hQe]; simp
    · obtain ⟨p0, hp0⟩ := Finset.nonempty_iff_ne_empty.mpr hQe
      have hWm0 : 0 ≤ Wm := hWm p0 (Finset.mem_filter.mp hp0).1
      refine le_trans (mul_le_mul_of_nonneg_left ht (div_nonneg hWm0 hf0.le)) (le_of_eq ?_)
      rw [hfact]
      push_cast
      have h2 : (0 : ℝ) < (j : ℝ) + 1 + 1 := by positivity
      field_simp
      ring
end S_crude

-- ===== P246hTree.p246h_env_base =====
section S_env_base
namespace P246hEnvBase

open P246hTree.HalfSieve MeasureTheory Set

/-- `∫_a^b log(t)^{-r}/(t log t) dt = (log(a)^{-r} - log(b)^{-r})/r`. -/
private lemma integral_logpow {r a b : ℝ} (hr : 0 < r) (ha : 1 < a) (hab : a ≤ b) :
    ∫ t in a..b, Real.log t ^ (-r) / (t * Real.log t) =
      (Real.log a ^ (-r) - Real.log b ^ (-r)) / r := by
  have hderiv : ∀ t ∈ uIcc a b, HasDerivAt (fun t => -(Real.log t ^ (-r)) / r)
      (Real.log t ^ (-r) / (t * Real.log t)) t := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    have ht1 : 1 < t := lt_of_lt_of_le ha ht.1
    have ht0 : 0 < t := by linarith
    have hlt : 0 < Real.log t := Real.log_pos ht1
    have h1 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht0.ne'
    have h3 := ((h1.rpow_const (p := -r) (Or.inl hlt.ne')).neg).div_const r
    refine h3.congr_deriv ?_
    rw [Real.rpow_sub hlt, Real.rpow_one]
    field_simp
  have hint : IntervalIntegrable (fun t => Real.log t ^ (-r) / (t * Real.log t)) volume a b := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    rw [uIcc_of_le hab] at ht
    have ht1 : 1 < t := lt_of_lt_of_le ha ht.1
    have ht0 : 0 < t := by linarith
    have hlt : 0 < Real.log t := Real.log_pos ht1
    refine ContinuousAt.continuousWithinAt ?_
    exact ((Real.continuousAt_log ht0.ne').rpow_const (Or.inl hlt.ne')).div
      (continuousAt_id.mul (Real.continuousAt_log ht0.ne')) (mul_pos ht0 hlt).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

/-- Lemma 8 with `B(t) = log(t)^{-r}`. -/
private lemma ps_bound (Q : Finset ℕ) (ν : ℕ → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hν : ∀ p ∈ Q, 0 ≤ ν p ∧ ν p < 1) (hB : HalfDimBound Q ν K) {r : ℝ} (hr : 0 < r)
    {a z : ℝ} (ha : 2 ≤ a) (haz : a ≤ z) :
    ∑ p ∈ Q.filter (fun p : ℕ => a ≤ (p : ℝ) ∧ (p : ℝ) < z), ν p * Real.log p ^ (-r) ≤
      (Real.log a ^ (-r) - Real.log z ^ (-r)) / (2 * r) + K * Real.log a ^ (-r) / Real.log a := by
  have hB0 : ∀ t ∈ Icc a z, 0 ≤ (fun t : ℝ => Real.log t ^ (-r)) t := fun t ht =>
    Real.rpow_nonneg (Real.log_nonneg (by linarith [ht.1])) _
  have hanti : AntitoneOn (fun t : ℝ => Real.log t ^ (-r)) (Icc a z) := by
    intro t₁ ht₁ t₂ ht₂ h12
    have hl1 : 0 < Real.log t₁ := Real.log_pos (by linarith [ht₁.1])
    exact Real.rpow_le_rpow_of_nonpos hl1 (Real.log_le_log (by linarith [ht₁.1]) h12) (by linarith)
  have hL8 := P246hTree.p246h_partial_summation Q ν K hK hν hB a z ha haz
    (fun t : ℝ => Real.log t ^ (-r)) hB0 (Or.inl hanti)
  have hmax : max (Real.log a ^ (-r)) (Real.log z ^ (-r)) = Real.log a ^ (-r) :=
    max_eq_left (hanti ⟨le_rfl, haz⟩ ⟨haz, le_rfl⟩ haz)
  beta_reduce at hL8
  rw [integral_logpow hr (by linarith) haz, hmax] at hL8
  have e : (1 / 2) * ((Real.log a ^ (-r) - Real.log z ^ (-r)) / r) =
      (Real.log a ^ (-r) - Real.log z ^ (-r)) / (2 * r) := by ring
  linarith

private lemma log2_gt : (0.69 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith

private lemma log3_ge : (1 : ℝ) ≤ Real.log 3 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have := Real.exp_one_lt_d9; linarith

private lemma log3_lt : Real.log 3 < 7 / 5 := by
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have : Real.log 3 < Real.log 4 := Real.log_lt_log (by norm_num) (by norm_num)
  have := Real.log_two_lt_d9
  linarith

/-- `x ≥ 1/2` gives `x^{-1/2} ≤ 3/2`. -/
private lemma rpow_half_le {x : ℝ} (hx : 1 / 2 ≤ x) : x ^ (-(1 / 2 : ℝ)) ≤ 3 / 2 := by
  have hx0 : 0 < x := by linarith
  rw [Real.rpow_neg hx0.le, ← Real.sqrt_eq_rpow]
  have hs : 2 / 3 ≤ Real.sqrt x := (Real.le_sqrt (by norm_num) hx0.le).mpr (by nlinarith)
  have hs0 : 0 < Real.sqrt x := by linarith
  calc (Real.sqrt x)⁻¹ ≤ (2 / 3 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hs
    _ = 3 / 2 := by norm_num

/-- `x^{-3/2} = x⁻¹ x^{-1/2}`. -/
private lemma rpow_three_half {x : ℝ} (hx : 0 < x) : x ^ (-(3 / 2 : ℝ)) = x⁻¹ * x ^ (-(1 / 2 : ℝ)) := by
  rw [show (-(3 / 2 : ℝ)) = -1 + -(1 / 2) by norm_num, Real.rpow_add hx, Real.rpow_neg_one]

private lemma log3_le : Real.log 3 ≤ 2 * Real.log 2 := by
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have : Real.log 3 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
  linarith

/-- `1/√ℓ - 1/√L ≤ (7/5)/L` when `L = log 3 + ℓ`, `ℓ ≥ 1`. -/
private lemma diff_bound {ℓ L : ℝ} (hℓ : 1 ≤ ℓ) (hL : L = Real.log 3 + ℓ) :
    (Real.sqrt ℓ)⁻¹ - (Real.sqrt L)⁻¹ ≤ (7 / 5) / L := by
  have hL0 : 0 < L := by have := log3_ge; linarith
  set A := Real.sqrt ℓ with hA
  set Bq := Real.sqrt L with hBq
  have hA1 : 1 ≤ A := by rw [hA]; exact Real.one_le_sqrt.mpr hℓ
  have hA2 : A ^ 2 = ℓ := Real.sq_sqrt (by linarith)
  have hB2 : Bq ^ 2 = L := Real.sq_sqrt hL0.le
  have hAB : A ≤ Bq := Real.sqrt_le_sqrt (by have := log3_ge; linarith)
  have hB0 : 0 < Bq := by linarith
  have hdiff : (Bq - A) * Bq ≤ (7 / 5) * A := by
    have h1 : (Bq - A) * (Bq + A) = L - ℓ := by nlinarith [hA2, hB2]
    have h2 : L - ℓ < 7 / 5 := by have := log3_lt; linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hAB) (by linarith : (0:ℝ) ≤ A)]
  rw [← hB2]
  rw [inv_sub_inv (by linarith) hB0.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  have hm := mul_le_mul_of_nonneg_right hdiff hB0.le
  nlinarith [hm]

/-- The `y ≥ 4` main-term comparison for `W = log^{-1/2}`. -/
private lemma main_y4 {ly lz : ℝ} (hℓ1 : 1 ≤ ly) (hlz : 0 < lz) (hs2 : ly / lz ≤ 2) :
    (ly / 2) ^ (-(1 / 2 : ℝ)) - lz ^ (-(1 / 2 : ℝ)) ≤
      (Real.sqrt 2 - Real.sqrt (ly / lz)) * (Real.log 3 + ly) ^ (-(1 / 2 : ℝ)) +
        5 * (Real.log 3 + ly)⁻¹ := by
  have hℓpos : 0 < ly := by linarith
  have hL0 : 0 < Real.log 3 + ly := by have := log3_ge; linarith
  have hsl : 0 < Real.sqrt ly := Real.sqrt_pos.mpr hℓpos
  have hsz : 0 < Real.sqrt lz := Real.sqrt_pos.mpr hlz
  have hc1 : (ly / 2) ^ (-(1 / 2 : ℝ)) = Real.sqrt 2 * (Real.sqrt ly)⁻¹ := by
    rw [Real.rpow_neg (div_nonneg hℓpos.le (by norm_num)), ← Real.sqrt_eq_rpow,
      Real.sqrt_div' _ (by norm_num : (0:ℝ) ≤ 2), inv_div, div_eq_mul_inv]
  have hc2 : lz ^ (-(1 / 2 : ℝ)) = Real.sqrt (ly / lz) * (Real.sqrt ly)⁻¹ := by
    rw [Real.rpow_neg hlz.le, ← Real.sqrt_eq_rpow, Real.sqrt_div' _ hlz.le]
    field_simp
  have hc3 : (Real.log 3 + ly) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (Real.log 3 + ly))⁻¹ := by
    rw [Real.rpow_neg hL0.le, ← Real.sqrt_eq_rpow]
  rw [hc1, hc2, hc3]
  have hd := diff_bound hℓ1 rfl
  have hgs2 : Real.sqrt 2 - Real.sqrt (ly / lz) ≤ 3 / 2 := by
    have : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have := Real.sqrt_nonneg (ly / lz); linarith
  have hdiff0 : 0 ≤ (Real.sqrt ly)⁻¹ - (Real.sqrt (Real.log 3 + ly))⁻¹ := by
    rw [sub_nonneg]
    exact inv_anti₀ hsl (Real.sqrt_le_sqrt (by have := log3_ge; linarith))
  have hprod := mul_le_mul hgs2 hd hdiff0 (by norm_num)
  have e : Real.sqrt 2 * (Real.sqrt ly)⁻¹ - Real.sqrt (ly / lz) * (Real.sqrt ly)⁻¹ =
      (Real.sqrt 2 - Real.sqrt (ly / lz)) * (Real.sqrt (Real.log 3 + ly))⁻¹ +
        (Real.sqrt 2 - Real.sqrt (ly / lz)) *
          ((Real.sqrt ly)⁻¹ - (Real.sqrt (Real.log 3 + ly))⁻¹) := by ring
  rw [e]
  have h14 : (3 / 2 : ℝ) * ((7 / 5) / (Real.log 3 + ly)) = (21 / 10) * (Real.log 3 + ly)⁻¹ := by ring
  have hLi : 0 ≤ (Real.log 3 + ly)⁻¹ := inv_nonneg.mpr hL0.le
  linarith

/-- Common set-up: the level-0 filter sits in `[a, z)`, `a = max(√y, 2)`. -/
private lemma base_sub (Q : Finset ℕ) (ν : ℕ → ℝ) (hQ2 : ∀ p ∈ Q, 2 ≤ p) (hν : ∀ p ∈ Q, 0 ≤ ν p)
    {y z : ℝ} (r : ℝ) :
    ∑ p ∈ Q.filter (fun p : ℕ => (p : ℝ) < z ∧ y ≤ (p : ℝ) ^ 2), ν p * Real.log p ^ (-r) ≤
      ∑ p ∈ Q.filter (fun p : ℕ => max (Real.sqrt y) 2 ≤ (p : ℝ) ∧ (p : ℝ) < z),
        ν p * Real.log p ^ (-r) := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    have h := Finset.mem_filter.mp hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hQ2 p h.1
    have hps : Real.sqrt y ≤ p := by
      calc Real.sqrt y ≤ Real.sqrt ((p : ℝ) ^ 2) := Real.sqrt_le_sqrt h.2.2
        _ = p := Real.sqrt_sq (by linarith)
    exact Finset.mem_filter.mpr ⟨h.1, max_le hps hp2, h.2.1⟩
  · intro p hp _
    have h := Finset.mem_filter.mp hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hQ2 p h.1
    exact mul_nonneg (hν p h.1) (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)

/-- Facts about `a = max(√y, 2)`. -/
private lemma a_facts {y : ℝ} (hy : 1 ≤ y) :
    1 / 2 ≤ Real.log (max (Real.sqrt y) 2) ∧
      (Real.log 3 + Real.log y) / 4 ≤ Real.log (max (Real.sqrt y) 2) := by
  have ha2 : (2 : ℝ) ≤ max (Real.sqrt y) 2 := le_max_right _ _
  have h2 : Real.log 2 ≤ Real.log (max (Real.sqrt y) 2) := Real.log_le_log (by norm_num) ha2
  have hsq : Real.log y / 2 ≤ Real.log (max (Real.sqrt y) 2) := by
    rw [← Real.log_sqrt (by linarith)]
    exact Real.log_le_log (Real.sqrt_pos.mpr (by linarith)) (le_max_left _ _)
  have h3 := log3_le
  have h22 := log2_gt
  refine ⟨by linarith, ?_⟩
  rcases le_total (Real.log 3) (Real.log y) with h | h
  · linarith
  · linarith

end P246hEnvBase

open P246hEnvBase P246hTree.HalfSieve

private lemma part_half (Q : Finset ℕ) (ν : ℕ → ℝ) (K : ℝ) (hK : 1 ≤ K)
    (hQ2 : ∀ p ∈ Q, 2 ≤ p) (hν : ∀ p ∈ Q, 0 ≤ ν p ∧ ν p < 1) (hB : HalfDimBound Q ν K)
    (y z : ℝ) (hz : 2 ≤ z) (hy : 1 ≤ y) :
    bsum Q ν (fun p => Real.log p ^ (-(1 / 2 : ℝ))) 0 y z ≤
        gfun 0 (Real.log y / Real.log z) * Real.log (3 * y) ^ (-(1 / 2 : ℝ)) +
          60 * K * Real.log (3 * y) ^ (-(3 / 5 : ℝ)) := by
  have hK0 : 0 ≤ K := by linarith
  have hlz : 0 < Real.log z := Real.log_pos (by linarith)
  have hL3 : Real.log (3 * y) = Real.log 3 + Real.log y := Real.log_mul (by norm_num) (by linarith)
  have hL1 : 1 ≤ Real.log (3 * y) := by have := log3_ge; have := Real.log_nonneg hy; linarith
  have hL0 : 0 < Real.log (3 * y) := by linarith
  have hPL : (Real.log (3 * y))⁻¹ ≤ Real.log (3 * y) ^ (-(3 / 5 : ℝ)) := by
    rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hP0 : 0 ≤ Real.log (3 * y) ^ (-(3 / 5 : ℝ)) := Real.rpow_nonneg hL0.le _
  have hg0 : 0 ≤ gfun 0 (Real.log y / Real.log z) := by
    simp only [gfun]
    split_ifs with h
    · exact sub_nonneg.mpr (Real.sqrt_le_sqrt h)
    · exact le_rfl
  have hR1 : 0 ≤ gfun 0 (Real.log y / Real.log z) * Real.log (3 * y) ^ (-(1 / 2 : ℝ)) :=
    mul_nonneg hg0 (Real.rpow_nonneg hL0.le _)
  have hb1 : bsum Q ν (fun p => Real.log p ^ (-(1 / 2 : ℝ))) 0 y z =
      ∑ p ∈ Q.filter (fun p : ℕ => (p : ℝ) < z ∧ y ≤ (p : ℝ) ^ 2),
        ν p * Real.log p ^ (-(1 / 2 : ℝ)) := by simp only [bsum]
  rw [hb1]
  refine le_trans (base_sub Q ν hQ2 (fun p hp => (hν p hp).1) (1 / 2)) ?_
  obtain ⟨hla_half, hla_L⟩ := a_facts hy
  rw [← hL3] at hla_L
  have ha2 : (2 : ℝ) ≤ max (Real.sqrt y) 2 := le_max_right _ _
  have hla : 0 < Real.log (max (Real.sqrt y) 2) := by linarith
  rcases le_or_gt z (max (Real.sqrt y) 2) with hza | haz
  · rw [Finset.sum_eq_zero]
    · exact add_nonneg hR1 (mul_nonneg (mul_nonneg (by norm_num) hK0) hP0)
    intro p hp
    have h := (Finset.mem_filter.mp hp).2
    linarith [h.1, h.2]
  have hP1 := ps_bound Q ν K hK0 hν hB (r := 1 / 2) (by norm_num) ha2 haz.le
  refine le_trans hP1 ?_
  have hinv_a : (Real.log (max (Real.sqrt y) 2))⁻¹ ≤ 4 * (Real.log (3 * y))⁻¹ :=
    calc (Real.log (max (Real.sqrt y) 2))⁻¹ ≤ (Real.log (3 * y) / 4)⁻¹ :=
          inv_anti₀ (by linarith : (0 : ℝ) < Real.log (3 * y) / 4) hla_L
      _ = 4 * (Real.log (3 * y))⁻¹ := by rw [inv_div]; ring
  have hpow_a := rpow_half_le hla_half
  have hKterm : K * Real.log (max (Real.sqrt y) 2) ^ (-(1 / 2 : ℝ)) / Real.log (max (Real.sqrt y) 2) ≤
      6 * K * (Real.log (3 * y))⁻¹ := by
    rw [div_eq_mul_inv]
    calc K * Real.log (max (Real.sqrt y) 2) ^ (-(1 / 2 : ℝ)) * (Real.log (max (Real.sqrt y) 2))⁻¹
        ≤ K * (3 / 2) * (4 * (Real.log (3 * y))⁻¹) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow_a hK0) hinv_a (inv_nonneg.mpr hla.le)
            (by positivity)
      _ = 6 * K * (Real.log (3 * y))⁻¹ := by ring
  have hmain : (Real.log (max (Real.sqrt y) 2) ^ (-(1 / 2 : ℝ)) - Real.log z ^ (-(1 / 2 : ℝ))) /
        (2 * (1 / 2)) ≤
      gfun 0 (Real.log y / Real.log z) * Real.log (3 * y) ^ (-(1 / 2 : ℝ)) +
        5 * (Real.log (3 * y))⁻¹ := by
    rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, div_one]
    by_cases hy4 : 2 ≤ Real.sqrt y
    · have haeq : max (Real.sqrt y) 2 = Real.sqrt y := max_eq_left hy4
      have hy4' : 4 ≤ y := by
        have := (Real.le_sqrt (by norm_num) (by linarith)).mp hy4; linarith
      have hℓ1 : 1 ≤ Real.log y := by
        have : Real.log 3 ≤ Real.log y := Real.log_le_log (by norm_num) (by linarith)
        have := log3_ge; linarith
      have hs2 : Real.log y / Real.log z ≤ 2 := by
        rw [div_le_iff₀ hlz]
        have h1 : Real.sqrt y < z := by rw [← haeq]; exact haz
        have := Real.log_lt_log (Real.sqrt_pos.mpr (by linarith)) h1
        rw [Real.log_sqrt (by linarith)] at this
        linarith
      have hgeq : gfun 0 (Real.log y / Real.log z) =
          Real.sqrt 2 - Real.sqrt (Real.log y / Real.log z) := by
        simp only [gfun, if_pos hs2]
      rw [hgeq, haeq, Real.log_sqrt (by linarith), hL3]
      exact main_y4 hℓ1 hlz hs2
    · have haeq : max (Real.sqrt y) 2 = 2 := max_eq_right (le_of_lt (not_le.mp hy4))
      have hlz0 : 0 ≤ Real.log z ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hlz.le _
      have hLa : Real.log (3 * y) ≤ 4 * Real.log 2 := by
        have := hla_L; rw [haeq] at this; linarith
      have h1 : Real.log (max (Real.sqrt y) 2) ^ (-(1 / 2 : ℝ)) ≤ 5 * (Real.log (3 * y))⁻¹ := by
        refine le_trans hpow_a ?_
        rw [← div_eq_mul_inv, le_div_iff₀ hL0]
        have := Real.log_two_lt_d9
        linarith
      linarith
  have h60 : (6 * K + 5) * Real.log (3 * y) ^ (-(3 / 5 : ℝ)) ≤
      60 * K * Real.log (3 * y) ^ (-(3 / 5 : ℝ)) :=
    mul_le_mul_of_nonneg_right (by linarith) hP0
  have h65 := mul_le_mul_of_nonneg_left hPL (by positivity : (0 : ℝ) ≤ 6 * K + 5)
  have e2 : (6 * K + 5) * (Real.log (3 * y))⁻¹ = 6 * K * (Real.log (3 * y))⁻¹ +
      5 * (Real.log (3 * y))⁻¹ := by ring
  linarith only [hmain, hKterm, h60, h65, e2]

private lemma part_three (Q : Finset ℕ) (ν : ℕ → ℝ) (K : ℝ) (hK : 1 ≤ K)
    (hQ2 : ∀ p ∈ Q, 2 ≤ p) (hν : ∀ p ∈ Q, 0 ≤ ν p ∧ ν p < 1) (hB : HalfDimBound Q ν K)
    (y z : ℝ) (hz : 2 ≤ z) (hy : 1 ≤ y) :
    bsum Q ν (fun p => Real.log p ^ (-(3 / 2 : ℝ))) 0 y z ≤
        60 * K * Real.log (3 * y) ^ (-(3 / 5 : ℝ)) := by
  have hK0 : 0 ≤ K := by linarith
  have hlz : 0 < Real.log z := Real.log_pos (by linarith)
  have hL3 : Real.log (3 * y) = Real.log 3 + Real.log y := Real.log_mul (by norm_num) (by linarith)
  have hL1 : 1 ≤ Real.log (3 * y) := by have := log3_ge; have := Real.log_nonneg hy; linarith
  have hL0 : 0 < Real.log (3 * y) := by linarith
  have hPL : (Real.log (3 * y))⁻¹ ≤ Real.log (3 * y) ^ (-(3 / 5 : ℝ)) := by
    rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hP0 : 0 ≤ Real.log (3 * y) ^ (-(3 / 5 : ℝ)) := Real.rpow_nonneg hL0.le _
  have hb2 : bsum Q ν (fun p => Real.log p ^ (-(3 / 2 : ℝ))) 0 y z =
      ∑ p ∈ Q.filter (fun p : ℕ => (p : ℝ) < z ∧ y ≤ (p : ℝ) ^ 2),
        ν p * Real.log p ^ (-(3 / 2 : ℝ)) := by simp only [bsum]
  rw [hb2]
  refine le_trans (base_sub Q ν hQ2 (fun p hp => (hν p hp).1) (3 / 2)) ?_
  obtain ⟨hla_half, hla_L⟩ := a_facts hy
  rw [← hL3] at hla_L
  have ha2 : (2 : ℝ) ≤ max (Real.sqrt y) 2 := le_max_right _ _
  have hla : 0 < Real.log (max (Real.sqrt y) 2) := by linarith
  rcases le_or_gt z (max (Real.sqrt y) 2) with hza | haz
  · rw [Finset.sum_eq_zero]
    · exact mul_nonneg (mul_nonneg (by norm_num) hK0) hP0
    intro p hp
    have h := (Finset.mem_filter.mp hp).2
    linarith [h.1, h.2]
  have hP2 := ps_bound Q ν K hK0 hν hB (r := 3 / 2) (by norm_num) ha2 haz.le
  refine le_trans hP2 ?_
  have hinv_a : (Real.log (max (Real.sqrt y) 2))⁻¹ ≤ 4 * (Real.log (3 * y))⁻¹ :=
    calc (Real.log (max (Real.sqrt y) 2))⁻¹ ≤ (Real.log (3 * y) / 4)⁻¹ :=
          inv_anti₀ (by linarith : (0 : ℝ) < Real.log (3 * y) / 4) hla_L
      _ = 4 * (Real.log (3 * y))⁻¹ := by rw [inv_div]; ring
  have hpow_a := rpow_half_le hla_half
  have h32 := rpow_three_half hla
  have hx32 : Real.log (max (Real.sqrt y) 2) ^ (-(3 / 2 : ℝ)) ≤ (3 / 2) * (4 * (Real.log (3 * y))⁻¹) := by
    rw [h32, mul_comm]
    exact mul_le_mul hpow_a hinv_a (inv_nonneg.mpr hla.le) (by norm_num)
  have hinv2 : (Real.log (max (Real.sqrt y) 2))⁻¹ ≤ 2 :=
    calc (Real.log (max (Real.sqrt y) 2))⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hla_half
      _ = 2 := by norm_num
  have hlz0 : 0 ≤ Real.log z ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg hlz.le _
  have hT1 : (Real.log (max (Real.sqrt y) 2) ^ (-(3 / 2 : ℝ)) - Real.log z ^ (-(3 / 2 : ℝ))) /
      (2 * (3 / 2)) ≤ 2 * (Real.log (3 * y))⁻¹ := by
    rw [div_le_iff₀ (by norm_num)]
    linarith
  have hT2 : K * Real.log (max (Real.sqrt y) 2) ^ (-(3 / 2 : ℝ)) / Real.log (max (Real.sqrt y) 2) ≤
      12 * K * (Real.log (3 * y))⁻¹ := by
    rw [div_eq_mul_inv]
    calc K * Real.log (max (Real.sqrt y) 2) ^ (-(3 / 2 : ℝ)) * (Real.log (max (Real.sqrt y) 2))⁻¹
        ≤ K * ((3 / 2) * (4 * (Real.log (3 * y))⁻¹)) * 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hx32 hK0) hinv2 (inv_nonneg.mpr hla.le)
            (by positivity)
      _ = 12 * K * (Real.log (3 * y))⁻¹ := by ring
  have h60 : (12 * K + 2) * Real.log (3 * y) ^ (-(3 / 5 : ℝ)) ≤
      60 * K * Real.log (3 * y) ^ (-(3 / 5 : ℝ)) :=
    mul_le_mul_of_nonneg_right (by linarith) hP0
  have h122 := mul_le_mul_of_nonneg_left hPL (by positivity : (0 : ℝ) ≤ 12 * K + 2)
  have e2 : (12 * K + 2) * (Real.log (3 * y))⁻¹ = 12 * K * (Real.log (3 * y))⁻¹ +
      2 * (Real.log (3 * y))⁻¹ := by ring
  linarith only [hT1, hT2, h60, h122, e2]

private theorem P246hTree.p246h_env_base (Q : Finset ℕ) (ν : ℕ → ℝ) (K : ℝ) (hK : 1 ≤ K)
    (hQ2 : ∀ p ∈ Q, 2 ≤ p) (hν : ∀ p ∈ Q, 0 ≤ ν p ∧ ν p < 1)
    (hB : P246hTree.HalfSieve.HalfDimBound Q ν K)
    (y z : ℝ) (hz : 2 ≤ z) (hy : 1 ≤ y) :
    P246hTree.HalfSieve.bsum Q ν (fun p => Real.log p ^ (-(1 / 2 : ℝ))) 0 y z ≤
        P246hTree.HalfSieve.gfun 0 (Real.log y / Real.log z) *
          Real.log (3 * y) ^ (-(1 / 2 : ℝ)) + 60 * K * Real.log (3 * y) ^ (-(3 / 5 : ℝ)) ∧
      P246hTree.HalfSieve.bsum Q ν (fun p => Real.log p ^ (-(3 / 2 : ℝ))) 0 y z ≤
        60 * K * Real.log (3 * y) ^ (-(3 / 5 : ℝ)) :=
  ⟨part_half Q ν K hK hQ2 hν hB y z hz hy, part_three Q ν K hK hQ2 hν hB y z hz hy⟩
end S_env_base

-- ===== P246hTree.p246h_env_bound =====
section S_env_bound
namespace P246hEnvBound

open P246hTree.HalfSieve

/-- The envelope constant. -/
private noncomputable def Cenv (K : ℝ) : ℝ :=
  256 * (82 * K) ^ 18 * (Nat.factorial 18 : ℝ) * Real.exp (14 * K + 6)

private lemma Cenv_low {K : ℝ} (hK : 1 ≤ K) : 256 * (82 * K) ≤ Cenv K := by
  unfold Cenv
  have h1 : 82 * K ≤ (82 * K) ^ 18 := le_self_pow₀ (by linarith) (by norm_num)
  have h2 : (1 : ℝ) ≤ (Nat.factorial 18 : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero 18)
  have h3 : (1 : ℝ) ≤ Real.exp (14 * K + 6) := Real.one_le_exp (by linarith)
  have h0 : 0 ≤ 256 * (82 * K) ^ 18 := by positivity
  calc 256 * (82 * K) ≤ 256 * (82 * K) ^ 18 := by linarith
    _ ≤ 256 * (82 * K) ^ 18 * (Nat.factorial 18 : ℝ) := le_mul_of_one_le_right h0 h2
    _ ≤ 256 * (82 * K) ^ 18 * (Nat.factorial 18 : ℝ) * Real.exp (14 * K + 6) :=
        le_mul_of_one_le_right (by positivity) h3

private lemma Cenv_ge30 {K : ℝ} (hK : 1 ≤ K) : 30 ≤ Cenv K := by
  have := Cenv_low hK; linarith

private lemma exp_neg_two_ge : (1 / 8 : ℝ) ≤ Real.exp (-2) := by
  have h1 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  have he := Real.exp_one_lt_d9
  have h2 : Real.exp 2 ≤ 8 := by
    rw [h1]; nlinarith [Real.exp_pos 1]
  have h3 : Real.exp (-2) * Real.exp 2 = 1 := by rw [← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos (-2)]

private lemma Cenv_base {K : ℝ} (hK : 1 ≤ K) : 60 * K ≤ Cenv K * Real.exp (-2) := by
  have h := Cenv_low hK
  have he := exp_neg_two_ge
  have h0 : 0 ≤ 256 * (82 * K) := by linarith
  have : 256 * (82 * K) * (1 / 8) ≤ Cenv K * Real.exp (-2) :=
    mul_le_mul h he (by norm_num) (by linarith)
  linarith

private lemma log3_ge : (1 : ℝ) ≤ Real.log 3 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have := Real.exp_one_lt_d9; linarith

private lemma log3_lt : Real.log 3 < 7 / 5 := by
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have : Real.log 3 < Real.log 4 := Real.log_lt_log (by norm_num) (by norm_num)
  have := Real.log_two_lt_d9
  linarith

private lemma Genv_nonneg (u : ℝ) : 0 ≤ Genv u := by
  unfold Genv; split_ifs <;> exact (Real.exp_pos _).le

private lemma Genv_lower {s n : ℝ} (hn : 2 ≤ n) (hs : s ≤ n) : Real.exp (-n) ≤ Genv s := by
  unfold Genv
  split_ifs
  · exact Real.exp_le_exp.mpr (by linarith)
  · exact Real.exp_le_exp.mpr (by linarith)

private lemma Genv_ge_exp2 {u : ℝ} (hu : u ≤ 2) : Real.exp (-2) ≤ Genv u := Genv_lower le_rfl hu

private lemma W_bound {r : ℝ} (hr0 : 0 ≤ r) (hr2 : r ≤ 2) {p : ℕ} (hp : 2 ≤ p) :
    0 ≤ Real.log p ^ (-r) ∧ Real.log p ^ (-r) ≤ 4 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hl : 1 / 2 ≤ Real.log p := by
    have := Real.log_le_log (by norm_num) hp2
    have := Real.log_two_gt_d9; linarith
  have hl0 : 0 < Real.log p := by linarith
  refine ⟨Real.rpow_nonneg hl0.le _, ?_⟩
  calc Real.log p ^ (-r) ≤ (1 / 2 : ℝ) ^ (-r) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hl (by linarith)
    _ = 2 ^ r := by rw [Real.rpow_neg (by norm_num), one_div, Real.inv_rpow (by norm_num), inv_inv]
    _ ≤ 2 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hr2
    _ = 4 := by rw [Real.rpow_two]; norm_num

private lemma sp_ge {y p : ℝ} (hp : 1 < p) (hpy : p ^ 2 ≤ y) : 1 ≤ Real.log (y / p) / Real.log p := by
  have hlp : 0 < Real.log p := Real.log_pos hp
  have hy : 0 < y := lt_of_lt_of_le (by positivity) hpy
  rw [Real.log_div hy.ne' (by linarith), sub_div, div_self hlp.ne', le_sub_iff_add_le,
    le_div_iff₀ hlp]
  have := Real.log_le_log (by positivity) hpy
  rw [Real.log_pow] at this
  push_cast at this
  linarith

/-- The numerical inequality behind the crude case. -/
private lemma crude_numeric {K lam u G : ℝ} {j : ℕ} (hK : 1 ≤ K) (hu1 : 1 ≤ u)
    (hu2 : u ^ 2 < 82 * K * ((j : ℝ) + 7)) (hlam0 : 0 ≤ lam)
    (hlam : lam ≤ (1 / 2) * Real.log (2 * (82 * K * ((j : ℝ) + 7)) ^ 3) + (3 / 2) * K)
    (hG : Real.exp (-((j : ℝ) + 3)) ≤ G) :
    4 * lam ^ (j + 1 + 1) / ((j + 1 + 1).factorial : ℝ) ≤
      Cenv K * (19 / 20 : ℝ) ^ (j + 1) * G * (u ^ 3)⁻¹ := by
  set A := 82 * K * ((j : ℝ) + 7) with hA
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hA1 : 1 ≤ A := by rw [hA]; nlinarith
  have hA0 : 0 < A := by linarith
  have hf0 : (0 : ℝ) < ((j + 1 + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have h9n : (0 : ℝ) < 9 ^ (j + 1 + 1) := by positivity
  -- `λ^n/n! ≤ e^{9λ}/9^n`
  have h9 : lam ^ (j + 1 + 1) / ((j + 1 + 1).factorial : ℝ) ≤ Real.exp (9 * lam) / 9 ^ (j + 1 + 1) := by
    have h := Real.pow_div_factorial_le_exp (9 * lam) (by linarith) (j + 1 + 1)
    rw [mul_pow] at h
    rw [le_div_iff₀ h9n]
    calc lam ^ (j + 1 + 1) / ((j + 1 + 1).factorial : ℝ) * 9 ^ (j + 1 + 1) =
        9 ^ (j + 1 + 1) * lam ^ (j + 1 + 1) / ((j + 1 + 1).factorial : ℝ) := by ring
      _ ≤ Real.exp (9 * lam) := h
  -- `e^{9λ} ≤ (2A³)^5 e^{14K}`
  have hX : 1 ≤ 2 * A ^ 3 := by have := one_le_pow₀ hA1 (n := 3); linarith
  have hlogX : 0 ≤ Real.log (2 * A ^ 3) := Real.log_nonneg hX
  have h9l : 9 * lam ≤ ((5 : ℕ) : ℝ) * Real.log (2 * A ^ 3) + 14 * K := by push_cast; linarith
  have hexp : Real.exp (9 * lam) ≤ (2 * A ^ 3) ^ 5 * Real.exp (14 * K) := by
    calc Real.exp (9 * lam) ≤ Real.exp (((5 : ℕ) : ℝ) * Real.log (2 * A ^ 3) + 14 * K) :=
          Real.exp_le_exp.mpr h9l
      _ = (2 * A ^ 3) ^ 5 * Real.exp (14 * K) := by
          rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log (by linarith)]
  -- `u³ ≤ A³`
  have hu3 : u ^ 3 ≤ A ^ 3 := by
    have h1 : u ^ 3 ≤ u ^ 6 := pow_le_pow_right₀ hu1 (by norm_num)
    have h2 : u ^ 6 = (u ^ 2) ^ 3 := by ring
    have h3 : (u ^ 2) ^ 3 ≤ A ^ 3 := pow_le_pow_left₀ (by positivity) hu2.le 3
    linarith
  have hu30 : 0 < u ^ 3 := by positivity
  have hinvu : (A ^ 3)⁻¹ ≤ (u ^ 3)⁻¹ := inv_anti₀ hu30 hu3
  -- `(j+7)^18 ≤ 18! e^{j+7}`
  have h18 : ((j : ℝ) + 7) ^ 18 ≤ (Nat.factorial 18 : ℝ) * Real.exp ((j : ℝ) + 7) := by
    have h := Real.pow_div_factorial_le_exp ((j : ℝ) + 7) (by positivity) 18
    rw [div_le_iff₀ (by exact_mod_cast Nat.factorial_pos 18 : (0 : ℝ) < (Nat.factorial 18 : ℝ))] at h
    linarith
  -- `e^{2j+4} ≤ 2 (19/20)^{j+1} 9^{j+2}`
  have he1 := Real.exp_one_lt_d9
  have he0 := Real.exp_pos 1
  have hexp2 : Real.exp 2 ≤ 9 * (19 / 20) := by
    have : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]; nlinarith
  have hexp4 : Real.exp 4 ≤ 2 * (19 / 20) * 81 := by
    have : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    have h4 : Real.exp 1 ^ 4 ≤ (2.7182818286 : ℝ) ^ 4 := pow_le_pow_left₀ he0.le he1.le 4
    have h5 : (2.7182818286 : ℝ) ^ 4 ≤ 2 * (19 / 20) * 81 := by norm_num
    linarith
  have hgrow : Real.exp (2 * (j : ℝ) + 4) ≤ 2 * (19 / 20 : ℝ) ^ (j + 1) * 9 ^ (j + 1 + 1) := by
    have e : Real.exp (2 * (j : ℝ) + 4) = Real.exp 2 ^ j * Real.exp 4 := by
      rw [Real.exp_add, show 2 * (j : ℝ) = (j : ℝ) * 2 by ring, Real.exp_nat_mul]
    rw [e]
    have hp : Real.exp 2 ^ j ≤ (9 * (19 / 20 : ℝ)) ^ j :=
      pow_le_pow_left₀ (Real.exp_pos 2).le hexp2 j
    calc Real.exp 2 ^ j * Real.exp 4 ≤ (9 * (19 / 20 : ℝ)) ^ j * (2 * (19 / 20) * 81) :=
          mul_le_mul hp hexp4 (Real.exp_pos 4).le (by positivity)
      _ = 2 * (19 / 20 : ℝ) ^ (j + 1) * 9 ^ (j + 1 + 1) := by rw [mul_pow]; ring
  -- the key comparison
  have hA18 : A ^ 18 ≤ (82 * K) ^ 18 * ((Nat.factorial 18 : ℝ) * Real.exp ((j : ℝ) + 7)) := by
    rw [hA, mul_pow]
    exact mul_le_mul_of_nonneg_left h18 (by positivity)
  have hC : Cenv K = 256 * (82 * K) ^ 18 * (Nat.factorial 18 : ℝ) * (Real.exp (14 * K) * Real.exp 6) := by
    unfold Cenv; rw [Real.exp_add]
  have he2 : Real.exp ((j : ℝ) + 7) * Real.exp ((j : ℝ) + 3) = Real.exp 6 * Real.exp (2 * (j : ℝ) + 4) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hM0 : 0 ≤ 128 * (82 * K) ^ 18 * (Nat.factorial 18 : ℝ) * Real.exp (14 * K) := by positivity
  have hkey : 4 * ((2 * A ^ 3) ^ 5 * Real.exp (14 * K)) * (Real.exp ((j : ℝ) + 3) * A ^ 3) ≤
      Cenv K * (19 / 20 : ℝ) ^ (j + 1) * 9 ^ (j + 1 + 1) := by
    calc 4 * ((2 * A ^ 3) ^ 5 * Real.exp (14 * K)) * (Real.exp ((j : ℝ) + 3) * A ^ 3)
        = 128 * A ^ 18 * (Real.exp (14 * K) * Real.exp ((j : ℝ) + 3)) := by ring
      _ ≤ 128 * ((82 * K) ^ 18 * ((Nat.factorial 18 : ℝ) * Real.exp ((j : ℝ) + 7))) *
            (Real.exp (14 * K) * Real.exp ((j : ℝ) + 3)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA18 (by norm_num)) (by positivity)
      _ = 128 * (82 * K) ^ 18 * (Nat.factorial 18 : ℝ) * Real.exp (14 * K) *
            (Real.exp ((j : ℝ) + 7) * Real.exp ((j : ℝ) + 3)) := by ring
      _ = 128 * (82 * K) ^ 18 * (Nat.factorial 18 : ℝ) * Real.exp (14 * K) *
            (Real.exp 6 * Real.exp (2 * (j : ℝ) + 4)) := by rw [he2]
      _ ≤ 128 * (82 * K) ^ 18 * (Nat.factorial 18 : ℝ) * Real.exp (14 * K) *
            (Real.exp 6 * (2 * (19 / 20 : ℝ) ^ (j + 1) * 9 ^ (j + 1 + 1))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgrow (Real.exp_pos 6).le) hM0
      _ = Cenv K * (19 / 20 : ℝ) ^ (j + 1) * 9 ^ (j + 1 + 1) := by rw [hC]; ring
  have hCβ0 : 0 ≤ Cenv K * (19 / 20 : ℝ) ^ (j + 1) := by
    have := Cenv_ge30 hK; positivity
  have hstep2 : 4 * ((2 * A ^ 3) ^ 5 * Real.exp (14 * K)) / 9 ^ (j + 1 + 1) ≤
      Cenv K * (19 / 20 : ℝ) ^ (j + 1) * Real.exp (-((j : ℝ) + 3)) * (A ^ 3)⁻¹ := by
    have e : Cenv K * (19 / 20 : ℝ) ^ (j + 1) * Real.exp (-((j : ℝ) + 3)) * (A ^ 3)⁻¹ =
        Cenv K * (19 / 20 : ℝ) ^ (j + 1) / (Real.exp ((j : ℝ) + 3) * A ^ 3) := by
      rw [Real.exp_neg]; field_simp
    rw [e, div_le_div_iff₀ h9n (by positivity)]
    exact hkey
  calc 4 * lam ^ (j + 1 + 1) / ((j + 1 + 1).factorial : ℝ)
      = 4 * (lam ^ (j + 1 + 1) / ((j + 1 + 1).factorial : ℝ)) := by ring
    _ ≤ 4 * (Real.exp (9 * lam) / 9 ^ (j + 1 + 1)) := mul_le_mul_of_nonneg_left h9 (by norm_num)
    _ ≤ 4 * ((2 * A ^ 3) ^ 5 * Real.exp (14 * K) / 9 ^ (j + 1 + 1)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hexp h9n.le) (by norm_num)
    _ = 4 * ((2 * A ^ 3) ^ 5 * Real.exp (14 * K)) / 9 ^ (j + 1 + 1) := by ring
    _ ≤ Cenv K * (19 / 20 : ℝ) ^ (j + 1) * Real.exp (-((j : ℝ) + 3)) * (A ^ 3)⁻¹ := hstep2
    _ ≤ Cenv K * (19 / 20 : ℝ) ^ (j + 1) * G * (u ^ 3)⁻¹ :=
        mul_le_mul (mul_le_mul_of_nonneg_left hG hCβ0) hinvu (inv_nonneg.mpr (by positivity))
          (mul_nonneg hCβ0 (le_trans (Real.exp_pos _).le hG))

end P246hEnvBound

namespace P246hEnvBound

open P246hTree.HalfSieve

/-- The induction hypothesis at level `j`. -/
private def IHform (Q : Finset ℕ) (ν W : ℕ → ℝ) (K c : ℝ) (j : ℕ) : Prop :=
  ∀ y z : ℝ, 2 ≤ z → 1 ≤ y → (if Odd j then (1 : ℝ) else 0) ≤ Real.log y / Real.log z →
    bsum Q ν W j y z ≤ c * gfun j (Real.log y / Real.log z) * Real.log (3 * y) ^ (-(1 / 2 : ℝ)) +
      Cenv K * (19 / 20 : ℝ) ^ j * Genv (Real.log y / Real.log z) * Real.log (3 * y) ^ (-(3 / 5 : ℝ))

/-- The step when `log y ≥ 80 K (j+7) L^{3/5}`. -/
private lemma main_case (Q : Finset ℕ) (ν : ℕ → ℝ) (K : ℝ) (hK : 1 ≤ K)
    (hQ2 : ∀ p ∈ Q, 2 ≤ p) (hν : ∀ p ∈ Q, 0 ≤ ν p ∧ ν p < 1) (hB : HalfDimBound Q ν K)
    (W : ℕ → ℝ) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (j : ℕ) (IH : IHform Q ν W K c j)
    (y z : ℝ) (hz : 2 ≤ z) (hy : 1 ≤ y)
    (hs : (if Odd (j + 1) then (1 : ℝ) else 0) ≤ Real.log y / Real.log z)
    (hstar : 80 * K * ((j : ℝ) + 7) * Real.log (3 * y) ^ (3 / 5 : ℝ) ≤ Real.log y) :
    bsum Q ν W (j + 1) y z ≤
      c * gfun (j + 1) (Real.log y / Real.log z) * Real.log (3 * y) ^ (-(1 / 2 : ℝ)) +
        Cenv K * (19 / 20 : ℝ) ^ (j + 1) * Genv (Real.log y / Real.log z) *
          Real.log (3 * y) ^ (-(3 / 5 : ℝ)) := by
  have hK0 : 0 ≤ K := by linarith
  have hlz : 0 < Real.log z := Real.log_pos (by linarith)
  have hℓ0 : 0 ≤ Real.log y := Real.log_nonneg hy
  have hL3 : Real.log (3 * y) = Real.log 3 + Real.log y := Real.log_mul (by norm_num) (by linarith)
  have hL0 : 0 < Real.log (3 * y) := by have := log3_ge; linarith
  have hC30 := Cenv_ge30 hK
  have hC0 : 0 ≤ Cenv K := by linarith
  have hG0 := Genv_nonneg (Real.log y / Real.log z)
  have hP : 0 < Real.log (3 * y) ^ (3 / 5 : ℝ) := Real.rpow_pos_of_pos hL0 _
  have hj7 : (0 : ℝ) < (j : ℝ) + 7 := by positivity
  have hℓpos : 0 < Real.log y := by
    have : 0 < 80 * K * ((j : ℝ) + 7) * Real.log (3 * y) ^ (3 / 5 : ℝ) :=
      mul_pos (mul_pos (mul_pos (by norm_num) (by linarith)) hj7) hP
    linarith
  have hgb := fun i => P246hTree.p246h_g_basic i
  have hQ1 : ∀ p ∈ Q, 1 ≤ p := fun p hp => le_trans (by norm_num) (hQ2 p hp)
  have hz_le_y : Odd (j + 1) → z ≤ y := by
    intro hje
    have h1 := hs
    rw [if_pos hje, le_div_iff₀ hlz, one_mul] at h1
    exact (Real.log_le_log_iff (by linarith) (by linarith)).mp h1
  have hstep : bsum Q ν W (j + 1) y z =
      ∑ p ∈ Q.filter (fun p : ℕ => (p : ℝ) < z ∧ (Odd j → (p : ℝ) ^ 2 < y)),
        ν p * bsum Q ν W j (y / p) p := by simp only [bsum]
  rw [hstep]
  have hterm : ∀ p ∈ Q.filter (fun p : ℕ => (p : ℝ) < z ∧ (Odd j → (p : ℝ) ^ 2 < y)),
      ν p * bsum Q ν W j (y / p) p ≤
        c * (ν p * (if y < (p : ℝ) ^ (j + 3) then
          gfun j (Real.log (y / p) / Real.log p) * Real.log (3 * (y / p)) ^ (-(1 / 2 : ℝ)) else 0)) +
        Cenv K * (19 / 20 : ℝ) ^ j * (ν p * (if y < (p : ℝ) ^ (j + 3) then
          Genv (Real.log (y / p) / Real.log p) * Real.log (3 * (y / p)) ^ (-(3 / 5 : ℝ)) else 0)) := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hpQ := hp'.1
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hQ2 p hpQ
    have hν0 := (hν p hpQ).1
    by_cases hp3 : y < (p : ℝ) ^ (j + 3)
    · rw [if_pos hp3, if_pos hp3]
      have hpy : (p : ℝ) ≤ y := by
        by_cases hj : Odd j
        · have h1 := hp'.2.2 hj
          have h2 : (p : ℝ) ≤ (p : ℝ) ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
          linarith
        · exact le_trans hp'.2.1.le (hz_le_y (Nat.not_odd_iff_even.mp hj).add_one)
      have hyp1 : 1 ≤ y / p := by rw [le_div_iff₀ (by linarith)]; linarith
      have hsp : (if Odd j then (1 : ℝ) else 0) ≤ Real.log (y / p) / Real.log p := by
        split_ifs with hj
        · exact sp_ge (by linarith) (hp'.2.2 hj).le
        · exact div_nonneg (Real.log_nonneg hyp1) (Real.log_nonneg (by linarith))
      have hih := IH (y / p) p hp2 hyp1 hsp
      calc ν p * bsum Q ν W j (y / p) p ≤ ν p * (c * gfun j (Real.log (y / p) / Real.log p) *
            Real.log (3 * (y / p)) ^ (-(1 / 2 : ℝ)) + Cenv K * (19 / 20 : ℝ) ^ j *
            Genv (Real.log (y / p) / Real.log p) * Real.log (3 * (y / p)) ^ (-(3 / 5 : ℝ))) :=
          mul_le_mul_of_nonneg_left hih hν0
        _ = _ := by ring
    · rw [if_neg hp3, if_neg hp3]
      have h0 : bsum Q ν W j (y / p) p = 0 := by
        apply P246hTree.p246h_bsum_support Q ν W hQ1 j (y / p) p (by linarith)
        rw [le_div_iff₀ (by linarith)]
        push_neg at hp3
        calc (p : ℝ) ^ (j + 2) * p = (p : ℝ) ^ (j + 3) := by ring
          _ ≤ y := hp3
      rw [h0]; simp
  refine le_trans (Finset.sum_le_sum hterm) ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hms := P246hTree.p246h_main_step Q ν K hK0 hQ2 hν hB j y z hz hy hs
  have hes := P246hTree.p246h_env_step Q ν K hK hQ2 hν hB (3 / 5) (by norm_num)
    (by norm_num) j y z hz hy hs
  have hgs := P246hTree.p246h_g_shift j (Real.log y / Real.log z) hs
  have hβ : (9 / 10 : ℝ) ^ j ≤ (19 / 20 : ℝ) ^ j := pow_le_pow_left₀ (by norm_num) (by norm_num) j
  have hβ0 : (0 : ℝ) ≤ (19 / 20 : ℝ) ^ j := by positivity
  have hCβ : 0 ≤ Cenv K * (19 / 20 : ℝ) ^ j := mul_nonneg hC0 hβ0
  have hT0 : 0 ≤ Cenv K * (19 / 20 : ℝ) ^ j * Genv (Real.log y / Real.log z) := mul_nonneg hCβ hG0
  have hKj3 : 0 ≤ K * ((j : ℝ) + 3) / Real.log y := div_nonneg (mul_nonneg hK0 (by positivity)) hℓ0
  have hKj7 : 0 ≤ K * ((j : ℝ) + 7) / Real.log y := div_nonneg (mul_nonneg hK0 hj7.le) hℓ0
  -- `80 K (j+7)/ℓ ≤ L^{-3/5}`
  have hD : 80 * (K * ((j : ℝ) + 7) / Real.log y) ≤ Real.log (3 * y) ^ (-(3 / 5 : ℝ)) := by
    rw [Real.rpow_neg hL0.le, ← one_div, le_div_iff₀ hP]
    rw [show 80 * (K * ((j : ℝ) + 7) / Real.log y) * Real.log (3 * y) ^ (3 / 5 : ℝ) =
      (80 * K * ((j : ℝ) + 7) * Real.log (3 * y) ^ (3 / 5 : ℝ)) / Real.log y by ring,
      div_le_one hℓpos]
    exact hstar
  -- F1
  have hF1 : c * (K * ((j : ℝ) + 3) * gfun j (Real.log y / Real.log z - 1) / Real.log y) ≤
      K * ((j : ℝ) + 7) / Real.log y * (Cenv K * (19 / 20 : ℝ) ^ j * Genv (Real.log y / Real.log z)) := by
    have hX0 : 0 ≤ K * ((j : ℝ) + 3) * gfun j (Real.log y / Real.log z - 1) / Real.log y :=
      div_nonneg (mul_nonneg (mul_nonneg hK0 (by positivity)) ((hgb j).2.2.1 _)) hℓ0
    have hK37 : K * ((j : ℝ) + 3) / Real.log y ≤ K * ((j : ℝ) + 7) / Real.log y :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hK0) hℓ0
    calc c * (K * ((j : ℝ) + 3) * gfun j (Real.log y / Real.log z - 1) / Real.log y)
        ≤ 1 * (K * ((j : ℝ) + 3) * gfun j (Real.log y / Real.log z - 1) / Real.log y) :=
          mul_le_mul_of_nonneg_right hc1 hX0
      _ = K * ((j : ℝ) + 3) / Real.log y * gfun j (Real.log y / Real.log z - 1) := by ring
      _ ≤ K * ((j : ℝ) + 3) / Real.log y * (30 * (9 / 10 : ℝ) ^ j * Genv (Real.log y / Real.log z)) :=
          mul_le_mul_of_nonneg_left hgs hKj3
      _ ≤ K * ((j : ℝ) + 7) / Real.log y * (Cenv K * (19 / 20 : ℝ) ^ j * Genv (Real.log y / Real.log z)) := by
          apply mul_le_mul hK37 _ (by positivity) hKj7
          exact mul_le_mul_of_nonneg_right (mul_le_mul hC30 hβ (by positivity) hC0) hG0
  -- F2
  have hE3 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have hF2 : Cenv K * (19 / 20 : ℝ) ^ j *
      (K * ((j : ℝ) + 7) * Real.exp 1 * Genv (Real.log y / Real.log z) / Real.log y) ≤
      3 * (K * ((j : ℝ) + 7) / Real.log y * (Cenv K * (19 / 20 : ℝ) ^ j * Genv (Real.log y / Real.log z))) := by
    have e : Cenv K * (19 / 20 : ℝ) ^ j *
        (K * ((j : ℝ) + 7) * Real.exp 1 * Genv (Real.log y / Real.log z) / Real.log y) =
        Real.exp 1 * (K * ((j : ℝ) + 7) / Real.log y * (Cenv K * (19 / 20 : ℝ) ^ j * Genv (Real.log y / Real.log z))) := by
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_right hE3 (mul_nonneg hKj7 hT0)
  -- F3
  have hF3 := mul_le_mul_of_nonneg_right hD hT0
  -- F4
  have hF4 : Cenv K * (19 / 20 : ℝ) ^ (j + 1) * Genv (Real.log y / Real.log z) *
      Real.log (3 * y) ^ (-(3 / 5 : ℝ)) = (19 / 20) * (Cenv K * (19 / 20 : ℝ) ^ j *
        Genv (Real.log y / Real.log z)) * Real.log (3 * y) ^ (-(3 / 5 : ℝ)) := by
    rw [pow_succ]; ring
  have hsum := add_le_add (mul_le_mul_of_nonneg_left hms hc0) (mul_le_mul_of_nonneg_left hes hCβ)
  refine le_trans hsum ?_
  rw [hF4]
  linarith [hF1, hF2, hF3]

end P246hEnvBound

namespace P246hEnvBound

open P246hTree.HalfSieve

/-- Replacing `z` by some `Z ≤ y` at a level `j + 1 ≥ 1`. -/
private lemma bsum_Z (Q : Finset ℕ) (ν W : ℕ → ℝ) (j : ℕ) {y z : ℝ} (hy : 1 ≤ y)
    (hz_le_y : Odd (j + 1) → z ≤ y) :
    ∃ Z, Z ≤ y ∧ bsum Q ν W (j + 1) y z = bsum Q ν W (j + 1) y Z := by
  have hsqy_le : Real.sqrt y ≤ y := by
    have h1 : 1 ≤ Real.sqrt y := Real.one_le_sqrt.mpr hy
    have h2 : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt (by linarith)
    nlinarith
  by_cases hj1 : Odd (j + 1)
  · exact ⟨z, hz_le_y hj1, rfl⟩
  · have hj : Odd j := by
      rcases Nat.even_or_odd j with h | h
      · exact absurd h.add_one hj1
      · exact h
    refine ⟨min z (Real.sqrt y), le_trans (min_le_right _ _) hsqy_le, ?_⟩
    simp only [bsum]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hpQ, hpz, hp2⟩
      exact ⟨hpQ, lt_min hpz ((Real.lt_sqrt (by positivity)).mpr (hp2 hj)), hp2⟩
    · rintro ⟨hpQ, hpz, hp2⟩
      exact ⟨hpQ, lt_of_lt_of_le hpz (min_le_left _ _), hp2⟩

/-- `u = L^{1/5}` in the crude case. -/
private lemma u_facts {K y : ℝ} {j : ℕ} (hK : 1 ≤ K) (hy : 1 ≤ y)
    (hstar : Real.log y < 80 * K * ((j : ℝ) + 7) * Real.log (3 * y) ^ (3 / 5 : ℝ)) :
    ∃ u : ℝ, 1 ≤ u ∧ u ^ 2 < 82 * K * ((j : ℝ) + 7) ∧
      Real.log (3 * y) ^ (-(3 / 5 : ℝ)) = (u ^ 3)⁻¹ ∧
      Real.log (3 * y) ≤ (82 * K * ((j : ℝ) + 7)) ^ 3 := by
  have hK0 : 0 ≤ K := by linarith
  have hL3 : Real.log (3 * y) = Real.log 3 + Real.log y := Real.log_mul (by norm_num) (by linarith)
  have hL1 : 1 ≤ Real.log (3 * y) := by have := log3_ge; have := Real.log_nonneg hy; linarith
  have hL0 : 0 < Real.log (3 * y) := by linarith
  refine ⟨Real.log (3 * y) ^ (1 / 5 : ℝ), ?_⟩
  set u := Real.log (3 * y) ^ (1 / 5 : ℝ) with hu
  have hu1 : 1 ≤ u := Real.one_le_rpow hL1 (by norm_num)
  have hu5 : u ^ 5 = Real.log (3 * y) := by
    rw [hu, ← Real.rpow_mul_natCast hL0.le]; norm_num
  have hu3 : u ^ 3 = Real.log (3 * y) ^ (3 / 5 : ℝ) := by
    rw [hu, ← Real.rpow_mul_natCast hL0.le]; norm_num
  have hPu : Real.log (3 * y) ^ (-(3 / 5 : ℝ)) = (u ^ 3)⁻¹ := by
    rw [Real.rpow_neg hL0.le, hu3]
  rw [← hu3] at hstar
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hu31 : 1 ≤ u ^ 3 := one_le_pow₀ hu1
  have hu2 : u ^ 2 < 82 * K * ((j : ℝ) + 7) := by
    have h1 : u ^ 5 < (7 / 5 + 80 * K * ((j : ℝ) + 7)) * u ^ 3 := by
      rw [hu5, hL3]
      have := log3_lt
      linarith
    have h2 : 7 / 5 + 80 * K * ((j : ℝ) + 7) ≤ 82 * K * ((j : ℝ) + 7) := by
      linarith [mul_nonneg hK0 hj0]
    have h3 : u ^ 2 * u ^ 3 < 82 * K * ((j : ℝ) + 7) * u ^ 3 := by
      calc u ^ 2 * u ^ 3 = u ^ 5 := by ring
        _ < (7 / 5 + 80 * K * ((j : ℝ) + 7)) * u ^ 3 := h1
        _ ≤ 82 * K * ((j : ℝ) + 7) * u ^ 3 := mul_le_mul_of_nonneg_right h2 (by positivity)
    exact lt_of_mul_lt_mul_right h3 (by positivity)
  refine ⟨hu1, hu2, hPu, ?_⟩
  rw [← hu5]
  calc u ^ 5 ≤ u ^ 6 := pow_le_pow_right₀ hu1 (by norm_num)
    _ = (u ^ 2) ^ 3 := by ring
    _ ≤ (82 * K * ((j : ℝ) + 7)) ^ 3 := pow_le_pow_left₀ (by positivity) hu2.le 3

/-- The bound on `λ(y) = ∑_{p<y} ν(p)`. -/
private lemma lam_bound (Q : Finset ℕ) (ν : ℕ → ℝ) (K : ℝ) (hK : 1 ≤ K)
    (hQ2 : ∀ p ∈ Q, 2 ≤ p) (hν : ∀ p ∈ Q, 0 ≤ ν p ∧ ν p < 1) (hB : HalfDimBound Q ν K)
    {y A : ℝ} (hy : 1 ≤ y) (hA1 : 1 ≤ A) (hLA : Real.log (3 * y) ≤ A ^ 3) :
    ∑ p ∈ Q.filter (fun p : ℕ => (p : ℝ) < y), ν p ≤ (1 / 2) * Real.log (2 * A ^ 3) + (3 / 2) * K := by
  have hK0 : 0 ≤ K := by linarith
  have hX1 : 1 ≤ 2 * A ^ 3 := by have := one_le_pow₀ hA1 (n := 3); linarith
  have hlogX := Real.log_nonneg hX1
  by_cases hy2 : 2 ≤ y
  · have hd := P246hTree.p246h_hd_sum Q ν K hK0 hν hB 2 y le_rfl hy2
    have hfeq : Q.filter (fun p : ℕ => (p : ℝ) < y) =
        Q.filter (fun p : ℕ => (2 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) < y) := by
      apply Finset.filter_congr
      intro p hp
      have : (2 : ℝ) ≤ p := by exact_mod_cast hQ2 p hp
      constructor
      · intro h; exact ⟨this, h⟩
      · intro h; exact h.2
    rw [hfeq]
    refine le_trans hd ?_
    have hl2 := Real.log_two_gt_d9
    have hl2pos : 0 < Real.log 2 := by linarith
    have hℓ2 : Real.log 2 ≤ Real.log y := Real.log_le_log (by norm_num) hy2
    have hratio : Real.log y / Real.log 2 ≤ 2 * A ^ 3 := by
      rw [div_le_iff₀ hl2pos]
      have : Real.log y ≤ Real.log (3 * y) := by
        rw [Real.log_mul (by norm_num) (by linarith)]; have := log3_ge; linarith
      have hA30 : 0 ≤ A ^ 3 := by linarith
      have := mul_le_mul_of_nonneg_left hl2.le hA30
      linarith
    have hlog1 : Real.log (Real.log y / Real.log 2) ≤ Real.log (2 * A ^ 3) :=
      Real.log_le_log (div_pos (by linarith) hl2pos) hratio
    have hK2 : K / Real.log 2 ≤ (3 / 2) * K := by
      rw [div_le_iff₀ hl2pos]
      have := mul_le_mul_of_nonneg_left hl2.le hK0
      linarith
    linarith
  · have hzero : ∑ p ∈ Q.filter (fun p : ℕ => (p : ℝ) < y), ν p = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      exfalso
      have h := Finset.mem_filter.mp hp
      have : (2 : ℝ) ≤ p := by exact_mod_cast hQ2 p h.1
      exact hy2 (by linarith [h.2])
    rw [hzero]
    linarith

/-- The step when `log y < 80 K (j+7) L^{3/5}`: the crude bound. -/
private lemma crude_case (Q : Finset ℕ) (ν : ℕ → ℝ) (K : ℝ) (hK : 1 ≤ K)
    (hQ2 : ∀ p ∈ Q, 2 ≤ p) (hν : ∀ p ∈ Q, 0 ≤ ν p ∧ ν p < 1) (hB : HalfDimBound Q ν K)
    (W : ℕ → ℝ) (hW : ∀ p ∈ Q, 0 ≤ W p ∧ W p ≤ 4) (c : ℝ) (hc0 : 0 ≤ c) (j : ℕ)
    (y z : ℝ) (hz : 2 ≤ z) (hy : 1 ≤ y)
    (hs : (if Odd (j + 1) then (1 : ℝ) else 0) ≤ Real.log y / Real.log z)
    (hsupp : y < z ^ (j + 1 + 2))
    (hstar : Real.log y < 80 * K * ((j : ℝ) + 7) * Real.log (3 * y) ^ (3 / 5 : ℝ)) :
    bsum Q ν W (j + 1) y z ≤
      c * gfun (j + 1) (Real.log y / Real.log z) * Real.log (3 * y) ^ (-(1 / 2 : ℝ)) +
        Cenv K * (19 / 20 : ℝ) ^ (j + 1) * Genv (Real.log y / Real.log z) *
          Real.log (3 * y) ^ (-(3 / 5 : ℝ)) := by
  have hK0 : 0 ≤ K := by linarith
  have hlz : 0 < Real.log z := Real.log_pos (by linarith)
  have hL0 : 0 < Real.log (3 * y) := Real.log_pos (by linarith)
  have hR1 : 0 ≤ c * gfun (j + 1) (Real.log y / Real.log z) * Real.log (3 * y) ^ (-(1 / 2 : ℝ)) :=
    mul_nonneg (mul_nonneg hc0 ((P246hTree.p246h_g_basic (j + 1)).2.2.1 _))
      (Real.rpow_nonneg hL0.le _)
  have hz_le_y : Odd (j + 1) → z ≤ y := by
    intro hje
    have h1 := hs
    rw [if_pos hje, le_div_iff₀ hlz, one_mul] at h1
    exact (Real.log_le_log_iff (by linarith) (by linarith)).mp h1
  obtain ⟨Z, hZy, hbZ⟩ := bsum_Z Q ν W j hy hz_le_y
  rw [hbZ]
  have hcr := P246hTree.p246h_crude Q ν W 4 (fun p hp => (hν p hp).1) hW (j + 1) y Z
  have hlam0 : 0 ≤ ∑ p ∈ Q.filter (fun p : ℕ => (p : ℝ) < y), ν p :=
    Finset.sum_nonneg (fun p hp => (hν p (Finset.mem_filter.mp hp).1).1)
  have hlamZ0 : 0 ≤ ∑ p ∈ Q.filter (fun p : ℕ => (p : ℝ) < Z), ν p :=
    Finset.sum_nonneg (fun p hp => (hν p (Finset.mem_filter.mp hp).1).1)
  have hlamZ : ∑ p ∈ Q.filter (fun p : ℕ => (p : ℝ) < Z), ν p ≤
      ∑ p ∈ Q.filter (fun p : ℕ => (p : ℝ) < y), ν p := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      have h := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨h.1, lt_of_lt_of_le h.2 hZy⟩
    · intro p hp _
      exact (hν p (Finset.mem_filter.mp hp).1).1
  have hf0 : (0 : ℝ) < ((j + 1 + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hcr2 : bsum Q ν W (j + 1) y Z ≤
      4 * (∑ p ∈ Q.filter (fun p : ℕ => (p : ℝ) < y), ν p) ^ (j + 1 + 1) /
        ((j + 1 + 1).factorial : ℝ) := by
    refine le_trans hcr ?_
    apply div_le_div_of_nonneg_right _ hf0.le
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlamZ0 hlamZ _) (by norm_num)
  refine le_trans hcr2 ?_
  obtain ⟨u, hu1, hu2, hPu, hLA⟩ := u_facts (j := j) hK hy hstar
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hA1 : 1 ≤ 82 * K * ((j : ℝ) + 7) := by linarith [mul_nonneg hK0 hj0]
  have hlam := lam_bound Q ν K hK hQ2 hν hB hy hA1 hLA
  have hG : Real.exp (-((j : ℝ) + 3)) ≤ Genv (Real.log y / Real.log z) := by
    apply Genv_lower (by linarith)
    rw [div_le_iff₀ hlz]
    have h := Real.log_lt_log (by linarith) hsupp
    rw [Real.log_pow] at h
    push_cast at h
    linarith
  have hnum := crude_numeric hK hu1 hu2 hlam0 hlam hG
  rw [hPu]
  linarith

/-- The induction step. -/
private lemma step_gen (Q : Finset ℕ) (ν : ℕ → ℝ) (K : ℝ) (hK : 1 ≤ K)
    (hQ2 : ∀ p ∈ Q, 2 ≤ p) (hν : ∀ p ∈ Q, 0 ≤ ν p ∧ ν p < 1) (hB : HalfDimBound Q ν K)
    (W : ℕ → ℝ) (hW : ∀ p ∈ Q, 0 ≤ W p ∧ W p ≤ 4) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (j : ℕ)
    (IH : IHform Q ν W K c j) : IHform Q ν W K c (j + 1) := by
  intro y z hz hy hs
  have hlz : 0 < Real.log z := Real.log_pos (by linarith)
  have hL0 : 0 < Real.log (3 * y) := Real.log_pos (by linarith)
  have hC0 : 0 ≤ Cenv K := by have := Cenv_ge30 hK; linarith
  have hRHS : 0 ≤ c * gfun (j + 1) (Real.log y / Real.log z) * Real.log (3 * y) ^ (-(1 / 2 : ℝ)) +
      Cenv K * (19 / 20 : ℝ) ^ (j + 1) * Genv (Real.log y / Real.log z) *
        Real.log (3 * y) ^ (-(3 / 5 : ℝ)) := by
    have hg := (P246hTree.p246h_g_basic (j + 1)).2.2.1 (Real.log y / Real.log z)
    have hG := Genv_nonneg (Real.log y / Real.log z)
    have h1 := Real.rpow_nonneg hL0.le (-(1 / 2 : ℝ))
    have h2 := Real.rpow_nonneg hL0.le (-(3 / 5 : ℝ))
    have hβ : (0 : ℝ) ≤ (19 / 20 : ℝ) ^ (j + 1) := by positivity
    exact add_nonneg (mul_nonneg (mul_nonneg hc0 hg) h1)
      (mul_nonneg (mul_nonneg (mul_nonneg hC0 hβ) hG) h2)
  have hQ1 : ∀ p ∈ Q, 1 ≤ p := fun p hp => le_trans (by norm_num) (hQ2 p hp)
  by_cases hsupp : z ^ (j + 1 + 2) ≤ y
  · rw [P246hTree.p246h_bsum_support Q ν W hQ1 (j + 1) y z (by linarith) hsupp]
    exact hRHS
  push_neg at hsupp
  by_cases hstar : 80 * K * ((j : ℝ) + 7) * Real.log (3 * y) ^ (3 / 5 : ℝ) ≤ Real.log y
  · exact main_case Q ν K hK hQ2 hν hB W c hc0 hc1 j IH y z hz hy hs hstar
  · push_neg at hstar
    exact crude_case Q ν K hK hQ2 hν hB W hW c hc0 j y z hz hy hs hsupp hstar

/-- The base of the induction. -/
private lemma base_gen (Q : Finset ℕ) (ν : ℕ → ℝ) (K : ℝ) (hK : 1 ≤ K)
    (hQ2 : ∀ p ∈ Q, 2 ≤ p) (hν : ∀ p ∈ Q, 0 ≤ ν p ∧ ν p < 1) (hB : HalfDimBound Q ν K)
    (W : ℕ → ℝ) (c : ℝ) (hc0 : 0 ≤ c)
    (hbase : ∀ y z : ℝ, 2 ≤ z → 1 ≤ y →
      bsum Q ν W 0 y z ≤ c * gfun 0 (Real.log y / Real.log z) * Real.log (3 * y) ^ (-(1 / 2 : ℝ)) +
        60 * K * Real.log (3 * y) ^ (-(3 / 5 : ℝ))) :
    IHform Q ν W K c 0 := by
  intro y z hz hy _
  have hlz : 0 < Real.log z := Real.log_pos (by linarith)
  have hL0 : 0 < Real.log (3 * y) := Real.log_pos (by linarith)
  have hQ1 : ∀ p ∈ Q, 1 ≤ p := fun p hp => le_trans (by norm_num) (hQ2 p hp)
  have hg := (P246hTree.p246h_g_basic 0).2.2.1 (Real.log y / Real.log z)
  have hG := Genv_nonneg (Real.log y / Real.log z)
  have h1 := Real.rpow_nonneg hL0.le (-(1 / 2 : ℝ))
  have h2 := Real.rpow_nonneg hL0.le (-(3 / 5 : ℝ))
  have hC0 : 0 ≤ Cenv K := by have := Cenv_ge30 hK; linarith
  simp only [pow_zero, mul_one]
  by_cases hsupp : z ^ (0 + 2) ≤ y
  · rw [P246hTree.p246h_bsum_support Q ν W hQ1 0 y z (by linarith) hsupp]
    exact add_nonneg (mul_nonneg (mul_nonneg hc0 hg) h1) (mul_nonneg (mul_nonneg hC0 hG) h2)
  push_neg at hsupp
  -- `s < 2`, so `G(s) ≥ e^{-2}`
  have hs2 : Real.log y / Real.log z ≤ 2 := by
    rw [div_le_iff₀ hlz]
    have h := Real.log_lt_log (by linarith) hsupp
    rw [Real.log_pow] at h
    push_cast at h
    linarith
  have hGe := Genv_ge_exp2 hs2
  have hCb := Cenv_base hK
  have hb := hbase y z hz hy
  have : 60 * K * Real.log (3 * y) ^ (-(3 / 5 : ℝ)) ≤
      Cenv K * Genv (Real.log y / Real.log z) * Real.log (3 * y) ^ (-(3 / 5 : ℝ)) := by
    apply mul_le_mul_of_nonneg_right _ h2
    calc 60 * K ≤ Cenv K * Real.exp (-2) := hCb
      _ ≤ Cenv K * Genv (Real.log y / Real.log z) := mul_le_mul_of_nonneg_left hGe hC0
  linarith

end P246hEnvBound

open P246hEnvBound P246hTree.HalfSieve

private theorem P246hTree.p246h_env_bound :
    ∃ Cenv : ℝ → ℝ, ∀ (Q : Finset ℕ) (ν : ℕ → ℝ) (K : ℝ), 1 ≤ K →
    (∀ p ∈ Q, 2 ≤ p) → (∀ p ∈ Q, 0 ≤ ν p ∧ ν p < 1) →
    P246hTree.HalfSieve.HalfDimBound Q ν K →
    ∀ (j : ℕ) (y z : ℝ), 2 ≤ z → 1 ≤ y →
      (if Odd j then (1 : ℝ) else 0) ≤ Real.log y / Real.log z →
      P246hTree.HalfSieve.bsum Q ν (fun p => Real.log p ^ (-(1 / 2 : ℝ))) j y z ≤
          P246hTree.HalfSieve.gfun j (Real.log y / Real.log z) *
            Real.log (3 * y) ^ (-(1 / 2 : ℝ)) +
            Cenv K * (19 / 20 : ℝ) ^ j * P246hTree.HalfSieve.Genv (Real.log y / Real.log z) *
              Real.log (3 * y) ^ (-(3 / 5 : ℝ)) ∧
        P246hTree.HalfSieve.bsum Q ν (fun p => Real.log p ^ (-(3 / 2 : ℝ))) j y z ≤
          Cenv K * (19 / 20 : ℝ) ^ j * P246hTree.HalfSieve.Genv (Real.log y / Real.log z) *
            Real.log (3 * y) ^ (-(3 / 5 : ℝ)) := by
  refine ⟨P246hEnvBound.Cenv, ?_⟩
  intro Q ν K hK hQ2 hν hB
  have hW1 : ∀ p ∈ Q, 0 ≤ (fun p : ℕ => Real.log p ^ (-(1 / 2 : ℝ))) p ∧
      (fun p : ℕ => Real.log p ^ (-(1 / 2 : ℝ))) p ≤ 4 :=
    fun p hp => W_bound (by norm_num) (by norm_num) (hQ2 p hp)
  have hW2 : ∀ p ∈ Q, 0 ≤ (fun p : ℕ => Real.log p ^ (-(3 / 2 : ℝ))) p ∧
      (fun p : ℕ => Real.log p ^ (-(3 / 2 : ℝ))) p ≤ 4 :=
    fun p hp => W_bound (by norm_num) (by norm_num) (hQ2 p hp)
  have H1 : ∀ j, IHform Q ν (fun p : ℕ => Real.log p ^ (-(1 / 2 : ℝ))) K 1 j := by
    intro j
    induction j with
    | zero =>
      apply base_gen Q ν K hK hQ2 hν hB _ 1 (by norm_num)
      intro y z hz hy
      rw [one_mul]
      exact (P246hTree.p246h_env_base Q ν K hK hQ2 hν hB y z hz hy).1
    | succ j ih => exact step_gen Q ν K hK hQ2 hν hB _ hW1 1 (by norm_num) le_rfl j ih
  have H2 : ∀ j, IHform Q ν (fun p : ℕ => Real.log p ^ (-(3 / 2 : ℝ))) K 0 j := by
    intro j
    induction j with
    | zero =>
      apply base_gen Q ν K hK hQ2 hν hB _ 0 le_rfl
      intro y z hz hy
      rw [zero_mul, zero_mul, zero_add]
      exact (P246hTree.p246h_env_base Q ν K hK hQ2 hν hB y z hz hy).2
    | succ j ih => exact step_gen Q ν K hK hQ2 hν hB _ hW2 0 le_rfl (by norm_num) j ih
  intro j y z hz hy hs
  constructor
  · have := H1 j y z hz hy hs
    rw [one_mul] at this
    exact this
  · have := H2 j y z hz hy hs
    rw [zero_mul, zero_mul, zero_add] at this
    exact this
end S_env_bound

-- ===== P246hTree.p246h_dsum_bound =====
section S_dsum_bound
namespace P246hDsumBound

open P246hTree.HalfSieve

private lemma Genv_le_one (u : ℝ) : Genv u ≤ 1 := by
  unfold Genv
  split_ifs with h
  · exact Real.exp_le_one_iff.mpr (by linarith)
  · exact Real.exp_le_one_iff.mpr (by norm_num)

private lemma Genv_nonneg (u : ℝ) : 0 ≤ Genv u := by
  unfold Genv; split_ifs <;> exact (Real.exp_pos _).le

/-- Partial sums over odd `j` of `g_j(s)` are at most `f(s)` (`s ≥ 1`). -/
private lemma odd_sum_le (s : ℝ) (hs : 1 ≤ s) (N : ℕ) :
    ∑ j ∈ (Finset.range N).filter (fun j : ℕ => Odd j), gfun j s ≤ fLower s := by
  have hnn : ∀ i : ℕ, 0 ≤ gfun (2 * i + 1) s := fun i =>
    (P246hTree.p246h_g_basic _).2.2.1 s
  have hsum : Summable (fun i : ℕ => gfun (2 * i + 1) s) := by
    refine Summable.of_nonneg_of_le hnn (fun i => ?_)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (9 / 10 : ℝ) < 1)).mul_left
        (11 * Genv s))
    have hd := P246hTree.p246h_g_decay (2 * i + 1) s
      (by rw [if_pos (odd_two_mul_add_one i)]; exact hs)
    have h1 : (9 / 10 : ℝ) ^ (2 * i + 1) ≤ (9 / 10 : ℝ) ^ i :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hG := Genv_nonneg s
    calc gfun (2 * i + 1) s ≤ 11 * (9 / 10 : ℝ) ^ (2 * i + 1) * Genv s := hd
      _ ≤ 11 * (9 / 10 : ℝ) ^ i * Genv s := by
          apply mul_le_mul_of_nonneg_right _ hG
          exact mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = 11 * Genv s * (9 / 10 : ℝ) ^ i := by ring
  have hsub : (Finset.range N).filter (fun j : ℕ => Odd j) ⊆
      (Finset.range N).image (fun i => 2 * i + 1) := by
    intro j hj
    have hj' := Finset.mem_filter.mp hj
    obtain ⟨i, hi⟩ := hj'.2
    have hjN := Finset.mem_range.mp hj'.1
    exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), hi.symm⟩
  calc ∑ j ∈ (Finset.range N).filter (fun j : ℕ => Odd j), gfun j s
      ≤ ∑ j ∈ (Finset.range N).image (fun i => 2 * i + 1), gfun j s :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun j _ _ => (P246hTree.p246h_g_basic j).2.2.1 s)
    _ = ∑ i ∈ Finset.range N, gfun (2 * i + 1) s :=
        Finset.sum_image (fun a _ b _ h => by omega)
    _ ≤ ∑' i : ℕ, gfun (2 * i + 1) s := hsum.sum_le_tsum _ (fun i _ => hnn i)
    _ = fLower s := rfl

private lemma geom_le (N : ℕ) :
    ∑ j ∈ (Finset.range N).filter (fun j : ℕ => Odd j), (19 / 20 : ℝ) ^ j ≤ 20 := by
  have hs := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 19 / 20) (by norm_num)
  calc ∑ j ∈ (Finset.range N).filter (fun j : ℕ => Odd j), (19 / 20 : ℝ) ^ j
      ≤ ∑ j ∈ Finset.range N, (19 / 20 : ℝ) ^ j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun j _ _ => by positivity)
    _ ≤ ∑' j : ℕ, (19 / 20 : ℝ) ^ j := hs.sum_le_tsum _ (fun j _ => by positivity)
    _ = 20 := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num

/-- `√(log z) · L^{-1/2} ≤ 1/√s`. -/
private lemma main_factor {ly lz L : ℝ} (hlz : 0 < lz) (hly : lz ≤ ly) (hL : ly ≤ L) :
    Real.sqrt lz * L ^ (-(1 / 2 : ℝ)) ≤ (Real.sqrt (ly / lz))⁻¹ := by
  have hly0 : 0 < ly := by linarith
  have hL0 : 0 < L := by linarith
  rw [Real.rpow_neg hL0.le, ← Real.sqrt_eq_rpow]
  have hsz : 0 < Real.sqrt lz := Real.sqrt_pos.mpr hlz
  have hsL : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL0
  have hss : 0 < Real.sqrt (ly / lz) := Real.sqrt_pos.mpr (div_pos hly0 hlz)
  have key : Real.sqrt lz * Real.sqrt (ly / lz) = Real.sqrt ly := by
    rw [← Real.sqrt_mul hlz.le]; congr 1; field_simp
  have hle : Real.sqrt ly ≤ Real.sqrt L := Real.sqrt_le_sqrt hL
  rw [mul_inv_le_iff₀ hsL, inv_mul_eq_div, le_div_iff₀ hss]
  linarith

/-- `√(log z) · L^{-3/5} ≤ (log z)^{-1/10}`. -/
private lemma err_factor {lz L : ℝ} (hlz : 0 < lz) (hL : lz ≤ L) :
    Real.sqrt lz * L ^ (-(3 / 5 : ℝ)) ≤ lz ^ (-(1 / 10 : ℝ)) := by
  have h1 : L ^ (-(3 / 5 : ℝ)) ≤ lz ^ (-(3 / 5 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hlz hL (by norm_num)
  have h2 : Real.sqrt lz * lz ^ (-(3 / 5 : ℝ)) = lz ^ (-(1 / 10 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hlz]; norm_num
  rw [← h2]
  exact mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)

end P246hDsumBound

open P246hDsumBound P246hTree.HalfSieve

private theorem P246hTree.p246h_dsum_bound :
    ∃ (C : ℝ → ℝ) (γ : ℝ), 0 < γ ∧ ∀ (Q : Finset ℕ) (ν : ℕ → ℝ) (K : ℝ), 1 ≤ K →
    (∀ p ∈ Q, p.Prime ∧ 0 < ν p ∧ ν p < 1) → P246hTree.HalfSieve.HalfDimBound Q ν K →
    ∀ (y z : ℝ), 2 ≤ z → 1 ≤ y → (∀ p ∈ Q, (p : ℝ) < z) →
      1 ≤ Real.log y / Real.log z → Real.log y / Real.log z ≤ 3 → ∀ N : ℕ,
      ∑ j ∈ (Finset.range N).filter (fun j : ℕ => Odd j),
          P246hTree.HalfSieve.bsum Q ν (P246hTree.HalfSieve.eulerBelow Q ν) j y z ≤
        P246hTree.HalfSieve.eulerProd Q ν *
        (P246hTree.HalfSieve.fLower (Real.log y / Real.log z) /
            Real.sqrt (Real.log y / Real.log z) +
          C K * Real.log z ^ (-γ)) := by
  obtain ⟨Cenv, hCenv⟩ := P246hTree.p246h_env_bound
  refine ⟨fun K => 20 * (1 + K) * max (Cenv K) 0, 1 / 10, by norm_num, ?_⟩
  intro Q ν K hK hQ hB y z hz hy hzQ hs1 hs3 N
  beta_reduce
  have hQ2 : ∀ p ∈ Q, 2 ≤ p := fun p hp => (hQ p hp).1.two_le
  have hν : ∀ p ∈ Q, 0 ≤ ν p ∧ ν p < 1 := fun p hp => ⟨(hQ p hp).2.1.le, (hQ p hp).2.2⟩
  have hK0 : 0 ≤ K := by linarith
  have hlz : 0 < Real.log z := Real.log_pos (by linarith)
  have hℓz : Real.log z ≤ Real.log y := by
    have := hs1; rw [le_div_iff₀ hlz, one_mul] at this; exact this
  have hL3 : Real.log (3 * y) = Real.log 3 + Real.log y := Real.log_mul (by norm_num) (by linarith)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hyL : Real.log y ≤ Real.log (3 * y) := by linarith
  have hLz : Real.log z ≤ Real.log (3 * y) := by linarith
  have hL0 : 0 < Real.log (3 * y) := by linarith
  have hV0 : 0 ≤ eulerProd Q ν := Finset.prod_nonneg (fun p hp => by linarith [(hν p hp).2])
  have hM0 : 0 ≤ max (Cenv K) 0 := le_max_right _ _
  have hCM : Cenv K ≤ max (Cenv K) 0 := le_max_left _ _
  have hP12 : 0 ≤ Real.log (3 * y) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hL0.le _
  have hP35 : 0 ≤ Real.log (3 * y) ^ (-(3 / 5 : ℝ)) := Real.rpow_nonneg hL0.le _
  have hG0 := Genv_nonneg (Real.log y / Real.log z)
  have hG1 := Genv_le_one (Real.log y / Real.log z)
  have hCG : Cenv K * Genv (Real.log y / Real.log z) ≤ max (Cenv K) 0 := by
    rcases le_total 0 (Cenv K) with hc | hc
    · calc Cenv K * Genv (Real.log y / Real.log z) ≤ Cenv K * 1 := mul_le_mul_of_nonneg_left hG1 hc
        _ ≤ max (Cenv K) 0 := by rw [mul_one]; exact hCM
    · nlinarith
  -- termwise
  have hterm : ∀ j ∈ (Finset.range N).filter (fun j : ℕ => Odd j),
      bsum Q ν (eulerBelow Q ν) j y z ≤ eulerProd Q ν * Real.sqrt (Real.log z) *
        (gfun j (Real.log y / Real.log z) * Real.log (3 * y) ^ (-(1 / 2 : ℝ)) +
          (1 + K) * max (Cenv K) 0 * (19 / 20 : ℝ) ^ j * Real.log (3 * y) ^ (-(3 / 5 : ℝ))) := by
    intro j hj
    have hjo : Odd j := (Finset.mem_filter.mp hj).2
    have hsj : (if Odd j then (1 : ℝ) else 0) ≤ Real.log y / Real.log z := by
      rw [if_pos hjo]; exact hs1
    obtain ⟨h1, h2⟩ := hCenv Q ν K hK hQ2 hν hB j y z hz hy hsj
    have hsplit := P246hTree.p246h_dsum_split Q ν K hK0 hQ hB z hzQ j y
    refine le_trans hsplit (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hV0 (Real.sqrt_nonneg _)))
    have hβ : (0 : ℝ) ≤ (19 / 20 : ℝ) ^ j := by positivity
    have hE : Cenv K * (19 / 20 : ℝ) ^ j * Genv (Real.log y / Real.log z) *
        Real.log (3 * y) ^ (-(3 / 5 : ℝ)) ≤
        max (Cenv K) 0 * (19 / 20 : ℝ) ^ j * Real.log (3 * y) ^ (-(3 / 5 : ℝ)) := by
      have hx : 0 ≤ (19 / 20 : ℝ) ^ j * Real.log (3 * y) ^ (-(3 / 5 : ℝ)) := mul_nonneg hβ hP35
      calc Cenv K * (19 / 20 : ℝ) ^ j * Genv (Real.log y / Real.log z) *
            Real.log (3 * y) ^ (-(3 / 5 : ℝ)) =
            (Cenv K * Genv (Real.log y / Real.log z)) *
              ((19 / 20 : ℝ) ^ j * Real.log (3 * y) ^ (-(3 / 5 : ℝ))) := by ring
        _ ≤ max (Cenv K) 0 * ((19 / 20 : ℝ) ^ j * Real.log (3 * y) ^ (-(3 / 5 : ℝ))) :=
            mul_le_mul_of_nonneg_right hCG hx
        _ = max (Cenv K) 0 * (19 / 20 : ℝ) ^ j * Real.log (3 * y) ^ (-(3 / 5 : ℝ)) := by ring
    have hK2 := mul_le_mul_of_nonneg_left (le_trans h2 hE) hK0
    linarith
  refine le_trans (Finset.sum_le_sum hterm) ?_
  rw [← Finset.mul_sum]
  have hsplit2 : ∑ j ∈ (Finset.range N).filter (fun j : ℕ => Odd j),
      (gfun j (Real.log y / Real.log z) * Real.log (3 * y) ^ (-(1 / 2 : ℝ)) +
        (1 + K) * max (Cenv K) 0 * (19 / 20 : ℝ) ^ j * Real.log (3 * y) ^ (-(3 / 5 : ℝ))) =
      Real.log (3 * y) ^ (-(1 / 2 : ℝ)) *
          ∑ j ∈ (Finset.range N).filter (fun j : ℕ => Odd j), gfun j (Real.log y / Real.log z) +
        (1 + K) * max (Cenv K) 0 * Real.log (3 * y) ^ (-(3 / 5 : ℝ)) *
          ∑ j ∈ (Finset.range N).filter (fun j : ℕ => Odd j), (19 / 20 : ℝ) ^ j := by
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl; intro j _; ring
    · apply Finset.sum_congr rfl; intro j _; ring
  rw [hsplit2, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hV0
  have hodd := odd_sum_le (Real.log y / Real.log z) hs1 N
  have hgeo := geom_le N
  have hgeo0 : 0 ≤ ∑ j ∈ (Finset.range N).filter (fun j : ℕ => Odd j), (19 / 20 : ℝ) ^ j :=
    Finset.sum_nonneg (fun j _ => by positivity)
  have hfl0 : 0 ≤ fLower (Real.log y / Real.log z) :=
    tsum_nonneg (fun i => (P246hTree.p246h_g_basic _).2.2.1 _)
  have hA := main_factor hlz hℓz hyL
  have hB' := err_factor hlz hLz
  have hsz0 : 0 ≤ Real.sqrt (Real.log z) := Real.sqrt_nonneg _
  have hpartA : Real.sqrt (Real.log z) * (Real.log (3 * y) ^ (-(1 / 2 : ℝ)) *
      ∑ j ∈ (Finset.range N).filter (fun j : ℕ => Odd j), gfun j (Real.log y / Real.log z)) ≤
      fLower (Real.log y / Real.log z) / Real.sqrt (Real.log y / Real.log z) := by
    have hX0 : 0 ≤ Real.sqrt (Real.log z) * Real.log (3 * y) ^ (-(1 / 2 : ℝ)) := mul_nonneg hsz0 hP12
    calc Real.sqrt (Real.log z) * (Real.log (3 * y) ^ (-(1 / 2 : ℝ)) *
          ∑ j ∈ (Finset.range N).filter (fun j : ℕ => Odd j), gfun j (Real.log y / Real.log z))
        = (Real.sqrt (Real.log z) * Real.log (3 * y) ^ (-(1 / 2 : ℝ))) *
            ∑ j ∈ (Finset.range N).filter (fun j : ℕ => Odd j), gfun j (Real.log y / Real.log z) := by
          ring
      _ ≤ (Real.sqrt (Real.log z) * Real.log (3 * y) ^ (-(1 / 2 : ℝ))) *
            fLower (Real.log y / Real.log z) := mul_le_mul_of_nonneg_left hodd hX0
      _ ≤ (Real.sqrt (Real.log y / Real.log z))⁻¹ * fLower (Real.log y / Real.log z) :=
          mul_le_mul_of_nonneg_right hA hfl0
      _ = fLower (Real.log y / Real.log z) / Real.sqrt (Real.log y / Real.log z) := by ring
  have hpartB : Real.sqrt (Real.log z) * ((1 + K) * max (Cenv K) 0 * Real.log (3 * y) ^ (-(3 / 5 : ℝ)) *
      ∑ j ∈ (Finset.range N).filter (fun j : ℕ => Odd j), (19 / 20 : ℝ) ^ j) ≤
      20 * (1 + K) * max (Cenv K) 0 * Real.log z ^ (-(1 / 10 : ℝ)) := by
    have hKM : 0 ≤ (1 + K) * max (Cenv K) 0 := mul_nonneg (by linarith) hM0
    calc Real.sqrt (Real.log z) * ((1 + K) * max (Cenv K) 0 * Real.log (3 * y) ^ (-(3 / 5 : ℝ)) *
          ∑ j ∈ (Finset.range N).filter (fun j : ℕ => Odd j), (19 / 20 : ℝ) ^ j)
        = ((1 + K) * max (Cenv K) 0 *
            ∑ j ∈ (Finset.range N).filter (fun j : ℕ => Odd j), (19 / 20 : ℝ) ^ j) *
            (Real.sqrt (Real.log z) * Real.log (3 * y) ^ (-(3 / 5 : ℝ))) := by ring
      _ ≤ ((1 + K) * max (Cenv K) 0 * 20) * Real.log z ^ (-(1 / 10 : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hgeo hKM) hB'
            (mul_nonneg hsz0 hP35) (by positivity)
      _ = 20 * (1 + K) * max (Cenv K) 0 * Real.log z ^ (-(1 / 10 : ℝ)) := by ring
  linarith
end S_dsum_bound

-- ===== P246hTree.p246h_main_term_bound =====
section S_main_term_bound
private theorem P246hTree.p246h_main_term_bound :
    ∃ (C : ℝ → ℝ) (γ : ℝ), 0 < γ ∧ ∀ (Q : Finset ℕ) (ν : ℕ → ℝ) (K : ℝ), 1 ≤ K →
    (∀ p ∈ Q, p.Prime ∧ 0 < ν p ∧ ν p < 1) → P246hTree.HalfSieve.HalfDimBound Q ν K →
    ∀ (y z : ℝ), 2 ≤ z → 1 ≤ y → (∀ p ∈ Q, (p : ℝ) < z) →
      1 ≤ Real.log y / Real.log z → Real.log y / Real.log z ≤ 3 → ∀ N : ℕ,
      ∑ j ∈ (Finset.range N).filter (fun j : ℕ => Odd j),
          P246hTree.HalfSieve.bsum Q ν (P246hTree.HalfSieve.eulerBelow Q ν)
            j y z ≤
        P246hTree.HalfSieve.eulerProd Q ν *
        (1 - P246hTree.HalfSieve.lam0 (Real.log y / Real.log z) +
          C K * Real.log z ^ (-γ)) := by
  obtain ⟨C, γ, hγ, hd⟩ := P246hTree.p246h_dsum_bound
  refine ⟨C, γ, hγ, ?_⟩
  intro Q ν K hK hQ hloc y z hz hy hpz ht1 ht3 N
  have h1 := hd Q ν K hK hQ hloc y z hz hy hpz ht1 ht3 N
  have hl := P246hTree.p246h_lambda_bound _ ht1 ht3
  have hV : 0 ≤ P246hTree.HalfSieve.eulerProd Q ν :=
    Finset.prod_nonneg (fun p hp => by linarith [(hQ p hp).2.2])
  have ht0 : 0 < Real.sqrt (Real.log y / Real.log z) := Real.sqrt_pos.mpr (by linarith)
  have hfl : P246hTree.HalfSieve.fLower (Real.log y / Real.log z) /
      Real.sqrt (Real.log y / Real.log z) ≤
      1 - P246hTree.HalfSieve.lam0 (Real.log y / Real.log z) := by
    rw [div_le_iff₀ ht0]; linarith [mul_comm (Real.sqrt (Real.log y / Real.log z))
      (1 - P246hTree.HalfSieve.lam0 (Real.log y / Real.log z))]
  exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) hV)
end S_main_term_bound

-- ===== P246hTree.p246h_iwaniec_lower =====
section S_iwaniec_lower
private theorem P246hTree.p246h_iwaniec_lower :
    ∃ (C : ℝ → ℝ) (γ : ℝ), 0 < γ ∧ ∀ (S : BoundingSieve) (K : ℝ), 1 ≤ K →
    (∀ z₁ z₂ : ℝ, 2 ≤ z₁ → z₁ ≤ z₂ →
      ∏ p ∈ S.prodPrimes.primeFactors.filter (fun p : ℕ => z₁ ≤ (p : ℝ) ∧ (p : ℝ) < z₂),
        (1 - S.nu p)⁻¹ ≤
        Real.sqrt (Real.log z₂ / Real.log z₁) * (1 + K / Real.log z₁)) →
    ∀ (D : ℕ) (z : ℝ), 2 ≤ z → (∀ p ∈ S.prodPrimes.primeFactors, (p : ℝ) < z) →
      1 ≤ Real.log D / Real.log z → Real.log D / Real.log z ≤ 3 →
      (∏ p ∈ S.prodPrimes.primeFactors, (1 - S.nu p)) *
          (Real.sqrt 2 * Real.sqrt (Real.log D / Real.log z - 1) / (Real.log D / Real.log z) -
            C K * Real.log z ^ (-γ)) ≤
        S.mainSum (fun d : ℕ => if d ∈ S.prodPrimes.divisors ∧ d < D ∧
          ∀ p ∈ d.primeFactors, Even (d.primeFactors.filter (fun q => p ≤ q)).card →
            (d.primeFactors.filter (fun q => p ≤ q)).prod id * p < D
        then (-1 : ℝ) ^ d.primeFactors.card else 0) := by
  obtain ⟨C, γ, hγ, hbound⟩ := P246hTree.p246h_main_term_bound
  refine ⟨C, γ, hγ, ?_⟩
  intro S K hK hloc D z hz hpz ht1 ht3
  have hlogz : 0 < Real.log z := Real.log_pos (by linarith)
  have hlogzD : Real.log z ≤ Real.log D := by
    rw [le_div_iff₀ hlogz, one_mul] at ht1; exact ht1
  have hD0 : (0 : ℝ) < D := by
    rcases (Nat.cast_nonneg D : (0 : ℝ) ≤ D).lt_or_eq with h | h
    · exact h
    · rw [← h, Real.log_zero] at hlogzD; linarith
  have hzD : z ≤ D := (Real.log_le_log_iff (by linarith) hD0).mp hlogzD
  have hD2 : 2 ≤ D := by
    have : (2 : ℝ) ≤ D := le_trans hz hzD
    exact_mod_cast this
  have hpD : ∀ p ∈ S.prodPrimes.primeFactors, p < D := fun p hp => by
    have : (p : ℝ) < D := lt_of_lt_of_le (hpz p hp) hzD
    exact_mod_cast this
  have hprops : ∀ p ∈ S.prodPrimes.primeFactors, p.Prime ∧ 0 < (fun p => S.nu p) p ∧
      (fun p => S.nu p) p < 1 := fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors hp,
      S.nu_pos_of_prime p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp),
      S.nu_lt_one_of_prime p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)⟩
  rw [P246hTree.p246h_mainsum_subsets S D hD2 hpD,
    P246hTree.p246h_buchstab_identity S.prodPrimes.primeFactors (fun p => S.nu p)
      (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos) (D : ℝ) z hpz
      S.prodPrimes.primeFactors.card le_rfl]
  have hb := hbound S.prodPrimes.primeFactors (fun p => S.nu p) K hK hprops hloc (D : ℝ) z hz
    (by have : (2 : ℝ) ≤ D := by exact_mod_cast hD2
        linarith) hpz
    ht1 ht3 S.prodPrimes.primeFactors.card
  unfold P246hTree.HalfSieve.lam0 at hb
  unfold P246hTree.HalfSieve.eulerProd at hb ⊢
  set V := ∏ p ∈ S.prodPrimes.primeFactors, (1 - S.nu p)
  set lam := Real.sqrt 2 * Real.sqrt (Real.log D / Real.log z - 1) / (Real.log D / Real.log z)
  set err := C K * Real.log z ^ (-γ)
  have hring : V * (lam - err) = V - V * (1 - lam + err) := by ring
  linarith
end S_iwaniec_lower

-- ===== the target =====
namespace P246hSieveLower

/-- The β = 1 lower weights vanish at and above the level, and have absolute value at most one. -/
private lemma errSum_le (S : BoundingSieve) (D : ℕ) :
    S.errSum (fun d : ℕ => if d ∈ S.prodPrimes.divisors ∧ d < D ∧
          ∀ p ∈ d.primeFactors, Even (d.primeFactors.filter (fun q => p ≤ q)).card →
            (d.primeFactors.filter (fun q => p ≤ q)).prod id * p < D
        then (-1 : ℝ) ^ d.primeFactors.card else 0) ≤
      ∑ d ∈ S.prodPrimes.divisors.filter (fun d : ℕ => d < D), |S.rem d| := by
  rw [BoundingSieve.errSum, Finset.sum_filter]
  apply Finset.sum_le_sum
  intro d _
  split_ifs with h1 h2
  · rw [abs_pow, abs_neg, abs_one, one_pow, one_mul]
  · exact absurd h1.2.1 h2
  · rw [abs_zero, zero_mul]; exact abs_nonneg _
  · rw [abs_zero, zero_mul]

end P246hSieveLower

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246h_sieve_lower_half :
    ∃ (C : ℝ → ℝ) (γ : ℝ), 0 < γ ∧ ∀ (S : BoundingSieve) (K : ℝ), 1 ≤ K → 0 ≤ S.totalMass →
    (∀ z₁ z₂ : ℝ, 2 ≤ z₁ → z₁ ≤ z₂ →
      ∏ p ∈ S.prodPrimes.primeFactors.filter (fun p : ℕ => z₁ ≤ (p : ℝ) ∧ (p : ℝ) < z₂),
        (1 - S.nu p)⁻¹ ≤
        Real.sqrt (Real.log z₂ / Real.log z₁) * (1 + K / Real.log z₁)) →
    ∀ (D : ℕ) (z : ℝ), 2 ≤ z → (∀ p ∈ S.prodPrimes.primeFactors, (p : ℝ) < z) →
      1 ≤ Real.log D / Real.log z → Real.log D / Real.log z ≤ 3 →
      S.totalMass * (∏ p ∈ S.prodPrimes.primeFactors, (1 - S.nu p)) *
          (Real.sqrt 2 * Real.sqrt (Real.log D / Real.log z - 1) / (Real.log D / Real.log z) -
            C K * Real.log z ^ (-γ)) -
        ∑ d ∈ S.prodPrimes.divisors.filter (fun d : ℕ => d < D), |S.rem d| ≤ S.siftedSum := by
  obtain ⟨C, γ, hγ, hmain⟩ := P246hTree.p246h_iwaniec_lower
  refine ⟨C, γ, hγ, ?_⟩
  intro S K hK hX hloc D z hz hpz ht1 ht3
  have hlogz : 0 < Real.log z := Real.log_pos (by linarith)
  have hlogzD : Real.log z ≤ Real.log D := by
    rw [le_div_iff₀ hlogz, one_mul] at ht1; exact ht1
  have hD0 : (0 : ℝ) < D := by
    rcases (Nat.cast_nonneg D : (0 : ℝ) ≤ D).lt_or_eq with h | h
    · exact h
    · rw [← h, Real.log_zero] at hlogzD; linarith
  have hzD : z ≤ D := (Real.log_le_log_iff (by linarith) hD0).mp hlogzD
  have hpD : ∀ p ∈ S.prodPrimes.primeFactors, p < D := fun p hp => by
    have : (p : ℝ) < D := lt_of_lt_of_le (hpz p hp) hzD
    exact_mod_cast this
  have hcert : ∀ n : ℕ, n ∣ S.prodPrimes →
      ∑ d ∈ n.divisors, (fun d : ℕ => if d ∈ S.prodPrimes.divisors ∧ d < D ∧
          ∀ p ∈ d.primeFactors, Even (d.primeFactors.filter (fun q => p ≤ q)).card →
            (d.primeFactors.filter (fun q => p ≤ q)).prod id * p < D
        then (-1 : ℝ) ^ d.primeFactors.card else 0) d ≤ if n = 1 then 1 else 0 :=
    fun n hn => LarsenShiftedCarmichael.p246h_rosser_cert_half S.prodPrimes D
      S.prodPrimes_squarefree hpD n hn
  have hlow := LarsenShiftedCarmichael.p246g_l2_sieve_lower S _ hcert
  have hm := hmain S K hK hloc D z hz hpz ht1 ht3
  have herr := P246hSieveLower.errSum_le S D
  have hXm := mul_le_mul_of_nonneg_left hm hX
  rw [← mul_assoc] at hXm
  linarith
