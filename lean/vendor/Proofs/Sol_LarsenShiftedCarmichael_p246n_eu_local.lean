/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246n_eu_local`, Prove2Me theorem 704a3239-3389-5cf5-873f-ab0199d4f701
  https://prove2.me/theorems/704a3239-3389-5cf5-873f-ab0199d4f701
Submission 3f72cdd8-3e3e-40dc-8b91-a43cf962c26f by vincentmele,
  submitted 2026-12-30 05:29 UTC, accepted 2026-12-30 05:30 UTC.
Statement by vincentmele, published 2026-12-30 05:24 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 05:30 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246n_eu_local`;
  14 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

/-! Local bounds for the factor `H(T) = (1 + φT) ∏_i (1 − T^{d_i}) (1 − T)⁻¹` of `h` at one prime:
the truncated majorant `Σ_{k ≤ K} |coeff_k H| x^k`. -/

namespace LarsenShiftedCarmichael.P246nEU

open PowerSeries Finset

/-- The truncated majorant of a power series at `x`. -/
private noncomputable def mj (φ : PowerSeries ℝ) (x : ℝ) (K : ℕ) : ℝ := ∑ k ∈ range (K + 1), |coeff k φ| * x ^ k

private lemma mj_nonneg (φ : PowerSeries ℝ) {x : ℝ} (hx : 0 ≤ x) (K : ℕ) : 0 ≤ mj φ x K :=
  sum_nonneg fun k _ => by positivity

private lemma mj_mul (φ ψ : PowerSeries ℝ) {x : ℝ} (hx : 0 ≤ x) (K : ℕ) :
    mj (φ * ψ) x K ≤ mj φ x K * mj ψ x K := by
  unfold mj
  rw [Finset.sum_mul_sum]
  have h1 : ∀ k, |coeff k (φ * ψ)| * x ^ k ≤
      ∑ p ∈ antidiagonal k, (|coeff p.1 φ| * x ^ p.1) * (|coeff p.2 ψ| * x ^ p.2) := by
    intro k
    rw [coeff_mul]
    calc |∑ p ∈ antidiagonal k, coeff p.1 φ * coeff p.2 ψ| * x ^ k
        ≤ (∑ p ∈ antidiagonal k, |coeff p.1 φ * coeff p.2 ψ|) * x ^ k :=
          mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (pow_nonneg hx k)
      _ = ∑ p ∈ antidiagonal k, (|coeff p.1 φ| * x ^ p.1) * (|coeff p.2 ψ| * x ^ p.2) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro p hp
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
          rw [abs_mul, ← hp, pow_add]
          ring
  calc ∑ k ∈ range (K + 1), |coeff k (φ * ψ)| * x ^ k
      ≤ ∑ k ∈ range (K + 1), ∑ p ∈ antidiagonal k,
          (|coeff p.1 φ| * x ^ p.1) * (|coeff p.2 ψ| * x ^ p.2) := sum_le_sum fun k _ => h1 k
    _ = ∑ p ∈ (range (K + 1)).biUnion antidiagonal,
          (|coeff p.1 φ| * x ^ p.1) * (|coeff p.2 ψ| * x ^ p.2) := by
        rw [Finset.sum_biUnion]
        intro k _ k' _ hkk'
        rw [Function.onFun, Finset.disjoint_left]
        intro p hp hp'
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp hp'
        exact hkk' (hp.symm.trans hp')
    _ ≤ ∑ p ∈ range (K + 1) ×ˢ range (K + 1), (|coeff p.1 φ| * x ^ p.1) * (|coeff p.2 ψ| * x ^ p.2) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro p hp
          rw [Finset.mem_biUnion] at hp
          obtain ⟨k, hk, hp⟩ := hp
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
          rw [Finset.mem_range] at hk
          rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
          omega
        · intro p _ _
          positivity
    _ = ∑ i ∈ range (K + 1), ∑ j ∈ range (K + 1), (|coeff i φ| * x ^ i) * (|coeff j ψ| * x ^ j) :=
        Finset.sum_product _ _ _

private lemma mj_one (x : ℝ) (K : ℕ) : mj 1 x K = 1 := by
  unfold mj
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k _ hk
    rw [coeff_one, if_neg hk, abs_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos K)) h

private lemma mj_prod {ι : Type*} (s : Finset ι) (F : ι → PowerSeries ℝ) {x : ℝ} (hx : 0 ≤ x) (K : ℕ) :
    mj (∏ i ∈ s, F i) x K ≤ ∏ i ∈ s, mj (F i) x K := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, mj_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (mj_mul _ _ hx K).trans (mul_le_mul_of_nonneg_left ih (mj_nonneg _ hx K))

private lemma mj_pow (φ : PowerSeries ℝ) {x : ℝ} (hx : 0 ≤ x) (K n : ℕ) : mj (φ ^ n) x K ≤ mj φ x K ^ n := by
  have := mj_prod (Finset.range n) (fun _ => φ) hx K
  simpa using this

/-- A series supported on `{0, m}`. -/
private lemma mj_two (φ : PowerSeries ℝ) {x : ℝ} (hx : 0 ≤ x) (K m : ℕ) (hm : m ≠ 0)
    (hφ : ∀ k, k ≠ 0 → k ≠ m → coeff k φ = 0) : mj φ x K ≤ |coeff 0 φ| + |coeff m φ| * x ^ m := by
  classical
  unfold mj
  calc ∑ k ∈ range (K + 1), |coeff k φ| * x ^ k
      = ∑ k ∈ (range (K + 1)).filter (fun k => k ∈ ({0, m} : Finset ℕ)), |coeff k φ| * x ^ k := by
        rw [Finset.sum_filter_of_ne]
        intro k _ hk
        by_contra hk'
        rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hk'
        rw [hφ k hk'.1 hk'.2, abs_zero, zero_mul] at hk
        exact hk rfl
    _ ≤ ∑ k ∈ ({0, m} : Finset ℕ), |coeff k φ| * x ^ k := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro k hk
          exact (Finset.mem_filter.mp hk).2
        · intro k _ _
          positivity
    _ = |coeff 0 φ| + |coeff m φ| * x ^ m := by
        rw [Finset.sum_pair (Ne.symm hm), pow_zero, mul_one]

private lemma mj_lin (a : ℝ) {x : ℝ} (hx : 0 ≤ x) (K : ℕ) : mj (1 + C a * X) x K ≤ 1 + |a| * x := by
  have h := mj_two (1 + C a * X) hx K 1 one_ne_zero (fun k hk0 hk1 => by
    rw [map_add, coeff_one, if_neg hk0, coeff_C_mul, coeff_X, if_neg hk1]
    ring)
  have h0 : coeff 0 (1 + C a * X) = 1 := by simp
  have h1 : coeff 1 (1 + C a * X) = a := by
    rw [map_add, coeff_one, if_neg one_ne_zero, coeff_C_mul, coeff_one_X]
    ring
  rw [h0, h1, abs_one, pow_one] at h
  exact h

private lemma mj_binom (d : ℕ) (hd : 1 ≤ d) {x : ℝ} (hx : 0 ≤ x) (K : ℕ) : mj (1 - X ^ d) x K ≤ 1 + x ^ d := by
  have h := mj_two (1 - X ^ d) hx K d (by omega) (fun k hk0 hkd => by
    rw [map_sub, coeff_one, if_neg hk0, coeff_X_pow, if_neg hkd]
    ring)
  have h0 : coeff 0 (1 - X ^ d : PowerSeries ℝ) = 1 := by
    rw [map_sub, coeff_one, if_pos rfl, coeff_X_pow, if_neg (by omega)]
    ring
  have h1 : coeff d (1 - X ^ d : PowerSeries ℝ) = -1 := by
    rw [map_sub, coeff_one, if_neg (by omega), coeff_X_pow, if_pos rfl]
    ring
  rw [h0, h1, abs_one, abs_neg, abs_one, one_mul] at h
  exact h

private lemma mj_geom {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) (K : ℕ) : mj (PowerSeries.mk 1) x K ≤ 1 / (1 - x) := by
  unfold mj
  simp only [coeff_mk, Pi.one_apply, abs_one, one_mul]
  have := geom_sum_Ico_le_of_lt_one (m := 0) (n := K + 1) hx hx1
  rwa [pow_zero, ← Finset.range_eq_Ico] at this

private lemma eu_one_sub_X_mul_mk : (1 - X : PowerSeries ℝ) * PowerSeries.mk 1 = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, coeff_mk]
  cases n with
  | zero => simp
  | succ n => rw [coeff_succ_X_mul, coeff_mk, coeff_one]; simp

private lemma eu_coeff_one_sub_X_pow (u k : ℕ) :
    coeff k ((1 - X : PowerSeries ℝ) ^ u) = (-1) ^ k * (u.choose k : ℝ) := by
  induction u generalizing k with
  | zero =>
    rw [pow_zero, coeff_one]
    cases k <;> simp
  | succ u ih =>
    rw [pow_succ, mul_sub, mul_one, map_sub]
    cases k with
    | zero => simp [ih]
    | succ k =>
      rw [coeff_succ_mul_X, ih, ih, Nat.choose_succ_succ]
      push_cast
      ring

/-- `G = (1 + uT)(1 − T)^u` has `g₀ = 1`, `g₁ = 0`, `|g_k| ≤ 2 u^k`. -/
private lemma mj_G (u : ℕ) {x : ℝ} (hx : 0 ≤ x) (hux : (u : ℝ) * x ≤ 1 / 2) (K : ℕ) :
    mj ((1 + C (u : ℝ) * X) * (1 - X) ^ u) x K ≤ 1 + 4 * ((u : ℝ) * x) ^ 2 := by
  have hcoeff : ∀ k, coeff (k + 1) ((1 + C (u : ℝ) * X) * (1 - X) ^ u) =
      (-1) ^ (k + 1) * (u.choose (k + 1) : ℝ) + u * ((-1) ^ k * (u.choose k : ℝ)) := by
    intro k
    rw [add_mul, one_mul, map_add, mul_assoc, coeff_C_mul, coeff_succ_X_mul, eu_coeff_one_sub_X_pow,
      eu_coeff_one_sub_X_pow]
  have h0 : coeff 0 ((1 + C (u : ℝ) * X) * (1 - X) ^ u) = 1 := by
    rw [add_mul, one_mul, map_add, mul_assoc, coeff_C_mul, coeff_zero_X_mul, eu_coeff_one_sub_X_pow]
    simp
  have hterm : ∀ k ∈ range (K + 1), |coeff k ((1 + C (u : ℝ) * X) * (1 - X) ^ u)| * x ^ k ≤
      (if k = 0 then 1 else 0) + (if 2 ≤ k then 2 * ((u : ℝ) * x) ^ k else 0) := by
    intro k _
    rcases k with _ | k
    · rw [h0]
      simp
    · rw [hcoeff]
      rcases k with _ | k
      · simp
      · rw [if_neg (by omega), if_pos (by omega), zero_add]
        have hb : |(-1) ^ (k + 1 + 1) * (u.choose (k + 1 + 1) : ℝ) + u * ((-1) ^ (k + 1) * (u.choose (k + 1) : ℝ))|
            ≤ 2 * (u : ℝ) ^ (k + 1 + 1) := by
          have e1 : ((u.choose (k + 1 + 1) : ℕ) : ℝ) ≤ (u : ℝ) ^ (k + 1 + 1) := by
            exact_mod_cast Nat.choose_le_pow u (k + 1 + 1)
          have e2 : ((u.choose (k + 1) : ℕ) : ℝ) ≤ (u : ℝ) ^ (k + 1) := by
            exact_mod_cast Nat.choose_le_pow u (k + 1)
          have hu0 : (0 : ℝ) ≤ u := Nat.cast_nonneg u
          calc _ ≤ |(-1) ^ (k + 1 + 1) * (u.choose (k + 1 + 1) : ℝ)| + |u * ((-1) ^ (k + 1) * (u.choose (k + 1) : ℝ))| :=
                abs_add_le _ _
            _ = (u.choose (k + 1 + 1) : ℝ) + u * (u.choose (k + 1) : ℝ) := by
                rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_neg, abs_one, one_pow, one_pow, one_mul,
                  one_mul, abs_of_nonneg hu0, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
            _ ≤ (u : ℝ) ^ (k + 1 + 1) + u * (u : ℝ) ^ (k + 1) := by gcongr
            _ = 2 * (u : ℝ) ^ (k + 1 + 1) := by ring
        calc _ ≤ 2 * (u : ℝ) ^ (k + 1 + 1) * x ^ (k + 1 + 1) :=
              mul_le_mul_of_nonneg_right hb (pow_nonneg hx _)
          _ = 2 * ((u : ℝ) * x) ^ (k + 1 + 1) := by ring
  have hux0 : 0 ≤ (u : ℝ) * x := by positivity
  unfold mj
  calc _ ≤ ∑ k ∈ range (K + 1), ((if k = 0 then (1 : ℝ) else 0) + (if 2 ≤ k then 2 * ((u : ℝ) * x) ^ k else 0)) :=
        sum_le_sum hterm
    _ = 1 + 2 * ∑ k ∈ Ico 2 (K + 1), ((u : ℝ) * x) ^ k := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq' (range (K + 1)) 0, if_pos (Finset.mem_range.mpr (Nat.succ_pos K)),
          ← Finset.sum_filter, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr
        · ext k
          simp [Finset.mem_Ico]
          omega
        · intro k _
          rfl
    _ ≤ 1 + 2 * (((u : ℝ) * x) ^ 2 / (1 - (u : ℝ) * x)) := by
        gcongr
        exact geom_sum_Ico_le_of_lt_one hux0 (by linarith)
    _ ≤ 1 + 4 * ((u : ℝ) * x) ^ 2 := by
        have h1 : 1 / 2 ≤ 1 - (u : ℝ) * x := by linarith
        have h2 : ((u : ℝ) * x) ^ 2 / (1 - (u : ℝ) * x) ≤ 2 * ((u : ℝ) * x) ^ 2 := by
          rw [div_le_iff₀ (by linarith)]
          nlinarith [sq_nonneg ((u : ℝ) * x)]
        linarith

end LarsenShiftedCarmichael.P246nEU

namespace LarsenShiftedCarmichael.P246nEU

open PowerSeries Finset

private lemma eu_prod_bound (g : ℕ) (d : Fin g → ℕ) (hd : ∀ i, 1 ≤ d i) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (K : ℕ) (t : Finset (Fin g)) (e : ℕ) (he : 1 ≤ e) (hte : ∀ i ∈ t, e ≤ d i) :
    mj (∏ i ∈ t, (1 - X ^ d i)) x K ≤ Real.exp (t.card * x ^ e) := by
  calc mj (∏ i ∈ t, (1 - X ^ d i)) x K ≤ ∏ i ∈ t, mj (1 - X ^ d i) x K := mj_prod t _ hx0 K
    _ ≤ ∏ i ∈ t, Real.exp (x ^ e) := by
        apply Finset.prod_le_prod (fun i _ => mj_nonneg _ hx0 K)
        intro i hi
        refine (mj_binom (d i) (hd i) hx0 K).trans ?_
        have h1 : x ^ d i ≤ x ^ e := pow_le_pow_of_le_one hx0 hx1 (hte i hi)
        have h2 := Real.add_one_le_exp (x ^ e)
        linarith
    _ = Real.exp (t.card * x ^ e) := by
        rw [Finset.prod_const, ← Real.exp_nat_mul]

end LarsenShiftedCarmichael.P246nEU

open LarsenShiftedCarmichael.P246nEU PowerSeries in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246n_eu_local (s : ℕ) (hs : 3 ≤ s) (g : ℕ) (d : Fin g → ℕ) (hd : ∀ i, 1 ≤ d i) (hds : ∑ i, d i ≤ s)
    (φ : ℝ) (hφ : -1 ≤ φ ∧ φ ≤ (s : ℝ) - 1) (x : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ 3 / 5) (K : ℕ) :
    (∑ k ∈ Finset.range (K + 1), |coeff k ((1 + C φ * X) * (∏ i, (1 - X ^ d i)) * PowerSeries.mk 1)| * x ^ k ≤
        Real.exp (2 * s)) ∧
    (φ = ((Finset.univ.filter fun i => d i = 1).card : ℝ) - 1 →
      (∑ k ∈ Finset.range (K + 1), |coeff k ((1 + C φ * X) * (∏ i, (1 - X ^ d i)) * PowerSeries.mk 1)| *
          x ^ k ≤ Real.exp (3 * s * x)) ∧
      (2 * s * x ≤ 1 → ∑ k ∈ Finset.range (K + 1),
          |coeff k ((1 + C φ * X) * (∏ i, (1 - X ^ d i)) * PowerSeries.mk 1)| * x ^ k ≤
            Real.exp (5 * s ^ 2 * x ^ 2))) := by
  classical
  have hg : g ≤ s := by
    calc g = ∑ _i : Fin g, 1 := by simp
      _ ≤ ∑ i, d i := Finset.sum_le_sum fun i _ => hd i
      _ ≤ s := hds
  have hx1 : x ≤ 1 := by linarith
  have hxlt : x < 1 := by linarith
  have hs0 : (3 : ℝ) ≤ s := by exact_mod_cast hs
  have hgs : (g : ℝ) ≤ s := by exact_mod_cast hg
  change mj ((1 + C φ * X) * (∏ i, (1 - X ^ d i)) * PowerSeries.mk 1) x K ≤ _ ∧
    (_ → mj ((1 + C φ * X) * (∏ i, (1 - X ^ d i)) * PowerSeries.mk 1) x K ≤ _ ∧
      (_ → mj ((1 + C φ * X) * (∏ i, (1 - X ^ d i)) * PowerSeries.mk 1) x K ≤ _))
  have hmul3 : ∀ A B D : PowerSeries ℝ, mj (A * B * D) x K ≤ mj A x K * mj B x K * mj D x K := by
    intro A B D
    exact (mj_mul _ _ hx0 K).trans (mul_le_mul_of_nonneg_right (mj_mul _ _ hx0 K) (mj_nonneg _ hx0 K))
  refine ⟨?_, ?_⟩
  · -- crude bound
    have h1 : mj (1 + C φ * X) x K ≤ Real.exp (s * x) := by
      refine (mj_lin φ hx0 K).trans ?_
      have : |φ| ≤ s := by
        rw [abs_le]
        constructor <;> linarith [hφ.1, hφ.2]
      have := Real.add_one_le_exp (s * x)
      nlinarith
    have h2 : mj (∏ i, (1 - X ^ d i)) x K ≤ Real.exp (s * x) := by
      refine (eu_prod_bound g d hd hx0 hx1 K Finset.univ 1 le_rfl (fun i _ => hd i)).trans ?_
      rw [Finset.card_univ, Fintype.card_fin, pow_one]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hgs hx0)
    have h3 : mj (PowerSeries.mk 1) x K ≤ Real.exp 1 := by
      refine (mj_geom hx0 hxlt K).trans ?_
      have he := Real.exp_one_gt_d9
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    calc _ ≤ mj (1 + C φ * X) x K * mj (∏ i, (1 - X ^ d i)) x K * mj (PowerSeries.mk 1) x K := hmul3 _ _ _
      _ ≤ Real.exp (s * x) * Real.exp (s * x) * Real.exp 1 := by
          apply mul_le_mul (mul_le_mul h1 h2 (mj_nonneg _ hx0 K) (Real.exp_pos _).le) h3
            (mj_nonneg _ hx0 K) (by positivity)
      _ = Real.exp (2 * s * x + 1) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      _ ≤ Real.exp (2 * s) := Real.exp_le_exp.mpr (by nlinarith)
  · intro hφr
    set r := (Finset.univ.filter fun i => d i = 1).card with hr
    set T' := Finset.univ.filter fun i => ¬ d i = 1 with hT'
    have hT'2 : ∀ i ∈ T', 2 ≤ d i := by
      intro i hi
      rw [hT', Finset.mem_filter] at hi
      have := hd i
      omega
    have hT'card : (T'.card : ℝ) ≤ s := by
      have : T'.card ≤ g := by
        calc T'.card ≤ (Finset.univ : Finset (Fin g)).card := Finset.card_le_card (Finset.filter_subset _ _)
          _ = g := by simp
      exact_mod_cast this.trans hg
    have hrg : r ≤ g := by
      calc r ≤ (Finset.univ : Finset (Fin g)).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = g := by simp
    have hP : (∏ i, (1 - X ^ d i) : PowerSeries ℝ) = (1 - X) ^ r * ∏ i ∈ T', (1 - X ^ d i) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => d i = 1)]
      congr 1
      rw [hr, ← Finset.prod_const]
      apply Finset.prod_congr rfl
      intro i hi
      rw [(Finset.mem_filter.mp hi).2, pow_one]
    have hP1 : mj (∏ i ∈ T', (1 - X ^ d i)) x K ≤ Real.exp (s * x) := by
      refine (eu_prod_bound g d hd hx0 hx1 K T' 1 le_rfl (fun i _ => hd i)).trans ?_
      rw [pow_one]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hT'card hx0)
    have hP2 : mj (∏ i ∈ T', (1 - X ^ d i)) x K ≤ Real.exp (s ^ 2 * x ^ 2) := by
      refine (eu_prod_bound g d hd hx0 hx1 K T' 2 (by norm_num) hT'2).trans ?_
      apply Real.exp_le_exp.mpr
      have : (T'.card : ℝ) ≤ s ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right this (by positivity)
    rcases Nat.eq_zero_or_pos r with hr0 | hr0
    · -- r = 0: H = P'
      have hφ1 : φ = -1 := by rw [hφr, hr0]; simp
      have hH : (1 + C φ * X) * (∏ i, (1 - X ^ d i)) * PowerSeries.mk 1 = ∏ i ∈ T', (1 - X ^ d i) := by
        rw [hP, hr0, pow_zero, one_mul, hφ1, map_neg, map_one, neg_one_mul, ← sub_eq_add_neg]
        rw [show ((1 - X : PowerSeries ℝ) * ∏ i ∈ T', (1 - X ^ d i)) * PowerSeries.mk 1 =
            (∏ i ∈ T', (1 - X ^ d i)) * ((1 - X) * PowerSeries.mk 1) by ring, eu_one_sub_X_mul_mk, mul_one]
      rw [hH]
      refine ⟨hP1.trans (Real.exp_le_exp.mpr ?_), fun _ => hP2.trans (Real.exp_le_exp.mpr ?_)⟩
      · nlinarith
      · nlinarith [sq_nonneg x, sq_nonneg (s : ℝ)]
    · -- r = u + 1: H = G_u · P'
      obtain ⟨u, hu⟩ : ∃ u, r = u + 1 := ⟨r - 1, by omega⟩
      rw [hu] at hP hφr hrg
      have hφu : φ = (u : ℝ) := by rw [hφr]; push_cast; ring
      have hus : (u : ℝ) ≤ s := by
        have : u ≤ s := by omega
        exact_mod_cast this
      have hH : (1 + C φ * X) * (∏ i, (1 - X ^ d i)) * PowerSeries.mk 1 =
          ((1 + C (u : ℝ) * X) * (1 - X) ^ u) * ∏ i ∈ T', (1 - X ^ d i) := by
        rw [hP, hφu]
        rw [show (1 + C (u : ℝ) * X) * ((1 - X : PowerSeries ℝ) ^ (u + 1) * ∏ i ∈ T', (1 - X ^ d i)) *
            PowerSeries.mk 1 = ((1 + C (u : ℝ) * X) * (1 - X) ^ u) * (∏ i ∈ T', (1 - X ^ d i)) *
            ((1 - X) * PowerSeries.mk 1) by ring, eu_one_sub_X_mul_mk, mul_one]
      rw [hH]
      have hG1 : mj ((1 + C (u : ℝ) * X) * (1 - X) ^ u) x K ≤ Real.exp (2 * s * x) := by
        calc mj ((1 + C (u : ℝ) * X) * (1 - X) ^ u) x K
            ≤ mj (1 + C (u : ℝ) * X) x K * mj ((1 - X) ^ u) x K := mj_mul _ _ hx0 K
          _ ≤ (1 + (u : ℝ) * x) * (1 + x) ^ u := by
              apply mul_le_mul _ _ (mj_nonneg _ hx0 K) (by positivity)
              · have := mj_lin (u : ℝ) hx0 K
                rwa [abs_of_nonneg (Nat.cast_nonneg u)] at this
              · refine (mj_pow _ hx0 K u).trans ?_
                apply pow_le_pow_left₀ (mj_nonneg _ hx0 K)
                have := mj_binom 1 le_rfl hx0 K
                rwa [pow_one, pow_one] at this
          _ ≤ Real.exp ((u : ℝ) * x) * Real.exp ((u : ℝ) * x) := by
              apply mul_le_mul _ _ (by positivity) (Real.exp_pos _).le
              · have := Real.add_one_le_exp ((u : ℝ) * x)
                linarith
              · calc (1 + x) ^ u ≤ Real.exp x ^ u := by
                      apply pow_le_pow_left₀ (by linarith)
                      have := Real.add_one_le_exp x
                      linarith
                  _ = Real.exp ((u : ℝ) * x) := by rw [← Real.exp_nat_mul]
          _ = Real.exp (2 * u * x) := by rw [← Real.exp_add]; ring_nf
          _ ≤ Real.exp (2 * s * x) := Real.exp_le_exp.mpr (by nlinarith)
      refine ⟨?_, fun hsx => ?_⟩
      · calc _ ≤ mj ((1 + C (u : ℝ) * X) * (1 - X) ^ u) x K * mj (∏ i ∈ T', (1 - X ^ d i)) x K :=
              mj_mul _ _ hx0 K
          _ ≤ Real.exp (2 * s * x) * Real.exp (s * x) :=
              mul_le_mul hG1 hP1 (mj_nonneg _ hx0 K) (Real.exp_pos _).le
          _ = Real.exp (3 * s * x) := by rw [← Real.exp_add]; ring_nf
      · have hux : (u : ℝ) * x ≤ 1 / 2 := by nlinarith
        have hG2 : mj ((1 + C (u : ℝ) * X) * (1 - X) ^ u) x K ≤ Real.exp (4 * s ^ 2 * x ^ 2) := by
          refine (mj_G u hx0 hux K).trans ?_
          have h1 := Real.add_one_le_exp (4 * ((u : ℝ) * x) ^ 2)
          have h2 : 4 * ((u : ℝ) * x) ^ 2 ≤ 4 * s ^ 2 * x ^ 2 := by
            have : ((u : ℝ) * x) ^ 2 ≤ ((s : ℝ) * x) ^ 2 := by
              apply pow_le_pow_left₀ (by positivity)
              exact mul_le_mul_of_nonneg_right hus hx0
            nlinarith
          calc 1 + 4 * ((u : ℝ) * x) ^ 2 ≤ Real.exp (4 * ((u : ℝ) * x) ^ 2) := by linarith
            _ ≤ Real.exp (4 * s ^ 2 * x ^ 2) := Real.exp_le_exp.mpr h2
        calc _ ≤ mj ((1 + C (u : ℝ) * X) * (1 - X) ^ u) x K * mj (∏ i ∈ T', (1 - X ^ d i)) x K :=
              mj_mul _ _ hx0 K
          _ ≤ Real.exp (4 * s ^ 2 * x ^ 2) * Real.exp (s ^ 2 * x ^ 2) :=
              mul_le_mul hG2 hP2 (mj_nonneg _ hx0 K) (Real.exp_pos _).le
          _ = Real.exp (5 * s ^ 2 * x ^ 2) := by rw [← Real.exp_add]; ring_nf
