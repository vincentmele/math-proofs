import Mathlib
import Definitions.Def_ABCarmichael
import Theorems.Thm_HughesCSP_Paper_thm3_cramer
import Theorems.Thm_ABCarmichael_p186l_cramer_dyadic
open Real Filter
open scoped Topology

/-- indicator (as a complex function) of `y`-smooth numbers -/
noncomputable def p186l_smoothF (y : ℝ) (m : ℕ) : ℂ :=
  if ∀ q ∈ m.primeFactors, (q : ℝ) ≤ y then 1 else 0

lemma p186l_smoothF_multD (y : ℝ) : HughesCSP.Mob.MultD (p186l_smoothF y) := by
  refine ⟨by simp [p186l_smoothF], ?_, ?_⟩
  · intro m n hmn
    by_cases hm : m = 0
    · subst hm
      have : n = 1 := by simpa using hmn
      subst this
      simp [p186l_smoothF]
    by_cases hn : n = 0
    · subst hn
      have : m = 1 := by simpa using hmn
      subst this
      simp [p186l_smoothF]
    unfold p186l_smoothF
    rw [Nat.primeFactors_mul hm hn]
    have hu : (∀ q ∈ m.primeFactors ∪ n.primeFactors, (q : ℝ) ≤ y) ↔
        ((∀ q ∈ m.primeFactors, (q : ℝ) ≤ y) ∧ ∀ q ∈ n.primeFactors, (q : ℝ) ≤ y) := by
      constructor
      · intro h
        exact ⟨fun q hq => h q (Finset.mem_union_left _ hq), fun q hq => h q (Finset.mem_union_right _ hq)⟩
      · rintro ⟨h1, h2⟩ q hq
        rcases Finset.mem_union.1 hq with h | h
        · exact h1 q h
        · exact h2 q h
    simp only [hu]
    split_ifs <;> first | (exfalso; tauto) | simp
  · intro n
    unfold p186l_smoothF
    split_ifs <;> simp

/-- the real-valued test function -/
noncomputable def p186l_g (a : ℤ) (y : ℝ) (n : ℕ) : ℝ :=
  if a < (n : ℤ) ∧ ∀ q ∈ ((n : ℤ) - a).toNat.primeFactors, (q : ℝ) ≤ y then (1 : ℝ) else 0

lemma p186l_atInt (a : ℤ) (y : ℝ) (n : ℕ) :
    HughesCSP.Mob.atInt (p186l_smoothF y) (((1 : ℕ) : ℤ) * (n : ℤ) + (-a)) = ((p186l_g a y n : ℝ) : ℂ) := by
  have h : ((1 : ℕ) : ℤ) * (n : ℤ) + (-a) = (n : ℤ) - a := by simp; ring
  rw [h]
  unfold HughesCSP.Mob.atInt p186l_g p186l_smoothF
  by_cases h1 : 0 < (n : ℤ) - a
  · have h2 : a < (n : ℤ) := by omega
    simp only [h1, if_true, h2, true_and]
    split_ifs <;> first | (exfalso; tauto) | simp
  · have h2 : ¬ a < (n : ℤ) := by omega
    simp [h1, h2]

/-- splitting `[1, 2x]` into `(x, 2x]` and `[1, x]` -/
lemma p186l_split (F : ℕ → ℝ) (x : ℝ) (hx : 0 ≤ x) :
    ∑ n ∈ Finset.Icc 1 ⌊2 * x⌋₊, F n =
      ∑ n ∈ (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun n : ℕ => x < (n : ℝ)), F n +
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, F n := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 ⌊2 * x⌋₊) (fun n : ℕ => x < (n : ℝ))]
  congr 1
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc, not_lt]
  constructor
  · rintro ⟨⟨h1, _⟩, h3⟩
    exact ⟨h1, Nat.le_floor h3⟩
  · rintro ⟨h1, h2⟩
    have h3 : (n : ℝ) ≤ x := (Nat.le_floor_iff hx).1 h2
    exact ⟨⟨h1, Nat.le_floor (by linarith)⟩, h3⟩

/-- the prime side on `(x, 2x]` is at most `log (2x)` times the count -/
lemma p186l_count_bound (a : ℤ) (β x : ℝ) (hx : 1 ≤ x) (hax : (a : ℝ) ≤ x) :
    ∑ n ∈ (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun n : ℕ => x < (n : ℝ)),
        (if n.Prime then Real.log (n : ℝ) * p186l_g a (x ^ β) n else 0) ≤
      Real.log (2 * x) *
        ({p : ℕ | p.Prime ∧ x < p ∧ (p : ℝ) ≤ 2 * x ∧
          ∀ q ∈ ((p : ℤ) - a).natAbs.primeFactors, (q : ℝ) ≤ x ^ β}.ncard : ℝ) := by
  classical
  set D := (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun n : ℕ => x < (n : ℝ)) with hD
  set T := D.filter (fun p : ℕ => p.Prime ∧
      ∀ q ∈ ((p : ℤ) - a).natAbs.primeFactors, (q : ℝ) ≤ x ^ β) with hT
  have hx0 : 0 ≤ x := by linarith
  have hset : {p : ℕ | p.Prime ∧ x < p ∧ (p : ℝ) ≤ 2 * x ∧
      ∀ q ∈ ((p : ℤ) - a).natAbs.primeFactors, (q : ℝ) ≤ x ^ β} = ↑T := by
    ext p
    simp only [Set.mem_setOf_eq, hT, hD, Finset.coe_filter, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨⟨⟨h1.one_lt.le, Nat.le_floor h3⟩, h2⟩, h1, h4⟩
    · rintro ⟨⟨⟨_, h2⟩, h3⟩, h4, h5⟩
      exact ⟨h4, h3, (Nat.le_floor_iff (by linarith)).1 h2, h5⟩
  rw [hset, Set.ncard_coe_finset]
  have hlog2 : 0 ≤ Real.log (2 * x) := Real.log_nonneg (by linarith)
  have hterm : ∀ n ∈ D, (if n.Prime then Real.log (n : ℝ) * p186l_g a (x ^ β) n else 0) ≤
      if n ∈ T then Real.log (2 * x) else 0 := by
    intro n hn
    have hn' := Finset.mem_filter.1 hn
    have hn1 := Finset.mem_Icc.1 hn'.1
    have hnx : x < (n : ℝ) := hn'.2
    have hn2 : (n : ℝ) ≤ 2 * x := (Nat.le_floor_iff (by linarith)).1 hn1.2
    have hlogn : Real.log (n : ℝ) ≤ Real.log (2 * x) := Real.log_le_log (by linarith) hn2
    have hlogn0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1.1)
    by_cases hp : n.Prime
    · rw [if_pos hp]
      unfold p186l_g
      by_cases hc : a < (n : ℤ) ∧ ∀ q ∈ ((n : ℤ) - a).toNat.primeFactors, (q : ℝ) ≤ x ^ β
      · rw [if_pos hc, mul_one]
        have hnat : ((n : ℤ) - a).natAbs = ((n : ℤ) - a).toNat := by
          have := hc.1; omega
        have hT' : n ∈ T := by
          rw [hT, Finset.mem_filter]
          refine ⟨hn, hp, ?_⟩
          rw [hnat]; exact hc.2
        rw [if_pos hT']; exact hlogn
      · rw [if_neg hc, mul_zero]
        split_ifs <;> linarith
    · rw [if_neg hp]
      split_ifs <;> linarith
  calc ∑ n ∈ D, (if n.Prime then Real.log (n : ℝ) * p186l_g a (x ^ β) n else 0)
      ≤ ∑ n ∈ D, (if n ∈ T then Real.log (2 * x) else 0) := Finset.sum_le_sum hterm
    _ = Real.log (2 * x) * (T.card : ℝ) := by
      rw [← Finset.sum_filter]
      have : D.filter (fun n => n ∈ T) = T := by
        ext n; simp only [Finset.mem_filter, hT]; tauto
      rw [this, Finset.sum_const, nsmul_eq_mul]; ring

/-- the width conditions of Hughes's Theorem 3 at `x` and at `2x` -/
lemma p186l_width (B0 x : ℝ) (hx : 0 < x) (hL2 : 2 ≤ Real.log x)
    (hL4 : (4 * (2 * max B0 1)) ^ 4 ≤ Real.log x) :
    Real.log x ^ B0 ≤ Real.log x ^ (2 * max B0 1) ∧
    Real.log (2 * x) ^ B0 ≤ Real.log x ^ (2 * max B0 1) ∧
    Real.log x ^ (2 * max B0 1) ≤ Real.exp (Real.log x ^ (1 / 2 : ℝ)) ∧
    Real.log x ^ (2 * max B0 1) ≤ Real.exp (Real.log (2 * x) ^ (1 / 2 : ℝ)) := by
  set B1 : ℝ := max B0 1 with hB1
  set B : ℝ := 2 * B1 with hB
  have hB1one : 1 ≤ B1 := le_max_right _ _
  set L := Real.log x with hLdef
  set L2 := Real.log (2 * x) with hL2def
  have hLpos : 0 < L := by linarith
  have hL2eq : L2 = Real.log 2 + L := by
    rw [hL2def, Real.log_mul (by norm_num) hx.ne']
  have hlog2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLL2 : L ≤ L2 := by linarith
  have hL2sq : L2 ≤ L ^ (2 : ℝ) := by
    rw [Real.rpow_two, hL2eq]
    have : L ≤ L * (L - 1) := by
      have h1 : 1 ≤ L - 1 := by linarith
      calc L = L * 1 := (mul_one L).symm
        _ ≤ L * (L - 1) := mul_le_mul_of_nonneg_left h1 hLpos.le
    have e : L ^ 2 = L + L * (L - 1) := by ring
    rw [e]; linarith
  have hwlow1 : L ^ B0 ≤ L ^ B := by
    have h1 : L ^ B0 ≤ L ^ B1 := Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left _ _)
    have h2 : L ^ B1 ≤ L ^ B := Real.rpow_le_rpow_of_exponent_le (by linarith) (by rw [hB]; linarith)
    exact h1.trans h2
  have hwlow2 : L2 ^ B0 ≤ L ^ B := by
    have h1 : L2 ^ B0 ≤ L2 ^ B1 :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left _ _)
    have h2 : L2 ^ B1 ≤ (L ^ (2 : ℝ)) ^ B1 :=
      Real.rpow_le_rpow (by linarith) hL2sq (by linarith)
    have h3 : (L ^ (2 : ℝ)) ^ B1 = L ^ B := by
      rw [← Real.rpow_mul hLpos.le, hB]
    rw [← h3]; exact h1.trans h2
  have hwup1 : L ^ B ≤ Real.exp (L ^ (1 / 2 : ℝ)) := by
    rw [Real.rpow_def_of_pos hLpos]
    apply Real.exp_le_exp.2
    have h1 : Real.log L ≤ L ^ (1 / 4 : ℝ) / (1 / 4) := Real.log_le_rpow_div hLpos.le (by norm_num)
    have h2 : (4 * B) ≤ L ^ (1 / 4 : ℝ) := by
      have : ((4 * B) ^ 4) ^ (1 / 4 : ℝ) ≤ L ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hL4 (by norm_num)
      have e : ((4 * B) ^ 4) ^ (1 / 4 : ℝ) = 4 * B := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
      rwa [e] at this
    have h3 : L ^ (1 / 2 : ℝ) = L ^ (1 / 4 : ℝ) * L ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hLpos]; norm_num
    rw [h3]
    have h4 : 0 ≤ L ^ (1 / 4 : ℝ) := by positivity
    have hB0' : 0 ≤ B := by linarith
    calc Real.log L * B ≤ (L ^ (1 / 4 : ℝ) / (1 / 4)) * B := mul_le_mul_of_nonneg_right h1 hB0'
      _ = L ^ (1 / 4 : ℝ) * (4 * B) := by ring
      _ ≤ L ^ (1 / 4 : ℝ) * L ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left h2 h4
  have hwup2 : L ^ B ≤ Real.exp (L2 ^ (1 / 2 : ℝ)) := by
    refine hwup1.trans (Real.exp_le_exp.2 ?_)
    exact Real.rpow_le_rpow hLpos.le hLL2 (by norm_num)
  exact ⟨hwlow1, hwlow2, hwup1, hwup2⟩

/-- Hughes's Theorem 3 at one point, in real form -/
lemma p186l_key (a : ℤ) (y w X E : ℝ)
    (hthm : ‖∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
              ((Real.log (p : ℝ) : ℝ) : ℂ) * HughesCSP.Mob.atInt (p186l_smoothF y) (((1 : ℕ) : ℤ) * (p : ℤ) + (-a)) -
            ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ((HughesCSP.Cof2.Lw w n : ℝ) : ℂ) *
              HughesCSP.Mob.atInt (p186l_smoothF y) (((1 : ℕ) : ℤ) * (n : ℤ) + (-a))‖ ≤ E) :
    |∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime, Real.log (p : ℝ) * p186l_g a y p -
        ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, HughesCSP.Cof2.Lw w n * p186l_g a y n| ≤ E := by
  have hconv1 : ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
      ((Real.log (p : ℝ) : ℝ) : ℂ) *
        HughesCSP.Mob.atInt (p186l_smoothF y) (((1 : ℕ) : ℤ) * (p : ℤ) + (-a)) =
      (((∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
        Real.log (p : ℝ) * p186l_g a y p : ℝ)) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [p186l_atInt, Complex.ofReal_mul]
  have hconv2 : ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ((HughesCSP.Cof2.Lw w n : ℝ) : ℂ) *
        HughesCSP.Mob.atInt (p186l_smoothF y) (((1 : ℕ) : ℤ) * (n : ℤ) + (-a)) =
      (((∑ n ∈ Finset.Icc 1 ⌊X⌋₊, HughesCSP.Cof2.Lw w n * p186l_g a y n : ℝ)) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [p186l_atInt, Complex.ofReal_mul]
  rw [hconv1, hconv2, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hthm
  exact hthm

/-- the two error terms together -/
lemma p186l_err (C c x L L2 e : ℝ) (hx : 0 < x) (hL : 0 < L) (hLL2 : L ≤ L2) (he : e ≤ 0)
    (he5 : 3 * (|C| + 1) * L ^ e ≤ c / 2) :
    C * x * L ^ e + C * (2 * x) * L2 ^ e ≤ c / 2 * x := by
  have hL2 : 0 < L2 := by linarith
  have hE1 : 0 ≤ L ^ e := Real.rpow_nonneg hL.le _
  have hE2 : L2 ^ e ≤ L ^ e := Real.rpow_le_rpow_of_nonpos hL hLL2 he
  have hE2' : 0 ≤ L2 ^ e := Real.rpow_nonneg hL2.le _
  have hC : C ≤ |C| + 1 := by linarith [le_abs_self C]
  have hC0 : 0 ≤ |C| + 1 := by positivity
  have t1 : 0 ≤ x * L ^ e := mul_nonneg hx.le hE1
  have t2 : 0 ≤ (2 * x) * L2 ^ e := mul_nonneg (by linarith) hE2'
  have t21 : (2 * x) * L2 ^ e ≤ 2 * (x * L ^ e) := by
    have := mul_le_mul_of_nonneg_left hE2 (by linarith : (0:ℝ) ≤ 2 * x)
    linarith
  have h1 : C * x * L ^ e ≤ (|C| + 1) * (x * L ^ e) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hC t1
  have h2 : C * (2 * x) * L2 ^ e ≤ (|C| + 1) * (2 * (x * L ^ e)) := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_right hC t2).trans (mul_le_mul_of_nonneg_left t21 hC0)
  have h3 : (|C| + 1) * (x * L ^ e) + (|C| + 1) * (2 * (x * L ^ e)) =
      (3 * (|C| + 1) * L ^ e) * x := by ring
  have h4 : (3 * (|C| + 1) * L ^ e) * x ≤ c / 2 * x := mul_le_mul_of_nonneg_right he5 hx.le
  linarith

theorem solution (a : ℤ) (ha : 0 < a) (β : ℝ) (hβ : ABCarmichael.lichtmanExp < β) :
    ∃ C c₀ x₀ : ℝ, 1 ≤ C ∧ 0 < c₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      c₀ * x / (Real.log x) ^ C ≤
        ({p : ℕ | p.Prime ∧ x < p ∧ (p : ℝ) ≤ 2 * x ∧
          ∀ q ∈ ((p : ℤ) - a).natAbs.primeFactors, (q : ℝ) ≤ x ^ β}.ncard : ℝ) := by
  have hlich : 0 < ABCarmichael.lichtmanExp := by unfold ABCarmichael.lichtmanExp; positivity
  have hβ0 : 0 < β := by linarith
  have ha0 : a ≠ 0 := ha.ne'
  obtain ⟨B0, hB0⟩ := HughesCSP.Paper.thm3_cramer
  obtain ⟨C, x0, hC⟩ := hB0 (1 / 4) 1 (-a) (by norm_num) (by norm_num) le_rfl (neg_ne_zero.2 ha0)
  have hBone : 1 ≤ 2 * max B0 1 := by have := le_max_right B0 1; linarith
  obtain ⟨c, x1, hc, hcl⟩ := ABCarmichael.p186l_cramer_dyadic a β hβ0 (2 * max B0 1) hBone
  have hlogtop : Tendsto (fun x : ℝ => Real.log x) atTop atTop := Real.tendsto_log_atTop
  have hpow : Tendsto (fun x : ℝ => Real.log x ^ (-(1 / 2 : ℝ) + 1 / 4)) atTop (𝓝 0) := by
    have : (-(1 / 2 : ℝ) + 1 / 4) = -(1 / 4 : ℝ) := by norm_num
    rw [this]
    exact (tendsto_rpow_neg_atTop (by norm_num)).comp hlogtop
  have e5 : ∀ᶠ x : ℝ in atTop, 3 * (|C| + 1) * Real.log x ^ (-(1 / 2 : ℝ) + 1 / 4) ≤ c / 2 := by
    have h := (hpow.const_mul (3 * (|C| + 1)))
    simp only [mul_zero] at h
    exact h.eventually (ge_mem_nhds (by linarith))
  have e1 : ∀ᶠ x : ℝ in atTop, x0 ≤ x := eventually_ge_atTop _
  have e2 : ∀ᶠ x : ℝ in atTop, x1 ≤ x := eventually_ge_atTop _
  have e3 : ∀ᶠ x : ℝ in atTop, max 2 ((4 * (2 * max B0 1)) ^ 4) ≤ Real.log x :=
    hlogtop.eventually_ge_atTop _
  have e7 : ∀ᶠ x : ℝ in atTop, max 1 (a : ℝ) ≤ x := eventually_ge_atTop _
  obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.1 (e1.and (e2.and (e3.and (e5.and e7))))
  refine ⟨1, c / 4, X0, le_rfl, by positivity, ?_⟩
  intro x hx
  obtain ⟨hx0, hx1, hL, he5, hx7⟩ := hX0 x hx
  have hL2 : 2 ≤ Real.log x := (le_max_left _ _).trans hL
  have hL4 : (4 * (2 * max B0 1)) ^ 4 ≤ Real.log x := (le_max_right _ _).trans hL
  have hxone : 1 ≤ x := (le_max_left _ _).trans hx7
  have hax : (a : ℝ) ≤ x := (le_max_right _ _).trans hx7
  have hLpos : 0 < Real.log x := by linarith
  have hxpos : 0 < x := by linarith
  obtain ⟨hwlow1, hwlow2, hwup1, hwup2⟩ := p186l_width B0 x hxpos hL2 hL4
  have hk1 := p186l_key a (x ^ β) (Real.log x ^ (2 * max B0 1)) x _
    (hC x hx0 (p186l_smoothF (x ^ β)) _ (p186l_smoothF_multD _) hwlow1 hwup1)
  have hk2 := p186l_key a (x ^ β) (Real.log x ^ (2 * max B0 1)) (2 * x) _
    (hC (2 * x) (by linarith) (p186l_smoothF (x ^ β)) _ (p186l_smoothF_multD _) hwlow2 hwup2)
  have hcr := hcl x hx1
  have hsplitN := p186l_split
    (fun n => HughesCSP.Cof2.Lw (Real.log x ^ (2 * max B0 1)) n * p186l_g a (x ^ β) n) x hxpos.le
  have hsplitP := p186l_split
    (fun n => if n.Prime then Real.log (n : ℝ) * p186l_g a (x ^ β) n else 0) x hxpos.le
  beta_reduce at hsplitN hsplitP
  have hP2 : ∑ p ∈ (Finset.Icc 1 ⌊2 * x⌋₊).filter Nat.Prime, Real.log (p : ℝ) * p186l_g a (x ^ β) p =
      ∑ n ∈ Finset.Icc 1 ⌊2 * x⌋₊, (if n.Prime then Real.log (n : ℝ) * p186l_g a (x ^ β) n else 0) :=
    Finset.sum_filter _ _
  have hP1 : ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log (p : ℝ) * p186l_g a (x ^ β) p =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (if n.Prime then Real.log (n : ℝ) * p186l_g a (x ^ β) n else 0) :=
    Finset.sum_filter _ _
  have hE := p186l_err C c x (Real.log x) (Real.log (2 * x)) (-(1 / 2 : ℝ) + 1 / 4) hxpos hLpos
    (Real.log_le_log hxpos (by linarith)) (by norm_num) he5
  have hcrg : c * x ≤ ∑ n ∈ (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun n : ℕ => x < (n : ℝ)),
      HughesCSP.Cof2.Lw (Real.log x ^ (2 * max B0 1)) n * p186l_g a (x ^ β) n := hcr
  have hk1' := (abs_le.1 hk1)
  have hk2' := (abs_le.1 hk2)
  set Np := ∑ n ∈ (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun n : ℕ => x < (n : ℝ)),
      (if n.Prime then Real.log (n : ℝ) * p186l_g a (x ^ β) n else 0) with hNp
  have hNp_ge : c / 2 * x ≤ Np := by linarith
  have hcount := p186l_count_bound a β x hxone hax
  rw [← hNp] at hcount
  set N : ℝ := ({p : ℕ | p.Prime ∧ x < p ∧ (p : ℝ) ≤ 2 * x ∧
      ∀ q ∈ ((p : ℤ) - a).natAbs.primeFactors, (q : ℝ) ≤ x ^ β}.ncard : ℝ) with hN
  have hN0 : 0 ≤ N := by positivity
  have hL2le : Real.log (2 * x) ≤ 2 * Real.log x := by
    rw [Real.log_mul (by norm_num) hxpos.ne']
    have := Real.log_two_lt_d9; linarith
  have h1 : c / 2 * x ≤ Real.log (2 * x) * N := hNp_ge.trans hcount
  have h2 : c / 2 * x ≤ 2 * Real.log x * N := h1.trans (mul_le_mul_of_nonneg_right hL2le hN0)
  rw [Real.rpow_one, div_le_iff₀ hLpos]
  linarith
