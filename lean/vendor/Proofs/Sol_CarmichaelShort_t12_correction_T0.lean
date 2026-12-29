/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `CarmichaelShort.t12_correction_T0`, Prove2Me theorem ca6e2b96-8bea-52c7-bd4f-13df46260c7e
  https://prove2.me/theorems/ca6e2b96-8bea-52c7-bd4f-13df46260c7e
Submission 4fb42eb1-41e1-4161-a7db-85d98c264e3b by vincentmele,
  submitted 2026-12-23 05:12 UTC, accepted 2026-12-23 05:13 UTC.
Statement by vincentmele, published 2026-12-23 04:57 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 05:13 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_CarmichaelShort_t12_correction_T0`;
  13 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_FCG_NumberTheory_Carmichael
import Definitions.Def_CarmichaelShort
import Theorems.Thm_ABCarmichael_few_exceptional
import Theorems.Thm_ACarmichael_correction_selection
import Theorems.Thm_CarmichaelShort_t12_prime_char_interval
import Theorems.Thm_CarmichaelShort_t12_primes_in_window
set_option autoImplicit false

open Real Filter
open scoped Topology
open CarmichaelShort



/-- `ABCarmichael.few_exceptional` (mission 1, c1dc6cd0, Proved, private). -/
private def FewExceptionalStatement : Prop :=
  ABCarmichael.GRHStatement →
    ∃ C₁ X₀ : ℝ, 1 ≤ C₁ ∧ ∀ X : ℝ, X₀ ≤ X →
    ∀ k₀ : ℕ, 1 ≤ k₀ → ∀ A : Set (ZMod k₀), A.Nonempty → (∀ t ∈ A, IsUnit t) →
    ∀ P : Finset ℕ, (∀ p ∈ P, ABCarmichael.IsAdmissible k₀ A p ∧ Real.sqrt X < p ∧ (p : ℝ) ≤ X) →
    ∀ D η : ℝ, X ≤ D → 0 < η → η ≤ 1 / 3 →
    10 ^ 4 * C₁ * (Nat.totient k₀ : ℝ) *
        (Real.sqrt X * (Real.log X) ^ 2 * Real.log (3 * D * k₀)) ≤ η ^ 2 * P.card →
    ((ABCarmichael.exceptionalChars P D η).ncard : ℝ) ≤ 15 * X / (η ^ 2 * P.card * Real.log X)

/-- `ACarmichael.correction_selection` (Proved, public). -/
private def SelectionStatement : Prop :=
  ∀ (A : Finset ℕ), 0 < A.card → ∀ (𝒳 : Finset (ℕ → ℂ)) (s : ℤ) (c : ℝ) (k : ℕ),
    (∀ f ∈ 𝒳, ∑ q ∈ A, ‖(1 + f q) / 2‖ ^ 2 ≤ c * A.card) →
    8 * (𝒳.card : ℝ) * Real.sqrt c ^ k + 2 * (k : ℝ) ^ 2 / A.card < 1 →
    ∃ Q : Finset ℕ, Q ⊆ A ∧ Q.card = k ∧
      (∀ q ∈ Q, ∀ q' ∈ Q, q ≠ q' → (q : ℤ) ≠ q' + s) ∧
      ∑ f ∈ 𝒳, ∏ q ∈ Q, ‖(1 + f q) / 2‖ < 1 / 8

/-- Conclusion of piece C. -/
private def CorrT0Statement : Prop :=
    ∃ C₁ X₀ : ℝ, 1 ≤ C₁ ∧ ∀ X : ℝ, X₀ ≤ X →
    ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ X / 3 < p ∧ (p : ℝ) ≤ X) →
    ∀ D η : ℝ, X ≤ D → 0 < η → η ≤ 1 / 3 →
    10 ^ 4 * C₁ * (Real.sqrt X * (Real.log X) ^ 2 * Real.log (3 * D)) ≤ η ^ 2 * P.card →
    ∀ (Q₀ : Finset ℕ) (k : ℕ), 1 ≤ k →
    (∀ q ∈ Q₀, q.Prime ∧ 0.55 * X < q ∧ (q : ℝ) < 0.95 * X) →
    1000 * k * (k + Q₀.card) * Real.log X ≤ X →
    8 * (15 * X / (η ^ 2 * P.card * Real.log X)) * (0.77 : ℝ) ^ k ≤ 1 / 2 →
    ∃ qs : Fin k → ℕ, Function.Injective qs ∧
      (∀ j, (qs j).Prime ∧ 0.55 * X < qs j ∧ (qs j : ℝ) < 0.95 * X ∧ qs j ∉ Q₀) ∧
      ∀ S : Finset (Σ f : ℕ, DirichletCharacter ℂ f),
        (∀ χ ∈ S, IsPrimCond D χ ∧ χ.1 ≠ 1 ∧ η * P.card ≤ ‖∑ p ∈ P, χ.2 (p : ZMod χ.1)‖) →
        ∑ χ ∈ S, ∏ j, ‖(1 + χ.2 (qs j : ZMod χ.1)) / 2‖ < 1 / 8

/-! helper lemmas -/

private theorem t12c_prim_inj (f₁ f₂ : ℕ) [NeZero f₁] [NeZero f₂] (χ₁ : DirichletCharacter ℂ f₁)
    (χ₂ : DirichletCharacter ℂ f₂) (h1 : χ₁.IsPrimitive) (h2 : χ₂.IsPrimitive)
    (h : ∀ n : ℕ, χ₁ (n : ZMod f₁) = χ₂ (n : ZMod f₂)) :
    (⟨f₁, χ₁⟩ : Σ f : ℕ, DirichletCharacter ℂ f) = ⟨f₂, χ₂⟩ := by
  have hf : f₁ = f₂ := by
    haveI : NeZero (Nat.lcm f₁ f₂) := ⟨Nat.lcm_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
    have d1 : f₁ ∣ Nat.lcm f₁ f₂ := Nat.dvd_lcm_left _ _
    have d2 : f₂ ∣ Nat.lcm f₁ f₂ := Nat.dvd_lcm_right _ _
    have e : DirichletCharacter.changeLevel d1 χ₁ = DirichletCharacter.changeLevel d2 χ₂ := by
      refine MulChar.ext' fun a => ?_
      obtain ⟨n, rfl⟩ : ∃ n : ℕ, (n : ZMod (Nat.lcm f₁ f₂)) = a := ⟨a.val, ZMod.natCast_zmod_val a⟩
      by_cases hc : Nat.Coprime n (Nat.lcm f₁ f₂)
      · have hc' : IsCoprime (n : ℤ) ((Nat.lcm f₁ f₂ : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.mpr hc
        have e1 := DirichletCharacter.changeLevel_eq_cast_of_dvd' χ₁ d1 hc'
        have e2 := DirichletCharacter.changeLevel_eq_cast_of_dvd' χ₂ d2 hc'
        simp only [Int.cast_natCast] at e1 e2
        rw [e1, e2, h n]
      · have hu : ¬ IsUnit (n : ZMod (Nat.lcm f₁ f₂)) := by
          rw [ZMod.isUnit_iff_coprime]; exact hc
        rw [MulChar.map_nonunit _ hu, MulChar.map_nonunit _ hu]
    have c1 := DirichletCharacter.conductor_changeLevel χ₁ d1
    have c2 := DirichletCharacter.conductor_changeLevel χ₂ d2
    rw [e, c2] at c1
    have p1 : χ₁.conductor = f₁ := h1
    have p2 : χ₂.conductor = f₂ := h2
    omega
  subst hf
  have : χ₁ = χ₂ := by
    refine MulChar.ext' fun a => ?_
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, (n : ZMod f₁) = a := ⟨a.val, ZMod.natCast_zmod_val a⟩
    exact h n
  rw [this]

private theorem t12c_exc_finite (P : Finset ℕ) (D η : ℝ) :
    (ABCarmichael.exceptionalChars P D η).Finite := by
  have hfin : (⋃ f ∈ (Finset.Icc 1 ⌊D⌋₊ : Finset ℕ),
      Set.range (Sigma.mk f : DirichletCharacter ℂ f → Σ f : ℕ, DirichletCharacter ℂ f)).Finite := by
    refine Set.Finite.biUnion (Finset.finite_toSet _) fun f hf => ?_
    haveI : NeZero f := ⟨by have := (Finset.mem_Icc.mp hf).1; omega⟩
    exact Set.finite_range _
  refine hfin.subset fun x hx => ?_
  obtain ⟨h1, h2, -, -⟩ := hx
  simp only [Set.mem_iUnion, Set.mem_range, Finset.mem_coe, Finset.mem_Icc]
  exact ⟨x.1, ⟨h1, Nat.le_floor h2⟩, x.2, rfl⟩

private theorem t12c_norm_sq (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖(1 + z) / 2‖ ^ 2 ≤ (1 + z.re) / 2 := by
  have h1 : ‖(1 + z) / 2‖ ^ 2 = ((1 + z.re) ^ 2 + z.im ^ 2) / 4 := by
    rw [norm_div, div_pow, Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  have h2 : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
    have := Complex.sq_norm z
    rw [Complex.normSq_apply] at this
    nlinarith [norm_nonneg z]
  rw [h1]
  nlinarith

private theorem t12c_norm_sum_le (s : Finset ℕ) (f : ℕ) [NeZero f] (χ : DirichletCharacter ℂ f) :
    ‖∑ q ∈ s, χ (q : ZMod f)‖ ≤ s.card := by
  refine (norm_sum_le _ _).trans ?_
  calc ∑ q ∈ s, ‖χ (q : ZMod f)‖ ≤ ∑ q ∈ s, (1 : ℝ) :=
        Finset.sum_le_sum fun q _ => DirichletCharacter.norm_le_one χ _
    _ = s.card := by simp


private theorem t12c_logfacts (X : ℝ) (hX4 : (4000000 : ℝ) ≤ X) :
    1 ≤ Real.log X ∧ Real.log X ≤ X / 1000 := by
  have hXpos : 0 < X := by linarith
  have hsqX := Real.sq_sqrt hXpos.le
  have hsq0 := Real.sqrt_nonneg X
  have hsq : 2000 ≤ Real.sqrt X := by
    by_contra h
    push_neg at h
    nlinarith
  refine ⟨?_, ?_⟩
  · rw [Real.le_log_iff_exp_le hXpos]
    have := Real.exp_one_lt_d9
    linarith
  · have h := Real.log_le_rpow_div hXpos.le (show (0:ℝ) < 1/2 by norm_num)
    rw [← Real.sqrt_eq_rpow] at h
    have e : Real.sqrt X / (1/2) = 2 * Real.sqrt X := by ring
    rw [e] at h
    nlinarith [mul_nonneg hsq0 (sub_nonneg.mpr hsq)]

private theorem t12c_charsum (K : ℝ) (hK : 0 < K)
    (hAK : ∀ (M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M), χ ≠ 1 →
      ∀ a b : ℝ, 2 ≤ a → a ≤ b →
        ‖∑ r ∈ (Finset.range (⌊b⌋₊+1)).filter (fun r : ℕ => Nat.Prime r ∧ a < (r:ℝ) ∧ (r:ℝ) ≤ b),
            χ (r : ZMod M)‖ ≤ K * Real.sqrt b * Real.log ((M:ℝ) * b))
    (C₁ X D η t : ℝ) (P : Finset ℕ) (hCK : K ≤ C₁) (hX4 : (4000000 : ℝ) ≤ X) (hXD : X ≤ D)
    (hη2 : η ^ 2 ≤ 1 / 9) (hPX : (P.card : ℝ) ≤ X) (hPpos : (0 : ℝ) < P.card)
    (hH : 10 ^ 4 * C₁ * (Real.sqrt X * (Real.log X) ^ 2 * Real.log (3 * D)) ≤ η ^ 2 * P.card)
    (ht : t = X / Real.log X)
    (W Q₀ A : Finset ℕ)
    (hWmem : ∀ q : ℕ, q ∈ W → q.Prime ∧ 0.55 * X < (q:ℝ) ∧ (q:ℝ) < 0.95 * X)
    (hWmem' : ∀ q : ℕ, q.Prime → 0.55 * X < (q:ℝ) → (q:ℝ) < 0.95 * X → q ∈ W)
    (hQ₀W : Q₀ ⊆ W) (hAdef : A = W \ Q₀)
    (hAc : 0.099 * t ≤ (A.card : ℝ)) (hQ0c : (Q₀.card : ℝ) ≤ t / 1000)
    (f : ℕ) [NeZero f] (χ : DirichletCharacter ℂ f) (hχ1 : χ ≠ 1) (hfD : (f : ℝ) ≤ D) :
    ‖∑ q ∈ A, χ (q : ZMod f)‖ ≤ 0.18 * A.card := by
  classical
  obtain ⟨hL1, hLX⟩ := t12c_logfacts X hX4
  have hXpos : 0 < X := by linarith
  have hsq0 := Real.sqrt_nonneg X
  have hsqX := Real.sq_sqrt hXpos.le
  have hLpos : 0 < Real.log X := by linarith
  have hDpos : 0 < D := by linarith
  have hℓ : 0 < Real.log (3 * D) := Real.log_pos (by linarith)
  have hT : 0 ≤ Real.sqrt X * Real.log X ^ 2 * Real.log (3 * D) :=
    mul_nonneg (mul_nonneg hsq0 (sq_nonneg _)) hℓ.le
  have ht1 : 1000 ≤ t := by
    rw [ht, le_div_iff₀ hLpos]; linarith
  have hCK' : K ≤ C₁ := hCK
  have hf1 : (1 : ℝ) ≤ f := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne f))
  obtain ⟨W', hW'def⟩ : ∃ W' : Finset ℕ, W' = (Finset.range (⌊0.95 * X⌋₊+1)).filter
      (fun r : ℕ => Nat.Prime r ∧ 0.55 * X < (r:ℝ) ∧ (r:ℝ) ≤ 0.95 * X) := ⟨_, rfl⟩
  have hb : ‖∑ r ∈ W', χ (r : ZMod f)‖ ≤
      K * Real.sqrt (0.95 * X) * Real.log ((f:ℝ) * (0.95 * X)) := by
    rw [hW'def]; exact hAK f χ hχ1 (0.55 * X) (0.95 * X) (by linarith) (by linarith)
  have hWW' : W ⊆ W' := fun q hq => by
    obtain ⟨h1, h2, h3⟩ := hWmem q hq
    rw [hW'def, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le (Nat.le_floor h3.le), h1, h2, h3.le⟩
  have hdiff : (W' \ W).card ≤ 1 := by
    rw [Finset.card_le_one]
    have key : ∀ q ∈ W' \ W, (q : ℝ) = 0.95 * X := by
      intro q hq
      rw [Finset.mem_sdiff] at hq
      obtain ⟨hq1, hq2⟩ := hq
      rw [hW'def, Finset.mem_filter] at hq1
      obtain ⟨_, hpq, h2, h3⟩ := hq1
      by_contra hne
      exact hq2 (hWmem' q hpq h2 (lt_of_le_of_ne h3 hne))
    intro a ha b hb'
    exact_mod_cast (key a ha).trans (key b hb').symm
  have e1 := Finset.sum_sdiff hWW' (f := fun q : ℕ => χ (q : ZMod f))
  have e2 := Finset.sum_sdiff hQ₀W (f := fun q : ℕ => χ (q : ZMod f))
  have hsum : ∑ q ∈ A, χ (q : ZMod f) = ∑ r ∈ W', χ (r : ZMod f) -
      ∑ q ∈ W' \ W, χ (q : ZMod f) - ∑ q ∈ Q₀, χ (q : ZMod f) := by
    rw [hAdef]; linear_combination e2 + e1
  have hn : ‖∑ q ∈ A, χ (q : ZMod f)‖ ≤ ‖∑ r ∈ W', χ (r : ZMod f)‖ +
      ((W' \ W).card : ℝ) + (Q₀.card : ℝ) := by
    rw [hsum]
    calc _ ≤ ‖∑ r ∈ W', χ (r : ZMod f) - ∑ q ∈ W' \ W, χ (q : ZMod f)‖ +
          ‖∑ q ∈ Q₀, χ (q : ZMod f)‖ := norm_sub_le _ _
      _ ≤ (‖∑ r ∈ W', χ (r : ZMod f)‖ + ‖∑ q ∈ W' \ W, χ (q : ZMod f)‖) +
          ‖∑ q ∈ Q₀, χ (q : ZMod f)‖ := by gcongr; exact norm_sub_le _ _
      _ ≤ _ := by
        gcongr
        · exact t12c_norm_sum_le _ f χ
        · exact t12c_norm_sum_le _ f χ
  have hdiffR : ((W' \ W).card : ℝ) ≤ 1 := by exact_mod_cast hdiff
  -- size of the bound
  have hfpos : (0 : ℝ) < f := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne f))
  have hlogb : Real.log ((f:ℝ) * (0.95 * X)) ≤ 2 * Real.log (3 * D) := by
    have h1 : (f:ℝ) * (0.95 * X) ≤ (3 * D) ^ 2 := by
      nlinarith [mul_le_mul hfD (show 0.95 * X ≤ D by linarith) (by linarith) hDpos.le]
    calc Real.log ((f:ℝ) * (0.95 * X)) ≤ Real.log ((3 * D) ^ 2) :=
          Real.log_le_log (by positivity) h1
      _ = 2 * Real.log (3 * D) := by rw [Real.log_pow]; norm_num
  have hb2 : K * Real.sqrt (0.95 * X) * Real.log ((f:ℝ) * (0.95 * X)) ≤
      2 * (K * Real.sqrt X * Real.log (3 * D)) := by
    have hs : Real.sqrt (0.95 * X) ≤ Real.sqrt X := Real.sqrt_le_sqrt (by linarith)
    have hs0 : 0 ≤ Real.sqrt (0.95 * X) := Real.sqrt_nonneg _
    have hlog0 : 0 ≤ Real.log ((f:ℝ) * (0.95 * X)) :=
      Real.log_nonneg (by nlinarith [mul_nonneg (sub_nonneg.mpr hf1) (by linarith : (0:ℝ) ≤ 0.95 * X)])
    calc K * Real.sqrt (0.95 * X) * Real.log ((f:ℝ) * (0.95 * X))
        ≤ K * Real.sqrt X * (2 * Real.log (3 * D)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hs hK.le) hlogb hlog0 (by positivity)
      _ = _ := by ring
  set u := K * Real.sqrt X * Real.log (3 * D) with hu
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u * Real.log X ^ 2 ≤ X / 90000 := by
    have h1 : 10 ^ 4 * K * (Real.sqrt X * Real.log X ^ 2 * Real.log (3 * D)) ≤ η ^ 2 * P.card :=
      le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCK (by norm_num)) hT) hH
    have h2 : η ^ 2 * (P.card : ℝ) ≤ X / 9 := by
      nlinarith [mul_le_mul hη2 hPX hPpos.le (by norm_num : (0:ℝ) ≤ 1/9)]
    have e : u * Real.log X ^ 2 =
        K * (Real.sqrt X * Real.log X ^ 2 * Real.log (3 * D)) := by rw [hu]; ring
    rw [e]; linarith
  have hu2 : u ≤ t / 90000 := by
    have h1 : u * Real.log X ≤ X / 90000 := by
      nlinarith [mul_le_mul_of_nonneg_left hL1 (mul_nonneg hu0 hLpos.le)]
    have h := (le_div_iff₀ hLpos).mpr h1
    have e : X / 90000 / Real.log X = t / 90000 := by rw [ht]; ring
    rwa [e] at h
  linarith

private theorem t12c_window (X : ℝ) (hX4 : (4000000 : ℝ) ≤ X) (k : ℕ) (hk : 1 ≤ k) (W Q₀ A : Finset ℕ)
    (hQ₀W : Q₀ ⊆ W) (hAdef : A = W \ Q₀) (hWc : X / (10 * Real.log X) ≤ (W.card : ℝ))
    (hkQ : 1000 * k * (k + Q₀.card) * Real.log X ≤ X) :
    ∃ t : ℝ, t = X / Real.log X ∧ 1000 ≤ t ∧ 0.099 * t ≤ (A.card : ℝ) ∧
      (Q₀.card : ℝ) ≤ t / 1000 ∧ (k : ℝ) ^ 2 ≤ t / 1000 := by
  obtain ⟨hL1, hLX⟩ := t12c_logfacts X hX4
  have hLpos : 0 < Real.log X := by linarith
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = X / Real.log X := ⟨_, rfl⟩
  have ht1 : 1000 ≤ t := by
    rw [ht, le_div_iff₀ hLpos]; linarith
  have hdivt : ∀ y : ℝ, y * Real.log X ≤ X / 1000 → y ≤ t / 1000 := by
    intro y hy
    have h := (le_div_iff₀ hLpos).mpr hy
    have e : X / 1000 / Real.log X = t / 1000 := by rw [ht]; ring
    rwa [e] at h
  have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
  have hq0 : (0 : ℝ) ≤ Q₀.card := Nat.cast_nonneg _
  have hmain : ∀ y : ℝ, y ≤ (k : ℝ) * (k + Q₀.card) → y ≤ t / 1000 := by
    intro y hy
    apply hdivt
    have := mul_le_mul_of_nonneg_right hy hLpos.le
    linarith
  have hQ0c : (Q₀.card : ℝ) ≤ t / 1000 :=
    hmain _ (by nlinarith [sq_nonneg (k : ℝ), mul_nonneg (sub_nonneg.mpr hk1) hq0])
  have hkk : (k : ℝ) ^ 2 ≤ t / 1000 :=
    hmain _ (by nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ k) hq0])
  have hAW : A.card + Q₀.card = W.card := by
    rw [hAdef]; exact Finset.card_sdiff_add_card_eq_card hQ₀W
  have hAW' : (A.card : ℝ) + Q₀.card = W.card := by exact_mod_cast hAW
  have hWt : t / 10 ≤ (W.card : ℝ) := by
    have e : X / (10 * Real.log X) = t / 10 := by rw [ht]; ring
    rwa [e] at hWc
  exact ⟨t, ht, ht1, by linarith, hQ0c, hkk⟩

private theorem t12c_hsel (t : ℝ) (Ac : ℕ) (k : ℕ) (Xc Kp : ℝ) (ht1 : 1000 ≤ t)
    (hAc : 0.099 * t ≤ (Ac : ℝ)) (hkk : (k : ℝ) ^ 2 ≤ t / 1000) (hXc : Xc ≤ Kp)
    (hXc0 : 0 ≤ Xc) (hηk : 8 * Kp * (0.77 : ℝ) ^ k ≤ 1 / 2) :
    8 * Xc * Real.sqrt 0.59 ^ k + 2 * (k : ℝ) ^ 2 / Ac < 1 := by
  have hApos' : (0 : ℝ) < Ac := by linarith
  have hs59 : Real.sqrt 0.59 ≤ 0.77 := by
    rw [Real.sqrt_le_iff]; constructor <;> norm_num
  have hp : Real.sqrt 0.59 ^ k ≤ (0.77 : ℝ) ^ k := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs59 k
  have h1 : 8 * Xc * Real.sqrt 0.59 ^ k ≤ 8 * Kp * (0.77 : ℝ) ^ k :=
    mul_le_mul (by linarith) hp (by positivity) (by linarith)
  have h2 : 2 * (k : ℝ) ^ 2 / Ac < 1 / 2 := by
    rw [div_lt_iff₀ hApos']
    linarith
  linarith

private theorem t12_correction_T0 (hGRH : ABCarmichael.GRHStatement) (hF : FewExceptionalStatement)
    (hSel : SelectionStatement)
    (hA : ∃ K : ℝ, 0 < K ∧ ∀ (M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M), χ ≠ 1 →
      ∀ a b : ℝ, 2 ≤ a → a ≤ b →
        ‖∑ r ∈ (Finset.range (⌊b⌋₊+1)).filter (fun r : ℕ => Nat.Prime r ∧ a < (r:ℝ) ∧ (r:ℝ) ≤ b),
            χ (r : ZMod M)‖ ≤ K * Real.sqrt b * Real.log ((M:ℝ) * b))
    (hB : ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
      X / (10 * Real.log X) ≤
        (((Finset.range (⌊X⌋₊+1)).filter
            (fun q : ℕ => Nat.Prime q ∧ 0.55 * X < (q:ℝ) ∧ (q:ℝ) < 0.95 * X)).card : ℝ)) :
    CorrT0Statement := by
  classical
  obtain ⟨K, hK, hAK⟩ := hA
  obtain ⟨X₁, hX₁⟩ := hB
  obtain ⟨C₁', X₀', hC₁', hFew⟩ := hF hGRH
  refine ⟨max C₁' K, max (max X₀' X₁) 4000000, le_trans hC₁' (le_max_left _ _), ?_⟩
  intro X hX P hP D η hXD hη0 hη1 hH Q₀ k hk hQ₀ hkQ hηk
  have hX4 : (4000000 : ℝ) ≤ X := le_trans (le_max_right _ _) hX
  have hXX₀' : X₀' ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hXX₁ : X₁ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hXpos : 0 < X := by linarith
  obtain ⟨hL1, hLX⟩ := t12c_logfacts X hX4
  have hsqX := Real.sq_sqrt hXpos.le
  have hsq0 := Real.sqrt_nonneg X
  have hsq : 2000 ≤ Real.sqrt X := by
    by_contra h
    push_neg at h
    nlinarith
  have hLpos : 0 < Real.log X := by linarith
  have hη2 : η ^ 2 ≤ 1 / 9 := by nlinarith
  have hDpos : 0 < D := by linarith
  have hℓ : 0 < Real.log (3 * D) := Real.log_pos (by linarith)
  have hCK : K ≤ max C₁' K := le_max_right _ _
  have hC₁'1 : 1 ≤ max C₁' K := le_trans hC₁' (le_max_left _ _)
  have hT : 0 ≤ Real.sqrt X * Real.log X ^ 2 * Real.log (3 * D) :=
    mul_nonneg (mul_nonneg hsq0 (sq_nonneg _)) hℓ.le
  have hTpos : 0 < Real.sqrt X * Real.log X ^ 2 * Real.log (3 * D) :=
    mul_pos (mul_pos (by linarith) (by positivity)) hℓ
  have hPposR : (0 : ℝ) < P.card := by
    by_contra hneg
    have h0 : (P.card : ℝ) = 0 := le_antisymm (not_lt.mp hneg) (Nat.cast_nonneg _)
    rw [h0] at hH
    nlinarith
  have hPX : (P.card : ℝ) ≤ X := by
    have hsub : P ⊆ Finset.Icc 1 ⌊X⌋₊ := fun p hp => by
      obtain ⟨hpp, _, hpX⟩ := hP p hp
      exact Finset.mem_Icc.mpr ⟨hpp.one_lt.le, Nat.le_floor hpX⟩
    have h1 : P.card ≤ ⌊X⌋₊ := by simpa using Finset.card_le_card hsub
    calc (P.card : ℝ) ≤ (⌊X⌋₊ : ℝ) := by exact_mod_cast h1
      _ ≤ X := Nat.floor_le hXpos.le
  -- few exceptional characters
  have hK' : ((ABCarmichael.exceptionalChars P D η).ncard : ℝ) ≤
      15 * X / (η ^ 2 * P.card * Real.log X) := by
    refine hFew X hXX₀' 1 le_rfl Set.univ ⟨0, Set.mem_univ _⟩ (fun t _ => isUnit_of_subsingleton t)
      P ?_ D η hXD hη0 hη1 ?_
    · intro p hp
      obtain ⟨hpp, hp3, hpX⟩ := hP p hp
      refine ⟨⟨hpp, fun h => hpp.one_lt.ne' (Nat.dvd_one.mp h), Set.mem_univ _⟩, ?_, hpX⟩
      have : Real.sqrt X ≤ X / 3 := by nlinarith
      linarith
    · simp only [Nat.totient_one, Nat.cast_one, mul_one]
      refine le_trans ?_ hH
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)) hT
  -- the finite set of non-trivial exceptional characters
  obtain ⟨Ef, hEf⟩ : ∃ Ef : Finset (Σ f : ℕ, DirichletCharacter ℂ f), ∀ x,
      x ∈ Ef ↔ x ∈ ABCarmichael.exceptionalChars P D η ∧ x.1 ≠ 1 := by
    have hfin : {x | x ∈ ABCarmichael.exceptionalChars P D η ∧ x.1 ≠ 1}.Finite :=
      (t12c_exc_finite P D η).subset (fun x hx => hx.1)
    exact ⟨hfin.toFinset, fun x => by simp⟩
  have hEcard : (Ef.card : ℝ) ≤ 15 * X / (η ^ 2 * P.card * Real.log X) := by
    refine le_trans ?_ hK'
    rw [← Set.ncard_coe_finset]
    exact_mod_cast Set.ncard_le_ncard (fun x hx => ((hEf x).mp (Finset.mem_coe.mp hx)).1)
      (t12c_exc_finite P D η)
  obtain ⟨fn, hfn⟩ : ∃ fn : (Σ f : ℕ, DirichletCharacter ℂ f) → ℕ → ℂ,
      ∀ x n, fn x n = x.2 (n : ZMod x.1) := ⟨fun x n => x.2 (n : ZMod x.1), fun _ _ => rfl⟩
  have hinj : Set.InjOn fn (Ef : Set (Σ f : ℕ, DirichletCharacter ℂ f)) := by
    intro x hx y hy hxy
    rcases x with ⟨f₁, χ₁⟩
    rcases y with ⟨f₂, χ₂⟩
    obtain ⟨⟨h1, -, hp1, -⟩, -⟩ := (hEf _).mp (Finset.mem_coe.mp hx)
    obtain ⟨⟨h2, -, hp2, -⟩, -⟩ := (hEf _).mp (Finset.mem_coe.mp hy)
    haveI : NeZero f₁ := ⟨by simp only at h1; omega⟩
    haveI : NeZero f₂ := ⟨by simp only at h2; omega⟩
    refine t12c_prim_inj f₁ f₂ χ₁ χ₂ hp1 hp2 (fun n => ?_)
    have := congrFun hxy n
    rwa [hfn, hfn] at this
  obtain ⟨𝒳, h𝒳⟩ : ∃ 𝒳 : Finset (ℕ → ℂ), 𝒳 = Ef.image fn := ⟨_, rfl⟩
  have h𝒳c : (𝒳.card : ℝ) ≤ 15 * X / (η ^ 2 * P.card * Real.log X) := by
    refine le_trans ?_ hEcard
    rw [h𝒳]
    exact_mod_cast Finset.card_image_le
  -- the window of primes
  obtain ⟨W, hWdef⟩ : ∃ W : Finset ℕ, W = (Finset.range (⌊X⌋₊+1)).filter
      (fun q : ℕ => Nat.Prime q ∧ 0.55 * X < (q:ℝ) ∧ (q:ℝ) < 0.95 * X) := ⟨_, rfl⟩
  have hWc : X / (10 * Real.log X) ≤ (W.card : ℝ) := by rw [hWdef]; exact hX₁ X hXX₁
  have hWmem : ∀ q : ℕ, q ∈ W → q.Prime ∧ 0.55 * X < (q:ℝ) ∧ (q:ℝ) < 0.95 * X := by
    intro q hq
    rw [hWdef, Finset.mem_filter] at hq
    exact hq.2
  have hWmem' : ∀ q : ℕ, q.Prime → 0.55 * X < (q:ℝ) → (q:ℝ) < 0.95 * X → q ∈ W := by
    intro q hq h1 h2
    rw [hWdef, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le (Nat.le_floor (by linarith)), hq, h1, h2⟩
  have hQ₀W : Q₀ ⊆ W := fun q hq => by
    obtain ⟨h1, h2, h3⟩ := hQ₀ q hq
    exact hWmem' q h1 h2 h3
  obtain ⟨A, hAdef⟩ : ∃ A : Finset ℕ, A = W \ Q₀ := ⟨_, rfl⟩
  obtain ⟨t, ht, ht1, hAc, hQ0c, hkk⟩ := t12c_window X hX4 k hk W Q₀ A hQ₀W hAdef hWc hkQ
  have hApos' : (0 : ℝ) < A.card := by linarith
  have hApos : 0 < A.card := by exact_mod_cast hApos'
  -- character sums over A
  have hcs : ∀ x ∈ Ef, ‖∑ q ∈ A, x.2 (q : ZMod x.1)‖ ≤ 0.18 * A.card := by
    intro x hx
    obtain ⟨⟨h1, hxD, hprim, -⟩, hx1⟩ := (hEf x).mp hx
    rcases x with ⟨f, χ⟩
    simp only at h1 hxD hprim hx1 ⊢
    haveI : NeZero f := ⟨by omega⟩
    have hχ1 : χ ≠ 1 := fun h => hx1 (by
      have := hprim
      rw [DirichletCharacter.isPrimitive_def, h, DirichletCharacter.conductor_one] at this
      exact this.symm)
    exact t12c_charsum K hK hAK (max C₁' K) X D η t P hCK hX4 hXD hη2 hPX hPposR hH ht W Q₀ A
      hWmem hWmem' hQ₀W hAdef hAc hQ0c f χ hχ1 hxD
  -- the condition of the selection lemma
  have hcond : ∀ g ∈ 𝒳, ∑ q ∈ A, ‖(1 + g q) / 2‖ ^ 2 ≤ 0.59 * A.card := by
    intro g hg
    rw [h𝒳, Finset.mem_image] at hg
    obtain ⟨x, hx, rfl⟩ := hg
    have h1 : ∑ q ∈ A, ‖(1 + fn x q) / 2‖ ^ 2 ≤ ∑ q ∈ A, (1 + (x.2 (q : ZMod x.1)).re) / 2 :=
      Finset.sum_le_sum fun q _ => by
        rw [hfn]; exact t12c_norm_sq _ (DirichletCharacter.norm_le_one _ _)
    have h2 : ∑ q ∈ A, (1 + (x.2 (q : ZMod x.1)).re) / 2 =
        ((A.card : ℝ) + (∑ q ∈ A, x.2 (q : ZMod x.1)).re) / 2 := by
      rw [Complex.re_sum, ← Finset.sum_div, Finset.sum_add_distrib]
      simp
    have h3 := Complex.re_le_norm (∑ q ∈ A, x.2 (q : ZMod x.1))
    have h4 := hcs x hx
    linarith
  have hsel := t12c_hsel t A.card k _ _ ht1 hAc hkk h𝒳c (Nat.cast_nonneg _) hηk
  obtain ⟨Q, hQA, hQc, -, hQsum⟩ := hSel A hApos 𝒳 0 0.59 k hcond hsel
  refine ⟨fun j => Q.orderEmbOfFin hQc j, (Q.orderEmbOfFin hQc).injective, ?_, ?_⟩
  · intro j
    have hjQ : Q.orderEmbOfFin hQc j ∈ Q := Finset.orderEmbOfFin_mem Q hQc j
    have hjA := hQA hjQ
    rw [hAdef, Finset.mem_sdiff] at hjA
    obtain ⟨hjW, hjn⟩ := hjA
    obtain ⟨hp1, h1, h2⟩ := hWmem _ hjW
    exact ⟨hp1, h1, h2, hjn⟩
  · intro S hS
    have hSsub : S ⊆ Ef := fun χ hχ => by
      obtain ⟨hpc, hχ1, hsm⟩ := hS χ hχ
      obtain ⟨h1, h2, h3⟩ := hpc
      exact (hEf χ).mpr ⟨⟨h1, h2, h3, hsm⟩, hχ1⟩
    have himg := Finset.image_orderEmbOfFin_univ Q hQc
    have hprod : ∀ g : ℕ → ℝ, ∏ q ∈ Q, g q = ∏ j, g (Q.orderEmbOfFin hQc j) := by
      intro g
      calc ∏ q ∈ Q, g q = ∏ q ∈ Finset.image (Q.orderEmbOfFin hQc) Finset.univ, g q := by
            rw [himg]
        _ = _ := Finset.prod_image (fun a _ b _ h => (Q.orderEmbOfFin hQc).injective h)
    calc ∑ χ ∈ S, ∏ j, ‖(1 + χ.2 ((Q.orderEmbOfFin hQc j : ℕ) : ZMod χ.1)) / 2‖
        ≤ ∑ χ ∈ Ef, ∏ j, ‖(1 + χ.2 ((Q.orderEmbOfFin hQc j : ℕ) : ZMod χ.1)) / 2‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg hSsub
            (fun _ _ _ => Finset.prod_nonneg fun _ _ => norm_nonneg _)
      _ = ∑ g ∈ 𝒳, ∏ q ∈ Q, ‖(1 + g q) / 2‖ := by
          rw [h𝒳, Finset.sum_image hinj]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [hprod]
          simp only [hfn]
      _ < 1 / 8 := hQsum

private theorem solution_local (hGRH : ABCarmichael.GRHStatement) (hF : FewExceptionalStatement)
    (hSel : SelectionStatement)
    (hA : ∃ K : ℝ, 0 < K ∧ ∀ (M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M), χ ≠ 1 →
      ∀ a b : ℝ, 2 ≤ a → a ≤ b →
        ‖∑ r ∈ (Finset.range (⌊b⌋₊+1)).filter (fun r : ℕ => Nat.Prime r ∧ a < (r:ℝ) ∧ (r:ℝ) ≤ b),
            χ (r : ZMod M)‖ ≤ K * Real.sqrt b * Real.log ((M:ℝ) * b))
    (hB : ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
      X / (10 * Real.log X) ≤
        (((Finset.range (⌊X⌋₊+1)).filter
            (fun q : ℕ => Nat.Prime q ∧ 0.55 * X < (q:ℝ) ∧ (q:ℝ) < 0.95 * X)).card : ℝ)) :
    CorrT0Statement := t12_correction_T0 hGRH hF hSel hA hB


theorem _root_.P2MRelease.sol_CarmichaelShort_t12_correction_T0 (hGRH : ABCarmichael.GRHStatement) :
    ∃ C₁ X₀ : ℝ, 1 ≤ C₁ ∧ ∀ X : ℝ, X₀ ≤ X →
    ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ X / 3 < p ∧ (p : ℝ) ≤ X) →
    ∀ D η : ℝ, X ≤ D → 0 < η → η ≤ 1 / 3 →
    10 ^ 4 * C₁ * (Real.sqrt X * (Real.log X) ^ 2 * Real.log (3 * D)) ≤ η ^ 2 * P.card →
    ∀ (Q₀ : Finset ℕ) (k : ℕ), 1 ≤ k →
    (∀ q ∈ Q₀, q.Prime ∧ 0.55 * X < q ∧ (q : ℝ) < 0.95 * X) →
    1000 * k * (k + Q₀.card) * Real.log X ≤ X →
    8 * (15 * X / (η ^ 2 * P.card * Real.log X)) * (0.77 : ℝ) ^ k ≤ 1 / 2 →
    ∃ qs : Fin k → ℕ, Function.Injective qs ∧
      (∀ j, (qs j).Prime ∧ 0.55 * X < qs j ∧ (qs j : ℝ) < 0.95 * X ∧ qs j ∉ Q₀) ∧
      ∀ S : Finset (Σ f : ℕ, DirichletCharacter ℂ f),
        (∀ χ ∈ S, IsPrimCond D χ ∧ χ.1 ≠ 1 ∧ η * P.card ≤ ‖∑ p ∈ P, χ.2 (p : ZMod χ.1)‖) →
        ∑ χ ∈ S, ∏ j, ‖(1 + χ.2 (qs j : ZMod χ.1)) / 2‖ < 1 / 8 :=
  t12_correction_T0 hGRH (fun h => ABCarmichael.few_exceptional h)
    (fun A hA 𝒳 s c k h1 h2 => ACarmichael.correction_selection A hA 𝒳 s c k h1 h2)
    (CarmichaelShort.t12_prime_char_interval hGRH) (CarmichaelShort.t12_primes_in_window hGRH)
