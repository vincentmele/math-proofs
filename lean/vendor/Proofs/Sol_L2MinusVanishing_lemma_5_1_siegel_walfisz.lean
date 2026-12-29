/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `L2MinusVanishing.lemma_5_1_siegel_walfisz`, Prove2Me theorem 8c28f1ed-797c-5a62-964c-d991996bbb38
  https://prove2.me/theorems/8c28f1ed-797c-5a62-964c-d991996bbb38
Submission 8aaeb62e-05d1-41f9-9073-53252d9a2b76 by vincentmele,
  submitted 2026-12-27 01:52 UTC, accepted 2026-12-27 02:03 UTC.
Statement by vincentmele, published 2026-12-26 20:44 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 02:03 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_L2MinusVanishing_lemma_5_1_siegel_walfisz`;
  8 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import Definitions.Def_ArtinBV
import Theorems.Thm_ArtinPrimitiveRoots_psi_small_conductor_bound
import Theorems.Thm_ArtinPrimitiveRoots_psi_prime_number_theorem

namespace P245G51

open ArithmeticFunction Finset Real

/-- `(log x)^s ≤ c x` for `x ≥ 1`. -/
private lemma polylog_le (s : ℝ) (hs : 0 ≤ s) : ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, 1 ≤ x → Real.log x ^ s ≤ c * x := by
  by_cases h0 : s = 0
  · exact ⟨1, one_pos, fun x hx => by simp [h0]; linarith⟩
  have hs' : 0 < s := lt_of_le_of_ne hs (Ne.symm h0)
  refine ⟨s ^ s, by positivity, fun x hx => ?_⟩
  have hx0 : 0 ≤ x := by linarith
  have h1 : Real.log x ≤ x ^ (1 / s) / (1 / s) := Real.log_le_rpow_div hx0 (by positivity)
  have hl : 0 ≤ Real.log x := Real.log_nonneg hx
  calc Real.log x ^ s ≤ (x ^ (1 / s) / (1 / s)) ^ s :=
        Real.rpow_le_rpow hl h1 hs
    _ = s ^ s * x := by
        have e : x ^ (1 / s) / (1 / s) = x ^ (1 / s) * s := by field_simp
        rw [e, Real.mul_rpow (by positivity) hs'.le, ← Real.rpow_mul hx0]
        have : (1 / s) * s = 1 := by field_simp
        rw [this, Real.rpow_one]; ring

/-- orthogonality: the class sum as a combination of twisted sums. -/
private lemma psi_ap_eq (q : ℕ) [NeZero q] (a : ℕ) (ha : Nat.Coprime a q) (X : ℕ) :
    (((∑ n ∈ (Icc 1 X).filter (fun n : ℕ => n ≡ a [MOD q]), Λ n : ℝ)) : ℂ) =
      (q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q, χ ((a : ZMod q))⁻¹ *
        ∑ n ∈ Ioc 0 X, (Λ n : ℂ) * χ n := by
  have hu : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).2 ha
  have h1 : (∑ n ∈ (Icc 1 X).filter (fun n : ℕ => n ≡ a [MOD q]), Λ n : ℝ) =
      ∑ n ∈ Icc 1 X, ArithmeticFunction.vonMangoldt.residueClass (a : ZMod q) n := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [ArithmeticFunction.vonMangoldt.residueClass, Set.indicator_apply, Set.mem_ofPred_eq,
      ZMod.natCast_eq_natCast_iff]
  rw [h1]
  push_cast
  have h2 : Ioc 0 X = Icc 1 X := by ext n; simp [Finset.mem_Ioc, Finset.mem_Icc]; omega
  rw [h2]
  simp_rw [ArithmeticFunction.vonMangoldt.residueClass_apply hu]
  rw [← Finset.mul_sum]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun χ _ => ?_
  refine Finset.sum_congr rfl fun n _ => ?_
  ring


private lemma nat_log_two_le (X : ℕ) (hX : 1 ≤ X) : (Nat.log 2 X : ℝ) ≤ 2 * Real.log X := by
  have h1 : (Nat.log 2 X : ℝ) ≤ Real.logb 2 X := Real.natLog_le_logb X 2
  have h2 : Real.logb 2 (X : ℝ) = Real.log X / Real.log 2 := rfl
  have h3 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have h4 : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX)
  rw [h2] at h1
  have : Real.log X / Real.log 2 ≤ 2 * Real.log X := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  linarith

/-- the contribution of the integers not prime to `q`. -/
private lemma noncop_bound (q : ℕ) (hq : 1 ≤ q) (X : ℕ) (hX : 2 ≤ X) :
    ∑ n ∈ (Ioc 0 X).filter (fun n : ℕ => ¬ Nat.Coprime n q), Λ n ≤
      (q : ℝ) * (2 * Real.log X) * Real.log X := by
  set S := (Ioc 0 X).filter (fun n : ℕ => ¬ Nat.Coprime n q) with hS
  set T : Finset ℕ := (q.primeFactors ×ˢ Icc 1 (Nat.log 2 X)).image (fun pk : ℕ × ℕ => pk.1 ^ pk.2)
    with hT
  have hmem : ∀ n ∈ S, Λ n ≠ 0 → n ∈ T := by
    intro n hn hΛ
    rw [hS, Finset.mem_filter, Finset.mem_Ioc] at hn
    obtain ⟨⟨hn0, hnX⟩, hcop⟩ := hn
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).1 (ArithmeticFunction.vonMangoldt_ne_zero_iff.1 hΛ)
    have hpq : p ∣ q := by
      by_contra hpq
      exact hcop (Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).2 hpq))
    rw [hT, Finset.mem_image]
    refine ⟨(p, k), ?_, rfl⟩
    rw [Finset.mem_product, Nat.mem_primeFactors, Finset.mem_Icc]
    refine ⟨⟨hp, hpq, by omega⟩, hk, ?_⟩
    apply Nat.le_log_of_pow_le (by norm_num)
    calc 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
      _ ≤ X := hnX
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  have hlog : 0 ≤ Real.log X := Real.log_nonneg hX1
  have hbound : ∀ n ∈ S, Λ n ≤ Real.log X := by
    intro n hn
    rw [hS, Finset.mem_filter, Finset.mem_Ioc] at hn
    calc Λ n ≤ Real.log n := ArithmeticFunction.vonMangoldt_le_log
      _ ≤ Real.log X := Real.log_le_log (by exact_mod_cast hn.1.1) (by exact_mod_cast hn.1.2)
  have hsum : ∑ n ∈ S, Λ n = ∑ n ∈ S.filter (fun n => n ∈ T), Λ n := by
    exact (Finset.sum_filter_of_ne (fun n hn hne => hmem n hn hne)).symm
  have hcard : (S.filter (fun n => n ∈ T)).card ≤ q * Nat.log 2 X := by
    calc (S.filter (fun n => n ∈ T)).card ≤ T.card := by
          apply Finset.card_le_card
          intro n hn
          exact (Finset.mem_filter.1 hn).2
      _ ≤ (q.primeFactors ×ˢ Icc 1 (Nat.log 2 X)).card := Finset.card_image_le
      _ = q.primeFactors.card * Nat.log 2 X := by
          rw [Finset.card_product]; simp
      _ ≤ q * Nat.log 2 X := by
          apply Nat.mul_le_mul_right
          have hsub : q.primeFactors ⊆ Icc 1 q := fun p hp => by
            have h := Nat.mem_primeFactors.1 hp
            exact Finset.mem_Icc.2 ⟨h.1.one_lt.le, Nat.le_of_dvd (by omega) h.2.1⟩
          exact (Finset.card_le_card hsub).trans (by simp)
  rw [hsum]
  calc ∑ n ∈ S.filter (fun n => n ∈ T), Λ n
      ≤ ∑ n ∈ S.filter (fun n => n ∈ T), Real.log X :=
        Finset.sum_le_sum fun n hn => hbound n (Finset.mem_filter.1 hn).1
    _ = ((S.filter (fun n => n ∈ T)).card : ℝ) * Real.log X := by simp
    _ ≤ ((q * Nat.log 2 X : ℕ) : ℝ) * Real.log X :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hlog
    _ ≤ (q : ℝ) * (2 * Real.log X) * Real.log X := by
        push_cast
        have := nat_log_two_le X (by omega)
        have hq0 : (0 : ℝ) ≤ q := by positivity
        nlinarith [mul_le_mul_of_nonneg_left this hq0]

/-- The principal character's twisted sum. -/
private lemma psi_principal (q : ℕ) [NeZero q] (X : ℕ) :
    ∑ n ∈ Ioc 0 X, (Λ n : ℂ) * (1 : DirichletCharacter ℂ q) n =
      (((∑ n ∈ Ioc 0 X, Λ n : ℝ) : ℂ)) -
        (((∑ n ∈ (Ioc 0 X).filter (fun n : ℕ => ¬ Nat.Coprime n q), Λ n : ℝ)) : ℂ) := by
  rw [← Finset.sum_filter_add_sum_filter_not (Ioc 0 X) (fun n : ℕ => Nat.Coprime n q)]
  have e1 : ∑ n ∈ (Ioc 0 X).filter (fun n : ℕ => Nat.Coprime n q), (Λ n : ℂ) * (1 : DirichletCharacter ℂ q) n =
      ∑ n ∈ (Ioc 0 X).filter (fun n : ℕ => Nat.Coprime n q), (Λ n : ℂ) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hu : IsUnit (n : ZMod q) := (ZMod.isUnit_iff_coprime n q).2 (Finset.mem_filter.1 hn).2
    rw [MulChar.one_apply hu, mul_one]
  have e2 : ∑ n ∈ (Ioc 0 X).filter (fun n : ℕ => ¬ Nat.Coprime n q), (Λ n : ℂ) * (1 : DirichletCharacter ℂ q) n = 0 := by
    refine Finset.sum_eq_zero fun n hn => ?_
    have hu : ¬ IsUnit (n : ZMod q) := fun h => (Finset.mem_filter.1 hn).2 ((ZMod.isUnit_iff_coprime n q).1 h)
    rw [MulChar.map_nonunit _ hu, mul_zero]
  rw [e1, e2, add_zero]
  have e3 := Finset.sum_filter_add_sum_filter_not (Ioc 0 X) (fun n : ℕ => Nat.Coprime n q) (fun n => Λ n)
  have e4 : (((∑ n ∈ Ioc 0 X, Λ n : ℝ) : ℂ)) = ((∑ n ∈ (Ioc 0 X).filter (fun n : ℕ => Nat.Coprime n q), Λ n : ℝ) : ℂ) + ((∑ n ∈ (Ioc 0 X).filter (fun n : ℕ => ¬ Nat.Coprime n q), Λ n : ℝ) : ℂ) := by
    rw [← Complex.ofReal_add, e3]
  rw [e4]; push_cast; ring

private lemma card_chars_le (q : ℕ) [NeZero q] : Fintype.card (DirichletCharacter ℂ q) ≤ q := by
  rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  exact Nat.totient_le q

/-- The large range: `q ≤ log X`. -/
private lemma psi_ap_large (q : ℕ) (hq : 1 ≤ q) (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ X0 : ℕ, ∀ X : ℕ, X0 ≤ X → 2 ≤ X → ∀ a : ℕ, Nat.Coprime a q →
      |(∑ n ∈ (Icc 1 X).filter (fun n : ℕ => n ≡ a [MOD q]), Λ n : ℝ) - (X : ℝ) / (q.totient : ℝ)| ≤
        C * ((X : ℝ) * Real.log X ^ (-A)) := by
  haveI : NeZero q := ⟨by omega⟩
  obtain ⟨C1, hC1⟩ := ArtinPrimitiveRoots.psi_small_conductor_bound A 1 hA one_pos
  obtain ⟨C0, hC0⟩ := ArtinPrimitiveRoots.psi_prime_number_theorem A hA
  obtain ⟨c, hc, hcX⟩ := polylog_le (A + 2) (by linarith)
  refine ⟨|C0| + 2 * q * c + q * |C1|, by positivity, ⌈Real.exp q⌉₊, ?_⟩
  intro X hX0 hX2 a ha
  have hu : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).2 ha
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hX1 : (1 : ℝ) < X := by exact_mod_cast (by omega : 1 < X)
  have hL : 0 < Real.log X := Real.log_pos hX1
  have hlogq : (q : ℝ) ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hXpos]
    exact (Nat.le_ceil _).trans (by exact_mod_cast hX0)
  set Y : ℝ := (X : ℝ) * Real.log X ^ (-A) with hY
  have hY0 : 0 ≤ Y := by positivity
  have hφ1 : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.2 (by omega)
  have hφq : (q.totient : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
  -- the identity
  have hid := psi_ap_eq q a ha X
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset (DirichletCharacter ℂ q))
    (fun χ => χ ((a : ZMod q))⁻¹ * ∑ n ∈ Ioc 0 X, (Λ n : ℂ) * χ n) (Finset.mem_univ 1)
  have hinv : IsUnit ((a : ZMod q))⁻¹ :=
    IsUnit.of_mul_eq_one (a : ZMod q) (ZMod.inv_mul_of_unit _ hu)
  have h1a : (1 : DirichletCharacter ℂ q) ((a : ZMod q))⁻¹ = 1 := MulChar.one_apply hinv
  rw [h1a, one_mul, psi_principal] at hsplit
  set ψX : ℝ := ∑ n ∈ Ioc 0 X, Λ n with hψX
  set EX : ℝ := ∑ n ∈ (Ioc 0 X).filter (fun n : ℕ => ¬ Nat.Coprime n q), Λ n with hEX
  set R : ℂ := ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q), χ ((a : ZMod q))⁻¹ *
        ∑ n ∈ Ioc 0 X, (Λ n : ℂ) * χ n with hR
  set T : ℝ := ∑ n ∈ (Icc 1 X).filter (fun n : ℕ => n ≡ a [MOD q]), Λ n with hT
  have hφc : (q.totient : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (q.totient : ℝ) ≠ 0)
  have hkey : ((T - (X : ℝ) / (q.totient : ℝ) : ℝ) : ℂ) =
      (q.totient : ℂ)⁻¹ * ((((ψX - X : ℝ)) : ℂ) - ((EX : ℝ) : ℂ) + R) := by
    have h2 : ((T : ℝ) : ℂ) = (q.totient : ℂ)⁻¹ * (((ψX : ℝ) : ℂ) - ((EX : ℝ) : ℂ) + R) := by
      rw [hid, ← hsplit]
    push_cast at h2 ⊢
    rw [h2]
    field_simp
    ring
  have hψ : |ψX - X| ≤ |C0| * Y := by
    refine (hC0 X hX2).trans ?_
    exact mul_le_mul_of_nonneg_right (le_abs_self _) hY0
  have hE0 : 0 ≤ EX := Finset.sum_nonneg fun n _ => ArithmeticFunction.vonMangoldt_nonneg
  have hE : EX ≤ 2 * q * c * Y := by
    have h1 := noncop_bound q hq X hX2
    have h2 : Real.log X ^ (2 : ℕ) ≤ c * Y := by
      have h3 := hcX (X : ℝ) hX1.le
      have h4 : Real.log X ^ (2 : ℕ) = Real.log X ^ (A + 2) * Real.log X ^ (-A) := by
        rw [← Real.rpow_add hL]
        have : A + 2 + -A = (2 : ℝ) := by ring
        rw [this]; norm_cast
      rw [h4, hY]
      have h5 : 0 < Real.log X ^ (-A) := Real.rpow_pos_of_pos hL _
      nlinarith [mul_le_mul_of_nonneg_right h3 h5.le]
    calc EX ≤ (q : ℝ) * (2 * Real.log X) * Real.log X := h1
      _ = 2 * q * Real.log X ^ (2 : ℕ) := by ring
      _ ≤ 2 * q * (c * Y) := by
          apply mul_le_mul_of_nonneg_left h2; positivity
      _ = 2 * q * c * Y := by ring
  have hRb : ‖R‖ ≤ q * |C1| * Y := by
    have hterm : ∀ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
        ‖χ ((a : ZMod q))⁻¹ * ∑ n ∈ Ioc 0 X, (Λ n : ℂ) * χ n‖ ≤ |C1| * Y := by
      intro χ hχ
      have hne : χ ≠ 1 := (Finset.mem_erase.1 hχ).1
      have h1 := hC1 X hX2 q hq (by simpa using hlogq) χ hne
      have h2 : ‖∑ n ∈ Ioc 0 X, (Λ n : ℂ) * χ n‖ ≤ C1 * Y := h1
      calc ‖χ ((a : ZMod q))⁻¹ * ∑ n ∈ Ioc 0 X, (Λ n : ℂ) * χ n‖
          = ‖χ ((a : ZMod q))⁻¹‖ * ‖∑ n ∈ Ioc 0 X, (Λ n : ℂ) * χ n‖ := norm_mul _ _
        _ ≤ 1 * (C1 * Y) := mul_le_mul (DirichletCharacter.norm_le_one _ _) h2 (norm_nonneg _) zero_le_one
        _ ≤ |C1| * Y := by rw [one_mul]; exact mul_le_mul_of_nonneg_right (le_abs_self _) hY0
    calc ‖R‖ ≤ ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q), ‖χ ((a : ZMod q))⁻¹ *
          ∑ n ∈ Ioc 0 X, (Λ n : ℂ) * χ n‖ := norm_sum_le _ _
      _ ≤ ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q), |C1| * Y := Finset.sum_le_sum hterm
      _ = ((Finset.univ.erase (1 : DirichletCharacter ℂ q)).card : ℝ) * (|C1| * Y) := by simp
      _ ≤ (q : ℝ) * (|C1| * Y) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have : (Finset.univ.erase (1 : DirichletCharacter ℂ q)).card ≤ q :=
            (Finset.card_erase_le).trans (by simpa using card_chars_le q)
          exact_mod_cast this
      _ = q * |C1| * Y := by ring
  have hinvn : ‖(q.totient : ℂ)⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    have : ‖(q.totient : ℂ)‖ = (q.totient : ℝ) := by simp
    rw [this]
    exact inv_le_one_of_one_le₀ hφ1
  have hfin : |T - (X : ℝ) / (q.totient : ℝ)| ≤ |C0| * Y + 2 * q * c * Y + q * |C1| * Y := by
    have h1 : |T - (X : ℝ) / (q.totient : ℝ)| = ‖((T - (X : ℝ) / (q.totient : ℝ) : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [h1, hkey, norm_mul]
    have h2 : ‖(((ψX - X : ℝ)) : ℂ) - ((EX : ℝ) : ℂ) + R‖ ≤ |C0| * Y + 2 * q * c * Y + q * |C1| * Y := by
      calc ‖(((ψX - X : ℝ)) : ℂ) - ((EX : ℝ) : ℂ) + R‖
          ≤ ‖(((ψX - X : ℝ)) : ℂ)‖ + ‖((EX : ℝ) : ℂ)‖ + ‖R‖ := by
            refine (norm_add_le _ _).trans ?_
            gcongr
            exact norm_sub_le _ _
        _ ≤ |C0| * Y + 2 * q * c * Y + q * |C1| * Y := by
            rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg hE0]
            linarith
    calc ‖(q.totient : ℂ)⁻¹‖ * ‖(((ψX - X : ℝ)) : ℂ) - ((EX : ℝ) : ℂ) + R‖
        ≤ 1 * (|C0| * Y + 2 * q * c * Y + q * |C1| * Y) :=
          mul_le_mul hinvn h2 (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  calc |T - (X : ℝ) / (q.totient : ℝ)| ≤ |C0| * Y + 2 * q * c * Y + q * |C1| * Y := hfin
    _ = (|C0| + 2 * q * c + q * |C1|) * Y := by ring

private lemma psi_ap_nat (q : ℕ) (hq : 1 ≤ q) (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 2 ≤ X → ∀ a : ℕ, Nat.Coprime a q →
      |(∑ n ∈ (Icc 1 X).filter (fun n : ℕ => n ≡ a [MOD q]), Λ n : ℝ) - (X : ℝ) / (q.totient : ℝ)| ≤
        C * ((X : ℝ) * Real.log X ^ (-A)) := by
  obtain ⟨C, hC0, X0, hC⟩ := psi_ap_large q hq A hA
  set X1 : ℕ := X0 + 3 with hX1
  have hX1pos : (1 : ℝ) < X1 := by rw [hX1]; push_cast; have : (0 : ℝ) ≤ X0 := by positivity
                                   linarith
  have hlogX1 : 0 < Real.log (X1 : ℝ) := Real.log_pos hX1pos
  set K : ℝ := X1 * (Real.log (X1 : ℝ) + 1) with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨max C (K * Real.log (X1 : ℝ) ^ A), le_max_of_le_left hC0, ?_⟩
  intro X hX2 a ha
  by_cases hbig : X1 ≤ X
  · refine (hC X (by omega) hX2 a ha).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by
      have : (0 : ℝ) < Real.log X := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
      positivity)
  · push_neg at hbig
    have hX1' : (1 : ℝ) < X := by exact_mod_cast (by omega : 1 < X)
    have hL : 0 < Real.log X := Real.log_pos hX1'
    have hXle : (X : ℝ) ≤ X1 := by exact_mod_cast hbig.le
    have hLle : Real.log X ≤ Real.log (X1 : ℝ) := Real.log_le_log (by linarith) hXle
    set T : ℝ := ∑ n ∈ (Icc 1 X).filter (fun n : ℕ => n ≡ a [MOD q]), Λ n with hT
    have hT0 : 0 ≤ T := Finset.sum_nonneg fun n _ => ArithmeticFunction.vonMangoldt_nonneg
    have hTle : T ≤ X * Real.log X := by
      calc T ≤ ∑ n ∈ (Icc 1 X).filter (fun n : ℕ => n ≡ a [MOD q]), Real.log X := by
            apply Finset.sum_le_sum
            intro n hn
            have hn' := (Finset.mem_Icc.1 (Finset.mem_filter.1 hn).1)
            calc Λ n ≤ Real.log n := ArithmeticFunction.vonMangoldt_le_log
              _ ≤ Real.log X := Real.log_le_log (by exact_mod_cast hn'.1) (by exact_mod_cast hn'.2)
        _ = (((Icc 1 X).filter (fun n : ℕ => n ≡ a [MOD q])).card : ℝ) * Real.log X := by simp
        _ ≤ (X : ℝ) * Real.log X := by
            apply mul_le_mul_of_nonneg_right _ hL.le
            have : ((Icc 1 X).filter (fun n : ℕ => n ≡ a [MOD q])).card ≤ X := by
              calc _ ≤ (Icc 1 X).card := Finset.card_filter_le _ _
                _ = X := by simp
            exact_mod_cast this
    have hφ1 : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.2 (by omega)
    have hdiff : |T - (X : ℝ) / (q.totient : ℝ)| ≤ K := by
      have h1 : (X : ℝ) / q.totient ≤ X := div_le_self (by positivity) hφ1
      have h2 : (0 : ℝ) ≤ (X : ℝ) / q.totient := by positivity
      rw [abs_le]
      constructor
      · have : 0 ≤ T := hT0
        have hXK : (X : ℝ) ≤ K := by
          rw [hK]; have : (0 : ℝ) ≤ Real.log X1 := hlogX1.le
          nlinarith
        linarith
      · have : (X : ℝ) * Real.log X ≤ X1 * Real.log (X1 : ℝ) :=
          mul_le_mul hXle hLle hL.le (by linarith)
        rw [hK]; nlinarith
    refine hdiff.trans ?_
    have hY : (X : ℝ) * Real.log X ^ (-A) * Real.log (X1 : ℝ) ^ A ≥ 1 := by
      have hpos : 0 < Real.log X ^ A := Real.rpow_pos_of_pos hL _
      have hle : Real.log X ^ A ≤ Real.log (X1 : ℝ) ^ A := Real.rpow_le_rpow hL.le hLle hA.le
      rw [Real.rpow_neg hL.le]
      have : (Real.log X ^ A)⁻¹ * Real.log (X1 : ℝ) ^ A ≥ 1 := by
        rw [inv_mul_eq_div, ge_iff_le, one_le_div hpos]; exact hle
      have hX2' : (2 : ℝ) ≤ X := by exact_mod_cast hX2
      nlinarith
    calc K = K * 1 := (mul_one K).symm
      _ ≤ K * ((X : ℝ) * Real.log X ^ (-A) * Real.log (X1 : ℝ) ^ A) :=
          mul_le_mul_of_nonneg_left hY hK0
      _ = (K * Real.log (X1 : ℝ) ^ A) * ((X : ℝ) * Real.log X ^ (-A)) := by ring
      _ ≤ max C (K * Real.log (X1 : ℝ) ^ A) * ((X : ℝ) * Real.log X ^ (-A)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end P245G51

theorem _root_.P2MRelease.sol_L2MinusVanishing_lemma_5_1_siegel_walfisz (q : ℕ) (hq : 1 ≤ q) (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x → ∀ a : ℕ, Nat.Coprime a q →
      |∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => n ≡ a [MOD q]), (ArithmeticFunction.vonMangoldt n : ℝ) -
          x / (Nat.totient q : ℝ)| ≤ C * x * Real.log x ^ (-A) := by
  obtain ⟨C1, hC1, hC⟩ := P245G51.psi_ap_nat q hq A hA
  obtain ⟨c, hc, hcX⟩ := P245G51.polylog_le A hA.le
  refine ⟨C1 * 2 ^ A + c, ?_⟩
  intro x hx a ha
  set X : ℕ := ⌊x⌋₊ with hXdef
  have hX2 : 2 ≤ X := by
    rw [hXdef]; exact Nat.le_floor (by norm_num; exact hx)
  have hXx : (X : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxX : x < X + 1 := Nat.lt_floor_add_one x
  have hX1 : (1 : ℝ) < X := by exact_mod_cast (by omega : 1 < X)
  have hX2' : (2 : ℝ) ≤ X := by exact_mod_cast hX2
  have hLX : 0 < Real.log X := Real.log_pos hX1
  have hx1 : (1 : ℝ) < x := by linarith
  have hLx : 0 < Real.log x := Real.log_pos hx1
  have hφ1 : (1 : ℝ) ≤ (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.2 (by omega)
  set T : ℝ := ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => n ≡ a [MOD q]), (ArithmeticFunction.vonMangoldt n : ℝ)
    with hT
  have h1 := hC X hX2 a ha
  -- relation between logs
  have hlog : Real.log x ≤ 2 * Real.log X := by
    have : x ≤ (X : ℝ) ^ 2 := by nlinarith
    calc Real.log x ≤ Real.log ((X : ℝ) ^ 2) := Real.log_le_log (by linarith) this
      _ = 2 * Real.log X := by rw [Real.log_pow]; norm_num
  have hpow : (Real.log x / 2) ^ A ≤ Real.log X ^ A :=
    Real.rpow_le_rpow (by positivity) (by linarith) hA.le
  have hYle : (X : ℝ) * Real.log X ^ (-A) ≤ 2 ^ A * (x * Real.log x ^ (-A)) := by
    rw [Real.rpow_neg hLX.le, Real.rpow_neg hLx.le]
    have hp1 : 0 < (Real.log x / 2) ^ A := Real.rpow_pos_of_pos (by positivity) _
    have hp2 : (Real.log x / 2) ^ A = Real.log x ^ A / 2 ^ A := Real.div_rpow hLx.le (by norm_num) _
    have h2A : (0 : ℝ) < 2 ^ A := Real.rpow_pos_of_pos (by norm_num) _
    have hpx : 0 < Real.log x ^ A := Real.rpow_pos_of_pos hLx _
    have : (Real.log X ^ A)⁻¹ ≤ 2 ^ A * (Real.log x ^ A)⁻¹ := by
      calc (Real.log X ^ A)⁻¹ ≤ ((Real.log x / 2) ^ A)⁻¹ := inv_anti₀ hp1 hpow
        _ = 2 ^ A * (Real.log x ^ A)⁻¹ := by rw [hp2]; field_simp
    calc (X : ℝ) * (Real.log X ^ A)⁻¹ ≤ x * (2 ^ A * (Real.log x ^ A)⁻¹) :=
          mul_le_mul hXx this (by positivity) (by linarith)
      _ = 2 ^ A * (x * (Real.log x ^ A)⁻¹) := by ring
  have hone : (1 : ℝ) ≤ c * (x * Real.log x ^ (-A)) := by
    have h3 := hcX x hx1.le
    rw [Real.rpow_neg hLx.le]
    have hpx : 0 < Real.log x ^ A := Real.rpow_pos_of_pos hLx _
    rw [← mul_assoc, mul_comm c x, mul_assoc]
    have : 1 ≤ c * x * (Real.log x ^ A)⁻¹ := by
      rw [← div_eq_mul_inv, one_le_div hpx]; linarith
    linarith [this, show c * x * (Real.log x ^ A)⁻¹ = x * (c * (Real.log x ^ A)⁻¹) by ring]
  have hdx : |x / (Nat.totient q : ℝ) - (X : ℝ) / (Nat.totient q : ℝ)| ≤ 1 := by
    rw [← sub_div, abs_div, abs_of_nonneg (by linarith : (0 : ℝ) ≤ (Nat.totient q : ℝ))]
    rw [abs_of_nonneg (by linarith : 0 ≤ x - X)]
    rw [div_le_one (by linarith)]; linarith
  have hY0 : 0 ≤ x * Real.log x ^ (-A) := by positivity
  calc |T - x / (Nat.totient q : ℝ)|
      ≤ |T - (X : ℝ) / (Nat.totient q : ℝ)| + |x / (Nat.totient q : ℝ) - (X : ℝ) / (Nat.totient q : ℝ)| := by
        have : T - x / (Nat.totient q : ℝ) = (T - (X : ℝ) / (Nat.totient q : ℝ)) -
            (x / (Nat.totient q : ℝ) - (X : ℝ) / (Nat.totient q : ℝ)) := by ring
        rw [this]; exact abs_sub _ _
    _ ≤ C1 * ((X : ℝ) * Real.log X ^ (-A)) + 1 := add_le_add h1 hdx
    _ ≤ C1 * (2 ^ A * (x * Real.log x ^ (-A))) + c * (x * Real.log x ^ (-A)) :=
        add_le_add (mul_le_mul_of_nonneg_left hYle hC1) hone
    _ = (C1 * 2 ^ A + c) * x * Real.log x ^ (-A) := by ring
