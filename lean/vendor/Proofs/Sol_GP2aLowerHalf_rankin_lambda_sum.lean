/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `GP2aLowerHalf.rankin_lambda_sum`, Prove2Me theorem 55ad6f16-8f64-559e-a6b3-85253730eba7
  https://prove2.me/theorems/55ad6f16-8f64-559e-a6b3-85253730eba7
Submission ec20c2bd-afc8-4c8a-a85f-b3ebb0f14b3c by vincentmele,
  submitted 2026-12-27 13:30 UTC, accepted 2026-12-27 13:32 UTC.
Statement by vincentmele, published 2026-12-27 02:25 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 13:32 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_GP2aLowerHalf_rankin_lambda_sum`;
  5 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2
import Theorems.Thm_GP2aLowerHalf_p244i_divisor_sum

open Finset GP2aLowerHalf

namespace P244I

/-- The `j`-fold elementary sum of nonnegative weights is at most the `j`-th power of the total. -/
private lemma sum_powersetCard_prod_le (w : ℕ → ℝ) (hw : ∀ p, 0 ≤ w p) (P : Finset ℕ) (j : ℕ) :
    ∑ F ∈ P.powersetCard j, ∏ p ∈ F, w p ≤ (∑ p ∈ P, w p) ^ j := by
  induction P using Finset.induction_on generalizing j with
  | empty =>
    cases j with
    | zero => simp
    | succ j => rw [Finset.powersetCard_eq_empty.2 (by simp)]; simp
  | insert a P ha ih =>
    cases j with
    | zero => simp
    | succ j =>
      have hdisj : Disjoint (P.powersetCard (j + 1)) ((P.powersetCard j).image (insert a)) := by
        rw [Finset.disjoint_left]
        intro F hF hF'
        obtain ⟨G, hG, rfl⟩ := Finset.mem_image.1 hF'
        exact ha ((Finset.mem_powersetCard.1 hF).1 (Finset.mem_insert_self a G))
      have hinj : Set.InjOn (insert a) (↑(P.powersetCard j) : Set (Finset ℕ)) := by
        intro F hF G hG h
        have hF' : a ∉ F := fun h' => ha ((Finset.mem_powersetCard.1 hF).1 h')
        have hG' : a ∉ G := fun h' => ha ((Finset.mem_powersetCard.1 hG).1 h')
        have := congrArg (fun H => H.erase a) h
        simpa [Finset.erase_insert hF', Finset.erase_insert hG'] using this
      have hsum2 : ∑ F ∈ (P.powersetCard j).image (insert a), ∏ p ∈ F, w p ≤
          w a * (∑ p ∈ P, w p) ^ j := by
        rw [Finset.sum_image hinj]
        have : ∑ F ∈ P.powersetCard j, ∏ p ∈ insert a F, w p =
            w a * ∑ F ∈ P.powersetCard j, ∏ p ∈ F, w p := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun F hF => ?_
          rw [Finset.prod_insert (fun h' => ha ((Finset.mem_powersetCard.1 hF).1 h'))]
        rw [this]
        exact mul_le_mul_of_nonneg_left (ih j) (hw a)
      rw [Finset.powersetCard_succ_insert ha, Finset.sum_union hdisj, Finset.sum_insert ha]
      have hT : 0 ≤ ∑ p ∈ P, w p := Finset.sum_nonneg fun p _ => hw p
      have h1 := ih (j + 1)
      have h2 : (∑ p ∈ P, w p) ^ j ≤ (w a + ∑ p ∈ P, w p) ^ j :=
        pow_le_pow_left₀ hT (by linarith [hw a]) j
      calc _ ≤ (∑ p ∈ P, w p) ^ (j + 1) + w a * (∑ p ∈ P, w p) ^ j := add_le_add h1 hsum2
        _ ≤ (w a + ∑ p ∈ P, w p) ^ (j + 1) := by
          rw [pow_succ, pow_succ]
          nlinarith [mul_le_mul_of_nonneg_left h2 hT, mul_le_mul_of_nonneg_left h2 (hw a)]

/-- At most `k` primes from `P`, weighted: `(k+1) S^k`. -/
private lemma sum_card_le_prod (w : ℕ → ℝ) (hw : ∀ p, 0 ≤ w p) (P : Finset ℕ) (k : ℕ) (S : ℝ)
    (hS1 : 1 ≤ S) (hS : ∑ p ∈ P, w p ≤ S) :
    ∑ F ∈ P.powerset.filter (fun F => F.card ≤ k), ∏ p ∈ F, w p ≤ ((k : ℝ) + 1) * S ^ k := by
  have hT : 0 ≤ ∑ p ∈ P, w p := Finset.sum_nonneg fun p _ => hw p
  have hmaps : ∀ F ∈ P.powerset.filter (fun F => F.card ≤ k), F.card ∈ Finset.range (k + 1) := by
    intro F hF
    rw [Finset.mem_filter] at hF
    exact Finset.mem_range.2 (by omega)
  have h1 : ∑ F ∈ P.powerset.filter (fun F => F.card ≤ k), ∏ p ∈ F, w p =
      ∑ j ∈ Finset.range (k + 1), ∑ F ∈ P.powersetCard j, ∏ p ∈ F, w p := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) hmaps]
    refine Finset.sum_congr rfl fun j hj => ?_
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext F
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
    have := Finset.mem_range.1 hj
    constructor
    · rintro ⟨⟨h, _⟩, h'⟩; exact ⟨h, h'⟩
    · rintro ⟨h, h'⟩; exact ⟨⟨h, by omega⟩, h'⟩
  rw [h1]
  calc _ ≤ ∑ j ∈ Finset.range (k + 1), S ^ k := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hjk : j ≤ k := by have := Finset.mem_range.1 hj; omega
        calc _ ≤ (∑ p ∈ P, w p) ^ j := sum_powersetCard_prod_le w hw P j
          _ ≤ S ^ j := pow_le_pow_left₀ hT hS j
          _ ≤ S ^ k := pow_le_pow_right₀ hS1 hjk
    _ = ((k : ℝ) + 1) * S ^ k := by simp

private lemma carmLambda_pos (m : ℕ) : 0 < carmLambda m := by
  unfold carmLambda
  apply Nat.pos_of_ne_zero
  intro h
  rw [Finset.lcm_eq_zero_iff] at h
  obtain ⟨p, hp, h0⟩ := h
  have h2 := (Nat.prime_of_mem_primeFactors (Finset.mem_coe.1 hp)).two_le
  have h0' : p - 1 = 0 := h0
  omega

private lemma carmLambda_le (m : ℕ) (hm : Squarefree m) : carmLambda m ≤ m := by
  have h1 : carmLambda m ∣ ∏ p ∈ m.primeFactors, (p - 1) := Finset.lcm_dvd_prod _ _
  have h2 : ∏ p ∈ m.primeFactors, (p - 1) ≤ ∏ p ∈ m.primeFactors, p :=
    Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun p _ => Nat.sub_le p 1)
  rw [Nat.prod_primeFactors_of_squarefree hm] at h2
  have h3 : 0 < ∏ p ∈ m.primeFactors, (p - 1) := Finset.prod_pos fun p hp => by
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    omega
  exact (Nat.le_of_dvd h3 h1).trans h2

private lemma fiber_sum_le (σ : ℝ) (hσ : 0 ≤ σ) (k L : ℕ) (hL : 1 ≤ L) (A : Finset ℕ)
    (hA : ∀ m ∈ A, Squarefree m ∧ m.primeFactors.card ≤ k ∧ ∀ p ∈ m.primeFactors, p - 1 ∣ L) :
    ∑ m ∈ A, (m : ℝ) ^ (-σ) ≤ ((k : ℝ) + 1) * (∑ d ∈ L.divisors, (d : ℝ) ^ (-σ)) ^ k := by
  set P : Finset ℕ := (L.divisors.image (fun d : ℕ => d + 1)).filter Nat.Prime with hP
  have hL0 : L ≠ 0 := by omega
  have hmemP : ∀ m ∈ A, m.primeFactors ∈ P.powerset.filter (fun F => F.card ≤ k) := by
    intro m hm
    obtain ⟨_, hk, hdiv⟩ := hA m hm
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨fun p hp => ?_, hk⟩
    rw [hP, Finset.mem_filter, Finset.mem_image]
    have h2 := (Nat.prime_of_mem_primeFactors hp).two_le
    exact ⟨⟨p - 1, Nat.mem_divisors.2 ⟨hdiv p hp, hL0⟩, by omega⟩, Nat.prime_of_mem_primeFactors hp⟩
  have hinj : Set.InjOn Nat.primeFactors (↑A : Set ℕ) := by
    intro m hm m' hm' h
    rw [← Nat.prod_primeFactors_of_squarefree (hA m hm).1,
      ← Nat.prod_primeFactors_of_squarefree (hA m' hm').1, h]
  have hprod : ∀ m ∈ A, (m : ℝ) ^ (-σ) = ∏ p ∈ m.primeFactors, (p : ℝ) ^ (-σ) := by
    intro m hm
    rw [Real.finsetProd_rpow _ _ (fun p _ => Nat.cast_nonneg p)]
    congr 1
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree (hA m hm).1]
  set S := ∑ d ∈ L.divisors, (d : ℝ) ^ (-σ) with hSdef
  have hS1 : 1 ≤ S := by
    have h1 : ((1 : ℕ) : ℝ) ^ (-σ) ≤ S :=
      Finset.single_le_sum (f := fun d : ℕ => (d : ℝ) ^ (-σ)) (fun d _ => by positivity)
        (Nat.mem_divisors.2 ⟨one_dvd L, hL0⟩)
    simpa using h1
  have hS : ∑ p ∈ P, (p : ℝ) ^ (-σ) ≤ S := by
    have hsub : P ⊆ L.divisors.image (fun d : ℕ => d + 1) := Finset.filter_subset _ _
    calc ∑ p ∈ P, (p : ℝ) ^ (-σ) ≤ ∑ p ∈ L.divisors.image (fun d : ℕ => d + 1), (p : ℝ) ^ (-σ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = ∑ d ∈ L.divisors, (Nat.cast (d + 1) : ℝ) ^ (-σ) :=
          Finset.sum_image (fun a _ b _ h => by simpa using h)
      _ ≤ S := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.pos_of_mem_divisors hd
          have : (d : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by push_cast; linarith
          exact Real.rpow_le_rpow_of_nonpos (by linarith) this (by linarith)
  calc ∑ m ∈ A, (m : ℝ) ^ (-σ) = ∑ m ∈ A, ∏ p ∈ m.primeFactors, (p : ℝ) ^ (-σ) :=
        Finset.sum_congr rfl hprod
    _ = ∑ F ∈ A.image Nat.primeFactors, ∏ p ∈ F, (p : ℝ) ^ (-σ) :=
        (Finset.sum_image (f := fun F : Finset ℕ => ∏ p ∈ F, (p : ℝ) ^ (-σ)) hinj).symm
    _ ≤ ∑ F ∈ P.powerset.filter (fun F => F.card ≤ k), ∏ p ∈ F, (p : ℝ) ^ (-σ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
        intro F hF
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hF
        exact hmemP m hm
    _ ≤ ((k : ℝ) + 1) * S ^ k :=
        sum_card_le_prod (fun p => (p : ℝ) ^ (-σ)) (fun p => by positivity) P k S hS1 hS

end P244I

open P244I in
theorem _root_.P2MRelease.sol_GP2aLowerHalf_rankin_lambda_sum :
    ∃ c : ℝ → ℝ, (∀ σ ∈ Set.Ioo (0 : ℝ) 1, 0 < c σ) ∧
      (∀ K : Set ℝ, K ⊆ Set.Ioo 0 1 → IsCompact K → BddAbove (c '' K)) ∧
      ∀ σ ∈ Set.Ioo (0 : ℝ) 1, ∀ x : ℝ, 3 ≤ x → ∀ X' : ℝ, 1 ≤ X' → X' ≤ x → ∀ k : ℕ, 1 ≤ k →
        ∑ m ∈ (Finset.Icc 1 ⌊X'⌋₊).filter (fun m => Squarefree m ∧ m.primeFactors.card ≤ k),
            (1 : ℝ) / (carmLambda m : ℝ) ≤
          ((k : ℝ) + 1) * (1 + Real.log X') * X' ^ σ * Real.exp (c σ * k * Real.log x ^ (1 - σ)) := by
  obtain ⟨c, hcpos, hcbdd, hc⟩ := GP2aLowerHalf.p244i_divisor_sum
  refine ⟨c, hcpos, hcbdd, ?_⟩
  intro σ hσ x hx X' hX1 hX'x k hk
  obtain ⟨hσ0, hσ1⟩ := hσ
  have hx0 : 0 < x := by linarith
  have hX0 : 0 < X' := by linarith
  set N := ⌊X'⌋₊ with hNdef
  have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast hX1)
  have hNX : (N : ℝ) ≤ X' := Nat.floor_le hX0.le
  set A := (Finset.Icc 1 N).filter (fun m => Squarefree m ∧ m.primeFactors.card ≤ k) with hAdef
  set E := Real.exp (c σ * k * Real.log x ^ (1 - σ)) with hEdef
  have hcσ := hcpos σ ⟨hσ0, hσ1⟩
  have hE0 : 0 < E := Real.exp_pos _
  -- membership in A
  have hAm : ∀ m ∈ A, 1 ≤ m ∧ m ≤ N ∧ Squarefree m ∧ m.primeFactors.card ≤ k := by
    intro m hm
    rw [hAdef, Finset.mem_filter, Finset.mem_Icc] at hm
    exact ⟨hm.1.1, hm.1.2, hm.2.1, hm.2.2⟩
  -- Step 1: `1/λ(m) ≤ X'^σ m^{-σ}/λ(m)`
  have hstep1 : ∀ m ∈ A, (1 : ℝ) / (carmLambda m : ℝ) ≤ X' ^ σ * ((m : ℝ) ^ (-σ) / (carmLambda m : ℝ)) := by
    intro m hm
    obtain ⟨hm1, hmN, _, _⟩ := hAm m hm
    have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    have hmX : (m : ℝ) ≤ X' := le_trans (by exact_mod_cast hmN) hNX
    have hlam : (0 : ℝ) < carmLambda m := by exact_mod_cast carmLambda_pos m
    have h1 : 1 ≤ X' ^ σ * (m : ℝ) ^ (-σ) := by
      rw [Real.rpow_neg (by linarith), ← div_eq_mul_inv, ← Real.div_rpow hX0.le (by linarith)]
      exact Real.one_le_rpow ((one_le_div (by linarith)).2 hmX) hσ0.le
    rw [← mul_div_assoc, div_le_div_iff_of_pos_right hlam]
    exact h1
  -- Step 2: group by `L = λ(m)`
  have hmaps : ∀ m ∈ A, carmLambda m ∈ Finset.Icc 1 N := by
    intro m hm
    obtain ⟨hm1, hmN, hsq, _⟩ := hAm m hm
    exact Finset.mem_Icc.2 ⟨carmLambda_pos m, (carmLambda_le m hsq).trans hmN⟩
  have hgroup : ∑ m ∈ A, X' ^ σ * ((m : ℝ) ^ (-σ) / (carmLambda m : ℝ)) =
      ∑ L ∈ Finset.Icc 1 N, ∑ m ∈ A.filter (fun m => carmLambda m = L),
        X' ^ σ * ((m : ℝ) ^ (-σ) / (carmLambda m : ℝ)) :=
    (Finset.sum_fiberwise_of_maps_to hmaps _).symm
  -- Step 3: each fibre
  have hfib : ∀ L ∈ Finset.Icc 1 N, ∑ m ∈ A.filter (fun m => carmLambda m = L),
        X' ^ σ * ((m : ℝ) ^ (-σ) / (carmLambda m : ℝ)) ≤ X' ^ σ * ((k : ℝ) + 1) * E * (1 / (L : ℝ)) := by
    intro L hL
    obtain ⟨hL1, hLN⟩ := Finset.mem_Icc.1 hL
    have hLR : (0 : ℝ) < L := by exact_mod_cast hL1
    have hLx : (L : ℝ) ≤ x := le_trans (le_trans (by exact_mod_cast hLN) hNX) hX'x
    have hsum : ∑ m ∈ A.filter (fun m => carmLambda m = L), (m : ℝ) ^ (-σ) ≤
        ((k : ℝ) + 1) * (∑ d ∈ L.divisors, (d : ℝ) ^ (-σ)) ^ k := by
      refine fiber_sum_le σ hσ0.le k L hL1 _ (fun m hm => ?_)
      rw [Finset.mem_filter] at hm
      obtain ⟨_, _, hsq, hkm⟩ := hAm m hm.1
      refine ⟨hsq, hkm, fun p hp => ?_⟩
      rw [← hm.2]
      exact Finset.dvd_lcm hp
    have hS : ∑ d ∈ L.divisors, (d : ℝ) ^ (-σ) ≤ Real.exp (c σ * Real.log x ^ (1 - σ)) := by
      refine (hc σ ⟨hσ0, hσ1⟩ L hL1).trans (Real.exp_le_exp.2 ?_)
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ?_ ?_ (by linarith)) hcσ.le
      · exact Real.log_nonneg (by exact_mod_cast hL1)
      · exact Real.log_le_log hLR hLx
    have hSk : (∑ d ∈ L.divisors, (d : ℝ) ^ (-σ)) ^ k ≤ E := by
      have hSnn : 0 ≤ ∑ d ∈ L.divisors, (d : ℝ) ^ (-σ) := Finset.sum_nonneg fun d _ => by positivity
      calc _ ≤ (Real.exp (c σ * Real.log x ^ (1 - σ))) ^ k := pow_le_pow_left₀ hSnn hS k
        _ = E := by rw [← Real.exp_nat_mul, hEdef]; congr 1; ring
    have hinner : ∑ m ∈ A.filter (fun m => carmLambda m = L),
        X' ^ σ * ((m : ℝ) ^ (-σ) / (carmLambda m : ℝ)) =
        X' ^ σ * (1 / (L : ℝ)) * ∑ m ∈ A.filter (fun m => carmLambda m = L), (m : ℝ) ^ (-σ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [(Finset.mem_filter.1 hm).2]
      ring
    rw [hinner]
    have hX'σ : 0 ≤ X' ^ σ := by positivity
    calc _ ≤ X' ^ σ * (1 / (L : ℝ)) * (((k : ℝ) + 1) * E) := by
          refine mul_le_mul_of_nonneg_left (hsum.trans ?_) (by positivity)
          exact mul_le_mul_of_nonneg_left hSk (by positivity)
      _ = _ := by ring
  -- Step 4: harmonic sum
  have hharm : ∑ L ∈ Finset.Icc 1 N, (1 : ℝ) / (L : ℝ) ≤ 1 + Real.log X' := by
    have h1 : ((harmonic N : ℚ) : ℝ) = ∑ L ∈ Finset.Icc 1 N, (1 : ℝ) / (L : ℝ) := by
      rw [harmonic_eq_sum_Icc]; push_cast; simp
    rw [← h1]
    refine (harmonic_le_one_add_log N).trans ?_
    have : Real.log N ≤ Real.log X' := Real.log_le_log (by exact_mod_cast hN1) hNX
    linarith
  calc _ ≤ ∑ m ∈ A, X' ^ σ * ((m : ℝ) ^ (-σ) / (carmLambda m : ℝ)) := Finset.sum_le_sum hstep1
    _ = _ := hgroup
    _ ≤ ∑ L ∈ Finset.Icc 1 N, X' ^ σ * ((k : ℝ) + 1) * E * (1 / (L : ℝ)) := Finset.sum_le_sum hfib
    _ = X' ^ σ * ((k : ℝ) + 1) * E * ∑ L ∈ Finset.Icc 1 N, (1 : ℝ) / (L : ℝ) := by rw [Finset.mul_sum]
    _ ≤ X' ^ σ * ((k : ℝ) + 1) * E * (1 + Real.log X') :=
        mul_le_mul_of_nonneg_left hharm (by positivity)
    _ = _ := by ring
