/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `GP2aLowerHalf.p244i_mid_range`, Prove2Me theorem 05b197d1-ba78-5c59-a250-28b6da41d114
  https://prove2.me/theorems/05b197d1-ba78-5c59-a250-28b6da41d114
Submission 3bd2f05e-d6ff-4d85-b940-2dd317e036b9 by vincentmele,
  submitted 2026-12-27 13:22 UTC, accepted 2026-12-27 13:23 UTC.
Statement by vincentmele, published 2026-12-27 13:04 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 13:23 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_GP2aLowerHalf_p244i_mid_range`;
  4 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2

open Finset GP2aLowerHalf

namespace P244I

/-- A set of integers `≤ N` that are pairwise congruent modulo `Λ` has at most `N/Λ + 1` elements. -/
private lemma card_class_le (N Λ : ℕ) (Q : ℕ → Prop) [DecidablePred Q]
    (hQ : ∀ r r', Q r → Q r' → r ≡ r' [MOD Λ]) :
    ((Finset.Icc 1 N).filter Q).card ≤ N / Λ + 1 := by
  have := Finset.card_le_card_of_injOn (s := (Finset.Icc 1 N).filter Q) (t := Finset.range (N / Λ + 1))
    (fun r => r / Λ) (fun r hr => ?_) (fun r hr r' hr' h => ?_)
  · simpa using this
  · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hr
    simp only [Finset.coe_range, Set.mem_Iio]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right hr.1.2)
  · simp only [Finset.mem_coe, Finset.mem_filter] at hr hr'
    have h1 : r % Λ = r' % Λ := hQ r r' hr.2 hr'.2
    have e1 := Nat.div_add_mod r Λ
    have e2 := Nat.div_add_mod r' Λ
    have h' : r / Λ = r' / Λ := h
    rw [h', h1] at e1
    omega

/-- Choose a minimal set of prime factors whose product reaches `Y`: the product is `< Y * Z`. -/
private lemma greedy (n : ℕ) (hsq : Squarefree n) (Y Z : ℝ) (hY : 1 < Y) (hZ : 0 < Z) (hnY : Y ≤ n)
    (hp : ∀ p ∈ n.primeFactors, (p : ℝ) ≤ Z) :
    ∃ S ⊆ n.primeFactors, Y ≤ ((∏ p ∈ S, p : ℕ) : ℝ) ∧ ((∏ p ∈ S, p : ℕ) : ℝ) < Y * Z := by
  classical
  set C := n.primeFactors.powerset.filter (fun S => Y ≤ ((∏ p ∈ S, p : ℕ) : ℝ)) with hC
  have hne : C.Nonempty := by
    refine ⟨n.primeFactors, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 subset_rfl, ?_⟩⟩
    rw [Nat.prod_primeFactors_of_squarefree hsq]; exact hnY
  obtain ⟨S, hSC, hmin⟩ := Finset.exists_min_image C Finset.card hne
  obtain ⟨hSsub, hSY⟩ := Finset.mem_filter.1 hSC
  have hSsub' := Finset.mem_powerset.1 hSsub
  have hSne : S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp at hSY
    linarith
  obtain ⟨p, hpS⟩ := hSne
  refine ⟨S, hSsub', hSY, ?_⟩
  have hlt : ((∏ q ∈ S.erase p, q : ℕ) : ℝ) < Y := by
    by_contra hge
    push_neg at hge
    have hmem : S.erase p ∈ C := Finset.mem_filter.2 ⟨Finset.mem_powerset.2
      ((Finset.erase_subset p S).trans hSsub'), hge⟩
    have := hmin _ hmem
    rw [Finset.card_erase_of_mem hpS] at this
    have : 0 < S.card := Finset.card_pos.2 ⟨p, hpS⟩
    omega
  have hpZ : (p : ℝ) ≤ Z := hp p (hSsub' hpS)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors (hSsub' hpS)).pos
  have hprod : ((∏ q ∈ S, q : ℕ) : ℝ) = p * ((∏ q ∈ S.erase p, q : ℕ) : ℝ) := by
    rw [← Finset.mul_prod_erase S (fun q => q) hpS]; push_cast; rfl
  have hq0 : (0 : ℝ) ≤ ((∏ q ∈ S.erase p, q : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [hprod]
  calc (p : ℝ) * ((∏ q ∈ S.erase p, q : ℕ) : ℝ) ≤ Z * ((∏ q ∈ S.erase p, q : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right hpZ hq0
    _ < Z * Y := mul_lt_mul_of_pos_left hlt hZ
    _ = Y * Z := mul_comm _ _

private lemma carm_dvd (n p : ℕ) (hn : ABCarmichael.IsABCarmichael 1 1 n) (hp : p ∈ n.primeFactors) :
    (p - 1) ∣ (n - 1) := by
  obtain ⟨hn1, hnp, hsq, hne, hdiv⟩ := hn
  have h1 := hdiv p hp
  have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
  have : (((p - 1 : ℕ)) : ℤ) ∣ (((n - 1 : ℕ)) : ℤ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    simpa using h1
  exact_mod_cast this

end P244I

private lemma carmLambda_pos' (m : ℕ) : 0 < carmLambda m := by
  unfold carmLambda
  apply Nat.pos_of_ne_zero
  intro h
  rw [Finset.lcm_eq_zero_iff] at h
  obtain ⟨p, hp, h0⟩ := h
  have h2 := (Nat.prime_of_mem_primeFactors (Finset.mem_coe.1 hp)).two_le
  have h0' : p - 1 = 0 := h0
  omega

open P244I in
theorem _root_.P2MRelease.sol_GP2aLowerHalf_p244i_mid_range (x t s : ℝ) (k : ℕ) (hx : 1 < x) (ht : 0 < t) :
    ({n : ℕ | ABCarmichael.IsABCarmichael 1 1 n ∧ n.primeFactors.card = k ∧ (n : ℝ) ≤ x ∧
        x ^ t ≤ (n : ℝ) ∧ ∀ p : ℕ, p.Prime → p ∣ n → (p : ℝ) ≤ x ^ s}.ncard : ℝ) ≤
      x ^ (t + s) + x ^ (1 - t) *
        ∑ m ∈ (Finset.Icc 1 ⌊x ^ (t + s)⌋₊).filter
          (fun m => Squarefree m ∧ m.primeFactors.card ≤ k), (1 : ℝ) / (carmLambda m : ℝ) := by
  have hx0 : 0 < x := by linarith
  have hY : 1 < x ^ t := Real.one_lt_rpow hx ht
  have hZ : 0 < x ^ s := Real.rpow_pos_of_pos hx0 s
  have hXY : x ^ (t + s) = x ^ t * x ^ s := Real.rpow_add hx0 t s
  set Y := x ^ t with hYdef
  set Z := x ^ s with hZdef
  set X' := x ^ (t + s) with hX'def
  set M : Finset ℕ := (Finset.Icc 1 ⌊X'⌋₊).filter
    (fun m => Squarefree m ∧ m.primeFactors.card ≤ k ∧ Y ≤ (m : ℝ)) with hM
  set R : ℕ → Finset ℕ := fun m =>
    (Finset.Icc 1 ⌊x / (m : ℝ)⌋₊).filter (fun r => m * r ≡ 1 [MOD carmLambda m]) with hR
  set U : Finset ℕ := M.biUnion (fun m => (R m).image (fun r => m * r)) with hU
  have hsub : {n : ℕ | ABCarmichael.IsABCarmichael 1 1 n ∧ n.primeFactors.card = k ∧ (n : ℝ) ≤ x ∧
        Y ≤ (n : ℝ) ∧ ∀ p : ℕ, p.Prime → p ∣ n → (p : ℝ) ≤ Z} ⊆ ↑U := by
    intro n hn
    obtain ⟨hnC, hnk, hnx, hnY, hnZ⟩ := hn
    have hsq : Squarefree n := hnC.2.2.1
    have hn1 : 1 < n := hnC.1
    obtain ⟨S, hSsub, hSY, hSlt⟩ := greedy n hsq Y Z hY hZ hnY
      (fun p hp => hnZ p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp))
    set m : ℕ := ∏ p ∈ S, p with hmdef
    have hSprime : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hSsub hp)
    have hmn : m ∣ n := by
      have := Finset.prod_dvd_prod_of_subset S n.primeFactors (fun p => p) hSsub
      rwa [Nat.prod_primeFactors_of_squarefree hsq] at this
    have hmpf : m.primeFactors = S := Nat.primeFactors_prod hSprime
    have hmsq : Squarefree m := Squarefree.squarefree_of_dvd hmn hsq
    have hmY : Y ≤ (m : ℝ) := hSY
    have hm1 : 1 ≤ m := by
      have : (1 : ℝ) ≤ m := by linarith
      exact_mod_cast this
    have hmX : (m : ℝ) ≤ X' := by rw [hXY]; nlinarith
    have hmM : m ∈ M := by
      rw [hM, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨hm1, Nat.le_floor hmX⟩, hmsq, ?_, hmY⟩
      rw [hmpf]
      calc S.card ≤ n.primeFactors.card := Finset.card_le_card hSsub
        _ = k := hnk
    obtain ⟨r, hr⟩ := id hmn
    have hm0 : 0 < m := hm1
    have hr1 : 1 ≤ r := by
      rcases Nat.eq_zero_or_pos r with h | h
      · subst h; omega
      · exact h
    have hrx : (r : ℝ) ≤ x / m := by
      rw [le_div_iff₀ (by exact_mod_cast hm0)]
      have : (m : ℝ) * r = n := by exact_mod_cast hr.symm
      linarith
    have hdvd : carmLambda m ∣ n - 1 := by
      unfold carmLambda
      refine Finset.lcm_dvd fun p hp => ?_
      refine carm_dvd n p hnC ?_
      exact Nat.primeFactors_mono hmn (by omega) hp
    have hcong : m * r ≡ 1 [MOD carmLambda m] := by
      rw [← hr]
      exact ((Nat.modEq_iff_dvd' (by omega)).2 hdvd).symm
    simp only [hU, Finset.coe_biUnion, Finset.mem_coe, Set.mem_iUnion, Finset.mem_image]
    refine ⟨m, hmM, r, ?_, hr.symm⟩
    rw [hR, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hr1, Nat.le_floor hrx⟩, hcong⟩
  have hcard : ({n : ℕ | ABCarmichael.IsABCarmichael 1 1 n ∧ n.primeFactors.card = k ∧ (n : ℝ) ≤ x ∧
        Y ≤ (n : ℝ) ∧ ∀ p : ℕ, p.Prime → p ∣ n → (p : ℝ) ≤ Z}.ncard : ℝ) ≤ (U.card : ℝ) := by
    exact_mod_cast (Set.ncard_le_ncard hsub (Finset.finite_toSet U)).trans (by rw [Set.ncard_coe_finset])
  refine hcard.trans ?_
  -- the size of each class `R m`
  have hRcard : ∀ m ∈ M, ((R m).card : ℝ) ≤ x ^ (1 - t) * (1 / (carmLambda m : ℝ)) + 1 := by
    intro m hm
    obtain ⟨hmI, hmsq, hmk, hmY⟩ := (Finset.mem_filter.1 hm)
    have hm0 : (0 : ℝ) < m := lt_of_lt_of_le (by linarith) hmY
    have hlam : (0 : ℝ) < carmLambda m := by exact_mod_cast carmLambda_pos' m
    have hQ : ∀ r r', m * r ≡ 1 [MOD carmLambda m] → m * r' ≡ 1 [MOD carmLambda m] →
        r ≡ r' [MOD carmLambda m] := by
      intro r r' h1 h2
      have hg : Nat.gcd (carmLambda m) m = 1 := by
        have h3 : Nat.Coprime (m * r) (carmLambda m) := by
          have := h1.gcd_eq
          simpa using this
        exact (Nat.Coprime.coprime_dvd_left (dvd_mul_right m r) h3).symm
      exact Nat.ModEq.cancel_left_of_coprime hg (h1.trans h2.symm)
    have h1 := card_class_le ⌊x / (m : ℝ)⌋₊ (carmLambda m)
      (fun r => m * r ≡ 1 [MOD carmLambda m]) hQ
    have h2 : (((R m).card : ℕ) : ℝ) ≤ ((⌊x / (m : ℝ)⌋₊ / carmLambda m : ℕ) : ℝ) + 1 := by exact_mod_cast h1
    refine h2.trans ?_
    have h3 : ((⌊x / (m : ℝ)⌋₊ / carmLambda m : ℕ) : ℝ) ≤ (⌊x / (m : ℝ)⌋₊ : ℝ) / (carmLambda m : ℝ) :=
      Nat.cast_div_le
    have h4 : (⌊x / (m : ℝ)⌋₊ : ℝ) ≤ x / m := Nat.floor_le (by positivity)
    have h5 : x / (m : ℝ) ≤ x ^ (1 - t) := by
      rw [Real.rpow_sub hx0, Real.rpow_one]
      exact div_le_div_of_nonneg_left hx0.le (by linarith) hmY
    calc ((⌊x / (m : ℝ)⌋₊ / carmLambda m : ℕ) : ℝ) + 1 ≤ (⌊x / (m : ℝ)⌋₊ : ℝ) / (carmLambda m : ℝ) + 1 := by
          linarith
      _ ≤ x ^ (1 - t) / (carmLambda m : ℝ) + 1 := by
          have := div_le_div_of_nonneg_right (h4.trans h5) hlam.le
          linarith
      _ = x ^ (1 - t) * (1 / (carmLambda m : ℝ)) + 1 := by ring
  have hUM : (U.card : ℝ) ≤ ∑ m ∈ M, ((R m).card : ℝ) := by
    have : U.card ≤ ∑ m ∈ M, (R m).card := by
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun m _ => ?_)
      exact Finset.card_image_le
    exact_mod_cast this
  have hMcard : (M.card : ℝ) ≤ X' := by
    have h1 : M.card ≤ ⌊X'⌋₊ := by
      refine (Finset.card_le_card (Finset.filter_subset _ _)).trans ?_
      simp
    exact (by exact_mod_cast h1 : (M.card : ℝ) ≤ ⌊X'⌋₊).trans (Nat.floor_le (by positivity))
  have hMsum : ∑ m ∈ M, (1 : ℝ) / (carmLambda m : ℝ) ≤
      ∑ m ∈ (Finset.Icc 1 ⌊X'⌋₊).filter (fun m => Squarefree m ∧ m.primeFactors.card ≤ k),
        (1 : ℝ) / (carmLambda m : ℝ) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun m _ _ => ?_)
    · intro m hm
      rw [Finset.mem_filter] at hm
      obtain ⟨h1, h2, h3, _⟩ := hm
      exact Finset.mem_filter.2 ⟨h1, h2, h3⟩
    · have : (0 : ℝ) < carmLambda m := by exact_mod_cast carmLambda_pos' m
      positivity
  calc (U.card : ℝ) ≤ ∑ m ∈ M, ((R m).card : ℝ) := hUM
    _ ≤ ∑ m ∈ M, (x ^ (1 - t) * (1 / (carmLambda m : ℝ)) + 1) := Finset.sum_le_sum hRcard
    _ = x ^ (1 - t) * ∑ m ∈ M, (1 : ℝ) / (carmLambda m : ℝ) + M.card := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp
    _ ≤ x ^ (1 - t) * ∑ m ∈ (Finset.Icc 1 ⌊X'⌋₊).filter
          (fun m => Squarefree m ∧ m.primeFactors.card ≤ k), (1 : ℝ) / (carmLambda m : ℝ) + X' := by
        have := mul_le_mul_of_nonneg_left hMsum (Real.rpow_nonneg hx0.le (1 - t))
        linarith
    _ = _ := by ring
