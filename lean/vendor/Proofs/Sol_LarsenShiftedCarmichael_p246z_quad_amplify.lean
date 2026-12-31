/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246z_quad_amplify`, Prove2Me theorem 6114c7b4-a693-5c29-b660-5516c432d24a
  https://prove2.me/theorems/6114c7b4-a693-5c29-b660-5516c432d24a
Submission fd8af6cd-7080-490a-b3c7-2dd6cd7f9aa2 by vincentmele,
  submitted 2026-12-30 02:23 UTC, accepted 2026-12-30 02:26 UTC.
Statement by vincentmele, published 2026-12-30 02:22 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 02:26 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246z_quad_amplify`;
  6 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_LarsenShiftedCarmichael_p246z_quad_mean

/-!
Larsen-style amplification for quadratic characters.

Let `w ≥ 0` be weights on `𝔅` with total `W > 0` (multiplicities of a family of pieces). Let `𝒬` be a set of odd
`q ≤ Y₀` with at most `t` prime factors (with multiplicity), each "bad": `J(B | q) = 1` for all `B ∈ 𝔅` but a part of
weight at most `ε₀ W`. If `j ε₀ ≤ 1/4`, every product `n` of `j` distinct elements of `𝒬` is odd, at most `Y₀^j`, and
has `∑_{B} w_B J(B | n) ≥ W/2` (Jacobi symbols are multiplicative in the lower argument). By `p246z_quad_mean` there are
at most `4(Y₀^j + 1)(∑ w²)/W² + 16 M²` such `n`, and a number `n` with `Ω(n) ≤ jt` is the product of at most
`(jt + 1)^{tj}` sets of `j` elements of `𝒬` (remove the least element and recurse; a number `n` has at most
`(Ω(n) + 1)^t` divisors `d` with `Ω(d) ≤ t`). Hence `C(|𝒬|, j) ≤ (jt + 1)^{tj} (4(Y₀^j + 1)(∑ w²)/W² + 16 M²)`.
-/

open LarsenShiftedCarmichael Finset ArithmeticFunction

namespace P246zAmp

private lemma omega_dvd_le {d n : ℕ} (hn : n ≠ 0) (h : d ∣ n) : cardFactors d ≤ cardFactors n := by
  obtain ⟨e, rfl⟩ := h
  have hd : d ≠ 0 := left_ne_zero_of_mul hn
  have he : e ≠ 0 := right_ne_zero_of_mul hn
  rw [cardFactors_mul hd he]; omega

private lemma card_primeFactors_le (n : ℕ) : n.primeFactors.card ≤ cardFactors n := by
  rw [cardFactors_apply, ← Nat.toFinset_factors]
  exact List.toFinset_card_le _

/-- A number `n ≠ 0` has at most `(Ω(n) + 1)^t` divisors `d` with `Ω(d) ≤ t`. -/
private lemma card_small_divisors (t : ℕ) : ∀ n : ℕ, n ≠ 0 →
    (n.divisors.filter fun d => cardFactors d ≤ t).card ≤ (cardFactors n + 1) ^ t := by
  induction t with
  | zero =>
    intro n hn
    have hsub : n.divisors.filter (fun d => cardFactors d ≤ 0) ⊆ {1} := by
      intro d hd
      rw [mem_filter, Nat.mem_divisors] at hd
      rw [mem_singleton]
      have h0 : cardFactors d = 0 := by omega
      rcases cardFactors_eq_zero_iff_eq_zero_or_one.mp h0 with h | h
      · exfalso; rw [h] at hd; exact hn (zero_dvd_iff.mp hd.1.1)
      · exact h
    have := card_le_card hsub
    rw [card_singleton] at this
    simpa using this
  | succ t ih =>
    intro n hn
    have hsub : n.divisors.filter (fun d => cardFactors d ≤ t + 1) ⊆
        {1} ∪ n.primeFactors.biUnion
          (fun p => ((n / p).divisors.filter (fun d => cardFactors d ≤ t)).image (fun d => p * d)) := by
      intro d hd
      rw [mem_filter, Nat.mem_divisors] at hd
      obtain ⟨⟨hdn, _⟩, hΩ⟩ := hd
      by_cases hd1 : d = 1
      · exact mem_union_left _ (mem_singleton.mpr hd1)
      · apply mem_union_right
        rw [mem_biUnion]
        have hp : d.minFac.Prime := Nat.minFac_prime hd1
        have hpd : d.minFac ∣ d := Nat.minFac_dvd d
        refine ⟨d.minFac, Nat.mem_primeFactors.mpr ⟨hp, hpd.trans hdn, hn⟩, ?_⟩
        obtain ⟨e, he⟩ := hpd
        rw [mem_image]
        refine ⟨e, ?_, he.symm⟩
        rw [mem_filter, Nat.mem_divisors]
        obtain ⟨c, hc⟩ := hdn
        have hd0 : d ≠ 0 := by rintro rfl; rw [zero_mul] at hc; exact hn hc
        have he0 : e ≠ 0 := by rintro rfl; rw [mul_zero] at he; exact hd0 he
        have hnp : n / d.minFac = e * c := by
          have hn' : n = d.minFac * (e * c) := by
            calc n = d * c := hc
              _ = d.minFac * e * c := by rw [← he]
              _ = d.minFac * (e * c) := by ring
          rw [hn', Nat.mul_div_cancel_left _ hp.pos]
        refine ⟨⟨⟨c, hnp⟩, ?_⟩, ?_⟩
        · rw [hnp]; exact mul_ne_zero he0 (by rintro rfl; rw [mul_zero] at hc; exact hn hc)
        · have := cardFactors_mul hp.ne_zero he0
          rw [← he, cardFactors_apply_prime hp] at this
          omega
    have hb : 1 ≤ (cardFactors n + 1) ^ t := Nat.one_le_pow _ _ (by omega)
    calc (n.divisors.filter fun d => cardFactors d ≤ t + 1).card
        ≤ ({1} ∪ n.primeFactors.biUnion
          (fun p => ((n / p).divisors.filter (fun d => cardFactors d ≤ t)).image (fun d => p * d))).card :=
          card_le_card hsub
      _ ≤ 1 + ∑ p ∈ n.primeFactors, (((n / p).divisors.filter (fun d => cardFactors d ≤ t)).image (fun d => p * d)).card := by
          refine (card_union_le _ _).trans ?_
          rw [card_singleton]
          exact Nat.add_le_add_left card_biUnion_le 1
      _ ≤ 1 + ∑ p ∈ n.primeFactors, (cardFactors n + 1) ^ t := by
          apply Nat.add_le_add_left
          apply sum_le_sum
          intro p hp
          have hpn := Nat.mem_primeFactors.mp hp
          have hnp0 : n / p ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hpn.2.1) hpn.1.pos).ne'
          calc _ ≤ ((n / p).divisors.filter (fun d => cardFactors d ≤ t)).card := card_image_le
            _ ≤ (cardFactors (n / p) + 1) ^ t := ih (n / p) hnp0
            _ ≤ (cardFactors n + 1) ^ t := by
                apply Nat.pow_le_pow_left
                have := omega_dvd_le hn (Nat.div_dvd_of_dvd hpn.2.1)
                omega
      _ = 1 + n.primeFactors.card * (cardFactors n + 1) ^ t := by rw [sum_const, smul_eq_mul]
      _ ≤ (cardFactors n + 1) ^ (t + 1) := by
          have hpf := card_primeFactors_le n
          rw [pow_succ]
          nlinarith

/-- The number of `j`-subsets of `𝒬` with product `n` is at most `(W + 1)^{t j}` when `Ω(n) ≤ W`. -/
private lemma fiber_le (𝒬 : Finset ℕ) (t : ℕ) (h𝒬 : ∀ q ∈ 𝒬, cardFactors q ≤ t ∧ q ≠ 0) (W : ℕ) :
    ∀ j n, n ≠ 0 → cardFactors n ≤ W →
      ((𝒬.powersetCard j).filter (fun T => ∏ q ∈ T, q = n)).card ≤ (W + 1) ^ (t * j) := by
  intro j
  induction j with
  | zero =>
    intro n _ _
    rw [powersetCard_zero, mul_zero, pow_zero]
    exact (card_filter_le _ _).trans (by simp)
  | succ j ih =>
    intro n hn hW
    set D := 𝒬.filter (fun q => q ∣ n) with hD
    let f : Finset ℕ → (Σ _ : ℕ, Finset ℕ) := fun T =>
      if h : T.Nonempty then ⟨T.min' h, T.erase (T.min' h)⟩ else ⟨0, ∅⟩
    have hmaps : ∀ T ∈ (𝒬.powersetCard (j + 1)).filter (fun T => ∏ q ∈ T, q = n),
        f T ∈ D.sigma (fun m => (𝒬.powersetCard j).filter (fun T => ∏ q ∈ T, q = n / m)) := by
      intro T hT
      rw [mem_filter, mem_powersetCard] at hT
      obtain ⟨⟨hTQ, hTc⟩, hTn⟩ := hT
      have hne : T.Nonempty := by rw [← card_pos, hTc]; omega
      simp only [f, dif_pos hne, mem_sigma]
      have hm := T.min'_mem hne
      have hm0 : T.min' hne ≠ 0 := (h𝒬 _ (hTQ hm)).2
      refine ⟨?_, ?_⟩
      · rw [hD, mem_filter]
        refine ⟨hTQ hm, ?_⟩
        rw [← hTn]; exact dvd_prod_of_mem (fun q => q) hm
      · rw [mem_filter, mem_powersetCard]
        refine ⟨⟨(erase_subset _ _).trans hTQ, by rw [card_erase_of_mem hm, hTc]; rfl⟩, ?_⟩
        have h1 := mul_prod_erase T (fun q => q) hm
        rw [hTn] at h1
        exact Nat.eq_div_of_mul_eq_right hm0 h1
    have hinj : Set.InjOn f ((𝒬.powersetCard (j + 1)).filter (fun T => ∏ q ∈ T, q = n) : Set (Finset ℕ)) := by
      intro T hT T' hT' h
      simp only [coe_filter, Set.mem_setOf_eq, mem_powersetCard] at hT hT'
      have hne : T.Nonempty := by rw [← card_pos, hT.1.2]; omega
      have hne' : T'.Nonempty := by rw [← card_pos, hT'.1.2]; omega
      simp only [f, dif_pos hne, dif_pos hne'] at h
      have h1 : T.min' hne = T'.min' hne' := congrArg Sigma.fst h
      have h2 : T.erase (T.min' hne) = T'.erase (T'.min' hne') := by
        have := congrArg Sigma.snd h
        exact this
      rw [← insert_erase (T.min'_mem hne), ← insert_erase (T'.min'_mem hne'), h2, h1]
    have hcard := card_le_card_of_injOn f hmaps hinj
    rw [card_sigma] at hcard
    have hDcard : D.card ≤ (W + 1) ^ t := by
      have hsub : D ⊆ n.divisors.filter (fun d => cardFactors d ≤ t) := by
        intro q hq
        rw [hD, mem_filter] at hq
        rw [mem_filter, Nat.mem_divisors]
        exact ⟨⟨hq.2, hn⟩, (h𝒬 q hq.1).1⟩
      calc D.card ≤ (n.divisors.filter (fun d => cardFactors d ≤ t)).card := card_le_card hsub
        _ ≤ (cardFactors n + 1) ^ t := card_small_divisors t n hn
        _ ≤ (W + 1) ^ t := Nat.pow_le_pow_left (by omega) t
    calc ((𝒬.powersetCard (j + 1)).filter (fun T => ∏ q ∈ T, q = n)).card
        ≤ ∑ m ∈ D, ((𝒬.powersetCard j).filter (fun T => ∏ q ∈ T, q = n / m)).card := hcard
      _ ≤ ∑ m ∈ D, (W + 1) ^ (t * j) := by
          apply sum_le_sum
          intro m hm
          rw [hD, mem_filter] at hm
          have hm0 : m ≠ 0 := (h𝒬 m hm.1).2
          have hnm0 : n / m ≠ 0 :=
            (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hm.2) (Nat.pos_of_ne_zero hm0)).ne'
          exact ih (n / m) hnm0 ((omega_dvd_le hn (Nat.div_dvd_of_dvd hm.2)).trans hW)
      _ = D.card * (W + 1) ^ (t * j) := by rw [sum_const, smul_eq_mul]
      _ ≤ (W + 1) ^ t * (W + 1) ^ (t * j) := Nat.mul_le_mul_right _ hDcard
      _ = (W + 1) ^ (t * (j + 1)) := by rw [← pow_add]; ring_nf

private lemma jacobi_prod (B : ℤ) (T : Finset ℕ) (hT : ∀ q ∈ T, q ≠ 0) :
    jacobiSym B (∏ q ∈ T, q) = ∏ q ∈ T, jacobiSym B q := by
  induction T using Finset.induction_on with
  | empty => simp [jacobiSym.one_right]
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    have ha0 : a ≠ 0 := hT a (mem_insert_self a s)
    have hs0 : ∏ q ∈ s, q ≠ 0 := prod_ne_zero_iff.mpr (fun q hq => hT q (mem_insert_of_mem hq))
    have : NeZero a := ⟨ha0⟩
    have : NeZero (∏ q ∈ s, q) := ⟨hs0⟩
    rw [jacobiSym.mul_right, ih (fun q hq => hT q (mem_insert_of_mem hq))]

private lemma omega_prod_le (T : Finset ℕ) (t : ℕ) (hT : ∀ q ∈ T, cardFactors q ≤ t ∧ q ≠ 0) :
    cardFactors (∏ q ∈ T, q) ≤ t * T.card := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, card_insert_of_notMem ha]
    have ha0 : a ≠ 0 := (hT a (mem_insert_self a s)).2
    have hs0 : ∏ q ∈ s, q ≠ 0 := prod_ne_zero_iff.mpr (fun q hq => (hT q (mem_insert_of_mem hq)).2)
    rw [cardFactors_mul ha0 hs0]
    have := ih (fun q hq => hT q (mem_insert_of_mem hq))
    have := (hT a (mem_insert_self a s)).1
    nlinarith

end P246zAmp

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246z_quad_amplify (𝔅 : Finset ℕ) (h𝔅 : ∀ B ∈ 𝔅, Odd B ∧ Squarefree B) (M : ℕ) (hM : ∀ B ∈ 𝔅, B ≤ M)
    (w : ℕ → ℝ) (hw : ∀ B ∈ 𝔅, 0 ≤ w B) (hW : 0 < ∑ B ∈ 𝔅, w B) (𝒬 : Finset ℕ) (Y₀ t j : ℕ)
    (h𝒬 : ∀ q ∈ 𝒬, Odd q ∧ q ≤ Y₀ ∧ ArithmeticFunction.cardFactors q ≤ t)
    (ε₀ : ℝ) (hjε : (j : ℝ) * ε₀ ≤ 1 / 4)
    (hbad : ∀ q ∈ 𝒬, ∑ B ∈ 𝔅.filter (fun B : ℕ => jacobiSym (B : ℤ) q ≠ 1), w B ≤ ε₀ * ∑ B ∈ 𝔅, w B) :
    ((𝒬.card.choose j : ℕ) : ℝ) ≤ ((j * t + 1 : ℕ) : ℝ) ^ (t * j) *
      (4 * ((Y₀ : ℝ) ^ j + 1) * (∑ B ∈ 𝔅, w B ^ 2) / (∑ B ∈ 𝔅, w B) ^ 2 + 16 * (M : ℝ) ^ 2) := by
  classical
  have h𝒬0 : ∀ q ∈ 𝒬, cardFactors q ≤ t ∧ q ≠ 0 := fun q hq => ⟨(h𝒬 q hq).2.2, (h𝒬 q hq).1.pos.ne'⟩
  set Im := (𝒬.powersetCard j).image (fun T => ∏ q ∈ T, q) with hIm
  set Q := Y₀ ^ j with hQ
  set W := ∑ B ∈ 𝔅, w B with hWdef
  -- properties of the products
  have hprod : ∀ T ∈ 𝒬.powersetCard j, Odd (∏ q ∈ T, q) ∧ ∏ q ∈ T, q ≤ Q ∧
      cardFactors (∏ q ∈ T, q) ≤ j * t := by
    intro T hT
    rw [mem_powersetCard] at hT
    refine ⟨?_, ?_, ?_⟩
    · exact prod_induction _ Odd (fun a b ha hb => ha.mul hb) odd_one (fun q hq => (h𝒬 q (hT.1 hq)).1)
    · rw [hQ, ← hT.2]
      exact prod_le_pow_card T (fun q => q) Y₀ (fun q hq => (h𝒬 q (hT.1 hq)).2.1)
    · have := P246zAmp.omega_prod_le T t (fun q hq => h𝒬0 q (hT.1 hq))
      rw [hT.2] at this; linarith
  -- each product carries a large weighted character sum
  have hlarge : ∀ T ∈ 𝒬.powersetCard j,
      W / 2 ≤ ∑ B ∈ 𝔅, w B * (jacobiSym (B : ℤ) (∏ q ∈ T, q) : ℝ) := by
    intro T hT
    rw [mem_powersetCard] at hT
    set G := 𝔅.filter (fun B : ℕ => ∀ q ∈ T, jacobiSym (B : ℤ) q = 1) with hG
    have hT0 : ∀ q ∈ T, q ≠ 0 := fun q hq => (h𝒬0 q (hT.1 hq)).2
    -- the weight outside G
    have hbadw : ∑ B ∈ 𝔅 \ G, w B ≤ (j : ℝ) * ε₀ * W := by
      have h1 : ∀ B ∈ 𝔅 \ G, w B ≤ ∑ q ∈ T, (if jacobiSym (B : ℤ) q ≠ 1 then w B else 0) := by
        intro B hB
        rw [mem_sdiff, hG, mem_filter] at hB
        push Not at hB
        obtain ⟨hB𝔅, hBG⟩ := hB
        obtain ⟨q, hqT, hq⟩ := hBG hB𝔅
        calc w B = (if jacobiSym (B : ℤ) q ≠ 1 then w B else 0) := by rw [if_pos hq]
          _ ≤ ∑ q ∈ T, (if jacobiSym (B : ℤ) q ≠ 1 then w B else 0) :=
            single_le_sum (f := fun q => if jacobiSym (B : ℤ) q ≠ 1 then w B else 0)
              (fun q' _ => by split_ifs <;> [exact hw B hB𝔅; exact le_rfl]) hqT
      calc ∑ B ∈ 𝔅 \ G, w B ≤ ∑ B ∈ 𝔅 \ G, ∑ q ∈ T, (if jacobiSym (B : ℤ) q ≠ 1 then w B else 0) :=
            sum_le_sum h1
        _ ≤ ∑ B ∈ 𝔅, ∑ q ∈ T, (if jacobiSym (B : ℤ) q ≠ 1 then w B else 0) := by
            apply sum_le_sum_of_subset_of_nonneg sdiff_subset
            intro B hB _
            apply sum_nonneg; intro q _; split_ifs
            · exact hw B hB
            · exact le_rfl
        _ = ∑ q ∈ T, ∑ B ∈ 𝔅.filter (fun B : ℕ => jacobiSym (B : ℤ) q ≠ 1), w B := by
            rw [sum_comm]; apply sum_congr rfl; intro q _; rw [sum_filter]
        _ ≤ ∑ q ∈ T, ε₀ * W := sum_le_sum (fun q hq => hbad q (hT.1 hq))
        _ = (j : ℝ) * ε₀ * W := by rw [sum_const, hT.2, nsmul_eq_mul]; ring
    have hval : ∀ B ∈ 𝔅, w B * (if B ∈ G then (1 : ℝ) else -1) ≤
        w B * (jacobiSym (B : ℤ) (∏ q ∈ T, q) : ℝ) := by
      intro B hB
      apply mul_le_mul_of_nonneg_left _ (hw B hB)
      rw [P246zAmp.jacobi_prod _ T hT0]
      split_ifs with hBG
      · rw [hG, mem_filter] at hBG
        rw [prod_eq_one hBG.2]; norm_num
      · rcases jacobiSym.trichotomy (B : ℤ) (∏ q ∈ T, q) with e | e | e <;>
          rw [← P246zAmp.jacobi_prod _ T hT0, e] <;> norm_num
    have hGsub : G ⊆ 𝔅 := filter_subset _ _
    have hsum : ∑ B ∈ 𝔅, w B * (if B ∈ G then (1 : ℝ) else -1) = W - 2 * ∑ B ∈ 𝔅 \ G, w B := by
      have e1 : ∑ B ∈ 𝔅, w B * (if B ∈ G then (1 : ℝ) else -1) =
          ∑ B ∈ G, w B - ∑ B ∈ 𝔅 \ G, w B := by
        rw [← sum_sdiff hGsub]
        have a1 : ∑ B ∈ 𝔅 \ G, w B * (if B ∈ G then (1 : ℝ) else -1) = - ∑ B ∈ 𝔅 \ G, w B := by
          rw [← sum_neg_distrib]; apply sum_congr rfl; intro B hB
          rw [mem_sdiff] at hB; rw [if_neg hB.2]; ring
        have a2 : ∑ B ∈ G, w B * (if B ∈ G then (1 : ℝ) else -1) = ∑ B ∈ G, w B := by
          apply sum_congr rfl; intro B hB; rw [if_pos hB]; ring
        rw [a1, a2]; ring
      have e2 : W = ∑ B ∈ G, w B + ∑ B ∈ 𝔅 \ G, w B := by
        rw [hWdef, ← sum_sdiff hGsub]; ring
      rw [e1, e2]; ring
    have := sum_le_sum hval
    rw [hsum] at this
    nlinarith
  -- the number of distinct products
  have hImcard : (Im.card : ℝ) ≤ 4 * ((Q : ℝ) + 1) * (∑ B ∈ 𝔅, w B ^ 2) / W ^ 2 + 16 * (M : ℝ) ^ 2 := by
    have hsub : Im ⊆ (Finset.range (Q + 1)).filter Odd := by
      intro n hn
      rw [hIm, mem_image] at hn
      obtain ⟨T, hT, rfl⟩ := hn
      rw [mem_filter, mem_range]
      exact ⟨Nat.lt_succ_of_le (hprod T hT).2.1, (hprod T hT).1⟩
    have hmean := LarsenShiftedCarmichael.p246z_quad_mean 𝔅 h𝔅 M hM w hw Q
    have hlow : ∀ n ∈ Im, W ^ 2 / 4 ≤ (∑ B ∈ 𝔅, w B * (jacobiSym (B : ℤ) n : ℝ)) ^ 2 := by
      intro n hn
      rw [hIm, mem_image] at hn
      obtain ⟨T, hT, rfl⟩ := hn
      have := hlarge T hT
      have h0 : (0 : ℝ) ≤ W / 2 := by positivity
      nlinarith
    have h1 : (Im.card : ℝ) * (W ^ 2 / 4) ≤
        ∑ n ∈ Im, (∑ B ∈ 𝔅, w B * (jacobiSym (B : ℤ) n : ℝ)) ^ 2 := by
      rw [← nsmul_eq_mul, ← sum_const]; exact sum_le_sum hlow
    have h2 : ∑ n ∈ Im, (∑ B ∈ 𝔅, w B * (jacobiSym (B : ℤ) n : ℝ)) ^ 2 ≤
        ∑ n ∈ (Finset.range (Q + 1)).filter Odd, (∑ B ∈ 𝔅, w B * (jacobiSym (B : ℤ) n : ℝ)) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => sq_nonneg _)
    have h3 := h1.trans (h2.trans hmean)
    have hW2 : (0 : ℝ) < W ^ 2 / 4 := by positivity
    rw [show 4 * ((Q : ℝ) + 1) * (∑ B ∈ 𝔅, w B ^ 2) / W ^ 2 + 16 * (M : ℝ) ^ 2 =
        (((Q : ℝ) + 1) * (∑ B ∈ 𝔅, w B ^ 2) + 4 * (M : ℝ) ^ 2 * W ^ 2) / (W ^ 2 / 4) by
      field_simp; ring]
    rw [le_div_iff₀ hW2]
    push_cast at h3 ⊢
    linarith
  -- fibres
  have hfib : ∀ n ∈ Im, ((𝒬.powersetCard j).filter (fun T => ∏ q ∈ T, q = n)).card ≤ (j * t + 1) ^ (t * j) := by
    intro n hn
    rw [hIm, mem_image] at hn
    obtain ⟨T, hT, rfl⟩ := hn
    exact P246zAmp.fiber_le 𝒬 t h𝒬0 (j * t) j _ (hprod T hT).1.pos.ne' (hprod T hT).2.2
  have hcount : 𝒬.card.choose j ≤ Im.card * (j * t + 1) ^ (t * j) := by
    rw [← card_powersetCard, card_eq_sum_card_image (fun T => ∏ q ∈ T, q) (𝒬.powersetCard j), ← hIm]
    calc ∑ n ∈ Im, ((𝒬.powersetCard j).filter (fun T => ∏ q ∈ T, q = n)).card
        ≤ ∑ n ∈ Im, (j * t + 1) ^ (t * j) := sum_le_sum hfib
      _ = Im.card * (j * t + 1) ^ (t * j) := by rw [sum_const, smul_eq_mul]
  have hcountR : ((𝒬.card.choose j : ℕ) : ℝ) ≤ (Im.card : ℝ) * ((j * t + 1 : ℕ) : ℝ) ^ (t * j) := by
    exact_mod_cast hcount
  have hpow0 : (0 : ℝ) ≤ ((j * t + 1 : ℕ) : ℝ) ^ (t * j) := by positivity
  calc ((𝒬.card.choose j : ℕ) : ℝ) ≤ (Im.card : ℝ) * ((j * t + 1 : ℕ) : ℝ) ^ (t * j) := hcountR
    _ ≤ (4 * ((Q : ℝ) + 1) * (∑ B ∈ 𝔅, w B ^ 2) / W ^ 2 + 16 * (M : ℝ) ^ 2) * ((j * t + 1 : ℕ) : ℝ) ^ (t * j) :=
        mul_le_mul_of_nonneg_right hImcard hpow0
    _ = ((j * t + 1 : ℕ) : ℝ) ^ (t * j) *
          (4 * ((Y₀ : ℝ) ^ j + 1) * (∑ B ∈ 𝔅, w B ^ 2) / (∑ B ∈ 𝔅, w B) ^ 2 + 16 * (M : ℝ) ^ 2) := by
        rw [hQ]; push_cast; ring
