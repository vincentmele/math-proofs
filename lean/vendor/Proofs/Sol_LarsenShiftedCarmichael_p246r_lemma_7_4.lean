/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246r_lemma_7_4`, Prove2Me theorem 553ec41d-84e4-5f81-ae2a-cab077889b49
  https://prove2.me/theorems/553ec41d-84e4-5f81-ae2a-cab077889b49
Submission 9ed03ce8-c195-4278-b371-4e6592e6559c by vincentmele,
  submitted 2026-12-30 01:01 UTC, accepted 2026-12-30 01:03 UTC.
Statement by vincentmele, published 2026-12-30 00:44 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 01:03 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246r_lemma_7_4`;
  2 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_LarsenShiftedCarmichael_lemma_7_1_ksubset

/-!
# Lemma 7.4: a variance bound from typicality

`n = ∏_{q ∈ T} q`, `s = |T|`, `χ` a character modulo `n`. The sum of `χ` over the products of `2s` distinct elements
of `Q₀` only sees the elements of `Ω = Q₀ \ T`, and equals `e(2sβ) Σ_U e(Σ_{q∈U} u_q)` with
`u_q ≡ β_q - β (mod 1)`, `|u_q| = ‖β_q - β‖`. Lemma 7.1 bounds it below by `C(|Ω|,2s)(1 - 4π² s MS)`; typicality
and `C(|Ω|,2s) ≥ C(|Q₀|,2s)/2` give `MS ≥ 1/(8π² s)`.
-/

namespace LarsenShiftedCarmichael

open Finset

/-- `C(n, k) ≥ C(n+1, k) (1 - k/(n+1))`. -/
private theorem choose_succ_ratio (n k : ℕ) :
    ((n + 1).choose k : ℝ) * (1 - (k : ℝ) / (n + 1)) ≤ (n.choose k : ℝ) := by
  have h := Nat.choose_mul_succ_eq n k
  have hpos : (0 : ℝ) < n + 1 := by positivity
  rcases Nat.lt_or_ge (n + 1) k with hk | hk
  · have : (n + 1).choose k = 0 := Nat.choose_eq_zero_of_lt hk
    rw [this]; simp
  · have hcast : ((n.choose k * (n + 1) : ℕ) : ℝ) = (((n + 1).choose k * (n + 1 - k) : ℕ) : ℝ) := by
      rw [h]
    push_cast [Nat.cast_sub hk] at hcast
    rw [show (1 : ℝ) - (k : ℝ) / (n + 1) = ((n : ℝ) + 1 - k) / (n + 1) by field_simp]
    rw [mul_div_assoc', div_le_iff₀ hpos]
    linarith

/-- `C(N - s, k) ≥ C(N, k) (1 - s k/(N - s + 1))` for `s ≤ N`. -/
private theorem choose_sub_ratio (N k : ℕ) : ∀ s : ℕ, s ≤ N →
    (N.choose k : ℝ) * (1 - (s : ℝ) * k / (N - s + 1)) ≤ ((N - s).choose k : ℝ) := by
  intro s
  induction s with
  | zero => intro _; simp
  | succ s ih =>
    intro hs
    have ih' := ih (by omega)
    have hstep := choose_succ_ratio (N - (s + 1)) k
    have he : N - (s + 1) + 1 = N - s := by omega
    rw [he] at hstep
    have hNs : ((N - (s + 1) : ℕ) : ℝ) = (N : ℝ) - (s + 1) := by rw [Nat.cast_sub hs]; push_cast; ring
    have hNs' : ((N - s : ℕ) : ℝ) = (N : ℝ) - s := by rw [Nat.cast_sub (by omega)]
    rw [hNs] at hstep
    have hd1 : (0 : ℝ) < (N : ℝ) - (s + 1) + 1 := by
      have : ((s + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hs
      push_cast at this; linarith
    have hd0 : (0 : ℝ) < (N : ℝ) - s + 1 := by linarith
    have hC0 : (0 : ℝ) ≤ (N.choose k : ℝ) := by positivity
    have hk0 : (0 : ℝ) ≤ k := by positivity
    -- combine: C(N-s-1,k) ≥ C(N-s,k)(1 - k/(N-s)) ≥ C(N,k)(1 - sk/(N-s+1))(1 - k/(N-s))
    by_cases hneg : (1 : ℝ) - (k : ℝ) / ((N : ℝ) - (s + 1) + 1) < 0
    · -- then the claimed lower bound is negative
      have : (1 : ℝ) - ((s + 1 : ℕ) : ℝ) * k / ((N : ℝ) - ((s + 1 : ℕ) : ℝ) + 1) < 0 := by
        push_cast
        have h1 : (k : ℝ) / ((N : ℝ) - (s + 1) + 1) ≤ (s + 1) * k / ((N : ℝ) - (s + 1) + 1) := by
          apply div_le_div_of_nonneg_right _ hd1.le
          nlinarith
        linarith
      have : (N.choose k : ℝ) * (1 - ((s + 1 : ℕ) : ℝ) * k / ((N : ℝ) - ((s + 1 : ℕ) : ℝ) + 1)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hC0 this.le
      have hpos : (0 : ℝ) ≤ ((N - (s + 1)).choose k : ℝ) := by positivity
      push_cast at this ⊢
      linarith
    · push Not at hneg
      have hm : ((N - s).choose k : ℝ) * (1 - (k : ℝ) / ((N : ℝ) - (s + 1) + 1)) ≤
          ((N - (s + 1)).choose k : ℝ) := by
        have := hstep
        rw [show (((N : ℝ) - (s + 1)) + 1) = (N : ℝ) - (s + 1) + 1 by ring] at this
        exact this
      have hm2 : (N.choose k : ℝ) * (1 - (s : ℝ) * k / (N - s + 1)) * (1 - (k : ℝ) / ((N : ℝ) - (s + 1) + 1)) ≤
          ((N - s).choose k : ℝ) * (1 - (k : ℝ) / ((N : ℝ) - (s + 1) + 1)) :=
        mul_le_mul_of_nonneg_right ih' hneg
      have hbern : (1 - ((s + 1 : ℕ) : ℝ) * k / ((N : ℝ) - ((s + 1 : ℕ) : ℝ) + 1)) ≤
          (1 - (s : ℝ) * k / (N - s + 1)) * (1 - (k : ℝ) / ((N : ℝ) - (s + 1) + 1)) := by
        push_cast
        have e1 : (s : ℝ) * k / (N - s + 1) ≤ (s : ℝ) * k / ((N : ℝ) - (s + 1) + 1) := by
          apply div_le_div_of_nonneg_left (by positivity) hd1 (by linarith)
        have e2 : ((s : ℝ) + 1) * k / ((N : ℝ) - (s + 1) + 1) =
            (s : ℝ) * k / ((N : ℝ) - (s + 1) + 1) + (k : ℝ) / ((N : ℝ) - (s + 1) + 1) := by
          field_simp
        rw [e2]
        have e3 : 0 ≤ (s : ℝ) * k / (N - s + 1) * ((k : ℝ) / ((N : ℝ) - (s + 1) + 1)) := by positivity
        nlinarith
      calc (N.choose k : ℝ) * (1 - ((s + 1 : ℕ) : ℝ) * k / ((N : ℝ) - ((s + 1 : ℕ) : ℝ) + 1))
          ≤ (N.choose k : ℝ) * ((1 - (s : ℝ) * k / (N - s + 1)) *
              (1 - (k : ℝ) / ((N : ℝ) - (s + 1) + 1))) := mul_le_mul_of_nonneg_left hbern hC0
        _ = (N.choose k : ℝ) * (1 - (s : ℝ) * k / (N - s + 1)) *
              (1 - (k : ℝ) / ((N : ℝ) - (s + 1) + 1)) := by ring
        _ ≤ ((N - (s + 1)).choose k : ℝ) := le_trans hm2 hm

end LarsenShiftedCarmichael

open LarsenShiftedCarmichael Finset

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246r_lemma_7_4 (Q₀ T : Finset ℕ) (hQ : ∀ q ∈ Q₀, q.Prime) (hT : T ⊆ Q₀) (hs : 1 ≤ T.card)
    (hN : 4 * T.card ^ 2 + 2 * T.card ≤ Q₀.card)
    (χ : DirichletCharacter ℂ (∏ q ∈ T, q))
    (htyp : ‖∑ U ∈ Q₀.powersetCard (2 * T.card), χ ((∏ q ∈ U, q : ℕ) : ZMod (∏ q ∈ T, q))‖ ≤
      (Q₀.card.choose (2 * T.card) : ℝ) / 4)
    (β : ℝ) :
    ((Q₀ \ T).card : ℝ) ≤ 8 * Real.pi ^ 2 * T.card *
      ∑ q ∈ Q₀ \ T, distNearestInt (Complex.arg (χ (q : ZMod (∏ q ∈ T, q))) / (2 * Real.pi) - β) ^ 2 := by
  classical
  have hΩcard : (Q₀ \ T).card = Q₀.card - T.card := Finset.card_sdiff_of_subset hT
  have hsN : T.card ≤ Q₀.card := by nlinarith
  -- coprimality of the elements of Ω with n
  have hcop : ∀ q ∈ Q₀ \ T, Nat.Coprime q (∏ q ∈ T, q) := by
    intro q hq
    obtain ⟨hq0, hqT⟩ := Finset.mem_sdiff.1 hq
    refine Nat.Coprime.prod_right fun r hr => ?_
    exact (Nat.coprime_primes (hQ q hq0) (hQ r (hT hr))).2 (fun h => hqT (h ▸ hr))
  have hunit : ∀ q ∈ Q₀ \ T, IsUnit (q : ZMod (∏ q ∈ T, q)) :=
    fun q hq => (ZMod.isUnit_iff_coprime q _).2 (hcop q hq)
  -- β_q and u_q
  obtain ⟨βq, hβq⟩ : ∃ f : ℕ → ℝ, f = fun q : ℕ => Complex.arg (χ ((q : ℕ) : ZMod (∏ q ∈ T, q))) / (2 * Real.pi) :=
    ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ f : ℕ → ℝ, f = fun q => (βq q - β) - (round (βq q - β) : ℝ) := ⟨_, rfl⟩
  have hχq : ∀ q ∈ Q₀ \ T, χ (q : ZMod (∏ q ∈ T, q)) = ephase (βq q) := by
    intro q hq
    have h1 : ‖χ (q : ZMod (∏ q ∈ T, q))‖ = 1 := by
      have := DirichletCharacter.unit_norm_eq_one χ (hunit q hq).unit
      simpa using this
    have h2 := Complex.norm_mul_exp_arg_mul_I (χ (q : ZMod (∏ q ∈ T, q)))
    rw [h1] at h2
    simp only [Complex.ofReal_one, one_mul] at h2
    rw [ephase, ← h2]
    congr 1
    rw [hβq]
    push_cast
    field_simp
  have hephase_int : ∀ (x : ℝ) (m : ℤ), ephase (x + m) = ephase x := by
    intro x m
    simp only [ephase]
    push_cast
    rw [show 2 * (Real.pi : ℂ) * Complex.I * ((x : ℂ) + m) =
        2 * Real.pi * Complex.I * x + m * (2 * Real.pi * Complex.I) by ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hephase_add : ∀ x y : ℝ, ephase (x + y) = ephase x * ephase y := by
    intro x y
    simp only [ephase]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hephase_sum : ∀ (U : Finset ℕ) (f : ℕ → ℝ), ephase (∑ q ∈ U, f q) = ∏ q ∈ U, ephase (f q) := by
    intro U f
    induction U using Finset.induction_on with
    | empty => simp [ephase]
    | insert a U ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, hephase_add, ih]
  -- the sum only sees Ω
  have hvanish : ∀ U ∈ Q₀.powersetCard (2 * T.card), U ∉ (Q₀ \ T).powersetCard (2 * T.card) →
      χ ((∏ q ∈ U, q : ℕ) : ZMod (∏ q ∈ T, q)) = 0 := by
    intro U hU hUΩ
    obtain ⟨hUQ, hUk⟩ := Finset.mem_powersetCard.1 hU
    have : ¬ U ⊆ Q₀ \ T := fun h => hUΩ (Finset.mem_powersetCard.2 ⟨h, hUk⟩)
    obtain ⟨q, hqU, hqΩ⟩ := Finset.not_subset.1 this
    have hqT : q ∈ T := by
      by_contra h
      exact hqΩ (Finset.mem_sdiff.2 ⟨hUQ hqU, h⟩)
    apply MulChar.map_nonunit
    rw [ZMod.isUnit_iff_coprime]
    intro hc
    have hq1 : q ∣ ∏ q ∈ U, q := Finset.dvd_prod_of_mem _ hqU
    have hq2 : q ∣ ∏ q ∈ T, q := Finset.dvd_prod_of_mem _ hqT
    have := Nat.Coprime.coprime_dvd_left hq1 hc
    have := Nat.Coprime.coprime_dvd_right hq2 this
    exact (Nat.Prime.ne_one (hQ q (hT hqT))) ((Nat.coprime_self q).1 this)
  have hsum_eq : ∑ U ∈ Q₀.powersetCard (2 * T.card), χ ((∏ q ∈ U, q : ℕ) : ZMod (∏ q ∈ T, q)) =
      ephase ((2 * T.card : ℕ) * β) *
        ∑ U ∈ (Q₀ \ T).powersetCard (2 * T.card), ephase (∑ q ∈ U, u q) := by
    rw [← Finset.sum_subset (Finset.powersetCard_mono Finset.sdiff_subset)
      (fun U hU hUΩ => hvanish U hU hUΩ), Finset.mul_sum]
    refine Finset.sum_congr rfl fun U hU => ?_
    obtain ⟨hUΩ, hUk⟩ := Finset.mem_powersetCard.1 hU
    rw [Nat.cast_prod, map_prod, Finset.prod_congr rfl (fun q hq => hχq q (hUΩ hq)), ← hephase_sum,
      ← hephase_add]
    have : ∑ q ∈ U, βq q =
        (((2 * T.card : ℕ) : ℝ) * β + ∑ q ∈ U, u q) + ((∑ q ∈ U, round (βq q - β) : ℤ) : ℝ) := by
      rw [hu]
      push_cast
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, hUk]
      simp only [nsmul_eq_mul]
      push_cast
      ring
    rw [this, hephase_int]
  -- Lemma 7.1 on Ω, transported to Fin |Ω|
  have e_inj : Function.Injective (fun i : Fin (Q₀ \ T).card => ((Q₀ \ T).equivFin.symm i).1) := by
    intro i j h
    exact (Q₀ \ T).equivFin.symm.injective (Subtype.ext h)
  let e : Fin (Q₀ \ T).card ↪ ℕ := ⟨fun i => ((Q₀ \ T).equivFin.symm i).1, e_inj⟩
  have hmapΩ : (Finset.univ : Finset (Fin (Q₀ \ T).card)).map e = Q₀ \ T := by
    ext q
    simp only [Finset.mem_map, Finset.mem_univ, true_and, e, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨i, rfl⟩; exact ((Q₀ \ T).equivFin.symm i).2
    · intro hq; exact ⟨(Q₀ \ T).equivFin ⟨q, hq⟩, by simp⟩
  have hk1 : 1 ≤ 2 * T.card := by omega
  have hkm : 2 * T.card ≤ (Q₀ \ T).card := by
    rw [hΩcard]
    have : 3 * T.card ≤ 4 * T.card ^ 2 + 2 * T.card := by nlinarith
    omega
  have h71 := lemma_7_1_ksubset (Q₀ \ T).card (fun i => u (e i)) (2 * T.card) hk1 hkm
    ((∑ i, u (e i)) / (Q₀ \ T).card) ((∑ i, (u (e i) - (∑ i, u (e i)) / (Q₀ \ T).card) ^ 2) / (Q₀ \ T).card)
    rfl rfl
  have htrans : ∑ U ∈ (Q₀ \ T).powersetCard (2 * T.card), ephase (∑ q ∈ U, u q) =
      ∑ V ∈ (Finset.univ : Finset (Fin (Q₀ \ T).card)).powersetCard (2 * T.card),
        ephase (∑ i ∈ V, u (e i)) := by
    have h1 := Finset.powersetCard_map e (2 * T.card) (Finset.univ : Finset (Fin (Q₀ \ T).card))
    rw [hmapΩ] at h1
    rw [h1, Finset.sum_map]
    refine Finset.sum_congr rfl fun V _ => ?_
    rw [show ((Finset.mapEmbedding e).toEmbedding V) = V.map e from rfl, Finset.sum_map]
  have hcardpc : (((Finset.univ : Finset (Fin (Q₀ \ T).card)).powersetCard (2 * T.card)).card : ℂ) =
      (((Q₀ \ T).card.choose (2 * T.card) : ℕ) : ℂ) := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [hcardpc, ← htrans, norm_div] at h71
  have hmpos : (0 : ℝ) < (Q₀ \ T).card := by
    have : 1 ≤ (Q₀ \ T).card := le_trans hk1 hkm
    exact_mod_cast this
  have hchoose_pos : (0 : ℝ) < ((Q₀ \ T).card.choose (2 * T.card) : ℝ) := by
    exact_mod_cast Nat.choose_pos hkm
  rw [Complex.norm_natCast, le_div_iff₀ hchoose_pos] at h71
  -- variance ≤ mean square
  set mm : ℝ := ((Q₀ \ T).card : ℝ) with hmm
  set μ' : ℝ := (∑ i, u (e i)) / mm with hμ'
  have hMS : (∑ i, (u (e i) - μ') ^ 2) / mm ≤ (∑ i, u (e i) ^ 2) / mm := by
    apply div_le_div_of_nonneg_right _ hmpos.le
    have hsum : ∑ i, u (e i) = mm * μ' := by rw [hμ']; field_simp
    have h1 : ∑ i, (u (e i) - μ') ^ 2 = ∑ i, u (e i) ^ 2 - mm * μ' ^ 2 := by
      simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
      rw [hsum, hmm]
      ring
    rw [h1]
    nlinarith [sq_nonneg μ']
  have hsq : ∑ i, u (e i) ^ 2 =
      ∑ q ∈ Q₀ \ T, distNearestInt (Complex.arg (χ (q : ZMod (∏ q ∈ T, q))) / (2 * Real.pi) - β) ^ 2 := by
    have h1 : ∑ q ∈ (Finset.univ : Finset (Fin (Q₀ \ T).card)).map e,
        distNearestInt (Complex.arg (χ (q : ZMod (∏ q ∈ T, q))) / (2 * Real.pi) - β) ^ 2 =
        ∑ q ∈ Q₀ \ T, distNearestInt (Complex.arg (χ (q : ZMod (∏ q ∈ T, q))) / (2 * Real.pi) - β) ^ 2 := by
      rw [hmapΩ]
    rw [← h1, Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hu, hβq]
    simp only [distNearestInt, sq_abs]
  -- the binomial comparison
  have hcmp : (Q₀.card.choose (2 * T.card) : ℝ) ≤ 2 * ((Q₀ \ T).card.choose (2 * T.card) : ℝ) := by
    have h := choose_sub_ratio Q₀.card (2 * T.card) T.card hsN
    rw [← hΩcard] at h
    have hfrac : (T.card : ℝ) * ((2 * T.card : ℕ) : ℝ) / (Q₀.card - T.card + 1) ≤ 1 / 2 := by
      have hN' : (4 * (T.card : ℝ) ^ 2 + 2 * T.card) ≤ Q₀.card := by exact_mod_cast hN
      have hd : (0 : ℝ) < Q₀.card - T.card + 1 := by
        have : (T.card : ℝ) ≤ Q₀.card := by exact_mod_cast hsN
        linarith
      rw [div_le_iff₀ hd]
      push_cast
      nlinarith
    have hC0 : (0 : ℝ) ≤ (Q₀.card.choose (2 * T.card) : ℝ) := by positivity
    nlinarith
  -- conclude
  by_contra hcon
  push Not at hcon
  rw [← hsq] at hcon
  have hpi : 0 < Real.pi ^ 2 := by positivity
  have hs0 : (0 : ℝ) < T.card := by exact_mod_cast hs
  have hV'bound : 2 * Real.pi ^ 2 * ((2 * T.card : ℕ) : ℝ) * ((∑ i, (u (e i) - μ') ^ 2) / mm) < 1 / 2 := by
    have : 2 * Real.pi ^ 2 * ((2 * T.card : ℕ) : ℝ) * ((∑ i, (u (e i) - μ') ^ 2) / mm) ≤
        2 * Real.pi ^ 2 * ((2 * T.card : ℕ) : ℝ) * ((∑ i, u (e i) ^ 2) / mm) :=
      mul_le_mul_of_nonneg_left hMS (by positivity)
    have h2 : 2 * Real.pi ^ 2 * ((2 * T.card : ℕ) : ℝ) * ((∑ i, u (e i) ^ 2) / mm) < 1 / 2 := by
      rw [mul_div_assoc', div_lt_iff₀ hmpos]
      push_cast
      rw [hmm]
      nlinarith
    linarith
  have hlow : ((Q₀ \ T).card.choose (2 * T.card) : ℝ) / 2 <
      ‖∑ U ∈ (Q₀ \ T).powersetCard (2 * T.card), ephase (∑ q ∈ U, u q)‖ := by
    nlinarith [h71]
  have hnorm_e : ‖ephase ((2 * T.card : ℕ) * β)‖ = 1 := by
    simp only [ephase]
    rw [Complex.norm_exp]
    simp
  have : ‖∑ U ∈ Q₀.powersetCard (2 * T.card), χ ((∏ q ∈ U, q : ℕ) : ZMod (∏ q ∈ T, q))‖ =
      ‖∑ U ∈ (Q₀ \ T).powersetCard (2 * T.card), ephase (∑ q ∈ U, u q)‖ := by
    rw [hsum_eq, norm_mul, hnorm_e, one_mul]
  rw [this] at htyp
  linarith
