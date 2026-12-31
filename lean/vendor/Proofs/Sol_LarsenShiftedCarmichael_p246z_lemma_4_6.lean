/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246z_lemma_4_6`, Prove2Me theorem 521d2668-d6bd-5ba9-9266-20988ed0ff3d
  https://prove2.me/theorems/521d2668-d6bd-5ba9-9266-20988ed0ff3d
Submission acb8e911-bdc2-415c-ac49-27827ddf8131 by vincentmele,
  submitted 2026-12-30 03:21 UTC, accepted 2026-12-30 03:24 UTC.
Statement by vincentmele, published 2026-12-30 03:21 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 03:24 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246z_lemma_4_6`;
  2 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_LarsenShiftedCarmichael_p246z_sieve
import Theorems.Thm_LarsenShiftedCarmichael_p246z_eff_size
import Theorems.Thm_LarsenShiftedCarmichael_p246z_per_modulus

/-!
Assembly of the repaired Lemma 4.6. For each `k ∈ K`, `p246z_per_modulus` gives either the conclusion for `k`, or a
divisor `q > 1` of `k` on which the Jacobi symbols of the pieces `B(T) = ∏_{p ∈ Bf T} p` are `1` for all but a
proportion `1/J²` of the `T`. By `p246z_eff_size` the weights `w_B = #{T : B(T) = B}` have effective size
`R = (|C|/J)^a`, and such `q` lie in the set `𝒬` of `p246z_sieve` (`z < q ≤ x` since the prime factors of `q` divide `k/2`,
`Ω(q) ≤ t` since `z^{t+1} > x`). Hence the moduli of the second kind number at most `x/log²x`.
-/

open Finset LarsenShiftedCarmichael

namespace P246zTop

private lemma pow_le_prod (z : ℝ) (hz : 0 ≤ z) (l : List ℕ) (hl : ∀ p ∈ l, z < p) :
    z ^ l.length ≤ (l.prod : ℝ) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.length_cons, List.prod_cons, Nat.cast_mul, pow_succ]
    have h1 := ih (fun p hp => hl p (List.mem_cons_of_mem _ hp))
    have h2 : z < a := hl a (List.mem_cons_self)
    rw [mul_comm]
    exact mul_le_mul h2.le h1 (by positivity) (by linarith)

private lemma card_factors_le (x z : ℝ) (t : ℕ) (hz : 1 ≤ z) (hxz : x < z ^ (t + 1)) (q : ℕ) (hq1 : 1 < q)
    (hqx : (q : ℝ) ≤ x) (hp : ∀ p : ℕ, p.Prime → p ∣ q → z < p) :
    ArithmeticFunction.cardFactors q ≤ t := by
  by_contra hcon
  push Not at hcon
  have hq0 : q ≠ 0 := by omega
  have h1 := pow_le_prod z (by linarith) (Nat.primeFactorsList q)
    (fun p hpl => hp p (Nat.prime_of_mem_primeFactorsList hpl) (Nat.dvd_of_mem_primeFactorsList hpl))
  rw [Nat.prod_primeFactorsList hq0] at h1
  rw [← ArithmeticFunction.cardFactors_apply] at h1
  have h2 : z ^ (t + 1) ≤ z ^ (ArithmeticFunction.cardFactors q) := pow_le_pow_right₀ hz hcon
  linarith

end P246zTop

open Classical in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246z_lemma_4_6 (x z : ℝ) (t J a j Hmax M : ℕ) (C K : Finset ℕ) (Bf : Finset ℕ → Finset ℕ)
    (hx : 8 ≤ x) (hz : 1 ≤ z) (hxz : x < z ^ (t + 1))
    (hC : ∀ p ∈ C, p.Prime ∧ x < p) (hJ : 0 < J) (hJN : J ≤ C.card)
    (hBf : ∀ T ∈ C.powersetCard J, Bf T ⊆ T ∧ a ≤ (Bf T).card ∧ ∏ p ∈ Bf T, p ≤ M)
    (hK : ∀ k ∈ K, (k : ℝ) ≤ x ∧ k % 4 = 2 ∧ (∀ p : ℕ, p.Prime → p ∣ k / 2 → z < p) ∧
      2 ^ padicValNat 2 (Nat.totient k) ≤ Hmax)
    (hN : Hmax ^ 2 * J ^ 4 < C.card) (hj : 1 ≤ j) (hjJ : 4 * j ≤ J ^ 2)
    (hM4 : (M : ℝ) ^ 4 ≤ (z / 2) ^ j)
    (hM2 : 32 * ((j : ℝ) * Real.log x ^ 3 * ((j * t + 1 : ℕ) : ℝ) ^ t) ^ j < (M : ℝ) ^ 2)
    (hRj : 16 * (2 * (j : ℝ) * Real.log x ^ 3 * ((j * t + 1 : ℕ) : ℝ) ^ t) ^ j < ((C.card : ℝ) / J) ^ a) :
    ∃ E ⊆ K, (E.card : ℝ) ≤ x / Real.log x ^ 2 ∧ ∀ k ∈ K, k ∉ E →
      ∀ A ⊆ C, A.card ≤ J → ∀ τ : ℕ, Nat.Coprime τ k → ∃ s < Hmax, ∃ T : Fin s → Finset ℕ,
        (∀ i, T i ∈ C.powersetCard J) ∧ (∀ i i', i ≠ i' → Disjoint (T i) (T i')) ∧ (∀ i, Disjoint (T i) A) ∧
        ∃ m : ℕ, Odd m ∧ ((∏ p ∈ A, p) * ∏ i, ∏ p ∈ Bf (T i), p) ^ m ≡ τ ^ m [MOD k] := by
  set Fam := C.powersetCard J with hFam
  have hprime : ∀ p ∈ C, p.Prime := fun p hp => (hC p hp).1
  have hodd : ∀ p ∈ C, Odd p := by
    intro p hp
    rcases (hprime p hp).eq_two_or_odd' with h | h
    · exfalso
      have := (hC p hp).2
      rw [h] at this
      push_cast at this
      linarith
    · exact h
  have hFamne : Fam.Nonempty := Finset.powersetCard_nonempty.mpr hJN
  obtain ⟨T₀, hT₀⟩ := hFamne
  have haJ : a ≤ J := by
    have := (hBf T₀ hT₀).2.1
    have h2 := Finset.card_le_card (hBf T₀ hT₀).1
    rw [(mem_powersetCard.mp hT₀).2] at h2
    omega
  -- weights
  set 𝔅 : Finset ℕ := Fam.image (fun T => ∏ p ∈ Bf T, p) with h𝔅
  set w : ℕ → ℝ := fun B => (((Fam.filter (fun T => ∏ p ∈ Bf T, p = B)).card : ℕ) : ℝ) with hwdef
  obtain ⟨hsum, hR⟩ := LarsenShiftedCarmichael.p246z_eff_size C hprime J a haJ hJN Bf
    (fun T hT => ⟨(hBf T hT).1, (hBf T hT).2.1⟩) 𝔅 h𝔅 w (fun B => rfl)
  have hWpos : (0 : ℝ) < ∑ B ∈ 𝔅, w B := by
    rw [hsum]; exact_mod_cast Nat.choose_pos hJN
  have hodd_prod : ∀ T ∈ Fam, Odd (∏ p ∈ Bf T, p) := by
    intro T hT
    apply Finset.prod_induction _ (fun n => Odd n) (fun a b ha hb => ha.mul hb) odd_one
    intro p hp
    exact hodd p ((mem_powersetCard.mp hT).1 ((hBf T hT).1 hp))
  have hsqf_prod : ∀ T ∈ Fam, Squarefree (∏ p ∈ Bf T, p) := by
    intro T hT
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro p hp p' hp' hne
      have hpp := hprime p ((mem_powersetCard.mp hT).1 ((hBf T hT).1 hp))
      have hpp' := hprime p' ((mem_powersetCard.mp hT).1 ((hBf T hT).1 hp'))
      exact hpp.prime.irreducible.isRelPrime_iff_not_dvd.mpr (fun hd => hne ((Nat.prime_dvd_prime_iff_eq hpp hpp').mp hd))
    · intro p hp
      exact (hprime p ((mem_powersetCard.mp hT).1 ((hBf T hT).1 hp))).squarefree
  have hε : ∀ q : ℕ, ∑ B ∈ 𝔅.filter (fun B : ℕ => jacobiSym (B : ℤ) q ≠ 1), w B =
      (((Fam.filter (fun T => jacobiSym ((∏ p ∈ Bf T, p : ℕ) : ℤ) q ≠ 1)).card : ℕ) : ℝ) := by
    intro q
    have hmaps : ((Fam.filter (fun T => jacobiSym ((∏ p ∈ Bf T, p : ℕ) : ℤ) q ≠ 1)) : Set (Finset ℕ)).MapsTo
        (fun T => ∏ p ∈ Bf T, p) (𝔅.filter (fun B : ℕ => jacobiSym (B : ℤ) q ≠ 1) : Finset ℕ) := by
      intro T hT
      rw [Finset.mem_coe, mem_filter] at hT
      rw [Finset.mem_coe, mem_filter, h𝔅, mem_image]
      exact ⟨⟨T, hT.1, rfl⟩, hT.2⟩
    have := Finset.card_eq_sum_card_fiberwise hmaps
    rw [this, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro B hB
    rw [mem_filter] at hB
    have hfe : (Fam.filter (fun T => jacobiSym ((∏ p ∈ Bf T, p : ℕ) : ℤ) q ≠ 1)).filter
        (fun T => ∏ p ∈ Bf T, p = B) = Fam.filter (fun T => ∏ p ∈ Bf T, p = B) := by
      ext T
      rw [mem_filter, mem_filter, mem_filter]
      constructor
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by rw [h2]; exact hB.2⟩, h2⟩
    show (((Fam.filter (fun T => ∏ p ∈ Bf T, p = B)).card : ℕ) : ℝ) = _
    rw [hfe]
  -- the set of bad q
  set 𝒬 : Finset ℕ := (Finset.range (⌊x⌋₊ + 1)).filter (fun q =>
    1 < q ∧ Odd q ∧ z < q ∧ ArithmeticFunction.cardFactors q ≤ t ∧
      ∑ B ∈ 𝔅.filter (fun B : ℕ => jacobiSym (B : ℤ) q ≠ 1), w B ≤ (1 / (J : ℝ) ^ 2) * ∑ B ∈ 𝔅, w B) with h𝒬
  have hsieve := LarsenShiftedCarmichael.p246z_sieve x z t j J hx hz hj hjJ 𝔅
    (fun B hB => by
      rw [h𝔅, mem_image] at hB
      obtain ⟨T, hT, rfl⟩ := hB
      exact ⟨hodd_prod T hT, hsqf_prod T hT⟩)
    M (fun B hB => by
      rw [h𝔅, mem_image] at hB
      obtain ⟨T, hT, rfl⟩ := hB
      exact (hBf T hT).2.2)
    w (fun B _ => by simp only [hwdef]; positivity) hWpos (((C.card : ℝ) / J) ^ a) hR 𝒬
    (fun q hq => by
      rw [h𝒬, mem_filter, mem_range] at hq
      refine ⟨hq.2.2.1, hq.2.2.2.1, ?_, hq.2.2.2.2.1, hq.2.2.2.2.2⟩
      have : q ≤ ⌊x⌋₊ := by have := hq.1; omega
      exact (Nat.le_floor_iff (by linarith)).mp this)
    hM4 hM2 hRj
  refine ⟨K.filter (fun k => ∃ q ∈ 𝒬, q ∣ k), filter_subset _ _, ?_, ?_⟩
  · refine le_trans ?_ hsieve
    have hsub : K.filter (fun k => ∃ q ∈ 𝒬, q ∣ k) ⊆
        (Finset.Icc 1 ⌊x⌋₊).filter (fun k : ℕ => k % 4 = 2 ∧ ∃ q ∈ 𝒬, q ∣ k) := by
      intro k hk
      rw [mem_filter] at hk ⊢
      obtain ⟨hk1, hk2⟩ := hk
      obtain ⟨hkx, hk4, _, _⟩ := hK k hk1
      refine ⟨mem_Icc.mpr ⟨by omega, Nat.le_floor hkx⟩, hk4, hk2⟩
    exact_mod_cast card_le_card hsub
  · intro k hkK hkE
    obtain ⟨hkx, hk4, hkp, hkH⟩ := hK k hkK
    have hkpos : 0 < k := by omega
    have hCk : ∀ p ∈ C, Nat.Coprime p k := by
      intro p hp
      apply (Nat.Prime.coprime_iff_not_dvd (hprime p hp)).mpr
      intro hd
      have := Nat.le_of_dvd hkpos hd
      have h2 := (hC p hp).2
      have : (p : ℝ) ≤ k := by exact_mod_cast this
      linarith
    rcases LarsenShiftedCarmichael.p246z_per_modulus C hprime J hJ Bf (fun T hT => (hBf T hT).1) k Hmax hk4
      hCk hkH hN with hgood | ⟨q, hqo, hq1, hqk, hqc⟩
    · exact hgood
    · exfalso
      apply hkE
      rw [mem_filter]
      refine ⟨hkK, q, ?_, hqk⟩
      rw [h𝒬, mem_filter, mem_range]
      have hqle : q ≤ k := Nat.le_of_dvd hkpos hqk
      have hqx : (q : ℝ) ≤ x := le_trans (by exact_mod_cast hqle) hkx
      have hqfl : q ≤ ⌊x⌋₊ := Nat.le_floor hqx
      -- prime factors of q exceed z
      have hqm : q ∣ k / 2 := by
        have hcop : Nat.Coprime q 2 :=
          Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
            (fun h2 => (Nat.not_even_iff_odd.mpr hqo) (even_iff_two_dvd.mpr h2)))
        have hk2 : k = 2 * (k / 2) := by omega
        rw [hk2] at hqk
        exact hcop.dvd_of_dvd_mul_left hqk
      have hzp : ∀ p : ℕ, p.Prime → p ∣ q → z < p := fun p hp hpq => hkp p hp (hpq.trans hqm)
      have hqz : z < q := by
        obtain ⟨p, hp, hpq⟩ := Nat.exists_prime_and_dvd (show q ≠ 1 by omega)
        have := hzp p hp hpq
        have h2 : (p : ℝ) ≤ q := by exact_mod_cast Nat.le_of_dvd (by omega) hpq
        linarith
      refine ⟨by omega, hq1, hqo, hqz, P246zTop.card_factors_le x z t hz hxz q hq1 hqx hzp, ?_⟩
      rw [hε q]
      have hJR : (0 : ℝ) < J := by exact_mod_cast hJ
      have hqc' : (((Fam.filter (fun T => jacobiSym ((∏ p ∈ Bf T, p : ℕ) : ℤ) q ≠ 1)).card : ℕ) : ℝ) * (J : ℝ) ^ 2 ≤
          (((C.card).choose J : ℕ) : ℝ) := by exact_mod_cast hqc
      rw [hsum, one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      exact hqc'
