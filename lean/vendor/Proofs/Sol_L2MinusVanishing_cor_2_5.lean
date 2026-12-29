/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `L2MinusVanishing.cor_2_5`, Prove2Me theorem 70fecee6-2b97-58c0-9036-147c76ccab57
  https://prove2.me/theorems/70fecee6-2b97-58c0-9036-147c76ccab57
Submission d57cddf4-17bd-4524-8469-05a9f7aa55bf by vincentmele,
  submitted 2026-12-27 02:29 UTC, accepted 2026-12-27 02:30 UTC.
Statement by vincentmele, published 2026-12-26 20:13 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 02:30 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_L2MinusVanishing_cor_2_5`;
  16 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import Theorems.Thm_L2MinusVanishing_lemma_2_2_expansion
import Theorems.Thm_L2MinusVanishing_lemma_2_3_local_factors
import Theorems.Thm_L2MinusVanishing_thm_2_4_criterion

open L2MinusVanishing

namespace P245BCor

private lemma two_pow_dvd_iff {m : ℕ} (hm : m ≠ 0) (k : ℕ) : 2 ^ k ∣ m ↔ k ≤ padicValNat 2 m :=
  padicValNat_dvd_iff_le hm

private lemma sq_sub_one (n : ℕ) (hn : 1 ≤ n) : n ^ 2 - 1 = (n - 1) * (n + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have : (m + 1) ^ 2 = m * (m + 1 + 1) + 1 := by ring
  simp only [Nat.add_sub_cancel]
  omega

private lemma pv_eq_one {x : ℕ} (hx : x ≠ 0) (h : x % 4 = 2) : padicValNat 2 x = 1 := by
  have h1 := (two_pow_dvd_iff hx 1).1 (show 2 ∣ x by omega)
  have h2 : ¬ 2 ≤ padicValNat 2 x := fun h' => by
    have := (two_pow_dvd_iff hx 2).2 h'
    have h4 : 4 ∣ x := this
    omega
  omega

private lemma pv_ge_two {x : ℕ} (hx : x ≠ 0) (h : 4 ∣ x) : 2 ≤ padicValNat 2 x :=
  (two_pow_dvd_iff hx 2).1 h

private lemma prod_split {M : Type*} [CommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∏ p ∈ n.primeFactors, f p = (∏ p ∈ Epart n, f p) * ∏ p ∈ Opart n, f p := by
  classical
  rw [← Finset.prod_filter_mul_prod_filter_not n.primeFactors (fun p => Even (n.factorization p))]
  congr 1
  refine Finset.prod_congr ?_ (fun _ _ => rfl)
  ext p
  simp [Opart, Nat.not_even_iff_odd]

private lemma prod_eq_pow (m : ℕ) (hm : (-1 : ZMod m) ≠ 1) (S : Finset ℕ)
    (hS : ∀ p ∈ S, (p : ZMod m) = 1 ∨ (p : ZMod m) = -1) :
    ∏ p ∈ S, (p : ZMod m) = (-1) ^ (S.filter (fun p : ℕ => (p : ZMod m) = -1)).card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have hS' : ∀ p ∈ S, (p : ZMod m) = 1 ∨ (p : ZMod m) = -1 :=
      fun p hp => hS p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert ha, ih hS']
    rcases hS a (Finset.mem_insert_self a S) with h | h
    · have : ¬ ((a : ZMod m) = -1) := by rw [h]; exact fun h' => hm h'.symm
      rw [Finset.filter_insert, if_neg this, h]; ring
    · rw [Finset.filter_insert, if_pos h,
        Finset.card_insert_of_notMem (fun h' => ha (Finset.mem_filter.1 h').1), h]
      ring

private lemma prod_odd (n : ℕ) (hn0 : n ≠ 0) (m : ℕ)
    (hpf : ∀ p ∈ n.primeFactors, (p : ZMod m) = 1 ∨ (p : ZMod m) = -1) :
    (n : ZMod m) = ∏ p ∈ Opart n, (p : ZMod m) := by
  classical
  have h1 : (n : ZMod m) = ∏ p ∈ n.primeFactors, (p : ZMod m) ^ (n.factorization p) := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn0]
    rw [Finsupp.prod, Nat.support_factorization]
    push_cast
    rfl
  have h2 : ∀ p ∈ n.primeFactors,
      (p : ZMod m) ^ (n.factorization p) = if Odd (n.factorization p) then (p : ZMod m) else 1 := by
    intro p hp
    rcases hpf p hp with h | h
    · rw [h]; simp
    · rw [h]
      split_ifs with ho
      · exact ho.neg_one_pow
      · exact (Nat.not_odd_iff_even.1 ho).neg_one_pow
  rw [h1, Finset.prod_congr rfl h2, ← Finset.prod_filter]
  rfl

private lemma crit_helper (n : ℕ) (hn : IsOddComposite n) (m : ℕ) (hm : (-1 : ZMod m) ≠ 1)
    (hpf : ∀ p ∈ n.primeFactors, (p : ZMod m) = 1 ∨ (p : ZMod m) = -1)
    (hplus : ∀ p ∈ n.primeFactors, (p : ZMod m) = 1 → 0 < uP n p)
    (hminus : ∀ p ∈ n.primeFactors, (p : ZMod m) = -1 → 0 < vP n p)
    (hnm : (n : ZMod m) = -1) : 1 ≤ L2minus n := by
  classical
  obtain ⟨-, hb⟩ := lemma_2_2_expansion n hn
  have hn0 : n ≠ 0 := by have := hn.2.1; omega
  have hO : Opart n ⊆ n.primeFactors := Finset.filter_subset _ _
  have hne : L2minus n ≠ 0 := by
    rw [thm_2_4_criterion n hn]
    refine ⟨fun p hp => ?_, ?_⟩
    · have := (hb p hp).2.2.2
      have := (hb p hp).2.2.1
      rcases hpf p hp with h | h
      · have := hplus p hp h; omega
      · have := hminus p hp h; omega
    · by_cases hfree : ∃ p ∈ Opart n, 0 < uP n p ∧ 0 < vP n p
      · exact Or.inl hfree
      · right
        have hfilt : (Opart n).filter (fun p : ℕ => 0 < vP n p) =
            (Opart n).filter (fun p : ℕ => (p : ZMod m) = -1) := by
          apply Finset.filter_congr
          intro p hp
          constructor
          · intro hv
            rcases hpf p (hO hp) with h | h
            · exact absurd ⟨p, hp, hplus p (hO hp) h, hv⟩ hfree
            · exact h
          · exact hminus p (hO hp)
        rw [hfilt]
        have h1 := prod_odd n hn0 m hpf
        have h2 := prod_eq_pow m hm (Opart n) (fun p hp => hpf p (hO hp))
        rw [← h1, hnm] at h2
        by_contra hodd
        rw [Nat.not_odd_iff_even] at hodd
        rw [hodd.neg_one_pow] at h2
        exact hm h2
  exact Nat.one_le_iff_ne_zero.2 hne

private lemma item1 (n : ℕ) (hn : IsOddComposite n) (h : n % 4 = 3) : 1 ≤ L2minus n := by
  have hn3 : 3 ≤ n := by omega
  have hne : n - 1 ≠ 0 := by omega
  have hs : sval n = 1 := pv_eq_one hne (by omega)
  have hcase : ∀ p ∈ n.primeFactors,
      (p % 4 = 1 ∧ (p : ZMod 4) = 1) ∨ (p % 4 = 3 ∧ (p : ZMod 4) = -1) := by
    intro p hp
    have hpo : Odd p := hn.1.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
    have hc : (p : ZMod 4) = ((p % 4 : ℕ) : ZMod 4) := (ZMod.natCast_mod p 4).symm
    have : p % 4 = 1 ∨ p % 4 = 3 := by obtain ⟨k, hk⟩ := hpo; omega
    rcases this with h1 | h1
    · left; refine ⟨h1, ?_⟩; rw [hc, h1]; decide
    · right; refine ⟨h1, ?_⟩; rw [hc, h1]; decide
  have hm : (-1 : ZMod 4) ≠ 1 := by decide
  refine crit_helper n hn 4 hm (fun p hp => ?_) (fun p hp h1 => ?_) (fun p hp h1 => ?_) ?_
  · rcases hcase p hp with ⟨-, h2⟩ | ⟨-, h2⟩
    · exact Or.inl h2
    · exact Or.inr h2
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have hpn := Nat.dvd_of_mem_primeFactors hp
    have hpe : p - 1 ≠ 0 := by have := hpp.two_le; have := hcase p hp; omega
    rcases hcase p hp with ⟨h2, -⟩ | ⟨-, h2⟩
    · refine (lemma_2_3_local_factors n p hn hpp hpn).1.2 (Or.inl ?_)
      rw [hs]
      exact pv_ge_two hpe (by omega)
    · exact absurd (h2.symm.trans h1) hm
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have hpn := Nat.dvd_of_mem_primeFactors hp
    have hpe : p - 1 ≠ 0 := by have := hpp.two_le; have := hcase p hp; omega
    rcases hcase p hp with ⟨-, h2⟩ | ⟨h2, -⟩
    · exact absurd (h1.symm.trans h2) hm
    · refine (lemma_2_3_local_factors n p hn hpp hpn).2.2 (Or.inl ?_)
      rw [hs]
      exact pv_eq_one hpe (by omega)
  · have hc : (n : ZMod 4) = ((n % 4 : ℕ) : ZMod 4) := (ZMod.natCast_mod n 4).symm
    rw [hc, h]; decide

private lemma item2 (n : ℕ) (hn : IsOddComposite n) (h : n % 3 = 2) : 1 ≤ L2minus n := by
  have hn3 : 3 ≤ n := by obtain ⟨k, hk⟩ := hn.1; have := hn.2.1; omega
  have hcase : ∀ p ∈ n.primeFactors,
      (p % 3 = 1 ∧ (p : ZMod 3) = 1) ∨ (p % 3 = 2 ∧ (p : ZMod 3) = -1) := by
    intro p hp
    have hpn := Nat.dvd_of_mem_primeFactors hp
    have hc : (p : ZMod 3) = ((p % 3 : ℕ) : ZMod 3) := (ZMod.natCast_mod p 3).symm
    have : p % 3 = 1 ∨ p % 3 = 2 := by
      by_contra hcon
      have h0 : p % 3 = 0 := by omega
      have : 3 ∣ n := (Nat.dvd_of_mod_eq_zero h0).trans hpn
      omega
    rcases this with h1 | h1
    · left; refine ⟨h1, ?_⟩; rw [hc, h1]; decide
    · right; refine ⟨h1, ?_⟩; rw [hc, h1]; decide
  have hm : (-1 : ZMod 3) ≠ 1 := by decide
  refine crit_helper n hn 3 hm (fun p hp => ?_) (fun p hp h1 => ?_) (fun p hp h1 => ?_) ?_
  · rcases hcase p hp with ⟨-, h2⟩ | ⟨-, h2⟩
    · exact Or.inl h2
    · exact Or.inr h2
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have hpn := Nat.dvd_of_mem_primeFactors hp
    rcases hcase p hp with ⟨h2, -⟩ | ⟨-, h2⟩
    · refine (lemma_2_3_local_factors n p hn hpp hpn).1.2 (Or.inr ⟨3, Nat.prime_three, ⟨1, rfl⟩, ?_⟩)
      exact Nat.dvd_gcd (by omega) (by omega)
    · exact absurd (h2.symm.trans h1) hm
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have hpn := Nat.dvd_of_mem_primeFactors hp
    rcases hcase p hp with ⟨-, h2⟩ | ⟨h2, -⟩
    · exact absurd (h1.symm.trans h2) hm
    · refine (lemma_2_3_local_factors n p hn hpp hpn).2.2 (Or.inr ⟨3, Nat.prime_three, ⟨1, rfl⟩, ?_⟩)
      exact Nat.dvd_gcd (by omega) (by omega)
  · have hc : (n : ZMod 3) = ((n % 3 : ℕ) : ZMod 3) := (ZMod.natCast_mod n 3).symm
    rw [hc, h]; decide

private lemma zero_of_bad (n : ℕ) (hn : IsOddComposite n) (p : ℕ) (hp : p ∈ n.primeFactors)
    (h1 : padicValNat 2 (p - 1) < sval n) (hj : ∃ j : ℕ, Nat.gcd (n + 1) (p ^ 2 - 1) = 2 ^ j) :
    L2minus n = 0 := by
  obtain ⟨j, hj⟩ := hj
  by_contra hne
  have hcrit := (thm_2_4_criterion n hn).1 hne
  have hpos := hcrit.1 p hp
  obtain ⟨-, hb⟩ := lemma_2_2_expansion n hn
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpn := Nat.dvd_of_mem_primeFactors hp
  have hnn := hb p hp
  have hloc := lemma_2_3_local_factors n p hn hpp hpn
  have hnotodd : ∀ ℓ : ℕ, ℓ.Prime → Odd ℓ → ℓ ∣ n + 1 → ℓ ∣ p ^ 2 - 1 → False := by
    intro ℓ hℓ hodd h1 h2
    have h3 : ℓ ∣ 2 ^ j := hj ▸ Nat.dvd_gcd h1 h2
    have := (Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).1 (hℓ.dvd_of_dvd_pow h3)
    subst this
    exact absurd hodd (by decide)
  rcases (show 0 < uP n p ∨ 0 < vP n p by omega) with hu | hv
  · rcases hloc.1.1 hu with h | ⟨ℓ, hℓ, hodd, hd⟩
    · omega
    · exact hnotodd ℓ hℓ hodd (hd.trans (Nat.gcd_dvd_left _ _))
        ((hd.trans (Nat.gcd_dvd_right _ _)).trans (Nat.sub_one_dvd_pow_sub_one p 2))
  · rcases hloc.2.1 hv with h | ⟨ℓ, hℓ, hodd, hd⟩
    · omega
    · refine hnotodd ℓ hℓ hodd (hd.trans (Nat.gcd_dvd_left _ _))
        ((hd.trans (Nat.gcd_dvd_right _ _)).trans ?_)
      rw [sq_sub_one p (by have := hpp.two_le; omega)]
      exact Dvd.intro_left _ rfl

private lemma gcd_pow_two {g : ℕ} {e : ℕ} (h : g ∣ 2 ^ e) : ∃ j : ℕ, g = 2 ^ j := by
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 h
  exact ⟨i, hi⟩

private lemma item4 (n : ℕ) (hn : IsOddComposite n) (h4 : n % 4 = 1) (h3 : 3 ∣ n) : L2minus n = 0 := by
  have hn3 : 3 ≤ n := by obtain ⟨k, hk⟩ := hn.1; have := hn.2.1; omega
  have hne : n - 1 ≠ 0 := by omega
  refine zero_of_bad n hn 3 (Nat.mem_primeFactors.2 ⟨Nat.prime_three, h3, by omega⟩) ?_ ?_
  · have h1 : padicValNat 2 (3 - 1) = 1 := pv_eq_one (by norm_num) (by norm_num)
    have h2 := pv_ge_two hne (by omega)
    unfold sval; omega
  · exact gcd_pow_two (e := 3) (by
      have : Nat.gcd (n + 1) (3 ^ 2 - 1) ∣ 3 ^ 2 - 1 := Nat.gcd_dvd_right _ _
      simpa using this)

private lemma item5 (n : ℕ) (hn : IsOddComposite n) (h12 : n % 12 = 1) (h7 : 7 ∣ n) : L2minus n = 0 := by
  have hn3 : 3 ≤ n := by obtain ⟨k, hk⟩ := hn.1; have := hn.2.1; omega
  have hne : n - 1 ≠ 0 := by omega
  refine zero_of_bad n hn 7 (Nat.mem_primeFactors.2 ⟨by norm_num, h7, by omega⟩) ?_ ?_
  · have h1 : padicValNat 2 (7 - 1) = 1 := pv_eq_one (by norm_num) (by norm_num)
    have h2 := pv_ge_two hne (by omega)
    unfold sval; omega
  · have hd : Nat.gcd (n + 1) (7 ^ 2 - 1) ∣ 2 ^ 4 * 3 := by
      have : Nat.gcd (n + 1) (7 ^ 2 - 1) ∣ 7 ^ 2 - 1 := Nat.gcd_dvd_right _ _
      simpa using this
    have hcop : Nat.Coprime (Nat.gcd (n + 1) (7 ^ 2 - 1)) 3 := by
      refine Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_left _ _) ?_
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
      omega
    exact gcd_pow_two (hcop.dvd_of_dvd_mul_right hd)

private lemma item6 (n : ℕ) (hn : IsOddComposite n) (hsq : IsSquare n) : L2minus n = 0 := by
  classical
  obtain ⟨r, hr⟩ := hsq
  have hn0 : n ≠ 0 := by have := hn.2.1; omega
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr; omega
  have hO : Opart n = ∅ := by
    rw [Opart, Finset.filter_eq_empty_iff]
    intro p _ hodd
    rw [hr, Nat.factorization_mul hr0 hr0] at hodd
    simp only [Finsupp.add_apply] at hodd
    exact (Nat.not_even_iff_odd.2 hodd) (by simp)
  have hf : (∅ : Finset ℕ).powerset.filter (fun S => Odd S.card) = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro S hS
    rw [Finset.mem_filter, Finset.mem_powerset, Finset.subset_empty] at hS
    obtain ⟨rfl, h⟩ := hS
    simp at h
  have := (lemma_2_2_expansion n hn).1
  rw [hO, hf] at this
  simp at this
  exact_mod_cast this

private lemma item7 (n : ℕ) (hn : IsOddComposite n) (p k : ℕ) (hp : p.Prime) (hk3 : 3 ≤ k) (hk : Odd k)
    (hnk : n = p ^ k) : (L2minus n : ℤ) = vP n p ∧ 0 < vP n p := by
  classical
  have hpn : p ∣ n := hnk ▸ dvd_pow_self p (by omega)
  have hpo : Odd p := hn.1.of_dvd_nat hpn
  have hp3 : 3 ≤ p := by have := hp.two_le; obtain ⟨j, hj⟩ := hpo; omega
  have hpf : n.primeFactors = {p} := by rw [hnk]; exact Nat.primeFactors_prime_pow (by omega) hp
  have hfac : n.factorization p = k := by
    rw [hnk, Nat.factorization_pow, Finsupp.smul_apply, hp.factorization_self]; simp
  have hO : Opart n = {p} := by
    rw [Opart, hpf]; ext q
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · exact fun h => h.1
    · rintro rfl; exact ⟨rfl, by rw [hfac]; exact hk⟩
  have hE : Epart n = ∅ := by
    rw [Epart, hpf]; ext q
    simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
    rintro ⟨rfl, h⟩
    rw [hfac] at h
    exact (Nat.not_even_iff_odd.2 hk) h
  have hL := (lemma_2_2_expansion n hn).1
  have hfilt : ({p} : Finset ℕ).powerset.filter (fun S => Odd S.card) = {{p}} := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_singleton_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, h⟩
      · simp at h
      · rfl
    · rintro rfl; exact ⟨Or.inr rfl, by simp⟩
  rw [hO, hE, hfilt] at hL
  simp at hL
  refine ⟨hL, ?_⟩
  -- v_p > 0
  have hpe : p - 1 ≠ 0 := by omega
  have hsum : ∃ q, p ^ k - 1 = (p - 1) * q ∧ Odd q := by
    refine ⟨∑ i ∈ Finset.range k, p ^ i, ?_, ?_⟩
    · have h1 : (∑ i ∈ Finset.range k, (p : ℤ) ^ i) * ((p : ℤ) - 1) = (p : ℤ) ^ k - 1 := geom_sum_mul _ _
      have h2 : ((p ^ k - 1 : ℕ) : ℤ) = (p : ℤ) ^ k - 1 := by
        rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega))]; push_cast; ring
      have h3 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
      have : ((p ^ k - 1 : ℕ) : ℤ) = (((p - 1) * ∑ i ∈ Finset.range k, p ^ i : ℕ) : ℤ) := by
        rw [h2]; push_cast [h3]; rw [← h1]; ring
      exact_mod_cast this
    · have key : ∀ j : ℕ, (∑ i ∈ Finset.range j, p ^ i) % 2 = j % 2 := by
        intro j
        induction j with
        | zero => simp
        | succ j ih =>
          rw [Finset.sum_range_succ]
          have : p ^ j % 2 = 1 := Nat.odd_iff.1 (hpo.pow)
          omega
      have := key k
      rw [Nat.odd_iff] at hk ⊢
      omega
  obtain ⟨q, hq, hqo⟩ := hsum
  have hq0 : q ≠ 0 := by rintro rfl; simp at hqo
  have hs : sval n = padicValNat 2 (p - 1) := by
    unfold sval
    rw [hnk, hq, padicValNat.mul hpe hq0]
    have : padicValNat 2 q = 0 := padicValNat.eq_zero_of_not_dvd (by
      rw [← even_iff_two_dvd]; exact Nat.not_even_iff_odd.2 hqo)
    omega
  exact (lemma_2_3_local_factors n p hn hp hpn).2.2 (Or.inl (by rw [hs]))

end P245BCor

open P245BCor in
theorem _root_.P2MRelease.sol_L2MinusVanishing_cor_2_5 (n : ℕ) (hn : IsOddComposite n) :
    (n % 4 = 3 → 1 ≤ L2minus n) ∧
    (n % 3 = 2 → 1 ≤ L2minus n) ∧
    (n % 4 = 1 → (∃ p ∈ n.primeFactors, padicValNat 2 (p - 1) < sval n ∧
        ∃ j : ℕ, Nat.gcd (n + 1) (p ^ 2 - 1) = 2 ^ j) → L2minus n = 0) ∧
    (n % 4 = 1 → 3 ∣ n → L2minus n = 0) ∧
    (n % 12 = 1 → 7 ∣ n → L2minus n = 0) ∧
    (IsSquare n → L2minus n = 0) ∧
    (∀ p k : ℕ, p.Prime → 3 ≤ k → Odd k → n = p ^ k → (L2minus n : ℤ) = vP n p ∧ 0 < vP n p) :=
  ⟨item1 n hn, item2 n hn, fun _ ⟨p, hp, h1, hj⟩ => zero_of_bad n hn p hp h1 hj,
    item4 n hn, item5 n hn, item6 n hn, fun p k hp hk3 hk hnk => item7 n hn p k hp hk3 hk hnk⟩
