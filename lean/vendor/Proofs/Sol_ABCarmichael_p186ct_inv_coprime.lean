/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichael.p186ct_inv_coprime`, Prove2Me theorem 9d989072-c00a-5e5e-b93a-7afe658fbbb0
  https://prove2.me/theorems/9d989072-c00a-5e5e-b93a-7afe658fbbb0
Submission d534c979-954a-40fa-969c-37393fe3e82e by vincentmele,
  submitted 2026-12-23 07:09 UTC, accepted 2026-12-23 07:10 UTC.
Statement by vincentmele, published 2026-12-23 07:06 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 07:10 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichael_p186ct_inv_coprime`;
  3 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
open Real Filter
open scoped Topology

namespace ABCarmichael

open Finset in
private lemma p186ct_ic_step (N : ℕ) (Q : Finset ℕ) (p : ℕ) (hp : p.Prime) :
    (1 - 1 / (p : ℝ)) * ∑ m ∈ (Icc 1 N).filter (fun m : ℕ => ∀ r ∈ Q, ¬ r ∣ m), (1 / (m : ℝ)) ≤
      ∑ m ∈ (Icc 1 N).filter (fun m : ℕ => ∀ r ∈ insert p Q, ¬ r ∣ m), (1 / (m : ℝ)) := by
  classical
  set M' := (Icc 1 N).filter (fun m : ℕ => ∀ r ∈ Q, ¬ r ∣ m) with hM'
  have hpos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hsplit : ∑ m ∈ M', (1 / (m : ℝ)) =
      ∑ m ∈ M'.filter (fun m => ¬ p ∣ m), (1 / (m : ℝ)) +
      ∑ m ∈ M'.filter (fun m => p ∣ m), (1 / (m : ℝ)) := by
    rw [← sum_filter_add_sum_filter_not M' (fun m => ¬ p ∣ m) (fun m => 1 / (m : ℝ))]
    simp only [not_not]
  have hfil : M'.filter (fun m => ¬ p ∣ m) =
      (Icc 1 N).filter (fun m : ℕ => ∀ r ∈ insert p Q, ¬ r ∣ m) := by
    ext m
    simp only [hM', mem_filter, mem_insert, forall_eq_or_imp, mem_Icc]
    tauto
  have hdiv : ∑ m ∈ M'.filter (fun m => p ∣ m), (1 / (m : ℝ)) ≤
      (1 / (p : ℝ)) * ∑ m ∈ M', (1 / (m : ℝ)) := by
    have h1 : ∑ m ∈ M'.filter (fun m => p ∣ m), (1 / (m : ℝ)) =
        ∑ m ∈ (M'.filter (fun m => p ∣ m)).image (fun m => m / p), (1 / (p : ℝ)) * (1 / ((m : ℝ))) := by
      rw [sum_image]
      · apply sum_congr rfl
        intro m hm
        rw [mem_filter] at hm
        obtain ⟨k, hk⟩ := hm.2
        have hk0 : 0 < k := by
          rcases Nat.eq_zero_or_pos k with h | h
          · exfalso
            have := (mem_Icc.mp (mem_filter.mp hm.1).1).1
            simp [h] at hk; omega
          · exact h
        rw [hk, Nat.mul_div_cancel_left _ hp.pos]
        push_cast
        field_simp
      · intro a ha b hb hab
        have ha := (mem_filter.mp ha)
        have hb := (mem_filter.mp hb)
        obtain ⟨ka, hka⟩ := ha.2
        obtain ⟨kb, hkb⟩ := hb.2
        beta_reduce at hab
        rw [hka, hkb, Nat.mul_div_cancel_left _ hp.pos, Nat.mul_div_cancel_left _ hp.pos] at hab
        rw [hka, hkb, hab]
    rw [h1, ← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply sum_le_sum_of_subset_of_nonneg
    · intro k hk
      rw [mem_image] at hk
      obtain ⟨m, hm, rfl⟩ := hk
      rw [mem_filter] at hm
      obtain ⟨hm1, hmp⟩ := hm
      rw [hM', mem_filter, mem_Icc] at hm1
      obtain ⟨⟨hm11, hm12⟩, hm2⟩ := hm1
      obtain ⟨c, hc⟩ := hmp
      have hc0 : 0 < c := by
        rcases Nat.eq_zero_or_pos c with h | h
        · simp [h] at hc; omega
        · exact h
      rw [hc, Nat.mul_div_cancel_left _ hp.pos, hM', mem_filter, mem_Icc]
      refine ⟨⟨hc0, ?_⟩, ?_⟩
      · have : c ≤ p * c := Nat.le_mul_of_pos_left c hp.pos
        omega
      · intro r hr hrc
        exact hm2 r hr (hc ▸ Dvd.dvd.mul_left hrc p)
    · intro i _ _; positivity
  have hnn : 0 ≤ ∑ m ∈ M', (1 / (m : ℝ)) := sum_nonneg (fun m _ => by positivity)
  rw [← hfil]
  nlinarith [hsplit, hdiv]

open Finset in
private lemma p186ct_ic_main (N : ℕ) (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) :
    (∏ p ∈ Q, (1 - 1 / (p : ℝ))) * ∑ m ∈ Icc 1 N, (1 / (m : ℝ)) ≤
      ∑ m ∈ (Icc 1 N).filter (fun m : ℕ => ∀ r ∈ Q, ¬ r ∣ m), (1 / (m : ℝ)) := by
  classical
  induction Q using Finset.induction_on with
  | empty => simp
  | insert p Q hpQ ih =>
    have hp : p.Prime := hQ p (mem_insert_self _ _)
    have ih' := ih (fun r hr => hQ r (mem_insert_of_mem hr))
    rw [prod_insert hpQ]
    have hnn : 0 ≤ 1 - 1 / (p : ℝ) := by
      have : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
      have : 1 / (p : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact this
      linarith
    calc (1 - 1 / (p : ℝ)) * (∏ r ∈ Q, (1 - 1 / (r : ℝ))) * ∑ m ∈ Icc 1 N, (1 / (m : ℝ))
        = (1 - 1 / (p : ℝ)) * ((∏ r ∈ Q, (1 - 1 / (r : ℝ))) * ∑ m ∈ Icc 1 N, (1 / (m : ℝ))) := by ring
      _ ≤ (1 - 1 / (p : ℝ)) * ∑ m ∈ (Icc 1 N).filter (fun m : ℕ => ∀ r ∈ Q, ¬ r ∣ m), (1 / (m : ℝ)) :=
          mul_le_mul_of_nonneg_left ih' hnn
      _ ≤ _ := p186ct_ic_step N Q p hp

private theorem p186ct_inv_coprime_aux (q N : ℕ) (hq : 1 ≤ q) :
    ((Nat.totient q : ℝ) / q) * ∑ m ∈ Finset.Icc 1 N, (1 / (m : ℝ)) ≤
      ∑ m ∈ (Finset.Icc 1 N).filter (fun m : ℕ => Nat.Coprime m q), (1 / (m : ℝ)) := by
  classical
  have h := p186ct_ic_main N q.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
  have htot : ((Nat.totient q : ℝ) / q) = ∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ)) := by
    have := Nat.totient_eq_mul_prod_factors q
    have hq0 : (q : ℚ) ≠ 0 := by positivity
    have h2 : ((Nat.totient q : ℚ) / q) = ∏ p ∈ q.primeFactors, (1 - (p : ℚ)⁻¹) := by
      rw [this]; field_simp
    have h3 : (((Nat.totient q : ℚ) / q : ℚ) : ℝ) = ((∏ p ∈ q.primeFactors, (1 - (p : ℚ)⁻¹) : ℚ) : ℝ) := by
      rw [h2]
    push_cast at h3
    simpa [one_div] using h3
  rw [htot]
  refine h.trans (le_of_eq ?_)
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext m
  simp only [Finset.mem_filter]
  refine and_congr_right (fun _ => ?_)
  constructor
  · intro h
    apply Nat.coprime_of_dvd
    intro k hk hkm hkq
    exact h k (Nat.mem_primeFactors.mpr ⟨hk, hkq, by omega⟩) hkm
  · intro hm r hr hrm
    have hrq := Nat.dvd_of_mem_primeFactors hr
    have hrp := Nat.prime_of_mem_primeFactors hr
    have := Nat.eq_one_of_dvd_coprimes hm hrm hrq
    exact hrp.one_lt.ne' this

end ABCarmichael

open ABCarmichael

theorem _root_.P2MRelease.sol_ABCarmichael_p186ct_inv_coprime (q N : ℕ) (hq : 1 ≤ q) :
    ((Nat.totient q : ℝ) / q) * ∑ m ∈ Finset.Icc 1 N, (1 / (m : ℝ)) ≤
      ∑ m ∈ (Finset.Icc 1 N).filter (fun m : ℕ => Nat.Coprime m q), (1 / (m : ℝ)) := by
  exact p186ct_inv_coprime_aux q N hq
