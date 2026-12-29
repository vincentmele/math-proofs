/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichael.p186cp_rel`, Prove2Me theorem 3cd6fe2b-f14b-5ee2-819c-b7185d2b1350
  https://prove2.me/theorems/3cd6fe2b-f14b-5ee2-819c-b7185d2b1350
Submission cb2a41d4-125a-4070-a6cb-1bd65e9e937a by vincentmele,
  submitted 2026-12-23 04:53 UTC, accepted 2026-12-23 04:54 UTC.
Statement by vincentmele, published 2026-12-23 04:47 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 04:54 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichael_p186cp_rel`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
open Real Filter
open scoped Topology

namespace ABCarmichael

private theorem p186_rel (c : ℕ) (hc : 1 ≤ c) (a : ℤ) (X : ℝ) (hX : 0 < X)
    (hbig : (c : ℝ) * X + |(a : ℝ)| < (0.55 * X) ^ 2) (hcX : (c : ℝ) < 0.55 * X)
    (haX : |(a : ℝ)| < 0.55 * X) (q : ℕ) (hq : q.Prime) (hq1 : 0.55 * X < q)
    (hq2 : (q : ℝ) < 0.95 * X) (S : Set ℕ)
    (hS : ∀ r ∈ S, r.Prime ∧ 0.55 * X < r ∧ (r : ℝ) < 0.95 * X ∧
      (((r : ℤ) ∣ (c : ℤ) * q - a) ∨ ((q : ℤ) ∣ (c : ℤ) * r - a))) :
    S.ncard ≤ 2 := by
  set S1 : Set ℕ := {q' | q'.Prime ∧ 0.55 * X < q' ∧ (q' : ℝ) < 0.95 * X ∧
    (q' : ℤ) ∣ (c : ℤ) * q - a} with hS1
  set S2 : Set ℕ := {q' | q'.Prime ∧ 0.55 * X < q' ∧ (q' : ℝ) < 0.95 * X ∧
    (q : ℤ) ∣ (c : ℤ) * q' - a} with hS2
  have hfin : ∀ S : Set ℕ, (∀ q' ∈ S, (q' : ℝ) < 0.95 * X) → S.Finite := by
    intro S hS
    refine (Set.finite_Iic ⌈0.95 * X⌉₊).subset (fun q' hq' => ?_)
    have h1 : (q' : ℝ) ≤ ⌈0.95 * X⌉₊ := (hS q' hq').le.trans (Nat.le_ceil _)
    exact_mod_cast h1
  have hn : (0 : ℤ) < (c : ℤ) * q - a := by
    have h1 : (0 : ℝ) < (c : ℝ) * q - a := by
      have : (q : ℝ) ≤ (c : ℝ) * q := by
        have : (1 : ℝ) ≤ c := by exact_mod_cast hc
        first | linarith [(by positivity : (0 : ℝ) ≤ q)] | nlinarith [(by positivity : (0 : ℝ) ≤ q)]
      have := le_abs_self (a : ℝ)
      linarith
    exact_mod_cast h1
  have h1 : S1.Subsingleton := by
    intro r hr s hs
    by_contra hne
    obtain ⟨hrp, hr1, hr2, hrd⟩ := hr
    obtain ⟨hsp, hs1, hs2, hsd⟩ := hs
    have hcop : IsCoprime (r : ℤ) (s : ℤ) :=
      Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hrp hsp).2 hne)
    have hdv := hcop.mul_dvd hrd hsd
    have hle := Int.le_of_dvd hn hdv
    have hle' : (r : ℝ) * s ≤ (c : ℝ) * q - a := by exact_mod_cast hle
    have hrs := mul_lt_mul'' hr1 hs1 (by positivity) (by positivity)
    have hcq : (c : ℝ) * q ≤ (c : ℝ) * X := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    have := neg_le_abs (a : ℝ)
    first | linarith | nlinarith
  have h2 : S2.Subsingleton := by
    intro r hr s hs
    obtain ⟨hrp, hr1, hr2, hrd⟩ := hr
    obtain ⟨hsp, hs1, hs2, hsd⟩ := hs
    have hd : (q : ℤ) ∣ (c : ℤ) * ((r : ℤ) - s) := by
      have := dvd_sub hrd hsd
      have e : (c : ℤ) * r - a - ((c : ℤ) * s - a) = (c : ℤ) * ((r : ℤ) - s) := by ring
      rwa [e] at this
    have hqz : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
    have hnc : ¬ (q : ℤ) ∣ (c : ℤ) := by
      intro h
      have := Int.le_of_dvd (by exact_mod_cast hc) h
      have h' : (q : ℝ) ≤ c := by exact_mod_cast this
      linarith
    have hd2 : (q : ℤ) ∣ ((r : ℤ) - s) := (hqz.dvd_or_dvd hd).resolve_left hnc
    have habs : |(r : ℤ) - s| < q := by
      have : |((r : ℝ)) - s| < q := by rw [abs_lt]; constructor <;> linarith
      exact_mod_cast this
    have := Int.eq_zero_of_abs_lt_dvd hd2 habs
    omega
  have hsub : S ⊆ S1 ∪ S2 := by
    intro r hr
    obtain ⟨hp, hr1, hr2, hdisj⟩ := hS r hr
    rcases hdisj with h | h
    · exact Or.inl ⟨hp, hr1, hr2, h⟩
    · exact Or.inr ⟨hp, hr1, hr2, h⟩
  have hf1 : S1.Finite := hfin S1 (fun r hr => hr.2.2.1)
  have hf2 : S2.Finite := hfin S2 (fun r hr => hr.2.2.1)
  calc S.ncard ≤ (S1 ∪ S2).ncard := Set.ncard_le_ncard hsub (hf1.union hf2)
    _ ≤ S1.ncard + S2.ncard := Set.ncard_union_le _ _
    _ ≤ 1 + 1 := add_le_add ((Set.ncard_le_one hf1).2 (fun r hr s hs => h1 hr hs))
        ((Set.ncard_le_one hf2).2 (fun r hr s hs => h2 hr hs))
    _ = 2 := rfl

end ABCarmichael

open ABCarmichael

theorem _root_.P2MRelease.sol_ABCarmichael_p186cp_rel (c : ℕ) (hc : 1 ≤ c) (a : ℤ) (X : ℝ) (hX : 0 < X)
    (hbig : (c : ℝ) * X + |(a : ℝ)| < (0.55 * X) ^ 2) (hcX : (c : ℝ) < 0.55 * X)
    (haX : |(a : ℝ)| < 0.55 * X) (q : ℕ) (hq : q.Prime) (hq1 : 0.55 * X < q)
    (hq2 : (q : ℝ) < 0.95 * X) (S : Set ℕ)
    (hS : ∀ r ∈ S, r.Prime ∧ 0.55 * X < r ∧ (r : ℝ) < 0.95 * X ∧
      (((r : ℤ) ∣ (c : ℤ) * q - a) ∨ ((q : ℤ) ∣ (c : ℤ) * r - a))) :
    S.ncard ≤ 2 :=
  p186_rel c hc a X hX hbig hcX haX q hq hq1 hq2 S hS
