/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.lc_necessity`, Prove2Me theorem 2d9e1506-201c-52f8-93f2-821f41ab34aa
  https://prove2.me/theorems/2d9e1506-201c-52f8-93f2-821f41ab34aa
Submission 2453d4a3-5091-4cdf-8b25-2a08910c1c57 by vincentmele,
  submitted 2026-12-30 19:29 UTC, accepted 2026-12-30 19:31 UTC.
Statement by vincentmele, published 2026-12-30 18:56 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 19:31 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_lc_necessity`;
  6 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelLC

namespace P261S3
open LarsenShiftedCarmichael

private lemma lc_kor {n : ℕ} (h : ABCarmichael.IsABCarmichael (-1) (-1) n) :
    ∀ p ∈ n.primeFactors, p + 1 ∣ n + 1 := by
  intro p hp
  have h1 := h.2.2.2.2 p hp
  have h2 : ((p + 1 : ℕ) : ℤ) ∣ ((n + 1 : ℕ) : ℤ) := by
    push_cast
    simpa [sub_neg_eq_add] using h1
  exact_mod_cast h2

private lemma lc_odd {n : ℕ} (h : ABCarmichael.IsABCarmichael (-1) (-1) n) : Odd n := by
  by_contra hev
  have h2 : 2 ∣ n := by
    rcases Nat.even_or_odd n with he | ho
    · exact even_iff_two_dvd.1 he
    · exact absurd ho hev
  have hn1 : 1 < n := h.1
  have hnp : ¬ n.Prime := h.2.1
  have hsq : Squarefree n := h.2.2.1
  have hn4 : 4 ≤ n := by
    rcases h2 with ⟨k, hk⟩
    have : k ≠ 1 := by
      rintro rfl
      exact hnp (by rw [hk]; exact Nat.prime_two)
    omega
  obtain ⟨k, hk⟩ := h2
  have hk2 : 2 ≤ k := by omega
  set q := k.minFac with hq
  have hqp : q.Prime := Nat.minFac_prime (by omega)
  have hqk : q ∣ k := Nat.minFac_dvd k
  have hqn : q ∣ n := by rw [hk]; exact Dvd.dvd.mul_left hqk 2
  have hq2 : q ≠ 2 := by
    intro hq2
    rw [hq2] at hqk
    obtain ⟨j, hj⟩ := hqk
    have : 2 * 2 ∣ n := ⟨j, by rw [hk, hj]; ring⟩
    have := hsq 2 this
    exact absurd this (by norm_num)
  have hmem : q ∈ n.primeFactors := by
    rw [Nat.mem_primeFactors]; exact ⟨hqp, hqn, by omega⟩
  have h3 := lc_kor h q hmem
  have hodd := hqp.odd_of_ne_two hq2
  have h4 : 2 ∣ q + 1 := by
    obtain ⟨j, hj⟩ := hodd
    exact ⟨j + 1, by omega⟩
  have h5 := h4.trans h3
  omega

/-- `λ₊(M) ∣ L` iff `2 ∣ L` when `M = 1` and `p + 1 ∣ L` for every prime `p ∣ M`. -/
private lemma lam_dvd_iff (M L : ℕ) :
    lambdaA (-1) M ∣ L ↔ (M = 1 → 2 ∣ L) ∧ ∀ p ∈ M.primeFactors, p + 1 ∣ L := by
  unfold lambdaA
  by_cases hM : M = 1
  · subst hM; simp
  · simp only [if_neg hM, Finset.lcm_dvd_iff]
    constructor
    · intro h
      refine ⟨fun h1 => absurd h1 hM, fun p hp => ?_⟩
      have := h p hp
      have e : (((p : ℤ) - (-1)).natAbs) = p + 1 := by omega
      rwa [e] at this
    · rintro ⟨-, h⟩ p hp
      have e : (((p : ℤ) - (-1)).natAbs) = p + 1 := by omega
      rw [e]; exact h p hp

private lemma prod_modEq {q₀ : ℕ} {a₀ : ℤ} {N : ℕ} (hN : Squarefree N)
    (h : ∀ p ∈ N.primeFactors, (p : ℤ) ≡ a₀ [ZMOD q₀]) :
    (N : ℤ) ≡ a₀ ^ N.primeFactors.card [ZMOD q₀] := by
  rw [← ZMod.intCast_eq_intCast_iff]
  have e : ((N : ℕ) : ZMod q₀) = ∏ p ∈ N.primeFactors, (p : ZMod q₀) := by
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hN]
    rw [Nat.cast_prod]
  push_cast
  rw [e, ← Finset.prod_const]
  apply Finset.prod_congr rfl
  intro p hp
  have := (ZMod.intCast_eq_intCast_iff _ _ _).2 (h p hp)
  simpa using this

private lemma lam_dvd_succ {n : ℕ} (h : ABCarmichael.IsABCarmichael (-1) (-1) n) {g : ℕ} (hg : g ∣ n) :
    lambdaA (-1) g ∣ n + 1 := by
  have hn0 : n ≠ 0 := by have := h.1; omega
  refine (lam_dvd_iff g (n + 1)).2 ⟨fun _ => ?_, fun p hp => ?_⟩
  · obtain ⟨j, hj⟩ := lc_odd h
    exact ⟨j + 1, by omega⟩
  · exact lc_kor h p (Nat.mem_primeFactors.2 ⟨Nat.prime_of_mem_primeFactors hp,
      (Nat.dvd_of_mem_primeFactors hp).trans hg, hn0⟩)

private lemma three_case {n : ℕ} (h : ABCarmichael.IsABCarmichael (-1) (-1) n) (h3 : 3 ∣ n) :
    n % 9 = 3 := by
  have hn0 : n ≠ 0 := by have := h.1; omega
  obtain ⟨k, hk⟩ := h3
  have hsq : Squarefree n := h.2.2.1
  have hksq : Squarefree k := by
    refine Squarefree.squarefree_of_dvd ?_ hsq
    exact ⟨3, by rw [hk]; ring⟩
  have hk0 : k ≠ 0 := by rintro rfl; omega
  have hall : ∀ p ∈ k.primeFactors, (p : ℤ) ≡ 1 [ZMOD 3] := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpk := Nat.dvd_of_mem_primeFactors hp
    have hpn : p ∈ n.primeFactors :=
      Nat.mem_primeFactors.2 ⟨hpp, by rw [hk]; exact Dvd.dvd.mul_left hpk 3, hn0⟩
    have h1 := lc_kor h p hpn
    have hp3 : p ≠ 3 := by
      rintro rfl
      obtain ⟨j, hj⟩ := hpk
      have : 3 * 3 ∣ n := ⟨j, by rw [hk, hj]; ring⟩
      exact absurd (hsq 3 this) (by norm_num)
    have hp0 : p % 3 ≠ 0 := by
      intro h0
      have : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
      exact hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hpp).1 this).symm
    have hp2 : p % 3 ≠ 2 := by
      intro h2
      have : 3 ∣ p + 1 := by omega
      have h4 := this.trans h1
      omega
    show (p : ℤ) % 3 = (1 : ℤ) % 3
    omega
  have := prod_modEq hksq hall
  have h5 : (k : ℤ) % 3 = 1 := by
    have := this
    simpa [Int.ModEq] using this
  omega

end P261S3

open LarsenShiftedCarmichael P261S3 in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_lc_necessity (m : ℕ) (hm : 0 < m) (r : ℤ) (n : ℕ)
    (hn : ABCarmichael.IsABCarmichael (-1) (-1) n) (hnr : (n : ℤ) ≡ r [ZMOD m]) :
    IsLCCompatible r m := by
  have hn0 : n ≠ 0 := by have := hn.1; omega
  have hmr : (m : ℤ) ∣ r - n := Int.modEq_iff_dvd.1 hnr
  have hgm : Int.gcd r m ∣ m := Int.natCast_dvd_natCast.1 (Int.gcd_dvd_right r m)
  have hgr : ((Int.gcd r m : ℕ) : ℤ) ∣ r := Int.gcd_dvd_left r m
  have hgn : Int.gcd r m ∣ n := by
    have h1 : ((Int.gcd r m : ℕ) : ℤ) ∣ r - n :=
      dvd_trans (by exact_mod_cast hgm) hmr
    have h2 : ((Int.gcd r m : ℕ) : ℤ) ∣ (n : ℤ) := by
      have := dvd_sub hgr h1
      simpa using this
    exact_mod_cast h2
  have hlam := lam_dvd_succ hn hgn
  have hodd : Odd n := lc_odd hn
  have hsqg : Squarefree (Int.gcd r m) := Squarefree.squarefree_of_dvd hgn hn.2.2.1
  have hgodd : Odd (Int.gcd r m) := Odd.of_dvd_nat hodd hgn
  refine ⟨hsqg, ?_, ?_, ?_⟩
  · refine Nat.Coprime.mul_right (Nat.coprime_two_right.2 hgodd |> fun h => h) ?_
    have hc : Nat.Coprime n (n + 1) := by simp
    exact Nat.Coprime.coprime_dvd_right hlam (Nat.Coprime.coprime_dvd_left hgn hc)
  · have h1 : Nat.gcd (lambdaA (-1) (Int.gcd r m)) m ∣ n + 1 :=
      (Nat.gcd_dvd_left _ _).trans hlam
    have h2 : (((Nat.gcd (lambdaA (-1) (Int.gcd r m)) m : ℕ)) : ℤ) ∣ r - n :=
      dvd_trans (by exact_mod_cast Nat.gcd_dvd_right _ _) hmr
    have h3 : (((Nat.gcd (lambdaA (-1) (Int.gcd r m)) m : ℕ)) : ℤ) ∣ ((n + 1 : ℕ) : ℤ) := by
      exact_mod_cast h1
    have := dvd_add h3 h2
    have e : (((n + 1 : ℕ) : ℤ)) + (r - n) = r + 1 := by push_cast; ring
    rwa [e] at this
  · intro h3 h9
    have h3n : 3 ∣ n := h3.trans hgn
    have hn9 : n % 9 = 3 := three_case hn h3n
    have h9m : (9 : ℤ) ∣ (m : ℤ) := by exact_mod_cast h9
    have h9r : (9 : ℤ) ∣ r - n := h9m.trans hmr
    have : (n : ℤ) % 9 = 3 := by omega
    unfold Int.ModEq
    omega
