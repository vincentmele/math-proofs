/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.ab_necessity`, Prove2Me theorem e0cd4ae1-dc13-5e41-bfaa-1abd27ea87b8
  https://prove2.me/theorems/e0cd4ae1-dc13-5e41-bfaa-1abd27ea87b8
Submission 9204b557-89e6-4958-aede-e9266c413bce by vincentmele,
  submitted 2026-12-31 02:38 UTC, accepted 2026-12-31 02:40 UTC.
Statement by vincentmele, published 2026-12-31 02:11 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-31 02:40 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_ab_necessity`;
  4 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelAB

namespace P262AB2
open LarsenShiftedCarmichael

private lemma lam_dvd_iff (a : ℤ) (M L : ℕ) :
    lambdaA a M ∣ L ↔ (M = 1 → 2 ∣ L) ∧ ∀ p ∈ M.primeFactors, ((p : ℤ) - a).natAbs ∣ L := by
  unfold lambdaA
  by_cases hM : M = 1
  · subst hM; simp
  · simp only [if_neg hM, Finset.lcm_dvd_iff]
    constructor
    · intro h; exact ⟨fun h1 => absurd h1 hM, h⟩
    · rintro ⟨-, h⟩; exact h

private lemma ab_odd {a b : ℤ} (ha : a = 1 ∨ a = -1) (hb : Odd b) {n : ℕ}
    (h : ABCarmichael.IsABCarmichael a b n) : Odd n := by
  by_contra hev
  have h2 : 2 ∣ n := by
    rcases Nat.even_or_odd n with he | ho
    · exact even_iff_two_dvd.1 he
    · exact absurd ho hev
  have hn1 : 1 < n := h.1
  have hnp : ¬ n.Prime := h.2.1
  have hsq : Squarefree n := h.2.2.1
  obtain ⟨k, hk⟩ := h2
  have hk2 : 2 ≤ k := by
    have : k ≠ 1 := by
      rintro rfl
      exact hnp (by rw [hk]; exact Nat.prime_two)
    omega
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
  have h3 := h.2.2.2.2 q hmem
  have hodd := hqp.odd_of_ne_two hq2
  obtain ⟨j, hj⟩ := hodd
  obtain ⟨c, hc⟩ := hb
  have h4 : (2 : ℤ) ∣ (q : ℤ) - a := by rcases ha with rfl | rfl <;> omega
  have h5 : (2 : ℤ) ∣ (n : ℤ) - b := dvd_trans h4 h3
  omega

private lemma lam_dvd_sub {a b : ℤ} (ha : a = 1 ∨ a = -1) (hb : Odd b) {n : ℕ}
    (h : ABCarmichael.IsABCarmichael a b n) {g : ℕ} (hg : g ∣ n) :
    ((lambdaA a g : ℕ) : ℤ) ∣ (n : ℤ) - b := by
  have hn0 : n ≠ 0 := by have := h.1; omega
  rw [Int.natCast_dvd]
  refine (lam_dvd_iff a g _).2 ⟨fun _ => ?_, fun p hp => ?_⟩
  · obtain ⟨j, hj⟩ := ab_odd ha hb h
    obtain ⟨c, hc⟩ := hb
    omega
  · have := h.2.2.2.2 p (Nat.mem_primeFactors.2 ⟨Nat.prime_of_mem_primeFactors hp,
      (Nat.dvd_of_mem_primeFactors hp).trans hg, hn0⟩)
    exact Int.natAbs_dvd_natAbs.2 this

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

end P262AB2

open LarsenShiftedCarmichael P262AB2 in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_ab_necessity (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : Odd b) (m : ℕ) (hm : 0 < m) (r : ℤ) (n : ℕ)
    (hn : ABCarmichael.IsABCarmichael a b n) (hnb : Int.gcd n b = 1) (hnr : (n : ℤ) ≡ r [ZMOD m]) :
    IsABCompatible a b r m := by
  have hn0 : n ≠ 0 := by have := hn.1; omega
  have hsq : Squarefree n := hn.2.2.1
  have hodd : Odd n := ab_odd ha hb hn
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
  have hlam := lam_dvd_sub ha hb hn hgn
  have hdvd1 : ∀ d : ℤ, d ∣ (n : ℤ) → d ∣ b → d ∣ 1 := by
    intro d h1 h2
    have := Int.dvd_coe_gcd h1 h2
    simpa [hnb] using this
  have hsqg : Squarefree (Int.gcd r m) := Squarefree.squarefree_of_dvd hgn hsq
  have hgodd : Odd (Int.gcd r m) := Odd.of_dvd_nat hodd hgn
  have hc1 : Nat.Coprime (Int.gcd r m) (lambdaA a (Int.gcd r m)) := by
    have h1 : ((Nat.gcd (Int.gcd r m) (lambdaA a (Int.gcd r m)) : ℕ) : ℤ) ∣ n := by
      exact_mod_cast (Nat.gcd_dvd_left _ _).trans hgn
    have h2 : ((Nat.gcd (Int.gcd r m) (lambdaA a (Int.gcd r m)) : ℕ) : ℤ) ∣ (n : ℤ) - b :=
      dvd_trans (by exact_mod_cast Nat.gcd_dvd_right _ _) hlam
    have h3 : ((Nat.gcd (Int.gcd r m) (lambdaA a (Int.gcd r m)) : ℕ) : ℤ) ∣ b := by
      have := dvd_sub h1 h2
      simpa using this
    have h4 := hdvd1 _ h1 h3
    have h5 : Nat.gcd (Int.gcd r m) (lambdaA a (Int.gcd r m)) ∣ 1 := by exact_mod_cast h4
    exact Nat.dvd_one.1 h5
  have hc2 : Int.gcd b (Int.gcd r m) = 1 := by
    have h1 : ((Int.gcd b (Int.gcd r m) : ℕ) : ℤ) ∣ b := Int.gcd_dvd_left _ _
    have h2 : ((Int.gcd b (Int.gcd r m) : ℕ) : ℤ) ∣ n :=
      dvd_trans (Int.gcd_dvd_right _ _) (by exact_mod_cast hgn)
    have h5 : Int.gcd b (Int.gcd r m) ∣ 1 := by exact_mod_cast hdvd1 _ h2 h1
    exact Nat.dvd_one.1 h5
  have hc3 : Int.gcd b (lambdaA a (Int.gcd r m)) = 1 := by
    have h1 : ((Int.gcd b (lambdaA a (Int.gcd r m)) : ℕ) : ℤ) ∣ b := Int.gcd_dvd_left _ _
    have h2 : ((Int.gcd b (lambdaA a (Int.gcd r m)) : ℕ) : ℤ) ∣ (n : ℤ) - b :=
      dvd_trans (Int.gcd_dvd_right _ _) hlam
    have h3 : ((Int.gcd b (lambdaA a (Int.gcd r m)) : ℕ) : ℤ) ∣ n := by
      have := dvd_add h2 h1
      simpa using this
    have h5 : Int.gcd b (lambdaA a (Int.gcd r m)) ∣ 1 := by exact_mod_cast hdvd1 _ h3 h1
    exact Nat.dvd_one.1 h5
  have hc4 : ((Nat.gcd (lambdaA a (Int.gcd r m)) m : ℕ) : ℤ) ∣ r - b := by
    have h1 : ((Nat.gcd (lambdaA a (Int.gcd r m)) m : ℕ) : ℤ) ∣ (n : ℤ) - b :=
      dvd_trans (by exact_mod_cast Nat.gcd_dvd_left _ _) hlam
    have h2 : ((Nat.gcd (lambdaA a (Int.gcd r m)) m : ℕ) : ℤ) ∣ r - n :=
      dvd_trans (by exact_mod_cast Nat.gcd_dvd_right _ _) hmr
    have := dvd_add h2 h1
    have e : (r - (n : ℤ)) + ((n : ℤ) - b) = r - b := by ring
    rwa [e] at this
  have hgpos : 0 < Int.gcd r m := Nat.pos_of_dvd_of_pos hgm hm
  obtain ⟨k, hk⟩ := hgn
  obtain ⟨m', hm'⟩ := hgm
  obtain ⟨r', hr'⟩ := hgr
  set g := Int.gcd r m with hg
  have e2 : m / g = m' := by rw [hm']; exact Nat.mul_div_cancel_left _ hgpos
  have e3 : r / (g : ℤ) = r' := by
    rw [hr']; exact Int.mul_ediv_cancel_left _ (by exact_mod_cast hgpos.ne')
  have hkr : (k : ℤ) ≡ r' [ZMOD m'] := by
    have h1 : ((g : ℤ) * m') ∣ (g : ℤ) * (r' - k) := by
      have e5 : (m : ℤ) = g * m' := by rw [hm']; push_cast; ring
      have h2 : r - (n : ℤ) = g * (r' - k) := by rw [hr', hk]; push_cast; ring
      rw [← e5, ← h2]; exact hmr
    have := (mul_dvd_mul_iff_left (by exact_mod_cast hgpos.ne')).1 h1
    exact Int.modEq_iff_dvd.2 this
  have hksq : Squarefree k := Squarefree.squarefree_of_dvd ⟨g, by rw [hk]; ring⟩ hsq
  have hkp : ∀ p ∈ k.primeFactors, p.Prime ∧ ((p : ℤ) - a) ∣ ((n : ℤ) - b) ∧ ¬ p ∣ m ∧ Odd p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpk := Nat.dvd_of_mem_primeFactors hp
    have hpn : p ∣ n := by rw [hk]; exact Dvd.dvd.mul_left hpk g
    have hpnf : p ∈ n.primeFactors := Nat.mem_primeFactors.2 ⟨hpp, hpn, hn0⟩
    refine ⟨hpp, hn.2.2.2.2 p hpnf, ?_, Odd.of_dvd_nat hodd hpn⟩
    intro hpm
    have hpr : (p : ℤ) ∣ r := by
      have h1 : (p : ℤ) ∣ r - n := dvd_trans (by exact_mod_cast hpm) hmr
      have := dvd_add h1 (show (p : ℤ) ∣ (n : ℤ) by exact_mod_cast hpn)
      simpa using this
    have hpg : p ∣ g := by
      have := Int.dvd_coe_gcd hpr (show (p : ℤ) ∣ (m : ℤ) by exact_mod_cast hpm)
      exact_mod_cast this
    have : p * p ∣ n := by rw [hk]; exact Nat.mul_dvd_mul hpg hpk
    have hu := Nat.isUnit_iff.1 (hsq p this)
    exact absurd hu hpp.one_lt.ne'
  have hN4 : ABN4 b r m → ¬ (4 : ℤ) ∣ (n : ℤ) - b := by
    rintro ⟨h4m, h4r⟩ h4n
    apply h4r
    have : (4 : ℤ) ∣ r - n := (by exact_mod_cast h4m : (4 : ℤ) ∣ (m : ℤ)).trans hmr
    omega
  have hN3 : ABN3 b r m → ¬ (3 : ℤ) ∣ (n : ℤ) - b := by
    rintro (h3b | ⟨h3m, h3r⟩) h3n
    · have h3 : (3 : ℤ) ∣ (n : ℤ) := by omega
      have := hdvd1 3 h3 h3b
      omega
    · apply h3r
      have : (3 : ℤ) ∣ r - n := (by exact_mod_cast h3m : (3 : ℤ) ∣ (m : ℤ)).trans hmr
      omega
  have hp4 : ∀ p ∈ k.primeFactors, ¬ (4 : ℤ) ∣ (n : ℤ) - b → (p : ℤ) ≡ a + 2 [ZMOD 4] := by
    intro p hp h4
    obtain ⟨hpp, hpd, hpm, hpo⟩ := hkp p hp
    by_contra hne
    apply h4
    refine dvd_trans ?_ hpd
    obtain ⟨j, hj⟩ := hpo
    unfold Int.ModEq at hne
    omega
  have hp3 : ∀ p ∈ k.primeFactors, 3 ∣ m → ¬ (3 : ℤ) ∣ (n : ℤ) - b → (p : ℤ) ≡ -a [ZMOD 3] := by
    intro p hp h3m h3
    obtain ⟨hpp, hpd, hpm, hpo⟩ := hkp p hp
    have hp0 : ¬ (3 : ℤ) ∣ (p : ℤ) := by
      intro h
      have h' : 3 ∣ p := by exact_mod_cast h
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hpp).1 h'
      apply hpm; rw [← this]; exact h3m
    have h1 : ¬ (3 : ℤ) ∣ (p : ℤ) - a := fun h => h3 (dvd_trans h hpd)
    unfold Int.ModEq
    omega
  have hcop4g : Nat.Coprime 4 g := by
    have : Nat.Coprime 2 g := Nat.coprime_two_left.2 hgodd
    simpa using Nat.Coprime.pow_left 2 this
  have h4m' : 4 ∣ m → 4 ∣ m' := by
    intro h
    rw [hm'] at h
    exact (Nat.Coprime.dvd_of_dvd_mul_left hcop4g h)
  refine ⟨hgodd, hsqg, hc2, hc1, hc3, hc4, ?_, ?_⟩
  · intro hA
    rw [e2, e3]
    refine ⟨fun hN => ?_, fun hN h3 => ?_⟩
    · have h4n := hN4 hN
      have hall : ∀ p ∈ k.primeFactors, (p : ℤ) ≡ 1 [ZMOD 4] := by
        intro p hp
        have := hp4 p hp h4n
        rw [hA] at this
        simpa using this
      have hk1 := prod_modEq hksq hall
      rw [one_pow] at hk1
      have hm4 : 4 ∣ m' := h4m' hN.1
      have hkr4 : (k : ℤ) ≡ r' [ZMOD 4] :=
        Int.ModEq.of_dvd (by exact_mod_cast hm4) hkr
      exact hkr4.symm.trans hk1
    · have h3n := hN3 hN
      have h3m : 3 ∣ m := by rw [hm']; exact Dvd.dvd.mul_left h3 g
      have hall : ∀ p ∈ k.primeFactors, (p : ℤ) ≡ 1 [ZMOD 3] := by
        intro p hp
        have := hp3 p hp h3m h3n
        rw [hA] at this
        simpa using this
      have hk1 := prod_modEq hksq hall
      rw [one_pow] at hk1
      have hkr3 : (k : ℤ) ≡ r' [ZMOD 3] :=
        Int.ModEq.of_dvd (by exact_mod_cast h3) hkr
      exact hkr3.symm.trans hk1
  · intro hA hN4' hN3' h3
    rw [e2] at h3
    rw [e3]
    have h4n := hN4 hN4'
    have h3n := hN3 hN3'
    have h3m : 3 ∣ m := by rw [hm']; exact Dvd.dvd.mul_left h3 g
    have hall : ∀ p ∈ k.primeFactors, (p : ℤ) ≡ 11 [ZMOD 12] := by
      intro p hp
      have h1 := hp4 p hp h4n
      have h2 := hp3 p hp h3m h3n
      unfold Int.ModEq at h1 h2 ⊢
      omega
    have hk1 := prod_modEq hksq hall
    have hm4 : 4 ∣ m' := h4m' hN4'.1
    have h12 : 12 ∣ m' := by omega
    have hkr12 : (k : ℤ) ≡ r' [ZMOD 12] :=
      Int.ModEq.of_dvd (by exact_mod_cast h12) hkr
    have hm1 : (11 : ℤ) ^ k.primeFactors.card ≡ (-1) ^ k.primeFactors.card [ZMOD 12] :=
      Int.ModEq.pow _ (by decide)
    have hk2 := hkr12.symm.trans (hk1.trans hm1)
    rcases Nat.even_or_odd k.primeFactors.card with he | ho
    · left; rw [he.neg_one_pow] at hk2; exact hk2
    · right; rw [ho.neg_one_pow] at hk2; exact hk2.trans (by decide)
