/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.cor_ab_one`, Prove2Me theorem 74df3359-5db8-5cd3-b55f-082031056272
  https://prove2.me/theorems/74df3359-5db8-5cd3-b55f-082031056272
Submission 7fe0cdf2-f2e1-4290-ab49-6158cde53e13 by vincentmele,
  submitted 2026-12-31 02:43 UTC, accepted 2026-12-31 02:46 UTC.
Statement by vincentmele, published 2026-12-31 02:16 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-31 02:46 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_cor_ab_one`;
  10 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelAB
import Theorems.Thm_LarsenShiftedCarmichael_ab_witness_odd_from_seeds
import Theorems.Thm_LarsenShiftedCarmichael_prop_4_1_seeds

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

namespace P262C
open LarsenShiftedCarmichael P262AB2

private lemma gcd_nat (b : ℤ) (n : ℕ) : Int.gcd b n = Nat.gcd b.natAbs n := by
  simp [Int.gcd]

private lemma ab_cop {a b : ℤ} (ha : a = 1 ∨ a = -1) (hb : Odd b) {n : ℕ}
    (h : ABCarmichael.IsABCarmichael a b n) (hnb : Int.gcd n b = 1) {g : ℕ} (hg : g ∣ n) :
    Nat.Coprime g (lambdaA a g) ∧ Int.gcd b (lambdaA a g) = 1 ∧ Int.gcd b g = 1 := by
  have hlam := lam_dvd_sub ha hb h hg
  have hdvd1 : ∀ d : ℤ, d ∣ (n : ℤ) → d ∣ b → d ∣ 1 := by
    intro d h1 h2
    have := Int.dvd_coe_gcd h1 h2
    simpa [hnb] using this
  refine ⟨?_, ?_, ?_⟩
  · have h1 : ((Nat.gcd g (lambdaA a g) : ℕ) : ℤ) ∣ n := by
      exact_mod_cast (Nat.gcd_dvd_left _ _).trans hg
    have h2 : ((Nat.gcd g (lambdaA a g) : ℕ) : ℤ) ∣ (n : ℤ) - b :=
      dvd_trans (by exact_mod_cast Nat.gcd_dvd_right _ _) hlam
    have h3 : ((Nat.gcd g (lambdaA a g) : ℕ) : ℤ) ∣ b := by
      have := dvd_sub h1 h2
      simpa using this
    have h4 := hdvd1 _ h1 h3
    have h5 : Nat.gcd g (lambdaA a g) ∣ 1 := by exact_mod_cast h4
    exact Nat.dvd_one.1 h5
  · have h1 : ((Int.gcd b (lambdaA a g) : ℕ) : ℤ) ∣ b := Int.gcd_dvd_left _ _
    have h2 : ((Int.gcd b (lambdaA a g) : ℕ) : ℤ) ∣ (n : ℤ) - b :=
      dvd_trans (Int.gcd_dvd_right _ _) hlam
    have h3 : ((Int.gcd b (lambdaA a g) : ℕ) : ℤ) ∣ n := by
      have := dvd_add h2 h1
      simpa using this
    have h5 : Int.gcd b (lambdaA a g) ∣ 1 := by exact_mod_cast hdvd1 _ h3 h1
    exact Nat.dvd_one.1 h5
  · have h1 : ((Int.gcd b g : ℕ) : ℤ) ∣ b := Int.gcd_dvd_left _ _
    have h2 : ((Int.gcd b g : ℕ) : ℤ) ∣ n :=
      dvd_trans (Int.gcd_dvd_right _ _) (by exact_mod_cast hg)
    have h5 : Int.gcd b g ∣ 1 := by exact_mod_cast hdvd1 _ h2 h1
    exact Nat.dvd_one.1 h5

private lemma notInE (b : ℤ) (G P : ℕ) (hP : Squarefree P) (hex : ∃ p ∈ P.primeFactors, p ≠ 3)
    (hPb : ∀ p ∈ P.primeFactors, ¬ (p : ℤ) ∣ b ∧ ¬ p ∣ G) :
    ¬ InE (b * ((G * P : ℕ) : ℤ)) := by
  rintro ⟨s, -, h⟩
  obtain ⟨p, hp, hp3⟩ := hex
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpP := Nat.dvd_of_mem_primeFactors hp
  obtain ⟨hpb, hpG⟩ := hPb p hp
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hpp
  have hdv : (p : ℤ) ∣ b * ((G * P : ℕ) : ℤ) := by
    apply Dvd.dvd.mul_left
    exact_mod_cast Dvd.dvd.mul_left hpP G
  have hps : (p : ℤ) ∣ s := by
    rcases h with h | h
    · rw [h] at hdv
      exact hpZ.dvd_of_dvd_pow (dvd_neg.1 hdv : (p : ℤ) ∣ s ^ 2)
    · rw [h, neg_mul] at hdv
      have h' : (p : ℤ) ∣ 3 * s ^ 2 := dvd_neg.1 hdv
      rcases hpZ.dvd_or_dvd h' with h3 | h3
      · exfalso
        have : p ∣ 3 := by exact_mod_cast h3
        exact hp3 ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_three).1 this)
      · exact hpZ.dvd_of_dvd_pow h3
  have hpp2 : ((p * p : ℕ) : ℤ) ∣ b * ((G * P : ℕ) : ℤ) := by
    obtain ⟨u, hu⟩ := hps
    rcases h with h | h
    · rw [h, hu]; exact ⟨-(u ^ 2), by push_cast; ring⟩
    · rw [h, hu]; exact ⟨-(3 * u ^ 2), by push_cast; ring⟩
  have h2' : p * p ∣ b.natAbs * (G * P) := by
    have := Int.natCast_dvd.1 hpp2
    simpa [Int.natAbs_mul] using this
  have hcb : Nat.Coprime (p * p) b.natAbs :=
    Nat.Coprime.mul_left ((Nat.Prime.coprime_iff_not_dvd hpp).2 (fun h => hpb (Int.natCast_dvd.2 h)))
      ((Nat.Prime.coprime_iff_not_dvd hpp).2 (fun h => hpb (Int.natCast_dvd.2 h)))
  have h3' : p * p ∣ G * P := (Nat.Coprime.dvd_mul_left hcb).1 h2'
  have hcG : Nat.Coprime (p * p) G :=
    Nat.Coprime.mul_left ((Nat.Prime.coprime_iff_not_dvd hpp).2 hpG)
      ((Nat.Prime.coprime_iff_not_dvd hpp).2 hpG)
  have h4' : p * p ∣ P := (Nat.Coprime.dvd_mul_left hcG).1 h3'
  have hu := Nat.isUnit_iff.1 (hP p h4')
  exact absurd hu hpp.one_lt.ne'

private lemma gcd_congr_mod (x y : ℤ) (n : ℕ) (h : x ≡ y [ZMOD n]) : Int.gcd x n = Int.gcd y n := by
  have key : ∀ x y : ℤ, (n : ℤ) ∣ y - x → Int.gcd y n ∣ Int.gcd x n := by
    intro x y hxy
    have hy : ((Int.gcd y n : ℕ) : ℤ) ∣ y := Int.gcd_dvd_left y n
    have hn : ((Int.gcd y n : ℕ) : ℤ) ∣ (n : ℤ) := Int.gcd_dvd_right y n
    have h2 : ((Int.gcd y n : ℕ) : ℤ) ∣ x := by
      have : x = y - (y - x) := by ring
      rw [this]; exact dvd_sub hy (dvd_trans hn hxy)
    have h3 := Int.dvd_coe_gcd h2 hn
    exact_mod_cast h3
  have h1 : (n : ℤ) ∣ y - x := Int.modEq_iff_dvd.1 h
  have h1' : (n : ℤ) ∣ x - y := by
    have := dvd_neg.2 h1
    rwa [neg_sub] at this
  exact Nat.dvd_antisymm (key y x h1') (key x y h1)

private lemma wit_of_ab {a b : ℤ} (ha : a = 1 ∨ a = -1) (hb : Odd b) {m : ℕ} (hm : 0 < m) {r : ℤ} {n₁ : ℕ}
    (h : ABCarmichael.IsABCarmichael a b n₁) (hnb : Int.gcd n₁ b = 1)
    (hr : (n₁ : ℤ) ≡ r [ZMOD m]) : ABOddOrderWitness a b r m n₁ := by
  have hn0 : 0 < n₁ := by have := h.1; omega
  have hlam := lam_dvd_sub ha hb h (dvd_refl n₁)
  have hodd := ab_odd ha hb h
  obtain ⟨hc1, hc2, hc3⟩ := ab_cop ha hb h hnb (dvd_refl n₁)
  have hgcd : Nat.gcd n₁ m = Int.gcd r m := by
    have := gcd_congr_mod (n₁ : ℤ) r m hr
    rw [← this]
    exact (Int.gcd_natCast_natCast n₁ m).symm
  have hex : ∃ p ∈ n₁.primeFactors, p ≠ 3 := by
    by_contra hcon
    push_neg at hcon
    have hprod := Nat.prod_primeFactors_of_squarefree h.2.2.1
    have hne : n₁.primeFactors.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty, Ne, Nat.primeFactors_eq_empty]
      have := h.1; omega
    have hsing : n₁.primeFactors = {3} := by
      rw [Finset.eq_singleton_iff_unique_mem]
      obtain ⟨p, hp⟩ := hne
      have := hcon p hp
      subst this
      exact ⟨hp, hcon⟩
    rw [hsing, Finset.prod_singleton] at hprod
    exact h.2.1 (by rw [← hprod]; exact Nat.prime_three)
  have hnE : ¬ InE (b * (n₁ : ℤ)) := by
    have := notInE b 1 n₁ h.2.2.1 hex (fun p hp => by
      refine ⟨?_, by
        intro hp1; exact (Nat.prime_of_mem_primeFactors hp).one_lt.ne' (Nat.dvd_one.1 hp1)⟩
      intro hpb
      have hpn : (p : ℤ) ∣ n₁ := by exact_mod_cast Nat.dvd_of_mem_primeFactors hp
      have := Int.dvd_coe_gcd hpn hpb
      rw [hnb] at this
      have : p ∣ 1 := by exact_mod_cast this
      exact (Nat.prime_of_mem_primeFactors hp).one_lt.ne' (Nat.dvd_one.1 this))
    simpa using this
  have hbase : ABWitnessBase a b r m n₁ :=
    ⟨hn0, hodd, h.2.2.1, hc3, hc1, hc2, hnE, hgcd⟩
  refine ⟨hbase, 1, ⟨?_, ?_⟩, ?_⟩
  · refine (Int.modEq_iff_dvd.2 ?_)
    have := dvd_neg.2 hlam
    have e : -((n₁ : ℤ) - b) = b - 1 * (n₁ : ℤ) := by ring
    rwa [e] at this
  · have hmr : (m : ℤ) ∣ r - n₁ := Int.modEq_iff_dvd.1 hr
    have hgm : Int.gcd r m ∣ m := Int.natCast_dvd_natCast.1 (Int.gcd_dvd_right r m)
    have hgr : ((Int.gcd r m : ℕ) : ℤ) ∣ r := Int.gcd_dvd_left r m
    have hgn : Int.gcd r m ∣ n₁ := by rw [← hgcd]; exact Nat.gcd_dvd_left _ _
    have hgpos : 0 < Int.gcd r m := Nat.pos_of_dvd_of_pos hgm hm
    obtain ⟨M', hM'⟩ := hgn
    obtain ⟨m', hm'⟩ := hgm
    obtain ⟨r', hr'⟩ := hgr
    set g := Int.gcd r m with hg
    have e1 : n₁ / g = M' := by rw [hM']; exact Nat.mul_div_cancel_left _ hgpos
    have e2 : m / g = m' := by rw [hm']; exact Nat.mul_div_cancel_left _ hgpos
    have e3 : r / (g : ℤ) = r' := by rw [hr']; exact Int.mul_ediv_cancel_left _ (by exact_mod_cast hgpos.ne')
    rw [e1, e2, e3]
    have hg0 : (g : ℤ) ≠ 0 := by exact_mod_cast hgpos.ne'
    have h1 : (g : ℤ) * (m' : ℤ) ∣ (g : ℤ) * (r' - M') := by
      have e4 : (m : ℤ) = (g : ℤ) * (m' : ℤ) := by rw [hm']; push_cast; ring
      have e5 : r - (n₁ : ℤ) = (g : ℤ) * (r' - M') := by
        rw [hM', hr']; push_cast; ring
      rw [← e4, ← e5]; exact hmr
    have h2 := (mul_dvd_mul_iff_left hg0).1 h1
    refine Int.modEq_iff_dvd.2 ?_
    simpa using h2
  · simp

private lemma count_ge {a b : ℤ} {m : ℕ} {r : ℤ} (M : ℕ) (x : ℝ) :
    ({n : ℕ | ABCarmichael.IsABCarmichael a b n ∧ Nat.Coprime n (2 * b).natAbs ∧
      (n : ℤ) ≡ r [ZMOD m] ∧ M ∣ n ∧ (n : ℝ) ≤ x}.ncard : ℝ) ≤ (abCountAP a b r m x : ℝ) := by
  unfold abCountAP
  have hfin : {n : ℕ | ABCarmichael.IsABCarmichael a b n ∧ Nat.Coprime n (2 * b).natAbs ∧
      (n : ℤ) ≡ r [ZMOD m] ∧ (n : ℝ) ≤ x}.Finite := by
    refine (Set.finite_Iic ⌊x⌋₊).subset ?_
    intro n hn
    exact Nat.le_floor hn.2.2.2
  have hsub : {n : ℕ | ABCarmichael.IsABCarmichael a b n ∧ Nat.Coprime n (2 * b).natAbs ∧
      (n : ℤ) ≡ r [ZMOD m] ∧ M ∣ n ∧ (n : ℝ) ≤ x} ⊆ {n : ℕ | ABCarmichael.IsABCarmichael a b n ∧
      Nat.Coprime n (2 * b).natAbs ∧ (n : ℤ) ≡ r [ZMOD m] ∧ (n : ℝ) ≤ x} :=
    fun n hn => ⟨hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.2⟩
  exact_mod_cast Set.ncard_le_ncard hsub hfin

end P262C

open LarsenShiftedCarmichael in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_cor_ab_one (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : Odd b) :
    (∀ (m : ℕ), 0 < m → ∀ (r : ℤ),
      (∃ n₁ : ℕ, ABCarmichael.IsABCarmichael a b n₁ ∧ Int.gcd n₁ b = 1 ∧ (n₁ : ℤ) ≡ r [ZMOD m]) →
      ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
        x ^ ((1 : ℝ) / 108 - ε) < (abCountAP a b r m x : ℝ)) ∧
    (∀ (d n₁ : ℕ), 0 < d → ABCarmichael.IsABCarmichael a b n₁ → Int.gcd n₁ b = 1 → d ∣ n₁ →
      ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
        x ^ ((1 : ℝ) / 108 - ε) < (abCountAP a b 0 d x : ℝ)) := by
  have part1 : ∀ (m : ℕ), 0 < m → ∀ (r : ℤ),
      (∃ n₁ : ℕ, ABCarmichael.IsABCarmichael a b n₁ ∧ Int.gcd n₁ b = 1 ∧ (n₁ : ℤ) ≡ r [ZMOD m]) →
      ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
        x ^ ((1 : ℝ) / 108 - ε) < (abCountAP a b r m x : ℝ) := by
    intro m hm r ⟨n₁, h, hnb, hr⟩ ε hε
    obtain ⟨x₀, hx₀⟩ := ab_witness_odd_from_seeds prop_4_1_seeds a b ha hb m hm r n₁
      (P262C.wit_of_ab ha hb hm h hnb hr) ε hε
    exact ⟨x₀, fun x hx => lt_of_lt_of_le (hx₀ x hx) (P262C.count_ge n₁ x)⟩
  refine ⟨part1, ?_⟩
  intro d n₁ hd h hnb hdn ε hε
  exact part1 d hd 0 ⟨n₁, h, hnb, Int.modEq_zero_iff_dvd.2 (by exact_mod_cast hdn)⟩ ε hε
