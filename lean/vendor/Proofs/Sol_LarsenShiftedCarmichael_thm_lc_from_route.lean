/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.thm_lc_from_route`, Prove2Me theorem 9b3b67aa-de7e-5396-9ed3-a6aa0458f9de
  https://prove2.me/theorems/9b3b67aa-de7e-5396-9ed3-a6aa0458f9de
Submission 896d7caa-f777-437c-ab74-db35671e07c6 by vincentmele,
  submitted 2026-12-30 19:50 UTC, accepted 2026-12-30 19:53 UTC.
Statement by vincentmele, published 2026-12-30 19:02 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 19:53 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_thm_lc_from_route`;
  15 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelLC
import Theorems.Thm_LarsenShiftedCarmichael_lc_witness
import Theorems.Thm_LarsenShiftedCarmichael_lc_reduction

namespace P261G
open LarsenShiftedCarmichael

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

private lemma lam_even {n : ℕ} (hn : Odd n) : 2 ∣ lambdaA (-1) n := by
  by_cases h1 : n = 1
  · subst h1; simp [lambdaA]
  · obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd h1
    have hpf : p ∈ n.primeFactors := Nat.mem_primeFactors.2 ⟨hp, hpn, by rintro rfl; simp at hn⟩
    have hp2 : p ≠ 2 := by
      rintro rfl
      have : Even n := even_iff_two_dvd.2 hpn
      exact (Nat.not_even_iff_odd.2 hn) this
    have h2 : 2 ∣ p + 1 := by obtain ⟨j, hj⟩ := hp.odd_of_ne_two hp2; exact ⟨j + 1, by omega⟩
    exact h2.trans (((lam_dvd_iff n _).1 dvd_rfl).2 p hpf)

private lemma lam_mul {a b : ℕ} (ha : Odd a) (hb : Odd b) :
    lambdaA (-1) (a * b) = Nat.lcm (lambdaA (-1) a) (lambdaA (-1) b) := by
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha
  have hb0 : b ≠ 0 := by rintro rfl; simp at hb
  have hab : Odd (a * b) := ha.mul hb
  apply Nat.dvd_antisymm
  · refine (lam_dvd_iff _ _).2 ⟨fun h => ?_, fun p hp => ?_⟩
    · have : a = 1 := Nat.eq_one_of_mul_eq_one_right h
      subst this
      exact (lam_even ha).trans (Nat.dvd_lcm_left _ _)
    · rw [Nat.primeFactors_mul ha0 hb0, Finset.mem_union] at hp
      rcases hp with hp | hp
      · exact (((lam_dvd_iff a _).1 dvd_rfl).2 p hp).trans (Nat.dvd_lcm_left _ _)
      · exact (((lam_dvd_iff b _).1 dvd_rfl).2 p hp).trans (Nat.dvd_lcm_right _ _)
  · apply Nat.lcm_dvd
    · refine (lam_dvd_iff _ _).2 ⟨fun _ => lam_even hab, fun p hp => ?_⟩
      exact ((lam_dvd_iff _ _).1 dvd_rfl).2 p (by
        rw [Nat.primeFactors_mul ha0 hb0]; exact Finset.mem_union_left _ hp)
    · refine (lam_dvd_iff _ _).2 ⟨fun _ => lam_even hab, fun p hp => ?_⟩
      exact ((lam_dvd_iff _ _).1 dvd_rfl).2 p (by
        rw [Nat.primeFactors_mul ha0 hb0]; exact Finset.mem_union_right _ hp)

private lemma count_ge {m : ℕ} {r : ℤ} (M : ℕ) (x : ℝ) :
    ({n : ℕ | ABCarmichael.IsABCarmichael (-1) (-1) n ∧ (n : ℤ) ≡ r [ZMOD m] ∧ M ∣ n ∧
      (n : ℝ) ≤ x}.ncard : ℝ) ≤ (lcCountAP r m x : ℝ) := by
  unfold lcCountAP
  have hfin : {n : ℕ | ABCarmichael.IsABCarmichael (-1) (-1) n ∧ (n : ℤ) ≡ r [ZMOD m] ∧
      (n : ℝ) ≤ x}.Finite := by
    refine (Set.finite_Iic ⌊x⌋₊).subset ?_
    intro n hn
    exact Nat.le_floor hn.2.2
  have hsub : {n : ℕ | ABCarmichael.IsABCarmichael (-1) (-1) n ∧ (n : ℤ) ≡ r [ZMOD m] ∧ M ∣ n ∧
      (n : ℝ) ≤ x} ⊆ {n : ℕ | ABCarmichael.IsABCarmichael (-1) (-1) n ∧ (n : ℤ) ≡ r [ZMOD m] ∧
      (n : ℝ) ≤ x} := fun n hn => ⟨hn.1, hn.2.1, hn.2.2.2⟩
  exact_mod_cast Set.ncard_le_ncard hsub hfin

/-- Cancelling the common factor in `r' ≡ r (m)`. -/
private lemma cancel_g (g μ : ℕ) (hg : 0 < g) (P₀ : ℕ) (ρ' ρ : ℤ)
    (h : ((P₀ * g : ℕ) : ℤ) * ρ' ≡ (g : ℤ) * ρ [ZMOD ((g * μ : ℕ) : ℤ)]) :
    (P₀ : ℤ) * ρ' ≡ ρ [ZMOD (μ : ℤ)] := by
  have h1 := Int.modEq_iff_dvd.1 h
  have hg0 : (g : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  have h2 : (g : ℤ) * (μ : ℤ) ∣ (g : ℤ) * (ρ - (P₀ : ℤ) * ρ') := by
    have e : (g : ℤ) * ρ - ((P₀ * g : ℕ) : ℤ) * ρ' = (g : ℤ) * (ρ - (P₀ : ℤ) * ρ') := by
      push_cast; ring
    rw [e] at h1
    push_cast at h1
    exact h1
  exact Int.modEq_iff_dvd.2 ((mul_dvd_mul_iff_left hg0).1 h2)

/-- a pair of congruences with coprime moduli, and a square on the second. -/
private lemma crt_sq (A B : ℕ) (hA : 0 < A) (hB : 0 < B) (hcop : Nat.Coprime A B) (w : ZMod B)
    (hw : IsSquare w) :
    ∃ n : ℕ, (n : ZMod A) = 1 ∧ (n : ZMod B) = w ∧ IsSquare (n : ZMod (A * B)) := by
  haveI : NeZero A := ⟨hA.ne'⟩
  haveI : NeZero B := ⟨hB.ne'⟩
  haveI : NeZero (A * B) := ⟨(Nat.mul_pos hA hB).ne'⟩
  let e := ZMod.chineseRemainder hcop
  obtain ⟨z, hz⟩ := hw
  refine ⟨(e.symm (1, w)).val, ?_, ?_, ?_⟩
  · have h1 : e ((e.symm (1, w)).val : ZMod (A * B)) = (1, w) := by
      rw [ZMod.natCast_zmod_val]; exact e.apply_symm_apply _
    have h2 := (h1.symm.trans (map_natCast e (e.symm (1, w)).val))
    exact (congrArg Prod.fst h2).symm
  · have h1 : e ((e.symm (1, w)).val : ZMod (A * B)) = (1, w) := by
      rw [ZMod.natCast_zmod_val]; exact e.apply_symm_apply _
    have h2 := (h1.symm.trans (map_natCast e (e.symm (1, w)).val))
    exact (congrArg Prod.snd h2).symm
  · rw [ZMod.natCast_zmod_val]
    refine ⟨e.symm (1, z), ?_⟩
    rw [← map_mul]
    congr 1
    rw [hz]; simp


private lemma lam_pos (M : ℕ) : 0 < lambdaA (-1) M := by
  unfold lambdaA
  split_ifs with h
  · norm_num
  · apply Nat.pos_of_ne_zero
    intro h0
    rw [Finset.lcm_eq_zero_iff] at h0
    obtain ⟨p, hp, hp0⟩ := h0
    omega

private lemma lcm_dvd_int {a b : ℕ} {x : ℤ} (ha : (a : ℤ) ∣ x) (hb : (b : ℤ) ∣ x) :
    ((Nat.lcm a b : ℕ) : ℤ) ∣ x :=
  Int.natCast_dvd.2 (Nat.lcm_dvd (Int.natCast_dvd.1 ha) (Int.natCast_dvd.1 hb))

private lemma coprime_cl (ρ : ℤ) (N L : ℕ) (hρN : Int.gcd ρ N = 1) (t G : ℤ) (ht1 : t ≡ ρ [ZMOD N])
    (ht2 : t * G ≡ -1 [ZMOD L]) : IsCoprime t ((Nat.lcm N L : ℕ) : ℤ) := by
  have h1 : IsCoprime t (N : ℤ) := by
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.1 ht1
    obtain ⟨u, v, huv⟩ := Int.isCoprime_iff_gcd_eq_one.2 hρN
    exact ⟨u, v + u * k, by linear_combination huv - u * hk⟩
  have h2 : IsCoprime t (L : ℤ) := by
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.1 ht2
    exact ⟨-G, -k, by linear_combination hk⟩
  exact IsCoprime.of_isCoprime_of_dvd_right (h1.mul_right h2)
    (by exact_mod_cast Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))

private lemma unit_of_coprime (t : ℤ) (q : ℕ) (h : IsCoprime t (q : ℤ)) : IsUnit (t : ZMod q) := by
  obtain ⟨u, v, huv⟩ := h
  refine isUnit_iff_exists_inv.2 ⟨(u : ZMod q), ?_⟩
  have := congrArg (fun z : ℤ => (z : ZMod q)) huv
  simp at this
  simpa [mul_comm] using this

private lemma six_le (P : ℕ) (hP0 : P ≠ 0) (h : 1 < P.primeFactors.card) : 6 ≤ P := by
  obtain ⟨p, hp, q', hq', hne⟩ := Finset.one_lt_card.1 h
  have hpP := Nat.dvd_of_mem_primeFactors hp
  have hqP := Nat.dvd_of_mem_primeFactors hq'
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hqp := Nat.prime_of_mem_primeFactors hq'
  have hcop' : Nat.Coprime p q' := (Nat.coprime_primes hpp hqp).2 hne
  have hdvd : p * q' ∣ P := hcop'.mul_dvd_of_dvd_of_dvd hpP hqP
  have h1 := Nat.le_of_dvd (Nat.pos_of_ne_zero hP0) hdvd
  have h2 := hpp.two_le
  have h3 := hqp.two_le
  have h4 : 2 * 3 ≤ p * q' := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact Nat.mul_le_mul h2 (by omega)
    · calc 2 * 3 ≤ q' * p := Nat.mul_le_mul h3 (by omega)
        _ = p * q' := Nat.mul_comm _ _
  omega

private lemma s1a (n M G P q lam : ℕ) (t : ℤ) (hM : M = G * P) (hn : (n : ℤ) ≡ 1 [ZMOD q])
    (hPt : (P : ℤ) ≡ t [ZMOD q]) (hcl2 : t * (G : ℤ) ≡ -1 [ZMOD (lam : ℕ)]) (hlamq : lam ∣ q) :
    (lam : ℤ) ∣ (n : ℤ) * (M : ℤ) + 1 := by
  have h1 : (n : ℤ) * (M : ℤ) ≡ t * (G : ℤ) [ZMOD q] := by
    have : (M : ℤ) = (G : ℤ) * (P : ℤ) := by rw [hM]; push_cast; ring
    rw [this]
    calc (n : ℤ) * ((G : ℤ) * P) ≡ 1 * ((G : ℤ) * t) [ZMOD q] :=
          hn.mul ((Int.ModEq.refl _).mul hPt)
      _ = t * G := by ring
  have h3 := (Int.ModEq.of_dvd (by exact_mod_cast hlamq) h1).trans hcl2
  have := Int.modEq_iff_dvd.1 h3.symm
  simpa using this

private lemma s1b (n M MP q : ℕ) (hMo : Odd M) (hMPo : Odd MP) (h2q : 2 ∣ q) (hn : (n : ℤ) ≡ 1 [ZMOD q])
    (w : ZMod MP) (hn2 : (n : ZMod MP) = w) (hw : w * (-(M : ZMod MP)) = 1) :
    ((2 * MP : ℕ) : ℤ) ∣ (n : ℤ) * (M : ℤ) + 1 := by
  haveI : NeZero MP := ⟨hMPo.pos.ne'⟩
  have hodd2 : Odd (n : ℤ) := by
    have h2q' : (2 : ℤ) ∣ (q : ℤ) := by exact_mod_cast h2q
    have := Int.ModEq.of_dvd h2q' hn
    refine Int.odd_iff.2 ?_
    unfold Int.ModEq at this; omega
  have hev : (2 : ℤ) ∣ (n : ℤ) * (M : ℤ) + 1 := by
    have h5 : Odd ((n : ℤ) * (M : ℤ)) := hodd2.mul (by exact_mod_cast hMo)
    exact even_iff_two_dvd.1 h5.add_one
  have hMPd : (MP : ℤ) ∣ (n : ℤ) * (M : ℤ) + 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hn2]
    linear_combination (-1 : ZMod MP) * hw
  have hcop2 : IsCoprime (2 : ℤ) (MP : ℤ) := by
    have := Nat.isCoprime_iff_coprime.2 (Nat.coprime_two_left.2 hMPo)
    exact_mod_cast this
  push_cast
  exact hcop2.mul_dvd hev hMPd

private lemma s2 (n P₀ P μ q : ℕ) (t ρ' ρ : ℤ) (hn : (n : ℤ) ≡ 1 [ZMOD q]) (hPt : (P : ℤ) ≡ t [ZMOD q])
    (hμq : μ ∣ q) (hcl1 : t ≡ ρ' [ZMOD (μ : ℤ)]) (hkey : (P₀ : ℤ) * ρ' ≡ ρ [ZMOD (μ : ℤ)]) :
    (n : ℤ) * ((P₀ * P : ℕ) : ℤ) ≡ ρ [ZMOD (μ : ℤ)] := by
  have hμq' : (μ : ℤ) ∣ (q : ℤ) := by exact_mod_cast hμq
  push_cast
  calc (n : ℤ) * ((P₀ : ℤ) * P) ≡ 1 * ((P₀ : ℤ) * t) [ZMOD (μ : ℤ)] :=
        (hn.of_dvd hμq').mul ((Int.ModEq.refl _).mul (hPt.of_dvd hμq'))
    _ = (P₀ : ℤ) * t := by ring
    _ ≡ (P₀ : ℤ) * ρ' [ZMOD (μ : ℤ)] := hcl1.mul_left _
    _ ≡ ρ [ZMOD (μ : ℤ)] := hkey

private lemma sqt (n q MP K : ℕ) (hq : 0 < q) (hMP : 0 < MP) (hdvd : K ∣ q * MP)
    (hnsq : IsSquare (n : ZMod (q * MP))) : IsSquare (((n : ℤ)) : ZMod K) := by
  obtain ⟨y, hy⟩ := hnsq
  refine ⟨ZMod.castHom hdvd _ y, ?_⟩
  have := congrArg (ZMod.castHom hdvd (ZMod K)) hy
  simpa [map_mul, map_natCast] using this

end P261G

open LarsenShiftedCarmichael P261G in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_thm_lc_from_route (h53 : LCSquareMultiplierProperty) (m : ℕ) (hm : 0 < m) (r : ℤ)
    (hr : IsLCCompatible r m) (ε : ℝ) (hε : 0 < ε) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → x ^ ((1 : ℝ) / 108 - ε) < (lcCountAP r m x : ℝ) := by
  obtain ⟨P₀, r', hP0, hcop, hr'm, hr'0, hcomp, hgcd, t, hcl, ht12⟩ := lc_reduction m hm r hr
  set g := Int.gcd r m with hg
  have hgm : g ∣ m := Int.natCast_dvd_natCast.1 (Int.gcd_dvd_right r m)
  have hgpos : 0 < g := Nat.pos_of_dvd_of_pos hgm hm
  have hgcd' : r'.gcd ((P₀ * m : ℕ) : ℤ) = P₀ * g := by push_cast; exact hgcd
  set G := P₀ * g with hG
  have hGpos : 0 < G := Nat.mul_pos hP0 hgpos
  obtain ⟨μ, hμ⟩ := hgm
  have hμdef : m / g = μ := by rw [hμ]; exact Nat.mul_div_cancel_left _ hgpos
  have hμpos : 0 < μ := by
    rcases Nat.eq_zero_or_pos μ with h | h
    · rw [h] at hμ; omega
    · exact h
  have hm'G : (P₀ * m) / G = μ := by
    rw [hμ, hG, show P₀ * (g * μ) = (P₀ * g) * μ by ring]
    exact Nat.mul_div_cancel_left _ hGpos
  -- unfold the compatibility of r' mod P₀ m
  unfold IsLCCompatible at hcomp
  rw [hgcd'] at hcomp
  obtain ⟨hGsq, hGcop, hC2, hC3⟩ := hcomp
  unfold LCClass at hcl
  rw [hgcd', show (P₀ * m) / (P₀ * g) = μ from hm'G] at hcl
  obtain ⟨hcl1, hcl2⟩ := hcl
  have hGodd : Odd G := Nat.coprime_two_right.1
    (Nat.Coprime.coprime_dvd_right (dvd_mul_right 2 _) hGcop)
  have hGlam : Nat.Coprime G (lambdaA (-1) G) :=
    Nat.Coprime.coprime_dvd_right (dvd_mul_left _ 2) hGcop
  set lam := lambdaA (-1) G with hlam
  have hlampos : 0 < lam := lam_pos G
  have hGr' : (G : ℤ) ∣ r' := by
    rw [← hgcd']; exact Int.gcd_dvd_left r' _
  have hG0 : (G : ℤ) ≠ 0 := by exact_mod_cast hGpos.ne'
  obtain ⟨ρ', hr'eq⟩ := hGr'
  have hρdiv : r' / (G : ℤ) = ρ' := by rw [hr'eq]; exact Int.mul_ediv_cancel_left _ hG0
  -- coprimality of ρ' and μ
  have hρμ : Int.gcd ρ' μ = 1 := by
    have hpos : 0 < Int.gcd r' ((P₀ * m : ℕ) : ℤ) := by rw [hgcd']; exact hGpos
    have := Int.gcd_div_gcd_div_gcd hpos
    rw [hgcd'] at this
    have e : ((P₀ * m : ℕ) : ℤ) / (G : ℤ) = (μ : ℤ) := by
      rw [← hm'G]; exact (Int.natCast_div _ _).symm
    rw [e, hρdiv] at this
    exact this
  rw [hρdiv] at hcl1
  have hcopt := coprime_cl ρ' μ lam hρμ t G hcl1 hcl2
  set q := Nat.lcm μ lam with hq
  have hqpos : 0 < q := Nat.lcm_pos hμpos hlampos
  have hacop : Int.gcd t q = 1 := Int.isCoprime_iff_gcd_eq_one.1 hcopt
  obtain ⟨P, hPsq, hPodd, hP2, hPp, hMPodd, hMPq, hMPg, hinv, hsqP⟩ :=
    h53 q hqpos t hacop ⟨t, Int.ModEq.refl _, ht12⟩ G hGpos hGodd hGsq
  set MP := lambdaA (-1) P / 2 with hMP
  have hMPpos : 0 < MP := hMPodd.pos
  have hlamP : lambdaA (-1) P = 2 * MP := (Nat.mul_div_cancel' (lam_even hPodd)).symm
  have hP0' : P ≠ 0 := hPsq.ne_zero
  have hPG : Nat.Coprime G P := Nat.coprime_of_dvd (fun k hk hkG hkP =>
    (hPp k (Nat.mem_primeFactors.2 ⟨hk, hkP, hP0'⟩)).2 hkG)
  have htu : IsUnit (t : ZMod q) := unit_of_coprime t q hcopt
  have hPeq : (P : ZMod q) = (t : ZMod q) := by
    have h1 := ZMod.mul_inv_of_unit (t : ZMod q) htu
    calc (P : ZMod q) = ((t : ZMod q) * (t : ZMod q)⁻¹) * (P : ZMod q) := by rw [h1, one_mul]
      _ = (t : ZMod q) * ((t : ZMod q)⁻¹ * (P : ZMod q)) := by ring
      _ = (t : ZMod q) := by rw [hinv, mul_one]
  have hPt : (P : ℤ) ≡ t [ZMOD q] := by
    rw [← ZMod.intCast_eq_intCast_iff]; push_cast; exact hPeq
  have hPq : Nat.Coprime P q := by
    refine (ZMod.isUnit_iff_coprime P q).1 ?_
    rw [hPeq]; exact htu
  have hμq : μ ∣ q := Nat.dvd_lcm_left _ _
  have hlamq : lam ∣ q := Nat.dvd_lcm_right _ _
  have hgG : g ∣ G := ⟨P₀, by rw [hG]; ring⟩
  have hPg : Nat.Coprime P g := Nat.Coprime.coprime_dvd_right hgG hPG.symm
  have hPμ : Nat.Coprime P μ := Nat.Coprime.coprime_dvd_right hμq hPq
  have hPm : Nat.Coprime P m := by rw [hμ]; exact Nat.Coprime.mul_right hPg hPμ
  have hP0m : Nat.Coprime (P₀ * P) m := Nat.Coprime.mul_left hcop hPm
  set M := G * P with hM
  have hModd : Odd M := hGodd.mul hPodd
  have hlamM : lambdaA (-1) M = Nat.lcm lam (2 * MP) := by
    rw [hM, lam_mul hGodd hPodd, hlamP]
  have hMgcd : Nat.gcd M m = g := by
    have : M = g * (P₀ * P) := by rw [hM, hG]; ring
    rw [this, Nat.Coprime.gcd_mul_right_cancel g hP0m]
    exact Nat.gcd_eq_left ⟨μ, hμ⟩
  have hP6 : 6 ≤ P := six_le P hP0' (by omega)
  have hM6 : 6 ≤ M := le_trans hP6 (Nat.le_mul_of_pos_left P hGpos)
  have hPlam : Nat.Coprime P lam := Nat.Coprime.coprime_dvd_right hlamq hPq
  have hMlam : Nat.Coprime M lam := Nat.Coprime.mul_left hGlam hPlam
  have hM2 : Nat.Coprime M 2 := Nat.coprime_two_right.2 hModd
  have hMMP : Nat.Coprime M MP := hMPg.symm
  have hMcop : Nat.Coprime M (2 * lambdaA (-1) M) := by
    rw [hlamM]
    refine Nat.Coprime.mul_right hM2 (Nat.Coprime.coprime_dvd_right (Nat.lcm_dvd_mul _ _) ?_)
    exact Nat.Coprime.mul_right hMlam (Nat.Coprime.mul_right hM2 hMMP)
  have hbase : LCWitnessBase r m M :=
    ⟨Nat.mul_pos hGpos (Nat.pos_of_ne_zero hP0'), by omega, by omega,
      (Nat.squarefree_mul hPG).2 ⟨hGsq, hPsq⟩, hMcop, hMgcd⟩
  -- the witness t'
  haveI : NeZero MP := ⟨hMPpos.ne'⟩
  have hMunit : IsUnit (-(M : ZMod MP)) := ((ZMod.isUnit_iff_coprime M MP).2 hMMP).neg
  obtain ⟨z, hz⟩ := hsqP
  have hzu : IsUnit z := isUnit_of_mul_isUnit_left (hz ▸ hMunit)
  have hw1 : (z⁻¹ * z⁻¹) * (-(M : ZMod MP)) = 1 := by
    rw [hz]
    calc z⁻¹ * z⁻¹ * (z * z) = (z * z⁻¹) * (z * z⁻¹) := by ring
      _ = 1 := by rw [ZMod.mul_inv_of_unit z hzu]; simp
  obtain ⟨n, hn1, hn2, hnsq⟩ := crt_sq q MP hqpos hMPpos hMPq.symm (z⁻¹ * z⁻¹) ⟨z⁻¹, rfl⟩
  have ht'q : ((n : ℤ)) ≡ 1 [ZMOD q] := by
    rw [← ZMod.intCast_eq_intCast_iff]; push_cast; exact hn1
  have hS1 : (n : ℤ) * (M : ℤ) ≡ -1 [ZMOD (lambdaA (-1) M : ℕ)] := by
    refine Int.modEq_iff_dvd.2 ?_
    have hdiv : ((lambdaA (-1) M : ℕ) : ℤ) ∣ (n : ℤ) * (M : ℤ) + 1 := by
      rw [hlamM]
      exact lcm_dvd_int (s1a n M G P q lam t hM ht'q hPt hcl2 hlamq)
        (s1b n M MP q hModd hMPodd ((lam_even hGodd).trans hlamq) ht'q _ hn2 hw1)
    have e : -1 - (n : ℤ) * (M : ℤ) = -((n : ℤ) * (M : ℤ) + 1) := by ring
    rw [e]; exact dvd_neg.2 hdiv
  have hgr : (g : ℤ) ∣ r := Int.gcd_dvd_left r m
  obtain ⟨ρ, hrρ⟩ := hgr
  have hρdef : r / (g : ℤ) = ρ := by
    rw [hrρ]; exact Int.mul_ediv_cancel_left _ (by exact_mod_cast hgpos.ne')
  have hkey : (P₀ : ℤ) * ρ' ≡ ρ [ZMOD (μ : ℤ)] := by
    refine cancel_g g μ hgpos P₀ ρ' ρ ?_
    have h1 := hr'm
    rw [hr'eq, hrρ, hμ] at h1
    push_cast at h1 ⊢
    exact h1
  have hS2 : (n : ℤ) * ((M / g : ℕ) : ℤ) ≡ r / (g : ℤ) [ZMOD ((m / g : ℕ) : ℤ)] := by
    have eM : M / g = P₀ * P := by
      apply Nat.div_eq_of_eq_mul_left hgpos; rw [hM, hG]; ring
    rw [eM, hμdef, hρdef]
    exact s2 n P₀ P μ q t ρ' ρ ht'q hPt hμq hcl1 hkey
  have hsqt : IsSquare (((n : ℤ)) : ZMod (Nat.lcm (lambdaA (-1) M) (m / g))) := by
    have hdvd : Nat.lcm (lambdaA (-1) M) (m / g) ∣ q * MP := by
      rw [hlamM, hμdef]
      refine Nat.lcm_dvd (Nat.lcm_dvd (hlamq.trans (dvd_mul_right _ _)) ?_)
        (hμq.trans (dvd_mul_right _ _))
      exact Nat.mul_dvd_mul ((lam_even hGodd).trans hlamq) dvd_rfl
    exact sqt n q MP _ hqpos hMPpos hdvd hnsq
  have hW : LCSquareWitness r m M := ⟨hbase, (n : ℤ), ⟨hS1, hS2⟩, hsqt⟩
  obtain ⟨x₀, hx₀⟩ := (lc_witness m hm r M).2 hW ε hε
  exact ⟨x₀, fun x hx => lt_of_lt_of_le (hx₀ x hx) (count_ge M x)⟩
