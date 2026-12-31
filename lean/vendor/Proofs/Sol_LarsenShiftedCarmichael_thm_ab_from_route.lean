/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.thm_ab_from_route`, Prove2Me theorem bf06e643-1b3d-5c2d-b26c-78b1c8e66d80
  https://prove2.me/theorems/bf06e643-1b3d-5c2d-b26c-78b1c8e66d80
Submission 1e325abf-2dea-4f79-8b76-5652a2f3cc6a by vincentmele,
  submitted 2026-12-31 02:51 UTC, accepted 2026-12-31 03:10 UTC.
Statement by vincentmele, published 2026-12-31 02:21 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-31 03:10 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_thm_ab_from_route`;
  16 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelAB
import Theorems.Thm_LarsenShiftedCarmichael_ab_witness
import Theorems.Thm_LarsenShiftedCarmichael_ab_reduction

namespace P262G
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

private lemma lam_even {a : ℤ} (ha : a = 1 ∨ a = -1) {n : ℕ} (hn : Odd n) : 2 ∣ lambdaA a n := by
  by_cases h1 : n = 1
  · subst h1; simp [lambdaA]
  · obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd h1
    have hpf : p ∈ n.primeFactors := Nat.mem_primeFactors.2 ⟨hp, hpn, by rintro rfl; simp at hn⟩
    have hp2 : p ≠ 2 := by
      rintro rfl
      have : Even n := even_iff_two_dvd.2 hpn
      exact (Nat.not_even_iff_odd.2 hn) this
    have h2 : 2 ∣ ((p : ℤ) - a).natAbs := by
      obtain ⟨j, hj⟩ := hp.odd_of_ne_two hp2
      omega
    exact h2.trans (((lam_dvd_iff a n _).1 dvd_rfl).2 p hpf)

private lemma lam_mul {a : ℤ} (ha : a = 1 ∨ a = -1) {x y : ℕ} (hx : Odd x) (hy : Odd y) :
    lambdaA a (x * y) = Nat.lcm (lambdaA a x) (lambdaA a y) := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  have hy0 : y ≠ 0 := by rintro rfl; simp at hy
  have hxy : Odd (x * y) := hx.mul hy
  apply Nat.dvd_antisymm
  · refine (lam_dvd_iff _ _ _).2 ⟨fun h => ?_, fun p hp => ?_⟩
    · have : x = 1 := Nat.eq_one_of_mul_eq_one_right h
      subst this
      exact (lam_even ha hx).trans (Nat.dvd_lcm_left _ _)
    · rw [Nat.primeFactors_mul hx0 hy0, Finset.mem_union] at hp
      rcases hp with hp | hp
      · exact (((lam_dvd_iff a x _).1 dvd_rfl).2 p hp).trans (Nat.dvd_lcm_left _ _)
      · exact (((lam_dvd_iff a y _).1 dvd_rfl).2 p hp).trans (Nat.dvd_lcm_right _ _)
  · apply Nat.lcm_dvd
    · refine (lam_dvd_iff _ _ _).2 ⟨fun _ => lam_even ha hxy, fun p hp => ?_⟩
      exact ((lam_dvd_iff a _ _).1 dvd_rfl).2 p (by
        rw [Nat.primeFactors_mul hx0 hy0]; exact Finset.mem_union_left _ hp)
    · refine (lam_dvd_iff _ _ _).2 ⟨fun _ => lam_even ha hxy, fun p hp => ?_⟩
      exact ((lam_dvd_iff a _ _).1 dvd_rfl).2 p (by
        rw [Nat.primeFactors_mul hx0 hy0]; exact Finset.mem_union_right _ hp)

private lemma lam_pos {a : ℤ} (ha : a = 1 ∨ a = -1) (M : ℕ) : 0 < lambdaA a M := by
  unfold lambdaA
  split_ifs with h
  · norm_num
  · apply Nat.pos_of_ne_zero
    intro h0
    rw [Finset.lcm_eq_zero_iff] at h0
    obtain ⟨p, hp, hp0⟩ := h0
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    omega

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

private lemma lcm_dvd_int {a b : ℕ} {x : ℤ} (ha : (a : ℤ) ∣ x) (hb : (b : ℤ) ∣ x) :
    ((Nat.lcm a b : ℕ) : ℤ) ∣ x :=
  Int.natCast_dvd.2 (Nat.lcm_dvd (Int.natCast_dvd.1 ha) (Int.natCast_dvd.1 hb))

private lemma coprime_cl (b : ℤ) (ρ : ℤ) (N L : ℕ) (hρN : Int.gcd ρ N = 1) (hbL : Int.gcd b L = 1)
    (t G : ℤ) (ht1 : t ≡ ρ [ZMOD N]) (ht2 : t * G ≡ b [ZMOD L]) :
    IsCoprime t ((Nat.lcm N L : ℕ) : ℤ) := by
  have h1 : IsCoprime t (N : ℤ) := by
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.1 ht1
    obtain ⟨u, v, huv⟩ := Int.isCoprime_iff_gcd_eq_one.2 hρN
    exact ⟨u, v + u * k, by linear_combination huv - u * hk⟩
  have h2 : IsCoprime t (L : ℤ) := by
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.1 ht2
    obtain ⟨u, v, huv⟩ := Int.isCoprime_iff_gcd_eq_one.2 hbL
    exact ⟨u * G, u * k + v, by linear_combination huv - u * hk⟩
  exact IsCoprime.of_isCoprime_of_dvd_right (h1.mul_right h2)
    (by exact_mod_cast Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))

private lemma unit_of_coprime (t : ℤ) (q : ℕ) (h : IsCoprime t (q : ℤ)) : IsUnit (t : ZMod q) := by
  obtain ⟨u, v, huv⟩ := h
  refine isUnit_iff_exists_inv.2 ⟨(u : ZMod q), ?_⟩
  have := congrArg (fun z : ℤ => (z : ZMod q)) huv
  simp at this
  simpa [mul_comm] using this

private lemma s1a (b : ℤ) (n M G P q lam : ℕ) (t : ℤ) (hM : M = G * P) (hn : (n : ℤ) ≡ 1 [ZMOD q])
    (hPt : (P : ℤ) ≡ t [ZMOD q]) (hcl2 : t * (G : ℤ) ≡ b [ZMOD (lam : ℕ)]) (hlamq : lam ∣ q) :
    (lam : ℤ) ∣ (n : ℤ) * (M : ℤ) - b := by
  have h1 : (n : ℤ) * (M : ℤ) ≡ t * (G : ℤ) [ZMOD q] := by
    have : (M : ℤ) = (G : ℤ) * (P : ℤ) := by rw [hM]; push_cast; ring
    rw [this]
    calc (n : ℤ) * ((G : ℤ) * P) ≡ 1 * ((G : ℤ) * t) [ZMOD q] :=
          hn.mul ((Int.ModEq.refl _).mul hPt)
      _ = t * G := by ring
  have h3 := (Int.ModEq.of_dvd (by exact_mod_cast hlamq) h1).trans hcl2
  exact Int.modEq_iff_dvd.1 h3.symm

private lemma s1b (b : ℤ) (hb : Odd b) (n M MP q : ℕ) (hMo : Odd M) (hMPo : Odd MP) (h2q : 2 ∣ q)
    (hn : (n : ℤ) ≡ 1 [ZMOD q])
    (w : ZMod MP) (hn2 : (n : ZMod MP) = w) (hw : w * (M : ZMod MP) = (b : ZMod MP)) :
    ((2 * MP : ℕ) : ℤ) ∣ (n : ℤ) * (M : ℤ) - b := by
  haveI : NeZero MP := ⟨hMPo.pos.ne'⟩
  have hodd2 : Odd (n : ℤ) := by
    have h2q' : (2 : ℤ) ∣ (q : ℤ) := by exact_mod_cast h2q
    have := Int.ModEq.of_dvd h2q' hn
    refine Int.odd_iff.2 ?_
    unfold Int.ModEq at this; omega
  have hev : (2 : ℤ) ∣ (n : ℤ) * (M : ℤ) - b := by
    have h5 : Odd ((n : ℤ) * (M : ℤ)) := hodd2.mul (by exact_mod_cast hMo)
    exact even_iff_two_dvd.1 (h5.sub_odd hb)
  have hMPd : (MP : ℤ) ∣ (n : ℤ) * (M : ℤ) - b := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hn2, hw]; ring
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

end P262G

private lemma gcd_nat (b : ℤ) (n : ℕ) : Int.gcd b n = Nat.gcd b.natAbs n := by
  simp [Int.gcd]

open LarsenShiftedCarmichael P262G in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_thm_ab_from_route (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : Odd b) (hmult : ABSquareMultiplierProperty a b)
    (m : ℕ) (hm : 0 < m) (r : ℤ) (hr : IsABCompatible a b r m) (ε : ℝ) (hε : 0 < ε) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → x ^ ((1 : ℝ) / 108 - ε) < (abCountAP a b r m x : ℝ) := by
  obtain ⟨P₀, r', hP0, hP0sq, hcop0, hcard, hr'm, hr'0, hcomp, hgcd, t, hcl, ht12⟩ :=
    ab_reduction a b ha hb m hm r hr
  have hcop : Nat.Coprime P₀ m := Nat.Coprime.coprime_dvd_right (dvd_mul_right m _) hcop0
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
  unfold IsABCompatible at hcomp
  rw [hgcd'] at hcomp
  obtain ⟨hGodd, hGsq, hbG, hGlam, hbl, hC2, hC3a, hC3b⟩ := hcomp
  unfold ABClass at hcl
  rw [hgcd', show (P₀ * m) / (P₀ * g) = μ from hm'G] at hcl
  obtain ⟨hcl1, hcl2⟩ := hcl
  set lam := lambdaA a G with hlam
  have hlampos : 0 < lam := lam_pos ha G
  have hGr' : (G : ℤ) ∣ r' := by
    rw [← hgcd']; exact Int.gcd_dvd_left r' _
  have hG0 : (G : ℤ) ≠ 0 := by exact_mod_cast hGpos.ne'
  obtain ⟨ρ', hr'eq⟩ := hGr'
  have hρdiv : r' / (G : ℤ) = ρ' := by rw [hr'eq]; exact Int.mul_ediv_cancel_left _ hG0
  have hρμ : Int.gcd ρ' μ = 1 := by
    have hpos : 0 < Int.gcd r' ((P₀ * m : ℕ) : ℤ) := by rw [hgcd']; exact hGpos
    have := Int.gcd_div_gcd_div_gcd hpos
    rw [hgcd'] at this
    have e : ((P₀ * m : ℕ) : ℤ) / (G : ℤ) = (μ : ℤ) := by
      rw [← hm'G]; exact (Int.natCast_div _ _).symm
    rw [e, hρdiv] at this
    exact this
  rw [hρdiv] at hcl1
  have hcopt := coprime_cl b ρ' μ lam hρμ hbl t G hcl1 hcl2
  set q := Nat.lcm μ lam with hq
  have hqpos : 0 < q := Nat.lcm_pos hμpos hlampos
  have hacop : Int.gcd t q = 1 := Int.isCoprime_iff_gcd_eq_one.1 hcopt
  obtain ⟨P, hPsq, hPodd, hP2, hPp, hMPodd, hMPq, hMPg, hbMP, hinv, hsqP⟩ :=
    hmult q hqpos t hacop ⟨t, Int.ModEq.refl _, ht12⟩ G hGpos hGodd hGsq hbG
  set MP := lambdaA a P / 2 with hMP
  have hMPpos : 0 < MP := hMPodd.pos
  have hlamP : lambdaA a P = 2 * MP := (Nat.mul_div_cancel' (lam_even ha hPodd)).symm
  have hP0' : P ≠ 0 := hPsq.ne_zero
  have hPG : Nat.Coprime G P := Nat.coprime_of_dvd (fun k hk hkG hkP =>
    (hPp k (Nat.mem_primeFactors.2 ⟨hk, hkP, hP0'⟩)).2.1 hkG)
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
  have hlamM : lambdaA a M = Nat.lcm lam (2 * MP) := by
    rw [hM, lam_mul ha hGodd hPodd, hlamP]
  have hMgcd : Nat.gcd M m = g := by
    have : M = g * (P₀ * P) := by rw [hM, hG]; ring
    rw [this, Nat.Coprime.gcd_mul_right_cancel g hP0m]
    exact Nat.gcd_eq_left ⟨μ, hμ⟩
  have hPlam : Nat.Coprime P lam := Nat.Coprime.coprime_dvd_right hlamq hPq
  have hMlam : Nat.Coprime M lam := Nat.Coprime.mul_left hGlam hPlam
  have hM2 : Nat.Coprime M 2 := Nat.coprime_two_right.2 hModd
  have hMMP : Nat.Coprime M MP := hMPg.symm
  have hMcop : Nat.Coprime M (lambdaA a M) := by
    rw [hlamM]
    exact Nat.Coprime.coprime_dvd_right (Nat.lcm_dvd_mul _ _)
      (Nat.Coprime.mul_right hMlam (Nat.Coprime.mul_right hM2 hMMP))
  have hb2 : Nat.Coprime b.natAbs 2 :=
    Nat.coprime_two_right.2 (Int.natAbs_odd.2 hb)
  have hbG' : Nat.Coprime b.natAbs G := by have h := hbG; rw [gcd_nat] at h; exact h
  have hbl' : Nat.Coprime b.natAbs lam := by have h := hbl; rw [gcd_nat] at h; exact h
  have hbMP' : Nat.Coprime b.natAbs MP := by
    have h := hbMP
    have e : ((lambdaA a P : ℕ) : ℤ) / 2 = ((lambdaA a P / 2 : ℕ) : ℤ) := by norm_cast
    rw [e, gcd_nat] at h
    exact h
  have hbP' : Nat.Coprime b.natAbs P := by
    refine Nat.Coprime.symm (Nat.coprime_of_dvd (fun k hk hkP hkb => ?_))
    exact (hPp k (Nat.mem_primeFactors.2 ⟨hk, hkP, hP0'⟩)).2.2 (Int.natCast_dvd.2 hkb)
  have hbM : Int.gcd b (M : ℤ) = 1 := by
    rw [gcd_nat]; exact Nat.Coprime.mul_right hbG' hbP'
  have hblM : Int.gcd b (lambdaA a M : ℤ) = 1 := by
    rw [gcd_nat, hlamM]
    exact Nat.Coprime.coprime_dvd_right (Nat.lcm_dvd_mul _ _)
      (Nat.Coprime.mul_right hbl' (Nat.Coprime.mul_right hb2 hbMP'))
  have hMsq : Squarefree M := (Nat.squarefree_mul hPG).2 ⟨hGsq, hPsq⟩
  have hnE : ¬ InE (b * (M : ℤ)) :=
    notInE b G P hPsq (Finset.exists_mem_ne (show 1 < P.primeFactors.card by omega) 3) (fun p hp => ⟨(hPp p hp).2.2, (hPp p hp).2.1⟩)
  have hbase : ABWitnessBase a b r m M :=
    ⟨Nat.mul_pos hGpos (Nat.pos_of_ne_zero hP0'), hModd, hMsq, hbM, hMcop, hblM, hnE, hMgcd⟩
  -- the witness t'
  haveI : NeZero MP := ⟨hMPpos.ne'⟩
  have hMunit : IsUnit (M : ZMod MP) := (ZMod.isUnit_iff_coprime M MP).2 hMMP
  have hbunit : IsUnit (b : ZMod MP) :=
    unit_of_coprime b MP (Int.isCoprime_iff_gcd_eq_one.2 (by rw [gcd_nat]; exact hbMP'))
  obtain ⟨z, hz⟩ := hsqP
  have hz' : (b : ZMod MP) * (M : ZMod MP) = z * z := by
    have := hz
    push_cast at this
    exact this
  have hzu : IsUnit z := isUnit_of_mul_isUnit_left (hz' ▸ hbunit.mul hMunit)
  have e1 : (M : ZMod MP) * (M : ZMod MP)⁻¹ = 1 := ZMod.mul_inv_of_unit _ hMunit
  have hw1 : ((z * (M : ZMod MP)⁻¹) * (z * (M : ZMod MP)⁻¹)) * (M : ZMod MP) = (b : ZMod MP) := by
    linear_combination (-((M : ZMod MP)⁻¹ * (M : ZMod MP)⁻¹ * (M : ZMod MP))) * hz' +
      ((b : ZMod MP) * ((M : ZMod MP) * (M : ZMod MP)⁻¹ + 1)) * e1
  obtain ⟨n, hn1, hn2, hnsq⟩ :=
    crt_sq q MP hqpos hMPpos hMPq.symm ((z * (M : ZMod MP)⁻¹) * (z * (M : ZMod MP)⁻¹))
      ⟨z * (M : ZMod MP)⁻¹, rfl⟩
  have ht'q : ((n : ℤ)) ≡ 1 [ZMOD q] := by
    rw [← ZMod.intCast_eq_intCast_iff]; push_cast; exact hn1
  have hS1 : (n : ℤ) * (M : ℤ) ≡ b [ZMOD (lambdaA a M : ℕ)] := by
    have hdiv : ((lambdaA a M : ℕ) : ℤ) ∣ (n : ℤ) * (M : ℤ) - b := by
      rw [hlamM]
      exact lcm_dvd_int (s1a b n M G P q lam t hM ht'q hPt hcl2 hlamq)
        (s1b b hb n M MP q hModd hMPodd ((lam_even ha hGodd).trans hlamq) ht'q _ hn2 hw1)
    exact (Int.modEq_iff_dvd.2 hdiv).symm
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
  have hsqt : IsSquare (((n : ℤ)) : ZMod (Nat.lcm (lambdaA a M) (m / g))) := by
    have hdvd : Nat.lcm (lambdaA a M) (m / g) ∣ q * MP := by
      rw [hlamM, hμdef]
      refine Nat.lcm_dvd (Nat.lcm_dvd (hlamq.trans (dvd_mul_right _ _)) ?_)
        (hμq.trans (dvd_mul_right _ _))
      exact Nat.mul_dvd_mul ((lam_even ha hGodd).trans hlamq) dvd_rfl
    exact sqt n q MP _ hqpos hMPpos hdvd hnsq
  have hW : ABSquareWitness a b r m M := ⟨hbase, (n : ℤ), ⟨hS1, hS2⟩, hsqt⟩
  obtain ⟨x₀, hx₀⟩ := (ab_witness a b ha hb m hm r M).2 hW ε hε
  exact ⟨x₀, fun x hx => lt_of_lt_of_le (hx₀ x hx) (count_ge M x)⟩
