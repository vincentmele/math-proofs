/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `WilliamsVariants.p211r_shape`, Prove2Me theorem 164999b6-4081-538c-82db-7a602a966ce7
  https://prove2.me/theorems/164999b6-4081-538c-82db-7a602a966ce7
Submission 3bd21785-3689-413c-a1ac-9212ac164608 by vincentmele,
  submitted 2026-12-24 18:57 UTC, accepted 2026-12-24 18:59 UTC.
Statement by vincentmele, published 2026-12-24 18:49 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-24 18:59 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_WilliamsVariants_p211r_shape`;
  24 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
-- Clean-room: written from the paper's mathematics only; the author's Lean (autoresearch@c4f129171efb) was not read.
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ShuniaAssembly
import Definitions.Def_WilliamsVariants

namespace P211r

open ShuniaWilliams

/-- the support chosen in a pair: the `U`-part when the pair is selected in row `j`, else the `V`-part -/
private def sel (T : ℕ → Finset (Finset ℕ × Finset ℕ)) (j : ℕ) (uv : Finset ℕ × Finset ℕ) : Finset ℕ :=
  if uv ∈ T j then uv.1 else uv.2

private def rowSel (R T : ℕ → Finset (Finset ℕ × Finset ℕ)) (j : ℕ) : Finset ℕ :=
  (R j).biUnion (sel T j)

private def rowsU (len : ℕ) (R T : ℕ → Finset (Finset ℕ × Finset ℕ)) : Finset ℕ :=
  (Finset.range len).biUnion (rowSel R T)

private def pset (len : ℕ) (Tcorr Rfree : Finset ℕ) (R T : ℕ → Finset (Finset ℕ × Finset ℕ)) : Finset ℕ :=
  (Tcorr ∪ Rfree) ∪ rowsU len R T

private lemma disjoint_mono' {α : Type*} [DecidableEq α] {a b c d : Finset α}
    (h : Disjoint a b) (hc : c ⊆ a) (hd : d ⊆ b) : Disjoint c d := by
  rw [Finset.disjoint_left] at h ⊢
  exact fun x hx hx' => h (hc hx) (hd hx')

private lemma sel_sub (T : ℕ → Finset (Finset ℕ × Finset ℕ)) (j : ℕ) (uv : Finset ℕ × Finset ℕ) :
    sel T j uv ⊆ uv.1 ∪ uv.2 := by
  unfold sel
  split_ifs <;> intro r hr <;> simp [hr]

private lemma mem_block {C X : ℝ} (d : AssemblyData C X) {j : ℕ} {uv : Finset ℕ × Finset ℕ} {r : ℕ}
    (hj : j < d.corr.length) (huv : uv ∈ d.pairs j) (hr : r ∈ uv.1 ∪ uv.2) :
    r ∈ blockPrimes d.pairs d.corr.length := by
  unfold blockPrimes rowPrimes
  refine Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 hj, ?_⟩
  exact Finset.mem_biUnion.2 ⟨uv, huv, hr⟩

section
variable {C X : ℝ} (d : AssemblyData C X) {R T : ℕ → Finset (Finset ℕ × Finset ℕ)}
  (hR : ∀ j < d.corr.length, R j ⊆ d.pairs j)

include hR

private lemma rowSel_sub_block {j : ℕ} (hj : j < d.corr.length) :
    rowSel R T j ⊆ blockPrimes d.pairs d.corr.length := by
  intro r hr
  rw [rowSel, Finset.mem_biUnion] at hr
  rcases hr with ⟨uv, huv, hrsel⟩
  exact mem_block d hj (hR j hj huv) (sel_sub T j uv hrsel)

private lemma rowsU_sub_block : rowsU d.corr.length R T ⊆ blockPrimes d.pairs d.corr.length := by
  intro r hr
  rw [rowsU, Finset.mem_biUnion] at hr
  rcases hr with ⟨j, hj, hrj⟩
  exact rowSel_sub_block d hR (Finset.mem_range.1 hj) hrj

private lemma rowSel_prod {j : ℕ} (hj : j < d.corr.length) :
    (∏ r ∈ rowSel R T j, r) = ∏ uv ∈ R j, ∏ r ∈ sel T j uv, r := by
  rw [rowSel, Finset.prod_biUnion]
  intro uv huv uv' huv' hne
  refine disjoint_mono' ?_ (sel_sub T j uv) (sel_sub T j uv')
  refine d.pairs_disjoint j hj j hj uv (hR j hj huv) uv' (hR j hj huv') ?_
  intro hEq
  exact hne (by simpa using congrArg Prod.snd hEq)

private lemma rowSel_disjoint {j j' : ℕ} (hj : j < d.corr.length) (hj' : j' < d.corr.length)
    (hne : j ≠ j') : Disjoint (rowSel R T j) (rowSel R T j') := by
  rw [Finset.disjoint_left]
  intro r h1 h2
  rw [rowSel, Finset.mem_biUnion] at h1 h2
  rcases h1 with ⟨uv, huv, hr1⟩
  rcases h2 with ⟨uv', huv', hr2⟩
  have hdisj := d.pairs_disjoint j hj j' hj' uv (hR j hj huv) uv' (hR j' hj' huv') (by
    intro hEq
    exact hne (congrArg Prod.fst hEq))
  exact (Finset.disjoint_left.mp hdisj) (sel_sub T j uv hr1) (sel_sub T j' uv' hr2)

private lemma rowsU_prod :
    (∏ r ∈ rowsU d.corr.length R T, r) =
      ∏ j ∈ Finset.range d.corr.length, ∏ r ∈ rowSel R T j, r := by
  rw [rowsU, Finset.prod_biUnion]
  intro j hj j' hj' hne
  exact rowSel_disjoint d hR (Finset.mem_range.1 hj) (Finset.mem_range.1 hj') hne

end

section
variable {C X : ℝ} (d : AssemblyData C X) {H Rfree Tcorr : Finset ℕ}
  {R T : ℕ → Finset (Finset ℕ × Finset ℕ)}
  (hH : H ⊆ d.pool) (hRf : Rfree ⊆ H) (hR : ∀ j < d.corr.length, R j ⊆ d.pairs j)
  (hTc : Tcorr ⊆ d.corr.toFinset)

include hH hRf hR hTc

private lemma base_disjoint_rows :
    Disjoint (Tcorr ∪ Rfree) (rowsU d.corr.length R T) := by
  rw [Finset.disjoint_left]
  intro r hb hr
  have hrblock := rowsU_sub_block d hR hr
  rcases Finset.mem_union.1 hb with hc | hf
  · exact Finset.disjoint_left.mp d.disjoint_corr_block (hTc hc) hrblock
  · exact Finset.disjoint_left.mp d.disjoint_pool_block (hH (hRf hf)) hrblock

private lemma corr_disjoint_free : Disjoint Tcorr Rfree := by
  rw [Finset.disjoint_left]
  intro r hc hf
  exact Finset.disjoint_left.mp d.disjoint_pool_corr (hH (hRf hf)) (hTc hc)

private lemma wExpr_eq_prod_pset :
    ((∏ r ∈ Tcorr, r) * (∏ f ∈ Rfree, f) *
      ∏ j ∈ Finset.range d.corr.length, ∏ uv ∈ R j,
        ∏ r ∈ (if uv ∈ T j then uv.1 else uv.2), r) =
      ∏ r ∈ pset d.corr.length Tcorr Rfree R T, r := by
  unfold pset
  rw [Finset.prod_union (base_disjoint_rows d hH hRf hR hTc), Finset.prod_union
    (corr_disjoint_free d hH hRf hR hTc), rowsU_prod d hR]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [rowSel_prod d hR (Finset.mem_range.1 hj)]
  rfl

private lemma prime_of_mem_pset {r : ℕ} (hr : r ∈ pset d.corr.length Tcorr Rfree R T) : r.Prime := by
  unfold pset at hr
  rcases Finset.mem_union.1 hr with hb | hrow
  · rcases Finset.mem_union.1 hb with hc | hf
    · exact (d.corr_prime r (List.mem_toFinset.mp (hTc hc))).1
    · exact (d.pool_large r (hH (hRf hf))).1
  · exact (d.block_large r (rowsU_sub_block d hR hrow)).1

private lemma pset_sub_all {r : ℕ} (hr : r ∈ pset d.corr.length Tcorr Rfree R T) :
    r ∈ d.pool ∪ d.corr.toFinset ∪ blockPrimes d.pairs d.corr.length := by
  unfold pset at hr
  rcases Finset.mem_union.1 hr with hb | hrow
  · rcases Finset.mem_union.1 hb with hc | hf
    · simp [hTc hc]
    · have := hH (hRf hf)
      simp [this]
  · have := rowsU_sub_block d hR hrow
    simp [this]

private lemma primeFactors_wExpr :
    (∏ r ∈ pset d.corr.length Tcorr Rfree R T, r).primeFactors =
      pset d.corr.length Tcorr Rfree R T :=
  Nat.primeFactors_prod (fun r hr => prime_of_mem_pset d hH hRf hR hTc hr)

private lemma squarefree_wExpr :
    Squarefree (∏ r ∈ pset d.corr.length Tcorr Rfree R T, r) := by
  refine Finset.squarefree_prod_of_pairwise_isCoprime ?_ ?_
  · intro p hp q hq hpq
    change IsRelPrime p q
    rw [← Nat.coprime_iff_isRelPrime]
    exact (Nat.coprime_primes (prime_of_mem_pset d hH hRf hR hTc hp)
      (prime_of_mem_pset d hH hRf hR hTc hq)).mpr hpq
  · intro p hp
    exact Irreducible.squarefree (show Irreducible p from prime_of_mem_pset d hH hRf hR hTc hp)

private lemma pset_inter_pool : pset d.corr.length Tcorr Rfree R T ∩ d.pool = Rfree := by
  ext p
  constructor
  · intro hp
    rw [Finset.mem_inter] at hp
    obtain ⟨hpS, hpool⟩ := hp
    unfold pset at hpS
    rcases Finset.mem_union.1 hpS with hb | hrow
    · rcases Finset.mem_union.1 hb with hc | hf
      · exact (Finset.disjoint_left.mp d.disjoint_pool_corr hpool (hTc hc)).elim
      · exact hf
    · exact (Finset.disjoint_left.mp d.disjoint_pool_block hpool
        (rowsU_sub_block d hR hrow)).elim
  · intro hf
    rw [Finset.mem_inter]
    exact ⟨by unfold pset; simp [hf], hH (hRf hf)⟩

private lemma log_wExpr (hCpos : 0 < C) (hHcard : (H.card : ℝ) ≤ X ^ 3) :
    Real.log (∏ r ∈ pset d.corr.length Tcorr Rfree R T, r : ℕ) ≤ 2 * C * X ^ 3 * Real.log X := by
  have hX1 : (1 : ℝ) ≤ X := by linarith [d.two_le_X]
  have hlogX0 : 0 ≤ Real.log X := Real.log_nonneg hX1
  let U : Finset ℕ := (d.corr.toFinset ∪ blockPrimes d.pairs d.corr.length) ∪ H
  have hU_one : ∀ r ∈ U, (1 : ℝ) ≤ (r : ℝ) := by
    intro r hr
    simp only [U, Finset.mem_union] at hr
    rcases hr with (hcorr | hblock) | hHr
    · have h2 := (d.corr_prime r (List.mem_toFinset.mp hcorr)).1.two_le
      exact_mod_cast (show 1 ≤ r by omega)
    · have h2 := (d.block_large r hblock).1.two_le
      exact_mod_cast (show 1 ≤ r by omega)
    · have h2 := (d.pool_large r (hH hHr)).1.two_le
      exact_mod_cast (show 1 ≤ r by omega)
  have hsub : pset d.corr.length Tcorr Rfree R T ⊆ U := by
    intro r hr
    unfold pset at hr
    rcases Finset.mem_union.1 hr with hb | hrow
    · rcases Finset.mem_union.1 hb with hc | hf
      · have := hTc hc
        simp [U, this]
      · have := hRf hf
        simp [U, this]
    · have := rowsU_sub_block d hR hrow
      simp [U, this]
  have hcastprod : ((∏ r ∈ pset d.corr.length Tcorr Rfree R T, r : ℕ) : ℝ) =
      ∏ r ∈ pset d.corr.length Tcorr Rfree R T, (r : ℝ) := by
    rw [Nat.cast_prod]
  have hlog_eq : Real.log ((∏ r ∈ pset d.corr.length Tcorr Rfree R T, r : ℕ) : ℝ) =
      ∑ r ∈ pset d.corr.length Tcorr Rfree R T, Real.log (r : ℝ) := by
    rw [hcastprod, Real.log_prod]
    intro r hr
    exact_mod_cast (prime_of_mem_pset d hH hRf hR hTc hr).ne_zero
  have hsum_le : ∑ r ∈ pset d.corr.length Tcorr Rfree R T, Real.log (r : ℝ) ≤
      ∑ r ∈ U, Real.log (r : ℝ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro r hr _
    exact Real.log_nonneg (hU_one r hr)
  have hd2 : Disjoint d.corr.toFinset (blockPrimes d.pairs d.corr.length) :=
    d.disjoint_corr_block
  have hd3 : Disjoint (d.corr.toFinset ∪ blockPrimes d.pairs d.corr.length) H := by
    rw [Finset.disjoint_left]
    intro x hx hHx
    have hpool : x ∈ d.pool := hH hHx
    rcases Finset.mem_union.1 hx with hc | hb
    · exact (Finset.disjoint_left.mp d.disjoint_pool_corr hpool hc).elim
    · exact (Finset.disjoint_left.mp d.disjoint_pool_block hpool hb).elim
  have hsumU : ∑ r ∈ U, Real.log (r : ℝ) =
      (∑ r ∈ d.corr.toFinset, Real.log (r : ℝ)) +
        (∑ r ∈ blockPrimes d.pairs d.corr.length, Real.log (r : ℝ)) +
        (∑ r ∈ H, Real.log (r : ℝ)) := by
    dsimp [U]
    rw [Finset.sum_union hd3, Finset.sum_union hd2]
  have hcorr_sum : ∑ r ∈ d.corr.toFinset, Real.log (r : ℝ) =
      (d.corr.map (fun p : ℕ => Real.log (p : ℝ))).sum :=
    List.sum_toFinset (fun p : ℕ => Real.log (p : ℝ)) d.corr_nodup
  have hlogp0 : 0 ≤ Real.log (d.p₀ : ℝ) :=
    Real.log_nonneg (by exact_mod_cast d.p₀_prime.one_lt.le)
  have hrest := d.log_rest
  rw [← hcorr_sum] at hrest
  have hH_bound : ∑ r ∈ H, Real.log (r : ℝ) ≤ C * X ^ 3 * Real.log X := by
    have hle1 : ∑ r ∈ H, Real.log (r : ℝ) ≤ ∑ r ∈ H, C * Real.log X := by
      apply Finset.sum_le_sum
      intro f hf
      exact d.log_pool f (hH hf)
    have hconst : ∑ r ∈ H, C * Real.log X = (H.card : ℝ) * (C * Real.log X) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    have hCX : 0 ≤ C * Real.log X := mul_nonneg (le_of_lt hCpos) hlogX0
    calc
      ∑ r ∈ H, Real.log (r : ℝ) ≤ (H.card : ℝ) * (C * Real.log X) := by
        simpa [hconst] using hle1
      _ ≤ X ^ 3 * (C * Real.log X) := mul_le_mul_of_nonneg_right hHcard hCX
      _ = C * X ^ 3 * Real.log X := by ring
  calc
    Real.log ((∏ r ∈ pset d.corr.length Tcorr Rfree R T, r : ℕ) : ℝ) =
        ∑ r ∈ pset d.corr.length Tcorr Rfree R T, Real.log (r : ℝ) := hlog_eq
    _ ≤ ∑ r ∈ U, Real.log (r : ℝ) := hsum_le
    _ = (∑ r ∈ d.corr.toFinset, Real.log (r : ℝ)) +
        (∑ r ∈ blockPrimes d.pairs d.corr.length, Real.log (r : ℝ)) +
        (∑ r ∈ H, Real.log (r : ℝ)) := hsumU
    _ ≤ C * X ^ 3 * Real.log X + C * X ^ 3 * Real.log X := by
      linarith [hrest, hH_bound, hlogp0]
    _ = 2 * C * X ^ 3 * Real.log X := by ring

end

private lemma dvd_of_zmod_one {w m : ℕ} (hw1 : 1 ≤ w) (h : (w : ZMod m) = 1) : m ∣ w - 1 := by
  have h' : (w : ZMod m) = ((1 : ℕ) : ZMod m) := by simpa using h
  have hmod : w ≡ 1 [MOD m] := (ZMod.natCast_eq_natCast_iff w 1 m).mp h'
  exact (Nat.modEq_iff_dvd' hw1).mp hmod.symm

private lemma sq_sub_one_of_large {C X : ℝ} (d : AssemblyData C X) {f w : ℕ}
    (hf : IsLargePrime d.p₀ f) (hw1 : 1 ≤ w) (hM : (w : ZMod (d.p₀ ^ 2 - 1)) = 1) :
    f ^ 2 - 1 ∣ w - 1 :=
  hf.2.2.1.trans (dvd_of_zmod_one hw1 hM)

private lemma sq_sub_one_of_corr {C X : ℝ} (d : AssemblyData C X) {p w : ℕ} (hp : p ∈ d.corr)
    (hw1 : 1 ≤ w) (hM : (w : ZMod (d.p₀ ^ 2 - 1)) = 1) (hq : (w : ZMod (d.q p)) = 1) :
    p ^ 2 - 1 ∣ w - 1 := by
  obtain ⟨hpr, -, -, hqd, hcop, hdM, -⟩ := d.corr_prime p hp
  have hd : (p ^ 2 - 1) / d.q p ∣ w - 1 := hdM.trans (dvd_of_zmod_one hw1 hM)
  have hqw : d.q p ∣ w - 1 := dvd_of_zmod_one hw1 hq
  have hp1 : p + 1 ∣ p ^ 2 - 1 := by
    have h2 := hpr.two_le
    refine ⟨p - 1, ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, p = k + 2 := ⟨p - 2, by omega⟩
    have : k + 2 - 1 = k + 1 := by omega
    rw [this]
    have h3 : (k + 2) ^ 2 - 1 = (k + 2 + 1) * (k + 1) := by
      have : (k + 2) ^ 2 = (k + 2 + 1) * (k + 1) + 1 := by ring
      omega
    exact h3
  have hqp : d.q p ∣ p ^ 2 - 1 := hqd.trans hp1
  have hprod : d.q p * ((p ^ 2 - 1) / d.q p) = p ^ 2 - 1 := Nat.mul_div_cancel' hqp
  rw [← hprod]
  exact hcop.mul_dvd_of_dvd_of_dvd hqw hd

end P211r

open ShuniaWilliams in
theorem _root_.P2MRelease.sol_WilliamsVariants_p211r_shape {C X : ℝ} (hC : 0 < C) (d : AssemblyData C X) (H Rfree Tcorr : Finset ℕ)
    (R T : ℕ → Finset (Finset ℕ × Finset ℕ))
    (hH : H ⊆ d.pool) (hHcard : (H.card : ℝ) ≤ X ^ 3) (hRf : Rfree ⊆ H)
    (hR : ∀ j < d.corr.length, R j ⊆ d.pairs j) (hTc : Tcorr ⊆ d.corr.toFinset)
    (h2 : 2 ≤ Rfree.card) (w : ℕ)
    (hw : w = (∏ r ∈ Tcorr, r) * (∏ f ∈ Rfree, f) *
      ∏ j ∈ Finset.range d.corr.length, ∏ uv ∈ R j,
        ∏ r ∈ (if uv ∈ T j then uv.1 else uv.2), r)
    (hM : (w : ZMod (d.p₀ ^ 2 - 1)) = 1)
    (hq : ∀ (j : ℕ) (hj : j < d.corr.length), (w : ZMod (d.q (d.corr.get ⟨j, hj⟩))) = 1) :
    WilliamsVariants.IsRigidOrderTwo w ∧ (∀ p ∈ w.primeFactors, p % 24 = 11) ∧
      Real.log w ≤ 2 * C * X ^ 3 * Real.log X ∧ w.primeFactors ∩ d.pool = Rfree := by
  classical
  have hwP : w = ∏ r ∈ P211r.pset d.corr.length Tcorr Rfree R T, r := by
    rw [hw]; exact P211r.wExpr_eq_prod_pset d hH hRf hR hTc
  have hpf : w.primeFactors = P211r.pset d.corr.length Tcorr Rfree R T := by
    rw [hwP]; exact P211r.primeFactors_wExpr d hH hRf hR hTc
  have hsq : Squarefree w := by rw [hwP]; exact P211r.squarefree_wExpr d hH hRf hR hTc
  have hwpos : 0 < w := by
    rw [hwP]
    exact Finset.prod_pos (fun r hr => (P211r.prime_of_mem_pset d hH hRf hR hTc hr).pos)
  obtain ⟨f0, hf0, f1, hf1, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < Rfree.card)
  have hmemS : ∀ f ∈ Rfree, f ∈ P211r.pset d.corr.length Tcorr Rfree R T := by
    intro f hf
    unfold P211r.pset
    simp [hf]
  have hdvd : ∀ f ∈ Rfree, f ∣ w := by
    intro f hf
    rw [hwP]
    exact Finset.dvd_prod_of_mem (fun r : ℕ => r) (hmemS f hf)
  have hprime : ∀ f ∈ Rfree, f.Prime := fun f hf =>
    P211r.prime_of_mem_pset d hH hRf hR hTc (hmemS f hf)
  have hw1 : 1 < w := by
    have := Nat.le_of_dvd hwpos (hdvd f0 hf0)
    have := (hprime f0 hf0).two_le
    omega
  have hncomp : ¬ w.Prime := by
    intro hnp
    have e0 : w = f0 := (hnp.dvd_iff_eq (hprime f0 hf0).ne_one).mp (hdvd f0 hf0)
    have e1 : w = f1 := (hnp.dvd_iff_eq (hprime f1 hf1).ne_one).mp (hdvd f1 hf1)
    exact hne (e0.symm.trans e1)
  have hrig : ∀ p ∈ w.primeFactors, p ^ 2 - 1 ∣ w - 1 := by
    intro p hp
    rw [hpf] at hp
    unfold P211r.pset at hp
    rcases Finset.mem_union.1 hp with hb | hrow
    · rcases Finset.mem_union.1 hb with hc | hf
      · have hpc : p ∈ d.corr := List.mem_toFinset.mp (hTc hc)
        obtain ⟨j, hj, hpget⟩ := List.mem_iff_getElem.mp hpc
        have hp_eq : d.corr.get ⟨j, hj⟩ = p := by simpa using hpget
        have hqj := hq j hj
        rw [hp_eq] at hqj
        exact P211r.sq_sub_one_of_corr d hpc (by omega) hM hqj
      · exact P211r.sq_sub_one_of_large d (d.pool_large p (hH (hRf hf))) (by omega) hM
    · exact P211r.sq_sub_one_of_large d
        (d.block_large p (P211r.rowsU_sub_block d hR hrow)) (by omega) hM
  have hmod : ∀ p ∈ w.primeFactors, p % 24 = 11 := by
    intro p hp
    rw [hpf] at hp
    unfold P211r.pset at hp
    rcases Finset.mem_union.1 hp with hb | hrow
    · rcases Finset.mem_union.1 hb with hc | hf
      · exact (d.corr_prime p (List.mem_toFinset.mp (hTc hc))).2.1
      · exact (d.pool_large p (hH (hRf hf))).2.1
    · exact (d.block_large p (P211r.rowsU_sub_block d hR hrow)).2.1
  refine ⟨⟨hsq, hw1, hncomp, hrig⟩, hmod, ?_, ?_⟩
  · rw [hwP]
    exact P211r.log_wExpr d hH hRf hR hTc hC hHcard
  · rw [hpf]
    exact P211r.pset_inter_pool d hH hRf hR hTc
