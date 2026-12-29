/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `WilliamsVariants.p211r_rows`, Prove2Me theorem 8af8179f-e6fe-5f26-826d-b601cba46881
  https://prove2.me/theorems/8af8179f-e6fe-5f26-826d-b601cba46881
Submission 49198f16-c7be-4abe-9d63-e5197cb7d0ff by vincentmele,
  submitted 2026-12-24 18:54 UTC, accepted 2026-12-24 18:56 UTC.
Statement by vincentmele, published 2026-12-24 18:49 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-24 18:56 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_WilliamsVariants_p211r_rows`;
  11 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
-- Clean-room: written from the paper's mathematics only; the author's Lean (autoresearch@c4f129171efb) was not read.
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ShuniaAssembly
import Definitions.Def_WilliamsVariants

namespace P211r

open ShuniaWilliams

/-- the integer after rows `0, …, k - 1` have been treated: in row `j < k` the selected pairs
(`uv ∈ T j`) contribute their `U`-part, all others their `V`-part. -/
private def wK (len : ℕ) (Tcorr Rfree : Finset ℕ) (R : ℕ → Finset (Finset ℕ × Finset ℕ)) (k : ℕ)
    (T : ℕ → Finset (Finset ℕ × Finset ℕ)) : ℕ :=
  (∏ r ∈ Tcorr, r) * (∏ f ∈ Rfree, f) *
    ∏ j ∈ Finset.range len, ∏ uv ∈ R j,
      ∏ r ∈ (if j < k ∧ uv ∈ T j then uv.1 else uv.2), r

private lemma wK_zero (len : ℕ) (Tcorr Rfree : Finset ℕ) (R : ℕ → Finset (Finset ℕ × Finset ℕ))
    (T : ℕ → Finset (Finset ℕ × Finset ℕ)) :
    wK len Tcorr Rfree R 0 T =
      (∏ r ∈ Tcorr, r) * (∏ f ∈ Rfree, f) *
        ∏ j ∈ Finset.range len, ∏ uv ∈ R j, ∏ r ∈ uv.2, r := by
  simp [wK]

private lemma wK_final (len : ℕ) (Tcorr Rfree : Finset ℕ) (R : ℕ → Finset (Finset ℕ × Finset ℕ))
    (T : ℕ → Finset (Finset ℕ × Finset ℕ)) :
    wK len Tcorr Rfree R len T =
      (∏ r ∈ Tcorr, r) * (∏ f ∈ Rfree, f) *
        ∏ j ∈ Finset.range len, ∏ uv ∈ R j, ∏ r ∈ (if uv ∈ T j then uv.1 else uv.2), r := by
  unfold wK
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  have hj' : j < len := Finset.mem_range.1 hj
  apply Finset.prod_congr rfl
  intro uv _
  simp [hj']

private lemma wK_update (len : ℕ) (Tcorr Rfree : Finset ℕ) (R : ℕ → Finset (Finset ℕ × Finset ℕ))
    (T : ℕ → Finset (Finset ℕ × Finset ℕ)) {k : ℕ} (hk : k < len)
    {S : Finset (Finset ℕ × Finset ℕ)} (hS : S ⊆ R k) :
    ∃ Rest : ℕ, wK len Tcorr Rfree R k T = Rest * ∏ uv ∈ S, ∏ r ∈ uv.2, r ∧
      wK len Tcorr Rfree R (k + 1) (Function.update T k S) = Rest * ∏ uv ∈ S, ∏ r ∈ uv.1, r := by
  classical
  have hkr : k ∈ Finset.range len := Finset.mem_range.2 hk
  have hEnew : (∏ j ∈ (Finset.range len).erase k, ∏ uv ∈ R j,
      ∏ r ∈ (if j < k + 1 ∧ uv ∈ Function.update T k S j then uv.1 else uv.2), r) =
      ∏ j ∈ (Finset.range len).erase k, ∏ uv ∈ R j,
        ∏ r ∈ (if j < k ∧ uv ∈ T j then uv.1 else uv.2), r := by
    apply Finset.prod_congr rfl
    intro j hj
    have hjk : j ≠ k := (Finset.mem_erase.1 hj).1
    have hupd : Function.update T k S j = T j := (Function.update_of_ne hjk) S T
    apply Finset.prod_congr rfl
    intro uv _
    rw [hupd]
    by_cases hjlt : j < k
    · have h1 : j < k + 1 := by omega
      simp [hjlt, h1]
    · have h1 : ¬ j < k + 1 := by omega
      simp [hjlt, h1]
  have hold : (∏ uv ∈ R k, ∏ r ∈ (if k < k ∧ uv ∈ T k then uv.1 else uv.2), r) =
      (∏ uv ∈ S, ∏ r ∈ uv.2, r) * ∏ uv ∈ R k \ S, ∏ r ∈ uv.2, r := by
    have h0 : ∀ uv ∈ R k, (∏ r ∈ (if k < k ∧ uv ∈ T k then uv.1 else uv.2), r) =
        ∏ r ∈ uv.2, r := by
      intro uv _
      simp
    rw [Finset.prod_congr rfl h0, ← Finset.prod_sdiff hS]
    exact mul_comm _ _
  have hnew : (∏ uv ∈ R k, ∏ r ∈ (if k < k + 1 ∧ uv ∈ Function.update T k S k then uv.1 else uv.2),
      r) = (∏ uv ∈ S, ∏ r ∈ uv.1, r) * ∏ uv ∈ R k \ S, ∏ r ∈ uv.2, r := by
    have h0 : ∀ uv ∈ R k,
        (∏ r ∈ (if k < k + 1 ∧ uv ∈ Function.update T k S k then uv.1 else uv.2), r) =
        (if uv ∈ S then ∏ r ∈ uv.1, r else ∏ r ∈ uv.2, r) := by
      intro uv _
      by_cases h : uv ∈ S <;> simp [h]
    rw [Finset.prod_congr rfl h0, ← Finset.prod_sdiff hS, mul_comm]
    congr 1
    · apply Finset.prod_congr rfl
      intro uv huv
      simp [huv]
    · apply Finset.prod_congr rfl
      intro uv huv
      have := (Finset.mem_sdiff.1 huv).2
      simp [this]
  have hsplit_old : (∏ j ∈ Finset.range len, ∏ uv ∈ R j,
      ∏ r ∈ (if j < k ∧ uv ∈ T j then uv.1 else uv.2), r) =
      (∏ uv ∈ R k, ∏ r ∈ (if k < k ∧ uv ∈ T k then uv.1 else uv.2), r) *
        ∏ j ∈ (Finset.range len).erase k, ∏ uv ∈ R j,
          ∏ r ∈ (if j < k ∧ uv ∈ T j then uv.1 else uv.2), r :=
    (Finset.mul_prod_erase (Finset.range len)
      (fun j => ∏ uv ∈ R j, ∏ r ∈ (if j < k ∧ uv ∈ T j then uv.1 else uv.2), r) hkr).symm
  have hsplit_new : (∏ j ∈ Finset.range len, ∏ uv ∈ R j,
      ∏ r ∈ (if j < k + 1 ∧ uv ∈ Function.update T k S j then uv.1 else uv.2), r) =
      (∏ uv ∈ R k, ∏ r ∈ (if k < k + 1 ∧ uv ∈ Function.update T k S k then uv.1 else uv.2), r) *
        ∏ j ∈ (Finset.range len).erase k, ∏ uv ∈ R j,
          ∏ r ∈ (if j < k + 1 ∧ uv ∈ Function.update T k S j then uv.1 else uv.2), r :=
    (Finset.mul_prod_erase (Finset.range len)
      (fun j => ∏ uv ∈ R j,
        ∏ r ∈ (if j < k + 1 ∧ uv ∈ Function.update T k S j then uv.1 else uv.2), r) hkr).symm
  refine ⟨(∏ r ∈ Tcorr, r) * (∏ f ∈ Rfree, f) *
    (∏ j ∈ (Finset.range len).erase k, ∏ uv ∈ R j,
      ∏ r ∈ (if j < k ∧ uv ∈ T j then uv.1 else uv.2), r) *
    ∏ uv ∈ R k \ S, ∏ r ∈ uv.2, r, ?_, ?_⟩
  · unfold wK
    rw [hsplit_old, hold]
    ring
  · unfold wK
    rw [hsplit_new, hnew, hEnew]
    ring

private lemma mem_block {C X : ℝ} (d : AssemblyData C X) {j : ℕ} {uv : Finset ℕ × Finset ℕ} {r : ℕ}
    (hj : j < d.corr.length) (huv : uv ∈ d.pairs j) (hr : r ∈ uv.1 ∪ uv.2) :
    r ∈ blockPrimes d.pairs d.corr.length := by
  unfold blockPrimes rowPrimes
  refine Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 hj, ?_⟩
  exact Finset.mem_biUnion.2 ⟨uv, huv, hr⟩

private lemma coprime_wK {C X : ℝ} (d : AssemblyData C X) {Tcorr Rfree : Finset ℕ}
    {R : ℕ → Finset (Finset ℕ × Finset ℕ)} (hRf : Rfree ⊆ d.pool)
    (hR : ∀ j < d.corr.length, R j ⊆ d.pairs j) (hTc : Tcorr ⊆ d.corr.toFinset)
    (k : ℕ) (T : ℕ → Finset (Finset ℕ × Finset ℕ)) {j : ℕ} (hj : j < d.corr.length) :
    Nat.Coprime (wK d.corr.length Tcorr Rfree R k T) (d.q (d.corr.get ⟨j, hj⟩)) := by
  have hq := d.coprime_q (d.corr.get ⟨j, hj⟩) (List.get_mem _ _)
  unfold wK
  refine Nat.Coprime.mul_left (Nat.Coprime.mul_left ?_ ?_) ?_
  · apply Nat.Coprime.prod_left
    intro r hr
    exact hq r (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_union_right _ (hTc hr))))
  · apply Nat.Coprime.prod_left
    intro r hr
    exact hq r (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_union_left _ (hRf hr))))
  · apply Nat.Coprime.prod_left
    intro j' hj'
    apply Nat.Coprime.prod_left
    intro uv huv
    apply Nat.Coprime.prod_left
    intro r hr
    have hj'lt := Finset.mem_range.1 hj'
    have hsub : r ∈ uv.1 ∪ uv.2 := by
      split_ifs at hr
      · exact Finset.mem_union_left _ hr
      · exact Finset.mem_union_right _ hr
    exact hq r (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (mem_block d hj'lt (hR j' hj'lt huv) hsub)))

private lemma zmod_natCast_ne_zero_of_coprime {a b : ℕ} (h : Nat.Coprime a b) (hb : b ≠ 1) :
    (a : ZMod b) ≠ 0 := by
  intro h0
  have hdvd : b ∣ a := (ZMod.natCast_eq_zero_iff a b).mp h0
  exact hb (h.symm.eq_one_of_dvd hdvd)

private lemma wK_update_mod_q {C X : ℝ} (d : AssemblyData C X) {Tcorr Rfree : Finset ℕ}
    {R : ℕ → Finset (Finset ℕ × Finset ℕ)} (hRf : Rfree ⊆ d.pool)
    (hR : ∀ j < d.corr.length, R j ⊆ d.pairs j) (hTc : Tcorr ⊆ d.corr.toFinset)
    {T : ℕ → Finset (Finset ℕ × Finset ℕ)} {k : ℕ} (hk : k < d.corr.length)
    {S : Finset (Finset ℕ × Finset ℕ)} (hS : S ⊆ R k)
    (hq1 : d.q (d.corr.get ⟨k, hk⟩) ≠ 1)
    (hpair : ∏ uv ∈ S,
      ((∏ r ∈ uv.1, (r : ZMod (d.q (d.corr.get ⟨k, hk⟩)))) *
        (∏ r ∈ uv.2, (r : ZMod (d.q (d.corr.get ⟨k, hk⟩))))⁻¹) =
      ((wK d.corr.length Tcorr Rfree R k T : ℕ) : ZMod (d.q (d.corr.get ⟨k, hk⟩)))⁻¹) :
    ((wK d.corr.length Tcorr Rfree R (k + 1) (Function.update T k S) : ℕ) :
      ZMod (d.q (d.corr.get ⟨k, hk⟩))) = 1 := by
  have hcop := coprime_wK d hRf hR hTc k T hk
  set qk := d.q (d.corr.get ⟨k, hk⟩) with hqk
  have hqprime : qk.Prime := by
    have := ((d.corr_prime (d.corr.get ⟨k, hk⟩) (List.get_mem _ _)).2.2.1)
    exact this.resolve_left hq1
  haveI : Fact qk.Prime := ⟨hqprime⟩
  obtain ⟨Rest, hOld, hNew⟩ := wK_update d.corr.length Tcorr Rfree R T hk hS
  have hOldNe : (wK d.corr.length Tcorr Rfree R k T : ZMod qk) ≠ 0 :=
    zmod_natCast_ne_zero_of_coprime hcop hq1
  have hUcast : ((∏ uv ∈ S, ∏ r ∈ uv.1, r : ℕ) : ZMod qk) =
      ∏ uv ∈ S, ∏ r ∈ uv.1, (r : ZMod qk) := by
    simp [Nat.cast_prod]
  have hVcast : ((∏ uv ∈ S, ∏ r ∈ uv.2, r : ℕ) : ZMod qk) =
      ∏ uv ∈ S, ∏ r ∈ uv.2, (r : ZMod qk) := by
    simp [Nat.cast_prod]
  have hVne_each : ∀ uv ∈ S, (∏ r ∈ uv.2, (r : ZMod qk)) ≠ 0 := by
    intro uv huv
    apply Finset.prod_ne_zero_iff.mpr
    intro r hr
    have hcopr : Nat.Coprime r (d.q (d.corr.get ⟨k, hk⟩)) :=
      d.coprime_q (d.corr.get ⟨k, hk⟩) (List.get_mem _ _) r
        (Finset.mem_insert_of_mem (Finset.mem_union_right _
          (mem_block d hk (hR k hk (hS huv)) (Finset.mem_union_right _ hr))))
    exact zmod_natCast_ne_zero_of_coprime hcopr hq1
  have hVne : ((∏ uv ∈ S, ∏ r ∈ uv.2, r : ℕ) : ZMod qk) ≠ 0 := by
    rw [hVcast]
    exact Finset.prod_ne_zero_iff.mpr hVne_each
  have hpair' : ((∏ uv ∈ S, ∏ r ∈ uv.1, r : ℕ) : ZMod qk) *
      ((∏ uv ∈ S, ∏ r ∈ uv.2, r : ℕ) : ZMod qk)⁻¹ =
      (wK d.corr.length Tcorr Rfree R k T : ZMod qk)⁻¹ := by
    rw [hUcast, hVcast, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    exact hpair
  have hUeq : ((∏ uv ∈ S, ∏ r ∈ uv.1, r : ℕ) : ZMod qk) =
      (wK d.corr.length Tcorr Rfree R k T : ZMod qk)⁻¹ *
        ((∏ uv ∈ S, ∏ r ∈ uv.2, r : ℕ) : ZMod qk) := by
    have h : ((∏ uv ∈ S, ∏ r ∈ uv.1, r : ℕ) : ZMod qk) *
        ((∏ uv ∈ S, ∏ r ∈ uv.2, r : ℕ) : ZMod qk)⁻¹ *
        ((∏ uv ∈ S, ∏ r ∈ uv.2, r : ℕ) : ZMod qk) =
        (wK d.corr.length Tcorr Rfree R k T : ZMod qk)⁻¹ *
        ((∏ uv ∈ S, ∏ r ∈ uv.2, r : ℕ) : ZMod qk) := by rw [hpair']
    rw [mul_assoc, inv_mul_cancel₀ hVne, mul_one] at h
    exact h
  have hOldZ : (wK d.corr.length Tcorr Rfree R k T : ZMod qk) =
      (Rest : ZMod qk) * ((∏ uv ∈ S, ∏ r ∈ uv.2, r : ℕ) : ZMod qk) := by
    rw [hOld, Nat.cast_mul]
  have hNewZ : (wK d.corr.length Tcorr Rfree R (k + 1) (Function.update T k S) : ZMod qk) =
      (Rest : ZMod qk) * ((∏ uv ∈ S, ∏ r ∈ uv.1, r : ℕ) : ZMod qk) := by
    rw [hNew, Nat.cast_mul]
  rw [hNewZ, hUeq]
  calc
    (Rest : ZMod qk) * ((wK d.corr.length Tcorr Rfree R k T : ZMod qk)⁻¹ *
        ((∏ uv ∈ S, ∏ r ∈ uv.2, r : ℕ) : ZMod qk))
        = ((Rest : ZMod qk) * ((∏ uv ∈ S, ∏ r ∈ uv.2, r : ℕ) : ZMod qk)) *
            (wK d.corr.length Tcorr Rfree R k T : ZMod qk)⁻¹ := by ring
    _ = (wK d.corr.length Tcorr Rfree R k T : ZMod qk) *
            (wK d.corr.length Tcorr Rfree R k T : ZMod qk)⁻¹ := by rw [← hOldZ]
    _ = 1 := mul_inv_cancel₀ hOldNe

private lemma modEq_prod_finset {ι : Type*} {s : Finset ι} {f g : ι → ℕ} {m : ℕ}
    (h : ∀ x ∈ s, f x ≡ g x [MOD m]) : (∏ x ∈ s, f x) ≡ (∏ x ∈ s, g x) [MOD m] := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Nat.ModEq.refl 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul
      (ih fun x hx => h x (Finset.mem_insert_of_mem hx))

private lemma wK_transition_modEq (len : ℕ) (Tcorr Rfree : Finset ℕ)
    (R : ℕ → Finset (Finset ℕ × Finset ℕ)) (T : ℕ → Finset (Finset ℕ × Finset ℕ))
    {k : ℕ} (hk : k < len) {S : Finset (Finset ℕ × Finset ℕ)} (hS : S ⊆ R k) {m : ℕ}
    (hcong : ∀ uv ∈ S, (∏ r ∈ uv.1, r) ≡ (∏ r ∈ uv.2, r) [MOD m]) :
    wK len Tcorr Rfree R (k + 1) (Function.update T k S) ≡ wK len Tcorr Rfree R k T [MOD m] := by
  obtain ⟨Rest, hOld, hNew⟩ := wK_update len Tcorr Rfree R T hk hS
  have hprod : (∏ uv ∈ S, ∏ r ∈ uv.1, r) ≡ (∏ uv ∈ S, ∏ r ∈ uv.2, r) [MOD m] :=
    modEq_prod_finset (s := S) (f := fun uv => ∏ r ∈ uv.1, r) (g := fun uv => ∏ r ∈ uv.2, r) hcong
  rw [hOld, hNew]
  exact Nat.ModEq.mul_left Rest hprod

private lemma q_get_dvd_take_prod {C X : ℝ} (d : AssemblyData C X) {j k : ℕ} (hjk : j < k)
    (hk : k ≤ d.corr.length) :
    d.q (d.corr.get ⟨j, lt_of_lt_of_le hjk hk⟩) ∣ ((d.corr.take k).map d.q).prod := by
  apply List.dvd_prod
  rw [List.mem_map]
  refine ⟨d.corr.get ⟨j, lt_of_lt_of_le hjk hk⟩, ?_, rfl⟩
  rw [List.mem_iff_getElem]
  have hjlen : j < (d.corr.take k).length := by
    rw [List.length_take]
    omega
  refine ⟨j, hjlen, ?_⟩
  rw [List.getElem_take]
  rfl

end P211r

open ShuniaWilliams in
theorem _root_.P2MRelease.sol_WilliamsVariants_p211r_rows {C X : ℝ} (d : AssemblyData C X) (Rfree : Finset ℕ)
    (R : ℕ → Finset (Finset ℕ × Finset ℕ)) (Tcorr : Finset ℕ)
    (hRf : Rfree ⊆ d.pool) (hR : ∀ j < d.corr.length, R j ⊆ d.pairs j)
    (hTc : Tcorr ⊆ d.corr.toFinset)
    (hcard : ∀ j < d.corr.length, ((d.pairs j \ R j).card : ℝ) ≤ X ^ (0.6 : ℝ))
    (hM : (∏ r ∈ Tcorr, (r : ZMod (d.p₀ ^ 2 - 1))) * (∏ f ∈ Rfree, (f : ZMod (d.p₀ ^ 2 - 1))) *
      ∏ j ∈ Finset.range d.corr.length, ∏ uv ∈ R j, ∏ r ∈ uv.2, (r : ZMod (d.p₀ ^ 2 - 1)) = 1) :
    ∃ T : ℕ → Finset (Finset ℕ × Finset ℕ), ∀ w : ℕ,
      w = (∏ r ∈ Tcorr, r) * (∏ f ∈ Rfree, f) *
        ∏ j ∈ Finset.range d.corr.length, ∏ uv ∈ R j,
          ∏ r ∈ (if uv ∈ T j then uv.1 else uv.2), r →
      (w : ZMod (d.p₀ ^ 2 - 1)) = 1 ∧
        ∀ (j : ℕ) (hj : j < d.corr.length), (w : ZMod (d.q (d.corr.get ⟨j, hj⟩))) = 1 := by
  classical
  have hM0 : ((P211r.wK d.corr.length Tcorr Rfree R 0 (fun _ => ∅) : ℕ) :
      ZMod (d.p₀ ^ 2 - 1)) = 1 := by
    rw [P211r.wK_zero]
    push_cast
    exact hM
  have key : ∀ k, k ≤ d.corr.length → ∃ T : ℕ → Finset (Finset ℕ × Finset ℕ),
      ((P211r.wK d.corr.length Tcorr Rfree R k T : ℕ) : ZMod (d.p₀ ^ 2 - 1)) = 1 ∧
      ∀ (j : ℕ) (hj : j < d.corr.length), j < k →
        ((P211r.wK d.corr.length Tcorr Rfree R k T : ℕ) :
          ZMod (d.q (d.corr.get ⟨j, hj⟩))) = 1 := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨fun _ => ∅, hM0, fun j hj h => absurd h (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro hk
      have hklt : k < d.corr.length := Nat.lt_of_succ_le hk
      obtain ⟨T, hTM, hTq⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨S, hS, hSq⟩ : ∃ S : Finset (Finset ℕ × Finset ℕ), S ⊆ R k ∧
          (d.q (d.corr.get ⟨k, hklt⟩) = 1 ∨
            ∏ uv ∈ S,
              ((∏ r ∈ uv.1, (r : ZMod (d.q (d.corr.get ⟨k, hklt⟩)))) *
                (∏ r ∈ uv.2, (r : ZMod (d.q (d.corr.get ⟨k, hklt⟩))))⁻¹) =
              ((P211r.wK d.corr.length Tcorr Rfree R k T : ℕ) :
                ZMod (d.q (d.corr.get ⟨k, hklt⟩)))⁻¹) := by
        by_cases hq1 : d.q (d.corr.get ⟨k, hklt⟩) = 1
        · exact ⟨∅, Finset.empty_subset _, Or.inl hq1⟩
        · have hcop := P211r.coprime_wK d hRf hR hTc k T hklt
          have hqprime : (d.q (d.corr.get ⟨k, hklt⟩)).Prime :=
            ((d.corr_prime (d.corr.get ⟨k, hklt⟩) (List.get_mem _ _)).2.2.1).resolve_left hq1
          haveI : Fact (d.q (d.corr.get ⟨k, hklt⟩)).Prime := ⟨hqprime⟩
          have hOldNe : ((P211r.wK d.corr.length Tcorr Rfree R k T : ℕ) :
              ZMod (d.q (d.corr.get ⟨k, hklt⟩))) ≠ 0 :=
            P211r.zmod_natCast_ne_zero_of_coprime hcop hq1
          have hRsub : R k ⊆ d.pairs k := hR k hklt
          obtain ⟨S, hSsubdiff, hSprod⟩ :=
            d.pair_covers k hklt (d.pairs k \ R k) Finset.sdiff_subset (hcard k hklt)
              (((P211r.wK d.corr.length Tcorr Rfree R k T : ℕ) :
                ZMod (d.q (d.corr.get ⟨k, hklt⟩)))⁻¹) (inv_ne_zero hOldNe)
          have hdiff_eq : d.pairs k \ (d.pairs k \ R k) = R k :=
            Finset.sdiff_sdiff_eq_self hRsub
          rw [hdiff_eq] at hSsubdiff
          exact ⟨S, hSsubdiff, Or.inr hSprod⟩
      have hcong : ∀ uv ∈ S,
          (∏ r ∈ uv.1, r) ≡ (∏ r ∈ uv.2, r)
            [MOD (d.p₀ ^ 2 - 1) * ((d.corr.take k).map d.q).prod] := by
        intro uv huv
        exact d.pair_cong k hklt uv (hR k hklt (hS huv))
      have htrans := P211r.wK_transition_modEq d.corr.length Tcorr Rfree R T hklt hS hcong
      refine ⟨Function.update T k S, ?_, ?_⟩
      · have hmodM : P211r.wK d.corr.length Tcorr Rfree R (k + 1) (Function.update T k S) ≡
            P211r.wK d.corr.length Tcorr Rfree R k T [MOD d.p₀ ^ 2 - 1] :=
          Nat.ModEq.of_dvd (dvd_mul_right _ _) htrans
        have hz := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmodM
        rw [hz, hTM]
      · intro j hj hjlt
        by_cases hjklt : j < k
        · have hqQ := P211r.q_get_dvd_take_prod d hjklt (le_of_lt hklt)
          have hqQ' : d.q (d.corr.get ⟨j, hj⟩) ∣ ((d.corr.take k).map d.q).prod := by
            simpa using hqQ
          have hmodq : P211r.wK d.corr.length Tcorr Rfree R (k + 1) (Function.update T k S) ≡
              P211r.wK d.corr.length Tcorr Rfree R k T [MOD d.q (d.corr.get ⟨j, hj⟩)] :=
            Nat.ModEq.of_dvd (dvd_mul_of_dvd_right hqQ' _) htrans
          have hz := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmodq
          rw [hz, hTq j hj hjklt]
        · have hjeq : j = k := by omega
          subst hjeq
          by_cases hq1 : d.q (d.corr.get ⟨j, hj⟩) = 1
          · haveI : Subsingleton (ZMod (d.q (d.corr.get ⟨j, hj⟩))) :=
              ZMod.subsingleton_iff.mpr hq1
            exact Subsingleton.elim _ _
          · exact P211r.wK_update_mod_q d hRf hR hTc hj hS hq1 (hSq.resolve_left hq1)
  obtain ⟨T, hTM, hTq⟩ := key d.corr.length (le_refl _)
  refine ⟨T, ?_⟩
  intro w hw
  have hwK : w = P211r.wK d.corr.length Tcorr Rfree R d.corr.length T := by
    rw [P211r.wK_final]; exact hw
  subst hwK
  exact ⟨hTM, fun j hj => hTq j hj hj⟩
