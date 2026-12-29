/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `L2MinusVanishing.p245k_sum_types`, Prove2Me theorem 321049bb-22c8-5b18-852c-ef82be678e43
  https://prove2.me/theorems/321049bb-22c8-5b18-852c-ef82be678e43
Submission 3b6747f9-7056-46f1-b903-ecfeb623d335 by vincentmele,
  submitted 2026-12-27 03:21 UTC, accepted 2026-12-27 03:22 UTC.
Statement by vincentmele, published 2026-12-27 03:20 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 03:22 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_L2MinusVanishing_p245k_sum_types`;
  21 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import Definitions.Def_L2MinusVanishingV2
import Theorems.Thm_L2MinusVanishing_lemma_4_6_bt_sum
import Theorems.Thm_L2MinusVanishing_p245k_smooth_sum

open L2MinusVanishing Filter Topology

namespace P245KSum

/-- telescoping step -/
private lemma tele_step (c u : ℝ) (hu : 3 ≤ u) :
    (c + Real.log u) / (u * (u - 1)) ≤
      (c + 2 * Real.log (u - 1) + 2) / (u - 1) - (c + 2 * Real.log u + 2) / u := by
  have hu0 : 0 < u := by linarith
  have hu1 : 0 < u - 1 := by linarith
  have hlog : Real.log u - 1 / (u - 1) ≤ Real.log (u - 1) := by
    have h := Real.one_sub_inv_le_log_of_pos (show 0 < (u - 1) / u by positivity)
    have e : Real.log ((u - 1) / u) = Real.log (u - 1) - Real.log u := Real.log_div hu1.ne' hu0.ne'
    have e2 : 1 - ((u - 1) / u)⁻¹ = -(1 / (u - 1)) := by field_simp; ring
    rw [e, e2] at h
    linarith
  have hlog3 : 1 < Real.log 3 := by
    have := Real.exp_one_lt_d9
    rw [Real.lt_log_iff_exp_lt (by norm_num)]; linarith
  have hlu : 1 ≤ Real.log u := by
    have := Real.log_le_log (by norm_num : (0:ℝ) < 3) hu; linarith
  have h2 : 2 / (u - 1) ≤ 1 := by
    rw [div_le_one hu1]; linarith
  have key : c + Real.log u ≤ c + 2 + 2 * u * Real.log (u - 1) - 2 * (u - 1) * Real.log u := by
    have e : 2 * u * (1 / (u - 1)) = 2 + 2 / (u - 1) := by field_simp; ring
    have h3 : 2 * u * Real.log (u - 1) ≥ 2 * u * (Real.log u - 1 / (u - 1)) :=
      mul_le_mul_of_nonneg_left hlog (by linarith)
    nlinarith
  have e : (c + 2 * Real.log (u - 1) + 2) / (u - 1) - (c + 2 * Real.log u + 2) / u =
      (c + 2 + 2 * u * Real.log (u - 1) - 2 * (u - 1) * Real.log u) / (u * (u - 1)) := by
    field_simp; ring
  rw [e]
  exact div_le_div_of_nonneg_right key (by positivity)

private lemma tail_sum (c : ℝ) (a : ℕ) (ha : 3 ≤ a) (d : ℕ) :
    ∑ m ∈ Finset.Ico a (a + d), (c + Real.log m) / ((m : ℝ) * ((m : ℝ) - 1)) ≤
      (c + 2 * Real.log ((a : ℝ) - 1) + 2) / ((a : ℝ) - 1) -
        (c + 2 * Real.log (((a + d : ℕ) : ℝ) - 1) + 2) / (((a + d : ℕ) : ℝ) - 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.add_succ, Finset.sum_Ico_succ_top (by omega)]
    have hm : (3 : ℝ) ≤ ((a + d : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ a + d)
    have h := tele_step c ((a + d : ℕ) : ℝ) hm
    have e : (((a + d + 1 : ℕ) : ℝ)) - 1 = ((a + d : ℕ) : ℝ) := by push_cast; ring
    rw [e]
    simp only [Nat.cast_add] at ih h ⊢
    linarith

private lemma tail_le (c : ℝ) (hc : 0 ≤ c) (a : ℕ) (ha : 3 ≤ a) (d : ℕ) :
    ∑ m ∈ Finset.Ico a (a + d), (c + Real.log m) / ((m : ℝ) * ((m : ℝ) - 1)) ≤
      (c + 2 * Real.log ((a : ℝ) - 1) + 2) / ((a : ℝ) - 1) := by
  refine le_trans (tail_sum c a ha d) ?_
  have hk : (1:ℝ) ≤ ((a + d : ℕ) : ℝ) - 1 := by
    have : (3:ℝ) ≤ ((a + d : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ a + d)
    linarith
  have : 0 ≤ (c + 2 * Real.log (((a + d : ℕ) : ℝ) - 1) + 2) / (((a + d : ℕ) : ℝ) - 1) := by
    have := Real.log_nonneg hk
    positivity
  linarith

/-- the integers up to `N` all of whose prime factors lie in `T` -/
private def M (T : Finset ℕ) (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun n : ℕ => ∀ p ∈ n.primeFactors, p ∈ T)

/-- `n` has distinct prime divisors `f ℓ ≡ ±1 (mod ℓ)` for `ℓ ∈ Λ` -/
private def PropL (Λ : Finset ℕ) (n : ℕ) : Prop :=
  ∃ f : ℕ → ℕ, Set.InjOn f (Λ : Set ℕ) ∧ ∀ ℓ ∈ Λ, (f ℓ).Prime ∧ f ℓ ∣ n ∧ (f ℓ % ℓ = 1 ∨ f ℓ % ℓ = ℓ - 1)

open Classical in
/-- `∑_{p ∈ T, p ≡ ±1 (ℓ)} 1/p` -/
private noncomputable def sP (T : Finset ℕ) (ℓ : ℕ) : ℝ :=
  ∑ p ∈ T.filter (fun p : ℕ => p % ℓ = 1 ∨ p % ℓ = ℓ - 1), (1 : ℝ) / p

private lemma sP_nonneg (T : Finset ℕ) (ℓ : ℕ) : 0 ≤ sP T ℓ :=
  Finset.sum_nonneg (fun _ _ => by positivity)

private lemma M_mem {T : Finset ℕ} {N n : ℕ} : n ∈ M T N ↔ (1 ≤ n ∧ n ≤ N) ∧ ∀ p ∈ n.primeFactors, p ∈ T := by
  unfold M; rw [Finset.mem_filter, Finset.mem_Icc]

open Classical in
private lemma ind (T : Finset ℕ) (N : ℕ) (Λ : Finset ℕ) :
    ∑ n ∈ (M T N).filter (PropL Λ), (1 : ℝ) / n ≤ (∏ ℓ ∈ Λ, sP T ℓ) * ∑ n ∈ M T N, (1 : ℝ) / n := by
  induction Λ using Finset.induction_on with
  | empty =>
    have : (M T N).filter (PropL ∅) = M T N :=
      Finset.filter_true_of_mem (fun n _ => ⟨id, by simp, by simp⟩)
    rw [this]; simp
  | insert ℓ0 Λ h0 ih =>
    rw [Finset.prod_insert h0]
    set F := (M T N).filter (PropL (insert ℓ0 Λ)) with hF
    let pc : ℕ → ℕ := fun n => if h : PropL (insert ℓ0 Λ) n then (Classical.choose h) ℓ0 else 0
    have hpc : ∀ n ∈ F, (pc n).Prime ∧ pc n ∣ n ∧ (pc n % ℓ0 = 1 ∨ pc n % ℓ0 = ℓ0 - 1) ∧
        PropL Λ (n / pc n) := by
      intro n hn
      rw [hF, Finset.mem_filter] at hn
      have h := hn.2
      have hpcn : pc n = (Classical.choose h) ℓ0 := by simp only [pc]; rw [dif_pos h]
      obtain ⟨hinj, hspec⟩ := Classical.choose_spec h
      set f := Classical.choose h
      have hℓ0 := hspec ℓ0 (Finset.mem_insert_self _ _)
      rw [hpcn]
      refine ⟨hℓ0.1, hℓ0.2.1, hℓ0.2.2, f, hinj.mono (by intro a ha; exact Finset.mem_insert_of_mem ha), ?_⟩
      intro ℓ hℓ
      have hs := hspec ℓ (Finset.mem_insert_of_mem hℓ)
      refine ⟨hs.1, ?_, hs.2.2⟩
      obtain ⟨m, hm⟩ := hℓ0.2.1
      have hn0 : 0 < f ℓ0 := hℓ0.1.pos
      have : n / f ℓ0 = m := by rw [hm]; exact Nat.mul_div_cancel_left m hn0
      rw [this]
      have hd : f ℓ ∣ f ℓ0 * m := hm ▸ hs.2.1
      rcases (Nat.Prime.dvd_mul hs.1).1 hd with h1 | h1
      · exfalso
        have := (Nat.prime_dvd_prime_iff_eq hs.1 hℓ0.1).1 h1
        have := hinj (Finset.mem_coe.2 (Finset.mem_insert_of_mem hℓ))
          (Finset.mem_coe.2 (Finset.mem_insert_self _ _)) this
        exact h0 (this ▸ hℓ)
      · exact h1
    let g : ℕ → ℕ × ℕ := fun n => (pc n, n / pc n)
    have hinj : Set.InjOn g F := by
      intro a ha b hb hab
      have ha' := hpc a ha
      have hb' := hpc b hb
      simp only [g, Prod.mk.injEq] at hab
      calc a = pc a * (a / pc a) := (Nat.mul_div_cancel' ha'.2.1).symm
        _ = pc b * (b / pc b) := by rw [hab.2, hab.1]
        _ = b := Nat.mul_div_cancel' hb'.2.1
    have hmaps : ∀ n ∈ F, g n ∈ (T.filter (fun p : ℕ => p % ℓ0 = 1 ∨ p % ℓ0 = ℓ0 - 1)) ×ˢ
        ((M T N).filter (PropL Λ)) := by
      intro n hn
      have hpcn := hpc n hn
      rw [hF, Finset.mem_filter, M_mem] at hn
      obtain ⟨⟨⟨hn1, hn2⟩, hnT⟩, _⟩ := hn
      have hn0 : n ≠ 0 := by omega
      simp only [g, Finset.mem_product, Finset.mem_filter]
      refine ⟨⟨?_, hpcn.2.2.1⟩, ?_, hpcn.2.2.2⟩
      · exact hnT _ (Nat.mem_primeFactors.2 ⟨hpcn.1, hpcn.2.1, hn0⟩)
      · rw [M_mem]
        refine ⟨⟨?_, le_trans (Nat.div_le_self _ _) hn2⟩, ?_⟩
        · exact Nat.div_pos (Nat.le_of_dvd (by omega) hpcn.2.1) hpcn.1.pos
        · intro q hq
          exact hnT q (Nat.primeFactors_mono (Nat.div_dvd_of_dvd hpcn.2.1) hn0 hq)
    have hsum : ∑ n ∈ F, (1 : ℝ) / n = ∑ y ∈ F.image g, (1 : ℝ) / ((y.1 : ℝ) * (y.2 : ℝ)) := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl (fun n hn => ?_)
      have hpcn := hpc n hn
      simp only [g]
      rw [← Nat.cast_mul, Nat.mul_div_cancel' hpcn.2.1]
    calc ∑ n ∈ F, (1 : ℝ) / n = ∑ y ∈ F.image g, (1 : ℝ) / ((y.1 : ℝ) * (y.2 : ℝ)) := hsum
      _ ≤ ∑ y ∈ (T.filter (fun p : ℕ => p % ℓ0 = 1 ∨ p % ℓ0 = ℓ0 - 1)) ×ˢ
            ((M T N).filter (PropL Λ)), (1 : ℝ) / ((y.1 : ℝ) * (y.2 : ℝ)) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro y hy
            obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hy
            exact hmaps n hn
          · intro y _ _; positivity
      _ = sP T ℓ0 * ∑ n ∈ (M T N).filter (PropL Λ), (1 : ℝ) / n := by
          rw [Finset.sum_product, sP, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun m _ => ?_))
          rw [one_div_mul_one_div]
      _ ≤ sP T ℓ0 * ((∏ ℓ ∈ Λ, sP T ℓ) * ∑ n ∈ M T N, (1 : ℝ) / n) :=
          mul_le_mul_of_nonneg_left ih (sP_nonneg _ _)
      _ = _ := by ring

private lemma tele_inv (a : ℕ) (ha : 2 ≤ a) (d : ℕ) :
    ∑ m ∈ Finset.Ico a (a + d), (1 : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) ≤ 1 / ((a : ℝ) - 1) := by
  have key : ∀ d : ℕ, ∑ m ∈ Finset.Ico a (a + d), (1 : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) =
      1 / ((a : ℝ) - 1) - 1 / (((a + d : ℕ) : ℝ) - 1) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Nat.add_succ, Finset.sum_Ico_succ_top (by omega), ih]
      have h2 : (2 : ℝ) ≤ ((a + d : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ a + d)
      have e : ((a + d + 1 : ℕ) : ℝ) - 1 = ((a + d : ℕ) : ℝ) := by push_cast; ring
      rw [e]
      have h1 : ((a + d : ℕ) : ℝ) - 1 ≠ 0 := by linarith
      have h0 : ((a + d : ℕ) : ℝ) ≠ 0 := by linarith
      field_simp
      ring
  rw [key d]
  have h2 : (2 : ℝ) ≤ ((a + d : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ a + d)
  have : 0 ≤ 1 / (((a + d : ℕ) : ℝ) - 1) := by
    have : 0 < ((a + d : ℕ) : ℝ) - 1 := by linarith
    positivity
  linarith

private lemma sum_sq_le (a : ℕ) (ha : 2 ≤ a) (T : Finset ℕ) (hT : ∀ p ∈ T, a ≤ p) :
    ∑ p ∈ T, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 1 / ((a : ℝ) - 1) := by
  have hsub : T ⊆ Finset.Ico a (a + (T.sup id + 1)) := by
    intro p hp
    have h1 := hT p hp
    have h2 : p ≤ T.sup id := Finset.le_sup (f := id) hp
    rw [Finset.mem_Ico]; omega
  calc ∑ p ∈ T, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ ∑ p ∈ T, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
        apply Finset.sum_le_sum
        intro p hp
        have h2 : (2 : ℝ) ≤ p := by exact_mod_cast le_trans ha (hT p hp)
        apply one_div_le_one_div_of_le (by nlinarith)
        nlinarith
    _ ≤ ∑ m ∈ Finset.Ico a (a + (T.sup id + 1)), (1 : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro m hm _
        have h2 : (2 : ℝ) ≤ m := by exact_mod_cast le_trans ha (Finset.mem_Ico.1 hm).1
        have : 0 < (m : ℝ) * ((m : ℝ) - 1) := by nlinarith
        positivity
    _ ≤ _ := tele_inv a ha _

private lemma prod_inv_le (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) :
    ∏ p ∈ T, (1 - 1 / (p : ℝ))⁻¹ ≤ Real.exp (∑ p ∈ T, ((1 : ℝ) / p + 2 / (p : ℝ) ^ 2)) := by
  rw [Real.exp_sum]
  apply Finset.prod_le_prod
  · intro p hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hT p hp).two_le
    have : 1 / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
    exact inv_nonneg.2 (by linarith)
  · intro p hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hT p hp).two_le
    have hp0 : (0 : ℝ) < p := by linarith
    have hp1 : 0 < (p : ℝ) - 1 := by linarith
    have e : (1 - 1 / (p : ℝ))⁻¹ = 1 + 1 / ((p : ℝ) - 1) := by field_simp; ring
    rw [e]
    refine le_trans (Real.add_one_le_exp _ |>.trans' (by linarith)) (Real.exp_le_exp.2 ?_)
    have : 1 / ((p : ℝ) - 1) ≤ 1 / (p : ℝ) + 2 / (p : ℝ) ^ 2 := by
      rw [div_add_div _ _ hp0.ne' (by positivity), div_le_div_iff₀ hp1 (by positivity)]
      nlinarith
    exact this

open Classical in
/-- `s_ℓ = ∑_{p ≤ T₁, p ≡ ±1 (ℓ)} 1/p` -/
private noncomputable def sT (T1 : ℝ) (ℓ : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 ⌊T1⌋₊).filter (fun p : ℕ => p.Prime ∧ (p % ℓ = 1 ∨ p % ℓ = ℓ - 1)), (1 : ℝ) / p

private lemma sT_nonneg (T1 : ℝ) (ℓ : ℕ) : 0 ≤ sT T1 ℓ := Finset.sum_nonneg (fun _ _ => by positivity)

private lemma sT_bound (T1 L : ℝ) (hT1 : 3 ≤ T1) (hlog : Real.log (Real.log T1) ≤ L) (ℓ : ℕ) (hℓ : ℓ.Prime)
    (h5 : 5 ≤ ℓ) (hL : 0 ≤ L) :
    sT T1 ℓ ≤ 12 * (2 + Real.log ℓ + L) / ((ℓ : ℝ) - 1) := by
  have h := lemma_4_6_bt_sum ℓ hℓ h5 T1 hT1
  have hℓ5 : (5 : ℝ) ≤ ℓ := by exact_mod_cast h5
  refine le_trans (le_of_eq (by unfold sT; congr)) (le_trans h ?_)
  apply div_le_div_of_nonneg_right _ (by linarith)
  linarith

private lemma sT_le_one (T1 L : ℝ) (hT1 : 3 ≤ T1) (hlog : Real.log (Real.log T1) ≤ L) (hL : 61 ≤ L)
    (ℓ : ℕ) (hℓ : ℓ.Prime) (hlt : L ^ 2 < ℓ) :
    sT T1 ℓ ≤ 1 := by
  have hℓ5 : 5 ≤ ℓ := by
    have : (5 : ℝ) < ℓ := by nlinarith
    exact_mod_cast this.le
  refine le_trans (sT_bound T1 L hT1 hlog ℓ hℓ hℓ5 (by linarith)) ?_
  have hℓr : (0 : ℝ) < ℓ := by nlinarith
  set σ := Real.sqrt ℓ with hσ
  have hσ2 : σ ^ 2 = ℓ := Real.sq_sqrt hℓr.le
  have hσL : L < σ := by
    rw [hσ]; exact Real.lt_sqrt (by linarith) |>.2 hlt
  have hσpos : 0 < σ := by linarith
  have hlogℓ : Real.log ℓ ≤ 2 * σ := by
    have : Real.log ℓ = 2 * Real.log σ := by rw [← hσ2, Real.log_pow]; norm_num
    have h2 := Real.log_le_sub_one_of_pos hσpos
    linarith
  rw [div_le_one (by nlinarith)]
  nlinarith

open Classical in
private lemma fiber (t0 T1 : ℝ) (ht0 : 8 ≤ t0) (Λ Z : Finset ℕ)
    (hZ : ∀ n ∈ Z, 1 ≤ n ∧ (∀ p : ℕ, p.Prime → p ∣ n → t0 < p ∧ (p : ℝ) ≤ T1 ∧
        ∃ ℓ ∈ Λ, p % ℓ = 1 ∨ p % ℓ = ℓ - 1) ∧ PropL Λ n) :
    ∑ n ∈ Z, (1 : ℝ) / n ≤ (∏ ℓ ∈ Λ, sT T1 ℓ) * Real.exp (1 / 4 + ∑ ℓ ∈ Λ, sT T1 ℓ) := by
  set T : Finset ℕ := (Finset.Icc (⌊t0⌋₊ + 1) ⌊T1⌋₊).filter
    (fun p : ℕ => p.Prime ∧ ∃ ℓ ∈ Λ, (p % ℓ = 1 ∨ p % ℓ = ℓ - 1)) with hT
  have hTmem : ∀ p ∈ T, p.Prime ∧ ⌊t0⌋₊ + 1 ≤ p ∧ p ≤ ⌊T1⌋₊ ∧ ∃ ℓ ∈ Λ, (p % ℓ = 1 ∨ p % ℓ = ℓ - 1) := by
    intro p hp
    rw [hT, Finset.mem_filter, Finset.mem_Icc] at hp
    exact ⟨hp.2.1, hp.1.1, hp.1.2, hp.2.2⟩
  have hTprime : ∀ p ∈ T, p.Prime := fun p hp => (hTmem p hp).1
  set N := Z.sup id with hN
  have hsub : Z ⊆ (M T N).filter (PropL Λ) := by
    intro n hn
    obtain ⟨h1, hp, hPL⟩ := hZ n hn
    rw [Finset.mem_filter, M_mem]
    refine ⟨⟨⟨h1, Finset.le_sup (f := id) hn⟩, ?_⟩, hPL⟩
    intro p hpn
    have hpp := (Nat.mem_primeFactors.1 hpn)
    obtain ⟨hlt, hle, hℓ⟩ := hp p hpp.1 hpp.2.1
    rw [hT, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨?_, Nat.le_floor hle⟩, hpp.1, hℓ⟩
    exact Nat.floor_lt (by linarith) |>.2 hlt
  have hsT : ∀ ℓ ∈ Λ, sP T ℓ ≤ sT T1 ℓ := by
    intro ℓ _
    unfold sP sT
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      rw [Finset.mem_filter] at hp
      have := hTmem p hp.1
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by have := this.1.pos; omega, this.2.2.1⟩, this.1, hp.2⟩
    · intro p _ _; positivity
  have hfloor : (8 : ℕ) ≤ ⌊t0⌋₊ := by
    have : ((8 : ℕ) : ℝ) ≤ t0 := by exact_mod_cast ht0
    exact Nat.le_floor this
  have hsq : ∑ p ∈ T, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 1 / 8 := by
    have h := sum_sq_le (⌊t0⌋₊ + 1) (by omega) T (fun p hp => (hTmem p hp).2.1)
    refine le_trans h ?_
    have : (8 : ℝ) ≤ ((⌊t0⌋₊ + 1 : ℕ) : ℝ) - 1 := by
      push_cast
      have : (8 : ℝ) ≤ (⌊t0⌋₊ : ℝ) := by exact_mod_cast hfloor
      linarith
    exact one_div_le_one_div_of_le (by norm_num) this
  have hsum1 : ∑ p ∈ T, (1 : ℝ) / p ≤ ∑ ℓ ∈ Λ, sT T1 ℓ := by
    calc ∑ p ∈ T, (1 : ℝ) / p ≤ ∑ p ∈ T, ∑ ℓ ∈ Λ, (if (p % ℓ = 1 ∨ p % ℓ = ℓ - 1) then (1 : ℝ) / p else 0) := by
          apply Finset.sum_le_sum
          intro p hp
          obtain ⟨ℓ, hℓ, hc⟩ := (hTmem p hp).2.2.2
          calc (1 : ℝ) / p = (if (p % ℓ = 1 ∨ p % ℓ = ℓ - 1) then (1 : ℝ) / p else 0) := by rw [if_pos hc]
            _ ≤ _ := Finset.single_le_sum (f := fun ℓ => (if (p % ℓ = 1 ∨ p % ℓ = ℓ - 1) then (1 : ℝ) / p else 0))
                  (fun _ _ => by positivity) hℓ
      _ = ∑ ℓ ∈ Λ, sP T ℓ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun ℓ _ => ?_)
          unfold sP
          exact (Finset.sum_filter _ _).symm
      _ ≤ ∑ ℓ ∈ Λ, sT T1 ℓ := Finset.sum_le_sum hsT
  have hprod : ∏ p ∈ T, (1 - 1 / (p : ℝ))⁻¹ ≤ Real.exp (1 / 4 + ∑ ℓ ∈ Λ, sT T1 ℓ) := by
    refine le_trans (prod_inv_le T hTprime) (Real.exp_le_exp.2 ?_)
    rw [Finset.sum_add_distrib]
    have : ∑ p ∈ T, 2 / (p : ℝ) ^ 2 = 2 * ∑ p ∈ T, (1 : ℝ) / ((p : ℝ) ^ 2) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun p _ => ?_); ring
    rw [this]
    linarith
  calc ∑ n ∈ Z, (1 : ℝ) / n ≤ ∑ n ∈ (M T N).filter (PropL Λ), (1 : ℝ) / n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ (∏ ℓ ∈ Λ, sP T ℓ) * ∑ n ∈ M T N, (1 : ℝ) / n := ind T N Λ
    _ ≤ (∏ ℓ ∈ Λ, sT T1 ℓ) * ∏ p ∈ T, (1 - 1 / (p : ℝ))⁻¹ := by
        apply mul_le_mul
        · exact Finset.prod_le_prod (fun ℓ _ => sP_nonneg _ _) hsT
        · exact p245k_smooth_sum T hTprime N
        · exact Finset.sum_nonneg (fun _ _ => by positivity)
        · exact Finset.prod_nonneg (fun ℓ _ => sT_nonneg _ _)
    _ ≤ _ := mul_le_mul_of_nonneg_left hprod (Finset.prod_nonneg (fun ℓ _ => sT_nonneg _ _))

private lemma tendsto_Lx : Tendsto Lx atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

private lemma ev_x {P : ℝ → Prop} (h : ∀ᶠ L in atTop, P L) : ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → P (Lx x) :=
  eventually_atTop.1 (tendsto_Lx.eventually h)

open Classical in
private lemma tail_total (T1 y1 L : ℝ) (hL : 2200 ≤ L) (hy1 : y1 = L ^ 2) (hT1 : 3 ≤ T1)
    (hlog : Real.log (Real.log T1) ≤ L) (PP : Finset ℕ)
    (hPP : PP = (Finset.Icc 1 ⌊T1⌋₊).filter (fun ℓ : ℕ => ℓ.Prime ∧ y1 < ℓ)) :
    ∑ ℓ ∈ PP, 2 * sT T1 ℓ * Real.exp (sT T1 ℓ) / ℓ ≤ 3 / 5 := by
  have hy1pos : 0 < y1 := by rw [hy1]; positivity
  set A := ⌊y1⌋₊ + 1 with hA
  set D := ⌊T1⌋₊ with hD
  have hK : (⌊y1⌋₊ : ℝ) ≤ y1 := Nat.floor_le hy1pos.le
  have hK2 : y1 - 1 < (⌊y1⌋₊ : ℝ) := Nat.sub_one_lt_floor y1
  have hLsq : 4840000 ≤ L ^ 2 := by nlinarith
  have hA3 : 3 ≤ A := by
    have : (3 : ℝ) ≤ (⌊y1⌋₊ : ℝ) := by linarith
    have : 3 ≤ ⌊y1⌋₊ := by exact_mod_cast this
    omega
  have hsub : PP ⊆ Finset.Ico A (A + D) := by
    intro ℓ hℓ
    rw [hPP, Finset.mem_filter, Finset.mem_Icc] at hℓ
    rw [Finset.mem_Ico]
    refine ⟨?_, by omega⟩
    have := Nat.floor_lt hy1pos.le |>.2 hℓ.2.2
    omega
  have hterm : ∀ ℓ ∈ PP, 2 * sT T1 ℓ * Real.exp (sT T1 ℓ) / ℓ ≤
      72 * ((2 + L + Real.log ℓ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1))) := by
    intro ℓ hℓ
    rw [hPP, Finset.mem_filter, Finset.mem_Icc] at hℓ
    have hlt : L ^ 2 < ℓ := by rw [← hy1]; exact hℓ.2.2
    have hℓ5 : (5 : ℝ) ≤ ℓ := by nlinarith
    have hℓ0 : (0 : ℝ) < ℓ := by linarith
    have hs1 := sT_le_one T1 L hT1 hlog (by linarith) ℓ hℓ.2.1 hlt
    have hsb := sT_bound T1 L hT1 hlog ℓ hℓ.2.1 (by exact_mod_cast hℓ5) (by linarith)
    have hs0 := sT_nonneg T1 ℓ
    have hexp : Real.exp (sT T1 ℓ) ≤ 3 := by
      calc Real.exp (sT T1 ℓ) ≤ Real.exp 1 := Real.exp_le_exp.2 hs1
        _ ≤ 3 := by have := Real.exp_one_lt_d9; linarith
    have hℓ1 : (0 : ℝ) < (ℓ : ℝ) - 1 := by linarith
    calc 2 * sT T1 ℓ * Real.exp (sT T1 ℓ) / ℓ ≤ 2 * sT T1 ℓ * 3 / ℓ := by
          apply div_le_div_of_nonneg_right _ hℓ0.le
          apply mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = 6 * sT T1 ℓ / ℓ := by ring
      _ ≤ 6 * (12 * (2 + Real.log ℓ + L) / ((ℓ : ℝ) - 1)) / ℓ := by
          apply div_le_div_of_nonneg_right _ hℓ0.le
          exact mul_le_mul_of_nonneg_left hsb (by norm_num)
      _ = 72 * ((2 + L + Real.log ℓ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1))) := by
          field_simp; ring
  calc ∑ ℓ ∈ PP, 2 * sT T1 ℓ * Real.exp (sT T1 ℓ) / ℓ
      ≤ ∑ ℓ ∈ PP, 72 * ((2 + L + Real.log ℓ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1))) := Finset.sum_le_sum hterm
    _ = 72 * ∑ ℓ ∈ PP, (2 + L + Real.log ℓ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1)) := by rw [Finset.mul_sum]
    _ ≤ 72 * ∑ m ∈ Finset.Ico A (A + D), (2 + L + Real.log m) / ((m : ℝ) * ((m : ℝ) - 1)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro m hm _
        have h3 : (3 : ℝ) ≤ m := by exact_mod_cast le_trans hA3 (Finset.mem_Ico.1 hm).1
        have : 0 ≤ Real.log m := Real.log_nonneg (by linarith)
        have : 0 < (m : ℝ) * ((m : ℝ) - 1) := by nlinarith
        positivity
    _ ≤ 72 * ((2 + L + 2 * Real.log ((A : ℝ) - 1) + 2) / ((A : ℝ) - 1)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact tail_le (2 + L) (by linarith) A hA3 D
    _ ≤ 3 / 5 := by
        have hAe : (A : ℝ) - 1 = (⌊y1⌋₊ : ℝ) := by rw [hA]; push_cast; ring
        rw [hAe]
        have hKpos : (0 : ℝ) < (⌊y1⌋₊ : ℝ) := by linarith
        have hlogK : Real.log (⌊y1⌋₊ : ℝ) ≤ 2 * L := by
          have h1 : Real.log (⌊y1⌋₊ : ℝ) ≤ Real.log (L ^ 2) :=
            Real.log_le_log hKpos (by rw [← hy1]; exact hK)
          rw [Real.log_pow] at h1
          have h2 := Real.log_le_sub_one_of_pos (show 0 < L by linarith)
          push_cast at h1
          linarith
        rw [mul_div_assoc', div_le_iff₀ hKpos]
        have : y1 - 1 ≥ L ^ 2 / 2 := by rw [hy1]; nlinarith
        nlinarith

open Classical in
private lemma main_bound (t0 T1 y1 L : ℝ) (hL : 2200 ≤ L) (hy1 : y1 = L ^ 2) (ht0 : 8 ≤ t0) (hT1 : 3 ≤ T1)
    (hlog : Real.log (Real.log T1) ≤ L) (𝒯 : Finset (ℕ × Finset ℕ))
    (H : ∀ τ ∈ 𝒯, 1 ≤ τ.1 ∧ (∀ ℓ ∈ τ.2, ℓ.Prime ∧ y1 < ℓ ∧ (ℓ : ℝ) ≤ T1) ∧
      (∀ p : ℕ, p.Prime → p ∣ τ.1 → t0 < p ∧ (p : ℝ) ≤ T1 ∧ ∃ ℓ ∈ τ.2, p % ℓ = 1 ∨ p % ℓ = ℓ - 1) ∧
      ∃ f : ℕ → ℕ, Set.InjOn f (τ.2 : Set ℕ) ∧
        ∀ ℓ ∈ τ.2, (f ℓ).Prime ∧ f ℓ ∣ τ.1 ∧ (f ℓ % ℓ = 1 ∨ f ℓ % ℓ = ℓ - 1)) :
    ∑ τ ∈ 𝒯, (2 : ℝ) ^ τ.2.card / ((τ.1 : ℝ) * ((∏ ℓ ∈ τ.2, ℓ : ℕ) : ℝ)) ≤ Real.exp 1 := by
  set PP := (Finset.Icc 1 ⌊T1⌋₊).filter (fun ℓ : ℕ => ℓ.Prime ∧ y1 < ℓ) with hPP
  set a : ℕ → ℝ := fun ℓ => 2 * sT T1 ℓ * Real.exp (sT T1 ℓ) / ℓ with ha
  have ha_nn : ∀ ℓ, 0 ≤ a ℓ := fun ℓ => by simp only [ha]; have := sT_nonneg T1 ℓ; positivity
  have hΛPP : ∀ τ ∈ 𝒯, τ.2 ⊆ PP := by
    intro τ hτ ℓ hℓ
    obtain ⟨hℓp, hℓy, hℓT⟩ := (H τ hτ).2.1 ℓ hℓ
    rw [hPP, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hℓp.pos, Nat.le_floor hℓT⟩, hℓp, hℓy⟩
  have hprodcast : ∀ Λ : Finset ℕ, (((∏ ℓ ∈ Λ, ℓ : ℕ)) : ℝ) = ∏ ℓ ∈ Λ, (ℓ : ℝ) := fun Λ => by push_cast; rfl
  have hfib : ∀ Λ ∈ 𝒯.image Prod.snd,
      ∑ τ ∈ 𝒯.filter (fun τ => τ.2 = Λ), (2 : ℝ) ^ τ.2.card / ((τ.1 : ℝ) * ((∏ ℓ ∈ τ.2, ℓ : ℕ) : ℝ)) ≤
        Real.exp (1 / 4) * ∏ ℓ ∈ Λ, a ℓ := by
    intro Λ hΛ
    set F := 𝒯.filter (fun τ => τ.2 = Λ) with hF
    have hinj : Set.InjOn Prod.fst (F : Set (ℕ × Finset ℕ)) := by
      intro τ hτ σ hσ h
      simp only [hF, Finset.coe_filter, Set.mem_ofPred_eq] at hτ hσ
      exact Prod.ext h (hτ.2.trans hσ.2.symm)
    have hcongr : ∑ τ ∈ F, (2 : ℝ) ^ τ.2.card / ((τ.1 : ℝ) * ((∏ ℓ ∈ τ.2, ℓ : ℕ) : ℝ)) =
        (2 ^ Λ.card / ∏ ℓ ∈ Λ, (ℓ : ℝ)) * ∑ n ∈ F.image Prod.fst, (1 : ℝ) / n := by
      rw [Finset.sum_image hinj, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun τ hτ => ?_)
      have : τ.2 = Λ := (Finset.mem_filter.1 hτ).2
      rw [this, hprodcast]
      rw [div_mul_div_comm]; ring
    have hZ : ∀ n ∈ F.image Prod.fst, 1 ≤ n ∧ (∀ p : ℕ, p.Prime → p ∣ n → t0 < p ∧ (p : ℝ) ≤ T1 ∧
        ∃ ℓ ∈ Λ, p % ℓ = 1 ∨ p % ℓ = ℓ - 1) ∧ PropL Λ n := by
      intro n hn
      obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 hn
      rw [hF, Finset.mem_filter] at hτ
      obtain ⟨h1, _, h3, f, hf1, hf2⟩ := H τ hτ.1
      have := hτ.2
      refine ⟨h1, ?_, f, ?_, ?_⟩
      · intro p hp hpd; rw [← this]; exact h3 p hp hpd
      · rw [← this]; exact hf1
      · rw [← this]; exact hf2
    have hfb := fiber t0 T1 ht0 Λ (F.image Prod.fst) hZ
    rw [hcongr]
    have hprod : ∏ ℓ ∈ Λ, a ℓ = 2 ^ Λ.card * (∏ ℓ ∈ Λ, sT T1 ℓ) * Real.exp (∑ ℓ ∈ Λ, sT T1 ℓ) /
        ∏ ℓ ∈ Λ, (ℓ : ℝ) := by
      simp only [ha, Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const, Real.exp_sum]
    have hpos : 0 ≤ 2 ^ Λ.card / ∏ ℓ ∈ Λ, (ℓ : ℝ) := by positivity
    calc (2 ^ Λ.card / ∏ ℓ ∈ Λ, (ℓ : ℝ)) * ∑ n ∈ F.image Prod.fst, (1 : ℝ) / n
        ≤ (2 ^ Λ.card / ∏ ℓ ∈ Λ, (ℓ : ℝ)) * ((∏ ℓ ∈ Λ, sT T1 ℓ) * Real.exp (1 / 4 + ∑ ℓ ∈ Λ, sT T1 ℓ)) :=
          mul_le_mul_of_nonneg_left hfb hpos
      _ = Real.exp (1 / 4) * ∏ ℓ ∈ Λ, a ℓ := by
          rw [hprod, Real.exp_add]; ring
  have hsum_a := tail_total T1 y1 L hL hy1 hT1 hlog PP hPP
  calc ∑ τ ∈ 𝒯, (2 : ℝ) ^ τ.2.card / ((τ.1 : ℝ) * ((∏ ℓ ∈ τ.2, ℓ : ℕ) : ℝ))
      = ∑ Λ ∈ 𝒯.image Prod.snd, ∑ τ ∈ 𝒯.filter (fun τ => τ.2 = Λ),
          (2 : ℝ) ^ τ.2.card / ((τ.1 : ℝ) * ((∏ ℓ ∈ τ.2, ℓ : ℕ) : ℝ)) :=
        (Finset.sum_fiberwise_of_maps_to (fun τ hτ => Finset.mem_image_of_mem _ hτ) _).symm
    _ ≤ ∑ Λ ∈ 𝒯.image Prod.snd, Real.exp (1 / 4) * ∏ ℓ ∈ Λ, a ℓ := Finset.sum_le_sum hfib
    _ ≤ ∑ Λ ∈ PP.powerset, Real.exp (1 / 4) * ∏ ℓ ∈ Λ, a ℓ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro Λ hΛ
          obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 hΛ
          exact Finset.mem_powerset.2 (hΛPP τ hτ)
        · intro Λ _ _
          exact mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg (fun ℓ _ => ha_nn ℓ))
    _ = Real.exp (1 / 4) * ∏ ℓ ∈ PP, (1 + a ℓ) := by
        rw [← Finset.mul_sum, Finset.prod_one_add]
    _ ≤ Real.exp (1 / 4) * Real.exp (∑ ℓ ∈ PP, a ℓ) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        rw [Real.exp_sum]
        apply Finset.prod_le_prod (fun ℓ _ => by have := ha_nn ℓ; linarith)
        intro ℓ _
        have := Real.add_one_le_exp (a ℓ)
        linarith
    _ ≤ Real.exp 1 := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.2
        have : ∑ ℓ ∈ PP, a ℓ ≤ 3 / 5 := hsum_a
        linarith

end P245KSum

open P245KSum in
open Classical in
theorem _root_.P2MRelease.sol_L2MinusVanishing_p245k_sum_types : ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ 𝒯 : Finset (ℕ × Finset ℕ),
    (∀ τ ∈ 𝒯, 1 ≤ τ.1 ∧ (∀ ℓ ∈ τ.2, ℓ.Prime ∧ y1 x < ℓ ∧ (ℓ : ℝ) ≤ T1 x) ∧
      (∀ p : ℕ, p.Prime → p ∣ τ.1 → t0 x < p ∧ (p : ℝ) ≤ T1 x ∧ ∃ ℓ ∈ τ.2, p % ℓ = 1 ∨ p % ℓ = ℓ - 1) ∧
      ∃ f : ℕ → ℕ, Set.InjOn f (τ.2 : Set ℕ) ∧
        ∀ ℓ ∈ τ.2, (f ℓ).Prime ∧ f ℓ ∣ τ.1 ∧ (f ℓ % ℓ = 1 ∨ f ℓ % ℓ = ℓ - 1)) →
    ∑ τ ∈ 𝒯, (2 : ℝ) ^ τ.2.card / ((τ.1 : ℝ) * ((∏ ℓ ∈ τ.2, ℓ : ℕ) : ℝ)) ≤ Real.exp 1 := by
  have hev : ∀ᶠ L : ℝ in atTop, Real.exp 5 ≤ L ∧ 2200 ≤ L ∧ 2 ≤ Real.exp L / L ^ 3 := by
    refine (eventually_ge_atTop (Real.exp 5)).and ((eventually_ge_atTop 2200).and ?_)
    exact (Real.tendsto_exp_div_pow_atTop 3).eventually_ge_atTop 2
  obtain ⟨x₁, hx₁⟩ := ev_x hev
  refine ⟨max x₁ (Real.exp (Real.exp (Real.exp 5))), fun x hx 𝒯 H => ?_⟩
  have hx1 : x₁ ≤ x := le_trans (le_max_left _ _) hx
  have hx2 : Real.exp (Real.exp (Real.exp 5)) ≤ x := le_trans (le_max_right _ _) hx
  obtain ⟨hL5, hL2200, hLe⟩ := hx₁ x hx1
  have hxpos : 1 < x := by
    have : (1 : ℝ) < Real.exp (Real.exp (Real.exp 5)) := Real.one_lt_exp_iff.2 (Real.exp_pos _)
    linarith
  have hx0 : 0 < x := by linarith
  have hlogx : Real.log x = Real.exp (Lx x) := by
    have : 0 < Real.log x := Real.log_pos hxpos
    unfold Lx; rw [Real.exp_log this]
  set L := Lx x with hLdef
  have hL0 : 0 < L := by linarith
  have hlogL : 5 ≤ Real.log L := by
    have := Real.log_le_log (Real.exp_pos _) hL5
    rwa [Real.log_exp] at this
  have hL3 : 0 < L ^ 3 := by positivity
  have hT1 : T1 x = Real.exp (Real.exp L / L ^ 3) := by
    unfold T1
    rw [Real.rpow_def_of_pos hx0, ← hlogx]
    congr 1; rw [← hLdef]; ring
  have hlogT1 : Real.log (T1 x) = Real.exp L / L ^ 3 := by rw [hT1, Real.log_exp]
  have hT13 : 3 ≤ T1 x := by
    rw [hT1]
    have := Real.add_one_le_exp (2 : ℝ)
    exact le_trans (by linarith) (le_trans this (Real.exp_le_exp.2 hLe))
  have ht08 : 8 ≤ t0 x := by
    have h1 : (0 : ℝ) ≤ Real.log L ^ 3 := by positivity
    have h2 : 7 ≤ Real.log L ^ 3 := by nlinarith [sq_nonneg (Real.log L)]
    have := Real.add_one_le_exp (Real.log L ^ 3)
    show 8 ≤ Real.exp (Real.log L ^ 3)
    linarith
  have hloglog : Real.log (Real.log (T1 x)) ≤ L := by
    rw [hlogT1, Real.log_div (Real.exp_pos L).ne' hL3.ne', Real.log_exp, Real.log_pow]
    have : 0 ≤ Real.log L := by linarith
    push_cast; linarith
  exact main_bound (t0 x) (T1 x) (y1 x) L hL2200 rfl ht08 hT13 hloglog 𝒯 H
