/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichaelOmega.p217d_omega_upper`, Prove2Me theorem 0e3d353a-33ad-5aeb-a954-70a33aebb542
  https://prove2.me/theorems/0e3d353a-33ad-5aeb-a954-70a33aebb542
Submission 8ca08c84-fc8a-48f2-8a47-981ce9f09c40 by vincentmele,
  submitted 2026-12-25 04:38 UTC, accepted 2026-12-25 04:39 UTC.
Statement by vincentmele, published 2026-12-25 04:36 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-25 04:39 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichaelOmega_p217d_omega_upper`;
  3 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
open ABCarmichael

namespace ABCarmichaelOmega

private lemma p217d_fact_le_prod_aux (s : Finset ℕ) (hs : ∀ x ∈ s, 1 ≤ x) :
    s.card.factorial ≤ ∏ x ∈ s, x := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have has : a ∉ s := fun h => lt_irrefl _ (ha a h)
    rw [Finset.card_insert_of_notMem has, Finset.prod_insert has, Nat.factorial_succ]
    have hsub : s ⊆ Finset.Ico 1 a := fun x hx =>
      Finset.mem_Ico.2 ⟨hs x (Finset.mem_insert_of_mem hx), ha x hx⟩
    have h2 := Finset.card_le_card hsub
    have h3 := hs a (Finset.mem_insert_self a s)
    simp only [Nat.card_Ico] at h2
    exact Nat.mul_le_mul (by omega) (ih (fun x hx => hs x (Finset.mem_insert_of_mem hx)))

private lemma p217d_log_factorial_le (n : ℕ) (hn : Squarefree n) :
    (n.primeFactors.card : ℝ) * Real.log (n.primeFactors.card : ℝ) - n.primeFactors.card ≤ Real.log n := by
  set r := n.primeFactors.card with hr
  have h1 : r.factorial ≤ n := by
    have := p217d_fact_le_prod_aux n.primeFactors (fun p hp => (Nat.prime_of_mem_primeFactors hp).one_lt.le)
    rwa [Nat.prod_primeFactors_of_squarefree hn] at this
  have hn0 : 0 < n := hn.ne_zero.bot_lt
  rcases Nat.eq_zero_or_pos r with h0 | hpos
  · rw [h0]; simp; exact Real.log_nonneg (by exact_mod_cast hn0)
  have hfpos : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hpos
  have h2 := Real.pow_div_factorial_le_exp (r : ℝ) hrpos.le r
  rw [div_le_iff₀ hfpos] at h2
  have h3 := Real.log_le_log (pow_pos hrpos r) h2
  rw [Real.log_pow, Real.log_mul (Real.exp_pos _).ne' hfpos.ne', Real.log_exp] at h3
  have h4 : Real.log (r.factorial : ℝ) ≤ Real.log n :=
    Real.log_le_log hfpos (by exact_mod_cast h1)
  linarith

private lemma p217d_eventually_aux (η : ℝ) (hη : 0 < η) :
    ∃ t0 : ℝ, 1 ≤ t0 ∧ ∀ t : ℝ, t0 ≤ t → (1 + η) * (Real.log t + 1) < η * t := by
  have h := Real.isLittleO_log_id_atTop.def (c := η / (4 * (1 + η))) (by positivity)
  obtain ⟨t1, ht1⟩ := Filter.eventually_atTop.1 h
  refine ⟨max (max t1 1) (4 * (1 + η) / η + 1), le_trans (le_max_right _ _) (le_max_left _ _), fun t ht => ?_⟩
  have ht1' : t1 ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht
  have ht2 : 1 ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht
  have ht3 : 4 * (1 + η) / η + 1 ≤ t := le_trans (le_max_right _ _) ht
  have h5 := ht1 t ht1'
  simp only [id, Real.norm_eq_abs] at h5
  have h6 : Real.log t ≤ η / (4 * (1 + η)) * t :=
    le_trans (le_abs_self _) (h5.trans_eq (by rw [abs_of_nonneg (by linarith)]))
  have h7 : 4 * (1 + η) / η < t := by linarith
  rw [div_lt_iff₀ hη] at h7
  have h8 : (1 + η) * (Real.log t) ≤ η / 4 * t := by
    calc (1 + η) * Real.log t ≤ (1 + η) * (η / (4 * (1 + η)) * t) := by gcongr
      _ = η / 4 * t := by field_simp
  nlinarith

end ABCarmichaelOmega

open ABCarmichaelOmega

theorem _root_.P2MRelease.sol_ABCarmichaelOmega_p217d_omega_upper (η : ℝ) (hη : 0 < η) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Squarefree n →
    (n.primeFactors.card : ℝ) * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) ≤ 1 + η := by
  obtain ⟨t0, ht0, hev⟩ := p217d_eventually_aux η hη
  have hlim : Filter.Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ))) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hlim.eventually_ge_atTop t0)
  refine ⟨N, fun n hn hsq => ?_⟩
  have ht := hN n hn
  set L := Real.log (n : ℝ) with hL
  set t := Real.log L with htdef
  set r : ℝ := (n.primeFactors.card : ℝ) with hr
  have ht1 : 1 ≤ t := le_trans ht0 ht
  have hn0 : 0 < n := hsq.ne_zero.bot_lt
  have hL0 : 0 ≤ L := Real.log_nonneg (by exact_mod_cast hn0)
  have hL1 : 1 < L := by
    by_contra h
    have h2 : Real.log L ≤ 0 := Real.log_nonpos hL0 (not_lt.1 h)
    linarith
  have hLpos : 0 < L := by linarith
  have htpos : 0 < t := by linarith
  have hr0 : 0 ≤ r := Nat.cast_nonneg _
  rw [div_le_iff₀ hLpos]
  by_contra hcon
  rw [not_le] at hcon
  have hev' := hev t ht
  have hu : 0 < t - Real.log t - 1 := by nlinarith
  have hrpos : 0 < r := by
    by_contra h0
    have : r = 0 := le_antisymm (not_lt.1 h0) hr0
    rw [this] at hcon; nlinarith
  -- log r > t - log t
  have hrL : L / t < r := by
    rw [div_lt_iff₀ htpos]; nlinarith
  have hlogr : t - Real.log t < Real.log r := by
    have := Real.log_lt_log (div_pos hLpos htpos) hrL
    rwa [Real.log_div hLpos.ne' htpos.ne'] at this
  have hfact := p217d_log_factorial_le n hsq
  -- r * (log r - 1) ≤ L
  have h1 : r * (t - Real.log t - 1) < L := by nlinarith
  nlinarith [mul_pos hLpos hu, mul_pos hrpos hu]
