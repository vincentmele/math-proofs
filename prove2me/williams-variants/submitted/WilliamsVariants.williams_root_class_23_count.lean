-- Clean-room: written from the paper's mathematics only; the author's Lean (autoresearch@c4f129171efb) was not read.
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_WilliamsVariants
import Theorems.Thm_WilliamsVariants_p211w_root_assembly

/-!
# The count of Williams numbers with a root prime of class 23 mod 24

From the free-pool assembly (`p211w_root_assembly`): the integers attached to distinct choices of a set
`H` of `⌊X³⌋` pool primes are numerous (a fibre of the map `H ↦ n` has at most `(e+1)P^e` elements,
`e = ⌊X^0.6⌋`), and each has `log n ≤ C X³ log X`; the change of variable `log T = C X³ log X` gives at
least `T^(1/C)` such integers up to `T`. Section 6.6 of J. M. Shunia, *Infinitely many Williams numbers*.
-/

namespace WilliamsVariants.P211wCount

lemma analytic (X : ℝ) (hX : 4 ≤ X) (P h e K : ℕ)
    (hP1 : X ^ 6 - 1 < P) (hP2 : (P : ℝ) ≤ X ^ 6)
    (hh1 : X ^ 3 - 1 < h) (hh2 : (h : ℝ) ≤ X ^ 3) (he : (e : ℝ) ≤ X)
    (hch : P.choose h ≤ (e + 1) * P ^ e * K) :
    Real.exp (X ^ 3 * Real.log X) ≤ K := by
  have hX0 : 0 < X := by linarith
  have hX3 : 64 ≤ X ^ 3 := by nlinarith [sq_nonneg X, mul_nonneg hX0.le (sq_nonneg X)]
  have hX2 : 16 ≤ X ^ 2 := by nlinarith
  have hL : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hX0]
    have := Real.exp_one_lt_d9
    linarith
  set L := Real.log X with hLdef
  have hX6 : X ^ 6 = (X ^ 3) ^ 2 := by ring
  have hh0 : (1 : ℝ) ≤ h := by linarith
  have hhpos : (0 : ℝ) < h := by linarith
  have hhP : h ≤ P + 1 := by
    have : (h : ℝ) ≤ P + 1 := by nlinarith
    exact_mod_cast this
  -- lower bound on choose
  have hA : (X ^ 6 - X ^ 3 : ℝ) ≤ ((P + 1 - h : ℕ) : ℝ) := by
    rw [Nat.cast_sub hhP]; push_cast; linarith
  have hq : X ^ 2 ≤ ((P + 1 - h : ℕ) : ℝ) / h := by
    rw [le_div_iff₀ hhpos]
    have h1 : X ^ 2 * h ≤ X ^ 2 * X ^ 3 := by gcongr
    have h2 : X ^ 2 * X ^ 3 ≤ X ^ 6 - X ^ 3 := by
      have : X ^ 6 = X ^ 3 * X ^ 3 := by ring
      have hx32 : X ^ 2 + 1 ≤ X ^ 3 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hx32 (by positivity : (0:ℝ) ≤ X ^ 3)]
    linarith
  have hfac : (h.factorial : ℝ) ≤ (h : ℝ) ^ h := by exact_mod_cast Nat.factorial_le_pow h
  have hfacpos : (0 : ℝ) < h.factorial := by exact_mod_cast Nat.factorial_pos h
  have hc1 : (((P + 1 - h : ℕ) : ℝ) / h) ^ h ≤ (P.choose h : ℝ) := by
    have := Nat.pow_le_choose (α := ℝ) h P
    refine le_trans ?_ this
    rw [div_pow]
    exact div_le_div_of_nonneg_left (by positivity) hfacpos hfac
  have hc2 : (X ^ 2) ^ h ≤ (P.choose h : ℝ) :=
    le_trans (pow_le_pow_left₀ (by positivity) hq h) hc1
  have hc3 : (P.choose h : ℝ) ≤ ((e : ℝ) + 1) * (P : ℝ) ^ e * K := by exact_mod_cast hch
  -- exponentials
  have hXexp : X = Real.exp L := (Real.exp_log hX0).symm
  have e1 : (X ^ 2) ^ h = Real.exp (2 * h * L) := by
    rw [hXexp, ← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have e2 : (e : ℝ) + 1 ≤ Real.exp e := Real.add_one_le_exp _
  have hPpos : (0 : ℝ) ≤ P := Nat.cast_nonneg _
  have e3 : (P : ℝ) ^ e ≤ Real.exp (6 * e * L) := by
    calc (P : ℝ) ^ e ≤ (X ^ 6) ^ e := pow_le_pow_left₀ hPpos hP2 e
      _ = Real.exp (6 * e * L) := by
        rw [hXexp, ← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have e4 : ((e : ℝ) + 1) * (P : ℝ) ^ e ≤ Real.exp (7 * X * L) := by
    calc ((e : ℝ) + 1) * (P : ℝ) ^ e ≤ Real.exp e * Real.exp (6 * e * L) :=
          mul_le_mul e2 e3 (by positivity) (Real.exp_pos _).le
      _ = Real.exp (e + 6 * e * L) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (7 * X * L) := by
          apply Real.exp_le_exp.mpr
          have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg _
          nlinarith
  have hpos : (0 : ℝ) < ((e : ℝ) + 1) * (P : ℝ) ^ e := by
    have : (0 : ℝ) < P := by nlinarith
    positivity
  have key : Real.exp (X ^ 3 * L) * Real.exp (7 * X * L) ≤ Real.exp (2 * h * L) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h3 : 2 + 7 * X ≤ X ^ 3 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.2 h3) (by linarith : (0:ℝ) ≤ L),
      mul_le_mul_of_nonneg_right hh1.le (by linarith : (0:ℝ) ≤ L)]
  have : Real.exp (X ^ 3 * L) * (((e : ℝ) + 1) * (P : ℝ) ^ e) ≤ (K : ℝ) * (((e : ℝ) + 1) * (P : ℝ) ^ e) := by
    calc Real.exp (X ^ 3 * L) * (((e : ℝ) + 1) * (P : ℝ) ^ e)
        ≤ Real.exp (X ^ 3 * L) * Real.exp (7 * X * L) :=
          mul_le_mul_of_nonneg_left e4 (Real.exp_pos _).le
      _ ≤ Real.exp (2 * h * L) := key
      _ = (X ^ 2) ^ h := e1.symm
      _ ≤ (P.choose h : ℝ) := hc2
      _ ≤ _ := hc3
      _ = _ := by ring
  exact le_of_mul_le_mul_right this hpos


lemma small_subsets_card (pool : Finset ℕ) (e : ℕ) (hP : 1 ≤ pool.card) :
    (pool.powerset.filter (fun S => S.card ≤ e)).card ≤ (e + 1) * pool.card ^ e := by
  have hsub : pool.powerset.filter (fun S => S.card ≤ e) ⊆
      (Finset.range (e + 1)).biUnion (fun k => pool.powersetCard k) := by
    intro S hS
    simp only [Finset.mem_filter, Finset.mem_powerset] at hS
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
    exact ⟨S.card, Nat.lt_succ_of_le hS.2, hS.1, rfl⟩
  refine (Finset.card_le_card hsub).trans ?_
  refine Finset.card_biUnion_le.trans ?_
  calc ∑ k ∈ Finset.range (e + 1), (pool.powersetCard k).card
      ≤ ∑ k ∈ Finset.range (e + 1), pool.card ^ e := by
        apply Finset.sum_le_sum
        intro k hk
        rw [Finset.card_powersetCard]
        refine (Nat.choose_le_pow _ _).trans ?_
        exact Nat.pow_le_pow_right hP (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    _ = (e + 1) * pool.card ^ e := by simp

lemma fibre_bound (pool : Finset ℕ) (h e : ℕ) (g : Finset ℕ → ℕ) (J : ℕ → Finset ℕ)
    (hJ : ∀ H ∈ pool.powersetCard h, J (g H) ⊆ H ∧ (H \ J (g H)).card ≤ e)
    (hP : 1 ≤ pool.card) :
    pool.card.choose h ≤ (e + 1) * pool.card ^ e * ((pool.powersetCard h).image g).card := by
  classical
  have := Finset.card_le_mul_card_image (f := g) (pool.powersetCard h) ((e + 1) * pool.card ^ e)
    (by
      intro a ha
      obtain ⟨H0, hH0, rfl⟩ := Finset.mem_image.mp ha
      set a := g H0
      have hmap : ∀ H ∈ (pool.powersetCard h).filter (fun x => g x = a),
          H \ J a ∈ pool.powerset.filter (fun S => S.card ≤ e) := by
        intro H hH
        rw [Finset.mem_filter] at hH
        obtain ⟨hH1, hH2⟩ := hH
        have := (hJ H hH1).2
        rw [hH2] at this
        rw [Finset.mem_filter, Finset.mem_powerset]
        refine ⟨?_, this⟩
        exact (Finset.sdiff_subset).trans (Finset.mem_powersetCard.mp hH1).1
      calc ((pool.powersetCard h).filter (fun x => g x = a)).card
          ≤ (pool.powerset.filter (fun S => S.card ≤ e)).card := by
            apply Finset.card_le_card_of_injOn (fun H => H \ J a)
            · intro H hH; exact hmap H hH
            · intro H1 h1 H2 h2 heq
              have h1' := Finset.mem_filter.mp h1
              have h2' := Finset.mem_filter.mp h2
              have s1 := (hJ H1 h1'.1).1
              have s2 := (hJ H2 h2'.1).1
              rw [h1'.2] at s1
              rw [h2'.2] at s2
              simp only at heq
              rw [← Finset.sdiff_union_of_subset s1, ← Finset.sdiff_union_of_subset s2, heq]
        _ ≤ _ := small_subsets_card pool e hP)
  rwa [Finset.card_powersetCard] at this


lemma exists_set (P : ℕ → Prop) (C X₀ : ℝ)
    (hpool : ∀ X : ℝ, X₀ ≤ X →
      ∃ pool : Finset ℕ, pool.card = ⌊X ^ 6⌋₊ ∧
        ∀ H ⊆ pool, H.card = ⌊X ^ 3⌋₊ →
          ∃ n : ℕ, P n ∧ Real.log n ≤ C * X ^ 3 * Real.log X ∧
            n.primeFactors ∩ pool ⊆ H ∧
            (H.card : ℝ) < ((n.primeFactors ∩ pool).card : ℝ) + X ^ (0.6 : ℝ)) :
    ∀ X : ℝ, max X₀ 4 ≤ X → ∃ N : Finset ℕ,
      (∀ n ∈ N, P n ∧ Real.log n ≤ C * X ^ 3 * Real.log X) ∧
      Real.exp (X ^ 3 * Real.log X) ≤ N.card := by
  classical
  intro X hX
  have hX0 : X₀ ≤ X := le_trans (le_max_left _ _) hX
  have hX4 : 4 ≤ X := le_trans (le_max_right _ _) hX
  obtain ⟨pool, hcard, hfun⟩ := hpool X hX0
  choose! f hf using hfun
  set h := ⌊X ^ 3⌋₊ with hh
  set e := ⌊X ^ (0.6 : ℝ)⌋₊ with he
  have hXpos : 0 < X := by linarith
  have hX6 : (1 : ℝ) ≤ X ^ 6 := one_le_pow₀ (by linarith)
  have hPge : 1 ≤ pool.card := by
    rw [hcard]; exact Nat.le_floor (by simpa using hX6)
  have hepos : (0 : ℝ) ≤ X ^ (0.6 : ℝ) := by positivity
  have hrp : X ^ (0.6 : ℝ) ≤ X := by
    have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ X) (by norm_num : (0.6 : ℝ) ≤ 1)
    simpa using this
  refine ⟨(pool.powersetCard h).image f, ?_, ?_⟩
  · intro n hn
    obtain ⟨H, hH, rfl⟩ := Finset.mem_image.mp hn
    rw [Finset.mem_powersetCard] at hH
    obtain ⟨h1, h2, _, _⟩ := hf H hH.1 hH.2
    exact ⟨h1, h2⟩
  · have hmain := fibre_bound pool h e f (fun n => n.primeFactors ∩ pool) (by
      intro H hH
      rw [Finset.mem_powersetCard] at hH
      obtain ⟨_, _, h4, h5⟩ := hf H hH.1 hH.2
      refine ⟨h4, ?_⟩
      have hc := Finset.card_sdiff_add_card_eq_card h4
      have hlt : ((H \ ((f H).primeFactors ∩ pool)).card : ℝ) < X ^ (0.6 : ℝ) := by
        have : ((H \ ((f H).primeFactors ∩ pool)).card : ℝ) + (((f H).primeFactors ∩ pool).card : ℝ)
            = H.card := by exact_mod_cast hc
        linarith
      exact Nat.le_floor hlt.le) hPge
    refine analytic X hX4 pool.card h e _ ?_ ?_ ?_ ?_ ?_ hmain
    · rw [hcard]; have := Nat.lt_floor_add_one (X ^ 6); linarith
    · rw [hcard]; exact Nat.floor_le (by positivity)
    · have := Nat.lt_floor_add_one (X ^ 3); linarith
    · exact Nat.floor_le (by positivity)
    · exact (Nat.floor_le hepos).trans hrp


lemma count_bound (P : ℕ → Prop) [DecidablePred P] (hP : ∀ n, P n → 1 < n) (C X₀ : ℝ) (hC : 0 < C)
    (hset : ∀ X : ℝ, max X₀ 4 ≤ X → ∃ N : Finset ℕ,
      (∀ n ∈ N, P n ∧ Real.log n ≤ C * X ^ 3 * Real.log X) ∧
      Real.exp (X ^ 3 * Real.log X) ≤ N.card) :
    ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      T ^ (1 / C) ≤ (((Finset.range (⌊T⌋₊ + 1)).filter P).card : ℝ) := by
  set X₁ := max X₀ 4 with hX₁
  have hX₁4 : 4 ≤ X₁ := le_max_right _ _
  let g : ℝ → ℝ := fun X => X ^ 3 * Real.log X
  have hgcont : ContinuousOn g (Set.Ici X₁) := by
    apply ContinuousOn.mul (continuousOn_pow 3)
    exact Real.continuousOn_log.mono (fun x hx => by
      simp only [Set.mem_Ici] at hx
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith)
  have hgY : ∀ Y : ℝ, 4 ≤ Y → Y ≤ g Y := by
    intro Y hY
    have hL : 1 ≤ Real.log Y := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have := Real.exp_one_lt_d9
      linarith
    have : Y ≤ Y ^ 3 := by nlinarith [sq_nonneg Y]
    show Y ≤ Y ^ 3 * Real.log Y
    nlinarith
  refine ⟨Real.exp (C * g X₁), ?_⟩
  intro T hT
  have hTpos : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hT
  set s := Real.log T / C with hs
  have hs1 : g X₁ ≤ s := by
    rw [hs, le_div_iff₀ hC]
    have := (Real.le_log_iff_exp_le hTpos).mpr hT
    linarith
  set Y := max X₁ s with hY
  have hY1 : X₁ ≤ Y := le_max_left _ _
  have hs2 : s ≤ g Y := le_trans (le_max_right _ _) (hgY Y (le_trans hX₁4 hY1))
  obtain ⟨X, hXmem, hXg⟩ := intermediate_value_Icc hY1
    (hgcont.mono (Set.Icc_subset_Ici_self)) ⟨hs1, hs2⟩
  obtain ⟨N, hN1, hN2⟩ := hset X hXmem.1
  have hsub : N ⊆ (Finset.range (⌊T⌋₊ + 1)).filter P := by
    intro n hn
    obtain ⟨hc, hlog⟩ := hN1 n hn
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.lt_succ_of_le (Nat.le_floor ?_), hc⟩
    have hn1 : (0 : ℝ) < n := by exact_mod_cast (lt_trans Nat.zero_lt_one (hP n hc))
    rw [← Real.log_le_log_iff hn1 hTpos]
    have : Real.log T = C * g X := by
      have : g X = s := hXg
      rw [this, hs]; field_simp
    calc Real.log n ≤ C * X ^ 3 * Real.log X := hlog
      _ = Real.log T := by rw [this]; simp only [g]; ring
  have hcard := Finset.card_le_card hsub
  have hcard' : (N.card : ℝ) ≤ (((Finset.range (⌊T⌋₊ + 1)).filter P).card : ℝ) := by
    exact_mod_cast hcard
  refine le_trans ?_ hcard'
  refine le_trans (le_of_eq ?_) hN2
  rw [Real.rpow_def_of_pos hTpos]
  congr 1
  have : g X = s := hXg
  rw [show X ^ 3 * Real.log X = g X from rfl, this, hs]; ring


end WilliamsVariants.P211wCount

open ShuniaWilliams WilliamsVariants.P211wCount in
open Classical in
theorem solution :
    ∃ c : ℝ, 0 < c ∧ ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      T ^ c ≤ (((Finset.range (⌊T⌋₊ + 1)).filter (fun n : ℕ =>
        ShuniaWilliams.IsWilliamsNumber n ∧ n % 24 = 23 ∧ Odd n.primeFactors.card ∧
        ∃ p₀ ∈ n.primeFactors, p₀ % 24 = 23 ∧ (p₀ ^ 2 - 1) ∣ (n - p₀) ∧
          ∀ p ∈ n.primeFactors, p ≠ p₀ → p % 24 = 11 ∧ ¬ (p ^ 2 - 1) ∣ (n - p))).card : ℝ) := by
  obtain ⟨C, hC, X₀, hX₀⟩ := WilliamsVariants.p211w_root_assembly
  obtain ⟨T₀, hT₀⟩ := count_bound (fun n : ℕ =>
        ShuniaWilliams.IsWilliamsNumber n ∧ n % 24 = 23 ∧ Odd n.primeFactors.card ∧
        ∃ p₀ ∈ n.primeFactors, p₀ % 24 = 23 ∧ (p₀ ^ 2 - 1) ∣ (n - p₀) ∧
          ∀ p ∈ n.primeFactors, p ≠ p₀ → p % 24 = 11 ∧ ¬ (p ^ 2 - 1) ∣ (n - p))
    (fun n hn => hn.1.2.2.1) C X₀ hC (exists_set _ C X₀ hX₀)
  exact ⟨1 / C, by positivity, T₀, hT₀⟩
