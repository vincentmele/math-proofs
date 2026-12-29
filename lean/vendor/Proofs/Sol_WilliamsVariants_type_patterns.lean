/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `WilliamsVariants.type_patterns`, Prove2Me theorem 137605e0-4185-500e-8f0a-46346cf40f4f
  https://prove2.me/theorems/137605e0-4185-500e-8f0a-46346cf40f4f
Submission 4346e527-e0d9-4350-b16d-f1c469c49682 by vincentmele,
  submitted 2026-12-24 19:31 UTC, accepted 2026-12-24 19:32 UTC.
Statement by vincentmele, published 2026-12-24 16:49 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-24 19:32 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_WilliamsVariants_type_patterns`;
  8 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_WilliamsVariants
import Theorems.Thm_ShuniaWilliams_last_factor_of_two

namespace WilliamsVariants

private lemma tp_step (s r : ℤ) (hs : s = 1 ∨ s = -1) (hr : r = 1 ∨ r = -1) (d : ℕ)
    (a P j m u w b : ℤ) (hu : a = s + 2 ^ (d + 1) * u)
    (hP : P = r + 2 ^ (d + 1) * j + 2 ^ (d + 1 + 1) * m) (hw : u = 2 * w + b) :
    ∃ m' : ℤ, a * P = r * s + 2 ^ (d + 1) * (j + b) + 2 ^ (d + 1 + 1) * m' := by
  obtain ⟨σ, hσ⟩ : ∃ σ : ℤ, s = 1 + 2 * σ := by
    rcases hs with rfl | rfl
    · exact ⟨0, by norm_num⟩
    · exact ⟨-1, by norm_num⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℤ, r = 1 + 2 * ρ := by
    rcases hr with rfl | rfl
    · exact ⟨0, by norm_num⟩
    · exact ⟨-1, by norm_num⟩
  refine ⟨σ * j + s * m + w * r + b * ρ + 2 ^ d * u * (j + 2 * m), ?_⟩
  subst hu hP
  rw [hw, hσ, hρ]
  ring

private lemma tp_pm (s : ℤ) (hs : s = 1 ∨ s = -1) (k : ℕ) : s ^ k = 1 ∨ s ^ k = -1 := by
  rcases hs with rfl | rfl
  · left; simp
  · exact neg_one_pow_eq_or ℤ k

/-- A product of numbers `≡ s (mod 2^e)`, modulo `2^(e+1)`. -/
private lemma tp_prod (s : ℤ) (hs : s = 1 ∨ s = -1) (e : ℕ) (he : 1 ≤ e) (F : Finset ℕ)
    (Q : ℕ → Prop) [DecidablePred Q]
    (hF : ∀ p ∈ F, (2 : ℤ) ^ e ∣ (p : ℤ) - s)
    (hQ : ∀ p ∈ F, Q p ↔ ¬ (2 : ℤ) ^ (e + 1) ∣ (p : ℤ) - s) :
    ∃ m : ℤ, ∏ p ∈ F, (p : ℤ) = s ^ F.card + 2 ^ e * ((F.filter Q).card : ℤ) + 2 ^ (e + 1) * m := by
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 1 := ⟨e - 1, by omega⟩
  induction F using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a F ha ih =>
    obtain ⟨m, hm⟩ := ih (fun p hp => hF p (Finset.mem_insert_of_mem hp))
      (fun p hp => hQ p (Finset.mem_insert_of_mem hp))
    obtain ⟨u, hu⟩ := hF a (Finset.mem_insert_self a F)
    have hQa := hQ a (Finset.mem_insert_self a F)
    have hcard : (insert a F).card = F.card + 1 := Finset.card_insert_of_notMem ha
    have hprod : ∏ p ∈ insert a F, (p : ℤ) = (a : ℤ) * ∏ p ∈ F, (p : ℤ) := Finset.prod_insert ha
    have hau : (a : ℤ) = s + 2 ^ (d + 1) * u := by linarith
    have hP : ∏ p ∈ F, (p : ℤ) = s ^ F.card + 2 ^ (d + 1) * ((F.filter Q).card : ℤ)
        + 2 ^ (d + 1 + 1) * m := hm
    obtain ⟨w, hw | hw⟩ := Int.even_or_odd' u
    · have hnQ : ¬ Q a := by
        rw [hQa]; push_neg
        exact ⟨w, by rw [hu, hw]; ring⟩
      obtain ⟨m', hm'⟩ := tp_step s (s ^ F.card) hs (tp_pm s hs _) d a _ _ m u w 0 hau hP
        (by omega)
      refine ⟨m', ?_⟩
      rw [hprod, hcard, Finset.filter_insert, if_neg hnQ, hm']
      push_cast; ring
    · have hQ' : Q a := by
        rw [hQa]
        rintro ⟨c, hc⟩
        have h2 : (2 : ℤ) ^ (d + 1) * (2 * w + 1) = 2 ^ (d + 1) * (2 * c) := by
          rw [← hw, ← hu, hc]; ring
        have := mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (2 : ℤ) ≠ 0)) h2
        omega
      obtain ⟨m', hm'⟩ := tp_step s (s ^ F.card) hs (tp_pm s hs _) d a _ _ m u w 1 hau hP hw
      have hnot : a ∉ F.filter Q := fun h => ha (Finset.mem_filter.mp h).1
      refine ⟨m', ?_⟩
      rw [hprod, hcard, Finset.filter_insert, if_pos hQ', Finset.card_insert_of_notMem hnot, hm']
      push_cast; ring

private lemma tp_core (s : ℤ) (hs : s = 1 ∨ s = -1) (e : ℕ) (he : 2 ≤ e) (F : Finset ℕ)
    (Q : ℕ → Prop) [DecidablePred Q]
    (hF : ∀ p ∈ F, (2 : ℤ) ^ e ∣ (p : ℤ) - s)
    (hQ : ∀ p ∈ F, Q p ↔ ¬ (2 : ℤ) ^ (e + 1) ∣ (p : ℤ) - s)
    (N : ℤ) (hN : N = ∏ p ∈ F, (p : ℤ)) (hNe : (2 : ℤ) ^ e ∣ N - s) :
    (s = -1 → Odd F.card) ∧ ((2 : ℤ) ^ (e + 1) ∣ N - s ↔ Even (F.filter Q).card) := by
  obtain ⟨m, hm⟩ := tp_prod s hs e (by omega) F Q hF hQ
  rw [← hN] at hm
  have h4 : (4 : ℤ) ∣ 2 ^ e := by
    have := pow_dvd_pow (2 : ℤ) he
    rwa [show (2 : ℤ) ^ 2 = 4 by norm_num] at this
  have h4' : (4 : ℤ) ∣ 2 ^ (e + 1) := dvd_trans h4 (pow_dvd_pow 2 (Nat.le_succ e))
  have hodd : s = -1 → Odd F.card := by
    intro h1
    by_contra hne
    have hev : Even F.card := Nat.not_odd_iff_even.mp hne
    have hpow : s ^ F.card = 1 := by rw [h1]; exact hev.neg_one_pow
    obtain ⟨c, hc⟩ := hNe
    rw [hpow] at hm
    rw [h1] at hc
    have h2 : (2 : ℤ) = 2 ^ e * c - 2 ^ e * ((F.filter Q).card : ℤ) - 2 ^ (e + 1) * m := by
      linarith
    have h42 : (4 : ℤ) ∣ 2 := by
      rw [h2]
      exact dvd_sub (dvd_sub (dvd_mul_of_dvd_left h4 _) (dvd_mul_of_dvd_left h4 _))
        (dvd_mul_of_dvd_left h4' _)
    omega
  refine ⟨hodd, ?_⟩
  have hsk : s ^ F.card = s := by
    rcases hs with rfl | rfl
    · simp
    · exact (hodd rfl).neg_one_pow
  rw [hsk] at hm
  have hNs : N - s = 2 ^ e * (((F.filter Q).card : ℤ) + 2 * m) := by rw [hm]; ring
  rw [hNs, pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ (by norm_num))]
  rw [Nat.even_iff]
  omega

private lemma tp_mod3 (F : Finset ℕ) (hF : ∀ p ∈ F, p % 3 = 2) :
    ∃ m : ℤ, ∏ p ∈ F, (p : ℤ) = (-1) ^ F.card + 3 * m := by
  induction F using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a F ha ih =>
    obtain ⟨m, hm⟩ := ih (fun p hp => hF p (Finset.mem_insert_of_mem hp))
    have ha2 := hF a (Finset.mem_insert_self a F)
    obtain ⟨t, ht⟩ : ∃ t : ℤ, (a : ℤ) = -1 + 3 * t := ⟨((a : ℤ) + 1) / 3, by omega⟩
    refine ⟨-m + t * (-1) ^ F.card + 3 * t * m, ?_⟩
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, hm, ht]
    ring

private lemma tp_sgn (n : ℕ) (h : n % 2 = 1) :
    (sgn4 n = 1 ∧ n % 4 = 1) ∨ (sgn4 n = -1 ∧ n % 4 = 3) := by
  by_cases h1 : n % 4 = 1
  · left; exact ⟨by simp [sgn4, h1], h1⟩
  · right; exact ⟨by simp [sgn4, h1], by omega⟩

private lemma tp_basic (n : ℕ) (hn : ShuniaWilliams.IsWilliamsNumber n) :
    (sgn4 n = 1 ∨ sgn4 n = -1) ∧ (4 : ℤ) ∣ (n : ℤ) - sgn4 n ∧
    ∀ p ∈ n.primeFactors, p.Prime ∧ (4 : ℤ) ∣ (p : ℤ) - sgn4 n ∧
      ((p : ℤ) - sgn4 n) ∣ ((n : ℤ) - sgn4 n) := by
  obtain ⟨hodd, hsq, h1, hnp, hp⟩ := hn
  have hn2 : n % 2 = 1 := Nat.odd_iff.mp hodd
  have hn1 : 1 ≤ n := by omega
  rcases tp_sgn n hn2 with ⟨hs, h4⟩ | ⟨hs, h4⟩
  · refine ⟨Or.inl hs, by rw [hs]; omega, fun p hpf => ?_⟩
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpf
    have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hpf
    have hp2 := hpp.two_le
    have hpodd : p % 2 = 1 := Nat.odd_iff.mp (Odd.of_dvd_nat hodd hpn)
    obtain ⟨hA, hB⟩ := hp p hpf
    refine ⟨hpp, ?_, ?_⟩
    · have hp4 : p % 4 = 1 := by
        by_contra hne
        have h34 : 4 ∣ p + 1 := by omega
        have := dvd_trans h34 hB
        omega
      rw [hs]; omega
    · rw [hs]
      have := Int.natCast_dvd_natCast.mpr hA
      rwa [Nat.cast_sub (show 1 ≤ p by omega), Nat.cast_sub hn1, Nat.cast_one] at this
  · refine ⟨Or.inr hs, by rw [hs]; omega, fun p hpf => ?_⟩
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpf
    have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hpf
    have hp2 := hpp.two_le
    have hpodd : p % 2 = 1 := Nat.odd_iff.mp (Odd.of_dvd_nat hodd hpn)
    obtain ⟨hA, hB⟩ := hp p hpf
    refine ⟨hpp, ?_, ?_⟩
    · have hp4 : p % 4 = 3 := by
        by_contra hne
        have h14 : 4 ∣ p - 1 := by omega
        have := dvd_trans h14 hA
        omega
      rw [hs]; omega
    · rw [hs, sub_neg_eq_add, sub_neg_eq_add]
      have := Int.natCast_dvd_natCast.mpr hB
      push_cast at this
      exact this

private lemma tp_dvd_iff (x : ℤ) (hx : x ≠ 0) (e : ℕ) : (2 : ℤ) ^ e ∣ x ↔ e ≤ padicValInt 2 x := by
  have := padicValInt_dvd_iff (p := 2) e x
  simpa [hx] using this

end WilliamsVariants

open WilliamsVariants in
theorem _root_.P2MRelease.sol_WilliamsVariants_type_patterns (n : ℕ) (hn : ShuniaWilliams.IsWilliamsNumber n) :
    (∀ p ∈ n.primeFactors, 2 ≤ lev n p ∧ lev n p ≤ lev n n) ∧
    (∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, (p ^ 2 - 1) ∣ (n - p) →
      lev n q ≤ lev n p ∧ ((q ^ 2 - 1) ∣ (n - q) ↔ lev n q = lev n p)) ∧
    ((∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, lev n p = lev n q) →
      ((∀ p ∈ n.primeFactors, (p ^ 2 - 1) ∣ (n - p)) ↔ Odd n.primeFactors.card) ∧
      ((∀ p ∈ n.primeFactors, ¬ (p ^ 2 - 1) ∣ (n - p)) ↔ Even n.primeFactors.card)) ∧
    (∀ e₀ : ℕ, (∀ p ∈ n.primeFactors, e₀ ≤ lev n p) → (∃ q ∈ n.primeFactors, e₀ < lev n q) →
      Even (n.primeFactors.filter (fun p => lev n p = e₀)).card) ∧
    ((n % 4 = 3 ∨ n % 3 = 2) → Odd n.primeFactors.card) := by
  classical
  obtain ⟨hodd, hsq, h1n, hnp, hp⟩ := hn
  have hn : ShuniaWilliams.IsWilliamsNumber n := ⟨hodd, hsq, h1n, hnp, hp⟩
  obtain ⟨hs, h4n, hbp⟩ := tp_basic n hn
  have hA := (ShuniaWilliams.last_factor_of_two n hn).1
  have hiff : ∀ p ∈ n.primeFactors, ((p ^ 2 - 1) ∣ (n - p) ↔ lev n p = lev n n) :=
    fun p hpf => (hA p hpf).1.trans (hA p hpf).2
  have hne : ∀ p ∈ n.primeFactors, (p : ℤ) - sgn4 n ≠ 0 := by
    intro p hpf
    have := (hbp p hpf).1.two_le
    rcases hs with h | h <;> rw [h] <;> omega
  have hnne : (n : ℤ) - sgn4 n ≠ 0 := by
    rcases hs with h | h <;> rw [h] <;> omega
  have hdv : ∀ p ∈ n.primeFactors, ∀ e : ℕ, (2 : ℤ) ^ e ∣ (p : ℤ) - sgn4 n ↔ e ≤ lev n p :=
    fun p hpf e => tp_dvd_iff _ (hne p hpf) e
  have hdvn : ∀ e : ℕ, (2 : ℤ) ^ e ∣ (n : ℤ) - sgn4 n ↔ e ≤ lev n n :=
    fun e => tp_dvd_iff _ hnne e
  have hlev : ∀ p ∈ n.primeFactors, 2 ≤ lev n p ∧ lev n p ≤ lev n n := by
    intro p hpf
    refine ⟨(hdv p hpf 2).mp ?_, (hdvn _).mp ?_⟩
    · rw [show (2 : ℤ) ^ 2 = 4 by norm_num]; exact (hbp p hpf).2.1
    · exact dvd_trans ((hdv p hpf (lev n p)).mpr le_rfl) (hbp p hpf).2.2
  have hprod : (n : ℤ) = ∏ p ∈ n.primeFactors, (p : ℤ) := by
    have h := congrArg (Nat.cast : ℕ → ℤ) (Nat.prod_primeFactors_of_squarefree hsq)
    push_cast at h
    exact h.symm
  refine ⟨hlev, ?_, ?_, ?_, ?_⟩
  · intro p hpf q hq hS
    have hpf' : lev n p = lev n n := (hiff p hpf).mp hS
    refine ⟨by rw [hpf']; exact (hlev q hq).2, ?_⟩
    rw [hiff q hq, hpf']
  · intro hall
    obtain ⟨p0, hp0⟩ := Nat.nonempty_primeFactors.mpr h1n
    have hle : ∀ p ∈ n.primeFactors, lev n p = lev n p0 := fun p hpf => hall p hpf p0 hp0
    have he2 : 2 ≤ lev n p0 := (hlev p0 hp0).1
    have hef : lev n p0 ≤ lev n n := (hlev p0 hp0).2
    obtain ⟨-, hcore2⟩ := tp_core (sgn4 n) hs (lev n p0) he2 n.primeFactors (fun _ => True)
      (fun p hpf => (hdv p hpf _).mpr (hle p hpf).ge)
      (fun p hpf => by
        rw [hdv p hpf (lev n p0 + 1)]
        have := hle p hpf
        exact ⟨fun _ => by omega, fun _ => trivial⟩)
      (n : ℤ) hprod ((hdvn _).mpr hef)
    rw [Finset.filter_true_of_mem (fun _ _ => trivial)] at hcore2
    have hkey : Even n.primeFactors.card ↔ lev n p0 + 1 ≤ lev n n := hcore2.symm.trans (hdvn _)
    have hall' : ∀ p ∈ n.primeFactors, ((p ^ 2 - 1) ∣ (n - p) ↔ lev n p0 = lev n n) :=
      fun p hpf => by rw [hiff p hpf, hle p hpf]
    constructor
    · constructor
      · intro hS
        by_contra hno
        have hev := Nat.not_odd_iff_even.mp hno
        have h1 := hkey.mp hev
        have h2 := (hall' p0 hp0).mp (hS p0 hp0)
        omega
      · intro hodd' p hpf
        refine (hall' p hpf).mpr ?_
        by_contra hneq
        have h1 : lev n p0 + 1 ≤ lev n n := by omega
        exact (Nat.not_even_iff_odd.mpr hodd') (hkey.mpr h1)
    · constructor
      · intro hnS
        have h1 := hnS p0 hp0
        rw [hall' p0 hp0] at h1
        exact hkey.mpr (by omega)
      · intro hev p hpf hS
        have h1 := (hall' p hpf).mp hS
        have h2 := hkey.mp hev
        omega
  · intro e₀ hle hq'
    by_cases he₀ : e₀ < 2
    · have : n.primeFactors.filter (fun p => lev n p = e₀) = ∅ :=
        Finset.filter_eq_empty_iff.mpr (fun p hpf => by have := (hlev p hpf).1; omega)
      rw [this, Finset.card_empty]
      exact ⟨0, rfl⟩
    · push_neg at he₀
      obtain ⟨q, hq, hlt⟩ := hq'
      have hq2 := (hlev q hq).2
      obtain ⟨-, hcore2⟩ := tp_core (sgn4 n) hs e₀ he₀ n.primeFactors (fun p => lev n p = e₀)
        (fun p hpf => (hdv p hpf e₀).mpr (hle p hpf))
        (fun p hpf => by
          rw [hdv p hpf (e₀ + 1)]
          have := hle p hpf
          omega)
        (n : ℤ) hprod ((hdvn e₀).mpr (by omega))
      exact hcore2.mp ((hdvn (e₀ + 1)).mpr (by omega))
  · rintro (h4 | h3)
    · have hsm : sgn4 n = -1 := by simp [sgn4, h4]
      obtain ⟨hc1, -⟩ := tp_core (sgn4 n) hs 2 le_rfl n.primeFactors
        (fun p => ¬ (2 : ℤ) ^ (2 + 1) ∣ (p : ℤ) - sgn4 n)
        (fun p hpf => by
          rw [show (2 : ℤ) ^ 2 = 4 by norm_num]; exact (hbp p hpf).2.1)
        (fun _ _ => Iff.rfl) (n : ℤ) hprod
        (by rw [show (2 : ℤ) ^ 2 = 4 by norm_num]; exact h4n)
      exact hc1 hsm
    · obtain ⟨m, hm⟩ := tp_mod3 n.primeFactors (fun p hpf => by
        have hpn := Nat.dvd_of_mem_primeFactors hpf
        have hp2 := (hbp p hpf).1.two_le
        by_contra hne
        have : p % 3 = 0 ∨ p % 3 = 1 := by omega
        rcases this with h0 | h1
        · have : 3 ∣ n := dvd_trans (by omega) hpn
          omega
        · have : 3 ∣ n - 1 := dvd_trans (by omega) (hp p hpf).1
          omega)
      rw [← hprod] at hm
      rcases Nat.even_or_odd n.primeFactors.card with hev | hod
      · rw [hev.neg_one_pow] at hm
        omega
      · exact hod
