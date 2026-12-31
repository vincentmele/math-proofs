/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246f_ncsmall`, Prove2Me theorem 82c8776c-6e74-50be-b349-52828d80ab82
  https://prove2.me/theorems/82c8776c-6e74-50be-b349-52828d80ab82
Submission c812c513-3401-40a2-9f46-81aa39a065ac by vincentmele,
  submitted 2026-12-30 04:27 UTC, accepted 2026-12-30 11:02 UTC.
Statement by vincentmele, published 2026-12-30 04:11 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 11:02 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246f_ncsmall`;
  13 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_LarsenShiftedCarmichael_p246n_localize
import Theorems.Thm_LarsenShiftedCarmichael_p246n_data_count
import Theorems.Thm_LarsenShiftedCarmichael_p246n_amplify
import Theorems.Thm_LarsenShiftedCarmichael_p246n_sieve
import Theorems.Thm_LarsenShiftedCarmichael_p246n_tau_sum
import Theorems.Thm_LarsenShiftedCarmichael_p246n_offdiag
import Theorems.Thm_LarsenShiftedCarmichael_p246n_window

/-! Proof of `LarsenShiftedCarmichael.p246f_ncsmall` ((NC) for odd prime orders r < log x/(log log x)^3, bad set
`ε x/log² x`) from the lane N children: Larsen's pigeonhole, amplification and positivity, with the off-diagonal
term bounded through the pure field Q(m^(1/s)) (`p246n_offdiag`) and the window `p246n_window`. -/

namespace LarsenShiftedCarmichael
namespace P246nNC

open Finset

/-- The support, inside `[0, N]`, of a family of local characters. -/
private noncomputable def supp (N : ℕ) (ψ : (ℓ : ℕ) → DirichletCharacter ℂ ℓ) : Finset ℕ :=
  open Classical in (Finset.range (N + 1)).filter (fun ℓ => ψ ℓ ≠ 1)

private lemma mem_supp {N : ℕ} {ψ : (ℓ : ℕ) → DirichletCharacter ℂ ℓ} {ℓ : ℕ} :
    ℓ ∈ supp N ψ ↔ ℓ ≤ N ∧ ψ ℓ ≠ 1 := by
  classical
  unfold supp
  simp [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]

private lemma dc2 (ψ : DirichletCharacter ℂ 2) : ψ = 1 := by
  rw [MulChar.eq_one_iff]
  intro a
  have h2 : ∀ b : ZMod 2, b ≠ 0 → b = 1 := by decide
  have ha : a = 1 := Units.ext (h2 _ a.ne_zero)
  simp [ha]

private lemma char_one_of {k : ℕ} (hk : 0 < k) (χ : DirichletCharacter ℂ k)
    (h : ∀ n : ℕ, n.Coprime k → χ (n : ZMod k) = 1) : χ = 1 := by
  haveI : NeZero k := ⟨hk.ne'⟩
  rw [MulChar.eq_one_iff]
  intro a
  have h1 := h (a : ZMod k).val (ZMod.val_coe_unit_coprime a)
  rwa [ZMod.natCast_zmod_val] at h1

/-- A bad character mod `k` gives a datum: local characters at primes `> x^ι` dividing `k`. -/
private lemma bad_datum (x ι : ℝ) (hx : 1 < x) (k r : ℕ) (hk0 : 0 < k) (hkx : (k : ℝ) ≤ x) (hke : Even k)
    (hkℓ : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ k / 2 → x ^ ι < ℓ) (hr : r.Prime) (hr3 : 3 ≤ r)
    (hrι : (r : ℝ) < x ^ ι) (χ : DirichletCharacter ℂ k) (hχ1 : χ ≠ 1) (hχr : χ ^ r = 1) :
    ∃ ψ : (ℓ : ℕ) → DirichletCharacter ℂ ℓ,
      (∀ ℓ ∈ supp ⌊x⌋₊ ψ, ℓ.Prime ∧ x ^ ι < ℓ ∧ ψ ℓ ^ r = 1) ∧ (∀ ℓ ∉ supp ⌊x⌋₊ ψ, ψ ℓ = 1) ∧
      (supp ⌊x⌋₊ ψ).Nonempty ∧ (∏ ℓ ∈ supp ⌊x⌋₊ ψ, ℓ) ∣ k ∧
      ∀ n : ℕ, n.Coprime k → χ (n : ZMod k) = ∏ ℓ ∈ supp ⌊x⌋₊ ψ, ψ ℓ (n : ZMod ℓ) := by
  have hk2 : k = 2 * (k / 2) := (Nat.two_mul_div_two_of_even hke).symm
  have hrk : ¬ r ∣ k := by
    intro hd
    rw [hk2] at hd
    rcases (Nat.Prime.dvd_mul hr).mp hd with h2 | h2
    · have := Nat.le_of_dvd (by norm_num) h2; omega
    · have := hkℓ r hr h2; linarith
  obtain ⟨S, ψ, hSk, hSψ, hψ1, hχeq⟩ := p246n_localize k r hk0 hr hrk χ hχr
  have hSeq : supp ⌊x⌋₊ ψ = S := by
    ext ℓ
    rw [mem_supp]
    constructor
    · rintro ⟨-, h⟩
      by_contra hℓ
      exact h (hψ1 ℓ hℓ)
    · intro hℓ
      refine ⟨?_, (hSψ ℓ hℓ).1⟩
      have hℓk : ℓ ∣ k := (Nat.mem_primeFactors.mp (hSk hℓ)).2.1
      have : ℓ ≤ k := Nat.le_of_dvd hk0 hℓk
      exact Nat.le_floor (by exact_mod_cast (Nat.cast_le.mpr this).trans hkx)
  refine ⟨ψ, ?_⟩
  rw [hSeq]
  refine ⟨?_, hψ1, ?_, ?_, hχeq⟩
  · intro ℓ hℓ
    have hℓp : ℓ.Prime := (Nat.mem_primeFactors.mp (hSk hℓ)).1
    have hℓk : ℓ ∣ k := (Nat.mem_primeFactors.mp (hSk hℓ)).2.1
    refine ⟨hℓp, ?_, (hSψ ℓ hℓ).2⟩
    have hℓ2 : ℓ ≠ 2 := by
      rintro rfl
      exact (hSψ 2 hℓ).1 (dc2 _)
    apply hkℓ ℓ hℓp
    rw [hk2] at hℓk
    rcases (Nat.Prime.dvd_mul hℓp).mp hℓk with h2 | h2
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hℓp Nat.prime_two).mp h2) hℓ2
    · exact h2
  · by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    apply hχ1
    apply char_one_of hk0
    intro n hn
    rw [hχeq n hn, hne, Finset.prod_empty]
  · exact (Finset.prod_dvd_prod_of_subset S k.primeFactors id hSk).trans (Nat.prod_primeFactors_dvd k)


/-- The conductor of a family of local characters. -/
private noncomputable def cond (N : ℕ) (ψ : (ℓ : ℕ) → DirichletCharacter ℂ ℓ) : ℕ := ∏ ℓ ∈ supp N ψ, ℓ

/-- `ψ` is a datum of order `s` at level `x` (primes in `(x^ι, x]`), concentrated on the pool `P`. -/
private def Good (x ι : ℝ) (P : Finset ℕ) (s : ℕ) (ψ : (ℓ : ℕ) → DirichletCharacter ℂ ℓ) : Prop :=
  (∀ ℓ ∈ supp ⌊x⌋₊ ψ, ℓ.Prime ∧ x ^ ι < ℓ ∧ ψ ℓ ^ s = 1) ∧ (∀ ℓ ∉ supp ⌊x⌋₊ ψ, ψ ℓ = 1) ∧
    (supp ⌊x⌋₊ ψ).Nonempty ∧
    ∃ z : ℂ, Real.log x * ((P.filter fun p : ℕ => ∏ ℓ ∈ supp ⌊x⌋₊ ψ, ψ ℓ (p : ZMod ℓ) ≠ z).card : ℝ) < P.card

private lemma datum_of_bad (x ι : ℝ) (hx1 : 1 < x) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ x < p)
    (k : ℕ) (hk0 : 0 < k) (hkx : (k : ℝ) ≤ x) (hke : Even k) (hkℓ : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ k / 2 → x ^ ι < ℓ)
    (r : ℕ) (hr : r.Prime) (hr3 : 3 ≤ r) (hrι : (r : ℝ) < x ^ ι) (χ : DirichletCharacter ℂ k) (hχ1 : χ ≠ 1)
    (hχr : χ ^ r = 1) (z : ℂ)
    (hz : Real.log x * ((P.filter fun p : ℕ => χ (p : ZMod k) ≠ z).card : ℝ) < P.card) :
    ∃ ψ : (ℓ : ℕ) → DirichletCharacter ℂ ℓ, Good x ι P r ψ ∧ cond ⌊x⌋₊ ψ ∣ k := by
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := bad_datum x ι hx1 k r hk0 hkx hke hkℓ hr hr3 hrι χ hχ1 hχr
  refine ⟨ψ, ⟨h1, h2, h3, z, ?_⟩, h4⟩
  have hfe : (P.filter fun p : ℕ => ∏ ℓ ∈ supp ⌊x⌋₊ ψ, ψ ℓ (p : ZMod ℓ) ≠ z) =
      (P.filter fun p : ℕ => χ (p : ZMod k) ≠ z) := by
    apply Finset.filter_congr
    intro p hp
    obtain ⟨hpp, hpx⟩ := hP p hp
    have hkp : k < p := by exact_mod_cast hkx.trans_lt hpx
    rw [h5 p (Nat.coprime_of_lt_prime hk0.ne' hkp hpp)]
  rw [hfe]
  exact hz

private lemma count_bad {α : Type*} [DecidableEq α] (Bad : Finset ℕ) (g : ℕ → α) (q : α → ℕ) (x : ℝ)
    (hx : 0 < x) (h : ∀ k ∈ Bad, 0 < k ∧ (k : ℝ) ≤ x ∧ q (g k) ∣ k) :
    (Bad.card : ℝ) ≤ ∑ d ∈ Bad.image g, x / q d := by
  rw [Finset.card_eq_sum_card_image g Bad]
  push_cast
  apply Finset.sum_le_sum
  intro d hd
  obtain ⟨k₀, hk₀, rfl⟩ := Finset.mem_image.mp hd
  have hq0 : 0 < q (g k₀) := Nat.pos_of_dvd_of_pos (h k₀ hk₀).2.2 (h k₀ hk₀).1
  have hsub : Bad.filter (fun k => g k = g k₀) ⊆
      (Finset.range (⌊x⌋₊).succ).filter (fun k => k ≠ 0 ∧ q (g k₀) ∣ k) := by
    intro k hk
    rw [Finset.mem_filter] at hk ⊢
    obtain ⟨hkB, hkg⟩ := hk
    obtain ⟨hk0, hkx, hdvd⟩ := h k hkB
    rw [hkg] at hdvd
    exact ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hkx)), hk0.ne', hdvd⟩
  have h1 := Finset.card_le_card hsub
  rw [Nat.card_multiples'] at h1
  have hq0' : (0 : ℝ) < q (g k₀) := by exact_mod_cast hq0
  calc ((Bad.filter fun k => g k = g k₀).card : ℝ) ≤ ((⌊x⌋₊ / q (g k₀) : ℕ) : ℝ) := by exact_mod_cast h1
    _ ≤ (⌊x⌋₊ : ℝ) / q (g k₀) := Nat.cast_div_le
    _ ≤ x / q (g k₀) := div_le_div_of_nonneg_right (Nat.floor_le hx.le) hq0'.le

private lemma pigeon {α : Type*} [DecidableEq α] (𝔇 : Finset α) (fst : α → ℕ) (q : α → ℕ) (L ε x : ℝ)
    (hε : 0 < ε) (hL2 : 2 ≤ L) (hLε : 4 / ε ≤ L) (hxL : Real.log x = L) (hx : 0 < x)
    (hq : ∀ d ∈ 𝔇, 0 < q d ∧ (q d : ℝ) ≤ x ∧ (fst d : ℝ) ≤ L)
    (hsum : ε / L ^ 2 < ∑ d ∈ 𝔇, (1 : ℝ) / q d) :
    ∃ s j : ℕ, (2 : ℝ) ^ j / L ^ 5 ≤ ((𝔇.filter fun d => fst d = s ∧ Nat.log 2 (q d) = j).card : ℝ) := by
  have hL0 : 0 < L := by linarith
  obtain ⟨t, ht⟩ : ∃ t : Finset (ℕ × ℕ), t = (Finset.range (⌊L⌋₊ + 1)) ×ˢ (Finset.range (⌊2 * L⌋₊ + 1)) :=
    ⟨_, rfl⟩
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hmaps : ∀ d ∈ 𝔇, (fun d => (fst d, Nat.log 2 (q d))) d ∈ t := by
    intro d hd
    obtain ⟨hq0, hqx, hfst⟩ := hq d hd
    rw [ht, Finset.mem_product, Finset.mem_range, Finset.mem_range]
    refine ⟨Nat.lt_succ_of_le (Nat.le_floor hfst), ?_⟩
    have h2 : 2 ^ Nat.log 2 (q d) ≤ q d := Nat.pow_log_le_self 2 hq0.ne'
    have h3 : ((2 : ℝ) ^ Nat.log 2 (q d)) ≤ x := by
      have : ((2 ^ Nat.log 2 (q d) : ℕ) : ℝ) ≤ q d := by exact_mod_cast h2
      push_cast at this
      linarith
    have h4 := Real.log_le_log (by positivity) h3
    rw [Real.log_pow, hxL] at h4
    apply Nat.lt_succ_of_le
    apply Nat.le_floor
    have h5 : (0 : ℝ) ≤ (Nat.log 2 (q d) : ℝ) := by positivity
    nlinarith
  have htcard : (t.card : ℝ) ≤ 4 * L ^ 2 := by
    rw [ht, Finset.card_product, Finset.card_range, Finset.card_range]
    push_cast
    have h1 : (⌊L⌋₊ : ℝ) ≤ L := Nat.floor_le hL0.le
    have h2 : (⌊2 * L⌋₊ : ℝ) ≤ 2 * L := Nat.floor_le (by linarith)
    have h3 : ((⌊L⌋₊ : ℝ) + 1) * ((⌊2 * L⌋₊ : ℝ) + 1) ≤ (L + 1) * (2 * L + 1) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
    nlinarith
  have hb : t.card • (ε / (4 * L ^ 4)) ≤ ∑ d ∈ 𝔇, (1 : ℝ) / q d := by
    rw [nsmul_eq_mul]
    have : (t.card : ℝ) * (ε / (4 * L ^ 4)) ≤ ε / L ^ 2 := by
      calc (t.card : ℝ) * (ε / (4 * L ^ 4)) ≤ 4 * L ^ 2 * (ε / (4 * L ^ 4)) :=
            mul_le_mul_of_nonneg_right htcard (by positivity)
        _ = ε / L ^ 2 := by field_simp
    linarith
  obtain ⟨⟨s, j⟩, -, hsj⟩ := Finset.exists_le_sum_fiber_of_maps_to_of_nsmul_le_sum hmaps
    ⟨(0, 0), by rw [ht, Finset.mem_product]; exact ⟨Finset.mem_range.mpr (Nat.succ_pos _),
      Finset.mem_range.mpr (Nat.succ_pos _)⟩⟩ hb
  refine ⟨s, j, ?_⟩
  have hfeq : (𝔇.filter fun d => (fst d, Nat.log 2 (q d)) = (s, j)) =
      (𝔇.filter fun d => fst d = s ∧ Nat.log 2 (q d) = j) := by
    apply Finset.filter_congr
    intro d _
    exact Prod.ext_iff
  rw [hfeq] at hsj
  set 𝒞 := 𝔇.filter fun d => fst d = s ∧ Nat.log 2 (q d) = j with h𝒞
  have hX0 : (0 : ℝ) < 2 ^ j := by positivity
  have h1 : ∑ d ∈ 𝒞, (1 : ℝ) / q d ≤ ∑ d ∈ 𝒞, (1 / (2 : ℝ) ^ j) := by
    apply Finset.sum_le_sum
    intro d hd
    rw [h𝒞, Finset.mem_filter] at hd
    have hq0 := (hq d hd.1).1
    have h := Nat.pow_log_le_self 2 hq0.ne'
    rw [hd.2.2] at h
    have : (2 : ℝ) ^ j ≤ (q d : ℝ) := by exact_mod_cast h
    exact one_div_le_one_div_of_le hX0 this
  rw [Finset.sum_const, nsmul_eq_mul] at h1
  have h2 : ε / (4 * L ^ 4) ≤ 𝒞.card * (1 / (2 : ℝ) ^ j) := hsj.trans h1
  have hεL : 4 ≤ ε * L := by
    rw [div_le_iff₀ hε] at hLε
    linarith
  have h3 : (2 : ℝ) ^ j / L ^ 5 ≤ (2 : ℝ) ^ j * (ε / (4 * L ^ 4)) := by
    rw [div_le_iff₀ (by positivity)]
    have : (2 : ℝ) ^ j * (ε / (4 * L ^ 4)) * L ^ 5 = (2 : ℝ) ^ j * (ε * L) / 4 := by field_simp
    rw [this]
    nlinarith
  calc (2 : ℝ) ^ j / L ^ 5 ≤ (2 : ℝ) ^ j * (ε / (4 * L ^ 4)) := h3
    _ ≤ (2 : ℝ) ^ j * (𝒞.card * (1 / (2 : ℝ) ^ j)) := mul_le_mul_of_nonneg_left h2 hX0.le
    _ = 𝒞.card := by field_simp

private lemma card_le_floor (x ι : ℝ) (hx : 1 < x) (hι : 0 < ι) (T : Finset ℕ) (hT : ∀ ℓ ∈ T, x ^ ι < ℓ)
    (hne : T.Nonempty) (hprod : ((∏ ℓ ∈ T, ℓ : ℕ) : ℝ) ≤ x) : T.card ≤ ⌊1 / ι⌋₊ := by
  have hxι : 0 < x ^ ι := Real.rpow_pos_of_pos (by linarith) ι
  have h1 : (x ^ ι) ^ T.card < ((∏ ℓ ∈ T, ℓ : ℕ) : ℝ) := by
    push_cast
    rw [← Finset.prod_const]
    exact Finset.prod_lt_prod_of_nonempty (fun _ _ => hxι) hT hne
  have h2 : x ^ (ι * T.card) < x ^ (1 : ℝ) := by
    rw [Real.rpow_one, Real.rpow_mul (by linarith), Real.rpow_natCast]
    linarith
  have h3 : ι * T.card < 1 := (Real.rpow_lt_rpow_left_iff hx).mp h2
  apply Nat.le_floor
  rw [le_div_iff₀ hι]
  linarith

end P246nNC

namespace P246nNC

open Classical in
private lemma to_class (ι C ε x : ℝ) (hι : 0 < ι) (hε : 0 < ε) (hx1 : 1 < x) (hLε : 4 / ε ≤ Real.log x)
    (hL2 : 2 ≤ Real.log x) (hl1 : 1 ≤ Real.log (Real.log x))
    (hR1ι : Real.log x / Real.log (Real.log x) ^ 3 < x ^ ι) (P K : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x ^ C)
    (hK : ∀ k ∈ K, 0 < k ∧ (k : ℝ) ≤ x ∧ Even k ∧ ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ k / 2 → x ^ ι < ℓ)
    (hbad : ε * x / Real.log x ^ 2 < ((K.filter fun k => ∃ r : ℕ, r.Prime ∧ 3 ≤ r ∧
        (r : ℝ) < Real.log x / Real.log (Real.log x) ^ 3 ∧ ∃ χ : DirichletCharacter ℂ k, χ ≠ 1 ∧ χ ^ r = 1 ∧
        ∃ z : ℂ, Real.log x * ((P.filter fun p : ℕ => χ (p : ZMod k) ≠ z).card : ℝ) < P.card).card : ℝ)) :
    ∃ (s : ℕ) (X : ℝ) (𝒴 : Finset ((ℓ : ℕ) → DirichletCharacter ℂ ℓ)), s.Prime ∧ 3 ≤ s ∧
      (s : ℝ) < Real.log x / Real.log (Real.log x) ^ 3 ∧ x ^ ι ≤ 2 * X ∧ X ≤ x ∧
      X / Real.log x ^ 5 ≤ 𝒴.card ∧
      ∀ ψ ∈ 𝒴, Good x ι P s ψ ∧ (supp ⌊x⌋₊ ψ).card ≤ ⌊1 / ι⌋₊ ∧ ((cond ⌊x⌋₊ ψ : ℕ) : ℝ) < 2 * X := by
  have hx0 : 0 < x := by linarith
  have hL0 : 0 < Real.log x := by linarith
  have hR1L : Real.log x / Real.log (Real.log x) ^ 3 ≤ Real.log x :=
    div_le_self hL0.le (one_le_pow₀ hl1)
  generalize hBad : (K.filter fun k => ∃ r : ℕ, r.Prime ∧ 3 ≤ r ∧
        (r : ℝ) < Real.log x / Real.log (Real.log x) ^ 3 ∧ ∃ χ : DirichletCharacter ℂ k, χ ≠ 1 ∧ χ ^ r = 1 ∧
        ∃ z : ℂ, Real.log x * ((P.filter fun p : ℕ => χ (p : ZMod k) ≠ z).card : ℝ) < P.card) = Bad at hbad
  have hdat : ∀ k ∈ Bad, ∃ d : ℕ × ((ℓ : ℕ) → DirichletCharacter ℂ ℓ),
      d.1.Prime ∧ 3 ≤ d.1 ∧ (d.1 : ℝ) < Real.log x / Real.log (Real.log x) ^ 3 ∧
      Good x ι P d.1 d.2 ∧ cond ⌊x⌋₊ d.2 ∣ k ∧ 0 < k ∧ (k : ℝ) ≤ x := by
    intro k hk
    rw [← hBad, Finset.mem_filter] at hk
    obtain ⟨hkK, r, hr, hr3, hrR, χ, hχ1, hχr, z, hz⟩ := hk
    obtain ⟨hk0, hkx, hke, hkℓ⟩ := hK k hkK
    obtain ⟨ψ, hψ, hdvd⟩ := datum_of_bad x ι hx1 P (fun p hp => ⟨(hP p hp).1, (hP p hp).2.1⟩) k hk0 hkx
      hke hkℓ r hr hr3 (hrR.trans hR1ι) χ hχ1 hχr z hz
    exact ⟨(r, ψ), hr, hr3, hrR, hψ, hdvd, hk0, hkx⟩
  choose! g hg using hdat
  have hcount := count_bad Bad g (fun d => cond ⌊x⌋₊ d.2) x hx0
    (fun k hk => ⟨(hg k hk).2.2.2.2.2.1, (hg k hk).2.2.2.2.2.2, (hg k hk).2.2.2.2.1⟩)
  have hsum : ε / Real.log x ^ 2 < ∑ d ∈ Bad.image g, (1 : ℝ) / (cond ⌊x⌋₊ d.2 : ℕ) := by
    have h1 : ε * x / Real.log x ^ 2 < ∑ d ∈ Bad.image g, x / (cond ⌊x⌋₊ d.2 : ℕ) := hbad.trans_le hcount
    have h2 : ∑ d ∈ Bad.image g, x / ((cond ⌊x⌋₊ d.2 : ℕ) : ℝ) =
        x * ∑ d ∈ Bad.image g, (1 : ℝ) / (cond ⌊x⌋₊ d.2 : ℕ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      ring
    rw [h2, show ε * x / Real.log x ^ 2 = x * (ε / Real.log x ^ 2) by ring] at h1
    exact lt_of_mul_lt_mul_left h1 hx0.le
  have hq : ∀ d ∈ Bad.image g, 0 < cond ⌊x⌋₊ d.2 ∧ ((cond ⌊x⌋₊ d.2 : ℕ) : ℝ) ≤ x ∧
      (d.1 : ℝ) ≤ Real.log x := by
    intro d hd
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨-, -, hrR, -, hdvd, hk0, hkx⟩ := hg k hk
    refine ⟨Nat.pos_of_dvd_of_pos hdvd hk0, ?_, hrR.le.trans hR1L⟩
    exact le_trans (by exact_mod_cast Nat.le_of_dvd hk0 hdvd) hkx
  obtain ⟨s, j, hsj⟩ := pigeon (Bad.image g) Prod.fst (fun d => cond ⌊x⌋₊ d.2) (Real.log x) ε x hε hL2
    hLε rfl hx0 hq hsum
  set 𝒞 := (Bad.image g).filter fun d => d.1 = s ∧ Nat.log 2 (cond ⌊x⌋₊ d.2) = j with h𝒞
  have hCp : ∀ d ∈ 𝒞, d.1 = s ∧ Good x ι P s d.2 ∧ 2 ^ j ≤ cond ⌊x⌋₊ d.2 ∧ cond ⌊x⌋₊ d.2 < 2 ^ (j + 1) ∧
      ((cond ⌊x⌋₊ d.2 : ℕ) : ℝ) ≤ x ∧ (s : ℝ) < Real.log x / Real.log (Real.log x) ^ 3 ∧ s.Prime ∧ 3 ≤ s := by
    intro d hd
    rw [h𝒞, Finset.mem_filter] at hd
    obtain ⟨hd𝔇, hds, hdj⟩ := hd
    obtain ⟨hq0, hqx, -⟩ := hq d hd𝔇
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hd𝔇
    obtain ⟨hr, hr3, hrR, hgood, -, -, -⟩ := hg k hk
    rw [hds] at hr hr3 hrR hgood
    refine ⟨hds, hgood, ?_, ?_, hqx, hrR, hr, hr3⟩
    · rw [← hdj]; exact Nat.pow_log_le_self 2 hq0.ne'
    · rw [← hdj]; exact Nat.lt_pow_succ_log_self (by norm_num) _
  have hCpos : (0 : ℝ) < 𝒞.card := lt_of_lt_of_le (by positivity) hsj
  obtain ⟨d₀, hd₀⟩ := Finset.card_pos.mp (by exact_mod_cast hCpos)
  obtain ⟨-, hgood₀, hq1, hq2, hqx, hsR, hs, hs3⟩ := hCp d₀ hd₀
  have hinj : Set.InjOn Prod.snd (𝒞 : Set (ℕ × ((ℓ : ℕ) → DirichletCharacter ℂ ℓ))) := by
    intro d hd d' hd' h
    exact Prod.ext ((hCp d hd).1.trans (hCp d' hd').1.symm) h
  refine ⟨s, (2 : ℝ) ^ j, 𝒞.image Prod.snd, hs, hs3, hsR, ?_, ?_, ?_, ?_⟩
  · obtain ⟨ℓ, hℓ⟩ := hgood₀.2.2.1
    have h1 := (hgood₀.1 ℓ hℓ).2.1
    have h2 : ℓ ≤ cond ⌊x⌋₊ d₀.2 := Nat.le_of_dvd (by omega) (Finset.dvd_prod_of_mem _ hℓ)
    have h3 : ((cond ⌊x⌋₊ d₀.2 : ℕ) : ℝ) < 2 * 2 ^ j := by
      have : ((cond ⌊x⌋₊ d₀.2 : ℕ) : ℝ) < ((2 ^ (j + 1) : ℕ) : ℝ) := by exact_mod_cast hq2
      push_cast at this
      linarith [pow_succ (2 : ℝ) j]
    have h4 : (ℓ : ℝ) ≤ cond ⌊x⌋₊ d₀.2 := by exact_mod_cast h2
    linarith
  · have : ((2 ^ j : ℕ) : ℝ) ≤ cond ⌊x⌋₊ d₀.2 := by exact_mod_cast hq1
    push_cast at this
    linarith
  · rw [Finset.card_image_of_injOn hinj]
    exact hsj
  · intro ψ hψ
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hψ
    obtain ⟨-, hgood, -, hq2', hqx', -, -, -⟩ := hCp d hd
    refine ⟨hgood, ?_, ?_⟩
    · exact card_le_floor x ι hx1 hι _ (fun ℓ hℓ => (hgood.1 ℓ hℓ).2.1) hgood.2.2.1 hqx'
    · have : ((cond ⌊x⌋₊ d.2 : ℕ) : ℝ) < ((2 ^ (j + 1) : ℕ) : ℝ) := by exact_mod_cast hq2'
      push_cast at this
      linarith [pow_succ (2 : ℝ) j]

end P246nNC

namespace P246nNC

open Classical in
private lemma final (ι c C A₀ c₀ x X : ℝ) (s n : ℕ) (P : Finset ℕ)
    (𝒴 : Finset ((ℓ : ℕ) → DirichletCharacter ℂ ℓ)) (hι : 0 < ι) (hC : 1 < C) (hA₀ : 0 < A₀)
    (hOD : ∀ s p p' : ℕ, s.Prime → 3 ≤ s → p.Prime → p'.Prime → p ≠ p' → p ≠ s → p' ≠ s → ∀ Q : ℝ, 16 ≤ Q →
      |∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (if Squarefree q then
          ∏ ℓ ∈ q.primeFactors, ((Nat.card {z : ZMod ℓ // z ^ s = ((p * p' ^ (s - 1) : ℕ) : ZMod ℓ)} : ℝ) - 1)
          else 0)| ≤
        Q * Real.exp (A₀ * (s + 1) * Real.log (s + Real.log Q + Real.log (p * p'))) *
          (Real.exp (-c₀ * Real.sqrt (Real.log Q)) + (p * p' : ℝ) * Q ^ (-1 / ((s : ℝ) + 1)) +
            Q ^ (-1 / (2 * ((s : ℝ) + 1)))))
    (hx1 : 1 < x) (hL2 : 2 ≤ Real.log x) (hl1 : 1 ≤ Real.log (Real.log x))
    (hwι : 4 * (⌊1 / ι⌋₊ : ℝ) * Real.log x ^ (⌊1 / ι⌋₊ + 6) ≤ x ^ ι)
    (hP : ∀ p ∈ P, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x ^ C) (hPc : x ^ c ≤ (P.card : ℝ))
    (hs : s.Prime) (hs3 : 3 ≤ s) (hsR : (s : ℝ) < Real.log x / Real.log (Real.log x) ^ 3)
    (hX1 : x ^ ι ≤ 2 * X) (hn0 : 0 < n) (hn4 : 4 * (n : ℝ) ≤ Real.log x) (hQ16 : 16 ≤ (2 * X) ^ n)
    (hB : (4 * Real.log x ^ 5) ^ n * (n : ℝ) ^ (n * ⌊1 / ι⌋₊) *
          (4 * (1 + Real.log ((2 * X) ^ n)) ^ (s - 1) / x ^ c +
            4 * Real.exp (A₀ * (s + 1) * Real.log (s + Real.log ((2 * X) ^ n) + 2 * C * Real.log x)) *
              (Real.exp (-c₀ * Real.sqrt (Real.log ((2 * X) ^ n))) +
                x ^ (2 * C) * ((2 * X) ^ n) ^ (-1 / ((s : ℝ) + 1)) +
                ((2 * X) ^ n) ^ (-1 / (2 * ((s : ℝ) + 1))))) < 1)
    (h𝒴c : X / Real.log x ^ 5 ≤ 𝒴.card)
    (h𝒴 : ∀ ψ ∈ 𝒴, Good x ι P s ψ ∧ (supp ⌊x⌋₊ ψ).card ≤ ⌊1 / ι⌋₊ ∧ ((cond ⌊x⌋₊ ψ : ℕ) : ℝ) < 2 * X) :
    False := by
  have hx0 : 0 < x := by linarith
  have hL0 : 0 < Real.log x := by linarith
  have hR1L : Real.log x / Real.log (Real.log x) ^ 3 ≤ Real.log x :=
    div_le_self hL0.le (one_le_pow₀ hl1)
  have hLx : Real.log x < x := by
    have := Real.log_le_sub_one_of_pos hx0
    linarith
  have hxι0 : 0 < x ^ ι := Real.rpow_pos_of_pos hx0 ι
  have hX0 : 0 < X := by linarith
  have hsL : (s : ℝ) ≤ Real.log x := hsR.le.trans hR1L
  have hnL : (n : ℝ) ≤ Real.log x := by linarith
  generalize hw : ⌊1 / ι⌋₊ = w at hwι hB h𝒴
  generalize hL : Real.log x = L at *
  -- the hypothesis on crossings, from `data_count`
  have hcross : ∀ ℓ₀ : ℕ, 2 * n * w * (𝒴.filter fun ψ => ℓ₀ ∈ supp ⌊x⌋₊ ψ).card ≤ 𝒴.card := by
    intro ℓ₀
    have hdc := p246n_data_count s w hs.pos (x ^ ι) (2 * X) hxι0 (by linarith) ℓ₀ (supp ⌊x⌋₊) 𝒴
      (fun ψ hψ => ⟨fun ℓ hℓ => (h𝒴 ψ hψ).1.1 ℓ hℓ, (h𝒴 ψ hψ).1.2.1, (h𝒴 ψ hψ).2.1, (h𝒴 ψ hψ).2.2⟩)
    have h1 : (s : ℝ) ^ w ≤ L ^ w := pow_le_pow_left₀ (by positivity) hsL w
    have e1 : (2 * n * w : ℝ) * ((s : ℝ) ^ w * (2 * X / x ^ ι)) ≤
        (2 * L * w) * (L ^ w * (2 * X / x ^ ι)) := by gcongr
    have e2 : (2 * L * w : ℝ) * (L ^ w * (2 * X / x ^ ι)) = (4 * w * L ^ (w + 6)) * X / (x ^ ι * L ^ 5) := by
      field_simp
      ring
    have e3 : (4 * w * L ^ (w + 6)) * X / (x ^ ι * L ^ 5) ≤ x ^ ι * X / (x ^ ι * L ^ 5) := by
      gcongr
    have e4 : x ^ ι * X / (x ^ ι * L ^ 5) = X / L ^ 5 := by
      field_simp
    have : ((2 * n * w * (𝒴.filter fun ψ => ℓ₀ ∈ supp ⌊x⌋₊ ψ).card : ℕ) : ℝ) ≤ 𝒴.card := by
      push_cast
      calc (2 * n * w : ℝ) * ((𝒴.filter fun ψ => ℓ₀ ∈ supp ⌊x⌋₊ ψ).card : ℝ)
          ≤ (2 * n * w : ℝ) * ((s : ℝ) ^ w * (2 * X / x ^ ι)) := by gcongr
        _ ≤ X / L ^ 5 := by linarith
        _ ≤ 𝒴.card := h𝒴c
    exact_mod_cast this
  -- amplification
  obtain ⟨Z, hZcard, hZ⟩ := p246n_amplify s n w hn0 X L hn4 P (supp ⌊x⌋₊) 𝒴 (fun ψ hψ => by
      obtain ⟨⟨hsupp, hoff, -, hconc⟩, hcard, hprod⟩ := h𝒴 ψ hψ
      refine ⟨fun ℓ hℓ => ⟨(hsupp ℓ hℓ).1, (mem_supp.mp hℓ).2, (hsupp ℓ hℓ).2.2, fun p hp hdvd => ?_⟩,
        hoff, hcard, hprod, by rwa [hL] at hconc⟩
      have hℓx : (ℓ : ℝ) ≤ x := le_trans (by exact_mod_cast (mem_supp.mp hℓ).1) (Nat.floor_le hx0.le)
      obtain ⟨hpp, hpx, -⟩ := hP p hp
      have := (Nat.prime_dvd_prime_iff_eq (hsupp ℓ hℓ).1 hpp).mp hdvd
      subst this
      linarith) hcross
  -- the large sieve
  have hsieve := p246n_sieve s hs.pos P ((2 * X) ^ n) Z hZ
  have htau := p246n_tau_sum (s - 1) ((2 * X) ^ n) (by linarith)
  generalize hQ : (2 * X) ^ n = Q at *
  have hQ1 : 1 < Q := by linarith
  have hlogQ : 0 < Real.log Q := Real.log_pos hQ1
  generalize hE : Real.exp (A₀ * (s + 1) * Real.log (s + Real.log Q + 2 * C * L)) = E at hB
  generalize hΦ : Real.exp (-c₀ * Real.sqrt (Real.log Q)) + x ^ (2 * C) * Q ^ (-1 / ((s : ℝ) + 1)) +
    Q ^ (-1 / (2 * ((s : ℝ) + 1))) = Φ at hB
  have hE0 : 0 < E := by rw [← hE]; exact Real.exp_pos _
  have hΦ0 : 0 ≤ Φ := by rw [← hΦ]; positivity
  have hpair : ∀ p ∈ P, ∀ p' ∈ P.erase p, |∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (if Squarefree q then
          ∏ ℓ ∈ q.primeFactors, ((Nat.card {z : ZMod ℓ // z ^ s = ((p * p' ^ (s - 1) : ℕ) : ZMod ℓ)} : ℝ) - 1)
          else 0)| ≤ Q * E * Φ := by
    intro p hp p' hp'
    obtain ⟨hne, hp'P⟩ := Finset.mem_erase.mp hp'
    obtain ⟨hpp, hpx, hpC⟩ := hP p hp
    obtain ⟨hpp', hpx', hpC'⟩ := hP p' hp'P
    have hsx : (s : ℝ) < x := by linarith
    have hps : p ≠ s := by
      rintro rfl
      linarith
    have hp's : p' ≠ s := by
      rintro rfl
      linarith
    refine (hOD s p p' hs hs3 hpp hpp' (Ne.symm hne) hps hp's Q (by linarith)).trans ?_
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpp.one_lt.le
    have hp1' : (1 : ℝ) ≤ p' := by exact_mod_cast hpp'.one_lt.le
    have hppx : (p : ℝ) * p' ≤ x ^ (2 * C) := by
      rw [show 2 * C = C + C by ring, Real.rpow_add hx0]
      exact mul_le_mul hpC hpC' (by linarith) (Real.rpow_pos_of_pos hx0 C).le
    have hlogpp : Real.log ((p : ℝ) * p') ≤ 2 * C * L := by
      calc Real.log ((p : ℝ) * p') ≤ Real.log (x ^ (2 * C)) := Real.log_le_log (by positivity) hppx
        _ = 2 * C * L := by rw [Real.log_rpow hx0, hL]
    have hlogpp0 : 0 ≤ Real.log ((p : ℝ) * p') := Real.log_nonneg (by nlinarith)
    have h1 : Real.log ((s : ℝ) + Real.log Q + Real.log ((p : ℝ) * p')) ≤
        Real.log ((s : ℝ) + Real.log Q + 2 * C * L) :=
      Real.log_le_log (by positivity) (by linarith)
    have h2 : Real.exp (A₀ * (s + 1) * Real.log ((s : ℝ) + Real.log Q + Real.log ((p : ℝ) * p'))) ≤ E := by
      rw [← hE]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h1 (by positivity))
    have h3 : (p * p' : ℝ) * Q ^ (-1 / ((s : ℝ) + 1)) ≤ x ^ (2 * C) * Q ^ (-1 / ((s : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_right hppx (Real.rpow_nonneg (by linarith) _)
    have h4 : Real.exp (-c₀ * Real.sqrt (Real.log Q)) + (p * p' : ℝ) * Q ^ (-1 / ((s : ℝ) + 1)) +
        Q ^ (-1 / (2 * ((s : ℝ) + 1))) ≤ Φ := by
      rw [← hΦ]
      linarith
    have h5 : 0 ≤ Real.exp (-c₀ * Real.sqrt (Real.log Q)) + (p * p' : ℝ) * Q ^ (-1 / ((s : ℝ) + 1)) +
        Q ^ (-1 / (2 * ((s : ℝ) + 1))) := by positivity
    exact mul_le_mul (mul_le_mul_of_nonneg_left h2 (by linarith)) h4 h5 (by positivity)
  have hN : (0 : ℝ) < P.card := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 c) hPc
  have hpairs : ∑ p ∈ P, ∑ p' ∈ P.erase p, |∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (if Squarefree q then
          ∏ ℓ ∈ q.primeFactors, ((Nat.card {z : ZMod ℓ // z ^ s = ((p * p' ^ (s - 1) : ℕ) : ZMod ℓ)} : ℝ) - 1)
          else 0)| ≤ (P.card : ℝ) ^ 2 * (Q * E * Φ) := by
    calc _ ≤ ∑ p ∈ P, ∑ p' ∈ P.erase p, Q * E * Φ :=
          Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun p' hp' => hpair p hp p' hp'
      _ ≤ ∑ p ∈ P, (P.card : ℝ) * (Q * E * Φ) := by
        apply Finset.sum_le_sum
        intro p _
        rw [Finset.sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast Finset.card_erase_le
      _ = (P.card : ℝ) ^ 2 * (Q * E * Φ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
  have hZlow : Q ≤ (4 * L ^ 5) ^ n * (n : ℝ) ^ (n * w) * Z.card := by
    have h1 : (X / L ^ 5 / 2) ^ n ≤ ((𝒴.card : ℝ) / 2) ^ n := by
      gcongr
    have h2 : (X / L ^ 5 / 2) ^ n * (4 * L ^ 5) ^ n = Q := by
      rw [← hQ, ← mul_pow]
      congr 1
      field_simp
      ring
    calc Q = (X / L ^ 5 / 2) ^ n * (4 * L ^ 5) ^ n := h2.symm
      _ ≤ ((Z.card : ℝ) * (n : ℝ) ^ (n * w)) * (4 * L ^ 5) ^ n := by
          gcongr
          exact h1.trans hZcard
      _ = (4 * L ^ 5) ^ n * (n : ℝ) ^ (n * w) * Z.card := by ring
  generalize hM : (4 * L ^ 5) ^ n * (n : ℝ) ^ (n * w) = M at hB hZlow
  have hM0 : 0 ≤ M := by rw [← hM]; positivity
  have hsv : (Z.card : ℝ) * (P.card : ℝ) ^ 2 ≤
      4 * ((P.card : ℝ) * (Q * (1 + Real.log Q) ^ (s - 1)) + (P.card : ℝ) ^ 2 * (Q * E * Φ)) := by
    refine hsieve.trans ?_
    gcongr
  generalize hN' : (P.card : ℝ) = N at hN hsv hPc
  have hxc : 0 < x ^ c := Real.rpow_pos_of_pos hx0 c
  have hdiv : 4 * (1 + Real.log Q) ^ (s - 1) / N ≤ 4 * (1 + Real.log Q) ^ (s - 1) / x ^ c :=
    div_le_div_of_nonneg_left (by positivity) hxc hPc
  have key : Q * N ^ 2 ≤ Q * N ^ 2 * (M * (4 * (1 + Real.log Q) ^ (s - 1) / x ^ c + 4 * E * Φ)) := by
    calc Q * N ^ 2 ≤ M * Z.card * N ^ 2 := by gcongr
      _ = M * (Z.card * N ^ 2) := by ring
      _ ≤ M * (4 * (N * (Q * (1 + Real.log Q) ^ (s - 1)) + N ^ 2 * (Q * E * Φ))) := by gcongr
      _ = Q * N ^ 2 * (M * (4 * (1 + Real.log Q) ^ (s - 1) / N + 4 * E * Φ)) := by
          field_simp
      _ ≤ Q * N ^ 2 * (M * (4 * (1 + Real.log Q) ^ (s - 1) / x ^ c + 4 * E * Φ)) := by gcongr
  have hpos : 0 < Q * N ^ 2 := by positivity
  have := mul_lt_mul_of_pos_left hB hpos
  linarith

end P246nNC

end LarsenShiftedCarmichael

open LarsenShiftedCarmichael LarsenShiftedCarmichael.P246nNC in
open Classical in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246f_ncsmall (ι c C : ℝ) (hι : 0 < ι) (hc : 0 < c) :
    ∀ ε > 0, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ P K : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x ^ C) → x ^ c ≤ (P.card : ℝ) →
      (∀ k ∈ K, 0 < k ∧ (k : ℝ) ≤ x ∧ Even k ∧ ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ k / 2 → x ^ ι < ℓ) →
      ((K.filter fun k => ∃ r : ℕ, r.Prime ∧ 3 ≤ r ∧ (r : ℝ) < Real.log x / Real.log (Real.log x) ^ 3 ∧
          ∃ χ : DirichletCharacter ℂ k, χ ≠ 1 ∧ χ ^ r = 1 ∧ ∃ z : ℂ,
            Real.log x * ((P.filter fun p : ℕ => χ (p : ZMod k) ≠ z).card : ℝ) < P.card).card : ℝ) ≤
        ε * x / Real.log x ^ 2 := by
  intro ε hε
  by_cases hC : 1 < C
  swap
  · refine ⟨2, fun x hx P K hP hPc _ => ?_⟩
    exfalso
    have hP0 : P = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      obtain ⟨-, h1, h2⟩ := hP p hp
      have : x ^ C ≤ x := by
        calc x ^ C ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (not_lt.mp hC)
          _ = x := Real.rpow_one x
      linarith
    rw [hP0, Finset.card_empty, Nat.cast_zero] at hPc
    have : 0 < x ^ c := Real.rpow_pos_of_pos (by linarith) c
    linarith
  obtain ⟨A₀, c₀, hA₀, hc₀, hOD⟩ := p246n_offdiag
  obtain ⟨x₀, hx₀⟩ := p246n_window ι c C A₀ c₀ ε hι hc hC hA₀ hc₀ hε
  refine ⟨x₀, fun x hx P K hP hPc hK => ?_⟩
  obtain ⟨hx1, hLε, hL2, hl1, hR1ι, hwι, hmain⟩ := hx₀ x hx
  by_contra hbad
  push_neg at hbad
  obtain ⟨s, X, 𝒴, hs, hs3, hsR, hX1, hX2, h𝒴c, h𝒴⟩ :=
    to_class ι C ε x hι hε hx1 hLε hL2 hl1 hR1ι P K hP hK hbad
  have hlog2X : 0 < Real.log (2 * X) := Real.log_pos (by linarith [Real.one_lt_rpow hx1 hι])
  have hL0 : 0 < Real.log x := by linarith
  have harg : 0 ≤ 3 * C * (s + 1) * Real.log x / Real.log (2 * X) := by
    apply div_nonneg _ hlog2X.le
    have : (0 : ℝ) < s + 1 := by positivity
    have : (0 : ℝ) < C := by linarith
    positivity
  have hn1 : 3 * C * (s + 1) * Real.log x ≤ (⌈3 * C * (s + 1) * Real.log x / Real.log (2 * X)⌉₊ : ℝ) *
      Real.log (2 * X) := by
    have := Nat.le_ceil (3 * C * (s + 1) * Real.log x / Real.log (2 * X))
    rwa [div_le_iff₀ hlog2X] at this
  have hn2 : (⌈3 * C * (s + 1) * Real.log x / Real.log (2 * X)⌉₊ : ℝ) * Real.log (2 * X) ≤
      3 * C * (s + 1) * Real.log x + Real.log (2 * X) := by
    have h := (mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one harg) hlog2X).le
    rwa [add_mul, div_mul_cancel₀ _ hlog2X.ne', one_mul] at h
  obtain ⟨hn4, hQ16, hB⟩ := hmain s hs3 hsR X hX1 hX2 _ hn1 hn2
  have hn0 : 0 < ⌈3 * C * (s + 1) * Real.log x / Real.log (2 * X)⌉₊ := by
    rcases Nat.eq_zero_or_pos ⌈3 * C * (s + 1) * Real.log x / Real.log (2 * X)⌉₊ with h | h
    · exfalso
      rw [h, Nat.cast_zero, zero_mul] at hn1
      have : (0 : ℝ) < s + 1 := by positivity
      have : (0 : ℝ) < C := by linarith
      have : 0 < 3 * C * (s + 1) * Real.log x := by positivity
      linarith
    · exact h
  exact final ι c C A₀ c₀ x X s _ P 𝒴 hι hC hA₀ hOD hx1 hL2 hl1 hwι hP hPc hs hs3 hsR hX1 hn0 hn4 hQ16 hB
    h𝒴c h𝒴
