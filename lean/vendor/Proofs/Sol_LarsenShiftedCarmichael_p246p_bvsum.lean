/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246p_bvsum`, Prove2Me theorem 06086c49-f0d4-521d-a40a-14946fb70f46
  https://prove2.me/theorems/06086c49-f0d4-521d-a40a-14946fb70f46
Submission bff6b027-aed7-4a09-b52c-c0774beef8a0 by vincentmele,
  submitted 2026-12-29 18:27 UTC, accepted 2026-12-29 18:28 UTC.
Statement by vincentmele, published 2026-12-29 18:23 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-29 18:28 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246p_bvsum`;
  11 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_ABCarmichael_bombieri_vinogradov

/-!
The remainders of the sieve on `{(p - a)/2 : p ∈ [n, 2n) prime, p ≡ c (mod N)}` with density
`ν(2) = 1/2`, `ν(q) = 1/(q - 1)`: their sum over squarefree `d < D ≤ n^{1/10}` prime to `N` is at most
`n / log³ n` for large `n`, by the Bombieri–Vinogradov theorem `ABCarmichael.bombieri_vinogradov`.
-/

open Finset Real Filter

namespace LarsenShiftedCarmichael.P246pBV

open LarsenShiftedCarmichael

private theorem half_eq (a : ℤ) (ha : a = 1 ∨ a = -1) (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) :
    2 * (halfShift a p : ℤ) + a = p := by
  have hodd : Odd p := hp.eq_two_or_odd'.resolve_left (by omega)
  obtain ⟨k, hk⟩ := hodd
  unfold halfShift
  rcases ha with rfl | rfl
  · have : ((p : ℤ) - 1) / 2 = k := by rw [hk]; push_cast; omega
    rw [this, Int.toNat_of_nonneg (by positivity), hk]; push_cast; ring
  · have : ((p : ℤ) - -1) / 2 = k + 1 := by rw [hk]; push_cast; omega
    rw [this, Int.toNat_of_nonneg (by positivity), hk]; push_cast; ring

/-- `d* = 2d` for even `d`, `d* = d` for odd `d`. -/
private def dstar (d : ℕ) : ℕ := if Even d then 2 * d else d

private theorem dstar_pos {d : ℕ} (hd : 0 < d) : 0 < dstar d := by
  unfold dstar; split_ifs <;> omega

private theorem dstar_le (d : ℕ) : dstar d ≤ 2 * d := by
  unfold dstar; split_ifs <;> omega

private theorem dstar_inj {d d' : ℕ} (h : dstar d = dstar d') : d = d' := by
  unfold dstar at h
  split_ifs at h with h1 h2 h2
  · omega
  · exfalso; apply h2; rw [← h]; exact even_two_mul d
  · exfalso; apply h1; rw [h]; exact even_two_mul d'
  · exact h

/-- `d ∣ (p - a)/2` iff `d* ∣ p - a`. -/
private theorem dvd_half_iff (d m : ℕ) (hd : Squarefree d) :
    d ∣ m ↔ (dstar d : ℤ) ∣ 2 * (m : ℤ) := by
  unfold dstar
  split_ifs with he
  · push_cast
    rw [mul_dvd_mul_iff_left (by norm_num)]
    exact Int.natCast_dvd_natCast.symm
  · have hodd : Odd d := Nat.not_even_iff_odd.1 he
    have hc : IsCoprime (d : ℤ) 2 := by
      have : IsCoprime (d : ℤ) ((2 : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.2 (Nat.coprime_two_right.2 hodd)
      exact_mod_cast this
    constructor
    · intro h; exact Dvd.dvd.mul_left (Int.natCast_dvd_natCast.2 h) 2
    · intro h; exact Int.natCast_dvd_natCast.1 (hc.dvd_of_dvd_mul_left h)

/-- `∏_{q ∣ d} ν(q) = 1/φ(d*)` for squarefree `d`. -/
private theorem prod_nu (d : ℕ) (hd : Squarefree d) :
    ∏ q ∈ d.primeFactors, (if q = 2 then (1 / 2 : ℝ) else 1 / ((q : ℝ) - 1)) =
      1 / (Nat.totient (dstar d) : ℝ) := by
  have hd0 : d ≠ 0 := hd.ne_zero
  have hsplit : ∀ q ∈ d.primeFactors, (if q = 2 then (1 / 2 : ℝ) else 1 / ((q : ℝ) - 1)) =
      (if q = 2 then (1 / 2 : ℝ) else 1) * (1 / ((q : ℝ) - 1)) := by
    intro q _
    split_ifs with h
    · subst h; norm_num
    · ring
  rw [prod_congr rfl hsplit, prod_mul_distrib, prod_ite_eq']
  -- `φ(d) = ∏ (q - 1)`
  have htot := Nat.totient_mul_prod_primeFactors d
  rw [Nat.prod_primeFactors_of_squarefree hd] at htot
  have hφ : Nat.totient d = ∏ q ∈ d.primeFactors, (q - 1) := by
    have := Nat.pos_of_ne_zero hd0
    exact Nat.eq_of_mul_eq_mul_left this (by rw [mul_comm]; exact htot)
  have hφr : (Nat.totient d : ℝ) = ∏ q ∈ d.primeFactors, ((q : ℝ) - 1) := by
    rw [hφ]; push_cast
    apply prod_congr rfl
    intro q hq
    rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hq).one_le]; simp
  have hprod1 : ∏ q ∈ d.primeFactors, (1 / ((q : ℝ) - 1)) = 1 / (Nat.totient d : ℝ) := by
    rw [hφr, prod_div_distrib, prod_const_one]
  rw [hprod1]
  unfold dstar
  by_cases he : Even d
  · have h2 : 2 ∈ d.primeFactors := Nat.mem_primeFactors.2 ⟨Nat.prime_two, even_iff_two_dvd.1 he, hd0⟩
    rw [if_pos h2, if_pos he, Nat.totient_mul_of_prime_of_dvd Nat.prime_two (even_iff_two_dvd.1 he)]
    push_cast; field_simp
  · have h2 : 2 ∉ d.primeFactors := by
      intro h; exact he (even_iff_two_dvd.2 (Nat.dvd_of_mem_primeFactors h))
    rw [if_neg h2, if_neg he, one_mul]

/-- A residue modulo `n` as a natural number, coprime to `n` when `x` is. -/
private theorem nat_residue (x : ℤ) (n : ℕ) (hn : 0 < n) (hx : IsCoprime x n) :
    ∃ r : ℕ, ((r : ℤ) ≡ x [ZMOD n]) ∧ Nat.Coprime r n := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  refine ⟨(x % n).toNat, ?_, ?_⟩
  · rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hn'.ne')]; exact Int.mod_modEq x n
  · rw [← Nat.isCoprime_iff_coprime, Int.toNat_of_nonneg (Int.emod_nonneg _ hn'.ne')]
    have e : x % n = x + (n : ℤ) * (-(x / n)) := by rw [Int.emod_def]; ring
    rw [e]; exact hx.add_mul_left_left _

/-- The residue class of `p` modulo `N d*` that encodes `p ≡ c (mod N)` and `d ∣ (p - a)/2`. -/
private theorem crt_class (a c : ℤ) (ha : a = 1 ∨ a = -1) (N : ℕ) (hN : 0 < N) (hc : Int.gcd c N = 1)
    (hN2 : ¬ 2 ∣ N) (d : ℕ) :
    ∃ R : ℕ, (Squarefree d → Nat.Coprime d N →
      Nat.Coprime R (N * dstar d) ∧ ∀ p : ℕ, p.Prime → 3 ≤ p →
        (((p : ℤ) ≡ c [ZMOD N] ∧ d ∣ halfShift a p) ↔ p ≡ R [MOD N * dstar d])) := by
  by_cases hd : Squarefree d ∧ Nat.Coprime d N
  swap
  · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hd⟩
  obtain ⟨hdsq, hdN⟩ := hd
  have hd0 : 0 < d := Nat.pos_of_ne_zero hdsq.ne_zero
  have hds : 0 < dstar d := dstar_pos hd0
  have hcopN : Nat.Coprime N (dstar d) := by
    unfold dstar
    split_ifs
    · exact Nat.Coprime.mul_right ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hN2).symm hdN.symm
    · exact hdN.symm
  obtain ⟨cN, hcN, hcNc⟩ := nat_residue c N hN (Int.isCoprime_iff_gcd_eq_one.2 hc)
  have haunit : IsCoprime a (dstar d : ℤ) := by
    rcases ha with rfl | rfl
    · exact isCoprime_one_left
    · exact isCoprime_one_left.neg_left
  obtain ⟨aD, haD, haDc⟩ := nat_residue a (dstar d) hds haunit
  set R := (Nat.chineseRemainder hcopN cN aD : ℕ) with hR
  have hR1 : R ≡ cN [MOD N] := (Nat.chineseRemainder hcopN cN aD).2.1
  have hR2 : R ≡ aD [MOD dstar d] := (Nat.chineseRemainder hcopN cN aD).2.2
  refine ⟨R, fun _ _ => ⟨?_, ?_⟩⟩
  · apply Nat.Coprime.mul_right
    · unfold Nat.Coprime; rw [Nat.ModEq.gcd_eq hR1]; exact hcNc
    · unfold Nat.Coprime; rw [Nat.ModEq.gcd_eq hR2]; exact haDc
  · intro p hp hp3
    have he := half_eq a ha p hp hp3
    have h1 : ((p : ℤ) ≡ c [ZMOD N]) ↔ p ≡ cN [MOD N] := by
      rw [← Int.natCast_modEq_iff]
      exact ⟨fun h => h.trans hcN.symm, fun h => h.trans hcN⟩
    have h2 : d ∣ halfShift a p ↔ p ≡ aD [MOD dstar d] := by
      rw [dvd_half_iff d _ hdsq, ← Int.natCast_modEq_iff]
      have e : 2 * (halfShift a p : ℤ) = (p : ℤ) - a := by linarith
      rw [e]
      constructor
      · intro h
        have : a ≡ (p : ℤ) [ZMOD dstar d] := Int.modEq_iff_dvd.2 h
        exact this.symm.trans haD.symm
      · intro h
        exact Int.modEq_iff_dvd.1 (haD.symm.trans h.symm)
    rw [h1, h2, ← Nat.modEq_and_modEq_iff_modEq_mul hcopN]
    exact ⟨fun ⟨u, v⟩ => ⟨u.trans hR1.symm, v.trans hR2.symm⟩,
      fun ⟨u, v⟩ => ⟨u.trans hR1, v.trans hR2⟩⟩

private theorem two_coprime (a c : ℤ) (ha : a = 1 ∨ a = -1) (N : ℕ) (hc : Int.gcd c N = 1)
    (hca : Int.gcd (c - a) N = 1) : ¬ 2 ∣ N := by
  intro h2
  have h2' : (2 : ℤ) ∣ (N : ℤ) := by exact_mod_cast h2
  rcases Int.even_or_odd c with he | ho
  · have : 2 ∣ Int.gcd c N := Int.dvd_gcd (even_iff_two_dvd.1 he) h2'
    rw [hc] at this; norm_num at this
  · have he : Even (c - a) := by
      rcases ha with rfl | rfl
      · exact ho.sub_odd odd_one
      · exact ho.sub_odd (by decide)
    have : 2 ∣ Int.gcd (c - a) N := Int.dvd_gcd (even_iff_two_dvd.1 he) h2'
    rw [hca] at this; norm_num at this

/-- Splitting a count over `[0, 2n)` at `n`. -/
private theorem count_split (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.range (2 * n)).filter P).card =
      ((Finset.range n).filter P).card + ((Finset.Ico n (2 * n)).filter P).card := by
  rw [Finset.range_eq_Ico, Finset.range_eq_Ico, ← card_union_of_disjoint
    (disjoint_filter_filter (Ico_disjoint_Ico_consecutive _ _ _)), ← filter_union,
    Ico_union_Ico_eq_Ico (by omega) (by omega)]

end LarsenShiftedCarmichael.P246pBV

open LarsenShiftedCarmichael LarsenShiftedCarmichael.P246pBV

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246p_bvsum : ∀ a : ℤ, (a = 1 ∨ a = -1) → ∀ (N : ℕ) (c : ℤ), 0 < N → Int.gcd c N = 1 →
    Int.gcd (c - a) N = 1 →
    ∀ᶠ n : ℕ in Filter.atTop, ∀ (D : ℕ) (s : Finset ℕ), (D : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 10) →
      (∀ d ∈ s, Squarefree d ∧ Nat.Coprime d N ∧ d < D) →
      ∑ d ∈ s, |(((Finset.Ico n (2 * n)).filter
            (fun p : ℕ => p.Prime ∧ (p : ℤ) ≡ c [ZMOD N] ∧ d ∣ halfShift a p)).card : ℝ) -
          (∏ q ∈ d.primeFactors, (if q = 2 then (1 / 2 : ℝ) else 1 / ((q : ℝ) - 1))) *
            (((∫ t in (2 : ℝ)..((2 * n - 1 : ℕ) : ℝ), 1 / Real.log t) -
              ∫ t in (2 : ℝ)..((n - 1 : ℕ) : ℝ), 1 / Real.log t) / (Nat.totient N : ℝ))| ≤
        (n : ℝ) / Real.log n ^ 3 := by
  classical
  intro a ha N c hN hc hca
  obtain ⟨B₀, C₀, hB₀, hBV⟩ := ABCarmichael.bombieri_vinogradov 4 (by norm_num)
  have hN2 : ¬ 2 ∣ N := two_coprime a c ha N hc hca
  choose R hR using crt_class a c ha N hN hc hN2
  have h2n : Tendsto (fun n : ℕ => (2 * n : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num)
  have e1 := h2n.eventually
    ((isLittleO_log_rpow_rpow_atTop B₀ (show (0 : ℝ) < 1 / 8 by norm_num)).bound
      (show (0 : ℝ) < 1 by norm_num))
  have e2 : ∀ᶠ n : ℕ in atTop, 2 * (N : ℝ) ≤ (2 * n : ℝ) ^ ((11 : ℝ) / 40) :=
    ((tendsto_rpow_atTop (by norm_num)).comp h2n).eventually_ge_atTop _
  have e3 : ∀ᶠ n : ℕ in atTop, 4 * max C₀ 0 ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have e4 : ∀ᶠ n : ℕ in atTop, 3 ≤ n := eventually_ge_atTop 3
  filter_upwards [e1, e2, e3, e4] with n h1 h2 h3 h4
  intro D s hD hs
  set x : ℝ := 2 * n with hx
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast h4
  have hx2 : 2 ≤ x := by rw [hx]; linarith
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  have hln : 0 < Real.log n := Real.log_pos (by linarith)
  have hlnx : Real.log n ≤ Real.log x := Real.log_le_log (by linarith) (by rw [hx]; linarith)
  set qf : ℕ → ℕ := fun d => N * dstar d with hqf
  have hqf_inj : ∀ d ∈ s, ∀ d' ∈ s, qf d = qf d' → d = d' := by
    intro d _ d' _ h
    exact dstar_inj (Nat.eq_of_mul_eq_mul_left hN h)
  set j : ℕ → ℕ := fun q => if h : ∃ d ∈ s, qf d = q then R (Classical.choose h) else 1 with hj
  have hjq : ∀ d ∈ s, j (qf d) = R d := by
    intro d hd
    have h : ∃ d' ∈ s, qf d' = qf d := ⟨d, hd, rfl⟩
    simp only [hj, dif_pos h]
    congr 1
    exact hqf_inj _ (Classical.choose_spec h).1 d hd (Classical.choose_spec h).2
  have hjcop : ∀ q, Nat.Coprime (j q) q := by
    intro q
    simp only [hj]
    split_ifs with h
    · have hd := (Classical.choose_spec h).1
      have hq := (Classical.choose_spec h).2
      have := ((hR _) (hs _ hd).1 (hs _ hd).2.1).1
      have h' : Nat.Coprime (R (Classical.choose h)) (qf (Classical.choose h)) := this
      rw [hq] at h'; exact h'
    · exact Nat.coprime_one_left q
  -- the level
  set Q := ⌊x ^ (1 / 2 : ℝ) * Real.log x ^ (-B₀)⌋₊ with hQ
  have hlevel : ∀ d ∈ s, 1 ≤ qf d ∧ qf d ≤ Q := by
    intro d hd
    obtain ⟨hdsq, hdN, hdD⟩ := hs d hd
    have hd0 : 0 < d := Nat.pos_of_ne_zero hdsq.ne_zero
    refine ⟨Nat.mul_pos hN (dstar_pos hd0), Nat.le_floor ?_⟩
    have hq1 : (qf d : ℝ) ≤ 2 * N * D := by
      have : qf d ≤ 2 * N * D := by
        simp only [hqf]
        have := dstar_le d
        nlinarith
      exact_mod_cast this
    have hlog : Real.log x ^ B₀ ≤ x ^ ((1 : ℝ) / 8) := by
      have := h1
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hlx.le _),
        Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), one_mul] at this
      exact this
    have hnx : (n : ℝ) ^ ((1 : ℝ) / 10) ≤ x ^ ((1 : ℝ) / 10) :=
      Real.rpow_le_rpow (by positivity) (by rw [hx]; linarith) (by norm_num)
    have hlpos : 0 < Real.log x ^ B₀ := Real.rpow_pos_of_pos hlx _
    have hxx : x ^ ((11 : ℝ) / 40) * x ^ ((1 : ℝ) / 10) * x ^ ((1 : ℝ) / 8) = x ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith)]; norm_num
    rw [Real.rpow_neg hlx.le, ← div_eq_mul_inv, le_div_iff₀ hlpos]
    calc (qf d : ℝ) * Real.log x ^ B₀ ≤ 2 * N * D * Real.log x ^ B₀ :=
          mul_le_mul_of_nonneg_right hq1 hlpos.le
      _ ≤ x ^ ((11 : ℝ) / 40) * x ^ ((1 : ℝ) / 10) * x ^ ((1 : ℝ) / 8) := by
          have hD0 : (0 : ℝ) ≤ D := by positivity
          have h2N : 2 * (N : ℝ) ≤ x ^ ((11 : ℝ) / 40) := h2
          have hDx : (D : ℝ) ≤ x ^ ((1 : ℝ) / 10) := le_trans hD hnx
          have hx0 : 0 ≤ x ^ ((11 : ℝ) / 40) := by positivity
          have hx1 : 0 ≤ x ^ ((1 : ℝ) / 10) := by positivity
          calc 2 * (N : ℝ) * D * Real.log x ^ B₀ ≤ x ^ ((11 : ℝ) / 40) * x ^ ((1 : ℝ) / 10) *
                Real.log x ^ B₀ := by
                apply mul_le_mul_of_nonneg_right _ hlpos.le
                exact mul_le_mul h2N hDx hD0 hx0
            _ ≤ _ := mul_le_mul_of_nonneg_left hlog (mul_nonneg hx0 hx1)
      _ = x ^ (1 / 2 : ℝ) := hxx
  -- the two Bombieri–Vinogradov sums
  have hy1 : (2 : ℝ) ≤ ((2 * n - 1 : ℕ) : ℝ) ∧ ((2 * n - 1 : ℕ) : ℝ) ≤ x := by
    rw [Nat.cast_sub (by omega)]; push_cast; constructor <;> linarith
  have hy2 : (2 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) ∧ ((n - 1 : ℕ) : ℝ) ≤ x := by
    rw [Nat.cast_sub (by omega)]; push_cast; constructor <;> linarith
  have hBVy : ∀ y : ℝ, 2 ≤ y ∧ y ≤ x →
      ∑ d ∈ s, |(((Finset.range (⌊y⌋₊ + 1)).filter
          (fun p : ℕ => p.Prime ∧ p ≡ R d [MOD qf d])).card : ℝ) -
          (∫ t in (2 : ℝ)..y, 1 / Real.log t) / (Nat.totient (qf d) : ℝ)| ≤
        C₀ * x / Real.log x ^ (4 : ℝ) := by
    intro y hy
    have hb := hBV x hx2 (fun _ => y) j (fun _ => hy) hjcop
    beta_reduce at hb
    refine le_trans ?_ hb
    set F : ℕ → ℝ := fun q => |(((Finset.range (⌊y⌋₊ + 1)).filter
          (fun p : ℕ => p.Prime ∧ p ≡ j q [MOD q])).card : ℝ) -
          (∫ t in (2 : ℝ)..y, 1 / Real.log t) / (Nat.totient q : ℝ)| with hF
    have step1 : ∑ d ∈ s, |(((Finset.range (⌊y⌋₊ + 1)).filter
          (fun p : ℕ => p.Prime ∧ p ≡ R d [MOD qf d])).card : ℝ) -
          (∫ t in (2 : ℝ)..y, 1 / Real.log t) / (Nat.totient (qf d) : ℝ)| =
        ∑ d ∈ s, F (qf d) :=
      sum_congr rfl (fun d hd => by simp only [hF]; rw [hjq d hd])
    have step2 : ∑ q ∈ s.image qf, F q = ∑ d ∈ s, F (qf d) :=
      sum_image (fun d hd d' hd' h => hqf_inj d hd d' hd' h)
    rw [step1, ← step2]
    show ∑ q ∈ s.image qf, F q ≤ ∑ q ∈ Icc 1 ⌊x ^ (1 / 2 : ℝ) * Real.log x ^ (-B₀)⌋₊, F q
    apply sum_le_sum_of_subset_of_nonneg
    · intro q hq
      rw [mem_image] at hq
      obtain ⟨d, hd, rfl⟩ := hq
      rw [mem_Icc]; exact hlevel d hd
    · intro _ _ _; exact abs_nonneg _
  have hb1 := hBVy _ hy1
  have hb2 := hBVy _ hy2
  rw [Nat.floor_natCast] at hb1 hb2
  have hr1 : 2 * n - 1 + 1 = 2 * n := by omega
  have hr2 : n - 1 + 1 = n := by omega
  rw [hr1] at hb1
  rw [hr2] at hb2
  -- one `d`
  have hone : ∀ d ∈ s,
      |(((Finset.Ico n (2 * n)).filter
            (fun p : ℕ => p.Prime ∧ (p : ℤ) ≡ c [ZMOD N] ∧ d ∣ halfShift a p)).card : ℝ) -
          (∏ q ∈ d.primeFactors, (if q = 2 then (1 / 2 : ℝ) else 1 / ((q : ℝ) - 1))) *
            (((∫ t in (2 : ℝ)..((2 * n - 1 : ℕ) : ℝ), 1 / Real.log t) -
              ∫ t in (2 : ℝ)..((n - 1 : ℕ) : ℝ), 1 / Real.log t) / (Nat.totient N : ℝ))| ≤
        |(((Finset.range (2 * n)).filter (fun p : ℕ => p.Prime ∧ p ≡ R d [MOD qf d])).card : ℝ) -
          (∫ t in (2 : ℝ)..((2 * n - 1 : ℕ) : ℝ), 1 / Real.log t) / (Nat.totient (qf d) : ℝ)| +
        |(((Finset.range n).filter (fun p : ℕ => p.Prime ∧ p ≡ R d [MOD qf d])).card : ℝ) -
          (∫ t in (2 : ℝ)..((n - 1 : ℕ) : ℝ), 1 / Real.log t) / (Nat.totient (qf d) : ℝ)| := by
    intro d hd
    obtain ⟨hdsq, hdN, _⟩ := hs d hd
    obtain ⟨_, hequiv⟩ := hR d hdsq hdN
    have hcount : ((Finset.Ico n (2 * n)).filter
          (fun p : ℕ => p.Prime ∧ (p : ℤ) ≡ c [ZMOD N] ∧ d ∣ halfShift a p)) =
        (Finset.Ico n (2 * n)).filter (fun p : ℕ => p.Prime ∧ p ≡ R d [MOD qf d]) := by
      apply filter_congr
      intro p hp
      rw [mem_Ico] at hp
      constructor
      · rintro ⟨hpp, h⟩; exact ⟨hpp, (hequiv p hpp (by omega)).1 h⟩
      · rintro ⟨hpp, h⟩; exact ⟨hpp, (hequiv p hpp (by omega)).2 h⟩
    have hsplit := count_split n (fun p : ℕ => p.Prime ∧ p ≡ R d [MOD qf d])
    have hd0 : 0 < d := Nat.pos_of_ne_zero hdsq.ne_zero
    have hcopN : Nat.Coprime N (dstar d) := by
      unfold dstar
      split_ifs
      · exact Nat.Coprime.mul_right ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hN2).symm hdN.symm
      · exact hdN.symm
    have hφ : (Nat.totient (qf d) : ℝ) = Nat.totient N * Nat.totient (dstar d) := by
      simp only [hqf]; rw [Nat.totient_mul hcopN]; push_cast; ring
    have hφN : (0 : ℝ) < Nat.totient N := by exact_mod_cast Nat.totient_pos.2 hN
    have hφd : (0 : ℝ) < Nat.totient (dstar d) := by exact_mod_cast Nat.totient_pos.2 (dstar_pos hd0)
    rw [hcount, prod_nu d hdsq]
    have hc' : (((Finset.Ico n (2 * n)).filter (fun p : ℕ => p.Prime ∧ p ≡ R d [MOD qf d])).card : ℝ) =
        (((Finset.range (2 * n)).filter (fun p : ℕ => p.Prime ∧ p ≡ R d [MOD qf d])).card : ℝ) -
        (((Finset.range n).filter (fun p : ℕ => p.Prime ∧ p ≡ R d [MOD qf d])).card : ℝ) := by
      rw [hsplit]; push_cast; ring
    rw [hc', hφ]
    have e : 1 / (Nat.totient (dstar d) : ℝ) *
        (((∫ t in (2 : ℝ)..((2 * n - 1 : ℕ) : ℝ), 1 / Real.log t) -
          ∫ t in (2 : ℝ)..((n - 1 : ℕ) : ℝ), 1 / Real.log t) / (Nat.totient N : ℝ)) =
        (∫ t in (2 : ℝ)..((2 * n - 1 : ℕ) : ℝ), 1 / Real.log t) / (Nat.totient N * Nat.totient (dstar d)) -
        (∫ t in (2 : ℝ)..((n - 1 : ℕ) : ℝ), 1 / Real.log t) / (Nat.totient N * Nat.totient (dstar d)) := by
      field_simp
    rw [e]
    have := abs_sub (((((Finset.range (2 * n)).filter (fun p : ℕ => p.Prime ∧ p ≡ R d [MOD qf d])).card : ℝ) -
        (∫ t in (2 : ℝ)..((2 * n - 1 : ℕ) : ℝ), 1 / Real.log t) / (Nat.totient N * Nat.totient (dstar d))))
      ((((Finset.range n).filter (fun p : ℕ => p.Prime ∧ p ≡ R d [MOD qf d])).card : ℝ) -
        (∫ t in (2 : ℝ)..((n - 1 : ℕ) : ℝ), 1 / Real.log t) / (Nat.totient N * Nat.totient (dstar d)))
    calc _ = |((((Finset.range (2 * n)).filter (fun p : ℕ => p.Prime ∧ p ≡ R d [MOD qf d])).card : ℝ) -
          (∫ t in (2 : ℝ)..((2 * n - 1 : ℕ) : ℝ), 1 / Real.log t) / (Nat.totient N * Nat.totient (dstar d))) -
        ((((Finset.range n).filter (fun p : ℕ => p.Prime ∧ p ≡ R d [MOD qf d])).card : ℝ) -
          (∫ t in (2 : ℝ)..((n - 1 : ℕ) : ℝ), 1 / Real.log t) / (Nat.totient N * Nat.totient (dstar d)))| := by
          congr 1; ring
      _ ≤ _ := this
  have hsum := sum_le_sum hone
  rw [sum_add_distrib] at hsum
  have h4r : Real.log x ^ (4 : ℝ) = Real.log x ^ 4 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [h4r] at hb1 hb2
  have hC : C₀ ≤ max C₀ 0 := le_max_left _ _
  have hC0 : 0 ≤ max C₀ 0 := le_max_right _ _
  have hfin : C₀ * x / Real.log x ^ 4 + C₀ * x / Real.log x ^ 4 ≤ (n : ℝ) / Real.log n ^ 3 := by
    have hx0 : 0 ≤ x := by linarith
    have hl4 : 0 < Real.log x ^ 4 := by positivity
    have hstep : C₀ * x / Real.log x ^ 4 ≤ max C₀ 0 * x / Real.log x ^ 4 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC hx0) hl4.le
    have hstep2 : max C₀ 0 * x / Real.log x ^ 4 ≤ max C₀ 0 * x / Real.log n ^ 4 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hln.le hlnx 4)
    have hstep3 : 2 * (max C₀ 0 * x / Real.log n ^ 4) ≤ (n : ℝ) / Real.log n ^ 3 := by
      rw [hx]
      have hl3 : 0 < Real.log n ^ 3 := by positivity
      have e : 2 * (max C₀ 0 * (2 * (n : ℝ)) / Real.log n ^ 4) =
          (4 * max C₀ 0) / Real.log n * ((n : ℝ) / Real.log n ^ 3) := by
        field_simp; ring
      rw [e]
      have : 4 * max C₀ 0 / Real.log n ≤ 1 := by rw [div_le_one hln]; exact h3
      have hn0 : 0 ≤ (n : ℝ) / Real.log n ^ 3 := by positivity
      nlinarith
    linarith
  linarith
