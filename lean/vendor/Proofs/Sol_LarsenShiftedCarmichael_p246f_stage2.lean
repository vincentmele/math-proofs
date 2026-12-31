/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246f_stage2`, Prove2Me theorem 7d324dee-5470-58d0-8e03-b80da7be3eb0
  https://prove2.me/theorems/7d324dee-5470-58d0-8e03-b80da7be3eb0
Submission 7c915b2c-17d8-4750-92f8-2c12f778ac87 by vincentmele,
  submitted 2026-12-30 05:36 UTC, accepted 2026-12-30 11:02 UTC.
Statement by vincentmele, published 2026-12-30 04:56 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 11:02 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246f_stage2`;
  22 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3
import Theorems.Thm_LarsenShiftedCarmichael_p246f_piece
import Theorems.Thm_LarsenShiftedCarmichael_p246f_badsets
import Theorems.Thm_LarsenShiftedCarmichael_p246f_pair
import Theorems.Thm_LarsenShiftedCarmichael_p246f_square
import Theorems.Thm_LarsenShiftedCarmichael_p246f_lam
import Theorems.Thm_LarsenShiftedCarmichael_p246f_ncgap
import Theorems.Thm_LarsenShiftedCarmichael_p246f_zerosum
import Theorems.Thm_LarsenShiftedCarmichael_p246f_poolprops
import Theorems.Thm_LarsenShiftedCarmichael_p246f_divcount
import Theorems.Thm_LarsenShiftedCarmichael_p246f_sizes_cfg
import Theorems.Thm_LarsenShiftedCarmichael_p246f_sizes_x
import Theorems.Thm_LarsenShiftedCarmichael_p246z_two_part
/-! Stage 2: the glue. Before `y`: the two thresholds `l₀` of `p246f_piece` (targets `2` and `0`), the threshold
`X₀` of `p246f_badsets` and `H = 2^((T-1)⌊1/ι⌋)` feed `p246f_sizes_cfg`; `p246f_sizes_x` gives the sizes of `x^ι`.
For `y` past both: `L₁ = ∏Q₁`, `L₂ = ∏Q₂` (`p246f_lam` for `λ = λ(L₁L₂)`); one zero-sum choice `Bf` for all
pools (`p246f_zerosum` on all primes `≤ P` coprime to `L`); for each `k` the pool `C(k)` of primes `|dk + a|`
(`p246f_poolprops`, `p246f_divcount`, `p246f_sizes_cfg`) and its bad set `E(k)` among the other moduli
(`p246f_badsets`, moduli of shape `k ≡ 2 (4)` with prime factors of `k/2` above `x^ι`, `p246z_two_part`); a good pair
(`p246f_pair`); `τ ≡ b/m` modulo `k₁k₂L₁L₂` (squares mod `L_i`, `p246f_square`); the fixed pieces (`p246f_piece`);
and (NC) extended to `s < log x (log log x)^3` by `p246f_ncgap`. -/

namespace P246fStage2

open LarsenShiftedCarmichael

private lemma mem_filter' {α : Type*} {s : Finset α} {p : α → Prop} {inst : DecidablePred p} {a : α} :
    a ∈ @Finset.filter α p inst s ↔ a ∈ s ∧ p a := Finset.mem_filter

private lemma card_filter_le' {α : Type*} {s : Finset α} {p : α → Prop} {inst : DecidablePred p} :
    (@Finset.filter α p inst s).card ≤ s.card := Finset.card_filter_le _ _

open Classical in
/-- The divisors of `∏ Q` with `w` prime factors. -/
private noncomputable def poolD (Q : Finset ℕ) (w : ℕ) : Finset ℕ :=
  (Nat.divisors (∏ q ∈ Q, q)).filter fun d => d.primeFactors.card = w

open Classical in
/-- The admissible divisors for the modulus `k`. -/
private noncomputable def poolP (a : ℤ) (q₀ w dstar : ℕ) (Q : Finset ℕ) (k : ℕ) : Finset ℕ :=
  ((Nat.divisors (∏ q ∈ Q, q)).filter fun d => d.primeFactors.card = w).filter fun d : ℕ =>
    d ≡ dstar [MOD q₀] ∧ (((d * k : ℕ) : ℤ) + a).natAbs.Prime

open Classical in
/-- The pool of primes `|d k + a|` for the modulus `k`. -/
private noncomputable def poolC (a : ℤ) (q₀ w dstar : ℕ) (Q : Finset ℕ) (k : ℕ) : Finset ℕ :=
  (((Nat.divisors (∏ q ∈ Q, q)).filter fun d => d.primeFactors.card = w).filter fun d : ℕ =>
    d ≡ dstar [MOD q₀] ∧ (((d * k : ℕ) : ℤ) + a).natAbs.Prime).image fun d => (((d * k : ℕ) : ℤ) + a).natAbs

/-- A prime dividing `φ(n)` is a prime factor `ℓ` of `n` or divides `ℓ - 1` for one (as in `p246f_ncgap`). -/
private lemma prime_dvd_totient (n s : ℕ) (hn : n ≠ 0) (hs : s.Prime) (hd : s ∣ Nat.totient n) :
    ∃ ℓ ∈ n.primeFactors, s = ℓ ∨ s ∣ ℓ - 1 := by
  rw [Nat.totient_eq_prod_factorization hn] at hd
  obtain ⟨ℓ, hℓ, hdiv⟩ := (Nat.Prime.prime hs).dvd_finsuppProd_iff.mp hd
  rw [Nat.support_factorization] at hℓ
  refine ⟨ℓ, hℓ, ?_⟩
  rcases (Nat.Prime.dvd_mul hs).mp hdiv with h | h
  · left
    have hℓp : ℓ.Prime := Nat.prime_of_mem_primeFactors hℓ
    exact (Nat.prime_dvd_prime_iff_eq hs hℓp).mp (hs.dvd_of_dvd_pow h)
  · right
    exact h

private lemma prime_mem {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) {p : ℕ} (hp : p.Prime) (h : p ∣ ∏ q ∈ S, q) :
    p ∈ S := by
  rw [← Nat.primeFactors_prod hS]
  exact Nat.mem_primeFactors.mpr ⟨hp, h, Finset.prod_ne_zero_iff.mpr fun q hq => (hS q hq).ne_zero⟩

/-- `∏ Q` (distinct primes) has at most `2^|Q|` divisors: `d ↦ d.primeFactors` is injective (squarefree). -/
private lemma card_divisors_prod_le (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime) :
    (Nat.divisors (∏ q ∈ Q, q)).card ≤ 2 ^ Q.card := by
  have hne : ∏ q ∈ Q, q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq => (hQ q hq).ne_zero
  have hsqf : Squarefree (∏ q ∈ Q, q) :=
    Finset.squarefree_prod_of_pairwise_isCoprime (fun a ha b hb hab => by
        simp only [← Nat.coprime_iff_isRelPrime]
        exact (Nat.coprime_primes (hQ a ha) (hQ b hb)).mpr hab)
      fun q hq => (hQ q hq).squarefree
  rw [← Finset.card_powerset]
  refine Finset.card_le_card_of_injOn (fun d => d.primeFactors) (fun d hd => ?_) (fun d₁ hd₁ d₂ hd₂ h => ?_)
  · rw [Finset.mem_coe] at hd
    rw [Finset.mem_coe, Finset.mem_powerset]
    have := Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) hne
    rwa [Nat.primeFactors_prod hQ] at this
  · rw [Finset.mem_coe] at hd₁ hd₂
    have s1 := hsqf.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd₁)
    have s2 := hsqf.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd₂)
    have h' : d₁.primeFactors = d₂.primeFactors := h
    rw [← Nat.prod_primeFactors_of_squarefree s1, ← Nat.prod_primeFactors_of_squarefree s2, h']

private lemma coprime_L {S : Finset ℕ} {y : ℝ} (hS : ∀ q ∈ S, q.Prime ∧ (q : ℝ) ≤ y) {p : ℕ} (hp : p.Prime)
    (hpy : y < p) : Nat.Coprime p (∏ q ∈ S, q) :=
  Nat.Coprime.prod_right fun q hq => (Nat.coprime_primes hp (hS q hq).1).mpr fun h => by
    have := (hS q hq).2
    rw [← h] at this
    linarith

private lemma coprime_k_L {S : Finset ℕ} {y X : ℝ} (hS : ∀ q ∈ S, q.Prime ∧ (q : ℝ) ≤ y ∧ q % 4 = 3) (hyX : y < X)
    {k : ℕ} (hk : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ k → ℓ ≠ 2 → X < ℓ) : Nat.Coprime k (∏ q ∈ S, q) :=
  Nat.Coprime.prod_right fun q hq => Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd (hS q hq).1).mpr
    fun hqk => by
      obtain ⟨hqp, hqy, hq4⟩ := hS q hq
      have h1 := hk q hqp hqk (by omega)
      linarith)

private lemma coprime_small {N k : ℕ} {X : ℝ} (hN0 : 0 < N) (hNo : Odd N) (hNX : (N : ℝ) < X)
    (hk : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ k → ℓ ≠ 2 → X < ℓ) : Nat.Coprime N k := by
  apply Nat.coprime_of_dvd
  intro ℓ hℓ hℓN hℓk
  by_cases h2 : ℓ = 2
  · subst h2
    exact (Nat.not_even_iff_odd.mpr hNo) (even_iff_two_dvd.mpr hℓN)
  · have h1 := hk ℓ hℓ hℓk h2
    have h3 : (ℓ : ℝ) ≤ N := by exact_mod_cast Nat.le_of_dvd hN0 hℓN
    linarith

/-- `q ∤ m` when `b m` has odd order modulo the prime `q` (`orderOf 0 = 0`). -/
private lemma coprime_m_q {b : ℤ} {m q : ℕ} (hq : q.Prime) (hodd : Odd (orderOf ((b * m : ℤ) : ZMod q))) :
    Nat.Coprime m q := by
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hq]
  intro hqm
  have : Fact q.Prime := ⟨hq⟩
  have h0 : ((b * m : ℤ) : ZMod q) = 0 := by
    rw [Int.cast_mul, Int.cast_natCast, (ZMod.natCast_eq_zero_iff m q).mpr hqm, mul_zero]
  rw [h0, orderOf_eq_zero_iff'.mpr fun n hn => by rw [zero_pow hn.ne']; exact zero_ne_one] at hodd
  exact absurd (Nat.odd_iff.mp hodd) (by norm_num)

private lemma tau_exists (b : ℤ) (m M : ℕ) (hM : 0 < M) (hmM : Nat.Coprime m M) :
    ∃ τ : ℕ, (m : ℤ) * τ ≡ b [ZMOD (M : ℤ)] := by
  have : NeZero M := ⟨hM.ne'⟩
  refine ⟨((b : ZMod M) * (m : ZMod M)⁻¹).val, ?_⟩
  rw [← ZMod.intCast_eq_intCast_iff, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val]
  calc (m : ZMod M) * ((b : ZMod M) * (m : ZMod M)⁻¹) = (b : ZMod M) * ((m : ZMod M) * (m : ZMod M)⁻¹) := by
        ring
    _ = b := by rw [ZMod.coe_mul_inv_eq_one m hmM, mul_one]

private lemma tau_coprime {b : ℤ} {m τ k N : ℕ} (hb : Nat.Coprime b.natAbs k) (hkN : k ∣ N)
    (hτ : (m : ℤ) * τ ≡ b [ZMOD (N : ℤ)]) : Nat.Coprime τ k := by
  apply Nat.coprime_of_dvd
  intro ℓ hℓ hℓτ hℓk
  have h1 : (ℓ : ℤ) ∣ (N : ℤ) := Int.natCast_dvd_natCast.mpr (hℓk.trans hkN)
  have h2 : (ℓ : ℤ) ∣ b - m * τ := h1.trans hτ.dvd
  have h3 : (ℓ : ℤ) ∣ (m : ℤ) * τ := Dvd.dvd.mul_left (Int.natCast_dvd_natCast.mpr hℓτ) _
  have h4 : (ℓ : ℤ) ∣ b := by
    have := dvd_add h2 h3
    simpa using this
  exact hℓ.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hb (Int.natCast_dvd.mp h4) hℓk)

/-- Odd prime factors of an even `k` divide `k/2`, hence exceed `minFac (k/2)`. -/
private lemma kprime {k : ℕ} {X : ℝ} (hke : Even k) (hmin : X < ((k / 2).minFac : ℝ)) :
    ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ k → ℓ ≠ 2 → X < ℓ := by
  intro ℓ hℓ hℓk hℓ2
  have h' : ℓ ∣ 2 * (k / 2) := by rw [Nat.two_mul_div_two_of_even hke]; exact hℓk
  have hℓd : ℓ ∣ k / 2 := by
    rcases (Nat.Prime.dvd_mul hℓ).mp h' with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp h) hℓ2
    · exact h
  have := Nat.minFac_le_of_dvd hℓ.two_le hℓd
  calc X < ((k / 2).minFac : ℝ) := hmin
    _ ≤ ℓ := by exact_mod_cast this

private lemma kodd {k : ℕ} {X : ℝ} (hX : 2 ≤ X) (hmin : X < ((k / 2).minFac : ℝ)) : Odd (k / 2) := by
  rw [Nat.odd_iff]
  by_contra h
  have h2 : 2 ∣ k / 2 := Nat.dvd_of_mod_eq_zero (by omega)
  have h3 : ((k / 2).minFac : ℝ) ≤ 2 := by exact_mod_cast Nat.minFac_le_of_dvd le_rfl h2
  linarith

/-- `ω(h) ≤ ⌊1/ι⌋` when `h ≤ x` and every prime factor of `h` exceeds `x^ι`. -/
private lemma omega_le {h : ℕ} {x ι : ℝ} (hι : 0 < ι) (hx : 1 < x) (hhx : (h : ℝ) ≤ x)
    (hbig : ∀ ℓ ∈ h.primeFactors, x ^ ι < ℓ) : h.primeFactors.card ≤ ⌊1 / ι⌋₊ := by
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · simp
  apply Nat.le_floor
  have hx0 : 0 < x := by linarith
  have h1 : (x ^ ι) ^ h.primeFactors.card ≤ ((∏ ℓ ∈ h.primeFactors, ℓ : ℕ) : ℝ) := by
    rw [Nat.cast_prod]
    calc (x ^ ι) ^ h.primeFactors.card = ∏ _ℓ ∈ h.primeFactors, x ^ ι := (Finset.prod_const _).symm
      _ ≤ ∏ ℓ ∈ h.primeFactors, (ℓ : ℝ) :=
        Finset.prod_le_prod (fun _ _ => (Real.rpow_pos_of_pos hx0 ι).le) (fun ℓ hℓ => (hbig ℓ hℓ).le)
  have h2 : ((∏ ℓ ∈ h.primeFactors, ℓ : ℕ) : ℝ) ≤ h := by
    exact_mod_cast Nat.le_of_dvd hh (Nat.prod_primeFactors_dvd h)
  have h3 : x ^ (ι * h.primeFactors.card) ≤ x ^ (1 : ℝ) := by
    rw [Real.rpow_mul hx0.le, Real.rpow_natCast, Real.rpow_one]
    linarith
  have h4 := (Real.rpow_le_rpow_left_iff hx).mp h3
  rw [le_div_iff₀ hι]
  linarith

/-- The shape of a modulus `k ∈ K` required by `p246f_badsets`. -/
private lemma kshape {k T : ℕ} {x ι : ℝ} (hι : 0 < ι) (hx1 : 1 < x) (hX : 2 ≤ x ^ ι) (hk0 : 0 < (k : ℝ))
    (hkx : (k : ℝ) ≤ x) (hke : Even k) (hmin : x ^ ι < ((k / 2).minFac : ℝ))
    (hT : ∀ ℓ ∈ k.primeFactors, ℓ ≠ 2 → ¬ 2 ^ T ∣ ℓ - 1) :
    0 < k ∧ (k : ℝ) ≤ x ∧ k % 4 = 2 ∧ (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ k / 2 → x ^ ι < ℓ) ∧
      2 ^ padicValNat 2 (Nat.totient k) ≤ 2 ^ ((T - 1) * ⌊1 / ι⌋₊) := by
  have hk : 0 < k := by exact_mod_cast hk0
  have hodd := kodd hX hmin
  have hk2 : 2 * (k / 2) = k := Nat.two_mul_div_two_of_even hke
  have hk4 : k % 4 = 2 := by
    obtain ⟨j, hj⟩ := hodd
    omega
  have hbig : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ k / 2 → x ^ ι < ℓ := fun ℓ hℓ hd =>
    lt_of_lt_of_le hmin (by exact_mod_cast Nat.minFac_le_of_dvd hℓ.two_le hd)
  have hT' : ∀ p : ℕ, p.Prime → p ∣ k / 2 → ¬ 2 ^ T ∣ p - 1 := by
    intro p hp hpd
    have hpk : p ∣ k := hpd.trans (Nat.div_dvd_of_dvd (even_iff_two_dvd.mp hke))
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hpd)
    exact hT p (Nat.mem_primeFactors.mpr ⟨hp, hpk, hk.ne'⟩) hp2
  have hv := LarsenShiftedCarmichael.p246z_two_part k T hk4 hT'
  have hhx : ((k / 2 : ℕ) : ℝ) ≤ x := le_trans (by exact_mod_cast Nat.div_le_self k 2) hkx
  have hω : (k / 2).primeFactors.card ≤ ⌊1 / ι⌋₊ := omega_le hι hx1 hhx
    (fun ℓ hℓ => hbig ℓ (Nat.prime_of_mem_primeFactors hℓ) (Nat.dvd_of_mem_primeFactors hℓ))
  exact ⟨hk, hkx, hk4, hbig, Nat.pow_le_pow_right (by norm_num) (hv.trans (Nat.mul_le_mul_left _ hω))⟩

private lemma card_le_x {K : Finset ℕ} {x : ℝ} (hx : 0 ≤ x) (hK : ∀ k ∈ K, 0 < k ∧ (k : ℝ) ≤ x) :
    (K.card : ℝ) ≤ x := by
  have hsub : K ⊆ Finset.Icc 1 ⌊x⌋₊ := fun k hk =>
    Finset.mem_Icc.mpr ⟨(hK k hk).1, Nat.le_floor (hK k hk).2⟩
  have h1 := Finset.card_le_card hsub
  rw [Nat.card_Icc, Nat.add_sub_cancel] at h1
  calc (K.card : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast h1
    _ ≤ x := Nat.floor_le hx

/-- An odd prime `r ∣ φ(∏S)` above `ℓ₀` does not divide `φ(k) ℓ₀`. -/
private lemma phi_cond {S : Finset ℕ} {y X : ℝ} (hS : ∀ q ∈ S, q.Prime ∧ (q : ℝ) ≤ y) (hyX : y < X) {k ℓ₀ : ℕ}
    (hk0 : k ≠ 0) (hkp : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ k → ℓ ≠ 2 → X < ℓ)
    (hK : ∀ ℓ ∈ k.primeFactors, ℓ ≠ 2 → ∀ r ∈ (Nat.totient (∏ q ∈ S, q)).primeFactors, r ≠ 2 → ¬ r ∣ ℓ - 1)
    {r : ℕ} (hr : r ∈ (Nat.totient (∏ q ∈ S, q)).primeFactors) (hr2 : r ≠ 2) (hrℓ : ℓ₀ < r) (hℓ₀ : 0 < ℓ₀) :
    ¬ r ∣ Nat.totient k * ℓ₀ := by
  have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
  have hSp : ∀ q ∈ S, q.Prime := fun q hq => (hS q hq).1
  have hry : (r : ℝ) ≤ y := by
    obtain ⟨q, hq, hcase⟩ := prime_dvd_totient (∏ q ∈ S, q) r
      (Finset.prod_ne_zero_iff.mpr fun q hq => (hSp q hq).ne_zero) hrp (Nat.dvd_of_mem_primeFactors hr)
    rw [Nat.primeFactors_prod hSp] at hq
    have hqy := (hS q hq).2
    have hrq : r ≤ q := by
      rcases hcase with h | h
      · exact h.le
      · have := (hSp q hq).two_le
        exact (Nat.le_of_dvd (by omega) h).trans (Nat.sub_le q 1)
    exact le_trans (by exact_mod_cast hrq) hqy
  intro hdvd
  rcases (Nat.Prime.dvd_mul hrp).mp hdvd with h | h
  · obtain ⟨ℓ, hℓ, hcase⟩ := prime_dvd_totient k r hk0 hrp h
    have hℓp := Nat.prime_of_mem_primeFactors hℓ
    by_cases hℓ2 : ℓ = 2
    · subst hℓ2
      rcases hcase with h' | h'
      · exact hr2 h'
      · exact hrp.one_lt.ne' (Nat.dvd_one.mp h')
    · rcases hcase with h' | h'
      · have := hkp ℓ hℓp (Nat.dvd_of_mem_primeFactors hℓ) hℓ2
        rw [← h'] at this
        linarith
      · exact hK ℓ hℓ hℓ2 r hr hr2 h'
  · exact absurd (Nat.le_of_dvd hℓ₀ h) (by omega)

/-- The two pools are disjoint: `d₁ k₁ = d₂ k₂` is impossible for `d_i ∣ L_i`, `d₁ > 1`, `k₂` free of the `q`'s. -/
private lemma disj_pools {Q₁ Q₂ : Finset ℕ} {y X : ℝ} (hQ : ∀ q ∈ Q₁ ∪ Q₂, q.Prime ∧ (q : ℝ) ≤ y ∧ q % 4 = 3)
    (hdisj : Disjoint Q₁ Q₂) (hyX : y < X) {k₁ k₂ w : ℕ} (hw : 1 ≤ w)
    (hk₂ : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ k₂ → ℓ ≠ 2 → X < ℓ) {a : ℤ} {C₁ C₂ : Finset ℕ}
    (h₁ : ∀ p ∈ C₁, ∃ d ∈ poolD Q₁ w, (p : ℤ) = ((d * k₁ : ℕ) : ℤ) + a)
    (h₂ : ∀ p ∈ C₂, ∃ d ∈ poolD Q₂ w, (p : ℤ) = ((d * k₂ : ℕ) : ℤ) + a) : Disjoint C₁ C₂ := by
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  obtain ⟨d₁, hd₁, e₁⟩ := h₁ p hp1
  obtain ⟨d₂, hd₂, e₂⟩ := h₂ p hp2
  have he : d₁ * k₁ = d₂ * k₂ := by
    have : ((d₁ * k₁ : ℕ) : ℤ) = ((d₂ * k₂ : ℕ) : ℤ) := by linarith
    exact_mod_cast this
  unfold poolD at hd₁ hd₂
  obtain ⟨hd₁D, hd₁w⟩ := mem_filter'.mp hd₁
  obtain ⟨hd₂D, -⟩ := mem_filter'.mp hd₂
  have hd₁1 : d₁ ≠ 1 := by
    rintro rfl
    rw [Nat.primeFactors_one, Finset.card_empty] at hd₁w
    omega
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hd₁1
  have hq₁ : q ∈ Q₁ := prime_mem (fun q hq => (hQ q (Finset.mem_union_left _ hq)).1) hq
    (hqd.trans (Nat.dvd_of_mem_divisors hd₁D))
  have hqk : q ∣ d₂ * k₂ := by rw [← he]; exact dvd_mul_of_dvd_left hqd k₁
  rcases (Nat.Prime.dvd_mul hq).mp hqk with h | h
  · have hq₂ : q ∈ Q₂ := prime_mem (fun q hq => (hQ q (Finset.mem_union_right _ hq)).1) hq
      (h.trans (Nat.dvd_of_mem_divisors hd₂D))
    exact Finset.disjoint_left.mp hdisj hq₁ hq₂
  · obtain ⟨-, hqy, hq4⟩ := hQ q (Finset.mem_union_left _ hq₁)
    have := hk₂ q hq h (by omega)
    linarith

open Classical in
/-- One pool: its primes (`p246f_poolprops`), its size (`p246f_divcount` and the density hypothesis), and its bad
set among the moduli `K` (`p246f_badsets`, with the numerical conditions `hcfg` of `p246f_sizes_cfg`). -/
private lemma pool_E (a : ℤ) (ha : a = 1 ∨ a = -1) (q₀ : ℕ) (a₀ : ℤ) (ι : ℝ) (hι : 0 < ι) (n : ℕ) (hn1 : 1 ≤ n)
    (x y : ℝ) (hX : Classical.choose (LarsenShiftedCarmichael.p246f_badsets ι hι n hn1) ≤ x)
    (hy16 : 16 ≤ y) (hyx : y ≤ x) (w : ℕ) (hw1 : 1 ≤ w)
    (hsq : Real.sqrt y ≤ y / (2 ^ 6 * Real.log y ^ 10))
    (hbig : x + 1 < Real.sqrt y ^ w * (x / Real.log x ^ 3))
    (hP : (((⌊y⌋₊ ^ w * ⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ x ^ (2 : ℝ)))
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ y / (2 ^ 6 * Real.log y ^ 10) ≤ (q : ℝ) ∧ (q : ℝ) ≤ y)
    (Y : ℝ) (hY0 : 0 ≤ Y) (hYQ : Y ≤ (Q.card : ℝ)) (hwQ : w ≤ Q.card)
    (hQy : (Q.card : ℝ) * Real.log 2 ≤ y)
    (dstar k : ℕ) (hk : x / Real.log x ^ 3 ≤ k) (hkx : (k : ℝ) ≤ x)
    (hres : ((dstar * k : ℕ) : ℤ) ≡ a₀ - a [ZMOD q₀])
    (hdens : ((poolD Q w).card : ℝ) / (Real.log x * Real.log (Real.log x)) ≤
      ((poolP a q₀ w dstar Q k).card : ℝ))
    (C : Finset ℕ) (hC : C = poolC a q₀ w dstar Q k)
    (K : Finset ℕ) (H J a' M ℓ₀ : ℕ) (Bf : Finset ℕ → Finset ℕ)
    (hK : ∀ k ∈ K, 0 < k ∧ (k : ℝ) ≤ x ∧ k % 4 = 2 ∧ (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ k / 2 → x ^ ι < ℓ) ∧
        2 ^ padicValNat 2 (Nat.totient k) ≤ H)
    (hKx : (K.card : ℝ) ≤ x) (hJ0 : 0 < J)
    (hBf : ∀ T : Finset ℕ, T.card = J → (∀ p ∈ T, p.Prime ∧ x < p ∧ p ≤ ⌊y⌋₊ ^ w * ⌊x⌋₊ + 1) →
      Bf T ⊆ T ∧ a' ≤ (Bf T).card ∧ ∏ p ∈ Bf T, p ≤ M)
    (hcfg : ∀ Cc : ℕ, (Y / w) ^ w ≤ (Cc : ℝ) * (Real.log x * Real.log (Real.log x)) →
      J ≤ Cc ∧ x ^ ((1 : ℝ) / 200) ≤ (Cc : ℝ) ∧ H ^ 2 * J ^ 4 < Cc ∧ n ≤ Cc ∧ x ≤ (Cc.choose n : ℝ) ∧
      ∃ j : ℕ, 1 ≤ j ∧ 4 * j ≤ J ^ 2 ∧ (M : ℝ) ^ 4 ≤ (x ^ ι / 2) ^ j ∧
        32 * ((j : ℝ) * Real.log x ^ 3 * ((j * ⌊1 / ι⌋₊ + 1 : ℕ) : ℝ) ^ ⌊1 / ι⌋₊) ^ j < (M : ℝ) ^ 2 ∧
        16 * (2 * (j : ℝ) * Real.log x ^ 3 * ((j * ⌊1 / ι⌋₊ + 1 : ℕ) : ℝ) ^ ⌊1 / ι⌋₊) ^ j < ((Cc : ℝ) / J) ^ a')
    (hℓ₀ : 0 < ℓ₀) :
    (∀ p ∈ C, p.Prime ∧ x < p ∧ p ≤ ⌊y⌋₊ ^ w * ⌊x⌋₊ + 1 ∧ (p : ℤ) ≡ a₀ [ZMOD q₀] ∧
        ∃ d : ℕ, d ∣ ∏ q ∈ Q, q ∧ (p : ℤ) = d * k + a) ∧
    (∀ p ∈ C, ∃ d ∈ poolD Q w, (p : ℤ) = ((d * k : ℕ) : ℤ) + a) ∧
    C.card = (poolP a q₀ w dstar Q k).card ∧
    (Y / w) ^ w ≤ (C.card : ℝ) * (Real.log x * Real.log (Real.log x)) ∧
    Real.log (C.card : ℝ) ≤ y ∧ J ≤ C.card ∧
    ∃ E ⊆ K, (E.card : ℝ) ≤ 2 * x / Real.log x ^ 2 +
        (1 + 2 ^ ((2 * n + 1 : ℝ) / ι)) * ℓ₀ * x / (Real.log x * Real.log (Real.log x) ^ 2) ∧
      ∀ k' ∈ K, k' ∉ E →
        (∀ r : ℕ, r.Prime → 3 ≤ r → (r : ℝ) < Real.log x / Real.log (Real.log x) ^ 3 →
          ∀ χ : DirichletCharacter ℂ k', χ ≠ 1 → χ ^ r = 1 → ∀ z : ℂ,
            (C.card : ℝ) ≤ Real.log x * ((C.filter fun p : ℕ => χ (p : ZMod k') ≠ z).card : ℝ)) ∧
        (∀ S ⊆ Finset.range k',
          Real.log x * Real.log (Real.log x) ^ 3 / ℓ₀ * (S.card : ℝ) ≤ k' →
          ((((C.powersetCard n).image fun T => ∏ p ∈ T, p).filter fun b => b % k' ∈ S).card : ℝ) <
            (Real.sqrt (Real.log (Real.log x)))⁻¹ * (((C.powersetCard n).image fun T => ∏ p ∈ T, p).card : ℝ)) ∧
        (∀ A ⊆ C, A.card ≤ J → ∀ τ : ℕ, Nat.Coprime τ k' → ∃ s < H, ∃ T : Fin s → Finset ℕ,
          (∀ i, T i ∈ C.powersetCard J) ∧ (∀ i i', i ≠ i' → Disjoint (T i) (T i')) ∧ (∀ i, Disjoint (T i) A) ∧
          ∃ mo : ℕ, Odd mo ∧ ((∏ p ∈ A, p) * ∏ i, ∏ p ∈ Bf (T i), p) ^ mo ≡ τ ^ mo [MOD k']) := by
  subst hC
  have hy0 : 0 < y := by linarith
  have hx0 : 0 < x := by linarith
  have hlx : 1 < Real.log x := by
    rw [Real.lt_log_iff_exp_lt hx0]
    have := Real.exp_one_lt_d9
    norm_num at this
    linarith
  have hLL : 0 < Real.log x * Real.log (Real.log x) := mul_pos (by linarith) (Real.log_pos hlx)
  have hk0r : 0 < (k : ℝ) := lt_of_lt_of_le (div_pos hx0 (pow_pos (by linarith) 3)) hk
  have hk0 : 0 < k := by exact_mod_cast hk0r
  have hQ' : ∀ q ∈ Q, q.Prime ∧ Real.sqrt y ≤ q ∧ (q : ℝ) ≤ y :=
    fun q hq => ⟨(hQ q hq).1, hsq.trans (hQ q hq).2.1, (hQ q hq).2.2⟩
  have hbig' : x + 1 < Real.sqrt y ^ w * k :=
    lt_of_lt_of_le hbig (mul_le_mul_of_nonneg_left hk (pow_nonneg (Real.sqrt_nonneg _) _))
  obtain ⟨hcard, hprop⟩ := LarsenShiftedCarmichael.p246f_poolprops a ha q₀ a₀ y x (by linarith) w Q hQ'
    dstar k hk0 hkx hbig' hres
  have hcard' : (poolC a q₀ w dstar Q k).card = (poolP a q₀ w dstar Q k).card := hcard
  -- each pool prime is `d k + a` for an admissible `d`
  have hrep : ∀ p ∈ poolC a q₀ w dstar Q k, ∃ d ∈ poolD Q w, (p : ℤ) = ((d * k : ℕ) : ℤ) + a := by
    intro p hp
    unfold poolC at hp
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hp
    have hdD : d ∈ poolD Q w := (mem_filter'.mp hd).1
    have hd0 : 0 < d := Nat.pos_of_mem_divisors (mem_filter'.mp hdD).1
    refine ⟨d, hdD, ?_⟩
    have hnn : 0 ≤ ((d * k : ℕ) : ℤ) + a := by
      have : (1 : ℤ) ≤ ((d * k : ℕ) : ℤ) := by exact_mod_cast Nat.mul_pos hd0 hk0
      rcases ha with rfl | rfl <;> linarith
    exact Int.natAbs_of_nonneg hnn
  -- the size of the pool
  have hdiv := LarsenShiftedCarmichael.p246f_divcount Q (fun q hq => (hQ q hq).1) w hw1 hwQ
  have hlo : (Y / w) ^ w ≤ ((poolC a q₀ w dstar Q k).card : ℝ) * (Real.log x * Real.log (Real.log x)) := by
    have h1 : (Y / w) ^ w ≤ ((Q.card : ℝ) / w) ^ w :=
      pow_le_pow_left₀ (div_nonneg hY0 (Nat.cast_nonneg _)) (div_le_div_of_nonneg_right hYQ (Nat.cast_nonneg _)) w
    have h2 : ((poolD Q w).card : ℝ) ≤ ((poolP a q₀ w dstar Q k).card : ℝ) * (Real.log x * Real.log (Real.log x)) :=
      (div_le_iff₀ hLL).mp hdens
    have h3 : ((poolC a q₀ w dstar Q k).card : ℝ) = ((poolP a q₀ w dstar Q k).card : ℝ) := by
      exact_mod_cast hcard'
    rw [h3]
    exact h1.trans (hdiv.trans h2)
  obtain ⟨hJC, h200, hHJ, hnC, hxch, j, hj1, hj2, hj3, hj4, hj5⟩ := hcfg _ hlo
  have hup : Real.log ((poolC a q₀ w dstar Q k).card : ℝ) ≤ y := by
    have hC0 : (0 : ℝ) < (poolC a q₀ w dstar Q k).card := by exact_mod_cast lt_of_lt_of_le hJ0 hJC
    have h1 : (poolC a q₀ w dstar Q k).card ≤ 2 ^ Q.card := by
      rw [hcard']
      calc (poolP a q₀ w dstar Q k).card ≤ (poolD Q w).card := card_filter_le'
        _ ≤ (Nat.divisors (∏ q ∈ Q, q)).card := card_filter_le'
        _ ≤ 2 ^ Q.card := card_divisors_prod_le Q (fun q hq => (hQ q hq).1)
    have h2 : ((poolC a q₀ w dstar Q k).card : ℝ) ≤ (2 : ℝ) ^ Q.card := by exact_mod_cast h1
    calc Real.log ((poolC a q₀ w dstar Q k).card : ℝ) ≤ Real.log ((2 : ℝ) ^ Q.card) := Real.log_le_log hC0 h2
      _ = Q.card * Real.log 2 := by rw [Real.log_pow]
      _ ≤ y := hQy
  have hpool : ∀ p ∈ poolC a q₀ w dstar Q k, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x ^ (2 : ℝ) := fun p hp =>
    ⟨(hprop p hp).1, (hprop p hp).2.1, le_trans (by exact_mod_cast (hprop p hp).2.2.1) hP⟩
  have hBf' : ∀ T ∈ (poolC a q₀ w dstar Q k).powersetCard J,
      Bf T ⊆ T ∧ a' ≤ (Bf T).card ∧ ∏ p ∈ Bf T, p ≤ M := by
    intro T hT
    obtain ⟨hTs, hTc⟩ := Finset.mem_powersetCard.mp hT
    exact hBf T hTc fun p hp => ⟨(hprop p (hTs hp)).1, (hprop p (hTs hp)).2.1, (hprop p (hTs hp)).2.2.1⟩
  refine ⟨hprop, hrep, hcard', hlo, hup, hJC, ?_⟩
  exact Classical.choose_spec (LarsenShiftedCarmichael.p246f_badsets ι hι n hn1) x hX _ K J a' H M j ℓ₀ Bf
    hpool h200 hK hJ0 hJC hBf' hHJ hj1 hj2 hj3 hj4 hj5 hnC (hKx.trans hxch) hℓ₀

end P246fStage2

set_option maxHeartbeats 1600000 in
open Classical LarsenShiftedCarmichael in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246f_stage2 (a b : ℤ) (m q₀ : ℕ) (a₀ : ℤ) (ℓ₀ : ℕ) (ha : a = 1 ∨ a = -1) (hb : Odd b)
    (hm : 0 < m) (hmo : Odd m) (hms : Squarefree m) (hbm : Int.gcd b m = 1) (hE : ¬ InE (b * m))
    (hq₀ : 0 < q₀) (hq₀e : Even q₀) (ha₀ : Int.gcd a₀ q₀ = 1) (ha₀' : Int.gcd (a₀ - a) q₀ = 2)
    (hℓ₀ : 0 < ℓ₀) (hpar : a = -1 → Even ℓ₀)
    (ι : ℝ) (hι : 0 < ι) (hι' : ι ≤ 1 / 1000) (T n : ℕ) (hT : 2 ≤ T) (hn : n = 400) (c : ℝ) (hc : 0 < c) :
    ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → ∀ (w : ℕ) (t x : ℝ) (Q₁ Q₂ K₁ K₂ : Finset ℕ) (dstar₁ dstar₂ : ℕ),
      w = ⌊y ^ (1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι))⌋₊ → t = y ^ w → x = t ^ (1 / (1 / 5 - 5 * ι)) →
      (∀ q ∈ Q₁ ∪ Q₂, q.Prime ∧ y / (2 ^ 6 * Real.log y ^ 10) ≤ (q : ℝ) ∧ (q : ℝ) ≤ y ∧ q % 4 = 3 ∧
        Odd (orderOf ((b * m : ℤ) : ZMod q)) ∧ Odd ((q - 1) / 2) ∧ Squarefree ((q - 1) / 2) ∧
        1 ≤ ((q - 1) / 2).primeFactors.card ∧ ∀ p ∈ ((q - 1) / 2).primeFactors, y ^ ((1 : ℝ) / 6 - ι) ≤ (p : ℝ)) →
      Disjoint Q₁ Q₂ → (∀ q₁ ∈ Q₁, ∀ q₂ ∈ Q₂, Nat.Coprime ((q₁ - 1) / 2) ((q₂ - 1) / 2)) →
      y ^ (1 / 6 - 2 * ι + (1 / 18 - 3 * ι)) / Real.log y ^ 21 ≤ (Q₁.card : ℝ) → y ^ (1 / 6 - 2 * ι + (1 / 18 - 3 * ι)) / Real.log y ^ 21 ≤ (Q₂.card : ℝ) →
      (Q₁.card : ℝ) + Q₂.card ≤ y ^ (1 / 6 - 2 * ι + (1 / 18 - 3 * ι)) / Real.log y ^ 20 →
      (((Q₁ ∪ Q₂).biUnion fun q => ((q - 1) / 2).primeFactors).card : ℝ) ≤ 30 * y ^ (1 / 6 - 2 * ι) →
      (∀ p : ℕ, p.Prime → (((Q₁ ∪ Q₂).filter fun q => p ∣ (q - 1) / 2).card : ℝ) ≤ y ^ (1 / 18 - 3 * ι)) →
      2 * w < Q₁.card → 2 * w < Q₂.card →
      c * x / (Real.log x * Real.log (Real.log x)) ≤ (K₁.card : ℝ) →
      (∀ k ∈ K₁, x / Real.log x ^ 3 ≤ k ∧ (k : ℝ) ≤ x ∧ Even k ∧ x ^ ι < ((k / 2).minFac : ℝ) ∧
        (((dstar₁ * k : ℕ) : ℤ) ≡ a₀ - a [ZMOD q₀]) ∧
        (∀ ℓ ∈ k.primeFactors, ℓ ≠ 2 →
          (∀ r : ℕ, r.Prime → Real.log x / Real.log (Real.log x) ^ 3 ≤ (r : ℝ) → (r : ℝ) ≤ Real.log x * Real.log (Real.log x) ^ 3 → ¬ r ∣ ℓ - 1) ∧
          ¬ 2 ^ T ∣ ℓ - 1 ∧ ∀ r ∈ (Nat.totient (∏ q ∈ Q₁ ∪ Q₂, q)).primeFactors, r ≠ 2 → ¬ r ∣ ℓ - 1) ∧
        (((Nat.divisors (∏ q ∈ Q₁, q)).filter fun d => d.primeFactors.card = w).card : ℝ) / (Real.log x * Real.log (Real.log x)) ≤ ((((Nat.divisors (∏ q ∈ Q₁, q)).filter fun d => d.primeFactors.card = w).filter fun d : ℕ => d ≡ dstar₁ [MOD q₀] ∧ (((d * k : ℕ) : ℤ) + a).natAbs.Prime).card : ℝ) ∧
        ∀ C : Finset ℕ, C ⊆ (((Nat.divisors (∏ q ∈ Q₁, q)).filter fun d => d.primeFactors.card = w).filter fun d : ℕ => d ≡ dstar₁ [MOD q₀] ∧ (((d * k : ℕ) : ℤ) + a).natAbs.Prime).image (fun d => (((d * k : ℕ) : ℤ) + a).natAbs) → (((Nat.divisors (∏ q ∈ Q₁, q)).filter fun d => d.primeFactors.card = w).filter fun d : ℕ => d ≡ dstar₁ [MOD q₀] ∧ (((d * k : ℕ) : ℤ) + a).natAbs.Prime).card ≤ 2 * C.card →
          ∀ χ : DirichletCharacter ℂ (∏ q ∈ Q₂, q), χ ≠ 1 → Odd (orderOf χ) →
            (((C.filter fun p : ℕ => χ (p : ZMod (∏ q ∈ Q₂, q)) = 1).card : ℕ) : ℝ) ≤ (C.card : ℝ) / 4) →
      c * x / (Real.log x * Real.log (Real.log x)) ≤ (K₂.card : ℝ) →
      (∀ k ∈ K₂, x / Real.log x ^ 3 ≤ k ∧ (k : ℝ) ≤ x ∧ Even k ∧ x ^ ι < ((k / 2).minFac : ℝ) ∧
        (((dstar₂ * k : ℕ) : ℤ) ≡ a₀ - a [ZMOD q₀]) ∧
        (∀ ℓ ∈ k.primeFactors, ℓ ≠ 2 →
          (∀ r : ℕ, r.Prime → Real.log x / Real.log (Real.log x) ^ 3 ≤ (r : ℝ) → (r : ℝ) ≤ Real.log x * Real.log (Real.log x) ^ 3 → ¬ r ∣ ℓ - 1) ∧
          ¬ 2 ^ T ∣ ℓ - 1 ∧ ∀ r ∈ (Nat.totient (∏ q ∈ Q₁ ∪ Q₂, q)).primeFactors, r ≠ 2 → ¬ r ∣ ℓ - 1) ∧
        (((Nat.divisors (∏ q ∈ Q₂, q)).filter fun d => d.primeFactors.card = w).card : ℝ) / (Real.log x * Real.log (Real.log x)) ≤ ((((Nat.divisors (∏ q ∈ Q₂, q)).filter fun d => d.primeFactors.card = w).filter fun d : ℕ => d ≡ dstar₂ [MOD q₀] ∧ (((d * k : ℕ) : ℤ) + a).natAbs.Prime).card : ℝ) ∧
        ∀ C : Finset ℕ, C ⊆ (((Nat.divisors (∏ q ∈ Q₂, q)).filter fun d => d.primeFactors.card = w).filter fun d : ℕ => d ≡ dstar₂ [MOD q₀] ∧ (((d * k : ℕ) : ℤ) + a).natAbs.Prime).image (fun d => (((d * k : ℕ) : ℤ) + a).natAbs) → (((Nat.divisors (∏ q ∈ Q₂, q)).filter fun d => d.primeFactors.card = w).filter fun d : ℕ => d ≡ dstar₂ [MOD q₀] ∧ (((d * k : ℕ) : ℤ) + a).natAbs.Prime).card ≤ 2 * C.card →
          ∀ χ : DirichletCharacter ℂ (∏ q ∈ Q₁, q), χ ≠ 1 → Odd (orderOf χ) →
            (((C.filter fun p : ℕ => χ (p : ZMod (∏ q ∈ Q₁, q)) = 1).card : ℕ) : ℝ) ≤ (C.card : ℝ) / 4) →
      ∃ (L₁ L₂ k₁ k₂ τ mo₁ mo₂ : ℕ) (C₁ C₂ A₁ A₂ : Finset ℕ),
        0 < L₁ ∧ 0 < L₂ ∧ Nat.Coprime L₁ L₂ ∧ ¬ 4 ∣ carLam (L₁ * L₂) ∧
        y ^ (1 / 6 - 2 * ι) / (7 * Real.log y ^ 20) ≤ Real.log (carLam (L₁ * L₂)) ∧
        Real.log (carLam (L₁ * L₂)) ≤ Real.log 2 + 30 * y ^ (1 / 6 - 2 * ι) * Real.log y ∧
        Real.log ((L₁ * L₂ : ℕ) : ℝ) ≤ y ^ (1 / 6 - 2 * ι + (1 / 18 - 3 * ι)) ∧
        0 < k₁ ∧ 0 < k₂ ∧ (k₁ : ℝ) ≤ x ∧ (k₂ : ℝ) ≤ x ∧
        Nat.Coprime k₁ (L₁ * L₂) ∧ Nat.Coprime k₂ (L₁ * L₂) ∧
        (∀ r ∈ (Nat.totient (L₁ * L₂)).primeFactors, r ≠ 2 →
          ¬ r ∣ Nat.totient k₁ * ℓ₀ ∧ ¬ r ∣ Nat.totient k₂ * ℓ₀) ∧
        2 ^ padicValNat 2 (Nat.totient k₁) ≤ 2 ^ ((T - 1) * ⌊1 / ι⌋₊) ∧ 2 ^ padicValNat 2 (Nat.totient k₂) ≤ 2 ^ ((T - 1) * ⌊1 / ι⌋₊) ∧
        ((b.natAbs + m + q₀ + 2 : ℕ) : ℝ) < x ∧ 16 ≤ y ∧ y ≤ x ∧
        Disjoint C₁ C₂ ∧
        (∀ p ∈ C₁, p.Prime ∧ x < p ∧ p ≤ ⌊y⌋₊ ^ w * ⌊x⌋₊ + 1 ∧ (p : ℤ) ≡ a₀ [ZMOD q₀] ∧
          (∃ d : ℕ, d ∣ L₁ ∧ (p : ℤ) = d * k₁ + a) ∧ Nat.Coprime p (L₁ * L₂) ∧ Nat.Coprime p k₂) ∧
        (∀ p ∈ C₂, p.Prime ∧ x < p ∧ p ≤ ⌊y⌋₊ ^ w * ⌊x⌋₊ + 1 ∧ (p : ℤ) ≡ a₀ [ZMOD q₀] ∧
          (∃ d : ℕ, d ∣ L₂ ∧ (p : ℤ) = d * k₂ + a) ∧ Nat.Coprime p (L₁ * L₂) ∧ Nat.Coprime p k₁) ∧
        ((y ^ (1 / 6 - 2 * ι + (1 / 18 - 3 * ι)) / Real.log y ^ 21) / w) ^ w ≤ (C₁.card : ℝ) * (Real.log x * Real.log (Real.log x)) ∧
        ((y ^ (1 / 6 - 2 * ι + (1 / 18 - 3 * ι)) / Real.log y ^ 21) / w) ^ w ≤ (C₂.card : ℝ) * (Real.log x * Real.log (Real.log x)) ∧
        Real.log (C₁.card : ℝ) ≤ y ∧ Real.log (C₂.card : ℝ) ≤ y ∧
        (∀ s : ℕ, s.Prime → 3 ≤ s → (s : ℝ) < Real.log x * Real.log (Real.log x) ^ 3 → ∀ χ : DirichletCharacter ℂ k₂, χ ≠ 1 →
          χ ^ s = 1 → ∀ z : ℂ, (C₁.card : ℝ) ≤ Real.log x * ((C₁.filter fun p : ℕ => χ (p : ZMod k₂) ≠ z).card : ℝ)) ∧
        (∀ s : ℕ, s.Prime → 3 ≤ s → (s : ℝ) < Real.log x * Real.log (Real.log x) ^ 3 → ∀ χ : DirichletCharacter ℂ k₁, χ ≠ 1 →
          χ ^ s = 1 → ∀ z : ℂ, (C₂.card : ℝ) ≤ Real.log x * ((C₂.filter fun p : ℕ => χ (p : ZMod k₁) ≠ z).card : ℝ)) ∧
        (∀ S ⊆ Finset.range k₂, Real.log x * Real.log (Real.log x) ^ 3 / ℓ₀ * (S.card : ℝ) ≤ k₂ →
          ((((C₁.powersetCard n).image fun T => ∏ p ∈ T, p).filter fun b => b % k₂ ∈ S).card : ℝ) <
            (Real.sqrt (Real.log (Real.log x)))⁻¹ * (((C₁.powersetCard n).image fun T => ∏ p ∈ T, p).card : ℝ)) ∧
        (∀ S ⊆ Finset.range k₁, Real.log x * Real.log (Real.log x) ^ 3 / ℓ₀ * (S.card : ℝ) ≤ k₁ →
          ((((C₂.powersetCard n).image fun T => ∏ p ∈ T, p).filter fun b => b % k₁ ∈ S).card : ℝ) <
            (Real.sqrt (Real.log (Real.log x)))⁻¹ * (((C₂.powersetCard n).image fun T => ∏ p ∈ T, p).card : ℝ)) ∧
        Nat.Coprime τ k₁ ∧ Nat.Coprime τ k₂ ∧ (m : ℤ) * τ ≡ b [ZMOD ((k₁ * L₁ : ℕ) : ℤ)] ∧
        (m : ℤ) * τ ≡ b [ZMOD ((k₂ * L₂ : ℕ) : ℤ)] ∧
        A₁ ⊆ C₁ ∧ A₂ ⊆ C₂ ∧ A₁.card ≤ 2 ^ ((T - 1) * ⌊1 / ι⌋₊) * carLam (L₁ * L₂) ^ 10 ∧
        A₂.card ≤ 2 ^ ((T - 1) * ⌊1 / ι⌋₊) * carLam (L₁ * L₂) ^ 10 ∧
        (∏ p ∈ A₁, p) ≡ 1 [MOD L₁] ∧ (∏ p ∈ A₁, p) ≡ τ [MOD L₂] ∧ A₁.card ≡ 2 [MOD ℓ₀] ∧
        (∏ p ∈ A₂, p) ≡ τ [MOD L₁] ∧ (∏ p ∈ A₂, p) ≡ 1 [MOD L₂] ∧ A₂.card ≡ 0 [MOD ℓ₀] ∧
        Odd mo₁ ∧ (∏ p ∈ A₁, p) ^ mo₁ ≡ τ ^ mo₁ [MOD k₂] ∧ Odd mo₂ ∧ (∏ p ∈ A₂, p) ^ mo₂ ≡ τ ^ mo₂ [MOD k₁] := by
  have hn1 : 1 ≤ n := by omega
  have hn200 : 200 ≤ n := by omega
  -- thresholds fixed before `y`
  obtain ⟨l₀₂, hpiece₂⟩ := LarsenShiftedCarmichael.p246f_piece ℓ₀ hℓ₀ 2 ⟨1, by simp [Nat.ModEq]⟩
  obtain ⟨l₀₀, hpiece₀⟩ := LarsenShiftedCarmichael.p246f_piece ℓ₀ hℓ₀ 0 ⟨0, by simp [Nat.ModEq]⟩
  obtain ⟨y₁, hcfg⟩ := LarsenShiftedCarmichael.p246f_sizes_cfg ι hι hι' ℓ₀ n (2 ^ ((T - 1) * ⌊1 / ι⌋₊))
    (max l₀₂ l₀₀) (b.natAbs + m + q₀ + 2) c (Classical.choose (LarsenShiftedCarmichael.p246f_badsets ι hι n hn1))
    hc hℓ₀ hn200
  obtain ⟨y₂, hsx⟩ := LarsenShiftedCarmichael.p246f_sizes_x ι hι hι' (b.natAbs + m + q₀ + 2)
  refine ⟨max y₁ y₂, fun y hy w t x Q₁ Q₂ K₁ K₂ dstar₁ dstar₂ hw ht hx hQ hdisj hcop hQ₁c hQ₂c hQc hU hmult
    h2w₁ h2w₂ hK₁c hK₁ hK₂c hK₂ => ?_⟩
  obtain ⟨h16, hyx, hx8, hX₀x, hB₀x, hℓ₀y, hsq, hbig, hPx, hpair, hlam⟩ :=
    hcfg y (le_trans (le_max_left _ _) hy) w t x hw ht hx
  obtain ⟨hw1, hB₀ι, hyι, -, hllι, hlog2⟩ := hsx y (le_trans (le_max_right _ _) hy) w t x hw ht hx
  -- elementary sizes
  have hy0 : 0 < y := by linarith
  have hx0 : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  have hX2 : 2 ≤ x ^ ι := by linarith
  have hlx : 1 < Real.log x := by
    rw [Real.lt_log_iff_exp_lt hx0]
    have := Real.exp_one_lt_d9
    norm_num at this
    linarith
  have hLL : 0 < Real.log x * Real.log (Real.log x) := mul_pos (by linarith) (Real.log_pos hlx)
  have hxl3 : 0 < x / Real.log x ^ 3 := div_pos hx0 (pow_pos (by linarith) 3)
  have hY0 : 0 ≤ y ^ (1 / 6 - 2 * ι + (1 / 18 - 3 * ι)) / Real.log y ^ 21 :=
    div_nonneg (Real.rpow_nonneg hy0.le _) (pow_nonneg (Real.log_nonneg (by linarith)) 21)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hQ₁y : (Q₁.card : ℝ) * Real.log 2 ≤ y := by
    have h1 : (Q₁.card : ℝ) ≤ y ^ (1 / 6 - 2 * ι + (1 / 18 - 3 * ι)) / Real.log y ^ 20 := by
      have : (0 : ℝ) ≤ Q₂.card := Nat.cast_nonneg _
      linarith
    exact (mul_le_mul_of_nonneg_right h1 hl2.le).trans hlog2
  have hQ₂y : (Q₂.card : ℝ) * Real.log 2 ≤ y := by
    have h1 : (Q₂.card : ℝ) ≤ y ^ (1 / 6 - 2 * ι + (1 / 18 - 3 * ι)) / Real.log y ^ 20 := by
      have : (0 : ℝ) ≤ Q₁.card := Nat.cast_nonneg _
      linarith
    exact (mul_le_mul_of_nonneg_right h1 hl2.le).trans hlog2
  -- the primes `q`
  have hQp : ∀ q ∈ Q₁ ∪ Q₂, q.Prime := fun q hq => (hQ q hq).1
  have hQ₁p : ∀ q ∈ Q₁, q.Prime := fun q hq => hQp q (Finset.mem_union_left _ hq)
  have hQ₂p : ∀ q ∈ Q₂, q.Prime := fun q hq => hQp q (Finset.mem_union_right _ hq)
  have hQy2 : ∀ q ∈ Q₁ ∪ Q₂, q.Prime ∧ (q : ℝ) ≤ y := fun q hq => ⟨(hQ q hq).1, (hQ q hq).2.2.1⟩
  have hQy4 : ∀ q ∈ Q₁ ∪ Q₂, q.Prime ∧ (q : ℝ) ≤ y ∧ q % 4 = 3 :=
    fun q hq => ⟨(hQ q hq).1, (hQ q hq).2.2.1, (hQ q hq).2.2.2.1⟩
  have hL : (∏ q ∈ Q₁, q) * (∏ q ∈ Q₂, q) = ∏ q ∈ Q₁ ∪ Q₂, q := (Finset.prod_union hdisj).symm
  have hL0 : 0 < ∏ q ∈ Q₁ ∪ Q₂, q := Finset.prod_pos fun q hq => (hQp q hq).pos
  have hL₁0 : 0 < ∏ q ∈ Q₁, q := Finset.prod_pos fun q hq => (hQ₁p q hq).pos
  have hL₂0 : 0 < ∏ q ∈ Q₂, q := Finset.prod_pos fun q hq => (hQ₂p q hq).pos
  -- `λ(L)` and the global numerical conditions
  obtain ⟨hlam4, hlam2, hlamlo, hlamhi, hlogL, -, hφr⟩ := LarsenShiftedCarmichael.p246f_lam y ι (1 / 18 - 3 * ι) h16 hι
    (by linarith) (by linarith) Q₁ Q₂ hdisj (fun q hq => by
      obtain ⟨h0, -, h2, -, -, h5, h6, h7, h8⟩ := hQ q hq
      exact ⟨h0, h2, h5, h6, h7, h8⟩) hQ₁c hQc hU hmult
  obtain ⟨-, hnum, hJle, hl₀lam, hlogLlam, -⟩ := hlam (carLam (∏ q ∈ Q₁ ∪ Q₂, q)) (∏ q ∈ Q₁ ∪ Q₂, q)
    ⌈((y ^ (1 / 6 - 2 * ι + (1 / 18 - 3 * ι)) / Real.log y ^ 21) / w) ^ w /
      (Real.log x * Real.log (Real.log x))⌉₊ hlamlo hlamhi hlogL (Nat.one_le_iff_ne_zero.mpr hL0.ne')
    (by rw [← div_le_iff₀ hLL]; exact Nat.le_ceil _)
  have hJ0 : 0 < carLam (∏ q ∈ Q₁ ∪ Q₂, q) ^ 10 := pow_pos (by omega) 10
  -- one zero-sum choice `Bf` for every pool: all primes `≤ P` coprime to `L`
  obtain ⟨Call, hCall⟩ : ∃ Call : Finset ℕ, Call = (Finset.range (⌊y⌋₊ ^ w * ⌊x⌋₊ + 1 + 1)).filter
      fun p => Nat.Coprime p (∏ q ∈ Q₁ ∪ Q₂, q) := ⟨_, rfl⟩
  obtain ⟨Bf, hBf⟩ := LarsenShiftedCarmichael.p246f_zerosum (∏ q ∈ Q₁ ∪ Q₂, q) ℓ₀ hL0 hℓ₀ Call
    (fun p hp => by rw [hCall] at hp; exact (P246fStage2.mem_filter'.mp hp).2)
    (carLam (∏ q ∈ Q₁ ∪ Q₂, q) ^ 10) hlam2 hnum hJle
  have hCallmem : ∀ p : ℕ, p.Prime → x < p → p ≤ ⌊y⌋₊ ^ w * ⌊x⌋₊ + 1 → p ∈ Call := by
    intro p hp hxp hpP
    rw [hCall]
    exact P246fStage2.mem_filter'.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hpP),
      P246fStage2.coprime_L hQy2 hp (lt_of_le_of_lt hyx hxp)⟩
  have hBfg : ∀ T : Finset ℕ, T.card = carLam (∏ q ∈ Q₁ ∪ Q₂, q) ^ 10 →
      (∀ p ∈ T, p.Prime ∧ x < p ∧ p ≤ ⌊y⌋₊ ^ w * ⌊x⌋₊ + 1) →
      Bf T ⊆ T ∧ ⌈((carLam (∏ q ∈ Q₁ ∪ Q₂, q) ^ 10 : ℕ) : ℝ) / 2⌉₊ ≤ (Bf T).card ∧
      ∏ p ∈ Bf T, p ≤ (⌊y⌋₊ ^ w * ⌊x⌋₊ + 1) ^ (⌈((carLam (∏ q ∈ Q₁ ∪ Q₂, q) ^ 10 : ℕ) : ℝ) / 2⌉₊ +
        carLam (∏ q ∈ Q₁ ∪ Q₂, q) ^ 2) ∧
      (∏ p ∈ Bf T, p) ≡ 1 [MOD ∏ q ∈ Q₁ ∪ Q₂, q] ∧ (Bf T).card ≡ 0 [MOD ℓ₀] := by
    intro T hT hTp
    obtain ⟨h1, h2, h3, h4, h5⟩ := hBf T (Finset.mem_powersetCard.mpr
      ⟨fun p hp => hCallmem p (hTp p hp).1 (hTp p hp).2.1 (hTp p hp).2.2, hT⟩)
    refine ⟨h1, h2, ?_, h4, h5⟩
    calc ∏ p ∈ Bf T, p ≤ (⌊y⌋₊ ^ w * ⌊x⌋₊ + 1) ^ (Bf T).card :=
          Finset.prod_le_pow_card _ _ _ fun p hp => (hTp p (h1 hp)).2.2
      _ ≤ _ := Nat.pow_le_pow_right (by omega) h3.le
  have hBfC : ∀ C : Finset ℕ, (∀ p ∈ C, p.Prime ∧ x < p ∧ p ≤ ⌊y⌋₊ ^ w * ⌊x⌋₊ + 1) →
      ∀ T ∈ C.powersetCard (carLam (∏ q ∈ Q₁ ∪ Q₂, q) ^ 10), Bf T ⊆ T ∧
        (∏ p ∈ Bf T, p) ≡ 1 [MOD ∏ q ∈ Q₁ ∪ Q₂, q] ∧ (Bf T).card ≡ 0 [MOD ℓ₀] := by
    intro C hC T hT
    obtain ⟨hTs, hTc⟩ := Finset.mem_powersetCard.mp hT
    obtain ⟨h1, -, -, h4, h5⟩ := hBfg T hTc fun p hp => hC p (hTs hp)
    exact ⟨h1, h4, h5⟩
  have hcfgC := fun (Cc : ℕ) hCc => (hlam (carLam (∏ q ∈ Q₁ ∪ Q₂, q)) (∏ q ∈ Q₁ ∪ Q₂, q) Cc hlamlo hlamhi hlogL
    (Nat.one_le_iff_ne_zero.mpr hL0.ne') hCc).2.2.2.2.2
  -- the moduli
  have hKs₁ := fun (k : ℕ) (hk : k ∈ K₁) => P246fStage2.kshape hι hx1 hX2 (lt_of_lt_of_le hxl3 (hK₁ k hk).1)
    (hK₁ k hk).2.1 (hK₁ k hk).2.2.1 (hK₁ k hk).2.2.2.1 (fun ℓ hℓ h2 => ((hK₁ k hk).2.2.2.2.2.1 ℓ hℓ h2).2.1)
  have hKs₂ := fun (k : ℕ) (hk : k ∈ K₂) => P246fStage2.kshape hι hx1 hX2 (lt_of_lt_of_le hxl3 (hK₂ k hk).1)
    (hK₂ k hk).2.1 (hK₂ k hk).2.2.1 (hK₂ k hk).2.2.2.1 (fun ℓ hℓ h2 => ((hK₂ k hk).2.2.2.2.2.1 ℓ hℓ h2).2.1)
  have hK₁x : (K₁.card : ℝ) ≤ x := P246fStage2.card_le_x hx0.le fun k hk => ⟨(hKs₁ k hk).1, (hKs₁ k hk).2.1⟩
  have hK₂x : (K₂.card : ℝ) ≤ x := P246fStage2.card_le_x hx0.le fun k hk => ⟨(hKs₂ k hk).1, (hKs₂ k hk).2.1⟩
  -- the pools and their bad sets
  have hPE₁ := fun (k₁ : ℕ) (hk₁ : k₁ ∈ K₁) => P246fStage2.pool_E a ha q₀ a₀ ι hι n hn1 x y hX₀x h16 hyx w hw1
    hsq hbig hPx Q₁ (fun q hq => ⟨(hQ q (Finset.mem_union_left _ hq)).1, (hQ q (Finset.mem_union_left _ hq)).2.1,
      (hQ q (Finset.mem_union_left _ hq)).2.2.1⟩) _ hY0 hQ₁c (by omega) hQ₁y dstar₁ k₁ (hK₁ k₁ hk₁).1
    (hK₁ k₁ hk₁).2.1 (hK₁ k₁ hk₁).2.2.2.2.1 (hK₁ k₁ hk₁).2.2.2.2.2.2.1 _ rfl K₂ _ _ _ _ ℓ₀ Bf hKs₂ hK₂x hJ0
    (fun T hT hTp => ⟨(hBfg T hT hTp).1, (hBfg T hT hTp).2.1, (hBfg T hT hTp).2.2.1⟩) hcfgC hℓ₀
  have hPE₂ := fun (k₂ : ℕ) (hk₂ : k₂ ∈ K₂) => P246fStage2.pool_E a ha q₀ a₀ ι hι n hn1 x y hX₀x h16 hyx w hw1
    hsq hbig hPx Q₂ (fun q hq => ⟨(hQ q (Finset.mem_union_right _ hq)).1, (hQ q (Finset.mem_union_right _ hq)).2.1,
      (hQ q (Finset.mem_union_right _ hq)).2.2.1⟩) _ hY0 hQ₂c (by omega) hQ₂y dstar₂ k₂ (hK₂ k₂ hk₂).1
    (hK₂ k₂ hk₂).2.1 (hK₂ k₂ hk₂).2.2.2.2.1 (hK₂ k₂ hk₂).2.2.2.2.2.2.1 _ rfl K₁ _ _ _ _ ℓ₀ Bf hKs₁ hK₁x hJ0
    (fun T hT hTp => ⟨(hBfg T hT hTp).1, (hBfg T hT hTp).2.1, (hBfg T hT hTp).2.2.1⟩) hcfgC hℓ₀
  choose! E₁ hE₁s hE₁c hE₁g using fun k₁ (hk₁ : k₁ ∈ K₁) => (hPE₁ k₁ hk₁).2.2.2.2.2.2
  choose! E₂ hE₂s hE₂c hE₂g using fun k₂ (hk₂ : k₂ ∈ K₂) => (hPE₂ k₂ hk₂).2.2.2.2.2.2
  -- a pair good both ways
  obtain ⟨k₁, hk₁, k₂, hk₂, hk₂E, hk₁E⟩ := LarsenShiftedCarmichael.p246f_pair K₁ K₂ E₁ E₂ _ _
    (fun k₁ hk₁ => le_trans (by exact_mod_cast Finset.card_le_card Finset.inter_subset_left) (hE₁c k₁ hk₁))
    (fun k₂ hk₂ => le_trans (by exact_mod_cast Finset.card_le_card Finset.inter_subset_left) (hE₂c k₂ hk₂))
    (hpair _ _ hK₁c hK₂c)
  obtain ⟨hC₁p, hC₁d, hC₁card, hC₁lo, hC₁up, hC₁J, -⟩ := hPE₁ k₁ hk₁
  obtain ⟨hC₂p, hC₂d, hC₂card, hC₂lo, hC₂up, hC₂J, -⟩ := hPE₂ k₂ hk₂
  obtain ⟨hNC₁, hcov₁, hL46₁⟩ := hE₁g k₁ hk₁ k₂ hk₂ hk₂E
  obtain ⟨hNC₂, hcov₂, hL46₂⟩ := hE₂g k₂ hk₂ k₁ hk₁ hk₁E
  obtain ⟨-, hk₁x, hk₁e, hk₁min, -, hk₁ℓ, -, hk₁q⟩ := hK₁ k₁ hk₁
  obtain ⟨-, hk₂x, hk₂e, hk₂min, -, hk₂ℓ, -, hk₂q⟩ := hK₂ k₂ hk₂
  obtain ⟨hk₁pos, -, hk₁4, hk₁big, hk₁H⟩ := hKs₁ k₁ hk₁
  obtain ⟨hk₂pos, -, hk₂4, hk₂big, hk₂H⟩ := hKs₂ k₂ hk₂
  have hk₁P := P246fStage2.kprime hk₁e hk₁min
  have hk₂P := P246fStage2.kprime hk₂e hk₂min
  -- the pool primes avoid `L` and the other modulus
  have hC₁L : ∀ p ∈ P246fStage2.poolC a q₀ w dstar₁ Q₁ k₁, Nat.Coprime p (∏ q ∈ Q₁ ∪ Q₂, q) := fun p hp =>
    P246fStage2.coprime_L hQy2 (hC₁p p hp).1 (lt_of_le_of_lt hyx (hC₁p p hp).2.1)
  have hC₂L : ∀ p ∈ P246fStage2.poolC a q₀ w dstar₂ Q₂ k₂, Nat.Coprime p (∏ q ∈ Q₁ ∪ Q₂, q) := fun p hp =>
    P246fStage2.coprime_L hQy2 (hC₂p p hp).1 (lt_of_le_of_lt hyx (hC₂p p hp).2.1)
  have hC₁k : ∀ p ∈ P246fStage2.poolC a q₀ w dstar₁ Q₁ k₁, Nat.Coprime p k₂ := fun p hp =>
    Nat.coprime_of_lt_prime hk₂pos.ne' (by exact_mod_cast lt_of_le_of_lt hk₂x (hC₁p p hp).2.1) (hC₁p p hp).1
  have hC₂k : ∀ p ∈ P246fStage2.poolC a q₀ w dstar₂ Q₂ k₂, Nat.Coprime p k₁ := fun p hp =>
    Nat.coprime_of_lt_prime hk₁pos.ne' (by exact_mod_cast lt_of_le_of_lt hk₁x (hC₂p p hp).2.1) (hC₂p p hp).1
  have hC₁3 : ∀ p ∈ P246fStage2.poolC a q₀ w dstar₁ Q₁ k₁, p.Prime ∧ x < p ∧ p ≤ ⌊y⌋₊ ^ w * ⌊x⌋₊ + 1 :=
    fun p hp => ⟨(hC₁p p hp).1, (hC₁p p hp).2.1, (hC₁p p hp).2.2.1⟩
  have hC₂3 : ∀ p ∈ P246fStage2.poolC a q₀ w dstar₂ Q₂ k₂, p.Prime ∧ x < p ∧ p ≤ ⌊y⌋₊ ^ w * ⌊x⌋₊ + 1 :=
    fun p hp => ⟨(hC₂p p hp).1, (hC₂p p hp).2.1, (hC₂p p hp).2.2.1⟩
  have hq1 : (P246fStage2.poolP a q₀ w dstar₁ Q₁ k₁).card ≤ 2 * (P246fStage2.poolC a q₀ w dstar₁ Q₁ k₁).card := by
    rw [hC₁card]; omega
  have hq2 : (P246fStage2.poolP a q₀ w dstar₂ Q₂ k₂).card ≤ 2 * (P246fStage2.poolC a q₀ w dstar₂ Q₂ k₂).card := by
    rw [hC₂card]; omega
  -- `τ ≡ b / m` modulo `k₁ k₂ L`
  have hmX : (m : ℝ) < x ^ ι :=
    lt_of_le_of_lt (by exact_mod_cast (by omega : m ≤ b.natAbs + m + q₀ + 2)) hB₀ι
  have hbX : (b.natAbs : ℝ) < x ^ ι :=
    lt_of_le_of_lt (by exact_mod_cast (by omega : b.natAbs ≤ b.natAbs + m + q₀ + 2)) hB₀ι
  have hbne : b ≠ 0 := by
    rintro rfl
    obtain ⟨c', hc'⟩ := hb
    omega
  have hbk₁ : Nat.Coprime b.natAbs k₁ :=
    P246fStage2.coprime_small (Int.natAbs_pos.mpr hbne) (Int.natAbs_odd.mpr hb) hbX hk₁P
  have hbk₂ : Nat.Coprime b.natAbs k₂ :=
    P246fStage2.coprime_small (Int.natAbs_pos.mpr hbne) (Int.natAbs_odd.mpr hb) hbX hk₂P
  have hmM : Nat.Coprime m (k₁ * k₂ * ∏ q ∈ Q₁ ∪ Q₂, q) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right (P246fStage2.coprime_small hm hmo hmX hk₁P)
      (P246fStage2.coprime_small hm hmo hmX hk₂P))
      (Nat.Coprime.prod_right fun q hq => P246fStage2.coprime_m_q (hQ q hq).1 (hQ q hq).2.2.2.2.1)
  obtain ⟨τ, hτ⟩ := P246fStage2.tau_exists b m (k₁ * k₂ * ∏ q ∈ Q₁ ∪ Q₂, q)
    (Nat.mul_pos (Nat.mul_pos hk₁pos hk₂pos) hL0) hmM
  have hdvdM : ∀ d : ℕ, d ∣ k₁ * k₂ * ∏ q ∈ Q₁ ∪ Q₂, q → (m : ℤ) * τ ≡ b [ZMOD (d : ℤ)] := fun d hd =>
    Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr hd) hτ
  have hτ₁ := hdvdM (k₁ * ∏ q ∈ Q₁, q) ⟨k₂ * ∏ q ∈ Q₂, q, by rw [← hL]; ring⟩
  have hτ₂ := hdvdM (k₂ * ∏ q ∈ Q₂, q) ⟨k₁ * ∏ q ∈ Q₁, q, by rw [← hL]; ring⟩
  have hsq₁ := LarsenShiftedCarmichael.p246f_square Q₁ hQ₁p b m τ
    (fun q hq => (hQ q (Finset.mem_union_left _ hq)).2.2.2.2.1)
    (hdvdM (∏ q ∈ Q₁, q) ⟨k₁ * k₂ * ∏ q ∈ Q₂, q, by rw [← hL]; ring⟩)
  have hsq₂ := LarsenShiftedCarmichael.p246f_square Q₂ hQ₂p b m τ
    (fun q hq => (hQ q (Finset.mem_union_right _ hq)).2.2.2.2.1)
    (hdvdM (∏ q ∈ Q₂, q) ⟨k₁ * k₂ * ∏ q ∈ Q₁, q, by rw [← hL]; ring⟩)
  have hτk₁ : Nat.Coprime τ k₁ := P246fStage2.tau_coprime hbk₁ ⟨k₂ * ∏ q ∈ Q₁ ∪ Q₂, q, by ring⟩ hτ
  have hτk₂ : Nat.Coprime τ k₂ := P246fStage2.tau_coprime hbk₂ ⟨k₁ * ∏ q ∈ Q₁ ∪ Q₂, q, by ring⟩ hτ
  -- the fixed pieces
  have hQpc : ∀ q ∈ Q₁ ∪ Q₂, q.Prime ∧ Odd ((q - 1) / 2) ∧ Nat.Coprime ((q - 1) / 2) ℓ₀ := by
    intro q hq
    obtain ⟨h0, -, -, -, -, h5, -, -, h8⟩ := hQ q hq
    refine ⟨h0, h5, Nat.coprime_of_dvd fun p hp hpd hpℓ => ?_⟩
    have hpf : p ∈ ((q - 1) / 2).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, hpd, by obtain ⟨c', hc'⟩ := h5; omega⟩
    have h1 := h8 p hpf
    have h2 : (p : ℝ) ≤ ℓ₀ := by exact_mod_cast Nat.le_of_dvd hℓ₀ hpℓ
    linarith
  obtain ⟨A₁, hA₁C, hA₁card, hA₁L₁, hA₁L₂, hA₁ℓ, mo₁, hmo₁, hA₁τ⟩ := hpiece₂ Q₁ Q₂
    (P246fStage2.poolC a q₀ w dstar₁ Q₁ k₁) k₂ τ (2 ^ ((T - 1) * ⌊1 / ι⌋₊)) Bf hQpc hdisj hcop
    (le_trans (le_max_left _ _) hl₀lam) hlogLlam (fun p hp => ⟨(hC₁p p hp).1, hC₁L p hp⟩) hC₁J
    (hk₁q _ (Finset.Subset.refl _) hq1) (hBfC _ hC₁3) hsq₂.1 hsq₂.2 hτk₂ hL46₁
  have hUc : Q₂ ∪ Q₁ = Q₁ ∪ Q₂ := Finset.union_comm _ _
  have hpc := hpiece₀ Q₂ Q₁ (P246fStage2.poolC a q₀ w dstar₂ Q₂ k₂) k₁ τ (2 ^ ((T - 1) * ⌊1 / ι⌋₊)) Bf
  rw [hUc] at hpc
  obtain ⟨A₂, hA₂C, hA₂card, hA₂L₂, hA₂L₁, hA₂ℓ, mo₂, hmo₂, hA₂τ⟩ := hpc hQpc hdisj.symm
    (fun q₂ hq₂ q₁ hq₁ => (hcop q₁ hq₁ q₂ hq₂).symm) (le_trans (le_max_right _ _) hl₀lam) hlogLlam
    (fun p hp => ⟨(hC₂p p hp).1, hC₂L p hp⟩) hC₂J (hk₂q _ (Finset.Subset.refl _) hq2) (hBfC _ hC₂3)
    hsq₁.1 hsq₁.2 hτk₁ hL46₂
  -- (NC) up to `log x (log log x)^3`
  have hNC₁' := LarsenShiftedCarmichael.p246f_ncgap k₂ hk₂pos hk₂4 (Real.log x / Real.log (Real.log x) ^ 3)
    (Real.log x * Real.log (Real.log x) ^ 3) (fun ℓ hℓ hd => (lt_trans hllι (hk₂big ℓ hℓ hd)).le)
    (fun ℓ hℓ h2 => (hk₂ℓ ℓ hℓ h2).1) _ _ hNC₁
  have hNC₂' := LarsenShiftedCarmichael.p246f_ncgap k₁ hk₁pos hk₁4 (Real.log x / Real.log (Real.log x) ^ 3)
    (Real.log x * Real.log (Real.log x) ^ 3) (fun ℓ hℓ hd => (lt_trans hllι (hk₁big ℓ hℓ hd)).le)
    (fun ℓ hℓ h2 => (hk₁ℓ ℓ hℓ h2).1) _ _ hNC₂
  -- the odd primes of `φ(L)`
  have hφ : ∀ r ∈ (Nat.totient (∏ q ∈ Q₁ ∪ Q₂, q)).primeFactors, r ≠ 2 →
      ¬ r ∣ Nat.totient k₁ * ℓ₀ ∧ ¬ r ∣ Nat.totient k₂ * ℓ₀ := by
    intro r hr hr2
    have hrℓ : ℓ₀ < r := by
      have : (ℓ₀ : ℝ) < r := lt_of_lt_of_le hℓ₀y (hφr r hr hr2)
      exact_mod_cast this
    exact ⟨P246fStage2.phi_cond hQy2 hyι hk₁pos.ne' hk₁P (fun ℓ hℓ h2 => (hk₁ℓ ℓ hℓ h2).2.2) hr hr2 hrℓ hℓ₀,
      P246fStage2.phi_cond hQy2 hyι hk₂pos.ne' hk₂P (fun ℓ hℓ h2 => (hk₂ℓ ℓ hℓ h2).2.2) hr hr2 hrℓ hℓ₀⟩
  have hcopL : Nat.Coprime (∏ q ∈ Q₁, q) (∏ q ∈ Q₂, q) :=
    Nat.Coprime.prod_left fun q₁ hq₁ => Nat.Coprime.prod_right fun q₂ hq₂ =>
      (Nat.coprime_primes (hQ₁p q₁ hq₁) (hQ₂p q₂ hq₂)).mpr fun h =>
        Finset.disjoint_left.mp hdisj hq₁ (by rw [h]; exact hq₂)
  refine ⟨∏ q ∈ Q₁, q, ∏ q ∈ Q₂, q, k₁, k₂, τ, mo₁, mo₂, P246fStage2.poolC a q₀ w dstar₁ Q₁ k₁,
    P246fStage2.poolC a q₀ w dstar₂ Q₂ k₂, A₁, A₂, ?_⟩
  rw [hL]
  exact ⟨hL₁0, hL₂0, hcopL, hlam4, hlamlo, hlamhi, hlogL, hk₁pos, hk₂pos, hk₁x, hk₂x,
    P246fStage2.coprime_k_L hQy4 hyι hk₁P, P246fStage2.coprime_k_L hQy4 hyι hk₂P, hφ, hk₁H, hk₂H,
    hB₀x, h16, hyx, P246fStage2.disj_pools hQy4 hdisj hyι hw1 hk₂P hC₁d hC₂d,
    fun p hp => ⟨(hC₁p p hp).1, (hC₁p p hp).2.1, (hC₁p p hp).2.2.1, (hC₁p p hp).2.2.2.1, (hC₁p p hp).2.2.2.2,
      hC₁L p hp, hC₁k p hp⟩,
    fun p hp => ⟨(hC₂p p hp).1, (hC₂p p hp).2.1, (hC₂p p hp).2.2.1, (hC₂p p hp).2.2.2.1, (hC₂p p hp).2.2.2.2,
      hC₂L p hp, hC₂k p hp⟩,
    hC₁lo, hC₂lo, hC₁up, hC₂up, hNC₁', hNC₂', hcov₁, hcov₂, hτk₁, hτk₂, hτ₁, hτ₂,
    hA₁C, hA₂C, hA₁card, hA₂card, hA₁L₁, hA₁L₂, hA₁ℓ, hA₂L₁, hA₂L₂, hA₂ℓ, hmo₁, hA₁τ, hmo₂, hA₂τ⟩
