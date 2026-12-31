/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.larsen_lemma_16_17`, Prove2Me theorem df0f11a8-5257-5179-805d-37352dcad66f
  https://prove2.me/theorems/df0f11a8-5257-5179-805d-37352dcad66f
Submission eefbcde6-0dab-4d05-ad84-afca909fb11c by vincentmele,
  submitted 2026-12-29 19:27 UTC, accepted 2026-12-29 19:30 UTC.
Statement by vincentmele, published 2026-12-29 18:25 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-29 19:30 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_larsen_lemma_16_17`;
  23 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3

namespace P257E4
open LarsenShiftedCarmichael

/-! ### Carmichael's function (Mathlib's `ArithmeticFunction.carmichael` is the exponent of the unit group) -/

private lemma carLam_eq {n : ℕ} (hn : n ≠ 0) : carLam n = ArithmeticFunction.carmichael n :=
  (ArithmeticFunction.carmichael_eq_exponent hn).symm

private lemma carLam_dvd_totient {n : ℕ} (hn : n ≠ 0) : carLam n ∣ Nat.totient n := by
  rw [carLam_eq hn]; exact ArithmeticFunction.carmichael_dvd_totient n

private lemma carLam_dvd {a b : ℕ} (h : a ∣ b) (hb : b ≠ 0) : carLam a ∣ carLam b := by
  have ha : a ≠ 0 := fun h0 => hb (by simpa [h0] using h)
  rw [carLam_eq ha, carLam_eq hb]; exact ArithmeticFunction.carmichael_dvd h

private lemma carLam_mul_dvd {a b : ℕ} (h : Nat.Coprime a b) (ha : a ≠ 0) (hb : b ≠ 0) :
    carLam (a * b) ∣ Nat.lcm (carLam a) (carLam b) := by
  rw [carLam_eq (Nat.mul_ne_zero ha hb), carLam_eq ha, carLam_eq hb, ArithmeticFunction.carmichael_mul h]

private lemma prime_pred_dvd_carLam {l g : ℕ} (hl : l.Prime) (hl2 : l ≠ 2) (hg : l ∣ g) (hg0 : g ≠ 0) :
    l - 1 ∣ carLam g := by
  have h1 := carLam_dvd hg hg0
  have h2 : carLam l = l - 1 := by
    rw [carLam_eq hl.ne_zero]
    have := ArithmeticFunction.carmichael_pow_of_prime_ne_two 1 hl hl2
    simpa [Nat.totient_prime hl] using this
  rwa [h2] at h1

/-! ### Arithmetic of the residues modulo 12 -/

private lemma prime_factors_pm1 : ∀ n : ℕ, n ≠ 0 → (∀ p, p.Prime → p ∣ n → p % 12 = 1 ∨ p % 12 = 11) →
    (n % 12 = 1 ∨ n % 12 = 11) := by
  intro n
  induction n using Nat.recOnMul with
  | zero => simp
  | one => intro _ _; left; rfl
  | prime p hp => intro _ h; exact h p hp dvd_rfl
  | mul a b iha ihb =>
    intro hne h
    have ha : a ≠ 0 := fun h0 => hne (by simp [h0])
    have hb : b ≠ 0 := fun h0 => hne (by simp [h0])
    have h1 := iha ha (fun p hp hd => h p hp (dvd_mul_of_dvd_left hd b))
    have h2 := ihb hb (fun p hp hd => h p hp (dvd_mul_of_dvd_right hd a))
    rw [Nat.mul_mod]
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] <;> simp

private lemma exists_bad_prime {g : ℕ} (hg : g % 12 = 5 ∨ g % 12 = 7) :
    ∃ l, l.Prime ∧ l ∣ g ∧ (l % 12 = 5 ∨ l % 12 = 7) := by
  by_contra hcon
  push Not at hcon
  have hg0 : g ≠ 0 := by omega
  have := prime_factors_pm1 g hg0 (fun l hl hld => by
    have hc := hcon l hl hld
    have h2 : l % 2 = 1 := by
      by_contra hh
      have h2l : 2 ∣ l := by omega
      have h2g : 2 ∣ g := dvd_trans h2l hld
      omega
    have h3 : l % 3 ≠ 0 := by
      intro hh
      have h3l : 3 ∣ l := by omega
      have h3g : 3 ∣ g := dvd_trans h3l hld
      omega
    omega)
  omega

/-! ### gcd of an lcm -/

private lemma gcd_lcm_dvd {a b m : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hm : m ≠ 0) :
    Nat.gcd (Nat.lcm a b) m ∣ Nat.lcm (Nat.gcd a m) (Nat.gcd b m) := by
  have hl : Nat.lcm a b ≠ 0 := Nat.lcm_ne_zero ha hb
  have hga : Nat.gcd a m ≠ 0 := by positivity
  have hgb : Nat.gcd b m ≠ 0 := by positivity
  rw [← Nat.factorization_le_iff_dvd (by positivity) (Nat.lcm_ne_zero hga hgb),
    Nat.factorization_gcd hl hm, Nat.factorization_lcm ha hb, Nat.factorization_lcm hga hgb,
    Nat.factorization_gcd ha hm, Nat.factorization_gcd hb hm]
  rw [Finsupp.le_def]; intro x
  simp only [Finsupp.inf_apply, Finsupp.sup_apply]
  omega

/-! ### A prime in a suitable class -/

private lemma exists_prime_special (m : ℕ) (hm : 0 < m) (s : ℕ) (hs : s = 4 ∨ s = 6) (N : ℕ) :
    ∃ p : ℕ, N < p ∧ p.Prime ∧ p % 12 = 1 + s ∧ Nat.gcd (p - 1) m ∣ s := by
  obtain ⟨i, m1, h2m1, hm1⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' 2 (by norm_num)
  have hm10 : m1 ≠ 0 := fun h => by simp [h] at hm1; omega
  obtain ⟨j, v, h3v, hv⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm10 3 (by norm_num)
  have h2v : ¬ 2 ∣ v := fun h => h2m1 (hv ▸ dvd_mul_of_dvd_right h _)
  have hc2 : Nat.Coprime 2 v := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 h2v
  have hc3 : Nat.Coprime 3 v := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h3v
  set A := 2 ^ (i + 2) * 3 ^ (j + 1) with hA
  have hAv : Nat.Coprime A v := Nat.Coprime.mul_left (Nat.Coprime.pow_left _ hc2) (Nat.Coprime.pow_left _ hc3)
  obtain ⟨k, hk1, hk2⟩ := Nat.chineseRemainder hAv (1 + s) 2
  have hs5 : Nat.Coprime (1 + s) A := by
    rw [hA]
    apply Nat.Coprime.mul_right <;> apply Nat.Coprime.pow_right <;> rcases hs with rfl | rfl <;> norm_num
  have hkA : Nat.Coprime k A := by
    have := hk1.gcd_eq
    unfold Nat.Coprime; rw [this]; exact hs5
  have hkv : Nat.Coprime k v := by
    have := hk2.gcd_eq
    unfold Nat.Coprime; rw [this]; exact hc2
  have hq : A * v ≠ 0 := by
    have hA0 : A ≠ 0 := by positivity
    have hv0 : v ≠ 0 := fun h => by simp [h] at hv; omega
    positivity
  have : NeZero (A * v) := ⟨hq⟩
  have hunit : IsUnit ((k : ℕ) : ZMod (A * v)) := (ZMod.isUnit_iff_coprime k (A * v)).2 (Nat.Coprime.mul_right hkA hkv)
  obtain ⟨p, hpN, hp, hpk⟩ := Nat.forall_exists_prime_gt_and_eq_mod hunit N
  have hpq : p ≡ k [MOD A * v] := (ZMod.natCast_eq_natCast_iff p k (A * v)).1 hpk
  have hpA : p ≡ 1 + s [MOD A] := (hpq.of_mul_right v).trans hk1
  have hpv : p ≡ 2 [MOD v] := (hpq.of_mul_left A).trans hk2
  have h12A : 12 ∣ A := by
    have h1 : 2 ^ 2 ∣ 2 ^ (i + 2) := pow_dvd_pow 2 (by omega)
    have h2 : 3 ^ 1 ∣ 3 ^ (j + 1) := pow_dvd_pow 3 (by omega)
    have := mul_dvd_mul h1 h2
    norm_num at this; exact this
  refine ⟨p, hpN, hp, ?_, ?_⟩
  · have := (hpA.of_dvd h12A).symm
    have h' : (1 + s) % 12 = p % 12 := this
    rcases hs with rfl | rfl <;> omega
  · have hp2 := hp.two_le
    have hpA' : p - 1 ≡ s [MOD A] := by
      apply Nat.ModEq.add_right_cancel' 1
      rw [Nat.sub_add_cancel (by omega)]
      simpa [add_comm] using hpA
    have hpv' : p - 1 ≡ 1 [MOD v] := by
      apply Nat.ModEq.add_right_cancel' 1
      rw [Nat.sub_add_cancel (by omega)]
      exact hpv
    have hg1 : Nat.gcd (p - 1) A ∣ s := by
      rw [hpA'.gcd_eq]; exact Nat.gcd_dvd_left _ _
    have hg2 : Nat.gcd (p - 1) v = 1 := by
      rw [hpv'.gcd_eq]; simp
    have hmdvd : m ∣ A * v := by
      rw [hm1, hv]
      exact Dvd.intro 12 (by rw [hA]; ring)
    calc Nat.gcd (p - 1) m ∣ Nat.gcd (p - 1) (A * v) := Nat.gcd_dvd_gcd_of_dvd_right _ hmdvd
      _ = Nat.gcd (p - 1) A * Nat.gcd (p - 1) v := Nat.Coprime.gcd_mul _ hAv
      _ ∣ s := by rw [hg2, mul_one]; exact hg1

/-! ### The decomposition `r = g u`, `m = g k` -/

private lemma decomp (r : ℤ) (m : ℕ) (hm : 0 < m) :
    ∃ (u : ℤ) (k : ℕ), r = (Int.gcd r m : ℤ) * u ∧ m = Int.gcd r m * k ∧
      r / (Int.gcd r m : ℤ) = u ∧ m / Int.gcd r m = k ∧ Int.gcd u k = 1 ∧ 0 < Int.gcd r m := by
  have hg : 0 < Int.gcd r m := Int.gcd_pos_of_ne_zero_right r (by exact_mod_cast hm.ne')
  obtain ⟨u, hu⟩ := Int.gcd_dvd_left (a := r) (b := (m : ℤ))
  have hdm : Int.gcd r m ∣ m := by
    have := Int.gcd_dvd_right (a := r) (b := (m : ℤ))
    exact_mod_cast this
  obtain ⟨k, hk⟩ := hdm
  have hk' : (m : ℤ) = (Int.gcd r m : ℤ) * (k : ℤ) := by exact_mod_cast hk
  refine ⟨u, k, hu, hk, ?_, ?_, ?_, hg⟩
  · have := Int.mul_ediv_cancel_left u (a := (Int.gcd r m : ℤ)) (by exact_mod_cast hg.ne')
    rw [← hu] at this; exact this
  · exact Nat.div_eq_of_eq_mul_left hg (hk.trans (Nat.mul_comm _ _))
  · have h := Int.gcd_mul_left (Int.gcd r m : ℤ) u (k : ℤ)
    rw [← hu, ← hk'] at h
    simp only [Int.natAbs_natCast] at h
    have h2 : Int.gcd r m * 1 = Int.gcd r m * Int.gcd u k := by rw [mul_one]; exact h
    exact (Nat.eq_of_mul_eq_mul_left hg h2).symm

/-! ### The conditions (9.8) -/

private def FirstOK (r : ℤ) (m : ℕ) : Prop := ∃ t : ℤ, PlusMinusOne12 t ∧ Mod12First r m t
private def SecondOK (r : ℤ) (m : ℕ) : Prop := ∃ t : ℤ, PlusMinusOne12 t ∧ Mod12Second r m t

private lemma first_ok_of {r : ℤ} {m : ℕ} (hm : 0 < m)
    (h : 12 ∣ m / Int.gcd r m → PlusMinusOne12 (r / (Int.gcd r m : ℤ))) : FirstOK r m := by
  by_cases h12 : 12 ∣ m / Int.gcd r m
  · exact ⟨_, h h12, Int.ModEq.refl _⟩
  obtain ⟨u, k, hu, hk, hu', hk', hcop, hg⟩ := decomp r m hm
  unfold FirstOK Mod12First
  rw [hu', hk']
  rw [hk'] at h12
  have h2 : 2 ∣ k → ¬ (2 : ℤ) ∣ u := by
    intro hk2 hu2
    have : 2 ∣ Int.gcd u k := Int.dvd_gcd (c := 2) (by exact_mod_cast hu2) (by exact_mod_cast hk2)
    rw [hcop] at this; omega
  have h3 : 3 ∣ k → ¬ (3 : ℤ) ∣ u := by
    intro hk3 hu3
    have : 3 ∣ Int.gcd u k := Int.dvd_gcd (c := 3) (by exact_mod_cast hu3) (by exact_mod_cast hk3)
    rw [hcop] at this; omega
  have hd12 : Nat.gcd k 12 ∣ 12 := Nat.gcd_dvd_right _ _
  have hdk : Nat.gcd k 12 ∣ k := Nat.gcd_dvd_left _ _
  have hne : Nat.gcd k 12 ≠ 12 := fun h => h12 (h ▸ hdk)
  generalize Nat.gcd k 12 = d at hd12 hdk hne
  have hd : d ≤ 12 := Nat.le_of_dvd (by norm_num) hd12
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd12 (by norm_num)
  have e2 : 2 ∣ d → ¬ (2 : ℤ) ∣ u := fun h => h2 (dvd_trans h hdk)
  have e3 : 3 ∣ d → ¬ (3 : ℤ) ∣ u := fun h => h3 (dvd_trans h hdk)
  have p1 : PlusMinusOne12 1 := Or.inl rfl
  have p11 : PlusMinusOne12 11 := Or.inr rfl
  interval_cases d <;> simp only [Nat.reduceDvd] at hd12 <;> first | omega | skip
  · exact ⟨1, p1, by simp [Int.ModEq]⟩
  · have := e2 (by norm_num)
    exact ⟨1, p1, by unfold Int.ModEq; omega⟩
  · have := e3 (by norm_num)
    by_cases hh : u % 3 = 1
    · exact ⟨1, p1, by unfold Int.ModEq; omega⟩
    · exact ⟨11, p11, by unfold Int.ModEq; omega⟩
  · have := e2 (by norm_num)
    by_cases hh : u % 4 = 1
    · exact ⟨1, p1, by unfold Int.ModEq; omega⟩
    · exact ⟨11, p11, by unfold Int.ModEq; omega⟩
  · have := e2 (by norm_num)
    have := e3 (by norm_num)
    by_cases hh : u % 6 = 1
    · exact ⟨1, p1, by unfold Int.ModEq; omega⟩
    · exact ⟨11, p11, by unfold Int.ModEq; omega⟩

private lemma second_ok_of_pm {r : ℤ} {m : ℕ} (h : PlusMinusOne12 (Int.gcd r m : ℤ)) : SecondOK r m := by
  refine ⟨_, h, ?_⟩
  unfold Mod12Second
  have h12 : (Int.gcd r m : ℤ) * (Int.gcd r m : ℤ) ≡ 1 [ZMOD 12] := by
    rcases h with h | h
    · simpa using h.mul h
    · exact (h.mul h).trans (by unfold Int.ModEq; norm_num)
  exact h12.of_dvd (by exact_mod_cast Nat.gcd_dvd_right _ _)

private lemma second_ok_of {r : ℤ} {m : ℕ} (hm : 0 < m) (hc : IsCompatible r m)
    (h : 12 ∣ carLam (Int.gcd r m) → PlusMinusOne12 (Int.gcd r m : ℤ)) : SecondOK r m := by
  by_cases hpm : PlusMinusOne12 (Int.gcd r m : ℤ)
  · exact second_ok_of_pm hpm
  have h12 : ¬ 12 ∣ carLam (Int.gcd r m) := fun hh => hpm (h hh)
  have hcop := hc.1
  have hg0 : Int.gcd r m ≠ 0 := (Int.gcd_pos_of_ne_zero_right r (by exact_mod_cast hm.ne')).ne'
  have hL := carLam_dvd_totient hg0
  unfold SecondOK Mod12Second
  generalize Int.gcd r m = g at hcop hL h12 hpm hg0 ⊢
  have hg2 : ¬ 2 ∣ g := by
    intro h2
    have : 2 ∣ Nat.gcd g (2 * Nat.totient g) := Nat.dvd_gcd h2 (dvd_mul_right _ _)
    rw [hcop] at this; omega
  have hg3 : 3 ∣ carLam g → ¬ 3 ∣ g := by
    intro h3L h3
    have h3 : 3 ∣ Nat.gcd g (2 * Nat.totient g) :=
      Nat.dvd_gcd h3 (dvd_mul_of_dvd_right (dvd_trans h3L hL) _)
    rw [hcop] at h3; omega
  have hd12 : Nat.gcd (carLam g) 12 ∣ 12 := Nat.gcd_dvd_right _ _
  have hdk : Nat.gcd (carLam g) 12 ∣ carLam g := Nat.gcd_dvd_left _ _
  have hne : Nat.gcd (carLam g) 12 ≠ 12 := fun h => h12 (h ▸ hdk)
  generalize Nat.gcd (carLam g) 12 = d at hd12 hdk hne
  generalize carLam g = L at hdk hg3
  have hd : d ≤ 12 := Nat.le_of_dvd (by norm_num) hd12
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd12 (by norm_num)
  have e3 : 3 ∣ d → ¬ 3 ∣ g := fun h => hg3 (dvd_trans h hdk)
  have p1 : PlusMinusOne12 1 := Or.inl rfl
  have p11 : PlusMinusOne12 11 := Or.inr rfl
  interval_cases d <;> simp only [Nat.reduceDvd] at hd12 <;> first | omega | skip
  · exact ⟨1, p1, by simp [Int.ModEq]⟩
  · exact ⟨1, p1, by unfold Int.ModEq; omega⟩
  · have := e3 (by norm_num)
    by_cases hh : g % 3 = 1
    · exact ⟨1, p1, by unfold Int.ModEq; omega⟩
    · exact ⟨11, p11, by unfold Int.ModEq; omega⟩
  · by_cases hh : g % 4 = 1
    · exact ⟨1, p1, by unfold Int.ModEq; omega⟩
    · exact ⟨11, p11, by unfold Int.ModEq; omega⟩
  · have := e3 (by norm_num)
    by_cases hh : g % 6 = 1
    · exact ⟨1, p1, by unfold Int.ModEq; omega⟩
    · have h5 : g % 6 = 5 := by omega
      exact ⟨11, p11, by unfold Int.ModEq; omega⟩

private lemma carLam_pos {n : ℕ} (hn : n ≠ 0) : 0 < carLam n := by
  have : NeZero n := ⟨hn⟩
  unfold carLam
  exact Monoid.exponent_pos.2 Monoid.ExponentExists.of_finite

/-! ### Adjoining a prime to the progression -/

private lemma ext_step {r : ℤ} {m : ℕ} (hm : 0 < m) (hc : IsCompatible r m) {p : ℕ} (hp : p.Prime)
    (hpm : m < p) (hp2 : p % 2 = 1) (hgc : ((Nat.gcd (p - 1) m : ℕ) : ℤ) ∣ r - 1) :
    ∃ (r' b : ℤ), r' ≡ r [ZMOD m] ∧ Int.gcd r' ((p * m : ℕ) : ℤ) = p * Int.gcd r m ∧
      r' / ((p * Int.gcd r m : ℕ) : ℤ) = (r / (Int.gcd r m : ℤ)) * b ∧
      (p : ℤ) * b ≡ 1 [ZMOD m] ∧
      Nat.gcd (p * Int.gcd r m) (2 * Nat.totient (p * Int.gcd r m)) = 1 ∧
      ((Nat.gcd (carLam (p * Int.gcd r m)) (p * m) : ℕ) : ℤ) ∣ r' - 1 := by
  obtain ⟨u, k, hu, hk, hu', hk', hcop, hg⟩ := decomp r m hm
  have hc1 := hc.1
  have hc2 := hc.2.1
  have hgdvd : ((Int.gcd r m : ℕ) : ℤ) ∣ r := Int.gcd_dvd_left r (m : ℤ)
  set g := Int.gcd r m with hgdef
  have hp2' := hp.two_le
  have hgm : g ≤ m := Nat.le_of_dvd hm ⟨k, hk⟩
  have hgp : g < p := by omega
  have hpg : Nat.Coprime p g :=
    (Nat.Prime.coprime_iff_not_dvd hp).2 (fun h => by have := Nat.le_of_dvd hg h; omega)
  have hmp : Nat.Coprime m p :=
    ((Nat.Prime.coprime_iff_not_dvd hp).2 (fun h => by have := Nat.le_of_dvd hm h; omega)).symm
  obtain ⟨a, b, hab⟩ : IsCoprime (m : ℤ) (p : ℤ) := Nat.isCoprime_iff_coprime.2 hmp
  have hk' : (m : ℤ) = (g : ℤ) * (k : ℤ) := by exact_mod_cast hk
  have hpb : (p : ℤ) * b ≡ 1 [ZMOD m] := Int.modEq_iff_dvd.2 ⟨a, by linarith⟩
  have hbk : IsCoprime b (k : ℤ) := ⟨p, a * g, by linear_combination hab - a * hk'⟩
  have huk : IsCoprime u (k : ℤ) := Int.isCoprime_iff_gcd_eq_one.2 hcop
  have hubk : IsCoprime (u * b) (k : ℤ) := huk.mul_left hbk
  have e1 : r * p * b = ((p * g : ℕ) : ℤ) * (u * b) := by
    push_cast; linear_combination ((p : ℤ) * b) * hu
  have e2 : ((p * m : ℕ) : ℤ) = ((p * g : ℕ) : ℤ) * (k : ℤ) := by
    push_cast; linear_combination (p : ℤ) * hk'
  have hmod : r * p * b ≡ r [ZMOD m] := by
    have := hpb.mul_left r
    simpa [mul_assoc] using this
  have hg' : Int.gcd (r * p * b) ((p * m : ℕ) : ℤ) = p * g := by
    rw [e1, e2, Int.gcd_mul_left, Int.isCoprime_iff_gcd_eq_one.1 hubk]
    simp [Int.natAbs_mul]
  refine ⟨r * p * b, b, hmod, hg', ?_, hpb, ?_, ?_⟩
  · rw [e1, hu']
    exact Int.mul_ediv_cancel_left _ (by exact_mod_cast (Nat.mul_pos hp.pos hg).ne')
  · -- the gcd condition
    have hφ : Nat.totient (p * g) = (p - 1) * Nat.totient g := by
      rw [Nat.totient_mul hpg, Nat.totient_prime hp]
    rw [hφ]
    have hg2 := (Nat.coprime_mul_iff_right.1 hc1)
    have hgp1 : Nat.Coprime g (p - 1) := by
      have h1 : ((Nat.gcd g (p - 1) : ℕ) : ℤ) ∣ r :=
        dvd_trans (by exact_mod_cast Nat.gcd_dvd_left g (p - 1)) hgdvd
      have h2 : ((Nat.gcd g (p - 1) : ℕ) : ℤ) ∣ r - 1 := by
        refine dvd_trans ?_ hgc
        exact_mod_cast Nat.dvd_gcd (Nat.gcd_dvd_right g (p - 1))
          (dvd_trans (Nat.gcd_dvd_left g (p - 1)) ⟨k, hk⟩)
      have h3 := dvd_sub h1 h2
      have h4 : ((Nat.gcd g (p - 1) : ℕ) : ℤ) ∣ 1 := by simpa using h3
      exact Int.natCast_dvd_natCast.1 (by simpa using h4) |> Nat.eq_one_of_dvd_one
    have hpφ : Nat.Coprime p (Nat.totient g) :=
      (Nat.Prime.coprime_iff_not_dvd hp).2 (fun h => by
        have := Nat.le_of_dvd (Nat.totient_pos.2 hg) h
        have := Nat.totient_le g
        omega)
    refine Nat.Coprime.mul_left ?_ ?_
    · refine Nat.Coprime.mul_right ?_ (Nat.Coprime.mul_right ?_ hpφ)
      · exact (Nat.Prime.coprime_iff_not_dvd hp).2 (fun h => by
          have := Nat.le_of_dvd (by norm_num) h; omega)
      · exact (Nat.Prime.coprime_iff_not_dvd hp).2 (fun h => by
          have := Nat.le_of_dvd (by omega) h; omega)
    · exact Nat.Coprime.mul_right hg2.1 (Nat.Coprime.mul_right hgp1 hg2.2)
  · -- the carmichael condition
    have hg0 : g ≠ 0 := hg.ne'
    have hp1 : carLam p ∣ p - 1 := by
      have := carLam_dvd_totient hp.ne_zero
      rwa [Nat.totient_prime hp] at this
    have hcar : carLam (p * g) ∣ Nat.lcm (p - 1) (carLam g) :=
      (carLam_mul_dvd hpg hp.ne_zero hg0).trans (Nat.lcm_dvd (hp1.trans (Nat.dvd_lcm_left _ _)) (Nat.dvd_lcm_right _ _))
    have hpφ : Nat.Coprime p (Nat.totient g) :=
      (Nat.Prime.coprime_iff_not_dvd hp).2 (fun h => by
        have := Nat.le_of_dvd (Nat.totient_pos.2 hg) h
        have := Nat.totient_le g
        omega)
    have hpc : Nat.Coprime p (carLam g) :=
      Nat.Coprime.coprime_dvd_right (carLam_dvd_totient hg0) hpφ
    have hpp : Nat.Coprime p (p - 1) :=
      (Nat.Prime.coprime_iff_not_dvd hp).2 (fun h => by
        have := Nat.le_of_dvd (by omega) h; omega)
    have hpL : Nat.Coprime p (Nat.lcm (p - 1) (carLam g)) :=
      Nat.Coprime.coprime_dvd_right
        (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)) (Nat.Coprime.mul_right hpp hpc)
    set G := Nat.gcd (carLam (p * g)) (p * m) with hG
    have hGL : G ∣ Nat.lcm (p - 1) (carLam g) := (Nat.gcd_dvd_left _ _).trans hcar
    have hGp : Nat.Coprime G p := Nat.Coprime.coprime_dvd_left hGL hpL.symm
    have hGm : G ∣ m := Nat.Coprime.dvd_of_dvd_mul_left hGp (Nat.gcd_dvd_right _ _)
    have hG1 : G ∣ Nat.lcm (Nat.gcd (p - 1) m) (Nat.gcd (carLam g) m) :=
      (Nat.dvd_gcd hGL hGm).trans
        (gcd_lcm_dvd (by omega) (carLam_pos hg0).ne' hm.ne')
    have hl : ((Nat.lcm (Nat.gcd (p - 1) m) (Nat.gcd (carLam g) m) : ℕ) : ℤ) ∣ r - 1 := by
      rw [Int.natCast_dvd] at hgc hc2 ⊢
      exact Nat.lcm_dvd hgc hc2
    have h5 : ((G : ℕ) : ℤ) ∣ r - 1 := dvd_trans (by exact_mod_cast hG1) hl
    have h6 : ((G : ℕ) : ℤ) ∣ r - r * p * b :=
      dvd_trans (by exact_mod_cast hGm) (Int.ModEq.dvd hmod)
    have := dvd_sub h5 h6
    have e : r * p * b - 1 = (r - 1) - (r - r * p * b) := by ring
    rw [e]; exact this

private lemma flip12 (p u v : ℤ) (hp : p % 12 = 5 ∨ p % 12 = 7) (hu : u % 12 = 5 ∨ u % 12 = 7)
    (h : p * v ≡ u [ZMOD 12]) : v % 12 = 1 ∨ v % 12 = 11 := by
  have key : ((p % 12) * (v % 12)) % 12 = u % 12 := by
    have := h
    unfold Int.ModEq at this
    rw [Int.mul_emod] at this
    exact this
  rcases hp with hp | hp <;> rcases hu with hu | hu <;> rw [hp, hu] at key <;> omega

private lemma cop23 {u : ℤ} {k : ℕ} (hcop : Int.gcd u k = 1) :
    (2 ∣ k → ¬ (2 : ℤ) ∣ u) ∧ (3 ∣ k → ¬ (3 : ℤ) ∣ u) := by
  constructor
  · intro hk2 hu2
    have : 2 ∣ Int.gcd u k := Int.dvd_gcd (c := 2) (by exact_mod_cast hu2) (by exact_mod_cast hk2)
    rw [hcop] at this; omega
  · intro hk3 hu3
    have : 3 ∣ Int.gcd u k := Int.dvd_gcd (c := 3) (by exact_mod_cast hu3) (by exact_mod_cast hk3)
    rw [hcop] at this; omega

private lemma compat_odd {r : ℤ} {m : ℕ} (hc : IsCompatible r m) : ¬ 2 ∣ Int.gcd r m := by
  intro h2
  have : 2 ∣ Nat.gcd (Int.gcd r m) (2 * Nat.totient (Int.gcd r m)) :=
    Nat.dvd_gcd h2 (dvd_mul_right _ _)
  rw [hc.1] at this; omega

/-- Larsen's Lemma 16: the first reduction. -/
private lemma step1 {r : ℤ} {m : ℕ} (hm : 0 < m) (hc : IsCompatible r m) :
    ∃ (m' : ℕ) (r' : ℤ), 0 < m' ∧ m ∣ m' ∧ r' ≡ r [ZMOD m] ∧ IsCompatible r' m' ∧ FirstOK r' m' := by
  obtain ⟨u, k, hu, hk, hu', hk', hcop, hg⟩ := decomp r m hm
  have hc1 := hc.1
  have hc2 := hc.2.1
  have hc3 := hc.2.2
  have hodd := compat_odd hc
  have hgdvd : ((Int.gcd r m : ℕ) : ℤ) ∣ r := Int.gcd_dvd_left r (m : ℤ)
  have hgdvdm : ((Int.gcd r m : ℕ) : ℤ) ∣ (m : ℤ) := Int.gcd_dvd_right r (m : ℤ)
  set g := Int.gcd r m with hgdef
  by_cases hbad : 12 ∣ k ∧ ¬ PlusMinusOne12 u
  swap
  · refine ⟨m, r, hm, dvd_rfl, Int.ModEq.refl _, hc, first_ok_of hm ?_⟩
    intro h12
    rw [hk'] at h12
    rw [hu']
    by_contra hn
    exact hbad ⟨h12, hn⟩
  obtain ⟨h12k, hnpm⟩ := hbad
  have h12m : 12 ∣ m := by rw [hk]; exact Dvd.dvd.mul_left h12k g
  have hu2 := (cop23 hcop).1 (dvd_trans (by norm_num) h12k)
  have hu3 := (cop23 hcop).2 (dvd_trans (by norm_num) h12k)
  have hu57 : u % 12 = 5 ∨ u % 12 = 7 := by
    unfold PlusMinusOne12 Int.ModEq at hnpm; omega
  have hrodd : ¬ (2 : ℤ) ∣ r := by
    intro h
    rw [hu] at h
    rcases Int.prime_two.dvd_or_dvd h with h | h
    · exact hodd (by exact_mod_cast h)
    · exact hu2 h
  -- Claim A
  have hA : (4 : ℤ) ∣ r - 1 ∨ (3 : ℤ) ∣ r - 1 := by
    by_contra hA
    push Not at hA
    by_cases h3r : (3 : ℤ) ∣ r
    · have h3g : 3 ∣ g := Int.dvd_gcd (c := 3) h3r (by exact_mod_cast dvd_trans (by norm_num) h12m)
      have h3k : 3 ∣ k := dvd_trans (by norm_num) h12k
      have h9 : 9 ∣ m := by rw [hk]; exact mul_dvd_mul h3g h3k
      have h4 : 4 ∣ m := dvd_trans (by norm_num) h12m
      have h36 : 36 ∣ m := by omega
      apply hc3
      refine ⟨h36, ?_, ?_⟩
      · unfold Int.ModEq; omega
      · rw [hu']; unfold Int.ModEq; omega
    · have h3g : ¬ 3 ∣ g := fun h => h3r (dvd_trans (by exact_mod_cast h) hgdvd)
      have hmul : r % 12 = ((g : ℤ) % 12 * (u % 12)) % 12 := by
        conv_lhs => rw [hu]
        exact Int.mul_emod _ _ _
      have hr4 : r % 4 = 3 := by omega
      have hr3 : r % 3 = 2 := by omega
      have hr11 : r % 12 = 11 := by omega
      have hg57 : g % 12 = 5 ∨ g % 12 = 7 := by
        rcases hu57 with h | h <;> rw [h] at hmul <;> omega
      obtain ⟨l, hl, hlg, hl57⟩ := exists_bad_prime hg57
      have hld := prime_pred_dvd_carLam hl (by omega) hlg hg.ne'
      have h34 : 3 ∣ l - 1 ∨ 4 ∣ l - 1 := by omega
      rcases h34 with h3 | h4
      · have h1 : ((Nat.gcd (carLam g) m : ℕ) : ℤ) ∣ r - 1 := hc2
        have : (3 : ℤ) ∣ ((Nat.gcd (carLam g) m : ℕ) : ℤ) := by
          exact_mod_cast Nat.dvd_gcd (dvd_trans h3 hld) (dvd_trans (by norm_num) h12m)
        exact hA.2 (dvd_trans this h1)
      · have h1 : ((Nat.gcd (carLam g) m : ℕ) : ℤ) ∣ r - 1 := hc2
        have : (4 : ℤ) ∣ ((Nat.gcd (carLam g) m : ℕ) : ℤ) := by
          exact_mod_cast Nat.dvd_gcd (dvd_trans h4 hld) (dvd_trans (by norm_num) h12m)
        exact hA.1 (dvd_trans this h1)
  have hs : ∃ s : ℕ, (s = 4 ∨ s = 6) ∧ (s : ℤ) ∣ r - 1 := by
    by_cases h4 : (4 : ℤ) ∣ r - 1
    · exact ⟨4, Or.inl rfl, by exact_mod_cast h4⟩
    · have h3 : (3 : ℤ) ∣ r - 1 := hA.resolve_left h4
      exact ⟨6, Or.inr rfl, by push_cast; omega⟩
  obtain ⟨s, hs46, hsd⟩ := hs
  obtain ⟨p, hpN, hp, hp12, hpg⟩ := exists_prime_special m hm s hs46 (m + 36)
  have hp2 : p % 2 = 1 := by rcases hs46 with rfl | rfl <;> omega
  have hgc : ((Nat.gcd (p - 1) m : ℕ) : ℤ) ∣ r - 1 :=
    dvd_trans (Int.natCast_dvd_natCast.2 hpg) hsd
  obtain ⟨r', b, hmod, hg', hdiv, hpb, hc1', hc2'⟩ := ext_step hm hc hp (by omega) hp2 hgc
  have hpv : (p : ℤ) * (u * b) ≡ u [ZMOD 12] := by
    have h1 := Int.ModEq.of_dvd (by exact_mod_cast h12m : (12 : ℤ) ∣ (m : ℤ)) (hpb.mul_left u)
    have e : (p : ℤ) * (u * b) = u * (p * b) := by ring
    rw [e]; simpa using h1
  have hv : (u * b) % 12 = 1 ∨ (u * b) % 12 = 11 :=
    flip12 p u (u * b) (by rcases hs46 with rfl | rfl <;> omega) hu57 hpv
  refine ⟨p * m, r', Nat.mul_pos hp.pos hm, dvd_mul_left m p, hmod, ?_, ?_⟩
  · unfold IsCompatible
    rw [hg']
    refine ⟨hc1', hc2', ?_⟩
    rintro ⟨_, _, h⟩
    rw [hdiv, hu'] at h
    unfold Int.ModEq at h
    omega
  · refine first_ok_of (Nat.mul_pos hp.pos hm) (fun _ => ?_)
    rw [hg', hdiv, hu']
    unfold PlusMinusOne12 Int.ModEq
    omega

/-- Larsen's Lemma 17: the second reduction, assuming the first has been made. -/
private lemma step2 {r : ℤ} {m : ℕ} (hm : 0 < m) (hc : IsCompatible r m) (hF : FirstOK r m) :
    ∃ (m' : ℕ) (r' : ℤ), 0 < m' ∧ m ∣ m' ∧ r' ≡ r [ZMOD m] ∧ IsCompatible r' m' ∧
      FirstOK r' m' ∧ SecondOK r' m' := by
  by_cases hbad : 12 ∣ carLam (Int.gcd r m) ∧ ¬ PlusMinusOne12 (Int.gcd r m : ℤ)
  swap
  · exact ⟨m, r, hm, dvd_rfl, Int.ModEq.refl _, hc, hF,
      second_ok_of hm hc (fun h => by_contra fun hn => hbad ⟨h, hn⟩)⟩
  obtain ⟨hL12, hnpm⟩ := hbad
  obtain ⟨u, k, hu, hk, hu', hk', hcop, hg⟩ := decomp r m hm
  have hc1 := hc.1
  have hc2 := hc.2.1
  have hodd := compat_odd hc
  have hgdvd : ((Int.gcd r m : ℕ) : ℤ) ∣ r := Int.gcd_dvd_left r (m : ℤ)
  have hLφ := carLam_dvd_totient hg.ne'
  have hF' := hF
  unfold FirstOK Mod12First at hF'
  set g := Int.gcd r m with hgdef
  have h3g : ¬ 3 ∣ g := by
    intro h3
    have : 3 ∣ Nat.gcd g (2 * Nat.totient g) :=
      Nat.dvd_gcd h3 (dvd_mul_of_dvd_right (dvd_trans (dvd_trans (by norm_num) hL12) hLφ) _)
    rw [hc1] at this; omega
  have hg57 : g % 12 = 5 ∨ g % 12 = 7 := by
    unfold PlusMinusOne12 Int.ModEq at hnpm; omega
  have hmul : r % 12 = ((g : ℤ) % 12 * (u % 12)) % 12 := by
    conv_lhs => rw [hu]
    exact Int.mul_emod _ _ _
  -- Claim B
  have hB : ¬ 12 ∣ k := by
    intro h12k
    have h12m : 12 ∣ m := by rw [hk]; exact Dvd.dvd.mul_left h12k g
    have h1 : (12 : ℤ) ∣ r - 1 := by
      have : ((Nat.gcd (carLam g) m : ℕ) : ℤ) ∣ r - 1 := hc2
      refine dvd_trans ?_ this
      exact_mod_cast Nat.dvd_gcd hL12 h12m
    obtain ⟨t, ht, hft⟩ := hF'
    rw [hu', hk', Nat.gcd_eq_right h12k] at hft
    have hu1 : u % 12 = 1 ∨ u % 12 = 11 := by
      unfold PlusMinusOne12 Int.ModEq at ht
      unfold Int.ModEq at hft
      push_cast at hft
      omega
    have hr1 : r % 12 = 1 := by omega
    rcases hu1 with h' | h' <;> rw [h'] at hmul <;> omega
  obtain ⟨p, hpN, hp, hp12, hpg⟩ := exists_prime_special m hm 4 (Or.inl rfl) (m + 36)
  have hp2 : p % 2 = 1 := by omega
  have hgc : ((Nat.gcd (p - 1) m : ℕ) : ℤ) ∣ r - 1 := by
    have h4 : Nat.gcd (p - 1) m ∣ Nat.gcd (carLam g) m :=
      Nat.dvd_gcd (dvd_trans hpg (dvd_trans (by norm_num) hL12)) (Nat.gcd_dvd_right _ _)
    exact dvd_trans (by exact_mod_cast h4) hc2
  obtain ⟨r', b, hmod, hg', hdiv, hpb, hc1', hc2'⟩ := ext_step hm hc hp (by omega) hp2 hgc
  have hpgm : (p * g) % 12 = 1 ∨ (p * g) % 12 = 11 := by
    rw [Nat.mul_mod, hp12]; rcases hg57 with h | h <;> rw [h] <;> norm_num
  refine ⟨p * m, r', Nat.mul_pos hp.pos hm, dvd_mul_left m p, hmod, ?_, ?_, ?_⟩
  · unfold IsCompatible
    rw [hg']
    refine ⟨hc1', hc2', ?_⟩
    rintro ⟨h36, _, _⟩
    have hcp : Nat.Coprime 36 p :=
      ((Nat.Prime.coprime_iff_not_dvd hp).2 (fun h => by
        have := Nat.le_of_dvd (by norm_num) h; omega)).symm
    have h36m : 36 ∣ m := Nat.Coprime.dvd_of_dvd_mul_left hcp h36
    rw [hk] at h36m
    have h3k : 3 ∣ k := by
      have : 3 ∣ g * k := dvd_trans (by norm_num) h36m
      rcases (Nat.Prime.dvd_mul Nat.prime_three).1 this with h | h
      · exact absurd h h3g
      · exact h
    have h4k : 4 ∣ k := by
      have hc4 : Nat.Coprime 4 g := by
        have := Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hodd)
        simpa using this
      have : 4 ∣ g * k := dvd_trans (by norm_num) h36m
      exact (Nat.Coprime.dvd_mul_left hc4).1 this
    exact hB (by omega)
  · refine first_ok_of (Nat.mul_pos hp.pos hm) (fun h => ?_)
    rw [hg', Nat.mul_div_mul_left _ _ hp.pos, hk'] at h
    exact absurd h hB
  · apply second_ok_of_pm
    rw [hg']
    show PlusMinusOne12 ((p * g : ℕ) : ℤ)
    unfold PlusMinusOne12 Int.ModEq
    omega

/-- Larsen's Lemmas 16 and 17 together. -/
private theorem larsen_lemma_16_17_proof (m : ℕ) (hm : 0 < m) (r : ℤ) (hr : IsCompatible r m) :
    ∃ (m' : ℕ) (r' : ℤ), 0 < m' ∧ m ∣ m' ∧ r' ≡ r [ZMOD m] ∧ IsCompatible r' m' ∧
      (∃ t : ℤ, PlusMinusOne12 t ∧ Mod12First r' m' t) ∧
      (∃ t : ℤ, PlusMinusOne12 t ∧ Mod12Second r' m' t) := by
  obtain ⟨m1, r1, hm1, hd1, hr1, hc1, hf1⟩ := step1 hm hr
  obtain ⟨m2, r2, hm2, hd2, hr2, hc2, hf2, hs2⟩ := step2 hm1 hc1 hf1
  exact ⟨m2, r2, hm2, dvd_trans hd1 hd2,
    (hr2.of_dvd (by exact_mod_cast hd1)).trans hr1, hc2, hf2, hs2⟩

end P257E4

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_larsen_lemma_16_17 (m : ℕ) (hm : 0 < m) (r : ℤ) (hr : LarsenShiftedCarmichael.IsCompatible r m) :
    ∃ (m' : ℕ) (r' : ℤ), 0 < m' ∧ m ∣ m' ∧ r' ≡ r [ZMOD m] ∧
      LarsenShiftedCarmichael.IsCompatible r' m' ∧
      (∃ t : ℤ, LarsenShiftedCarmichael.PlusMinusOne12 t ∧ LarsenShiftedCarmichael.Mod12First r' m' t) ∧
      (∃ t : ℤ, LarsenShiftedCarmichael.PlusMinusOne12 t ∧ LarsenShiftedCarmichael.Mod12Second r' m' t) :=
  P257E4.larsen_lemma_16_17_proof m hm r hr
