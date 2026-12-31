/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246w_witness`, Prove2Me theorem 3b540119-b210-5dea-b4be-55aaca7965fd
  https://prove2.me/theorems/3b540119-b210-5dea-b4be-55aaca7965fd
Submission d40ef12d-2aee-467e-a698-6e09dc735e6c by vincentmele,
  submitted 2026-12-29 20:41 UTC, accepted 2026-12-29 20:43 UTC.
Statement by vincentmele, published 2026-12-29 20:40 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-29 20:43 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246w_witness`;
  14 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3

namespace P257E2W2
open LarsenShiftedCarmichael

private lemma carLam_eq {n : ℕ} (hn : n ≠ 0) : carLam n = ArithmeticFunction.carmichael n :=
  (ArithmeticFunction.carmichael_eq_exponent hn).symm

private lemma carLam_pos {n : ℕ} (hn : n ≠ 0) : 0 < carLam n := by
  have : NeZero n := ⟨hn⟩
  unfold carLam
  exact Monoid.exponent_pos.2 Monoid.ExponentExists.of_finite

private lemma carLam_dvd_totient {n : ℕ} (hn : n ≠ 0) : carLam n ∣ Nat.totient n := by
  rw [carLam_eq hn]; exact ArithmeticFunction.carmichael_dvd_totient n

private lemma modEq_lcm {a b : ℤ} {m n : ℕ} (h1 : a ≡ b [ZMOD m]) (h2 : a ≡ b [ZMOD n]) :
    a ≡ b [ZMOD (Nat.lcm m n : ℕ)] := by
  rw [Int.modEq_iff_dvd] at *
  have h1' := Int.natCast_dvd.1 h1
  have h2' := Int.natCast_dvd.1 h2
  exact Int.natCast_dvd.2 (Nat.lcm_dvd h1' h2')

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

private lemma crt_int (n k : ℕ) (x y : ℤ) (h : x ≡ y [ZMOD (Nat.gcd n k : ℕ)]) :
    ∃ a : ℤ, a ≡ x [ZMOD n] ∧ a ≡ y [ZMOD k] := by
  obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.1 h
  have hb := Int.gcd_eq_gcd_ab (n : ℤ) (k : ℤ)
  have hg : Int.gcd (n : ℤ) (k : ℤ) = Nat.gcd n k := Int.gcd_natCast_natCast n k
  rw [hg] at hb
  refine ⟨x + n * (Int.gcdA n k * c), ?_, ?_⟩
  · exact Int.modEq_iff_dvd.2 ⟨-(Int.gcdA n k * c), by ring⟩
  · exact Int.modEq_iff_dvd.2 ⟨Int.gcdB n k * c, by linear_combination hc + c * hb⟩

private lemma iscop_congr {x y n : ℤ} (h : x ≡ y [ZMOD n]) (hy : IsCoprime y n) : IsCoprime x n := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.1 h
  obtain ⟨u, v, huv⟩ := hy
  exact ⟨u, v + u * k, by linear_combination huv - u * hk⟩

private lemma g_facts {m : ℕ} (hm : 0 < m) {r : ℤ} (hr : IsCompatible r m) :
    0 < Int.gcd r m ∧ Int.gcd r m ∣ m ∧ ((Int.gcd r m : ℕ) : ℤ) ∣ r ∧ Odd (Int.gcd r m) ∧
      Squarefree (Int.gcd r m) ∧ Nat.Coprime (Int.gcd r m) (Nat.totient (Int.gcd r m)) ∧
      Nat.Coprime (Int.gcd r m) (carLam (Int.gcd r m)) := by
  have h1 := hr.1
  have hgm : Int.gcd r m ∣ m := Int.natCast_dvd_natCast.1 (Int.gcd_dvd_right r m)
  have hgpos : 0 < Int.gcd r m := Int.gcd_pos_of_ne_zero_right r (by exact_mod_cast hm.ne')
  set g := Int.gcd r m with hg
  have hcop : Nat.Coprime g (2 * Nat.totient g) := h1
  have hcop2 : Nat.Coprime g (Nat.totient g) := Nat.Coprime.coprime_dvd_right (dvd_mul_left _ 2) hcop
  refine ⟨hgpos, hgm, Int.gcd_dvd_left r m, ?_, ?_, hcop2, ?_⟩
  · by_contra hev
    have h2 : 2 ∣ g := by
      rcases Nat.even_or_odd g with he | ho
      · exact even_iff_two_dvd.1 he
      · exact absurd ho hev
    have : 2 ∣ Nat.gcd g (2 * Nat.totient g) := Nat.dvd_gcd h2 (dvd_mul_right 2 _)
    rw [h1] at this; omega
  · rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hpp
    obtain ⟨k, hk⟩ := hpp
    have hpg : p ∣ g := ⟨p * k, by rw [hk]; ring⟩
    have hpn : p ∣ p * k := dvd_mul_right p k
    have h3 : Nat.totient (p * (p * k)) = p * Nat.totient (p * k) :=
      Nat.totient_mul_of_prime_of_dvd hp hpn
    have h4 : p ∣ Nat.totient g := by
      have : g = p * (p * k) := by rw [hk]; ring
      rw [this, h3]; exact dvd_mul_right _ _
    have := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left hpg (Nat.Coprime.coprime_dvd_right h4 hcop2)) (dvd_refl p)
    exact hp.one_lt.ne' this
  · exact Nat.Coprime.coprime_dvd_right (carLam_dvd_totient hgpos.ne') hcop2


private lemma carLam_dvd {a b : ℕ} (h : a ∣ b) (hb : b ≠ 0) : carLam a ∣ carLam b := by
  have ha : a ≠ 0 := fun h0 => hb (by simpa [h0] using h)
  rw [carLam_eq ha, carLam_eq hb]; exact ArithmeticFunction.carmichael_dvd h

private lemma carLam_prime {p : ℕ} (hp : p.Prime) : carLam p = p - 1 := by
  rw [carLam_eq hp.ne_zero]
  by_cases h2 : p = 2
  · subst h2
    have := ArithmeticFunction.carmichael_two_pow_of_le_two_eq_totient (n := 1) (by norm_num)
    simpa [Nat.totient_prime Nat.prime_two] using this
  · have := ArithmeticFunction.carmichael_pow_of_prime_ne_two 1 hp h2
    simpa [Nat.totient_prime hp] using this

/-- For squarefree `M`, `λ(M) ∣ L` iff `p - 1 ∣ L` for every prime `p ∣ M`. -/
private lemma lam_dvd_iff {M : ℕ} (hM : Squarefree M) (L : ℕ) :
    carLam M ∣ L ↔ ∀ p ∈ M.primeFactors, p - 1 ∣ L := by
  have hM0 : M ≠ 0 := hM.ne_zero
  constructor
  · intro h p hp
    have hpM := Nat.dvd_of_mem_primeFactors hp
    have := carLam_dvd hpM hM0
    rw [carLam_prime (Nat.prime_of_mem_primeFactors hp)] at this
    exact this.trans h
  · intro h
    rw [carLam_eq hM0]
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hM]
    rw [ArithmeticFunction.carmichael_finsetProd]
    · apply Finset.lcm_dvd
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      simp only [Function.comp]
      rw [← carLam_eq hpp.ne_zero, carLam_prime hpp]
      exact h p hp
    · intro x hx y hy hxy
      exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hx)
        (Nat.prime_of_mem_primeFactors hy)).2 hxy

private lemma tot_prod {n : ℕ} (hsq : Squarefree n) : Nat.totient n = ∏ p ∈ n.primeFactors, (p - 1) := by
  have hn0 : n ≠ 0 := hsq.ne_zero
  have hform := Nat.totient_mul_prod_primeFactors n
  rw [Nat.prod_primeFactors_of_squarefree hsq] at hform
  have : n * Nat.totient n = n * ∏ p ∈ n.primeFactors, (p - 1) := by
    rw [mul_comm]; exact hform
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hn0) this

private lemma phi_dvd_lam {n : ℕ} (hsq : Squarefree n) {l : ℕ} (hl : l.Prime) (h : l ∣ Nat.totient n) :
    l ∣ carLam n := by
  rw [tot_prod hsq] at h
  obtain ⟨p, hp, hlp⟩ := (Prime.dvd_finsetProd_iff hl.prime _).1 h
  exact hlp.trans ((lam_dvd_iff hsq _).1 dvd_rfl p hp)

private theorem witness_proof (m : ℕ) (hm : 0 < m) (r : ℤ) (hr : IsCompatible r m) (q : ℕ) (a : ℤ) (hq : 0 < q)
    (hAq : m / Int.gcd r m ∣ q) (hBq : carLam (Int.gcd r m) ∣ q) (hcop : Int.gcd a q = 1)
    (ha1 : a ≡ r / (Int.gcd r m : ℤ) [ZMOD ((m / Int.gcd r m : ℕ) : ℤ)])
    (ha2 : a * (Int.gcd r m : ℤ) ≡ 1 [ZMOD (carLam (Int.gcd r m) : ℕ)])
    (P : ℕ) (hPsq : Squarefree P) (hPodd : Odd P) (hP2 : 2 ≤ P.primeFactors.card)
    (hPp : ∀ p ∈ P.primeFactors, p % 4 = 3 ∧ ¬ p ∣ Int.gcd r m)
    (hlam : Odd (carLam P / 2)) (hlq : Nat.Coprime (carLam P / 2) q)
    (hlg : Nat.Coprime (carLam P / 2) (Int.gcd r m * P))
    (hinv : (a : ZMod q)⁻¹ * (P : ZMod q) = 1)
    (hsq : IsSquare (((Int.gcd r m * P : ℕ)) : ZMod (carLam P / 2))) :
    SquareWitness r m (Int.gcd r m * P) := by
  obtain ⟨hgpos, hgm, hgr, hodd, hsqf, hcop0, hcopL⟩ := g_facts hm hr
  set g := Int.gcd r m with hg
  set A := m / g with hA
  set B := carLam g with hB
  set U := carLam P / 2 with hU
  have hP0 : P ≠ 0 := hPsq.ne_zero
  have hApos : 0 < A := Nat.div_pos (Nat.le_of_dvd hm hgm) hgpos
  -- P ≡ a modulo q
  have : NeZero q := ⟨hq.ne'⟩
  have hcopaq : IsCoprime a (q : ℤ) := Int.isCoprime_iff_gcd_eq_one.2 hcop
  have haunit : IsUnit ((a : ℤ) : ZMod q) := by
    obtain ⟨u, v, huv⟩ := hcopaq
    refine isUnit_iff_exists_inv.2 ⟨((u : ℤ) : ZMod q), ?_⟩
    have := congrArg (fun z : ℤ => (z : ZMod q)) huv
    simp at this
    simpa [mul_comm] using this
  have hPa : (P : ZMod q) = ((a : ℤ) : ZMod q) := by
    calc (P : ZMod q) = (((a : ℤ) : ZMod q) * ((a : ℤ) : ZMod q)⁻¹) * P := by
          rw [ZMod.mul_inv_of_unit _ haunit, one_mul]
      _ = ((a : ℤ) : ZMod q) * (((a : ℤ) : ZMod q)⁻¹ * P) := by ring
      _ = ((a : ℤ) : ZMod q) := by rw [hinv, mul_one]
  have hPa' : (P : ℤ) ≡ a [ZMOD (q : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]; push_cast; exact hPa
  have hPq : IsCoprime (P : ℤ) (q : ℤ) := iscop_congr hPa' hcopaq
  have hPq' : Nat.Coprime P q := Nat.isCoprime_iff_coprime.1 hPq
  -- facts on the primes of P and g
  have hcgP : Nat.Coprime g P := by
    apply Nat.coprime_of_dvd
    intro k hk hkg hkP
    exact (hPp k (Nat.mem_primeFactors.2 ⟨hk, hkP, hP0⟩)).2 hkg
  obtain ⟨p0, hp0⟩ := Finset.card_pos.1 (by omega : 0 < P.primeFactors.card)
  have h2lam : 2 ∣ carLam P := by
    have hp0p := Nat.prime_of_mem_primeFactors hp0
    have h4 := (hPp p0 hp0).1
    have h5 : p0 - 1 ∣ carLam P := (lam_dvd_iff hPsq _).1 dvd_rfl p0 hp0
    exact dvd_trans (by omega) h5
  have hlamU : carLam P = 2 * U := by rw [hU]; exact (Nat.mul_div_cancel' h2lam).symm
  have hUpos : 0 < U := hlam.pos
  have hcop2U : Nat.Coprime 2 U := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by
    obtain ⟨k, hk⟩ := hlam; omega)
  have hodd_gP : Odd (g * P) := Odd.mul hodd hPodd
  have hsqM : Squarefree (g * P) := (Nat.squarefree_mul hcgP).2 ⟨hsqf, hPsq⟩
  -- W1
  have hW1 : Nat.Coprime (g * P) (Nat.totient (g * P)) := by
    rw [Nat.totient_mul hcgP]
    have c1 : Nat.Coprime g (Nat.totient g) := hcop0
    have c2 : Nat.Coprime P (Nat.totient g) := by
      apply Nat.coprime_of_dvd
      intro k hk hkP hkt
      have h1 : k ∣ carLam g := phi_dvd_lam hsqf hk hkt
      have h2 : k ∣ q := dvd_trans h1 hBq
      exact hk.one_lt.ne' (Nat.eq_one_of_dvd_one (hPq' ▸ Nat.dvd_gcd hkP h2))
    have c3 : Nat.Coprime g (Nat.totient P) := by
      apply Nat.coprime_of_dvd
      intro k hk hkg hkt
      have h1 : k ∣ carLam P := phi_dvd_lam hPsq hk hkt
      rw [hlamU] at h1
      have hk2 : ¬ k ∣ 2 := by
        intro h
        have : k = 2 := (Nat.prime_dvd_prime_iff_eq hk Nat.prime_two).1 h
        subst this
        obtain ⟨j, hj⟩ := hodd; omega
      have hkU : k ∣ U := ((Nat.Prime.dvd_mul hk).1 h1).resolve_left hk2
      have := Nat.dvd_gcd hkU (dvd_trans hkg (dvd_mul_right g P))
      rw [hlg] at this
      exact hk.one_lt.ne' (Nat.eq_one_of_dvd_one this)
    have c4 : Nat.Coprime P (Nat.totient P) := by
      apply Nat.coprime_of_dvd
      intro k hk hkP hkt
      have h1 : k ∣ carLam P := phi_dvd_lam hPsq hk hkt
      rw [hlamU] at h1
      have hk2 : ¬ k ∣ 2 := by
        intro h
        have : k = 2 := (Nat.prime_dvd_prime_iff_eq hk Nat.prime_two).1 h
        subst this
        obtain ⟨j, hj⟩ := hPodd; omega
      have hkU : k ∣ U := ((Nat.Prime.dvd_mul hk).1 h1).resolve_left hk2
      have := Nat.dvd_gcd hkU (dvd_trans hkP (dvd_mul_left P g))
      rw [hlg] at this
      exact hk.one_lt.ne' (Nat.eq_one_of_dvd_one this)
    exact Nat.Coprime.mul_right (Nat.Coprime.mul_left c1 c2) (Nat.Coprime.mul_left c3 c4)
  -- W2
  have hgmA : m = g * A := (Nat.mul_div_cancel' hgm).symm
  have hPA : Nat.Coprime P A := Nat.Coprime.coprime_dvd_right hAq hPq'
  have hW2 : Nat.gcd (g * P) m = g := by
    conv_lhs => rw [hgmA]
    rw [Nat.gcd_mul_left, hPA.gcd_eq_one, mul_one]
  have hbase : WitnessBase r m (g * P) :=
    ⟨Nat.mul_pos hgpos (Nat.pos_of_ne_zero hP0), hodd_gP, hsqM, hW1, hW2⟩
  -- W3: the solution t = s * s
  -- an inverse of a square root of gP modulo U
  have : NeZero U := ⟨hUpos.ne'⟩
  obtain ⟨w, hw⟩ := hsq
  have hunitgP : IsUnit (((g * P : ℕ)) : ZMod U) := (ZMod.isUnit_iff_coprime _ _).2 hlg.symm
  have hunitw : IsUnit w := by
    rw [hw] at hunitgP; exact isUnit_of_mul_isUnit_left hunitgP
  set y : ℤ := (((w⁻¹).val : ℕ) : ℤ) with hy
  have hy1 : (y * y) * ((g * P : ℕ) : ℤ) ≡ 1 [ZMOD (U : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    have e : ((y : ℤ) : ZMod U) = w⁻¹ := by
      rw [hy]; push_cast; exact ZMod.natCast_zmod_val _
    push_cast
    have hw' : (((g * P : ℕ)) : ZMod U) = w * w := hw
    push_cast at hw'
    rw [e, hw']
    have := ZMod.inv_mul_of_unit w hunitw
    calc w⁻¹ * w⁻¹ * (w * w) = (w⁻¹ * w) * (w⁻¹ * w) := by ring
      _ = 1 := by rw [this]; ring
  -- Chinese remainder theorem
  set N1 := Nat.lcm q 2 with hN1
  have hcopN : Nat.Coprime N1 U := by
    have h1 : Nat.Coprime (q * 2) U := Nat.Coprime.mul_left hlq.symm hcop2U
    exact Nat.Coprime.coprime_dvd_left (Nat.lcm_dvd (dvd_mul_right q 2) (dvd_mul_left 2 q)) h1
  have hcrt : (1 : ℤ) ≡ y [ZMOD (Nat.gcd N1 U : ℕ)] := by
    rw [hcopN]; exact Int.modEq_one
  obtain ⟨s, hs1, hsy⟩ := crt_int N1 U 1 y hcrt
  have hqN : q ∣ N1 := Nat.dvd_lcm_left q 2
  have h2N : 2 ∣ N1 := Nat.dvd_lcm_right q 2
  have hPaB : (P : ℤ) ≡ a [ZMOD (B : ℤ)] :=
    Int.ModEq.of_dvd (by exact_mod_cast hBq) hPa'
  have hPaA : (P : ℤ) ≡ a [ZMOD (A : ℤ)] :=
    Int.ModEq.of_dvd (by exact_mod_cast hAq) hPa'
  -- the congruences
  have hsB : s ≡ 1 [ZMOD (B : ℤ)] :=
    Int.ModEq.of_dvd (by exact_mod_cast dvd_trans hBq hqN) hs1
  have hsA : s ≡ 1 [ZMOD (A : ℤ)] :=
    Int.ModEq.of_dvd (by exact_mod_cast dvd_trans hAq hqN) hs1
  have hs2 : s ≡ 1 [ZMOD 2] := by
    have := Int.ModEq.of_dvd (by exact_mod_cast h2N : ((2 : ℕ) : ℤ) ∣ (N1 : ℤ)) hs1
    exact_mod_cast this
  have hMcast : (((g * P : ℕ)) : ℤ) = (g : ℤ) * (P : ℤ) := by push_cast; ring
  -- (B)
  have hB1 : (s * s) * ((g * P : ℕ) : ℤ) ≡ 1 [ZMOD (B : ℤ)] := by
    rw [hMcast]
    calc (s * s) * ((g : ℤ) * (P : ℤ)) ≡ (1 * 1) * ((g : ℤ) * a) [ZMOD (B : ℤ)] :=
          (hsB.mul hsB).mul (hPaB.mul_left _)
      _ = a * (g : ℤ) := by ring
      _ ≡ 1 [ZMOD (B : ℤ)] := ha2
  -- (2)
  have h22 : (s * s) * ((g * P : ℕ) : ℤ) ≡ 1 [ZMOD 2] := by
    have hodd' : (((g * P : ℕ)) : ℤ) % 2 = 1 := by
      obtain ⟨k, hk⟩ := hodd_gP; omega
    have hMod : ((g * P : ℕ) : ℤ) ≡ 1 [ZMOD 2] := by unfold Int.ModEq; omega
    simpa using ((hs2.mul hs2).mul hMod)
  -- (U)
  have hU1 : (s * s) * ((g * P : ℕ) : ℤ) ≡ 1 [ZMOD (U : ℤ)] :=
    (((hsy.mul hsy).mul_right _).trans hy1)
  have hlcm : (s * s) * ((g * P : ℕ) : ℤ) ≡ 1 [ZMOD (Nat.lcm B (Nat.lcm 2 U) : ℕ)] :=
    modEq_lcm hB1 (modEq_lcm h22 hU1)
  have hlamM : carLam (g * P) ∣ Nat.lcm B (Nat.lcm 2 U) := by
    rw [lam_dvd_iff hsqM]
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    rcases hpp.dvd_mul.1 (Nat.dvd_of_mem_primeFactors hp) with hpg | hpP
    · have hpg' : p ∈ g.primeFactors := Nat.mem_primeFactors.2 ⟨hpp, hpg, hgpos.ne'⟩
      exact dvd_trans ((lam_dvd_iff hsqf B).1 dvd_rfl p hpg') (Nat.dvd_lcm_left _ _)
    · have hpP' : p ∈ P.primeFactors := Nat.mem_primeFactors.2 ⟨hpp, hpP, hP0⟩
      have h1 : p - 1 ∣ carLam P := (lam_dvd_iff hPsq _).1 dvd_rfl p hpP'
      rw [hlamU, ← hcop2U.lcm_eq_mul] at h1
      exact dvd_trans h1 (Nat.dvd_lcm_right _ _)
  have hsys1 : (s * s) * ((g * P : ℕ) : ℤ) ≡ 1 [ZMOD (carLam (g * P) : ℕ)] :=
    Int.ModEq.of_dvd (by exact_mod_cast hlamM) hlcm
  have hsys2 : (s * s) * (((g * P) / g : ℕ) : ℤ) ≡ r / (g : ℤ) [ZMOD ((m / g : ℕ) : ℤ)] := by
    rw [Nat.mul_div_cancel_left _ hgpos]
    calc (s * s) * (P : ℤ) ≡ (1 * 1) * a [ZMOD (A : ℤ)] := (hsA.mul hsA).mul hPaA
      _ = a := by ring
      _ ≡ r / (g : ℤ) [ZMOD (A : ℤ)] := ha1
  refine ⟨hbase, s * s, ⟨hsys1, hsys2⟩, ⟨(s : ZMod _), ?_⟩⟩
  push_cast; ring

end P257E2W2

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246w_witness (m : ℕ) (hm : 0 < m) (r : ℤ) (hr : LarsenShiftedCarmichael.IsCompatible r m) (q : ℕ) (a : ℤ) (hq : 0 < q)
    (hAq : m / Int.gcd r m ∣ q) (hBq : LarsenShiftedCarmichael.carLam (Int.gcd r m) ∣ q) (hcop : Int.gcd a q = 1)
    (ha1 : a ≡ r / (Int.gcd r m : ℤ) [ZMOD ((m / Int.gcd r m : ℕ) : ℤ)])
    (ha2 : a * (Int.gcd r m : ℤ) ≡ 1 [ZMOD (LarsenShiftedCarmichael.carLam (Int.gcd r m) : ℕ)])
    (P : ℕ) (hPsq : Squarefree P) (hPodd : Odd P) (hP2 : 2 ≤ P.primeFactors.card)
    (hPp : ∀ p ∈ P.primeFactors, p % 4 = 3 ∧ ¬ p ∣ Int.gcd r m)
    (hlam : Odd (LarsenShiftedCarmichael.carLam P / 2)) (hlq : Nat.Coprime (LarsenShiftedCarmichael.carLam P / 2) q)
    (hlg : Nat.Coprime (LarsenShiftedCarmichael.carLam P / 2) (Int.gcd r m * P))
    (hinv : (a : ZMod q)⁻¹ * (P : ZMod q) = 1)
    (hsq : IsSquare (((Int.gcd r m * P : ℕ)) : ZMod (LarsenShiftedCarmichael.carLam P / 2))) :
    LarsenShiftedCarmichael.SquareWitness r m (Int.gcd r m * P) :=
  P257E2W2.witness_proof m hm r hr q a hq hAq hBq hcop ha1 ha2 P hPsq hPodd hP2 hPp hlam hlq hlg hinv hsq
