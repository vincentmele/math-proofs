-- Clean-room: written from the paper's mathematics only; the author's Lean (autoresearch@c4f129171efb) was not read.
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ShuniaAssembly
import Definitions.Def_ShuniaWilliams_G2b5_P16_CaseI

/-!
# Case II (Sections 6.3-6.4, correction primes with extra divisors and replacement pairs) with the root prime in the class 23 (mod 24)

The construction of J. M. Shunia, *Infinitely many Williams numbers*, for the given root: the data are
built exactly as for Theorem 1.1; only the root's class and the congruences at the large and correction
primes (modulo half the usual modulus) change.
-/

open scoped BigOperators

namespace ShuniaWilliams.G2b4

open ShuniaWilliams.G2b2

lemma coprime_of_qfun_lt_half {X : ℝ} {q r : ℕ}
    (hq : q = 1 ∨ q.Prime) (hr : r.Prime)
    (hqlt : (q : ℝ) < X / 2) (hrgt : X / 2 < (r : ℝ)) :
    Nat.Coprime r q := by
  rcases hq with hq1 | hqp
  · rw [hq1]; simp
  · rw [Nat.coprime_comm]
    rw [Nat.Prime.coprime_iff_not_dvd hqp]
    intro hdiv
    have heq : q = r := (Nat.prime_dvd_prime_iff_eq hqp hr).mp hdiv
    have hltR : (q : ℝ) < (r : ℝ) := lt_trans hqlt hrgt
    rw [heq] at hltR
    exact lt_irrefl _ hltR

theorem p211w_case_two_aux
    (C X : ℝ) (hX2 : 2 ≤ X) (hXleZ : X ≤ X ^ CpConst)
    (hZhalf_gt_X : X < X ^ CpConst / 2)
    (hCp_le_C : CpConst ≤ C)
    (m t B : ℕ) (hm : 1 < m) (hodd : Odd m) (ht : (t ^ 2 + 1) % m = 0)
    (p0 M : ℕ) (hMdef : M = p0 ^ 2 - 1)
    (hp0prime : p0.Prime) (hp0mod : p0 % 24 = 23) (hp0m : p0 % m = t % m)
    (hp0_gt_Z : X ^ CpConst < (p0 : ℝ))
    (hp0log : Real.log (p0 : ℝ) ≤
      (C - CpConst - 1) * X ^ 3 * Real.log X)
    (s R : ℕ) (hR : R = ⌈X ^ 2⌉₊)
    (setup : RowSetup X CpConst s R ℕ) (hMsetup : setup.M = M)
    (F Sset : Finset ℕ) (f : Fin s → ↥Sset)
    (hfinj : Function.Injective (fun j : Fin s => (f j).1))
    (hSpos : 0 < Sset.card)
    (hSsubP1 : ∀ p ∈ Sset, p ∈ smoothFilter m t B 2 aConst X)
    (hSdel : ∀ p ∈ Sset, Nat.Coprime p M ∧ Nat.Coprime (setup.qfun p) M)
    (hq_spec : ∀ p ∈ Sset, setup.qfun p = 1 ∨
      ((setup.qfun p).Prime ∧ 3 < setup.qfun p ∧ setup.qfun p ∣ p + 1 ∧
        ¬ (setup.qfun p) ^ 2 ∣ p + 1))
    (hq_lt_half : ∀ p ∈ Sset, (setup.qfun p : ℝ) < X / 2)
    (hp0Pmod : ∀ p ∈ Sset, p0 ≡ p [MOD (p ^ 2 - 1) / setup.qfun p / 2])
    (hPdvdM : ∀ p ∈ Sset, ((p ^ 2 - 1) / setup.qfun p) ∣ M)
    (hFsub : ∀ q ∈ F, q ∈ smoothFilter m t B KConst (aConst / (2 * CpConst))
      (X ^ CpConst))
    (hblocksSubF : ∀ j i, setup.blocks (j, i) ⊆ F)
    (hFcopM : ∀ q ∈ F, Nat.Coprime q M)
    (hFdvdM : ∀ q ∈ F, (q ^ 2 - 1) ∣ M)
    (hp0Fmod : ∀ q ∈ F, p0 ≡ q [MOD (q ^ 2 - 1) / 2])
    (pairs : ℕ → Finset (Finset ℕ × Finset ℕ))
    (hpairs : pairs = pairsOfDraw setup f)
    (hgood : ∀ g ∈ coverGroup M Sset,
      ∃ T : Finset (Fin s), ∏ i ∈ T, toUnitM M (f i).1 = g)
    (hrowgood : ∀ j : Fin s,
      rowGoodClause setup j (drawPrefixNat f j) (setup.qfun (f j).1))
    (hFbig : (corrOfDraw f).toFinset.card +
      (ShuniaWilliams.blockPrimes pairs (corrOfDraw f).length).card +
      ⌊X ^ 6⌋₊ ≤ F.card)
    (hblockCard_X3 : ((ShuniaWilliams.blockPrimes pairs
      (corrOfDraw f).length).card : ℝ) ≤ X ^ 3)
    (hDindex : ((coverGroup M Sset).index : ℝ) ≤ X ^ (0.6 : ℝ)) :
      ∃ (p₀ : ℕ) (pool : Finset ℕ) (corr : List ℕ) (q : ℕ → ℕ)
        (pairs : ℕ → Finset (Finset ℕ × Finset ℕ)) (D : Subgroup (ZMod (p₀ ^ 2 - 1))ˣ),
        (2 ≤ X) ∧
        (pool.card = ⌊X ^ 6⌋₊) ∧
        ((D.index : ℝ) ≤ X ^ (0.6 : ℝ)) ∧
        (∀ f ∈ pool, Real.log f ≤ C * Real.log X) ∧
        (Real.log p₀ + (corr.map (fun p : ℕ => Real.log p)).sum +
          ∑ r ∈ ShuniaWilliams.blockPrimes pairs corr.length, Real.log r ≤ C * X ^ 3 * Real.log X) ∧
        p₀.Prime ∧
        (p₀ % 24 = 23) ∧
        (∀ f ∈ pool, f.Prime ∧ f % 24 = 11 ∧ (f ^ 2 - 1) ∣ (p₀ ^ 2 - 1) ∧
          p₀ ≡ f [MOD (f ^ 2 - 1) / 2]) ∧
        (∀ r ∈ ShuniaWilliams.blockPrimes pairs corr.length, r.Prime ∧ r % 24 = 11 ∧
          (r ^ 2 - 1) ∣ (p₀ ^ 2 - 1) ∧ p₀ ≡ r [MOD (r ^ 2 - 1) / 2]) ∧
        (∀ p ∈ corr, p.Prime ∧ p % 24 = 11 ∧ (q p = 1 ∨ (q p).Prime) ∧ q p ∣ p + 1 ∧
          Nat.Coprime (q p) ((p ^ 2 - 1) / q p) ∧ (p ^ 2 - 1) / q p ∣ p₀ ^ 2 - 1 ∧
          p₀ ≡ p [MOD (p ^ 2 - 1) / q p / 2]) ∧
        corr.Nodup ∧
        (p₀ ∉ pool ∧ p₀ ∉ corr ∧ p₀ ∉ ShuniaWilliams.blockPrimes pairs corr.length) ∧
        Disjoint pool corr.toFinset ∧
        Disjoint pool (ShuniaWilliams.blockPrimes pairs corr.length) ∧
        Disjoint corr.toFinset (ShuniaWilliams.blockPrimes pairs corr.length) ∧
        (∀ j < corr.length, ∀ uv ∈ pairs j, Disjoint uv.1 uv.2) ∧
        (∀ j < corr.length, ∀ j' < corr.length, ∀ uv ∈ pairs j, ∀ uv' ∈ pairs j',
          (j, uv) ≠ (j', uv') → Disjoint (uv.1 ∪ uv.2) (uv'.1 ∪ uv'.2)) ∧
        (∀ r ∈ pool ∪ corr.toFinset ∪ ShuniaWilliams.blockPrimes pairs corr.length,
          Nat.Coprime r (p₀ ^ 2 - 1)) ∧
        (∀ p ∈ corr, ∀ r ∈ insert p₀ (pool ∪ corr.toFinset ∪
          ShuniaWilliams.blockPrimes pairs corr.length), Nat.Coprime r (q p)) ∧
        (∀ g ∈ D, ∃ T ⊆ corr.toFinset,
          ∏ p ∈ T, (p : ZMod (p₀ ^ 2 - 1)) = (g : ZMod (p₀ ^ 2 - 1))) ∧
        (∀ j < corr.length, ∀ uv ∈ pairs j,
          (∏ r ∈ uv.1, r) ≡ (∏ r ∈ uv.2, r) [MOD (p₀ ^ 2 - 1) * ((corr.take j).map q).prod]) ∧
        (∀ (j : ℕ) (hj : j < corr.length), ∀ E ⊆ pairs j, (E.card : ℝ) ≤ X ^ (0.6 : ℝ) →
          ∀ a : ZMod (q (corr.get ⟨j, hj⟩)), a ≠ 0 → ∃ T ⊆ pairs j \ E,
            ∏ uv ∈ T, ((∏ r ∈ uv.1, (r : ZMod (q (corr.get ⟨j, hj⟩)))) *
              (∏ r ∈ uv.2, (r : ZMod (q (corr.get ⟨j, hj⟩))))⁻¹) = a) := by
  classical
  subst M
  have hX1 : 1 ≤ X := by linarith
  have hXpos : 0 < X := by linarith
  let Z : ℝ := X ^ CpConst
  have hZpos : 0 < Z := Real.rpow_pos_of_pos hXpos _
  let corr : List ℕ := corrOfDraw f
  have hcorr_len : corr.length = s := corrOfDraw_length f
  let q : ℕ → ℕ := setup.qfun
  -- properties of primes of `Sset`
  have hSmem_p : ∀ p ∈ Sset, p.Prime ∧ X / 2 < (p : ℝ) ∧ (p : ℝ) ≤ X ∧
      p % 48 = 35 ∧ p % m = t % m := by
    intro p hp
    have hm := (mem_smoothFilter (m := m) (t := t) (B := B) (k := 2)
      (a := aConst) (Z := X)).mp (hSsubP1 p hp)
    obtain ⟨hrange, hpprime, hlower, hp48, hpm, _⟩ := hm
    have hupper : (p : ℝ) ≤ X := upper_of_mem_range hXpos.le hrange
    exact ⟨hpprime, hlower, hupper, hp48, hpm⟩
  have hSprime : ∀ p ∈ Sset, p.Prime := fun p hp => (hSmem_p p hp).1
  have hSclass : ∀ p ∈ Sset, p % 48 = 35 ∧ p % m = t % m :=
    fun p hp => ⟨(hSmem_p p hp).2.2.2.1, (hSmem_p p hp).2.2.2.2⟩
  have hSmod24 : ∀ p ∈ Sset, p % 24 = 11 := fun p hp => mod24_of_mod48_35 (hSclass p hp).1
  -- properties of primes of `F`
  have hFmem_p : ∀ q ∈ F, q.Prime ∧ Z / 2 < (q : ℝ) ∧ (q : ℝ) ≤ Z ∧
      q % 48 = 35 ∧ q % m = t % m := by
    intro q hq
    have hm := (mem_smoothFilter (m := m) (t := t) (B := B) (k := KConst)
      (a := aConst / (2 * CpConst)) (Z := Z)).mp (by simpa [Z] using hFsub q hq)
    obtain ⟨hrange, hqprime, hlower, hq48, hqm, _⟩ := hm
    have hupper : (q : ℝ) ≤ Z := upper_of_mem_range hZpos.le hrange
    exact ⟨hqprime, hlower, hupper, hq48, hqm⟩
  have hFprime : ∀ q ∈ F, q.Prime := fun q hq => (hFmem_p q hq).1
  have hFclass : ∀ q ∈ F, q % 48 = 35 ∧ q % m = t % m :=
    fun q hq => ⟨(hFmem_p q hq).2.2.2.1, (hFmem_p q hq).2.2.2.2⟩
  have hFmod24 : ∀ q ∈ F, q % 24 = 11 := fun q hq => mod24_of_mod48_35 (hFclass q hq).1
  have hF_large : ∀ q ∈ F, (q.Prime ∧ q % 24 = 11 ∧ (q ^ 2 - 1) ∣ (p0 ^ 2 - 1) ∧ p0 ≡ q [MOD (q ^ 2 - 1) / 2]) := by
    intro q hq
    exact ⟨hFprime q hq, hFmod24 q hq, hFdvdM q hq, hp0Fmod q hq⟩
  -- block primes
  have hbpSubF : ShuniaWilliams.blockPrimes pairs corr.length ⊆ F := by
    rw [hpairs]
    exact blockPrimes_pairsOfDraw_subset setup f hblocksSubF
  have hblock_large : ∀ r ∈ ShuniaWilliams.blockPrimes pairs corr.length,
      (r.Prime ∧ r % 24 = 11 ∧ (r ^ 2 - 1) ∣ (p0 ^ 2 - 1) ∧ p0 ≡ r [MOD (r ^ 2 - 1) / 2]) :=
    fun r hr => hF_large r (hbpSubF hr)
  -- pool
  let used : Finset ℕ := corr.toFinset ∪ ShuniaWilliams.blockPrimes pairs corr.length
  have husedCard : used.card + ⌊X ^ 6⌋₊ ≤ F.card := by
    have hle : used.card ≤ corr.toFinset.card +
        (ShuniaWilliams.blockPrimes pairs corr.length).card :=
      Finset.card_union_le _ _
    have hFbig' : (corr.toFinset).card +
        (ShuniaWilliams.blockPrimes pairs corr.length).card + ⌊X ^ 6⌋₊ ≤ F.card := by
      simpa [corr] using hFbig
    omega
  obtain ⟨pool, hpoolF, hpoolcard, hpool_disj_used⟩ :=
    exists_pool_avoiding (F := F) (A := used) (k := ⌊X ^ 6⌋₊) husedCard
  have hpool_corr_disj : Disjoint pool corr.toFinset := by
    rw [Finset.disjoint_left]
    intro x hx hy
    have hxused : x ∈ used := Finset.mem_union_left _ hy
    exact (Finset.disjoint_left.mp hpool_disj_used) hx hxused
  have hpool_block_disj : Disjoint pool (ShuniaWilliams.blockPrimes pairs corr.length) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    have hxused : x ∈ used := Finset.mem_union_right _ hy
    exact (Finset.disjoint_left.mp hpool_disj_used) hx hxused
  -- log bounds
  have hlogX_nonneg : 0 ≤ Real.log X := Real.log_nonneg hX1
  have hlog_pool : ∀ q ∈ pool, Real.log (q : ℝ) ≤ C * Real.log X := by
    intro q hq
    have hqp := hFprime q (hpoolF hq)
    have hqpos : 0 < (q : ℝ) := by exact_mod_cast hqp.pos
    have hleZ : Real.log (q : ℝ) ≤ Real.log Z :=
      Real.log_le_log hqpos (hFmem_p q (hpoolF hq)).2.2.1
    have hlogZ : Real.log Z = CpConst * Real.log X := Real.log_rpow hXpos CpConst
    calc Real.log (q : ℝ) ≤ Real.log Z := hleZ
      _ = CpConst * Real.log X := hlogZ
      _ ≤ C * Real.log X := mul_le_mul_of_nonneg_right hCp_le_C hlogX_nonneg
  have hcorr_nodup : corr.Nodup := by
    have h := List.nodup_ofFn_ofInjective hfinj
    simpa [corr, corrOfDraw] using h
  have hcorrSum : (corr.map (fun p : ℕ => Real.log (p : ℝ))).sum ≤ X ^ 3 * Real.log X := by
    have hlist := list_sum_log_le_length_mul_log (l := corr) (B := X) (by linarith) (by
      intro p hp
      have hpmem : p ∈ Sset := by
        have hp' : p ∈ corr := hp
        simp [corr, corrOfDraw, List.mem_ofFn] at hp'
        obtain ⟨j, rfl⟩ := hp'
        exact (f j).2
      exact ⟨by exact_mod_cast (hSprime p hpmem).one_le, (hSmem_p p hpmem).2.2.1⟩)
    have hlenReal : (corr.length : ℝ) ≤ X := by
      have hcardnodup : corr.length = (corr.toFinset).card :=
        (List.toFinset_card_of_nodup hcorr_nodup).symm
      rw [hcardnodup]
      have hsub : corr.toFinset ⊆ Sset := by
        intro p hp
        simp [corr, corrOfDraw, List.mem_ofFn] at hp
        obtain ⟨j, hj⟩ := hp
        rw [← hj]
        exact (f j).2
      have hcardnat := Finset.card_le_card hsub
      have hXcard : ((Sset.card : ℕ) : ℝ) ≤ X :=
        card_le_X_of_mem_half_interval hX2 (fun p hp =>
          ⟨(hSmem_p p hp).2.1, (hSmem_p p hp).2.2.1⟩)
      exact le_trans (by exact_mod_cast hcardnat) hXcard
    have hmul := mul_le_mul_of_nonneg_right hlenReal hlogX_nonneg
    have hXle3 : X ≤ X ^ 3 := by
      have h1 : 0 ≤ X - 1 := by linarith
      have h2 : 0 ≤ X ^ 2 + X := by positivity
      have h3 : 0 ≤ (X - 1) * (X ^ 2 + X) := mul_nonneg h1 h2
      have heq : X ^ 3 - X = (X - 1) * (X ^ 2 + X) := by ring
      nlinarith
    exact le_trans hlist (le_trans hmul (mul_le_mul_of_nonneg_right hXle3 hlogX_nonneg))
  have hblockSum : ∑ r ∈ ShuniaWilliams.blockPrimes pairs corr.length, Real.log (r : ℝ) ≤
      CpConst * X ^ 3 * Real.log X := by
    have hsum := sum_log_le_card_mul_log (s := ShuniaWilliams.blockPrimes pairs corr.length)
      (B := Z) hZpos (by
        intro r hr
        exact ⟨by exact_mod_cast (hFprime r (hbpSubF hr)).one_le,
          (hFmem_p r (hbpSubF hr)).2.2.1⟩)
    have hlogZ : Real.log Z = CpConst * Real.log X := Real.log_rpow hXpos CpConst
    have hCp_nonneg : 0 ≤ CpConst := CpConst_pos.le
    calc ∑ r ∈ ShuniaWilliams.blockPrimes pairs corr.length, Real.log (r : ℝ)
        ≤ ((ShuniaWilliams.blockPrimes pairs corr.length).card : ℝ) * Real.log Z := hsum
      _ = ((ShuniaWilliams.blockPrimes pairs corr.length).card : ℝ) *
            (CpConst * Real.log X) := by rw [hlogZ]
      _ ≤ X ^ 3 * (CpConst * Real.log X) := by
          exact mul_le_mul_of_nonneg_right hblockCard_X3
            (mul_nonneg hCp_nonneg hlogX_nonneg)
      _ = CpConst * X ^ 3 * Real.log X := by ring
  have hlog_rest : Real.log (p0 : ℝ) +
      (corr.map (fun p : ℕ => Real.log (p : ℝ))).sum +
      ∑ r ∈ ShuniaWilliams.blockPrimes pairs corr.length, Real.log (r : ℝ) ≤
      C * X ^ 3 * Real.log X := by
    have hcoef : C * X ^ 3 * Real.log X =
        (C - CpConst - 1) * X ^ 3 * Real.log X + X ^ 3 * Real.log X +
          CpConst * X ^ 3 * Real.log X := by ring
    nlinarith [hp0log, hcorrSum, hblockSum]
  -- p0 not in the other sets
  have hp0_not_pool : p0 ∉ pool := by
    intro hmem
    have hleZ : (p0 : ℝ) ≤ Z := (hFmem_p p0 (hpoolF hmem)).2.2.1
    linarith [hp0_gt_Z]
  have hp0_not_corr : p0 ∉ corr := by
    intro hmem
    have hpmem : p0 ∈ Sset := by
      have hp' : p0 ∈ corr := hmem
      simp [corr, corrOfDraw, List.mem_ofFn] at hp'
      obtain ⟨j, hj⟩ := hp'
      rw [← hj]
      exact (f j).2
    have hple : (p0 : ℝ) ≤ X := (hSmem_p p0 hpmem).2.2.1
    have hleZ : (p0 : ℝ) ≤ X ^ CpConst := le_trans hple hXleZ
    linarith [hp0_gt_Z]
  have hp0_not_block : p0 ∉ ShuniaWilliams.blockPrimes pairs corr.length := by
    intro hmem
    have hleZ : (p0 : ℝ) ≤ Z := (hFmem_p p0 (hbpSubF hmem)).2.2.1
    linarith [hp0_gt_Z]
  have hcorr_block_disj : Disjoint corr.toFinset (ShuniaWilliams.blockPrimes pairs corr.length) := by
    rw [Finset.disjoint_left]
    intro p hpcorr hpblock
    have hpS : p ∈ Sset := by
      have hp' : p ∈ corr.toFinset := hpcorr
      -- membership in list toFinset
      have hp'' : p ∈ corr := by simpa using hp'
      simp [corr, corrOfDraw, List.mem_ofFn] at hp''
      obtain ⟨j, hj⟩ := hp''
      rw [← hj]; exact (f j).2
    have hp1 := hSmem_p p hpS
    have hp2 := hFmem_p p (hbpSubF hpblock)
    have hgtZhalf : Z / 2 < (p : ℝ) := hp2.2.1
    have hxltZhalf : X < Z / 2 := by simpa [Z] using hZhalf_gt_X
    have hpgt : X < (p : ℝ) := lt_of_lt_of_le hxltZhalf hgtZhalf.le
    have hple : (p : ℝ) ≤ X := hp1.2.2.1
    linarith
  -- pair fields
  have hpair_disjoint : ∀ j < corr.length, ∀ uv ∈ pairs j, Disjoint uv.1 uv.2 := by
    intro j hj uv huv
    have hj' : j < s := by rwa [hcorr_len] at hj
    rw [hpairs] at huv
    exact pairsOfDraw_pair_disjoint setup f ⟨j, hj'⟩ huv
  have hpairs_disjoint : ∀ j < corr.length, ∀ j' < corr.length,
      ∀ uv ∈ pairs j, ∀ uv' ∈ pairs j', (j, uv) ≠ (j', uv') →
      Disjoint (uv.1 ∪ uv.2) (uv'.1 ∪ uv'.2) := by
    intro j hj j' hj' uv huv uv' huv' hne
    have hj1 : j < s := by rwa [hcorr_len] at hj
    have hj1' : j' < s := by rwa [hcorr_len] at hj'
    rw [hpairs] at huv huv'
    exact pairsOfDraw_pairs_disjoint setup f ⟨j, hj1⟩ ⟨j', hj1'⟩ huv huv' hne
  have hpairs_cong : ∀ j < corr.length, ∀ uv ∈ pairs j,
      (∏ r ∈ uv.1, r) ≡ (∏ r ∈ uv.2, r)
        [MOD (p0 ^ 2 - 1) * ((corr.take j).map q).prod] := by
    intro j hj uv huv
    have hj1 : j < s := by rwa [hcorr_len] at hj
    rw [hpairs] at huv
    have h := pairsOfDraw_pair_cong setup f ⟨j, hj1⟩ huv
    simpa [q, hMsetup, corr] using h
  have hpairs_covers : ∀ (j : ℕ) (hj : j < corr.length), ∀ E ⊆ pairs j,
      (E.card : ℝ) ≤ X ^ (0.6 : ℝ) →
      ∀ a : ZMod (q (corr.get ⟨j, hj⟩)), a ≠ 0 →
      ∃ T ⊆ pairs j \ E,
        ∏ uv ∈ T, ((∏ r ∈ uv.1, (r : ZMod (q (corr.get ⟨j, hj⟩)))) *
          (∏ r ∈ uv.2, (r : ZMod (q (corr.get ⟨j, hj⟩))))⁻¹) = a := by
    intro j hj E hE hEcard a ha
    have hj1 : j < s := by rwa [hcorr_len] at hj
    let jf : Fin s := ⟨j, hj1⟩
    have hget : corr.get ⟨j, hj⟩ = (f jf).1 := by
      change (corrOfDraw f).get ⟨j, hj⟩ = (f jf).1
      exact corrOfDraw_get_fin f jf
    rw [hpairs]
    rw [hpairs] at hE
    revert ha
    revert a
    rw [hget]
    intro a ha
    have hgoodj := hrowgood jf
    unfold rowGoodClause at hgoodj
    have hPa := pairsOfDraw_pair_covers setup f jf hgoodj E hE hEcard a ha
    simpa [q] using hPa
  -- corr_prime
  have hcorr_prime : ∀ p ∈ corr, p.Prime ∧ p % 24 = 11 ∧ (q p = 1 ∨ (q p).Prime) ∧
      q p ∣ p + 1 ∧ Nat.Coprime (q p) ((p ^ 2 - 1) / q p) ∧
      (p ^ 2 - 1) / q p ∣ p0 ^ 2 - 1 ∧ p0 ≡ p [MOD (p ^ 2 - 1) / q p / 2] := by
    intro p hp
    have hpS : p ∈ Sset := by
      have hp' : p ∈ corr := hp
      simp [corr, corrOfDraw, List.mem_ofFn] at hp'
      obtain ⟨j, hj⟩ := hp'
      rw [← hj]; exact (f j).2
    have hspec := hq_spec p hpS
    have hqp : q p = 1 ∨ (q p).Prime := by
      rcases hspec with h1 | h
      · left; simpa [q] using h1
      · right; simpa [q] using h.1
    have hqdiv : q p ∣ p + 1 := by
      rcases hspec with h1 | h
      · have hq1 : q p = 1 := by simpa [q] using h1
        rw [hq1]; exact one_dvd _
      · simpa [q] using h.2.2.1
    have hcopqd : Nat.Coprime (q p) ((p ^ 2 - 1) / q p) :=
      ShuniaWilliams.G2b2.q_coprime_d_of_spec (hSmod24 p hpS) (by simpa [q] using hspec)
    refine ⟨hSprime p hpS, hSmod24 p hpS, hqp, hqdiv, hcopqd, ?_, ?_⟩
    · simpa [q] using hPdvdM p hpS
    · simpa [q] using hp0Pmod p hpS
  -- D and corr_covers
  let D : Subgroup (ZMod (p0 ^ 2 - 1))ˣ := coverGroup (p0 ^ 2 - 1) Sset
  have hcorr_covers : ∀ g ∈ D,
      ∃ T ⊆ corr.toFinset, ∏ p ∈ T, (p : ZMod (p0 ^ 2 - 1)) = (g : ZMod (p0 ^ 2 - 1)) := by
    intro g hg
    have hg' : g ∈ coverGroup (p0 ^ 2 - 1) Sset := hg
    obtain ⟨T, hTprod⟩ := hgood g hg'
    let T' : Finset ℕ := T.image (fun i : Fin s => (f i).1)
    have hT'prod : ∏ p ∈ T', toUnitM (p0 ^ 2 - 1) p = g := by
      dsimp [T']
      rw [Finset.prod_image (s := T) (g := fun i : Fin s => (f i).1)
        (f := fun p => toUnitM (p0 ^ 2 - 1) p) hfinj.injOn]
      exact hTprod
    have hT'cop : ∀ p ∈ T', Nat.Coprime p (p0 ^ 2 - 1) := by
      intro p hp
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
      exact (hSdel (f i).1 (f i).2).1
    have hz := zmod_prod_eq_of_unit_prod hT'cop hT'prod
    refine ⟨T', ?_, hz⟩
    · intro p hp
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
      have hmem : (f i).1 ∈ corr := by
        simp [corr, corrOfDraw, List.mem_ofFn]
      simpa using hmem
  -- coprime_M and coprime_q
  have hcoprime_M : ∀ r ∈ pool ∪ corr.toFinset ∪ ShuniaWilliams.blockPrimes pairs corr.length,
      Nat.Coprime r (p0 ^ 2 - 1) := by
    intro r hr
    simp only [Finset.mem_union] at hr
    rcases hr with (hpool | hcorr) | hblock
    · exact hFcopM r (hpoolF hpool)
    · have hr' : r ∈ corr := by simpa using hcorr
      have hrS : r ∈ Sset := by
        simp [corr, corrOfDraw, List.mem_ofFn] at hr'
        obtain ⟨j, hj⟩ := hr'
        rw [← hj]; exact (f j).2
      exact (hSdel r hrS).1
    · exact hFcopM r (hbpSubF hblock)
  have hcoprime_q : ∀ p ∈ corr, ∀ r ∈ insert p0
      (pool ∪ corr.toFinset ∪ ShuniaWilliams.blockPrimes pairs corr.length),
      Nat.Coprime r (q p) := by
    intro p hp r hr
    have hpS : p ∈ Sset := by
      have hp' : p ∈ corr := hp
      simp [corr, corrOfDraw, List.mem_ofFn] at hp'
      obtain ⟨j, hj⟩ := hp'
      rw [← hj]; exact (f j).2
    have hq_or : q p = 1 ∨ (q p).Prime := by
      rcases hq_spec p hpS with h1 | h
      · left; exact h1
      · right; exact h.1
    have hq_lt : (q p : ℝ) < X / 2 := by simpa [q] using hq_lt_half p hpS
    -- show `r` is prime and larger than X/2
    have hrdata : r.Prime ∧ X / 2 < (r : ℝ) := by
      rw [Finset.mem_insert] at hr
      rcases hr with hreq | hr_union
      · have hrp : r = p0 := hreq
        subst r
        refine ⟨hp0prime, ?_⟩
        have hlt : (X : ℝ) < (p0 : ℝ) := lt_of_le_of_lt hXleZ hp0_gt_Z
        have hxhalf : X / 2 < X := by linarith
        linarith
      · simp only [Finset.mem_union] at hr_union
        rcases hr_union with (hpool | hcorr) | hblock
        · have hpF := hFprime r (hpoolF hpool)
          have hlow := (hFmem_p r (hpoolF hpool)).2.1
          have hxhalf : X / 2 < X := by linarith
          have hxlt : X < Z / 2 := by simpa [Z] using hZhalf_gt_X
          exact ⟨hpF, lt_of_lt_of_le (lt_trans hxhalf hxlt) hlow.le⟩
        · have hr' : r ∈ corr := by simpa using hcorr
          have hrS : r ∈ Sset := by
            simp [corr, corrOfDraw, List.mem_ofFn] at hr'
            obtain ⟨j, hj⟩ := hr'
            rw [← hj]; exact (f j).2
          exact ⟨hSprime r hrS, (hSmem_p r hrS).2.1⟩
        · have hrF := hbpSubF hblock
          have hpF := hFprime r hrF
          have hlow := (hFmem_p r hrF).2.1
          have hxhalf : X / 2 < X := by linarith
          have hxlt : X < Z / 2 := by simpa [Z] using hZhalf_gt_X
          exact ⟨hpF, lt_of_lt_of_le (lt_trans hxhalf hxlt) hlow.le⟩
    exact coprime_of_qfun_lt_half hq_or hrdata.1 hq_lt hrdata.2
  exact ⟨p0, pool, corr, q, pairs, D, hX2, hpoolcard, hDindex, hlog_pool, hlog_rest, hp0prime,
    hp0mod, (fun q hq => hF_large q (hpoolF hq)), hblock_large, hcorr_prime, hcorr_nodup,
    ⟨hp0_not_pool, hp0_not_corr, hp0_not_block⟩, hpool_corr_disj, hpool_block_disj,
    hcorr_block_disj, hpair_disjoint, hpairs_disjoint, hcoprime_M, hcoprime_q, hcorr_covers,
    hpairs_cong, hpairs_covers⟩

end ShuniaWilliams.G2b4

open ShuniaWilliams.G2b2 ShuniaWilliams.G2b4 in
theorem solution
    (C X : ℝ) (hX2 : 2 ≤ X) (hXleZ : X ≤ X ^ CpConst)
    (hZhalf_gt_X : X < X ^ CpConst / 2)
    (hCp_le_C : CpConst ≤ C)
    (m t B : ℕ) (hm : 1 < m) (hodd : Odd m) (ht : (t ^ 2 + 1) % m = 0)
    (p0 M : ℕ) (hMdef : M = p0 ^ 2 - 1)
    (hp0prime : p0.Prime) (hp0mod : p0 % 24 = 23) (hp0m : p0 % m = t % m)
    (hp0_gt_Z : X ^ CpConst < (p0 : ℝ))
    (hp0log : Real.log (p0 : ℝ) ≤
      (C - CpConst - 1) * X ^ 3 * Real.log X)
    (s R : ℕ) (hR : R = ⌈X ^ 2⌉₊)
    (setup : RowSetup X CpConst s R ℕ) (hMsetup : setup.M = M)
    (F Sset : Finset ℕ) (f : Fin s → ↥Sset)
    (hfinj : Function.Injective (fun j : Fin s => (f j).1))
    (hSpos : 0 < Sset.card)
    (hSsubP1 : ∀ p ∈ Sset, p ∈ smoothFilter m t B 2 aConst X)
    (hSdel : ∀ p ∈ Sset, Nat.Coprime p M ∧ Nat.Coprime (setup.qfun p) M)
    (hq_spec : ∀ p ∈ Sset, setup.qfun p = 1 ∨
      ((setup.qfun p).Prime ∧ 3 < setup.qfun p ∧ setup.qfun p ∣ p + 1 ∧
        ¬ (setup.qfun p) ^ 2 ∣ p + 1))
    (hq_lt_half : ∀ p ∈ Sset, (setup.qfun p : ℝ) < X / 2)
    (hp0Pmod : ∀ p ∈ Sset, p0 ≡ p [MOD (p ^ 2 - 1) / setup.qfun p / 2])
    (hPdvdM : ∀ p ∈ Sset, ((p ^ 2 - 1) / setup.qfun p) ∣ M)
    (hFsub : ∀ q ∈ F, q ∈ smoothFilter m t B KConst (aConst / (2 * CpConst))
      (X ^ CpConst))
    (hblocksSubF : ∀ j i, setup.blocks (j, i) ⊆ F)
    (hFcopM : ∀ q ∈ F, Nat.Coprime q M)
    (hFdvdM : ∀ q ∈ F, (q ^ 2 - 1) ∣ M)
    (hp0Fmod : ∀ q ∈ F, p0 ≡ q [MOD (q ^ 2 - 1) / 2])
    (pairs : ℕ → Finset (Finset ℕ × Finset ℕ))
    (hpairs : pairs = pairsOfDraw setup f)
    (hgood : ∀ g ∈ coverGroup M Sset,
      ∃ T : Finset (Fin s), ∏ i ∈ T, toUnitM M (f i).1 = g)
    (hrowgood : ∀ j : Fin s,
      rowGoodClause setup j (drawPrefixNat f j) (setup.qfun (f j).1))
    (hFbig : (corrOfDraw f).toFinset.card +
      (ShuniaWilliams.blockPrimes pairs (corrOfDraw f).length).card +
      ⌊X ^ 6⌋₊ ≤ F.card)
    (hblockCard_X3 : ((ShuniaWilliams.blockPrimes pairs
      (corrOfDraw f).length).card : ℝ) ≤ X ^ 3)
    (hDindex : ((coverGroup M Sset).index : ℝ) ≤ X ^ (0.6 : ℝ)) :
      ∃ (p₀ : ℕ) (pool : Finset ℕ) (corr : List ℕ) (q : ℕ → ℕ)
        (pairs : ℕ → Finset (Finset ℕ × Finset ℕ)) (D : Subgroup (ZMod (p₀ ^ 2 - 1))ˣ),
        (2 ≤ X) ∧
        (pool.card = ⌊X ^ 6⌋₊) ∧
        ((D.index : ℝ) ≤ X ^ (0.6 : ℝ)) ∧
        (∀ f ∈ pool, Real.log f ≤ C * Real.log X) ∧
        (Real.log p₀ + (corr.map (fun p : ℕ => Real.log p)).sum +
          ∑ r ∈ ShuniaWilliams.blockPrimes pairs corr.length, Real.log r ≤ C * X ^ 3 * Real.log X) ∧
        p₀.Prime ∧
        (p₀ % 24 = 23) ∧
        (∀ f ∈ pool, f.Prime ∧ f % 24 = 11 ∧ (f ^ 2 - 1) ∣ (p₀ ^ 2 - 1) ∧
          p₀ ≡ f [MOD (f ^ 2 - 1) / 2]) ∧
        (∀ r ∈ ShuniaWilliams.blockPrimes pairs corr.length, r.Prime ∧ r % 24 = 11 ∧
          (r ^ 2 - 1) ∣ (p₀ ^ 2 - 1) ∧ p₀ ≡ r [MOD (r ^ 2 - 1) / 2]) ∧
        (∀ p ∈ corr, p.Prime ∧ p % 24 = 11 ∧ (q p = 1 ∨ (q p).Prime) ∧ q p ∣ p + 1 ∧
          Nat.Coprime (q p) ((p ^ 2 - 1) / q p) ∧ (p ^ 2 - 1) / q p ∣ p₀ ^ 2 - 1 ∧
          p₀ ≡ p [MOD (p ^ 2 - 1) / q p / 2]) ∧
        corr.Nodup ∧
        (p₀ ∉ pool ∧ p₀ ∉ corr ∧ p₀ ∉ ShuniaWilliams.blockPrimes pairs corr.length) ∧
        Disjoint pool corr.toFinset ∧
        Disjoint pool (ShuniaWilliams.blockPrimes pairs corr.length) ∧
        Disjoint corr.toFinset (ShuniaWilliams.blockPrimes pairs corr.length) ∧
        (∀ j < corr.length, ∀ uv ∈ pairs j, Disjoint uv.1 uv.2) ∧
        (∀ j < corr.length, ∀ j' < corr.length, ∀ uv ∈ pairs j, ∀ uv' ∈ pairs j',
          (j, uv) ≠ (j', uv') → Disjoint (uv.1 ∪ uv.2) (uv'.1 ∪ uv'.2)) ∧
        (∀ r ∈ pool ∪ corr.toFinset ∪ ShuniaWilliams.blockPrimes pairs corr.length,
          Nat.Coprime r (p₀ ^ 2 - 1)) ∧
        (∀ p ∈ corr, ∀ r ∈ insert p₀ (pool ∪ corr.toFinset ∪
          ShuniaWilliams.blockPrimes pairs corr.length), Nat.Coprime r (q p)) ∧
        (∀ g ∈ D, ∃ T ⊆ corr.toFinset,
          ∏ p ∈ T, (p : ZMod (p₀ ^ 2 - 1)) = (g : ZMod (p₀ ^ 2 - 1))) ∧
        (∀ j < corr.length, ∀ uv ∈ pairs j,
          (∏ r ∈ uv.1, r) ≡ (∏ r ∈ uv.2, r) [MOD (p₀ ^ 2 - 1) * ((corr.take j).map q).prod]) ∧
        (∀ (j : ℕ) (hj : j < corr.length), ∀ E ⊆ pairs j, (E.card : ℝ) ≤ X ^ (0.6 : ℝ) →
          ∀ a : ZMod (q (corr.get ⟨j, hj⟩)), a ≠ 0 → ∃ T ⊆ pairs j \ E,
            ∏ uv ∈ T, ((∏ r ∈ uv.1, (r : ZMod (q (corr.get ⟨j, hj⟩)))) *
              (∏ r ∈ uv.2, (r : ZMod (q (corr.get ⟨j, hj⟩))))⁻¹) = a) :=
  ShuniaWilliams.G2b4.p211w_case_two_aux C X hX2 hXleZ hZhalf_gt_X hCp_le_C m t B hm hodd ht p0 M hMdef hp0prime hp0mod hp0m hp0_gt_Z hp0log s R hR setup hMsetup F Sset f hfinj hSpos hSsubP1 hSdel hq_spec hq_lt_half hp0Pmod hPdvdM hFsub hblocksSubF hFcopM hFdvdM hp0Fmod pairs hpairs hgood hrowgood hFbig hblockCard_X3 hDindex
