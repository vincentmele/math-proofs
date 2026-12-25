-- Clean-room: written from the paper's mathematics only; the author's Lean (autoresearch@c4f129171efb) was not read.
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ShuniaAssembly
import Definitions.Def_ShuniaWilliams_G2b5_P16_CaseI

/-!
# Case I (Section 6.3, all `q = 1`, no pairs) with the root prime in the class 23 (mod 24)

The construction of J. M. Shunia, *Infinitely many Williams numbers*, for the given root: the data are
built exactly as for Theorem 1.1; only the root's class and the congruences at the large and correction
primes (modulo half the usual modulus) change.
-/

open scoped BigOperators

namespace ShuniaWilliams.G2b4

open ShuniaWilliams.G2b2

theorem p211w_case_one_aux
    (C X : ℝ) (hX2 : 2 ≤ X) (hXleZ : X ≤ X ^ CpConst)
    (hZhalf_gt_X : X < X ^ CpConst / 2)
    (hCp_le_C : CpConst ≤ C)
    (m t B : ℕ) (hm : 1 < m) (hodd : Odd m) (ht : (t ^ 2 + 1) % m = 0)
    (p0 M : ℕ) (hMdef : M = p0 ^ 2 - 1)
    (hp0prime : p0.Prime) (hp0mod : p0 % 24 = 23) (hp0m : p0 % m = t % m)
    (hp0_gt_Z : X ^ CpConst < (p0 : ℝ))
    (hp0log : Real.log (p0 : ℝ) ≤ (C - 1) * X ^ 3 * Real.log X)
    (S F : Finset ℕ)
    (hSsubP1 : ∀ p ∈ S, p ∈ smoothFilter m t B 2 aConst X)
    (hFsub : ∀ f ∈ F, f ∈ smoothFilter m t B KConst (aConst / (2 * CpConst)) (X ^ CpConst))
    (hSdvdM : ∀ p ∈ S, (p ^ 2 - 1) ∣ M)
    (hp0Smod : ∀ p ∈ S, p0 ≡ p [MOD (p ^ 2 - 1) / 2])
    (hScopM : ∀ p ∈ S, Nat.Coprime p M)
    (hFcopM : ∀ f ∈ F, Nat.Coprime f M)
    (hFdvdM : ∀ f ∈ F, (f ^ 2 - 1) ∣ M)
    (hp0Fmod : ∀ f ∈ F, p0 ≡ f [MOD (f ^ 2 - 1) / 2])
    (hFbig : S.card + ⌊X ^ 6⌋₊ ≤ F.card)
    (hDcover : ∀ g ∈ coverGroup M S,
      ∃ T ⊆ S, ∏ p ∈ T, toUnitM M p = g)
    (hDindex : ((coverGroup M S).index : ℝ) ≤ X ^ (0.6 : ℝ)) :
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
  -- choose the free pool inside `F`, avoiding `S`
  obtain ⟨pool, hpoolF, hpoolcard, hpool_disjS⟩ :=
    exists_pool_avoiding (F := F) (A := S) (k := ⌊X ^ 6⌋₊) hFbig
  have hpoolS : Disjoint pool S := hpool_disjS
  let corr : List ℕ := S.toList
  let q : ℕ → ℕ := fun _ => 1
  let pairs : ℕ → Finset (Finset ℕ × Finset ℕ) := fun _ => ∅
  let D : Subgroup (ZMod (p0 ^ 2 - 1))ˣ := coverGroup (p0 ^ 2 - 1) S
  -- basic properties from `smoothFilter`
  have hSmem_p : ∀ p ∈ S, p.Prime ∧ X / 2 < (p : ℝ) ∧ (p : ℝ) ≤ X ∧
      p % 48 = 35 ∧ p % m = t % m := by
    intro p hp
    have hm := (mem_smoothFilter (m := m) (t := t) (B := B) (k := 2)
      (a := aConst) (Z := X)).mp (hSsubP1 p hp)
    obtain ⟨hrange, hpprime, hlower, hp48, hpm, _⟩ := hm
    have hupper : (p : ℝ) ≤ X := upper_of_mem_range hXpos.le hrange
    exact ⟨hpprime, hlower, hupper, hp48, hpm⟩
  have hSprime : ∀ p ∈ S, p.Prime := fun p hp => (hSmem_p p hp).1
  have hSclass : ∀ p ∈ S, p % 48 = 35 ∧ p % m = t % m :=
    fun p hp => ⟨(hSmem_p p hp).2.2.2.1, (hSmem_p p hp).2.2.2.2⟩
  have hSmod24 : ∀ p ∈ S, p % 24 = 11 := fun p hp => mod24_of_mod48_35 (hSclass p hp).1
  have hFmem_p : ∀ f ∈ F, f.Prime ∧ Z / 2 < (f : ℝ) ∧ (f : ℝ) ≤ Z ∧
      f % 48 = 35 ∧ f % m = t % m := by
    intro f hf
    have hm := (mem_smoothFilter (m := m) (t := t) (B := B) (k := KConst)
      (a := aConst / (2 * CpConst)) (Z := Z)).mp (by simpa [Z] using hFsub f hf)
    obtain ⟨hrange, hfprime, hlower, hf48, hfm, _⟩ := hm
    have hupper : (f : ℝ) ≤ Z := upper_of_mem_range hZpos.le hrange
    exact ⟨hfprime, hlower, hupper, hf48, hfm⟩
  have hFprime : ∀ f ∈ F, f.Prime := fun f hf => (hFmem_p f hf).1
  have hFclass : ∀ f ∈ F, f % 48 = 35 ∧ f % m = t % m :=
    fun f hf => ⟨(hFmem_p f hf).2.2.2.1, (hFmem_p f hf).2.2.2.2⟩
  have hFmod24 : ∀ f ∈ F, f % 24 = 11 := fun f hf => mod24_of_mod48_35 (hFclass f hf).1
  have hFpos : ∀ f ∈ F, 1 ≤ (f : ℝ) := by
    intro f hf
    have hfp := hFprime f hf
    exact_mod_cast hfp.one_le
  have hFupper : ∀ f ∈ F, (f : ℝ) ≤ Z := fun f hf => (hFmem_p f hf).2.2.1
  have hSp : ∀ p ∈ S, 1 ≤ (p : ℝ) ∧ (p : ℝ) ≤ X := by
    intro p hp
    have hpprime := hSprime p hp
    exact ⟨by exact_mod_cast hpprime.one_le, (hSmem_p p hp).2.2.1⟩
  -- pool properties
  have hpoolFsub : pool ⊆ F := hpoolF
  have hpool_class : ∀ f ∈ pool, f % 48 = 35 ∧ f % m = t % m :=
    fun f hf => hFclass f (hpoolF hf)
  -- `log_pool`
  have hlog_pool : ∀ f ∈ pool, Real.log (f : ℝ) ≤ C * Real.log X := by
    intro f hf
    have hfp := hFprime f (hpoolF hf)
    have hfpos : 0 < (f : ℝ) := by exact_mod_cast hfp.pos
    have hleZ : Real.log (f : ℝ) ≤ Real.log Z :=
      Real.log_le_log hfpos (hFupper f (hpoolF hf))
    have hlogZ : Real.log Z = CpConst * Real.log X := Real.log_rpow hXpos CpConst
    have hlogX_nonneg : 0 ≤ Real.log X := Real.log_nonneg hX1
    calc Real.log (f : ℝ) ≤ Real.log Z := hleZ
      _ = CpConst * Real.log X := hlogZ
      _ ≤ C * Real.log X := mul_le_mul_of_nonneg_right hCp_le_C hlogX_nonneg
  -- `log_rest`
  have hlog_rest : Real.log (p0 : ℝ) +
      (corr.map (fun p : ℕ => Real.log (p : ℝ))).sum +
      ∑ r ∈ ShuniaWilliams.blockPrimes pairs corr.length, Real.log (r : ℝ) ≤
      C * X ^ 3 * Real.log X := by
    have hcorrSum : (corr.map (fun p : ℕ => Real.log (p : ℝ))).sum ≤ X * Real.log X := by
      have hlist := list_sum_log_le_length_mul_log (l := corr) (B := X) (by linarith) (by
        intro p hp
        have hpmem : p ∈ S := by simpa [corr] using (Finset.mem_toList.mp hp)
        exact ⟨(hSp p hpmem).1, (hSp p hpmem).2⟩)
      have hlen : ((corr.length : ℕ) : ℝ) ≤ X := by
        have hlen' : corr.length = S.card := by simp [corr]
        rw [hlen']
        exact card_le_X_of_mem_half_interval hX2 (fun p hp => ⟨(hSmem_p p hp).2.1,
          (hSmem_p p hp).2.2.1⟩)
      have hlogX_nonneg : 0 ≤ Real.log X := Real.log_nonneg hX1
      have hmul := mul_le_mul_of_nonneg_right hlen hlogX_nonneg
      exact le_trans hlist hmul
    have hXlogX : X * Real.log X ≤ X ^ 3 * Real.log X := by
      have hlogX_nonneg : 0 ≤ Real.log X := Real.log_nonneg hX1
      have hXle : X ≤ X ^ 3 := by
        have h1 : 0 ≤ X - 1 := by linarith
        have h2 : 0 ≤ X ^ 2 + X := by positivity
        have h3 : 0 ≤ (X - 1) * (X ^ 2 + X) := mul_nonneg h1 h2
        have heq : X ^ 3 - X = (X - 1) * (X ^ 2 + X) := by ring
        nlinarith
      exact mul_le_mul_of_nonneg_right hXle hlogX_nonneg
    have hblockEmpty : ShuniaWilliams.blockPrimes pairs corr.length = ∅ := by
      simp [pairs, blockPrimes_empty]
    rw [hblockEmpty, Finset.sum_empty]
    have hlogX_nonneg : 0 ≤ Real.log X := Real.log_nonneg hX1
    have hCbound : X ^ 3 * Real.log X = (C * X ^ 3 * Real.log X) -
        ((C - 1) * X ^ 3 * Real.log X) := by ring
    nlinarith [hp0log, hcorrSum, hXlogX]
  -- `p0_not_mem` and disjointness
  have hp0_not_pool : p0 ∉ pool := by
    intro hmem
    have hf := hFmem_p p0 (hpoolF hmem)
    have hfZ : (p0 : ℝ) ≤ Z := hf.2.2.1
    have hlt : Z < (p0 : ℝ) := hp0_gt_Z
    linarith
  have hp0_not_corr : p0 ∉ corr := by
    intro hmem
    have hpmem : p0 ∈ S := by simpa [corr] using (Finset.mem_toList.mp hmem)
    have hpm := hSmem_p p0 hpmem
    have hp0le : (p0 : ℝ) ≤ X := hpm.2.2.1
    have hZle : X ≤ Z := hXleZ
    have hXZ : X ≤ X ^ CpConst := hXleZ
    have hle : (p0 : ℝ) ≤ X ^ CpConst := le_trans hp0le hXZ
    linarith [hp0_gt_Z]
  have hp0_not_block : p0 ∉ ShuniaWilliams.blockPrimes pairs corr.length := by
    simp [pairs, blockPrimes_empty]
  have hpool_corr_disj : Disjoint pool corr.toFinset := by
    have hcorrto : corr.toFinset = S := by
      simp [corr]
    rw [hcorrto]
    exact hpoolS
  have hpool_block_disj : Disjoint pool (ShuniaWilliams.blockPrimes pairs corr.length) := by
    simp [pairs, blockPrimes_empty]
  have hcorr_block_disj : Disjoint corr.toFinset (ShuniaWilliams.blockPrimes pairs corr.length) := by
    simp [pairs, blockPrimes_empty]
  -- `corr_prime`
  have hcorr_prime : ∀ p ∈ corr, p.Prime ∧ p % 24 = 11 ∧ (q p = 1 ∨ (q p).Prime) ∧
      q p ∣ p + 1 ∧ Nat.Coprime (q p) ((p ^ 2 - 1) / q p) ∧
      (p ^ 2 - 1) / q p ∣ p0 ^ 2 - 1 ∧ p0 ≡ p [MOD (p ^ 2 - 1) / q p / 2] := by
    intro p hp
    have hpmem : p ∈ S := by simpa [corr] using (Finset.mem_toList.mp hp)
    have hdivM : (p ^ 2 - 1) ∣ p0 ^ 2 - 1 := hSdvdM p hpmem
    have hq1 : q p = 1 := rfl
    have hd : (p ^ 2 - 1) / q p = p ^ 2 - 1 := by simp [q]
    refine ⟨hSprime p hpmem, hSmod24 p hpmem, Or.inl hq1, ?_, ?_, ?_, ?_⟩
    · simp [hq1]
    · simp [hq1]
    · simpa [hd] using hdivM
    · simpa [hd] using hp0Smod p hpmem
  -- `pool_large` and `block_large`
  have hF_large : ∀ f ∈ F, (f.Prime ∧ f % 24 = 11 ∧ (f ^ 2 - 1) ∣ (p0 ^ 2 - 1) ∧ p0 ≡ f [MOD (f ^ 2 - 1) / 2]) := by
    intro f hf
    exact ⟨hFprime f hf, hFmod24 f hf, hFdvdM f hf, hp0Fmod f hf⟩
  have hpool_large : ∀ f ∈ pool, (f.Prime ∧ f % 24 = 11 ∧ (f ^ 2 - 1) ∣ (p0 ^ 2 - 1) ∧ p0 ≡ f [MOD (f ^ 2 - 1) / 2]) :=
    fun f hf => hF_large f (hpoolF hf)
  have hblock_large : ∀ r ∈ ShuniaWilliams.blockPrimes pairs corr.length,
      (r.Prime ∧ r % 24 = 11 ∧ (r ^ 2 - 1) ∣ (p0 ^ 2 - 1) ∧ p0 ≡ r [MOD (r ^ 2 - 1) / 2]) := by
    intro r hr
    simp [pairs, blockPrimes_empty] at hr
  -- disjoint / pair fields
  have hpair_disjoint : ∀ j < corr.length, ∀ uv ∈ pairs j, Disjoint uv.1 uv.2 := by
    intro j hj uv huv
    simp [pairs] at huv
  have hpairs_disjoint : ∀ j < corr.length, ∀ j' < corr.length,
      ∀ uv ∈ pairs j, ∀ uv' ∈ pairs j', (j, uv) ≠ (j', uv') →
      Disjoint (uv.1 ∪ uv.2) (uv'.1 ∪ uv'.2) := by
    intro j hj j' hj' uv huv
    simp [pairs] at huv
  have hpairs_cong : ∀ j < corr.length, ∀ uv ∈ pairs j,
      (∏ r ∈ uv.1, r) ≡ (∏ r ∈ uv.2, r)
        [MOD (p0 ^ 2 - 1) * ((corr.take j).map q).prod] := by
    intro j hj uv huv
    simp [pairs] at huv
  have hpairs_covers : ∀ (j : ℕ) (hj : j < corr.length), ∀ E ⊆ pairs j,
      (E.card : ℝ) ≤ X ^ (0.6 : ℝ) →
      ∀ a : ZMod (q (corr.get ⟨j, hj⟩)), a ≠ 0 →
      ∃ T ⊆ pairs j \ E,
        ∏ uv ∈ T, ((∏ r ∈ uv.1, (r : ZMod (q (corr.get ⟨j, hj⟩)))) *
          (∏ r ∈ uv.2, (r : ZMod (q (corr.get ⟨j, hj⟩))))⁻¹) = a := by
    intro j hj E hE hEcard a ha
    have hq : q (corr.get ⟨j, hj⟩) = 1 := rfl
    have hsub : Subsingleton (ZMod (q (corr.get ⟨j, hj⟩))) := by
      rw [hq]
      infer_instance
    have hazero : a = 0 := Subsingleton.elim a 0
    exact absurd hazero ha
  -- `coprime_M`, `coprime_q`
  have hcoprime_M : ∀ r ∈ pool ∪ corr.toFinset ∪ ShuniaWilliams.blockPrimes pairs corr.length,
      Nat.Coprime r (p0 ^ 2 - 1) := by
    intro r hr
    simp only [Finset.mem_union] at hr
    rcases hr with (hpool | hcorr) | hblock
    · exact hFcopM r (hpoolF hpool)
    · have hrS : r ∈ S := by simpa [corr] using hcorr
      exact hScopM r hrS
    · simp [pairs, blockPrimes_empty] at hblock
  have hcoprime_q : ∀ p ∈ corr, ∀ r ∈ insert p0
      (pool ∪ corr.toFinset ∪ ShuniaWilliams.blockPrimes pairs corr.length),
      Nat.Coprime r (q p) := by
    intro p hp r hr
    have hq1 : q p = 1 := rfl
    simp [hq1]
  -- `corr_covers`
  have hcorr_covers : ∀ g ∈ D,
      ∃ T ⊆ corr.toFinset, ∏ p ∈ T, (p : ZMod (p0 ^ 2 - 1)) = (g : ZMod (p0 ^ 2 - 1)) := by
    intro g hg
    obtain ⟨T, hTS, hTprod⟩ := hDcover g hg
    refine ⟨T, ?_, ?_⟩
    · intro x hx
      have hxS := hTS hx
      simpa [corr] using hxS
    · exact zmod_prod_eq_of_unit_prod (fun p hpT => hScopM p (hTS hpT)) hTprod
  exact ⟨p0, pool, corr, q, pairs, D, hX2, hpoolcard, hDindex, hlog_pool, hlog_rest, hp0prime,
    hp0mod, hpool_large, hblock_large, hcorr_prime, (by
      have h := Finset.nodup_toList S
      simpa [corr] using h),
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
    (hp0log : Real.log (p0 : ℝ) ≤ (C - 1) * X ^ 3 * Real.log X)
    (S F : Finset ℕ)
    (hSsubP1 : ∀ p ∈ S, p ∈ smoothFilter m t B 2 aConst X)
    (hFsub : ∀ f ∈ F, f ∈ smoothFilter m t B KConst (aConst / (2 * CpConst)) (X ^ CpConst))
    (hSdvdM : ∀ p ∈ S, (p ^ 2 - 1) ∣ M)
    (hp0Smod : ∀ p ∈ S, p0 ≡ p [MOD (p ^ 2 - 1) / 2])
    (hScopM : ∀ p ∈ S, Nat.Coprime p M)
    (hFcopM : ∀ f ∈ F, Nat.Coprime f M)
    (hFdvdM : ∀ f ∈ F, (f ^ 2 - 1) ∣ M)
    (hp0Fmod : ∀ f ∈ F, p0 ≡ f [MOD (f ^ 2 - 1) / 2])
    (hFbig : S.card + ⌊X ^ 6⌋₊ ≤ F.card)
    (hDcover : ∀ g ∈ coverGroup M S,
      ∃ T ⊆ S, ∏ p ∈ T, toUnitM M p = g)
    (hDindex : ((coverGroup M S).index : ℝ) ≤ X ^ (0.6 : ℝ)) :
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
  ShuniaWilliams.G2b4.p211w_case_one_aux C X hX2 hXleZ hZhalf_gt_X hCp_le_C m t B hm hodd ht p0 M hMdef hp0prime hp0mod hp0m hp0_gt_Z hp0log S F hSsubP1 hFsub hSdvdM hp0Smod hScopM hFcopM hFdvdM hp0Fmod hFbig hDcover hDindex
