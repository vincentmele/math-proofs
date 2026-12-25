-- Clean-room: written from the paper's mathematics only; the author's Lean (autoresearch@c4f129171efb) was not read.
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ShuniaAssembly
import Definitions.Def_ShuniaWilliams_G2b5_P20_TopSplit_1
import Theorems.Thm_WilliamsVariants_p211w_root
import Theorems.Thm_WilliamsVariants_p211w_top_i2

open ShuniaWilliams ShuniaWilliams.G2b5 ShuniaWilliams.G2b2 ShuniaWilliams.G2b4 in
open Classical in
set_option maxHeartbeats 4000000 in
theorem core_p211w_top_i1 :
    ∀ (X : ℝ),
    ∀ (C_pp : ℝ),
    let C : ℝ := CpConst + 2 + C_pp * (CpConst + 2);
    ∀ (G : Prop) (hG : G =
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
          (∀ g : (ZMod (p₀ ^ 2 - 1))ˣ, g ∈ D → ∃ T ⊆ corr.toFinset,
          ∏ p ∈ T, (p : ZMod (p₀ ^ 2 - 1)) = (g : ZMod (p₀ ^ 2 - 1))) ∧
          (∀ j < corr.length, ∀ uv ∈ pairs j,
          (∏ r ∈ uv.1, r) ≡ (∏ r ∈ uv.2, r) [MOD (p₀ ^ 2 - 1) * ((corr.take j).map q).prod]) ∧
          (∀ (j : ℕ) (hj : j < corr.length), ∀ E ⊆ pairs j, (E.card : ℝ) ≤ X ^ (0.6 : ℝ) →
          ∀ a : ZMod (q (corr.get ⟨j, hj⟩)), a ≠ 0 → ∃ T ⊆ pairs j \ E,
          ∏ uv ∈ T, ((∏ r ∈ uv.1, (r : ZMod (q (corr.get ⟨j, hj⟩)))) *
          (∏ r ∈ uv.2, (r : ZMod (q (corr.get ⟨j, hj⟩))))⁻¹) = a)),
    ∀ (hCpp_pos : 0 < C_pp),
    ∀ (Z0p : ℝ),
    ∀ (hprog : ∀ (Z : ℝ), Z0p ≤ Z → ∀ (L : ℕ), 2 ≤ L → ∀ (g : ℕ), g.Coprime L → ∃ p₀, Nat.Prime p₀ ∧ Z < (↑p₀ : ℝ) ∧ p₀ ≡ g [MOD L] ∧ Real.log (↑p₀ : ℝ) ≤ C_pp * Real.log ((↑L : ℝ) * Z)),
    ∀ (hCp_pos : 0 < CpConst),
    ∀ (hC_ge_Cp : CpConst ≤ C),
    ∀ (hC_coef_I : 3 * C_pp ≤ C - 1),
    ∀ (X0_prop : ℝ),
    ∀ (hprop41 : ∀ (X : ℝ), X0_prop ≤ X → ∀ (A M : ℕ), 0 < A → 1 < M → ∀ (hAM : A ∣ M), √X * Real.log ((↑M : ℝ) * X) ≤ X ^ (1 - etaIn) / (↑A : ℝ) → ∀ (P : Finset ℕ), (∀ p ∈ P, Nat.Prime p ∧ X / 2 < (↑p : ℝ) ∧ (↑p : ℝ) ≤ X ∧ p.Coprime M ∧ p % A = A - 1) → X ^ (1 - alphaIn) / (↑A : ℝ) ≤ (↑P.card : ℝ) → ∃ S ⊆ P, (↑P.card : ℝ) / 2 ≤ (↑S.card : ℝ) ∧ have toUnit := fun p => if h : p.Coprime M then ZMod.unitOfCoprime p h else 1; have H := Subgroup.comap (ZMod.unitsMap hAM) (Subgroup.closure {-1}); let D := Subgroup.closure (toUnit '' (↑S : Set ℕ)); D ≤ H ∧ (↑(D.relIndex H) : ℝ) ≤ X ^ deltaIn ∧ (∀ (ψ : ↥D →* ℂˣ), ψ ≠ 1 → (↑S.card : ℝ) * X ^ (-deltaIn) ≤ ∑ p : ↥S, |(↑((ψ : ↥D → ℂˣ) ⟨toUnit (↑p : ℕ), Subgroup.subset_closure (Exists.intro (↑p : ℕ) ⟨p.property, rfl⟩)⟩) : ℂ).arg| / (2 * Real.pi)) ∧ (∀ (g : ↥D), ∃ T ⊆ S, ∏ p ∈ T, toUnit p = (↑g : (ZMod M)ˣ)) ∧ ∀ (s : ℕ), X ^ betaIn * Real.log (2 * (↑M : ℝ)) ≤ (↑s : ℝ) → have Covers := fun (f : Fin s → ↥S) => ∀ (g : ↥D), ∃ (T : Finset (Fin s)), ∏ i ∈ T, toUnit (↑(f i) : ℕ) = (↑g : (ZMod M)ˣ); (1 - gammaCov) * (↑S.card : ℝ) ^ s ≤ (↑(Finset.filter Covers Finset.univ).card : ℝ)),
    ∀ (K5 X5 : ℝ),
    let K5' : ℝ := max K5 0;
    ∀ (hK5'_nonneg : 0 ≤ K5'),
    ∀ (X0_Z0p : ℝ),
    ∀ (hX0_Z0p : ∀ (b : ℝ), X0_Z0p ≤ b → Z0p ≤ b ^ CpConst),
    ∀ (m t : ℕ),
    ∀ (hm : 1 < m),
    ∀ (hodd : Odd m),
    ∀ (ht : (t ^ 2 + 1) % m = 0),
    ∀ (B g' : ℕ),
    let hconstVal : ℝ := CpConst + 300 * C_pp + 64 * K5' + Real.log (2 * (↑m : ℝ)) + 1000;
    ∀ (hX2 : 2 ≤ X),
    ∀ (hXprop : X0_prop ≤ X),
    ∀ (hXZ0p : X0_Z0p ≤ X),
    ∀ (P1 P2 F : Finset ℕ),
    ∀ (hP1sub : P1 ⊆ smoothFilter m t B 2 aConst X),
    ∀ (hP2sub : P2 ⊆ smoothFilter m t B KConst (aConst / (2 * CpConst)) (X ^ CpConst)),
    ∀ (hFsubP2 : F ⊆ P2),
    ∀ (hFcard : X ^ 7 ≤ (↑F.card : ℝ)),
    ∀ (hFlog : Real.log (↑(F.lcm (fun (f : ℕ) => f ^ 2 - 1) : ℕ) : ℝ) ≤ X ^ aConst),
    ∀ (hsignP : ∀ u ∈ P1 ∪ P2, ∀ v ∈ P1 ∪ P2, ∀ (ℓ : ℕ), Nat.Prime ℓ → ℓ ≠ 2 → ¬(ℓ ∣ u - 1 ∧ ℓ ∣ v + 1)),
    ∀ (hX16 : 16 ≤ X),
    ∀ (hlog_small : Real.log X ≤ X ^ (aConst / 60)),
    ∀ (h12log2_small : 12 * Real.log X ^ 2 ≤ X ^ (aConst / 60)),
    ∀ (h2small : 2 ≤ X ^ (aConst / 60)),
    ∀ (hconst_le : hconstVal ≤ X ^ (aConst / 60)),
    ∀ (hV_gt3 : 3 < X ^ ((1 - aConst) / 2)),
    ∀ (hmarginI : X ^ (1 - alphaIn) + X ^ (0.61 : ℝ) ≤ X ^ (1 - gammaIn)),
    ∀ (hmarginDiff : 2 * X ^ (1 - alphaIn) ≤ X ^ (1 - gammaIn)),
    ∀ (hmarginII : 6 * X ^ (0.54 : ℝ) ≤ X ^ (1 - gammaIn)),
    ∀ (hFmargin : X ^ (0.61 : ℝ) ≤ X ^ 7 / 2),
    ∀ (hX1 : 1 ≤ X),
    ∀ (hXpos : 0 < X),
    ∀ (hlog_nonneg : 0 ≤ Real.log X),
    ∀ (hlog_ge1 : 1 ≤ Real.log X),
    ∀ (hZ2 : 2 ≤ X ^ CpConst),
    ∀ (hXleZ : X ≤ X ^ CpConst),
    ∀ (hZhalf_gt_X : X < X ^ CpConst / 2),
    ∀ (hlogX_Z : Real.log (X ^ CpConst) = CpConst * Real.log X),
    ∀ (hP1_mem : ∀ p ∈ P1, Nat.Prime p ∧ X / 2 < (↑p : ℝ) ∧ (↑p : ℝ) ≤ X ∧ p % 48 = 35 ∧ p % m = t % m ∧ (∀ ℓ ∈ (p - 1).primeFactors, (↑ℓ : ℝ) ≤ X ^ aConst) ∧ 2 ≤ (Finset.filter (fun (ℓ : ℕ) => X ^ aConst < (↑ℓ : ℝ) ∧ (↑ℓ : ℝ) ≤ X ^ bConst) ((p + 1).primeFactors)).card),
    ∀ (hP2_mem : ∀ p ∈ P2, Nat.Prime p ∧ X ^ CpConst / 2 < (↑p : ℝ) ∧ (↑p : ℝ) ≤ X ^ CpConst ∧ p % 48 = 35 ∧ p % m = t % m ∧ (∀ ℓ ∈ (p - 1).primeFactors, (↑ℓ : ℝ) ≤ X ^ (aConst / 2)) ∧ KConst ≤ (Finset.filter (fun (ℓ : ℕ) => X ^ (aConst / 2) < (↑ℓ : ℝ) ∧ (↑ℓ : ℝ) ≤ (X ^ CpConst) ^ ((10 : ℝ) ^ (-4 : ℤ))) ((p + 1).primeFactors)).card),
    ∀ (hcaseI : ∃ P' ⊆ P1, X ^ (1 - gammaIn) ≤ (↑P'.card : ℝ) ∧ ∀ p ∈ P', ∀ ℓ ∈ (p + 1).primeFactors, (↑ℓ : ℝ) ≤ X ^ ((1 - aConst) / 2)),
    G := by
  intro X C_pp C G hG hCpp_pos Z0p hprog hCp_pos hC_ge_Cp hC_coef_I X0_prop hprop41 K5 X5 K5' hK5'_nonneg X0_Z0p hX0_Z0p m t hm hodd ht B g' hconstVal hX2 hXprop hXZ0p P1 P2 F hP1sub hP2sub hFsubP2 hFcard hFlog hsignP hX16 hlog_small h12log2_small h2small hconst_le hV_gt3 hmarginI hmarginDiff hmarginII hFmargin hX1 hXpos hlog_nonneg hlog_ge1 hZ2 hXleZ hZhalf_gt_X hlogX_Z hP1_mem hP2_mem hcaseI
  subst hG
  obtain ⟨P', hP'subP1, hP'card, hP'succ⟩ := hcaseI
  have hP'_base : ∀ p ∈ P', p.Prime ∧ X / 2 < (p : ℝ) ∧ (p : ℝ) ≤ X ∧
      p % 48 = 35 ∧ p % m = t % m ∧
      (∀ ℓ ∈ (p - 1).primeFactors, (ℓ : ℝ) ≤ X ^ aConst) := by
    intro p hp
    obtain ⟨hprime, hlow, hhigh, h48, hpm, hsmooth, _⟩ := hP1_mem p (hP'subP1 hp)
    exact ⟨hprime, hlow, hhigh, h48, hpm, hsmooth⟩
  have hP'_lcmdata : ∀ p ∈ P', p.Prime ∧ X / 2 < (p : ℝ) ∧ (p : ℝ) ≤ X ∧
      (∀ ℓ ∈ (p - 1).primeFactors, (ℓ : ℝ) ≤ X ^ aConst) ∧
      (∀ ℓ ∈ (p + 1).primeFactors, (ℓ : ℝ) ≤ X ^ ((1 - aConst) / 2)) := by
    intro p hp
    obtain ⟨hprime, hlow, hhigh, h48, hpm, hsmooth⟩ := hP'_base p hp
    exact ⟨hprime, hlow, hhigh, hsmooth, hP'succ p hp⟩
  let q1 : ℕ → ℕ := fun _ => 1
  let U : Finset ℕ := F ∪ P'
  have hP'ne : P'.Nonempty := by
    have hposR : 0 < (P'.card : ℝ) :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos hXpos _) hP'card
    have hposN : 0 < P'.card := by exact_mod_cast hposR
    exact Finset.card_pos.mp hposN
  have hUne : U.Nonempty := by
    obtain ⟨p, hp⟩ := hP'ne
    exact ⟨p, Finset.mem_union_right F hp⟩
  have hU_mod24 : ∀ u ∈ U, u % 24 = 11 := by
    intro u hu
    rcases Finset.mem_union.mp hu with hF | hP
    · exact mod24_of_mod48_35 (hP2_mem u (hFsubP2 hF)).2.2.2.1
    · exact mod24_of_mod48_35 (hP'_base u hP).2.2.2.1
  have hU_modm : ∀ u ∈ U, u % m = t % m := by
    intro u hu
    rcases Finset.mem_union.mp hu with hF | hP
    · exact (hP2_mem u (hFsubP2 hF)).2.2.2.2.1
    · exact (hP'_base u hP).2.2.2.2.1
  have hU_q : ∀ u ∈ U, q1 u = 1 ∨ ((q1 u).Prime ∧ 3 < q1 u ∧
      q1 u ∣ u + 1 ∧ ¬ (q1 u) ^ 2 ∣ u + 1) := fun u _ => Or.inl rfl
  have hU_sign : ∀ u ∈ U, ∀ v ∈ U, ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 →
      ¬ (ℓ ∣ u - 1 ∧ ℓ ∣ v + 1) := by
    intro u hu v hv ℓ hℓ hℓ2 hbad
    apply hsignP u ?_ v ?_ ℓ hℓ hℓ2 hbad
    · rcases Finset.mem_union.mp hu with hF | hP
      · exact Finset.mem_union_right P1 (hFsubP2 hF)
      · exact Finset.mem_union_left P2 (hP'subP1 hP)
    · rcases Finset.mem_union.mp hv with hF | hP
      · exact Finset.mem_union_right P1 (hFsubP2 hF)
      · exact Finset.mem_union_left P2 (hP'subP1 hP)
  obtain ⟨p0, hp0prime, hp0gtZ, hp048, hp0m, hpdu_raw, hLdvd_raw, hdusq_raw,
    hp0log_raw⟩ :=
    WilliamsVariants.p211w_root (U := U) (q := q1) (m := m) (t := t)
      hUne hU_mod24 hU_q hU_sign hm hodd ht hU_modm
      C_pp Z0p hCpp_pos hprog (X ^ CpConst) (hX0_Z0p X hXZ0p) hZ2
  have hdU_eq : (fun u => (u ^ 2 - 1) / q1 u) = fun u => u ^ 2 - 1 := by
    funext u; simp [q1]
  let L : ℕ := U.lcm (fun u => (u ^ 2 - 1) / q1 u)
  have hL_simp : L = U.lcm (fun u => u ^ 2 - 1) := by
    dsimp [L]
    rw [hdU_eq]
  have hpdu : ∀ u ∈ U, p0 ≡ u [MOD (u ^ 2 - 1) / 2] := by
    intro u hu
    have h := hpdu_raw u hu
    simpa [q1] using h
  have hdusq : ∀ u ∈ U, (u ^ 2 - 1) ∣ p0 ^ 2 - 1 := by
    intro u hu
    have h := hdusq_raw u hu
    simpa [q1] using h
  have hp0logL : Real.log (p0 : ℝ) ≤
      C_pp * Real.log (((2 * m * L : ℕ) : ℝ) * X ^ CpConst) := by
    have h := hp0log_raw
    simpa [L, q1, Nat.div_one] using h
  have hp0gt2 : 2 < p0 := by
    have : (2 : ℝ) < (p0 : ℝ) := lt_of_le_of_lt hZ2 hp0gtZ
    exact_mod_cast this
  have hp0ge3 : 3 ≤ p0 := by omega
  have hp0sq_ge : 9 ≤ p0 ^ 2 := by nlinarith
  let M : ℕ := p0 ^ 2 - 1
  have hMpos : 0 < M := by dsimp [M]; omega
  have hMgt1 : 1 < M := by dsimp [M]; omega
  let Lf : ℕ := F.lcm (fun f => f ^ 2 - 1)
  let Lp : ℕ := P'.lcm (fun p => p ^ 2 - 1)
  have hL_decomp : L = Nat.lcm Lf Lp := by
    dsimp [L, Lf, Lp, U]
    rw [hdU_eq, Finset.lcm_union]
    exact lcm_eq_nat_lcm _ _
  have hfF_ne : ∀ f ∈ F, f ^ 2 - 1 ≠ 0 := by
    intro f hf
    have hfp := (hP2_mem f (hFsubP2 hf)).1
    have h2 : 2 ≤ f := hfp.two_le
    have hsq : 4 ≤ f ^ 2 := by nlinarith
    omega
  have hpP_ne : ∀ p ∈ P', p ^ 2 - 1 ≠ 0 := by
    intro p hp
    have hpp := (hP'_base p hp).1
    have h2 : 2 ≤ p := hpp.two_le
    have hsq : 4 ≤ p ^ 2 := by nlinarith only [h2]
    omega
  have hLf_pos : 0 < Lf := by
    apply Nat.pos_of_ne_zero
    rw [Finset.lcm_ne_zero_iff]
    intro f hf; exact hfF_ne f hf
  have hLp_pos : 0 < Lp := by
    apply Nat.pos_of_ne_zero
    rw [Finset.lcm_ne_zero_iff]
    intro p hp; exact hpP_ne p hp
  have hL_dvd_prod : L ∣ Lf * Lp := by
    rw [hL_decomp]
    exact lcm_dvd (dvd_mul_right Lf Lp) ⟨Lf, by ring⟩
  have hL_pos : 0 < L := by
    obtain ⟨c, hc⟩ := hL_dvd_prod
    have hprod_pos : 0 < Lf * Lp := mul_pos hLf_pos hLp_pos
    have hLc : L * c ≠ 0 := by rw [← hc]; exact hprod_pos.ne'
    exact Nat.pos_of_ne_zero (left_ne_zero_of_mul hLc)
  have hPlog_le := log_lcm_sq_sub_one_caseI_le (P' := P') (X := X)
    (by linarith) hP'_lcmdata
  have hP_le_pow : Real.log (Lp : ℝ) ≤ X ^ (1 / 2 - 29 * aConst / 60) := by
    have hpow_exp : (1 - aConst) / 2 + aConst / 60 = 1 / 2 - 29 * aConst / 60 := by
      unfold aConst; ring
    calc Real.log (Lp : ℝ)
        ≤ 12 * X ^ ((1 - aConst) / 2) * (Real.log X) ^ 2 := by
          simpa [Lp] using hPlog_le
      _ = X ^ ((1 - aConst) / 2) * (12 * (Real.log X) ^ 2) := by ring
      _ ≤ X ^ ((1 - aConst) / 2) * X ^ (aConst / 60) := by
          exact mul_le_mul_of_nonneg_left h12log2_small (Real.rpow_pos_of_pos hXpos _).le
      _ = X ^ ((1 - aConst) / 2 + aConst / 60) := by
          rw [← Real.rpow_add hXpos]
      _ = X ^ (1 / 2 - 29 * aConst / 60) := by rw [hpow_exp]
  have hlogLf_le : Real.log (Lf : ℝ) ≤ X ^ (1 / 2 - 29 * aConst / 60) := by
    have hexp : aConst ≤ 1 / 2 - 29 * aConst / 60 := by unfold aConst; norm_num
    calc Real.log (Lf : ℝ) ≤ X ^ aConst := by simpa [Lf] using hFlog
      _ ≤ X ^ (1 / 2 - 29 * aConst / 60) :=
          Real.rpow_le_rpow_of_exponent_le hX1 hexp
  have hlogL_le : Real.log (L : ℝ) ≤ X ^ (1 / 2 - 28 * aConst / 60) := by
    have hprod_log : Real.log (L : ℝ) ≤ Real.log (Lf : ℝ) + Real.log (Lp : ℝ) := by
      have hle : L ≤ Lf * Lp :=
        Nat.le_of_dvd (mul_pos hLf_pos hLp_pos) hL_dvd_prod
      calc Real.log (L : ℝ) ≤ Real.log ((Lf * Lp : ℕ) : ℝ) := by
            apply Real.log_le_log (by exact_mod_cast hL_pos)
            exact_mod_cast hle
        _ = Real.log (Lf : ℝ) + Real.log (Lp : ℝ) := by
            rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast hLf_pos.ne')
              (by exact_mod_cast hLp_pos.ne')]
    calc Real.log (L : ℝ)
        ≤ Real.log (Lf : ℝ) + Real.log (Lp : ℝ) := hprod_log
      _ ≤ X ^ (1 / 2 - 29 * aConst / 60) + X ^ (1 / 2 - 29 * aConst / 60) :=
          add_le_add hlogLf_le hP_le_pow
      _ = 2 * X ^ (1 / 2 - 29 * aConst / 60) := by ring
      _ ≤ X ^ (aConst / 60) * X ^ (1 / 2 - 29 * aConst / 60) := by
          have hexp : aConst / 60 = 0 + aConst / 60 := by ring
          have hx := mul_le_mul_of_nonneg_right h2small
            (Real.rpow_pos_of_pos hXpos (1 / 2 - 29 * aConst / 60)).le
          linarith
      _ = X ^ (aConst / 60 + (1 / 2 - 29 * aConst / 60)) := by
          rw [Real.rpow_add hXpos]
      _ = X ^ (1 / 2 - 28 * aConst / 60) := by
          congr 1; ring
  have hconst_ge1000 : (1000 : ℝ) ≤ X ^ (aConst / 60) := by
    have hmem : (1000 : ℝ) ≤ hconstVal := by
      dsimp [hconstVal]
      have hcp : 0 < CpConst := CpConst_pos
      have hcpp : 0 < C_pp := hCpp_pos
      have hK : 0 ≤ K5' := hK5'_nonneg
      have hlogm : 0 ≤ Real.log (2 * (m : ℝ)) := by
        apply Real.log_nonneg
        have hm2 : (1 : ℝ) ≤ 2 * (m : ℝ) := by
          have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 2 ≤ m by omega)
          nlinarith
        linarith
      nlinarith
    exact le_trans hmem hconst_le
  have h2leX01 : (2 : ℝ) ≤ X ^ (0.01 : ℝ) := by
    have hle : X ^ (aConst / 60) ≤ X ^ (0.01 : ℝ) := by
      apply Real.rpow_le_rpow_of_exponent_le hX1
      unfold aConst; norm_num
    exact le_trans (by norm_num) (le_trans hconst_ge1000 hle)
  have h3_small : (3 : ℝ) ≤ X ^ (aConst / 60) :=
    le_trans (by norm_num) hconst_ge1000
  have hlog2m_le_const : Real.log (2 * (m : ℝ)) ≤ X ^ (aConst / 60) := by
    have hmem : Real.log (2 * (m : ℝ)) ≤ hconstVal := by
      dsimp [hconstVal]
      have hcp : 0 < CpConst := CpConst_pos
      have hcpp : 0 < C_pp := hCpp_pos
      have hK : 0 ≤ K5' := hK5'_nonneg
      have hlogm : 0 ≤ Real.log (2 * (m : ℝ)) := by
        apply Real.log_nonneg
        have hm2 : (1 : ℝ) ≤ 2 * (m : ℝ) := by
          have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 2 ≤ m by omega)
          nlinarith
        linarith
      linarith
    exact le_trans hmem hconst_le
  have hconst_le_small_x : CpConst ≤ X ^ (aConst / 60) := by
    have hmem : CpConst ≤ hconstVal := by
      dsimp [hconstVal]
      have hcpp : 0 < C_pp := hCpp_pos
      have hK : 0 ≤ K5' := hK5'_nonneg
      have hlogm : 0 ≤ Real.log (2 * (m : ℝ)) := by
        apply Real.log_nonneg
        have hm2 : (1 : ℝ) ≤ 2 * (m : ℝ) := by
          have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 2 ≤ m by omega)
          nlinarith
        linarith
      linarith
    exact le_trans hmem hconst_le
  have hlog2m_le : Real.log (2 * (m : ℝ)) ≤ X ^ (1 / 2 - 28 * aConst / 60) := by
    have hexp : aConst / 60 ≤ 1 / 2 - 28 * aConst / 60 := by unfold aConst; norm_num
    exact le_trans hlog2m_le_const (Real.rpow_le_rpow_of_exponent_le hX1 hexp)
  have hlogZ_le : Real.log (X ^ CpConst) ≤ X ^ (1 / 2 - 28 * aConst / 60) := by
    calc Real.log (X ^ CpConst) = CpConst * Real.log X := hlogX_Z
      _ ≤ X ^ (aConst / 60) * X ^ (aConst / 60) := by
          exact mul_le_mul hconst_le_small_x hlog_small hlog_nonneg
            (Real.rpow_pos_of_pos hXpos _).le
      _ = X ^ (2 * aConst / 60) := by
          rw [← Real.rpow_add hXpos]
          congr 1; ring
      _ ≤ X ^ (1 / 2 - 28 * aConst / 60) := by
          apply Real.rpow_le_rpow_of_exponent_le hX1
          unfold aConst; norm_num
  have hlogarg_eq : Real.log (((2 * m * L : ℕ) : ℝ) * X ^ CpConst) =
      Real.log (2 * (m : ℝ)) + Real.log (L : ℝ) + Real.log (X ^ CpConst) := by
    have h2mL_pos : 0 < ((2 * m * L : ℕ) : ℝ) := by
      have h2m : 0 < (2 * m : ℕ) := by omega
      have hLcast : 0 < (L : ℝ) := by exact_mod_cast hL_pos
      have : ((2 * m * L : ℕ) : ℝ) = ((2 * m : ℕ) : ℝ) * (L : ℝ) := by push_cast; ring
      rw [this]
      exact mul_pos (by exact_mod_cast h2m) hLcast
    rw [Real.log_mul h2mL_pos.ne' (Real.rpow_pos_of_pos hXpos _).ne']
    have h2mL_eq : ((2 * m * L : ℕ) : ℝ) = (2 * (m : ℝ)) * (L : ℝ) := by
      push_cast; ring
    rw [h2mL_eq, Real.log_mul (by positivity) (by exact_mod_cast hL_pos.ne')]
  exact WilliamsVariants.p211w_top_i2 X C_pp C rfl _ rfl hCpp_pos hCp_pos hC_ge_Cp hC_coef_I X0_prop hprop41 K5 X5 K5' rfl hK5'_nonneg m t hm hodd ht B g' hconstVal rfl hX2 hXprop P1 P2 F hP1sub hP2sub hFsubP2 hFcard hX16 hlog_small h2small hconst_le hV_gt3 hmarginI hmarginDiff hmarginII hFmargin hX1 hXpos hlog_nonneg hlog_ge1 hXleZ hZhalf_gt_X hP1_mem hP2_mem P' hP'subP1 hP'card hP'_base q1 rfl U rfl p0 hp0prime hp0gtZ hp048 hp0m L rfl hpdu hdusq hp0logL M rfl hMpos hMgt1 hlogL_le h2leX01 h3_small hlog2m_le hlogZ_le hlogarg_eq

open ShuniaWilliams ShuniaWilliams.G2b5 ShuniaWilliams.G2b2 ShuniaWilliams.G2b4 in
open Classical in
theorem solution :
    ∀ (X : ℝ),
    ∀ (C_pp : ℝ),
    ∀ (C : ℝ),
    ∀ (hdef_C : C = (CpConst + 2 + C_pp * (CpConst + 2) : ℝ)),
    ∀ (G : Prop) (hG : G =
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
          (∀ g : (ZMod (p₀ ^ 2 - 1))ˣ, g ∈ D → ∃ T ⊆ corr.toFinset,
          ∏ p ∈ T, (p : ZMod (p₀ ^ 2 - 1)) = (g : ZMod (p₀ ^ 2 - 1))) ∧
          (∀ j < corr.length, ∀ uv ∈ pairs j,
          (∏ r ∈ uv.1, r) ≡ (∏ r ∈ uv.2, r) [MOD (p₀ ^ 2 - 1) * ((corr.take j).map q).prod]) ∧
          (∀ (j : ℕ) (hj : j < corr.length), ∀ E ⊆ pairs j, (E.card : ℝ) ≤ X ^ (0.6 : ℝ) →
          ∀ a : ZMod (q (corr.get ⟨j, hj⟩)), a ≠ 0 → ∃ T ⊆ pairs j \ E,
          ∏ uv ∈ T, ((∏ r ∈ uv.1, (r : ZMod (q (corr.get ⟨j, hj⟩)))) *
          (∏ r ∈ uv.2, (r : ZMod (q (corr.get ⟨j, hj⟩))))⁻¹) = a)),
    ∀ (hCpp_pos : 0 < C_pp),
    ∀ (Z0p : ℝ),
    ∀ (hprog : ∀ (Z : ℝ), Z0p ≤ Z → ∀ (L : ℕ), 2 ≤ L → ∀ (g : ℕ), g.Coprime L → ∃ p₀, Nat.Prime p₀ ∧ Z < (↑p₀ : ℝ) ∧ p₀ ≡ g [MOD L] ∧ Real.log (↑p₀ : ℝ) ≤ C_pp * Real.log ((↑L : ℝ) * Z)),
    ∀ (hCp_pos : 0 < CpConst),
    ∀ (hC_ge_Cp : CpConst ≤ C),
    ∀ (hC_coef_I : 3 * C_pp ≤ C - 1),
    ∀ (X0_prop : ℝ),
    ∀ (hprop41 : ∀ (X : ℝ), X0_prop ≤ X → ∀ (A M : ℕ), 0 < A → 1 < M → ∀ (hAM : A ∣ M), √X * Real.log ((↑M : ℝ) * X) ≤ X ^ (1 - etaIn) / (↑A : ℝ) → ∀ (P : Finset ℕ), (∀ p ∈ P, Nat.Prime p ∧ X / 2 < (↑p : ℝ) ∧ (↑p : ℝ) ≤ X ∧ p.Coprime M ∧ p % A = A - 1) → X ^ (1 - alphaIn) / (↑A : ℝ) ≤ (↑P.card : ℝ) → ∃ S ⊆ P, (↑P.card : ℝ) / 2 ≤ (↑S.card : ℝ) ∧ have toUnit := fun p => if h : p.Coprime M then ZMod.unitOfCoprime p h else 1; have H := Subgroup.comap (ZMod.unitsMap hAM) (Subgroup.closure {-1}); let D := Subgroup.closure (toUnit '' (↑S : Set ℕ)); D ≤ H ∧ (↑(D.relIndex H) : ℝ) ≤ X ^ deltaIn ∧ (∀ (ψ : ↥D →* ℂˣ), ψ ≠ 1 → (↑S.card : ℝ) * X ^ (-deltaIn) ≤ ∑ p : ↥S, |(↑((ψ : ↥D → ℂˣ) ⟨toUnit (↑p : ℕ), Subgroup.subset_closure (Exists.intro (↑p : ℕ) ⟨p.property, rfl⟩)⟩) : ℂ).arg| / (2 * Real.pi)) ∧ (∀ (g : ↥D), ∃ T ⊆ S, ∏ p ∈ T, toUnit p = (↑g : (ZMod M)ˣ)) ∧ ∀ (s : ℕ), X ^ betaIn * Real.log (2 * (↑M : ℝ)) ≤ (↑s : ℝ) → have Covers := fun (f : Fin s → ↥S) => ∀ (g : ↥D), ∃ (T : Finset (Fin s)), ∏ i ∈ T, toUnit (↑(f i) : ℕ) = (↑g : (ZMod M)ˣ); (1 - gammaCov) * (↑S.card : ℝ) ^ s ≤ (↑(Finset.filter Covers Finset.univ).card : ℝ)),
    ∀ (K5 X5 : ℝ),
    ∀ (K5' : ℝ),
    ∀ (hdef_K5' : K5' = (max K5 0 : ℝ)),
    ∀ (hK5'_nonneg : 0 ≤ K5'),
    ∀ (X0_Z0p : ℝ),
    ∀ (hX0_Z0p : ∀ (b : ℝ), X0_Z0p ≤ b → Z0p ≤ b ^ CpConst),
    ∀ (m t : ℕ),
    ∀ (hm : 1 < m),
    ∀ (hodd : Odd m),
    ∀ (ht : (t ^ 2 + 1) % m = 0),
    ∀ (B g' : ℕ),
    ∀ (hconstVal : ℝ),
    ∀ (hdef_hconstVal : hconstVal = (CpConst + 300 * C_pp + 64 * K5' + Real.log (2 * (↑m : ℝ)) + 1000 : ℝ)),
    ∀ (hX2 : 2 ≤ X),
    ∀ (hXprop : X0_prop ≤ X),
    ∀ (hXZ0p : X0_Z0p ≤ X),
    ∀ (P1 P2 F : Finset ℕ),
    ∀ (hP1sub : P1 ⊆ smoothFilter m t B 2 aConst X),
    ∀ (hP2sub : P2 ⊆ smoothFilter m t B KConst (aConst / (2 * CpConst)) (X ^ CpConst)),
    ∀ (hFsubP2 : F ⊆ P2),
    ∀ (hFcard : X ^ 7 ≤ (↑F.card : ℝ)),
    ∀ (hFlog : Real.log (↑(F.lcm (fun (f : ℕ) => f ^ 2 - 1) : ℕ) : ℝ) ≤ X ^ aConst),
    ∀ (hsignP : ∀ u ∈ P1 ∪ P2, ∀ v ∈ P1 ∪ P2, ∀ (ℓ : ℕ), Nat.Prime ℓ → ℓ ≠ 2 → ¬(ℓ ∣ u - 1 ∧ ℓ ∣ v + 1)),
    ∀ (hX16 : 16 ≤ X),
    ∀ (hlog_small : Real.log X ≤ X ^ (aConst / 60)),
    ∀ (h12log2_small : 12 * Real.log X ^ 2 ≤ X ^ (aConst / 60)),
    ∀ (h2small : 2 ≤ X ^ (aConst / 60)),
    ∀ (hconst_le : hconstVal ≤ X ^ (aConst / 60)),
    ∀ (hV_gt3 : 3 < X ^ ((1 - aConst) / 2)),
    ∀ (hmarginI : X ^ (1 - alphaIn) + X ^ (0.61 : ℝ) ≤ X ^ (1 - gammaIn)),
    ∀ (hmarginDiff : 2 * X ^ (1 - alphaIn) ≤ X ^ (1 - gammaIn)),
    ∀ (hmarginII : 6 * X ^ (0.54 : ℝ) ≤ X ^ (1 - gammaIn)),
    ∀ (hFmargin : X ^ (0.61 : ℝ) ≤ X ^ 7 / 2),
    ∀ (hX1 : 1 ≤ X),
    ∀ (hXpos : 0 < X),
    ∀ (hlog_nonneg : 0 ≤ Real.log X),
    ∀ (hlog_ge1 : 1 ≤ Real.log X),
    ∀ (hZ2 : 2 ≤ X ^ CpConst),
    ∀ (hXleZ : X ≤ X ^ CpConst),
    ∀ (hZhalf_gt_X : X < X ^ CpConst / 2),
    ∀ (hlogX_Z : Real.log (X ^ CpConst) = CpConst * Real.log X),
    ∀ (hP1_mem : ∀ p ∈ P1, Nat.Prime p ∧ X / 2 < (↑p : ℝ) ∧ (↑p : ℝ) ≤ X ∧ p % 48 = 35 ∧ p % m = t % m ∧ (∀ ℓ ∈ (p - 1).primeFactors, (↑ℓ : ℝ) ≤ X ^ aConst) ∧ 2 ≤ (Finset.filter (fun (ℓ : ℕ) => X ^ aConst < (↑ℓ : ℝ) ∧ (↑ℓ : ℝ) ≤ X ^ bConst) ((p + 1).primeFactors)).card),
    ∀ (hP2_mem : ∀ p ∈ P2, Nat.Prime p ∧ X ^ CpConst / 2 < (↑p : ℝ) ∧ (↑p : ℝ) ≤ X ^ CpConst ∧ p % 48 = 35 ∧ p % m = t % m ∧ (∀ ℓ ∈ (p - 1).primeFactors, (↑ℓ : ℝ) ≤ X ^ (aConst / 2)) ∧ KConst ≤ (Finset.filter (fun (ℓ : ℕ) => X ^ (aConst / 2) < (↑ℓ : ℝ) ∧ (↑ℓ : ℝ) ≤ (X ^ CpConst) ^ ((10 : ℝ) ^ (-4 : ℤ))) ((p + 1).primeFactors)).card),
    ∀ (hcaseI : ∃ P' ⊆ P1, X ^ (1 - gammaIn) ≤ (↑P'.card : ℝ) ∧ ∀ p ∈ P', ∀ ℓ ∈ (p + 1).primeFactors, (↑ℓ : ℝ) ≤ X ^ ((1 - aConst) / 2)),
    G := by
  intro X C_pp C hdef_C G hG hCpp_pos Z0p hprog hCp_pos hC_ge_Cp hC_coef_I X0_prop hprop41 K5 X5 K5' hdef_K5' hK5'_nonneg X0_Z0p hX0_Z0p m t hm hodd ht B g' hconstVal hdef_hconstVal hX2 hXprop hXZ0p P1 P2 F hP1sub hP2sub hFsubP2 hFcard hFlog hsignP hX16 hlog_small h12log2_small h2small hconst_le hV_gt3 hmarginI hmarginDiff hmarginII hFmargin hX1 hXpos hlog_nonneg hlog_ge1 hZ2 hXleZ hZhalf_gt_X hlogX_Z hP1_mem hP2_mem hcaseI
  subst hdef_C
  subst hdef_K5'
  subst hdef_hconstVal
  exact core_p211w_top_i1 X C_pp G hG hCpp_pos Z0p hprog hCp_pos hC_ge_Cp hC_coef_I X0_prop hprop41 K5 X5 hK5'_nonneg X0_Z0p hX0_Z0p m t hm hodd ht B g' hX2 hXprop hXZ0p P1 P2 F hP1sub hP2sub hFsubP2 hFcard hFlog hsignP hX16 hlog_small h12log2_small h2small hconst_le hV_gt3 hmarginI hmarginDiff hmarginII hFmargin hX1 hXpos hlog_nonneg hlog_ge1 hZ2 hXleZ hZhalf_gt_X hlogX_Z hP1_mem hP2_mem hcaseI
