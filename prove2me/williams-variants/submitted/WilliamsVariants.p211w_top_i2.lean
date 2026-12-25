-- Clean-room: written from the paper's mathematics only; the author's Lean (autoresearch@c4f129171efb) was not read.
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ShuniaAssembly
import Definitions.Def_ShuniaWilliams_G2b5_P20_TopSplit_1
import Theorems.Thm_WilliamsVariants_p211w_case_one

open ShuniaWilliams ShuniaWilliams.G2b5 ShuniaWilliams.G2b2 ShuniaWilliams.G2b4 in
open Classical in
set_option maxHeartbeats 4000000 in
theorem core_p211w_top_i2 :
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
    ∀ (hCp_pos : 0 < CpConst),
    ∀ (hC_ge_Cp : CpConst ≤ C),
    ∀ (hC_coef_I : 3 * C_pp ≤ C - 1),
    ∀ (X0_prop : ℝ),
    ∀ (hprop41 : ∀ (X : ℝ), X0_prop ≤ X → ∀ (A M : ℕ), 0 < A → 1 < M → ∀ (hAM : A ∣ M), √X * Real.log ((↑M : ℝ) * X) ≤ X ^ (1 - etaIn) / (↑A : ℝ) → ∀ (P : Finset ℕ), (∀ p ∈ P, Nat.Prime p ∧ X / 2 < (↑p : ℝ) ∧ (↑p : ℝ) ≤ X ∧ p.Coprime M ∧ p % A = A - 1) → X ^ (1 - alphaIn) / (↑A : ℝ) ≤ (↑P.card : ℝ) → ∃ S ⊆ P, (↑P.card : ℝ) / 2 ≤ (↑S.card : ℝ) ∧ have toUnit := fun p => if h : p.Coprime M then ZMod.unitOfCoprime p h else 1; have H := Subgroup.comap (ZMod.unitsMap hAM) (Subgroup.closure {-1}); let D := Subgroup.closure (toUnit '' (↑S : Set ℕ)); D ≤ H ∧ (↑(D.relIndex H) : ℝ) ≤ X ^ deltaIn ∧ (∀ (ψ : ↥D →* ℂˣ), ψ ≠ 1 → (↑S.card : ℝ) * X ^ (-deltaIn) ≤ ∑ p : ↥S, |(↑((ψ : ↥D → ℂˣ) ⟨toUnit (↑p : ℕ), Subgroup.subset_closure (Exists.intro (↑p : ℕ) ⟨p.property, rfl⟩)⟩) : ℂ).arg| / (2 * Real.pi)) ∧ (∀ (g : ↥D), ∃ T ⊆ S, ∏ p ∈ T, toUnit p = (↑g : (ZMod M)ˣ)) ∧ ∀ (s : ℕ), X ^ betaIn * Real.log (2 * (↑M : ℝ)) ≤ (↑s : ℝ) → have Covers := fun (f : Fin s → ↥S) => ∀ (g : ↥D), ∃ (T : Finset (Fin s)), ∏ i ∈ T, toUnit (↑(f i) : ℕ) = (↑g : (ZMod M)ˣ); (1 - gammaCov) * (↑S.card : ℝ) ^ s ≤ (↑(Finset.filter Covers Finset.univ).card : ℝ)),
    ∀ (K5 X5 : ℝ),
    let K5' : ℝ := max K5 0;
    ∀ (hK5'_nonneg : 0 ≤ K5'),
    ∀ (m t : ℕ),
    ∀ (hm : 1 < m),
    ∀ (hodd : Odd m),
    ∀ (ht : (t ^ 2 + 1) % m = 0),
    ∀ (B g' : ℕ),
    let hconstVal : ℝ := CpConst + 300 * C_pp + 64 * K5' + Real.log (2 * (↑m : ℝ)) + 1000;
    ∀ (hX2 : 2 ≤ X),
    ∀ (hXprop : X0_prop ≤ X),
    ∀ (P1 P2 F : Finset ℕ),
    ∀ (hP1sub : P1 ⊆ smoothFilter m t B 2 aConst X),
    ∀ (hP2sub : P2 ⊆ smoothFilter m t B KConst (aConst / (2 * CpConst)) (X ^ CpConst)),
    ∀ (hFsubP2 : F ⊆ P2),
    ∀ (hFcard : X ^ 7 ≤ (↑F.card : ℝ)),
    ∀ (hX16 : 16 ≤ X),
    ∀ (hlog_small : Real.log X ≤ X ^ (aConst / 60)),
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
    ∀ (hXleZ : X ≤ X ^ CpConst),
    ∀ (hZhalf_gt_X : X < X ^ CpConst / 2),
    ∀ (hP1_mem : ∀ p ∈ P1, Nat.Prime p ∧ X / 2 < (↑p : ℝ) ∧ (↑p : ℝ) ≤ X ∧ p % 48 = 35 ∧ p % m = t % m ∧ (∀ ℓ ∈ (p - 1).primeFactors, (↑ℓ : ℝ) ≤ X ^ aConst) ∧ 2 ≤ (Finset.filter (fun (ℓ : ℕ) => X ^ aConst < (↑ℓ : ℝ) ∧ (↑ℓ : ℝ) ≤ X ^ bConst) ((p + 1).primeFactors)).card),
    ∀ (hP2_mem : ∀ p ∈ P2, Nat.Prime p ∧ X ^ CpConst / 2 < (↑p : ℝ) ∧ (↑p : ℝ) ≤ X ^ CpConst ∧ p % 48 = 35 ∧ p % m = t % m ∧ (∀ ℓ ∈ (p - 1).primeFactors, (↑ℓ : ℝ) ≤ X ^ (aConst / 2)) ∧ KConst ≤ (Finset.filter (fun (ℓ : ℕ) => X ^ (aConst / 2) < (↑ℓ : ℝ) ∧ (↑ℓ : ℝ) ≤ (X ^ CpConst) ^ ((10 : ℝ) ^ (-4 : ℤ))) ((p + 1).primeFactors)).card),
    ∀ (P' : Finset ℕ),
    ∀ (hP'subP1 : P' ⊆ P1),
    ∀ (hP'card : X ^ (1 - gammaIn) ≤ (↑P'.card : ℝ)),
    ∀ (hP'_base : ∀ p ∈ P', Nat.Prime p ∧ X / 2 < (↑p : ℝ) ∧ (↑p : ℝ) ≤ X ∧ p % 48 = 35 ∧ p % m = t % m ∧ ∀ ℓ ∈ (p - 1).primeFactors, (↑ℓ : ℝ) ≤ X ^ aConst),
    let q1 : ℕ → ℕ := fun x => 1;
    let U : Finset ℕ := F ∪ P';
    ∀ (p0 : ℕ),
    ∀ (hp0prime : Nat.Prime p0),
    ∀ (hp0gtZ : X ^ CpConst < (↑p0 : ℝ)),
    ∀ (hp048 : p0 % 48 = 47),
    ∀ (hp0m : p0 % m = t % m),
    let L : ℕ := U.lcm fun (u : ℕ) => (u ^ 2 - 1) / q1 u;
    ∀ (hpdu : ∀ u ∈ U, p0 ≡ u [MOD (u ^ 2 - 1) / 2]),
    ∀ (hdusq : ∀ u ∈ U, u ^ 2 - 1 ∣ p0 ^ 2 - 1),
    ∀ (hp0logL : Real.log (↑p0 : ℝ) ≤ C_pp * Real.log ((↑(2 * m * L) : ℝ) * X ^ CpConst)),
    let M : ℕ := p0 ^ 2 - 1;
    ∀ (hMpos : 0 < M),
    ∀ (hMgt1 : 1 < M),
    ∀ (hlogL_le : Real.log (↑L : ℝ) ≤ X ^ (1 / 2 - 28 * aConst / 60)),
    ∀ (h2leX01 : 2 ≤ X ^ (0.01 : ℝ)),
    ∀ (h3_small : 3 ≤ X ^ (aConst / 60)),
    ∀ (hlog2m_le : Real.log (2 * (↑m : ℝ)) ≤ X ^ (1 / 2 - 28 * aConst / 60)),
    ∀ (hlogZ_le : Real.log (X ^ CpConst) ≤ X ^ (1 / 2 - 28 * aConst / 60)),
    ∀ (hlogarg_eq : Real.log ((↑(2 * m * L) : ℝ) * X ^ CpConst) = Real.log (2 * (↑m : ℝ)) + Real.log (↑L : ℝ) + Real.log (X ^ CpConst)),
    G := by
  intro X C_pp C G hG hCpp_pos hCp_pos hC_ge_Cp hC_coef_I X0_prop hprop41 K5 X5 K5' hK5'_nonneg m t hm hodd ht B g' hconstVal hX2 hXprop P1 P2 F hP1sub hP2sub hFsubP2 hFcard hX16 hlog_small h2small hconst_le hV_gt3 hmarginI hmarginDiff hmarginII hFmargin hX1 hXpos hlog_nonneg hlog_ge1 hXleZ hZhalf_gt_X hP1_mem hP2_mem P' hP'subP1 hP'card hP'_base q1 U p0 hp0prime hp0gtZ hp048 hp0m L hpdu hdusq hp0logL M hMpos hMgt1 hlogL_le h2leX01 h3_small hlog2m_le hlogZ_le hlogarg_eq
  subst hG
  have hlogarg_le : Real.log (((2 * m * L : ℕ) : ℝ) * X ^ CpConst) ≤
      X ^ (1 / 2 - 27 * aConst / 60) := by
    have h1 := hlog2m_le
    have h2 := hlogL_le
    have h3 := hlogZ_le
    calc Real.log (((2 * m * L : ℕ) : ℝ) * X ^ CpConst)
        = Real.log (2 * (m : ℝ)) + Real.log (L : ℝ) + Real.log (X ^ CpConst) := hlogarg_eq
      _ ≤ X ^ (1 / 2 - 28 * aConst / 60) + X ^ (1 / 2 - 28 * aConst / 60) +
            X ^ (1 / 2 - 28 * aConst / 60) := by linarith
      _ = 3 * X ^ (1 / 2 - 28 * aConst / 60) := by ring
      _ ≤ X ^ (aConst / 60) * X ^ (1 / 2 - 28 * aConst / 60) := by
          exact mul_le_mul_of_nonneg_right h3_small
            (Real.rpow_pos_of_pos hXpos _).le
      _ = X ^ (aConst / 60 + (1 / 2 - 28 * aConst / 60)) := by
          rw [Real.rpow_add hXpos]
      _ = X ^ (1 / 2 - 27 * aConst / 60) := by congr 1; ring
  have hp0log_bound : Real.log (p0 : ℝ) ≤ C_pp * X ^ (1 / 2 - 27 * aConst / 60) :=
    le_trans hp0logL (mul_le_mul_of_nonneg_left hlogarg_le hCpp_pos.le)
  have h2Cpp_small : 2 * C_pp ≤ X ^ (aConst / 60) := by
    have hmem : 2 * C_pp ≤ hconstVal := by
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
  have hlogM_le_T : Real.log (M : ℝ) ≤ X ^ (1 / 2 - 26 * aConst / 60) := by
    have hMlog_le : Real.log (M : ℝ) ≤ 2 * Real.log (p0 : ℝ) := by
      have hMcast : (M : ℝ) = ((p0 ^ 2 - 1 : ℕ) : ℝ) := rfl
      have hposM : 0 < ((p0 ^ 2 - 1 : ℕ) : ℝ) := by exact_mod_cast hMpos
      have hle : ((p0 ^ 2 - 1 : ℕ) : ℝ) ≤ ((p0 ^ 2 : ℕ) : ℝ) := by
        have : p0 ^ 2 - 1 ≤ p0 ^ 2 := Nat.sub_le _ _
        exact_mod_cast this
      rw [hMcast]
      calc Real.log ((p0 ^ 2 - 1 : ℕ) : ℝ) ≤ Real.log ((p0 ^ 2 : ℕ) : ℝ) :=
            Real.log_le_log hposM hle
        _ = Real.log ((p0 : ℝ) ^ 2) := by rw [Nat.cast_pow]
        _ = 2 * Real.log (p0 : ℝ) := by rw [Real.log_pow]; norm_num
    have hpow_add : aConst / 60 + (1 / 2 - 27 * aConst / 60) =
        1 / 2 - 26 * aConst / 60 := by ring
    calc Real.log (M : ℝ) ≤ 2 * Real.log (p0 : ℝ) := hMlog_le
      _ ≤ 2 * (C_pp * X ^ (1 / 2 - 27 * aConst / 60)) :=
          mul_le_mul_of_nonneg_left hp0log_bound (by norm_num)
      _ = (2 * C_pp) * X ^ (1 / 2 - 27 * aConst / 60) := by ring
      _ ≤ X ^ (aConst / 60) * X ^ (1 / 2 - 27 * aConst / 60) := by
          exact mul_le_mul_of_nonneg_right h2Cpp_small
            (Real.rpow_pos_of_pos hXpos _).le
      _ = X ^ (aConst / 60 + (1 / 2 - 27 * aConst / 60)) := by
          rw [Real.rpow_add hXpos]
      _ = X ^ (1 / 2 - 26 * aConst / 60) := by rw [hpow_add]
  have hp0log_bridge : Real.log (p0 : ℝ) ≤ (C - 1) * X ^ 3 * Real.log X := by
    have hT_le_cube : X ^ (1 / 2 - 27 * aConst / 60) ≤ X ^ 3 := by
      have h3 : X ^ (3 : ℝ) = X ^ 3 := Real.rpow_natCast X 3
      rw [← h3]
      apply Real.rpow_le_rpow_of_exponent_le hX1
      unfold aConst; norm_num
    have hC1_nonneg : 0 ≤ C - 1 := by linarith [hC_coef_I, hCpp_pos]
    have hCpp_le_C1 : C_pp ≤ C - 1 := by linarith [hC_coef_I, hCpp_pos]
    have hbase : C_pp * X ^ (1 / 2 - 27 * aConst / 60) ≤ (C - 1) * X ^ 3 := by
      have hxT_nonneg : 0 ≤ X ^ (1 / 2 - 27 * aConst / 60) :=
        (Real.rpow_pos_of_pos hXpos _).le
      exact mul_le_mul hCpp_le_C1 hT_le_cube hxT_nonneg hC1_nonneg
    have hcube_nonneg : 0 ≤ (C - 1) * X ^ 3 := by
      have hx3 : 0 ≤ X ^ 3 := by positivity
      exact mul_nonneg hC1_nonneg hx3
    calc Real.log (p0 : ℝ) ≤ C_pp * X ^ (1 / 2 - 27 * aConst / 60) := hp0log_bound
      _ ≤ (C - 1) * X ^ 3 := hbase
      _ ≤ (C - 1) * X ^ 3 * Real.log X := by
          have := mul_le_mul_of_nonneg_left hlog_ge1 hcube_nonneg
          linarith
  have hcond43 : Real.sqrt X * Real.log ((M : ℝ) * X) ≤
      X ^ (1 - etaIn) / ((1 : ℕ) : ℝ) := by
    have hlogMX_eq : Real.log ((M : ℝ) * X) = Real.log (M : ℝ) + Real.log X := by
      rw [Real.log_mul (by exact_mod_cast hMpos.ne') hXpos.ne']
    have hlogX_le_T : Real.log X ≤ X ^ (1 / 2 - 26 * aConst / 60) := by
      have hexp : aConst / 60 ≤ 1 / 2 - 26 * aConst / 60 := by unfold aConst; norm_num
      exact le_trans hlog_small (Real.rpow_le_rpow_of_exponent_le hX1 hexp)
    have hlogMX_le : Real.log ((M : ℝ) * X) ≤ X ^ (1 / 2 - 25 * aConst / 60) := by
      rw [hlogMX_eq]
      have hsum : Real.log (M : ℝ) + Real.log X ≤
          2 * X ^ (1 / 2 - 26 * aConst / 60) := by linarith
      have hstep : 2 * X ^ (1 / 2 - 26 * aConst / 60) ≤
          X ^ (1 / 2 - 25 * aConst / 60) := by
        calc 2 * X ^ (1 / 2 - 26 * aConst / 60)
            = X ^ (1 / 2 - 26 * aConst / 60) * 2 := by ring
          _ ≤ X ^ (1 / 2 - 26 * aConst / 60) * X ^ (aConst / 60) := by
              exact mul_le_mul_of_nonneg_left h2small (Real.rpow_pos_of_pos hXpos _).le
          _ = X ^ ((1 / 2 - 26 * aConst / 60) + aConst / 60) := by
              rw [Real.rpow_add hXpos]
          _ = X ^ (1 / 2 - 25 * aConst / 60) := by congr 1; ring
      linarith
    have hsqrt : Real.sqrt X = X ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow X
    calc Real.sqrt X * Real.log ((M : ℝ) * X)
        ≤ X ^ (1 / 2 : ℝ) * X ^ (1 / 2 - 25 * aConst / 60) := by
          rw [hsqrt]
          exact mul_le_mul_of_nonneg_left hlogMX_le (Real.rpow_pos_of_pos hXpos _).le
      _ = X ^ (1 / 2 + (1 / 2 - 25 * aConst / 60)) := by
          rw [← Real.rpow_add hXpos]
      _ = X ^ (1 - 25 * aConst / 60) := by congr 1; ring
      _ ≤ X ^ (1 - etaIn) := by
          apply Real.rpow_le_rpow_of_exponent_le hX1
          unfold etaIn aConst; norm_num
      _ = X ^ (1 - etaIn) / ((1 : ℕ) : ℝ) := by simp
  have hlogM_le06 : Real.log (M : ℝ) ≤ X ^ (0.6 : ℝ) := by
    refine le_trans hlogM_le_T (Real.rpow_le_rpow_of_exponent_le hX1 ?_)
    unfold aConst; norm_num
  have hlog2pos : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hω_bound := G2b4.omega_le_rpow_of_log_bound (M := M) hMpos hlogM_le06
  have hω_le : (M.primeFactors.card : ℝ) ≤ X ^ (0.61 : ℝ) := by
    have hstep1 : X ^ (0.6 : ℝ) / Real.log 2 ≤ 2 * X ^ (0.6 : ℝ) := by
      rw [div_le_iff₀ hlog2pos]
      have hlog2ge : (1 : ℝ) ≤ 2 * Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hpowpos : 0 ≤ X ^ (0.6 : ℝ) := (Real.rpow_pos_of_pos hXpos _).le
      calc X ^ (0.6 : ℝ) = X ^ (0.6 : ℝ) * 1 := by ring
        _ ≤ X ^ (0.6 : ℝ) * (2 * Real.log 2) :=
            mul_le_mul_of_nonneg_left hlog2ge hpowpos
        _ = 2 * X ^ (0.6 : ℝ) * Real.log 2 := by ring
    have hstep2 : 2 * X ^ (0.6 : ℝ) ≤ X ^ (0.61 : ℝ) := by
      have hprop : X ^ (0.6 : ℝ) * X ^ (0.01 : ℝ) = X ^ (0.61 : ℝ) := by
        rw [← Real.rpow_add hXpos]; norm_num
      calc 2 * X ^ (0.6 : ℝ) = X ^ (0.6 : ℝ) * 2 := by ring
        _ ≤ X ^ (0.6 : ℝ) * X ^ (0.01 : ℝ) :=
            mul_le_mul_of_nonneg_left h2leX01 (Real.rpow_pos_of_pos hXpos _).le
        _ = X ^ (0.61 : ℝ) := hprop
    exact le_trans hω_bound (le_trans hstep1 hstep2)
  let Pdel : Finset ℕ := P'.filter (fun p => Nat.Coprime p M)
  let Fdel : Finset ℕ := F.filter (fun f => Nat.Coprime f M)
  have hPdel_size : X ^ (1 - alphaIn) ≤ (Pdel.card : ℝ) := by
    have hprimeP' : ∀ p ∈ P', p.Prime := fun p hp => (hP'_base p hp).1
    have homega : (M.primeFactors.card : ℝ) ≤
        X ^ (1 - gammaIn) - X ^ (1 - alphaIn) := by linarith
    have hsurv := G2b4.surviving_coprime_size (F := P') (M := M)
      (A := X ^ (1 - gammaIn)) (B := X ^ (1 - alphaIn)) hMpos hprimeP' hP'card homega
    simpa [Pdel] using hsurv
  have hFdel_size : X ^ 7 / 2 ≤ (Fdel.card : ℝ) := by
    have hprimeF : ∀ f ∈ F, f.Prime := fun f hf => (hP2_mem f (hFsubP2 hf)).1
    have homega : (M.primeFactors.card : ℝ) ≤ X ^ 7 - X ^ 7 / 2 := by
      linarith [hω_le, hFmargin]
    have hsurv := G2b4.surviving_coprime_size (F := F) (M := M)
      (A := X ^ 7) (B := X ^ 7 / 2) hMpos hprimeF hFcard homega
    simpa [Fdel] using hsurv
  have hPdel_props : ∀ p ∈ Pdel, p.Prime ∧ X / 2 < (p : ℝ) ∧ (p : ℝ) ≤ X ∧
      Nat.Coprime p M ∧ p % 1 = 1 - 1 := by
    intro p hp
    have hp' := (Finset.mem_filter.mp hp).1
    have hpb := hP'_base p hp'
    exact ⟨hpb.1, hpb.2.1, hpb.2.2.1, (Finset.mem_filter.mp hp).2,
      by simpa using Nat.mod_one p⟩
  have hpropRes := hprop41 X hXprop 1 M (by norm_num) hMgt1 (one_dvd M) hcond43
    Pdel hPdel_props (by simpa using hPdel_size)
  obtain ⟨S, hSsub, hSsize, hrest⟩ := hpropRes
  dsimp only at hrest
  obtain ⟨hDH, hrel, hchar, hdet, hdraw⟩ := hrest
  have hPdel_posR : 0 < (Pdel.card : ℝ) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hXpos _) hPdel_size
  have hScard_posR : 0 < (S.card : ℝ) := by linarith
  have hScard_pos : 0 < S.card := by exact_mod_cast hScard_posR
  have hSsubP1 : ∀ p ∈ S, p ∈ smoothFilter m t B 2 aConst X := by
    intro p hp
    have hpDel : p ∈ Pdel := hSsub hp
    have hpP' : p ∈ P' := (Finset.mem_filter.mp hpDel).1
    exact hP1sub (hP'subP1 hpP')
  have hFsub_bridge : ∀ f ∈ Fdel, f ∈ smoothFilter m t B KConst
      (aConst / (2 * CpConst)) (X ^ CpConst) := by
    intro f hf
    exact hP2sub (hFsubP2 (Finset.mem_filter.mp hf).1)
  have hSdvdM : ∀ p ∈ S, (p ^ 2 - 1) ∣ M := by
    intro p hp
    have hpP' : p ∈ P' := (Finset.mem_filter.mp (hSsub hp)).1
    have hmemU : p ∈ U := Finset.mem_union_right F hpP'
    have h := hdusq p hmemU
    simpa [M] using h
  have hp0Smod : ∀ p ∈ S, p0 ≡ p [MOD (p ^ 2 - 1) / 2] := by
    intro p hp
    have hpP' : p ∈ P' := (Finset.mem_filter.mp (hSsub hp)).1
    exact hpdu p (Finset.mem_union_right F hpP')
  have hScopM : ∀ p ∈ S, Nat.Coprime p M := fun p hp =>
    (Finset.mem_filter.mp (hSsub hp)).2
  have hFcopM : ∀ f ∈ Fdel, Nat.Coprime f M := fun f hf =>
    (Finset.mem_filter.mp hf).2
  have hFdvdM : ∀ f ∈ Fdel, (f ^ 2 - 1) ∣ M := by
    intro f hf
    have hfF : f ∈ F := (Finset.mem_filter.mp hf).1
    have h := hdusq f (Finset.mem_union_left P' hfF)
    simpa [M] using h
  have hp0Fmod : ∀ f ∈ Fdel, p0 ≡ f [MOD (f ^ 2 - 1) / 2] := by
    intro f hf
    have hfF : f ∈ F := (Finset.mem_filter.mp hf).1
    exact hpdu f (Finset.mem_union_left P' hfF)
  have hX_le_pow6 : X ≤ X ^ 6 := by
    have h := pow_le_pow_right₀ hX1 (by norm_num : (1 : ℕ) ≤ 6)
    simpa using h
  have hsum_le_pow7 : X + X ^ 6 ≤ X ^ 7 / 2 := by
    have hX7eq : X ^ 7 = X ^ 6 * X := by rw [pow_succ]
    have hX6nn : 0 ≤ X ^ 6 := by positivity
    rw [hX7eq]
    have hX_le : X + X ^ 6 ≤ 2 * X ^ 6 := by linarith
    have h2X6_le : 2 * X ^ 6 ≤ X ^ 6 * X / 2 := by
      calc 2 * X ^ 6 = X ^ 6 * 2 := by ring
        _ ≤ X ^ 6 * (X / 2) := by
            apply mul_le_mul_of_nonneg_left _ hX6nn
            linarith
        _ = X ^ 6 * X / 2 := by ring
    exact le_trans hX_le h2X6_le
  have hS_card_le_X : (S.card : ℝ) ≤ X := by
    have hsubP1 : S ⊆ P1 := by
      intro p hp
      have hpDel : p ∈ Pdel := hSsub hp
      have hpP' : p ∈ P' := (Finset.mem_filter.mp hpDel).1
      exact hP'subP1 hpP'
    have hleP1 : S.card ≤ P1.card := Finset.card_le_card hsubP1
    have hP1card_le := G2b4.card_le_X_of_mem_half_interval hX2
      (fun p hp => ⟨(hP1_mem p hp).2.1, (hP1_mem p hp).2.2.1⟩)
    exact le_trans (by exact_mod_cast hleP1) hP1card_le
  have hFbig_bridge : S.card + ⌊X ^ 6⌋₊ ≤ Fdel.card := by
    have hfloor : (⌊X ^ 6⌋₊ : ℝ) ≤ X ^ 6 := Nat.floor_le (by positivity)
    have hreal : (S.card + ⌊X ^ 6⌋₊ : ℝ) ≤ (Fdel.card : ℝ) := by
      push_cast
      linarith only [hS_card_le_X, hfloor, hsum_le_pow7, hFdel_size]
    exact_mod_cast hreal
  have hcover_eq : G2b4.coverGroup M S =
      Subgroup.closure ((fun p : ℕ =>
        if h : Nat.Coprime p M then ZMod.unitOfCoprime p h else 1) '' (S : Set ℕ)) := by
    unfold G2b4.coverGroup G2b4.toUnitM
    rfl
  have hDcover : ∀ g ∈ G2b4.coverGroup M S,
      ∃ T ⊆ S, ∏ p ∈ T, G2b4.toUnitM M p = g := by
    intro g hg
    have hgD : g ∈ (Subgroup.closure ((fun p : ℕ =>
        if h : Nat.Coprime p M then ZMod.unitOfCoprime p h else 1) '' (S : Set ℕ)) :
          Subgroup (ZMod M)ˣ) := by
      rwa [hcover_eq] at hg
    obtain ⟨T, hTS, hTprod⟩ := hdet ⟨g, hgD⟩
    refine ⟨T, hTS, ?_⟩
    simpa [G2b4.toUnitM] using hTprod
  have hDindex : ((G2b4.coverGroup M S).index : ℝ) ≤ X ^ (0.6 : ℝ) := by
    let H0 : Subgroup (ZMod M)ˣ :=
      (Subgroup.closure ({(-1 : (ZMod 1)ˣ)} : Set (ZMod 1)ˣ)).comap
        (ZMod.unitsMap (one_dvd M))
    let D0 : Subgroup (ZMod M)ˣ := G2b4.coverGroup M S
    have hH_eq : H0 =
        (Subgroup.closure ({(-1 : (ZMod 1)ˣ)} : Set (ZMod 1)ˣ)).comap
          (ZMod.unitsMap (one_dvd M)) := rfl
    have hDH0 : D0 ≤ H0 := by
      rw [show D0 = Subgroup.closure ((fun p : ℕ =>
        if h : Nat.Coprime p M then ZMod.unitOfCoprime p h else 1) '' (S : Set ℕ)) from hcover_eq]
      exact hDH
    have hrel0 : (D0.relIndex H0 : ℝ) ≤ X ^ deltaIn := by
      rw [show D0 = Subgroup.closure ((fun p : ℕ =>
        if h : Nat.Coprime p M then ZMod.unitOfCoprime p h else 1) '' (S : Set ℕ)) from hcover_eq]
      exact hrel
    have hdelta_nonneg : 0 ≤ deltaIn := by unfold deltaIn; norm_num
    have hdelta_le : deltaIn + (0.52 : ℝ) ≤ (0.6 : ℝ) := by unfold deltaIn; norm_num
    have hA1 : ((1 : ℕ) : ℝ) ≤ X ^ (0.52 : ℝ) := by
      rw [Nat.cast_one]
      exact Real.one_le_rpow hX1 (by norm_num)
    have h := index_le_of_prop41 (A := 1) (M := M) (by norm_num) (one_dvd M)
      hX1 hdelta_nonneg hdelta_le D0 H0 hH_eq hDH0 hrel0 hA1
    simpa [D0] using h
  exact WilliamsVariants.p211w_case_one C X hX2 hXleZ hZhalf_gt_X hC_ge_Cp
    m t B hm hodd ht p0 M rfl hp0prime (by omega) hp0m hp0gtZ hp0log_bridge
    S Fdel hSsubP1 hFsub_bridge hSdvdM hp0Smod hScopM hFcopM hFdvdM hp0Fmod
    hFbig_bridge hDcover hDindex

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
    ∀ (hCp_pos : 0 < CpConst),
    ∀ (hC_ge_Cp : CpConst ≤ C),
    ∀ (hC_coef_I : 3 * C_pp ≤ C - 1),
    ∀ (X0_prop : ℝ),
    ∀ (hprop41 : ∀ (X : ℝ), X0_prop ≤ X → ∀ (A M : ℕ), 0 < A → 1 < M → ∀ (hAM : A ∣ M), √X * Real.log ((↑M : ℝ) * X) ≤ X ^ (1 - etaIn) / (↑A : ℝ) → ∀ (P : Finset ℕ), (∀ p ∈ P, Nat.Prime p ∧ X / 2 < (↑p : ℝ) ∧ (↑p : ℝ) ≤ X ∧ p.Coprime M ∧ p % A = A - 1) → X ^ (1 - alphaIn) / (↑A : ℝ) ≤ (↑P.card : ℝ) → ∃ S ⊆ P, (↑P.card : ℝ) / 2 ≤ (↑S.card : ℝ) ∧ have toUnit := fun p => if h : p.Coprime M then ZMod.unitOfCoprime p h else 1; have H := Subgroup.comap (ZMod.unitsMap hAM) (Subgroup.closure {-1}); let D := Subgroup.closure (toUnit '' (↑S : Set ℕ)); D ≤ H ∧ (↑(D.relIndex H) : ℝ) ≤ X ^ deltaIn ∧ (∀ (ψ : ↥D →* ℂˣ), ψ ≠ 1 → (↑S.card : ℝ) * X ^ (-deltaIn) ≤ ∑ p : ↥S, |(↑((ψ : ↥D → ℂˣ) ⟨toUnit (↑p : ℕ), Subgroup.subset_closure (Exists.intro (↑p : ℕ) ⟨p.property, rfl⟩)⟩) : ℂ).arg| / (2 * Real.pi)) ∧ (∀ (g : ↥D), ∃ T ⊆ S, ∏ p ∈ T, toUnit p = (↑g : (ZMod M)ˣ)) ∧ ∀ (s : ℕ), X ^ betaIn * Real.log (2 * (↑M : ℝ)) ≤ (↑s : ℝ) → have Covers := fun (f : Fin s → ↥S) => ∀ (g : ↥D), ∃ (T : Finset (Fin s)), ∏ i ∈ T, toUnit (↑(f i) : ℕ) = (↑g : (ZMod M)ˣ); (1 - gammaCov) * (↑S.card : ℝ) ^ s ≤ (↑(Finset.filter Covers Finset.univ).card : ℝ)),
    ∀ (K5 X5 : ℝ),
    ∀ (K5' : ℝ),
    ∀ (hdef_K5' : K5' = (max K5 0 : ℝ)),
    ∀ (hK5'_nonneg : 0 ≤ K5'),
    ∀ (m t : ℕ),
    ∀ (hm : 1 < m),
    ∀ (hodd : Odd m),
    ∀ (ht : (t ^ 2 + 1) % m = 0),
    ∀ (B g' : ℕ),
    ∀ (hconstVal : ℝ),
    ∀ (hdef_hconstVal : hconstVal = (CpConst + 300 * C_pp + 64 * K5' + Real.log (2 * (↑m : ℝ)) + 1000 : ℝ)),
    ∀ (hX2 : 2 ≤ X),
    ∀ (hXprop : X0_prop ≤ X),
    ∀ (P1 P2 F : Finset ℕ),
    ∀ (hP1sub : P1 ⊆ smoothFilter m t B 2 aConst X),
    ∀ (hP2sub : P2 ⊆ smoothFilter m t B KConst (aConst / (2 * CpConst)) (X ^ CpConst)),
    ∀ (hFsubP2 : F ⊆ P2),
    ∀ (hFcard : X ^ 7 ≤ (↑F.card : ℝ)),
    ∀ (hX16 : 16 ≤ X),
    ∀ (hlog_small : Real.log X ≤ X ^ (aConst / 60)),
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
    ∀ (hXleZ : X ≤ X ^ CpConst),
    ∀ (hZhalf_gt_X : X < X ^ CpConst / 2),
    ∀ (hP1_mem : ∀ p ∈ P1, Nat.Prime p ∧ X / 2 < (↑p : ℝ) ∧ (↑p : ℝ) ≤ X ∧ p % 48 = 35 ∧ p % m = t % m ∧ (∀ ℓ ∈ (p - 1).primeFactors, (↑ℓ : ℝ) ≤ X ^ aConst) ∧ 2 ≤ (Finset.filter (fun (ℓ : ℕ) => X ^ aConst < (↑ℓ : ℝ) ∧ (↑ℓ : ℝ) ≤ X ^ bConst) ((p + 1).primeFactors)).card),
    ∀ (hP2_mem : ∀ p ∈ P2, Nat.Prime p ∧ X ^ CpConst / 2 < (↑p : ℝ) ∧ (↑p : ℝ) ≤ X ^ CpConst ∧ p % 48 = 35 ∧ p % m = t % m ∧ (∀ ℓ ∈ (p - 1).primeFactors, (↑ℓ : ℝ) ≤ X ^ (aConst / 2)) ∧ KConst ≤ (Finset.filter (fun (ℓ : ℕ) => X ^ (aConst / 2) < (↑ℓ : ℝ) ∧ (↑ℓ : ℝ) ≤ (X ^ CpConst) ^ ((10 : ℝ) ^ (-4 : ℤ))) ((p + 1).primeFactors)).card),
    ∀ (P' : Finset ℕ),
    ∀ (hP'subP1 : P' ⊆ P1),
    ∀ (hP'card : X ^ (1 - gammaIn) ≤ (↑P'.card : ℝ)),
    ∀ (hP'_base : ∀ p ∈ P', Nat.Prime p ∧ X / 2 < (↑p : ℝ) ∧ (↑p : ℝ) ≤ X ∧ p % 48 = 35 ∧ p % m = t % m ∧ ∀ ℓ ∈ (p - 1).primeFactors, (↑ℓ : ℝ) ≤ X ^ aConst),
    ∀ (q1 : ℕ → ℕ),
    ∀ (hdef_q1 : q1 = (fun x => 1 : ℕ → ℕ)),
    ∀ (U : Finset ℕ),
    ∀ (hdef_U : U = (F ∪ P' : Finset ℕ)),
    ∀ (p0 : ℕ),
    ∀ (hp0prime : Nat.Prime p0),
    ∀ (hp0gtZ : X ^ CpConst < (↑p0 : ℝ)),
    ∀ (hp048 : p0 % 48 = 47),
    ∀ (hp0m : p0 % m = t % m),
    ∀ (L : ℕ),
    ∀ (hdef_L : L = (U.lcm fun (u : ℕ) => (u ^ 2 - 1) / q1 u : ℕ)),
    ∀ (hpdu : ∀ u ∈ U, p0 ≡ u [MOD (u ^ 2 - 1) / 2]),
    ∀ (hdusq : ∀ u ∈ U, u ^ 2 - 1 ∣ p0 ^ 2 - 1),
    ∀ (hp0logL : Real.log (↑p0 : ℝ) ≤ C_pp * Real.log ((↑(2 * m * L) : ℝ) * X ^ CpConst)),
    ∀ (M : ℕ),
    ∀ (hdef_M : M = (p0 ^ 2 - 1 : ℕ)),
    ∀ (hMpos : 0 < M),
    ∀ (hMgt1 : 1 < M),
    ∀ (hlogL_le : Real.log (↑L : ℝ) ≤ X ^ (1 / 2 - 28 * aConst / 60)),
    ∀ (h2leX01 : 2 ≤ X ^ (0.01 : ℝ)),
    ∀ (h3_small : 3 ≤ X ^ (aConst / 60)),
    ∀ (hlog2m_le : Real.log (2 * (↑m : ℝ)) ≤ X ^ (1 / 2 - 28 * aConst / 60)),
    ∀ (hlogZ_le : Real.log (X ^ CpConst) ≤ X ^ (1 / 2 - 28 * aConst / 60)),
    ∀ (hlogarg_eq : Real.log ((↑(2 * m * L) : ℝ) * X ^ CpConst) = Real.log (2 * (↑m : ℝ)) + Real.log (↑L : ℝ) + Real.log (X ^ CpConst)),
    G := by
  intro X C_pp C hdef_C G hG hCpp_pos hCp_pos hC_ge_Cp hC_coef_I X0_prop hprop41 K5 X5 K5' hdef_K5' hK5'_nonneg m t hm hodd ht B g' hconstVal hdef_hconstVal hX2 hXprop P1 P2 F hP1sub hP2sub hFsubP2 hFcard hX16 hlog_small h2small hconst_le hV_gt3 hmarginI hmarginDiff hmarginII hFmargin hX1 hXpos hlog_nonneg hlog_ge1 hXleZ hZhalf_gt_X hP1_mem hP2_mem P' hP'subP1 hP'card hP'_base q1 hdef_q1 U hdef_U p0 hp0prime hp0gtZ hp048 hp0m L hdef_L hpdu hdusq hp0logL M hdef_M hMpos hMgt1 hlogL_le h2leX01 h3_small hlog2m_le hlogZ_le hlogarg_eq
  subst hdef_C
  subst hdef_K5'
  subst hdef_hconstVal
  subst hdef_q1
  subst hdef_U
  subst hdef_L
  subst hdef_M
  exact core_p211w_top_i2 X C_pp G hG hCpp_pos hCp_pos hC_ge_Cp hC_coef_I X0_prop hprop41 K5 X5 hK5'_nonneg m t hm hodd ht B g' hX2 hXprop P1 P2 F hP1sub hP2sub hFsubP2 hFcard hX16 hlog_small h2small hconst_le hV_gt3 hmarginI hmarginDiff hmarginII hFmargin hX1 hXpos hlog_nonneg hlog_ge1 hXleZ hZhalf_gt_X hP1_mem hP2_mem P' hP'subP1 hP'card hP'_base p0 hp0prime hp0gtZ hp048 hp0m hpdu hdusq hp0logL hMpos hMgt1 hlogL_le h2leX01 h3_small hlog2m_le hlogZ_le hlogarg_eq
