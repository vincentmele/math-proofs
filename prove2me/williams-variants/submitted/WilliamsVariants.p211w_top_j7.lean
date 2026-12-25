-- Clean-room: written from the paper's mathematics only; the author's Lean (autoresearch@c4f129171efb) was not read.
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ShuniaAssembly
import Definitions.Def_ShuniaWilliams_G2b5_P20_TopSplit_1
import Theorems.Thm_WilliamsVariants_p211w_top_j8

open ShuniaWilliams ShuniaWilliams.G2b5 ShuniaWilliams.G2b2 ShuniaWilliams.G2b4 in
open Classical in
set_option maxHeartbeats 4000000 in
theorem core_p211w_top_j7 :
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
    ∀ (K5 X5 : ℝ),
    ∀ (hK5bound : ∀ (X : ℝ), X5 ≤ X → ∀ (Q : ℝ), X ^ (0.49 : ℝ) ≤ Q → Q ≤ X → ∀ (s R : ℕ), R = ⌈X ^ 2⌉₊ → ∀ (α : Type) (setup : RowSetup X CpConst s R α) (j : Fin s) (h : Fin (↑j : ℕ) → α), (↑(Finset.filter (fun (q : ℕ) => Nat.Prime q ∧ Q < (↑q : ℝ) ∧ ¬((∀ (ξ : MulChar (ZMod q) ℂ), ξ ≠ 1 → X < ∑ i, ‖1 - (ξ : ZMod q → ℂ) ((↑(rowRatio setup.M setup.qfun setup.blocks j h i).num : ZMod q) * (↑(rowRatio setup.M setup.qfun setup.blocks j h i).den : ZMod q)⁻¹)‖ ^ 2) ∧ ∀ (E : Finset (Fin R)), (↑E.card : ℝ) ≤ X ^ (0.6 : ℝ) → ∀ (a : ZMod q), a ≠ 0 → ∃ S ⊆ Finset.univ \ E, ∏ i ∈ S, (↑(rowRatio setup.M setup.qfun setup.blocks j h i).num : ZMod q) * (↑(rowRatio setup.M setup.qfun setup.blocks j h i).den : ZMod q)⁻¹ = a)) (Finset.Ioc ⌊Q⌋₊ ⌊2 * Q⌋₊)).card : ℝ) ≤ K5 * Q * X ^ (-(0.04 : ℝ))),
    let K5' : ℝ := max K5 0;
    ∀ (hK5'_nonneg : 0 ≤ K5'),
    ∀ (hK5_le_K5' : K5 ≤ K5'),
    ∀ (m t : ℕ),
    ∀ (hm : 1 < m),
    ∀ (hodd : Odd m),
    ∀ (ht : (t ^ 2 + 1) % m = 0),
    ∀ (B g' : ℕ),
    let hconstVal : ℝ := CpConst + 300 * C_pp + 64 * K5' + Real.log (2 * (↑m : ℝ)) + 1000;
    ∀ (hX2 : 2 ≤ X),
    ∀ (hX5 : X5 ≤ X),
    ∀ (P1 P2 F : Finset ℕ),
    ∀ (hFsubP2 : F ⊆ P2),
    ∀ (hX16 : 16 ≤ X),
    ∀ (hlog_small : Real.log X ≤ X ^ (aConst / 60)),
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
    ∀ (hP2_mem : ∀ p ∈ P2, Nat.Prime p ∧ X ^ CpConst / 2 < (↑p : ℝ) ∧ (↑p : ℝ) ≤ X ^ CpConst ∧ p % 48 = 35 ∧ p % m = t % m ∧ (∀ ℓ ∈ (p - 1).primeFactors, (↑ℓ : ℝ) ≤ X ^ (aConst / 2)) ∧ KConst ≤ (Finset.filter (fun (ℓ : ℕ) => X ^ (aConst / 2) < (↑ℓ : ℝ) ∧ (↑ℓ : ℝ) ≤ (X ^ CpConst) ^ ((10 : ℝ) ^ (-4 : ℤ))) ((p + 1).primeFactors)).card),
    ∀ (P' : Finset ℕ),
    ∀ (A : ℕ),
    ∀ (hApos : 0 < A),
    ∀ (Q Y : ℝ),
    ∀ (qfun r1 r2 : ℕ → ℕ),
    ∀ (hP'props : ∀ p ∈ P', Nat.Prime (qfun p) ∧ qfun p ∣ p + 1 ∧ X ^ ((1 - aConst) / 2) < (↑(qfun p) : ℝ) ∧ ¬qfun p ^ 2 ∣ p + 1 ∧ (∀ (ℓ : ℕ), Nat.Prime ℓ → ℓ ∣ p + 1 → ℓ ≤ qfun p) ∧ Nat.Prime (r1 p) ∧ Nat.Prime (r2 p) ∧ r1 p ≠ r2 p ∧ X ^ aConst < (↑(r1 p) : ℝ) ∧ (↑(r1 p) : ℝ) ≤ X ^ bConst ∧ X ^ aConst < (↑(r2 p) : ℝ) ∧ (↑(r2 p) : ℝ) ≤ X ^ bConst ∧ Y / 2 < (↑(r1 p) : ℝ) ∧ (↑(r1 p) : ℝ) ≤ Y ∧ (↑(r2 p) : ℝ) ≤ Y ∧ p + 1 = A * qfun p * r1 p * r2 p),
    ∀ (hX049_le_Q : X ^ (0.49 : ℝ) ≤ Q),
    ∀ (h2Q_lt : 2 * Q < X / 2),
    ∀ (hqrange : ∀ p ∈ P', Q < (↑(qfun p) : ℝ) ∧ (↑(qfun p) : ℝ) ≤ 2 * Q),
    ∀ (hfiber : ∀ (q : ℕ), (↑(Finset.filter (fun (p : ℕ) => qfun p = q) (P')).card : ℝ) ≤ 2 * X / ((↑A : ℝ) * Q)),
    let qfunAll : ℕ → ℕ := fun x => if x ∈ P' then qfun x else 1;
    ∀ (hqAll_mem : ∀ p ∈ P', qfunAll p = qfun p),
    ∀ (hqAll_not : ∀ x ∉ P', qfunAll x = 1),
    ∀ (hqAll_pos : ∀ (x : ℕ), 0 < qfunAll x),
    let N : ℕ := ⌊X⌋₊ + 1;
    ∀ (hNpos : 0 < N),
    ∀ (hqAll_le_N : ∀ (x : ℕ), qfunAll x ≤ N),
    let U : Finset ℕ := F ∪ P';
    ∀ (p0 : ℕ),
    ∀ (hp0prime : Nat.Prime p0),
    ∀ (hp0gtZ : X ^ CpConst < (↑p0 : ℝ)),
    ∀ (hp048 : p0 % 48 = 47),
    ∀ (hp0m : p0 % m = t % m),
    let M : ℕ := p0 ^ 2 - 1;
    ∀ (hMpos : 0 < M),
    ∀ (hMgt1 : 1 < M),
    let dU : ℕ → ℕ := fun u => (u ^ 2 - 1) / qfunAll u;
    ∀ (hpdu : ∀ u ∈ U, p0 ≡ u [MOD dU u / 2]),
    let Lf : ℕ := F.lcm fun (f : ℕ) => f ^ 2 - 1;
    let Lp : ℕ := P'.lcm fun (p : ℕ) => (p ^ 2 - 1) / qfun p;
    ∀ (hconst_ge1000 : 1000 ≤ X ^ (aConst / 60)),
    ∀ (h2_small3 : 2 ≤ X ^ (aConst / 60)),
    ∀ (hQpos : 0 < Q),
    ∀ (hA_le_X052 : (↑A : ℝ) ≤ X ^ (0.52 : ℝ)),
    ∀ (hconst_le_0001 : hconstVal ≤ X ^ (0.0001 : ℝ)),
    ∀ (hPlog_bound_X : Real.log (↑Lp : ℝ) ≤ X ^ (0.001 : ℝ)),
    ∀ (hlogLf_le_X : Real.log (↑Lf : ℝ) ≤ X ^ (0.001 : ℝ)),
    ∀ (hlog2m_nonneg : 0 ≤ Real.log (2 * (↑m : ℝ))),
    ∀ (hp0log_bridge : Real.log (↑p0 : ℝ) ≤ (C - CpConst - 1) * X ^ 3 * Real.log X),
    ∀ (hlogM_le_0004 : Real.log (↑M : ℝ) ≤ X ^ (0.004 : ℝ)),
    ∀ (hconst_big : 8 * (32 * C_pp + 1) ≤ X ^ (aConst / 60)),
    ∀ (hAposR : 0 < (↑A : ℝ)),
    ∀ (h2_le_X01 : 2 ≤ X ^ (0.01 : ℝ)),
    let Kq : ℝ := 2 * X / ((↑A : ℝ) * Q);
    let Bprime : ℝ := K5' * Q * X ^ (-(0.04 : ℝ));
    let Pdel : Finset ℕ := (Finset.filter (fun (p : ℕ) => p.Coprime M ∧ (qfun p).Coprime M) (P'));
    let Fdel : Finset ℕ := (Finset.filter (fun (f : ℕ) => f.Coprime M) (F));
    ∀ (hKq_nonneg : 0 ≤ Kq),
    ∀ (hQleX : Q ≤ X),
    ∀ (hFdel_size : X ^ 7 / 2 ≤ (↑Fdel.card : ℝ)),
    ∀ (hA_dvd_M : A ∣ M),
    ∀ (S : Finset ℕ),
    ∀ (hSsub : S ⊆ Pdel),
    ∀ (hDH : Subgroup.closure ((fun p => if h : p.Coprime M then ZMod.unitOfCoprime p h else 1) '' (↑S : Set ℕ)) ≤ Subgroup.comap (ZMod.unitsMap hA_dvd_M) (Subgroup.closure {-1})),
    ∀ (hrel : (↑((Subgroup.closure ((fun p => if h : p.Coprime M then ZMod.unitOfCoprime p h else 1) '' (↑S : Set ℕ))).relIndex (Subgroup.comap (ZMod.unitsMap hA_dvd_M) (Subgroup.closure {-1}))) : ℝ) ≤ X ^ deltaIn),
    ∀ (hdraw : ∀ (s : ℕ), X ^ betaIn * Real.log (2 * (↑M : ℝ)) ≤ (↑s : ℝ) → (1 - gammaCov) * (↑S.card : ℝ) ^ s ≤ (↑(Finset.filter (fun (f : Fin s → ↥S) => ∀ (g : ↥(Subgroup.closure ((fun p => if h : p.Coprime M then ZMod.unitOfCoprime p h else 1) '' (↑S : Set ℕ)))), ∃ T, (∏ i ∈ T, if h : (↑(f i) : ℕ).Coprime M then ZMod.unitOfCoprime (↑(f i) : ℕ) h else 1) = (↑g : (ZMod M)ˣ)) Finset.univ).card : ℝ)),
    ∀ (hScard_lower : X ^ (1 - alphaIn) / (2 * (↑A : ℝ)) ≤ (↑S.card : ℝ)),
    ∀ (hScard_posR : 0 < (↑S.card : ℝ)),
    ∀ (hSsubP1 : ∀ p ∈ S, p ∈ smoothFilter m t B 2 aConst X),
    ∀ (hFsub_bridge : ∀ f ∈ Fdel, f ∈ smoothFilter m t B KConst (aConst / (2 * CpConst)) (X ^ CpConst)),
    ∀ (hSdel : ∀ p ∈ S, p.Coprime M ∧ (qfunAll p).Coprime M),
    ∀ (hFcopM : ∀ f ∈ Fdel, f.Coprime M),
    ∀ (hFdvdM : ∀ f ∈ Fdel, f ^ 2 - 1 ∣ M),
    ∀ (hp0Fmod : ∀ f ∈ Fdel, p0 ≡ f [MOD (f ^ 2 - 1) / 2]),
    ∀ (hp0PdvdM : ∀ p ∈ S, dU p ∣ M),
    let s : ℕ := sCaseII X;
    let R : ℕ := RCaseII X;
    let Lb : ℕ := LCaseII X;
    ∀ (hs_low' : X ^ (0.01 : ℝ) ≤ (↑s : ℝ)),
    ∀ (hs_high' : (↑s : ℝ) ≤ 2 * X ^ (0.01 : ℝ)),
    ∀ (hl_low' : X ^ (0.02 : ℝ) ≤ (↑Lb : ℝ)),
    ∀ (hsRL_le_X3 : (↑(s * R * Lb) : ℝ) ≤ X ^ 3),
    ∀ (Bfun : Fin s × Fin R → Finset ℕ),
    ∀ (hBsub : ∀ (j : Fin s) (i : Fin R), Bfun (j, i) ⊆ Fdel),
    ∀ (hBcard : ∀ (j : Fin s) (i : Fin R), (Bfun (j, i)).card = Lb),
    ∀ (hBdisj : ∀ (j : Fin s) (i : Fin R) (j' : Fin s) (i' : Fin R), (j, i) ≠ (j', i') → Disjoint (Bfun (j, i)) (Bfun (j', i'))),
    ∀ (hR_eq : R = ⌈X ^ 2⌉₊),
    ∀ (hlogN_le : Real.log (↑N : ℝ) ≤ 2 * Real.log X),
    G := by
  intro X C_pp C G hG hCpp_pos hCp_pos hC_ge_Cp K5 X5 hK5bound K5' hK5'_nonneg hK5_le_K5' m t hm hodd ht B g' hconstVal hX2 hX5 P1 P2 F hFsubP2 hX16 hlog_small hconst_le hV_gt3 hmarginI hmarginDiff hmarginII hFmargin hX1 hXpos hlog_nonneg hlog_ge1 hXleZ hZhalf_gt_X hP2_mem P' A hApos Q Y qfun r1 r2 hP'props hX049_le_Q h2Q_lt hqrange hfiber qfunAll hqAll_mem hqAll_not hqAll_pos N hNpos hqAll_le_N U p0 hp0prime hp0gtZ hp048 hp0m M hMpos hMgt1 dU hpdu Lf Lp hconst_ge1000 h2_small3 hQpos hA_le_X052 hconst_le_0001 hPlog_bound_X hlogLf_le_X hlog2m_nonneg hp0log_bridge hlogM_le_0004 hconst_big hAposR h2_le_X01 Kq Bprime Pdel Fdel hKq_nonneg hQleX hFdel_size hA_dvd_M S hSsub hDH hrel hdraw hScard_lower hScard_posR hSsubP1 hFsub_bridge hSdel hFcopM hFdvdM hp0Fmod hp0PdvdM s R Lb hs_low' hs_high' hl_low' hsRL_le_X3 Bfun hBsub hBcard hBdisj hR_eq hlogN_le
  subst hG
  have h4log_le_quarter : 4 * X ^ (0.01 : ℝ) * Real.log X ≤
      (1 / 4) * X ^ (0.02 : ℝ) := by
    have hstep1 : 4 * X ^ (0.01 : ℝ) * Real.log X ≤
        4 * X ^ (0.01 : ℝ) * X ^ (aConst / 60) :=
      mul_le_mul_of_nonneg_left hlog_small (by positivity)
    have hstep2 : 4 * X ^ (0.01 : ℝ) * X ^ (aConst / 60) =
        4 * X ^ (0.01 + aConst / 60 : ℝ) := by
      rw [show 4 * X ^ (0.01 : ℝ) * X ^ (aConst / 60) =
        4 * (X ^ (0.01 : ℝ) * X ^ (aConst / 60)) by ring]
      rw [Real.rpow_add hXpos]
    have h16le : (16 : ℝ) ≤ X ^ (0.01 - aConst / 60 : ℝ) := by
      have h16 := le_trans (by norm_num : (16 : ℝ) ≤ 1000) hconst_ge1000
      have hexp : aConst / 60 ≤ 0.01 - aConst / 60 := by unfold aConst; norm_num
      exact le_trans h16 (Real.rpow_le_rpow_of_exponent_le hX1 hexp)
    have hle_exp : 16 * X ^ (0.01 + aConst / 60 : ℝ) ≤ X ^ (0.02 : ℝ) := by
      have hpow : X ^ (0.01 + aConst / 60 : ℝ) * X ^ (0.01 - aConst / 60 : ℝ) =
          X ^ (0.02 : ℝ) := by
        rw [← Real.rpow_add hXpos]
        congr 1
        unfold aConst; ring
      calc 16 * X ^ (0.01 + aConst / 60 : ℝ)
          = X ^ (0.01 + aConst / 60 : ℝ) * 16 := by ring
        _ ≤ X ^ (0.01 + aConst / 60 : ℝ) * X ^ (0.01 - aConst / 60 : ℝ) :=
            mul_le_mul_of_nonneg_left h16le (Real.rpow_pos_of_pos hXpos _).le
        _ = X ^ (0.02 : ℝ) := hpow
    have hstep3 : 4 * X ^ (0.01 + aConst / 60 : ℝ) ≤ (1 / 4) * X ^ (0.02 : ℝ) := by
      calc 4 * X ^ (0.01 + aConst / 60 : ℝ)
          = (1 / 4) * (16 * X ^ (0.01 + aConst / 60 : ℝ)) := by ring
        _ ≤ (1 / 4) * X ^ (0.02 : ℝ) :=
            mul_le_mul_of_nonneg_left hle_exp (by norm_num)
    calc 4 * X ^ (0.01 : ℝ) * Real.log X
        ≤ 4 * X ^ (0.01 : ℝ) * X ^ (aConst / 60) := hstep1
      _ = 4 * X ^ (0.01 + aConst / 60 : ℝ) := hstep2
      _ ≤ (1 / 4) * X ^ (0.02 : ℝ) := hstep3
  have hlogM_le_quarter : Real.log (M : ℝ) ≤ (1 / 4) * X ^ (0.02 : ℝ) := by
    have h4le : (4 : ℝ) ≤ X ^ (0.016 : ℝ) := by
      have h4 := le_trans (by norm_num : (4 : ℝ) ≤ 1000) hconst_ge1000
      have hexp : aConst / 60 ≤ (0.016 : ℝ) := by unfold aConst; norm_num
      exact le_trans h4 (Real.rpow_le_rpow_of_exponent_le hX1 hexp)
    have hle1 : X ^ (0.004 : ℝ) ≤ (1 / 4) * X ^ (0.02 : ℝ) := by
      have hmul : 4 * X ^ (0.004 : ℝ) ≤ X ^ (0.004 : ℝ) * X ^ (0.016 : ℝ) := by
        calc 4 * X ^ (0.004 : ℝ) = X ^ (0.004 : ℝ) * 4 := by ring
          _ ≤ X ^ (0.004 : ℝ) * X ^ (0.016 : ℝ) :=
              mul_le_mul_of_nonneg_left h4le (Real.rpow_pos_of_pos hXpos _).le
      have hpow : X ^ (0.004 : ℝ) * X ^ (0.016 : ℝ) = X ^ (0.02 : ℝ) := by
        rw [← Real.rpow_add hXpos]; norm_num
      have h4hi : 4 * X ^ (0.004 : ℝ) ≤ X ^ (0.02 : ℝ) := le_trans hmul (le_of_eq hpow)
      calc X ^ (0.004 : ℝ) = (1 / 4) * (4 * X ^ (0.004 : ℝ)) := by ring
        _ ≤ (1 / 4) * X ^ (0.02 : ℝ) := mul_le_mul_of_nonneg_left h4hi (by norm_num)
    exact le_trans hlogM_le_0004 hle1
  have hhistory : ∀ (j : Fin s) (h : Fin j.val → ℕ),
      Real.log (M : ℝ) + (j.val : ℝ) * Real.log (N : ℝ) <
        (Lb : ℝ) * Real.log 2 := by
    intro j h
    have hj_le_s : (j.val : ℝ) ≤ (s : ℝ) := by
      have := Nat.le_of_lt j.isLt
      exact_mod_cast this
    have hlogN_nn : 0 ≤ Real.log (N : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
    have hscast_nn : (0 : ℝ) ≤ (s : ℝ) := by positivity
    have hjlog : (j.val : ℝ) * Real.log (N : ℝ) ≤ (s : ℝ) * (2 * Real.log X) :=
      mul_le_mul hj_le_s hlogN_le hlogN_nn hscast_nn
    have hslog_le : (s : ℝ) * (2 * Real.log X) ≤ 4 * X ^ (0.01 : ℝ) * Real.log X := by
      have h2 : (s : ℝ) * 2 ≤ (2 * X ^ (0.01 : ℝ)) * 2 :=
        mul_le_mul_of_nonneg_right hs_high' (by norm_num)
      have hmul := mul_le_mul_of_nonneg_right h2 hlog_nonneg
      have hL : (s : ℝ) * (2 * Real.log X) = (s : ℝ) * 2 * Real.log X := by ring
      have hR : (2 * X ^ (0.01 : ℝ)) * 2 * Real.log X =
          4 * X ^ (0.01 : ℝ) * Real.log X := by ring
      linarith
    have hjlog_le : (j.val : ℝ) * Real.log (N : ℝ) ≤ (1 / 4) * X ^ (0.02 : ℝ) :=
      le_trans hjlog (le_trans hslog_le h4log_le_quarter)
    have hsum_bound : Real.log (M : ℝ) + (j.val : ℝ) * Real.log (N : ℝ) ≤
        (1 / 2) * X ^ (0.02 : ℝ) := by
      linarith [hlogM_le_quarter, hjlog_le]
    have hRHS_gt : (1 / 2) * X ^ (0.02 : ℝ) < (Lb : ℝ) * Real.log 2 := by
      have hlog2gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hLbpos : 0 < (Lb : ℝ) :=
        lt_of_lt_of_le (Real.rpow_pos_of_pos hXpos _) hl_low'
      have hXpospow : 0 < X ^ (0.02 : ℝ) := Real.rpow_pos_of_pos hXpos _
      calc (1 / 2) * X ^ (0.02 : ℝ) = (1 / 2) * X ^ (0.02 : ℝ) := rfl
        _ ≤ (1 / 2) * (Lb : ℝ) :=
            mul_le_mul_of_nonneg_left hl_low' (by norm_num)
        _ < Real.log 2 * (Lb : ℝ) :=
            mul_lt_mul_of_pos_right hlog2gt hLbpos
        _ = (Lb : ℝ) * Real.log 2 := by ring
    linarith [hsum_bound, hRHS_gt]
  have hsetup_Prime : ∀ (j : Fin s) (i : Fin R) (r : ℕ), r ∈ Bfun (j, i) → r.Prime := by
    intro j i r hr
    exact (hP2_mem r (hFsubP2 (Finset.mem_filter.mp (hBsub j i hr)).1)).1
  have hsetup_Range : ∀ (j : Fin s) (i : Fin R) (r : ℕ), r ∈ Bfun (j, i) →
      X ^ CpConst / 2 < (r : ℝ) ∧ (r : ℝ) ≤ X ^ CpConst := by
    intro j i r hr
    have hmem := hP2_mem r (hFsubP2 (Finset.mem_filter.mp (hBsub j i hr)).1)
    exact ⟨hmem.2.1, hmem.2.2.1⟩
  have hsetup_Card : ∀ (j : Fin s) (i : Fin R), ((Bfun (j, i)).card : ℝ) ≤ (⌈X ^ (0.02 : ℝ)⌉₊ : ℝ) := by
    intro j i
    have hc : (Bfun (j, i)).card = Lb := hBcard j i
    have hcR : ((Bfun (j, i)).card : ℝ) = (Lb : ℝ) := by exact_mod_cast hc
    rw [hcR]
    dsimp [Lb, LCaseII]
    rfl
  have hsetup_Coll : ∀ (j : Fin s) (h : Fin j.val → ℕ) (i : Fin R),
      G2b4.histMod M qfunAll h < 2 ^ (Bfun (j, i)).card := by
    intro j h i
    have hlog := hhistory j h
    have hcard : (Bfun (j, i)).card = Lb := hBcard j i
    rw [hcard]
    exact G2b4.histMod_lt_two_pow_of_bound (M := M) (N := N) hMpos hNpos
      qfunAll hqAll_pos hqAll_le_N h hlog
  have hsetup_Coprime : ∀ (j : Fin s) (h : Fin j.val → ℕ) (i : Fin R) (r : ℕ), r ∈ Bfun (j, i) →
      Nat.Coprime r (G2b4.histMod M qfunAll h) := by
    intro j h i r hr
    have hrFdel := hBsub j i hr
    have hrF : r ∈ F := (Finset.mem_filter.mp hrFdel).1
    have hrM : Nat.Coprime r M := (Finset.mem_filter.mp hrFdel).2
    have hrprime : r.Prime := (hP2_mem r (hFsubP2 hrF)).1
    have hrgtX : X < (r : ℝ) := by
      have hlow := (hP2_mem r (hFsubP2 hrF)).2.1
      linarith [hZhalf_gt_X, hlow]
    have hq_lt : ∀ x, qfunAll x < r := by
      intro x
      have hxq : qfunAll x = 1 ∨ (qfunAll x : ℝ) < X / 2 := by
        by_cases hx : x ∈ P'
        · right
          rw [hqAll_mem x hx]
          have := (hqrange x hx).2
          linarith [h2Q_lt]
        · left; exact hqAll_not x hx
      rcases hxq with h1 | h2
      · rw [h1]
        have hgt1 : (1 : ℝ) < (r : ℝ) := by linarith
        exact_mod_cast hgt1
      · have hltR : (qfunAll x : ℝ) < (r : ℝ) := by linarith
        exact_mod_cast hltR
    have hq_cop : ∀ x, Nat.Coprime r (qfunAll x) := by
      intro x
      rw [Nat.Prime.coprime_iff_not_dvd hrprime]
      intro hdiv
      have hle : r ≤ qfunAll x := Nat.le_of_dvd (hqAll_pos x) hdiv
      have := hq_lt x
      omega
    have hprod_cop : Nat.Coprime r (∏ k : Fin j.val, qfunAll (h k)) := by
      apply Nat.Coprime.prod_right
      intro k hk
      exact hq_cop (h k)
    have hhist_cop : Nat.Coprime r (G2b4.histMod M qfunAll h) := by
      unfold G2b4.histMod
      exact Nat.Coprime.mul_right hrM hprod_cop
    exact hhist_cop
  have hsetup_Disj : ∀ (j : Fin s) (i : Fin R) (j' : Fin s) (i' : Fin R), (j, i) ≠ (j', i') →
      Disjoint (Bfun (j, i)) (Bfun (j', i')) := by
    intro j i j' i' hne
    exact hBdisj j i j' i' hne
  let setup : RowSetup X CpConst s R ℕ :=
    { blocks := Bfun, M := M, qfun := qfunAll, hMpos := hMpos, hqpos := hqAll_pos,
      hblockPrime := hsetup_Prime, hblockRange := hsetup_Range, hblockCard := hsetup_Card,
      hblockColl := hsetup_Coll, hblockCoprime := hsetup_Coprime, hblockDisj := hsetup_Disj }
  have hSpos : 0 < S.card := by exact_mod_cast hScard_posR
  -- selection hypotheses
  have hBprime_nonneg : 0 ≤ Bprime := by
    dsimp [Bprime]
    exact mul_nonneg (mul_nonneg hK5'_nonneg hQpos.le)
      (Real.rpow_pos_of_pos hXpos _).le
  have hfiber_S : ∀ q : ℕ,
      ((Finset.univ.filter (fun x : ↥S => setup.qfun x.1 = q)).card : ℝ) ≤ Kq := by
    intro q
    have hcardEq : (Finset.univ.filter (fun x : ↥S => setup.qfun x.1 = q)).card =
        (S.filter (fun p => setup.qfun p = q)).card := by
      exact card_univ_filter_subtype (S := S) (fun p => setup.qfun p = q)
    have hsub : S.filter (fun p => setup.qfun p = q) ⊆
        P'.filter (fun p => qfun p = q) := by
      intro p hp
      obtain ⟨hpS, hpq⟩ := Finset.mem_filter.mp hp
      have hpDel := hSsub hpS
      have hpP' : p ∈ P' := (Finset.mem_filter.mp hpDel).1
      have hpq' : qfun p = q := by
        have hqA := hqAll_mem p hpP'
        have hqS : setup.qfun p = q := hpq
        change qfunAll p = q at hqS
        rw [hqA] at hqS
        exact hqS
      exact Finset.mem_filter.mpr ⟨hpP', hpq'⟩
    have hcard_le : (S.filter (fun p => setup.qfun p = q)).card ≤
        (P'.filter (fun p => qfun p = q)).card := Finset.card_le_card hsub
    calc ((Finset.univ.filter (fun x : ↥S => setup.qfun x.1 = q)).card : ℝ)
        = ((S.filter (fun p => setup.qfun p = q)).card : ℝ) := by rw [hcardEq]
      _ ≤ ((P'.filter (fun p => qfun p = q)).card : ℝ) := by exact_mod_cast hcard_le
      _ ≤ Kq := by simpa [Kq] using hfiber q
  exact WilliamsVariants.p211w_top_j8 X C_pp C rfl _ rfl hCpp_pos hCp_pos hC_ge_Cp K5 X5 hK5bound K5' rfl hK5'_nonneg hK5_le_K5' m t hm hodd ht B g' hconstVal rfl hX2 hX5 P1 P2 F hX16 hlog_small hconst_le hV_gt3 hmarginI hmarginDiff hmarginII hFmargin hX1 hXpos hlog_nonneg hlog_ge1 hXleZ hZhalf_gt_X P' A hApos Q Y qfun r1 r2 hP'props hX049_le_Q h2Q_lt hqrange hfiber qfunAll rfl hqAll_mem hqAll_pos U rfl p0 hp0prime hp0gtZ hp048 hp0m M rfl hMpos hMgt1 dU rfl hpdu Lf rfl Lp rfl h2_small3 hQpos hA_le_X052 hconst_le_0001 hPlog_bound_X hlogLf_le_X hlog2m_nonneg hp0log_bridge hlogM_le_0004 hconst_big hAposR h2_le_X01 Kq rfl Bprime rfl Pdel rfl Fdel rfl hKq_nonneg hQleX hFdel_size hA_dvd_M S hSsub hDH hrel hdraw hScard_lower hScard_posR hSsubP1 hFsub_bridge hSdel hFcopM hFdvdM hp0Fmod hp0PdvdM s rfl R rfl Lb rfl hs_low' hs_high' hsRL_le_X3 Bfun hBsub hBcard hR_eq hsetup_Prime hsetup_Range hsetup_Card hsetup_Coll hsetup_Coprime hsetup_Disj setup rfl hSpos hBprime_nonneg hfiber_S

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
    ∀ (K5 X5 : ℝ),
    ∀ (hK5bound : ∀ (X : ℝ), X5 ≤ X → ∀ (Q : ℝ), X ^ (0.49 : ℝ) ≤ Q → Q ≤ X → ∀ (s R : ℕ), R = ⌈X ^ 2⌉₊ → ∀ (α : Type) (setup : RowSetup X CpConst s R α) (j : Fin s) (h : Fin (↑j : ℕ) → α), (↑(Finset.filter (fun (q : ℕ) => Nat.Prime q ∧ Q < (↑q : ℝ) ∧ ¬((∀ (ξ : MulChar (ZMod q) ℂ), ξ ≠ 1 → X < ∑ i, ‖1 - (ξ : ZMod q → ℂ) ((↑(rowRatio setup.M setup.qfun setup.blocks j h i).num : ZMod q) * (↑(rowRatio setup.M setup.qfun setup.blocks j h i).den : ZMod q)⁻¹)‖ ^ 2) ∧ ∀ (E : Finset (Fin R)), (↑E.card : ℝ) ≤ X ^ (0.6 : ℝ) → ∀ (a : ZMod q), a ≠ 0 → ∃ S ⊆ Finset.univ \ E, ∏ i ∈ S, (↑(rowRatio setup.M setup.qfun setup.blocks j h i).num : ZMod q) * (↑(rowRatio setup.M setup.qfun setup.blocks j h i).den : ZMod q)⁻¹ = a)) (Finset.Ioc ⌊Q⌋₊ ⌊2 * Q⌋₊)).card : ℝ) ≤ K5 * Q * X ^ (-(0.04 : ℝ))),
    ∀ (K5' : ℝ),
    ∀ (hdef_K5' : K5' = (max K5 0 : ℝ)),
    ∀ (hK5'_nonneg : 0 ≤ K5'),
    ∀ (hK5_le_K5' : K5 ≤ K5'),
    ∀ (m t : ℕ),
    ∀ (hm : 1 < m),
    ∀ (hodd : Odd m),
    ∀ (ht : (t ^ 2 + 1) % m = 0),
    ∀ (B g' : ℕ),
    ∀ (hconstVal : ℝ),
    ∀ (hdef_hconstVal : hconstVal = (CpConst + 300 * C_pp + 64 * K5' + Real.log (2 * (↑m : ℝ)) + 1000 : ℝ)),
    ∀ (hX2 : 2 ≤ X),
    ∀ (hX5 : X5 ≤ X),
    ∀ (P1 P2 F : Finset ℕ),
    ∀ (hFsubP2 : F ⊆ P2),
    ∀ (hX16 : 16 ≤ X),
    ∀ (hlog_small : Real.log X ≤ X ^ (aConst / 60)),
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
    ∀ (hP2_mem : ∀ p ∈ P2, Nat.Prime p ∧ X ^ CpConst / 2 < (↑p : ℝ) ∧ (↑p : ℝ) ≤ X ^ CpConst ∧ p % 48 = 35 ∧ p % m = t % m ∧ (∀ ℓ ∈ (p - 1).primeFactors, (↑ℓ : ℝ) ≤ X ^ (aConst / 2)) ∧ KConst ≤ (Finset.filter (fun (ℓ : ℕ) => X ^ (aConst / 2) < (↑ℓ : ℝ) ∧ (↑ℓ : ℝ) ≤ (X ^ CpConst) ^ ((10 : ℝ) ^ (-4 : ℤ))) ((p + 1).primeFactors)).card),
    ∀ (P' : Finset ℕ),
    ∀ (A : ℕ),
    ∀ (hApos : 0 < A),
    ∀ (Q Y : ℝ),
    ∀ (qfun r1 r2 : ℕ → ℕ),
    ∀ (hP'props : ∀ p ∈ P', Nat.Prime (qfun p) ∧ qfun p ∣ p + 1 ∧ X ^ ((1 - aConst) / 2) < (↑(qfun p) : ℝ) ∧ ¬qfun p ^ 2 ∣ p + 1 ∧ (∀ (ℓ : ℕ), Nat.Prime ℓ → ℓ ∣ p + 1 → ℓ ≤ qfun p) ∧ Nat.Prime (r1 p) ∧ Nat.Prime (r2 p) ∧ r1 p ≠ r2 p ∧ X ^ aConst < (↑(r1 p) : ℝ) ∧ (↑(r1 p) : ℝ) ≤ X ^ bConst ∧ X ^ aConst < (↑(r2 p) : ℝ) ∧ (↑(r2 p) : ℝ) ≤ X ^ bConst ∧ Y / 2 < (↑(r1 p) : ℝ) ∧ (↑(r1 p) : ℝ) ≤ Y ∧ (↑(r2 p) : ℝ) ≤ Y ∧ p + 1 = A * qfun p * r1 p * r2 p),
    ∀ (hX049_le_Q : X ^ (0.49 : ℝ) ≤ Q),
    ∀ (h2Q_lt : 2 * Q < X / 2),
    ∀ (hqrange : ∀ p ∈ P', Q < (↑(qfun p) : ℝ) ∧ (↑(qfun p) : ℝ) ≤ 2 * Q),
    ∀ (hfiber : ∀ (q : ℕ), (↑(Finset.filter (fun (p : ℕ) => qfun p = q) (P')).card : ℝ) ≤ 2 * X / ((↑A : ℝ) * Q)),
    ∀ (qfunAll : ℕ → ℕ),
    ∀ (hdef_qfunAll : qfunAll = (fun x => if x ∈ P' then qfun x else 1 : ℕ → ℕ)),
    ∀ (hqAll_mem : ∀ p ∈ P', qfunAll p = qfun p),
    ∀ (hqAll_not : ∀ x ∉ P', qfunAll x = 1),
    ∀ (hqAll_pos : ∀ (x : ℕ), 0 < qfunAll x),
    ∀ (N : ℕ),
    ∀ (hdef_N : N = (⌊X⌋₊ + 1 : ℕ)),
    ∀ (hNpos : 0 < N),
    ∀ (hqAll_le_N : ∀ (x : ℕ), qfunAll x ≤ N),
    ∀ (U : Finset ℕ),
    ∀ (hdef_U : U = (F ∪ P' : Finset ℕ)),
    ∀ (p0 : ℕ),
    ∀ (hp0prime : Nat.Prime p0),
    ∀ (hp0gtZ : X ^ CpConst < (↑p0 : ℝ)),
    ∀ (hp048 : p0 % 48 = 47),
    ∀ (hp0m : p0 % m = t % m),
    ∀ (M : ℕ),
    ∀ (hdef_M : M = (p0 ^ 2 - 1 : ℕ)),
    ∀ (hMpos : 0 < M),
    ∀ (hMgt1 : 1 < M),
    ∀ (dU : ℕ → ℕ),
    ∀ (hdef_dU : dU = (fun u => (u ^ 2 - 1) / qfunAll u : ℕ → ℕ)),
    ∀ (hpdu : ∀ u ∈ U, p0 ≡ u [MOD dU u / 2]),
    ∀ (Lf : ℕ),
    ∀ (hdef_Lf : Lf = (F.lcm fun (f : ℕ) => f ^ 2 - 1 : ℕ)),
    ∀ (Lp : ℕ),
    ∀ (hdef_Lp : Lp = (P'.lcm fun (p : ℕ) => (p ^ 2 - 1) / qfun p : ℕ)),
    ∀ (hconst_ge1000 : 1000 ≤ X ^ (aConst / 60)),
    ∀ (h2_small3 : 2 ≤ X ^ (aConst / 60)),
    ∀ (hQpos : 0 < Q),
    ∀ (hA_le_X052 : (↑A : ℝ) ≤ X ^ (0.52 : ℝ)),
    ∀ (hconst_le_0001 : hconstVal ≤ X ^ (0.0001 : ℝ)),
    ∀ (hPlog_bound_X : Real.log (↑Lp : ℝ) ≤ X ^ (0.001 : ℝ)),
    ∀ (hlogLf_le_X : Real.log (↑Lf : ℝ) ≤ X ^ (0.001 : ℝ)),
    ∀ (hlog2m_nonneg : 0 ≤ Real.log (2 * (↑m : ℝ))),
    ∀ (hp0log_bridge : Real.log (↑p0 : ℝ) ≤ (C - CpConst - 1) * X ^ 3 * Real.log X),
    ∀ (hlogM_le_0004 : Real.log (↑M : ℝ) ≤ X ^ (0.004 : ℝ)),
    ∀ (hconst_big : 8 * (32 * C_pp + 1) ≤ X ^ (aConst / 60)),
    ∀ (hAposR : 0 < (↑A : ℝ)),
    ∀ (h2_le_X01 : 2 ≤ X ^ (0.01 : ℝ)),
    ∀ (Kq : ℝ),
    ∀ (hdef_Kq : Kq = (2 * X / ((↑A : ℝ) * Q) : ℝ)),
    ∀ (Bprime : ℝ),
    ∀ (hdef_Bprime : Bprime = (K5' * Q * X ^ (-(0.04 : ℝ)) : ℝ)),
    ∀ (Pdel : Finset ℕ),
    ∀ (hdef_Pdel : Pdel = ((Finset.filter (fun (p : ℕ) => p.Coprime M ∧ (qfun p).Coprime M) (P')) : Finset ℕ)),
    ∀ (Fdel : Finset ℕ),
    ∀ (hdef_Fdel : Fdel = ((Finset.filter (fun (f : ℕ) => f.Coprime M) (F)) : Finset ℕ)),
    ∀ (hKq_nonneg : 0 ≤ Kq),
    ∀ (hQleX : Q ≤ X),
    ∀ (hFdel_size : X ^ 7 / 2 ≤ (↑Fdel.card : ℝ)),
    ∀ (hA_dvd_M : A ∣ M),
    ∀ (S : Finset ℕ),
    ∀ (hSsub : S ⊆ Pdel),
    ∀ (hDH : Subgroup.closure ((fun p => if h : p.Coprime M then ZMod.unitOfCoprime p h else 1) '' (↑S : Set ℕ)) ≤ Subgroup.comap (ZMod.unitsMap hA_dvd_M) (Subgroup.closure {-1})),
    ∀ (hrel : (↑((Subgroup.closure ((fun p => if h : p.Coprime M then ZMod.unitOfCoprime p h else 1) '' (↑S : Set ℕ))).relIndex (Subgroup.comap (ZMod.unitsMap hA_dvd_M) (Subgroup.closure {-1}))) : ℝ) ≤ X ^ deltaIn),
    ∀ (hdraw : ∀ (s : ℕ), X ^ betaIn * Real.log (2 * (↑M : ℝ)) ≤ (↑s : ℝ) → (1 - gammaCov) * (↑S.card : ℝ) ^ s ≤ (↑(Finset.filter (fun (f : Fin s → ↥S) => ∀ (g : ↥(Subgroup.closure ((fun p => if h : p.Coprime M then ZMod.unitOfCoprime p h else 1) '' (↑S : Set ℕ)))), ∃ T, (∏ i ∈ T, if h : (↑(f i) : ℕ).Coprime M then ZMod.unitOfCoprime (↑(f i) : ℕ) h else 1) = (↑g : (ZMod M)ˣ)) Finset.univ).card : ℝ)),
    ∀ (hScard_lower : X ^ (1 - alphaIn) / (2 * (↑A : ℝ)) ≤ (↑S.card : ℝ)),
    ∀ (hScard_posR : 0 < (↑S.card : ℝ)),
    ∀ (hSsubP1 : ∀ p ∈ S, p ∈ smoothFilter m t B 2 aConst X),
    ∀ (hFsub_bridge : ∀ f ∈ Fdel, f ∈ smoothFilter m t B KConst (aConst / (2 * CpConst)) (X ^ CpConst)),
    ∀ (hSdel : ∀ p ∈ S, p.Coprime M ∧ (qfunAll p).Coprime M),
    ∀ (hFcopM : ∀ f ∈ Fdel, f.Coprime M),
    ∀ (hFdvdM : ∀ f ∈ Fdel, f ^ 2 - 1 ∣ M),
    ∀ (hp0Fmod : ∀ f ∈ Fdel, p0 ≡ f [MOD (f ^ 2 - 1) / 2]),
    ∀ (hp0PdvdM : ∀ p ∈ S, dU p ∣ M),
    ∀ (s : ℕ),
    ∀ (hdef_s : s = (sCaseII X : ℕ)),
    ∀ (R : ℕ),
    ∀ (hdef_R : R = (RCaseII X : ℕ)),
    ∀ (Lb : ℕ),
    ∀ (hdef_Lb : Lb = (LCaseII X : ℕ)),
    ∀ (hs_low' : X ^ (0.01 : ℝ) ≤ (↑s : ℝ)),
    ∀ (hs_high' : (↑s : ℝ) ≤ 2 * X ^ (0.01 : ℝ)),
    ∀ (hl_low' : X ^ (0.02 : ℝ) ≤ (↑Lb : ℝ)),
    ∀ (hsRL_le_X3 : (↑(s * R * Lb) : ℝ) ≤ X ^ 3),
    ∀ (Bfun : Fin s × Fin R → Finset ℕ),
    ∀ (hBsub : ∀ (j : Fin s) (i : Fin R), Bfun (j, i) ⊆ Fdel),
    ∀ (hBcard : ∀ (j : Fin s) (i : Fin R), (Bfun (j, i)).card = Lb),
    ∀ (hBdisj : ∀ (j : Fin s) (i : Fin R) (j' : Fin s) (i' : Fin R), (j, i) ≠ (j', i') → Disjoint (Bfun (j, i)) (Bfun (j', i'))),
    ∀ (hR_eq : R = ⌈X ^ 2⌉₊),
    ∀ (hlogN_le : Real.log (↑N : ℝ) ≤ 2 * Real.log X),
    G := by
  intro X C_pp C hdef_C G hG hCpp_pos hCp_pos hC_ge_Cp K5 X5 hK5bound K5' hdef_K5' hK5'_nonneg hK5_le_K5' m t hm hodd ht B g' hconstVal hdef_hconstVal hX2 hX5 P1 P2 F hFsubP2 hX16 hlog_small hconst_le hV_gt3 hmarginI hmarginDiff hmarginII hFmargin hX1 hXpos hlog_nonneg hlog_ge1 hXleZ hZhalf_gt_X hP2_mem P' A hApos Q Y qfun r1 r2 hP'props hX049_le_Q h2Q_lt hqrange hfiber qfunAll hdef_qfunAll hqAll_mem hqAll_not hqAll_pos N hdef_N hNpos hqAll_le_N U hdef_U p0 hp0prime hp0gtZ hp048 hp0m M hdef_M hMpos hMgt1 dU hdef_dU hpdu Lf hdef_Lf Lp hdef_Lp hconst_ge1000 h2_small3 hQpos hA_le_X052 hconst_le_0001 hPlog_bound_X hlogLf_le_X hlog2m_nonneg hp0log_bridge hlogM_le_0004 hconst_big hAposR h2_le_X01 Kq hdef_Kq Bprime hdef_Bprime Pdel hdef_Pdel Fdel hdef_Fdel hKq_nonneg hQleX hFdel_size hA_dvd_M S hSsub hDH hrel hdraw hScard_lower hScard_posR hSsubP1 hFsub_bridge hSdel hFcopM hFdvdM hp0Fmod hp0PdvdM s hdef_s R hdef_R Lb hdef_Lb hs_low' hs_high' hl_low' hsRL_le_X3 Bfun hBsub hBcard hBdisj hR_eq hlogN_le
  subst hdef_C
  subst hdef_K5'
  subst hdef_hconstVal
  subst hdef_qfunAll
  subst hdef_N
  subst hdef_U
  subst hdef_M
  subst hdef_dU
  subst hdef_Lf
  subst hdef_Lp
  subst hdef_Kq
  subst hdef_Bprime
  subst hdef_Pdel
  subst hdef_Fdel
  subst hdef_s
  subst hdef_R
  subst hdef_Lb
  exact core_p211w_top_j7 X C_pp G hG hCpp_pos hCp_pos hC_ge_Cp K5 X5 hK5bound hK5'_nonneg hK5_le_K5' m t hm hodd ht B g' hX2 hX5 P1 P2 F hFsubP2 hX16 hlog_small hconst_le hV_gt3 hmarginI hmarginDiff hmarginII hFmargin hX1 hXpos hlog_nonneg hlog_ge1 hXleZ hZhalf_gt_X hP2_mem P' A hApos Q Y qfun r1 r2 hP'props hX049_le_Q h2Q_lt hqrange hfiber hqAll_mem hqAll_not hqAll_pos hNpos hqAll_le_N p0 hp0prime hp0gtZ hp048 hp0m hMpos hMgt1 hpdu hconst_ge1000 h2_small3 hQpos hA_le_X052 hconst_le_0001 hPlog_bound_X hlogLf_le_X hlog2m_nonneg hp0log_bridge hlogM_le_0004 hconst_big hAposR h2_le_X01 hKq_nonneg hQleX hFdel_size hA_dvd_M S hSsub hDH hrel hdraw hScard_lower hScard_posR hSsubP1 hFsub_bridge hSdel hFcopM hFdvdM hp0Fmod hp0PdvdM hs_low' hs_high' hl_low' hsRL_le_X3 Bfun hBsub hBcard hBdisj hR_eq hlogN_le
