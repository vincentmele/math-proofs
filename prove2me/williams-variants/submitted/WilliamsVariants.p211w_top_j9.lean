-- Clean-room: written from the paper's mathematics only; the author's Lean (autoresearch@c4f129171efb) was not read.
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ShuniaAssembly
import Definitions.Def_ShuniaWilliams_G2b5_P20_TopSplit_1
import Theorems.Thm_WilliamsVariants_p211w_case_two

open ShuniaWilliams ShuniaWilliams.G2b5 ShuniaWilliams.G2b2 ShuniaWilliams.G2b4 in
open Classical in
set_option maxHeartbeats 4000000 in
theorem core_p211w_top_j9 :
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
    let K5' : ℝ := max K5 0;
    ∀ (m t : ℕ),
    ∀ (hm : 1 < m),
    ∀ (hodd : Odd m),
    ∀ (ht : (t ^ 2 + 1) % m = 0),
    ∀ (B g' : ℕ),
    let hconstVal : ℝ := CpConst + 300 * C_pp + 64 * K5' + Real.log (2 * (↑m : ℝ)) + 1000;
    ∀ (hX2 : 2 ≤ X),
    ∀ (P1 P2 F : Finset ℕ),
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
    ∀ (P' : Finset ℕ),
    ∀ (A : ℕ),
    ∀ (hApos : 0 < A),
    ∀ (Q Y : ℝ),
    ∀ (qfun r1 r2 : ℕ → ℕ),
    ∀ (hP'props : ∀ p ∈ P', Nat.Prime (qfun p) ∧ qfun p ∣ p + 1 ∧ X ^ ((1 - aConst) / 2) < (↑(qfun p) : ℝ) ∧ ¬qfun p ^ 2 ∣ p + 1 ∧ (∀ (ℓ : ℕ), Nat.Prime ℓ → ℓ ∣ p + 1 → ℓ ≤ qfun p) ∧ Nat.Prime (r1 p) ∧ Nat.Prime (r2 p) ∧ r1 p ≠ r2 p ∧ X ^ aConst < (↑(r1 p) : ℝ) ∧ (↑(r1 p) : ℝ) ≤ X ^ bConst ∧ X ^ aConst < (↑(r2 p) : ℝ) ∧ (↑(r2 p) : ℝ) ≤ X ^ bConst ∧ Y / 2 < (↑(r1 p) : ℝ) ∧ (↑(r1 p) : ℝ) ≤ Y ∧ (↑(r2 p) : ℝ) ≤ Y ∧ p + 1 = A * qfun p * r1 p * r2 p),
    ∀ (h2Q_lt : 2 * Q < X / 2),
    ∀ (hqrange : ∀ p ∈ P', Q < (↑(qfun p) : ℝ) ∧ (↑(qfun p) : ℝ) ≤ 2 * Q),
    let qfunAll : ℕ → ℕ := fun x => if x ∈ P' then qfun x else 1;
    ∀ (hqAll_mem : ∀ p ∈ P', qfunAll p = qfun p),
    ∀ (hqAll_pos : ∀ (x : ℕ), 0 < qfunAll x),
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
    ∀ (hA_le_X052 : (↑A : ℝ) ≤ X ^ (0.52 : ℝ)),
    ∀ (hPlog_bound_X : Real.log (↑Lp : ℝ) ≤ X ^ (0.001 : ℝ)),
    ∀ (hlogLf_le_X : Real.log (↑Lf : ℝ) ≤ X ^ (0.001 : ℝ)),
    ∀ (hp0log_bridge : Real.log (↑p0 : ℝ) ≤ (C - CpConst - 1) * X ^ 3 * Real.log X),
    ∀ (h2_le_X01 : 2 ≤ X ^ (0.01 : ℝ)),
    let Pdel : Finset ℕ := (Finset.filter (fun (p : ℕ) => p.Coprime M ∧ (qfun p).Coprime M) (P'));
    let Fdel : Finset ℕ := (Finset.filter (fun (f : ℕ) => f.Coprime M) (F));
    ∀ (hFdel_size : X ^ 7 / 2 ≤ (↑Fdel.card : ℝ)),
    ∀ (hA_dvd_M : A ∣ M),
    ∀ (S : Finset ℕ),
    ∀ (hSsub : S ⊆ Pdel),
    ∀ (hDH : Subgroup.closure ((fun p => if h : p.Coprime M then ZMod.unitOfCoprime p h else 1) '' (↑S : Set ℕ)) ≤ Subgroup.comap (ZMod.unitsMap hA_dvd_M) (Subgroup.closure {-1})),
    ∀ (hrel : (↑((Subgroup.closure ((fun p => if h : p.Coprime M then ZMod.unitOfCoprime p h else 1) '' (↑S : Set ℕ))).relIndex (Subgroup.comap (ZMod.unitsMap hA_dvd_M) (Subgroup.closure {-1}))) : ℝ) ≤ X ^ deltaIn),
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
    ∀ (hs_high' : (↑s : ℝ) ≤ 2 * X ^ (0.01 : ℝ)),
    ∀ (hsRL_le_X3 : (↑(s * R * Lb) : ℝ) ≤ X ^ 3),
    ∀ (Bfun : Fin s × Fin R → Finset ℕ),
    ∀ (hBsub : ∀ (j : Fin s) (i : Fin R), Bfun (j, i) ⊆ Fdel),
    ∀ (hBcard : ∀ (j : Fin s) (i : Fin R), (Bfun (j, i)).card = Lb),
    ∀ (hR_eq : R = ⌈X ^ 2⌉₊),
    ∀ (hsetup_Prime : ∀ (j : Fin s) (i : Fin R), ∀ r ∈ Bfun (j, i), Nat.Prime r),
    ∀ (hsetup_Range : ∀ (j : Fin s) (i : Fin R), ∀ r ∈ Bfun (j, i), X ^ CpConst / 2 < (↑r : ℝ) ∧ (↑r : ℝ) ≤ X ^ CpConst),
    ∀ (hsetup_Card : ∀ (j : Fin s) (i : Fin R), (↑(Bfun (j, i)).card : ℝ) ≤ (↑⌈X ^ (0.02 : ℝ)⌉₊ : ℝ)),
    ∀ (hsetup_Coll : ∀ (j : Fin s) (h : Fin (↑j : ℕ) → ℕ) (i : Fin R), histMod M qfunAll h < 2 ^ (Bfun (j, i)).card),
    ∀ (hsetup_Coprime : ∀ (j : Fin s) (h : Fin (↑j : ℕ) → ℕ) (i : Fin R), ∀ r ∈ Bfun (j, i), r.Coprime (histMod M qfunAll h)),
    ∀ (hsetup_Disj : ∀ (j : Fin s) (i : Fin R) (j' : Fin s) (i' : Fin R), (j, i) ≠ (j', i') → Disjoint (Bfun (j, i)) (Bfun (j', i'))),
    let setup : RowSetup X CpConst s R ℕ := { blocks := Bfun, M := M, qfun := qfunAll, hMpos := hMpos, hqpos := hqAll_pos, hblockPrime := hsetup_Prime, hblockRange := hsetup_Range, hblockCard := hsetup_Card, hblockColl := hsetup_Coll, hblockCoprime := hsetup_Coprime, hblockDisj := hsetup_Disj };
    ∀ (hSpos : 0 < S.card),
    let Dexpr : Subgroup (ZMod M)ˣ := Subgroup.closure ((fun p => if h : p.Coprime M then ZMod.unitOfCoprime p h else 1) '' (↑S : Set ℕ));
    ∀ (f : Fin s → ↥S),
    ∀ (hrowgood : ∀ (j : Fin s), rowGoodClause setup j (drawPrefixNat f j) (setup.qfun (↑(f j) : ℕ))),
    ∀ (hfinj : Function.Injective fun j => (↑(f j) : ℕ)),
    ∀ (hgood_bridge : ∀ g ∈ coverGroup M S, ∃ (T : Finset (Fin s)), ∏ i ∈ T, toUnitM M (↑(f i) : ℕ) = g),
    G := by
  intro X C_pp C G hG hCpp_pos hCp_pos hC_ge_Cp K5 X5 K5' m t hm hodd ht B g' hconstVal hX2 P1 P2 F hX16 hlog_small hconst_le hV_gt3 hmarginI hmarginDiff hmarginII hFmargin hX1 hXpos hlog_nonneg hlog_ge1 hXleZ hZhalf_gt_X P' A hApos Q Y qfun r1 r2 hP'props h2Q_lt hqrange qfunAll hqAll_mem hqAll_pos U p0 hp0prime hp0gtZ hp048 hp0m M hMpos hMgt1 dU hpdu Lf Lp hA_le_X052 hPlog_bound_X hlogLf_le_X hp0log_bridge h2_le_X01 Pdel Fdel hFdel_size hA_dvd_M S hSsub hDH hrel hSsubP1 hFsub_bridge hSdel hFcopM hFdvdM hp0Fmod hp0PdvdM s R Lb hs_high' hsRL_le_X3 Bfun hBsub hBcard hR_eq hsetup_Prime hsetup_Range hsetup_Card hsetup_Coll hsetup_Coprime hsetup_Disj setup hSpos Dexpr f hrowgood hfinj hgood_bridge
  subst hG
  let pairs : ℕ → Finset (Finset ℕ × Finset ℕ) := G2b4.pairsOfDraw setup f
  have hblockCard_X3 : ((ShuniaWilliams.blockPrimes pairs (G2b4.corrOfDraw f).length).card : ℝ) ≤
      X ^ 3 := by
    have hlen : (G2b4.corrOfDraw f).length = s := G2b4.corrOfDraw_length f
    have hrow : ∀ j < s, (G2b4.pairsOfDraw setup f j).card ≤ R := by
      intro j hj
      exact G2b4.pairsOfDraw_card_le setup f j
    have hsupp : ∀ j < s, ∀ uv ∈ G2b4.pairsOfDraw setup f j,
        (uv.1 ∪ uv.2).card ≤ Lb := by
      intro j hj uv huv
      let jf : Fin s := ⟨j, hj⟩
      have huv' : uv ∈ G2b4.pairsOfDraw setup f jf.val := huv
      rw [G2b4.mem_pairsOfDraw] at huv'
      obtain ⟨i, rfl⟩ := huv'
      have hspec := G2b4.collPair_spec
        (G2b4.collPair_exists_of_setup setup jf (G2b4.drawPrefixNat f jf) i)
      have hunion : (G2b4.collPair (setup.blocks (jf, i))
          (G2b4.histMod setup.M setup.qfun (G2b4.drawPrefixNat f jf))).1 ∪
          (G2b4.collPair (setup.blocks (jf, i))
          (G2b4.histMod setup.M setup.qfun (G2b4.drawPrefixNat f jf))).2 ⊆
          setup.blocks (jf, i) := Finset.union_subset hspec.1 hspec.2.1
      have hc := Finset.card_le_card hunion
      have hcard : (setup.blocks (jf, i)).card = Lb := hBcard jf i
      rw [hcard] at hc
      exact hc
    have hle := G2b4.card_blockPrimes_le (pairs := G2b4.pairsOfDraw setup f) hrow hsupp
    have hlen2 : ShuniaWilliams.blockPrimes pairs (G2b4.corrOfDraw f).length =
        ShuniaWilliams.blockPrimes (G2b4.pairsOfDraw setup f) s := by
      dsimp [pairs]; rw [hlen]
    rw [hlen2]
    have hreal : ((ShuniaWilliams.blockPrimes (G2b4.pairsOfDraw setup f) s).card : ℝ) ≤
        ((s * R * Lb : ℕ) : ℝ) := by exact_mod_cast hle
    exact le_trans hreal hsRL_le_X3
  have hFbig : (G2b4.corrOfDraw f).toFinset.card +
      (ShuniaWilliams.blockPrimes pairs (G2b4.corrOfDraw f).length).card + ⌊X ^ 6⌋₊ ≤
      Fdel.card := by
    have hcorr_le_s : ((G2b4.corrOfDraw f).toFinset.card : ℝ) ≤ (s : ℝ) := by
      have h1 : (G2b4.corrOfDraw f).toFinset.card ≤ (G2b4.corrOfDraw f).length :=
        List.toFinset_card_le _
      rw [G2b4.corrOfDraw_length] at h1
      exact_mod_cast h1
    have hcorr_le_X6 : ((G2b4.corrOfDraw f).toFinset.card : ℝ) ≤ X ^ 6 := by
      have h2X : 2 * X ^ (0.01 : ℝ) ≤ X ^ (0.02 : ℝ) := by
        have hprop : X ^ (0.01 : ℝ) * X ^ (0.01 : ℝ) = X ^ (0.02 : ℝ) := by
          rw [← Real.rpow_add hXpos]; norm_num
        calc 2 * X ^ (0.01 : ℝ) = X ^ (0.01 : ℝ) * 2 := by ring
          _ ≤ X ^ (0.01 : ℝ) * X ^ (0.01 : ℝ) :=
              mul_le_mul_of_nonneg_left h2_le_X01 (Real.rpow_pos_of_pos hXpos _).le
          _ = X ^ (0.02 : ℝ) := hprop
      have hle02 : X ^ (0.02 : ℝ) ≤ X ^ 6 := by
        have h6 : X ^ (6 : ℝ) = X ^ 6 := Real.rpow_natCast X 6
        rw [← h6]
        apply Real.rpow_le_rpow_of_exponent_le hX1
        norm_num
      exact le_trans hcorr_le_s (le_trans hs_high' (le_trans h2X hle02))
    have hblock_le_X6 : ((ShuniaWilliams.blockPrimes pairs (G2b4.corrOfDraw f).length).card : ℝ) ≤
        X ^ 6 := by
      refine le_trans hblockCard_X3 ?_
      have h3 : X ^ (3 : ℝ) = X ^ 3 := Real.rpow_natCast X 3
      have h6 : X ^ (6 : ℝ) = X ^ 6 := Real.rpow_natCast X 6
      rw [← h3, ← h6]
      apply Real.rpow_le_rpow_of_exponent_le hX1
      norm_num
    have hfloor_le_X6 : (⌊X ^ 6⌋₊ : ℝ) ≤ X ^ 6 := Nat.floor_le (by positivity)
    have hsum3 : ((G2b4.corrOfDraw f).toFinset.card +
        (ShuniaWilliams.blockPrimes pairs (G2b4.corrOfDraw f).length).card + ⌊X ^ 6⌋₊ : ℝ) ≤
        3 * X ^ 6 := by
      push_cast
      linarith [hcorr_le_X6, hblock_le_X6, hfloor_le_X6]
    have h3X6 : 3 * X ^ 6 ≤ X ^ 7 / 2 := by
      have hX7eq : X ^ 7 = X ^ 6 * X := by rw [pow_succ]
      have hX6nn : 0 ≤ X ^ 6 := by positivity
      have hXge : (3 : ℝ) ≤ X / 2 := by linarith
      rw [hX7eq]
      calc 3 * X ^ 6 ≤ X ^ 6 * (X / 2) := by
            have : (3 : ℝ) ≤ X / 2 := hXge
            have := mul_le_mul_of_nonneg_left this hX6nn
            linarith
        _ = X ^ 6 * X / 2 := by ring
    have hreal : ((G2b4.corrOfDraw f).toFinset.card +
        (ShuniaWilliams.blockPrimes pairs (G2b4.corrOfDraw f).length).card + ⌊X ^ 6⌋₊ : ℝ) ≤
        (Fdel.card : ℝ) := le_trans hsum3 (le_trans h3X6 hFdel_size)
    exact_mod_cast hreal
  have hDindex : ((G2b4.coverGroup M S).index : ℝ) ≤ X ^ (0.6 : ℝ) := by
    let H0 : Subgroup (ZMod M)ˣ :=
      (Subgroup.closure ({(-1 : (ZMod A)ˣ)} : Set (ZMod A)ˣ)).comap
        (ZMod.unitsMap hA_dvd_M)
    let D0 : Subgroup (ZMod M)ˣ := G2b4.coverGroup M S
    have hH_eq : H0 =
        (Subgroup.closure ({(-1 : (ZMod A)ˣ)} : Set (ZMod A)ˣ)).comap
          (ZMod.unitsMap hA_dvd_M) := rfl
    have hcover_eq : G2b4.coverGroup M S = Dexpr := by
      dsimp [Dexpr]
      unfold G2b4.coverGroup G2b4.toUnitM
      rfl
    have hDH0 : D0 ≤ H0 := by
      rw [show D0 = Dexpr from hcover_eq]
      exact hDH
    have hrel0 : (D0.relIndex H0 : ℝ) ≤ X ^ deltaIn := by
      rw [show D0 = Dexpr from hcover_eq]
      exact hrel
    have hdelta_nonneg : 0 ≤ deltaIn := by unfold deltaIn; norm_num
    have hdelta_le : deltaIn + (0.52 : ℝ) ≤ (0.6 : ℝ) := by unfold deltaIn; norm_num
    have h := index_le_of_prop41 (A := A) (M := M) hApos hA_dvd_M hX1
      hdelta_nonneg hdelta_le D0 H0 hH_eq hDH0 hrel0 hA_le_X052
    simpa [D0] using h
  have hq_spec : ∀ p ∈ S, setup.qfun p = 1 ∨
      ((setup.qfun p).Prime ∧ 3 < setup.qfun p ∧ setup.qfun p ∣ p + 1 ∧
        ¬ (setup.qfun p) ^ 2 ∣ p + 1) := by
    intro p hp
    have hpP' : p ∈ P' := (Finset.mem_filter.mp (hSsub hp)).1
    have hqval : setup.qfun p = qfun p := by
      change qfunAll p = qfun p
      exact hqAll_mem p hpP'
    rw [hqval]
    obtain ⟨hqp, hqdiv, hqV, hqnsq, hqmax, hr1p, hr2p, hr12, hr1gt, hr1le,
      hr2gt, hr2le, hYhalf, hYr1, hYr2, hp1eq⟩ := hP'props p hpP'
    right
    have h3q : 3 < qfun p := by
      have hR : (3 : ℝ) < (qfun p : ℝ) := lt_trans hV_gt3 hqV
      exact_mod_cast hR
    exact ⟨hqp, h3q, hqdiv, hqnsq⟩
  have hq_lt_half : ∀ p ∈ S, (setup.qfun p : ℝ) < X / 2 := by
    intro p hp
    have hpP' : p ∈ P' := (Finset.mem_filter.mp (hSsub hp)).1
    have hqval : setup.qfun p = qfun p := by
      change qfunAll p = qfun p
      exact hqAll_mem p hpP'
    rw [hqval]
    have hqQ := (hqrange p hpP').2
    linarith [h2Q_lt]
  have hp0Pmod_bridge : ∀ p ∈ S, p0 ≡ p [MOD (p ^ 2 - 1) / setup.qfun p / 2] := by
    intro p hp
    have hpP' : p ∈ P' := (Finset.mem_filter.mp (hSsub hp)).1
    have h := hpdu p (Finset.mem_union_right F hpP')
    have hqval : setup.qfun p = qfunAll p := rfl
    rw [hqval]
    exact h
  have hp0PdvdM_bridge : ∀ p ∈ S, ((p ^ 2 - 1) / setup.qfun p) ∣ M := by
    intro p hp
    have hqval : setup.qfun p = qfunAll p := rfl
    rw [hqval]
    have := hp0PdvdM p hp
    exact this
  exact WilliamsVariants.p211w_case_two C X hX2 hXleZ hZhalf_gt_X hC_ge_Cp
    m t B hm hodd ht p0 M rfl hp0prime (by omega) hp0m hp0gtZ hp0log_bridge
    s R hR_eq setup rfl Fdel S f hfinj hSpos hSsubP1 hSdel hq_spec hq_lt_half
    hp0Pmod_bridge hp0PdvdM_bridge hFsub_bridge hBsub hFcopM hFdvdM hp0Fmod
    pairs rfl hgood_bridge hrowgood hFbig hblockCard_X3 hDindex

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
    ∀ (K5' : ℝ),
    ∀ (hdef_K5' : K5' = (max K5 0 : ℝ)),
    ∀ (m t : ℕ),
    ∀ (hm : 1 < m),
    ∀ (hodd : Odd m),
    ∀ (ht : (t ^ 2 + 1) % m = 0),
    ∀ (B g' : ℕ),
    ∀ (hconstVal : ℝ),
    ∀ (hdef_hconstVal : hconstVal = (CpConst + 300 * C_pp + 64 * K5' + Real.log (2 * (↑m : ℝ)) + 1000 : ℝ)),
    ∀ (hX2 : 2 ≤ X),
    ∀ (P1 P2 F : Finset ℕ),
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
    ∀ (P' : Finset ℕ),
    ∀ (A : ℕ),
    ∀ (hApos : 0 < A),
    ∀ (Q Y : ℝ),
    ∀ (qfun r1 r2 : ℕ → ℕ),
    ∀ (hP'props : ∀ p ∈ P', Nat.Prime (qfun p) ∧ qfun p ∣ p + 1 ∧ X ^ ((1 - aConst) / 2) < (↑(qfun p) : ℝ) ∧ ¬qfun p ^ 2 ∣ p + 1 ∧ (∀ (ℓ : ℕ), Nat.Prime ℓ → ℓ ∣ p + 1 → ℓ ≤ qfun p) ∧ Nat.Prime (r1 p) ∧ Nat.Prime (r2 p) ∧ r1 p ≠ r2 p ∧ X ^ aConst < (↑(r1 p) : ℝ) ∧ (↑(r1 p) : ℝ) ≤ X ^ bConst ∧ X ^ aConst < (↑(r2 p) : ℝ) ∧ (↑(r2 p) : ℝ) ≤ X ^ bConst ∧ Y / 2 < (↑(r1 p) : ℝ) ∧ (↑(r1 p) : ℝ) ≤ Y ∧ (↑(r2 p) : ℝ) ≤ Y ∧ p + 1 = A * qfun p * r1 p * r2 p),
    ∀ (h2Q_lt : 2 * Q < X / 2),
    ∀ (hqrange : ∀ p ∈ P', Q < (↑(qfun p) : ℝ) ∧ (↑(qfun p) : ℝ) ≤ 2 * Q),
    ∀ (qfunAll : ℕ → ℕ),
    ∀ (hdef_qfunAll : qfunAll = (fun x => if x ∈ P' then qfun x else 1 : ℕ → ℕ)),
    ∀ (hqAll_mem : ∀ p ∈ P', qfunAll p = qfun p),
    ∀ (hqAll_pos : ∀ (x : ℕ), 0 < qfunAll x),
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
    ∀ (hA_le_X052 : (↑A : ℝ) ≤ X ^ (0.52 : ℝ)),
    ∀ (hPlog_bound_X : Real.log (↑Lp : ℝ) ≤ X ^ (0.001 : ℝ)),
    ∀ (hlogLf_le_X : Real.log (↑Lf : ℝ) ≤ X ^ (0.001 : ℝ)),
    ∀ (hp0log_bridge : Real.log (↑p0 : ℝ) ≤ (C - CpConst - 1) * X ^ 3 * Real.log X),
    ∀ (h2_le_X01 : 2 ≤ X ^ (0.01 : ℝ)),
    ∀ (Pdel : Finset ℕ),
    ∀ (hdef_Pdel : Pdel = ((Finset.filter (fun (p : ℕ) => p.Coprime M ∧ (qfun p).Coprime M) (P')) : Finset ℕ)),
    ∀ (Fdel : Finset ℕ),
    ∀ (hdef_Fdel : Fdel = ((Finset.filter (fun (f : ℕ) => f.Coprime M) (F)) : Finset ℕ)),
    ∀ (hFdel_size : X ^ 7 / 2 ≤ (↑Fdel.card : ℝ)),
    ∀ (hA_dvd_M : A ∣ M),
    ∀ (S : Finset ℕ),
    ∀ (hSsub : S ⊆ Pdel),
    ∀ (hDH : Subgroup.closure ((fun p => if h : p.Coprime M then ZMod.unitOfCoprime p h else 1) '' (↑S : Set ℕ)) ≤ Subgroup.comap (ZMod.unitsMap hA_dvd_M) (Subgroup.closure {-1})),
    ∀ (hrel : (↑((Subgroup.closure ((fun p => if h : p.Coprime M then ZMod.unitOfCoprime p h else 1) '' (↑S : Set ℕ))).relIndex (Subgroup.comap (ZMod.unitsMap hA_dvd_M) (Subgroup.closure {-1}))) : ℝ) ≤ X ^ deltaIn),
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
    ∀ (hs_high' : (↑s : ℝ) ≤ 2 * X ^ (0.01 : ℝ)),
    ∀ (hsRL_le_X3 : (↑(s * R * Lb) : ℝ) ≤ X ^ 3),
    ∀ (Bfun : Fin s × Fin R → Finset ℕ),
    ∀ (hBsub : ∀ (j : Fin s) (i : Fin R), Bfun (j, i) ⊆ Fdel),
    ∀ (hBcard : ∀ (j : Fin s) (i : Fin R), (Bfun (j, i)).card = Lb),
    ∀ (hR_eq : R = ⌈X ^ 2⌉₊),
    ∀ (hsetup_Prime : ∀ (j : Fin s) (i : Fin R), ∀ r ∈ Bfun (j, i), Nat.Prime r),
    ∀ (hsetup_Range : ∀ (j : Fin s) (i : Fin R), ∀ r ∈ Bfun (j, i), X ^ CpConst / 2 < (↑r : ℝ) ∧ (↑r : ℝ) ≤ X ^ CpConst),
    ∀ (hsetup_Card : ∀ (j : Fin s) (i : Fin R), (↑(Bfun (j, i)).card : ℝ) ≤ (↑⌈X ^ (0.02 : ℝ)⌉₊ : ℝ)),
    ∀ (hsetup_Coll : ∀ (j : Fin s) (h : Fin (↑j : ℕ) → ℕ) (i : Fin R), histMod M qfunAll h < 2 ^ (Bfun (j, i)).card),
    ∀ (hsetup_Coprime : ∀ (j : Fin s) (h : Fin (↑j : ℕ) → ℕ) (i : Fin R), ∀ r ∈ Bfun (j, i), r.Coprime (histMod M qfunAll h)),
    ∀ (hsetup_Disj : ∀ (j : Fin s) (i : Fin R) (j' : Fin s) (i' : Fin R), (j, i) ≠ (j', i') → Disjoint (Bfun (j, i)) (Bfun (j', i'))),
    ∀ (setup : RowSetup X CpConst s R ℕ),
    ∀ (hdef_setup : setup = ({ blocks := Bfun, M := M, qfun := qfunAll, hMpos := hMpos, hqpos := hqAll_pos, hblockPrime := hsetup_Prime, hblockRange := hsetup_Range, hblockCard := hsetup_Card, hblockColl := hsetup_Coll, hblockCoprime := hsetup_Coprime, hblockDisj := hsetup_Disj } : RowSetup X CpConst s R ℕ)),
    ∀ (hSpos : 0 < S.card),
    ∀ (Dexpr : Subgroup (ZMod M)ˣ),
    ∀ (hdef_Dexpr : Dexpr = (Subgroup.closure ((fun p => if h : p.Coprime M then ZMod.unitOfCoprime p h else 1) '' (↑S : Set ℕ)) : Subgroup (ZMod M)ˣ)),
    ∀ (f : Fin s → ↥S),
    ∀ (hrowgood : ∀ (j : Fin s), rowGoodClause setup j (drawPrefixNat f j) (setup.qfun (↑(f j) : ℕ))),
    ∀ (hfinj : Function.Injective fun j => (↑(f j) : ℕ)),
    ∀ (hgood_bridge : ∀ g ∈ coverGroup M S, ∃ (T : Finset (Fin s)), ∏ i ∈ T, toUnitM M (↑(f i) : ℕ) = g),
    G := by
  intro X C_pp C hdef_C G hG hCpp_pos hCp_pos hC_ge_Cp K5 X5 K5' hdef_K5' m t hm hodd ht B g' hconstVal hdef_hconstVal hX2 P1 P2 F hX16 hlog_small hconst_le hV_gt3 hmarginI hmarginDiff hmarginII hFmargin hX1 hXpos hlog_nonneg hlog_ge1 hXleZ hZhalf_gt_X P' A hApos Q Y qfun r1 r2 hP'props h2Q_lt hqrange qfunAll hdef_qfunAll hqAll_mem hqAll_pos U hdef_U p0 hp0prime hp0gtZ hp048 hp0m M hdef_M hMpos hMgt1 dU hdef_dU hpdu Lf hdef_Lf Lp hdef_Lp hA_le_X052 hPlog_bound_X hlogLf_le_X hp0log_bridge h2_le_X01 Pdel hdef_Pdel Fdel hdef_Fdel hFdel_size hA_dvd_M S hSsub hDH hrel hSsubP1 hFsub_bridge hSdel hFcopM hFdvdM hp0Fmod hp0PdvdM s hdef_s R hdef_R Lb hdef_Lb hs_high' hsRL_le_X3 Bfun hBsub hBcard hR_eq hsetup_Prime hsetup_Range hsetup_Card hsetup_Coll hsetup_Coprime hsetup_Disj setup hdef_setup hSpos Dexpr hdef_Dexpr f hrowgood hfinj hgood_bridge
  subst hdef_C
  subst hdef_K5'
  subst hdef_hconstVal
  subst hdef_qfunAll
  subst hdef_U
  subst hdef_M
  subst hdef_dU
  subst hdef_Lf
  subst hdef_Lp
  subst hdef_Pdel
  subst hdef_Fdel
  subst hdef_s
  subst hdef_R
  subst hdef_Lb
  subst hdef_setup
  subst hdef_Dexpr
  exact core_p211w_top_j9 X C_pp G hG hCpp_pos hCp_pos hC_ge_Cp K5 X5 m t hm hodd ht B g' hX2 P1 P2 F hX16 hlog_small hconst_le hV_gt3 hmarginI hmarginDiff hmarginII hFmargin hX1 hXpos hlog_nonneg hlog_ge1 hXleZ hZhalf_gt_X P' A hApos Q Y qfun r1 r2 hP'props h2Q_lt hqrange hqAll_mem hqAll_pos p0 hp0prime hp0gtZ hp048 hp0m hMpos hMgt1 hpdu hA_le_X052 hPlog_bound_X hlogLf_le_X hp0log_bridge h2_le_X01 hFdel_size hA_dvd_M S hSsub hDH hrel hSsubP1 hFsub_bridge hSdel hFcopM hFdvdM hp0Fmod hp0PdvdM hs_high' hsRL_le_X3 Bfun hBsub hBcard hR_eq hsetup_Prime hsetup_Range hsetup_Card hsetup_Coll hsetup_Coprime hsetup_Disj hSpos f hrowgood hfinj hgood_bridge
