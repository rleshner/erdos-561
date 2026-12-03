module

public import Erdos561.Gap2.CaseII.Gap2CaseIINoTrigS1Three

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-! ### 2. Boundary (`w₀.u = 1`) Helpers -/

/-- For any trapped witness `w` with `w.u = 1`, `w.a'.length ≤ w.w_star` (otherwise placing
`w.K_star` on the Red side contradicts `h ∈ ctx.T`). -/
lemma bdry_a'_len_le_wstar {ctx : CaseIICtx} (hk0 : ctx.k = 0) {h : ℕ}
    (w : TrappedWitness ctx h) (hu1 : w.u = 1) : w.a'.length ≤ w.w_star := by
  by_contra hgt; push Not at hgt
  obtain ⟨x, hxS, c, hc, ha_eq, hb_eq, hx_u_eq, hy_v_eq, _, _⟩ := trappedWitness_to_UV w
  have hc0 : c = 0 := by omega
  have hkc0 : ctx.k - c = 0 := by omega
  have ha'_len : w.a'.length = countGe ctx.n 1 - (x + w.W₁) := by
    have h1 : countGe w.a' 1 = w.a'.length := by
      rw [countGe_eq_card_fin]
      have hall : Finset.univ.filter (fun i : Fin w.a'.length => 1 ≤ w.a'[i]) = Finset.univ :=
        Finset.filter_eq_self.mpr (fun i _ => w.ha'.2.1 _ (List.getElem_mem _))
      rw [hall, Finset.card_univ, Fintype.card_fin]
    have h2 : w.x_u = countGe w.a' 1 := by dsimp only [TrappedWitness.x_u]; rw [hu1]
    rw [← h1, ← h2, hx_u_eq, hu1, hc0, add_zero]
  have hy_pos : 1 ≤ w.y_v := by
    have := w.hyv_lo; dsimp only [TrappedWitness.y_v, TrappedWitness.b', TrappedWitness.W₂]; omega
  have hsum_W : w.W₁ + w.W₂ + w.w_star = (ctx.Ks.map (fun K => K.card / 2)).sum := by
    have hsum : ∑ K ∈ ctx.Ks.toFinset, K.card / 2 = (ctx.Ks.map (fun K => K.card / 2)).sum :=
      List.sum_toFinset _ ctx.hnd
    have her := Finset.add_sum_erase ctx.Ks.toFinset (fun K => K.card / 2) (List.mem_toFinset.mpr w.hK)
    have hsdiff := Finset.sum_sdiff w.hKs₁ (f := fun K => K.card / 2)
    dsimp only [TrappedWitness.W₁, TrappedWitness.W₂, TrappedWitness.w_star]; omega
  have hz_rest : x + w.W₁ ∈ ctx.S_rest w.K_star := by
    dsimp only [CaseIICtx.S_rest]
    refine (mem_finsetAdd_iff ..).mpr ⟨x, hxS, w.W₁, ?_, rfl⟩
    have hsub : w.Ks₁ ⊆ (ctx.Ks.erase w.K_star).toFinset := by
      intro K hK
      have ⟨hne, hmem⟩ := Finset.mem_erase.mp (w.hKs₁ hK)
      exact List.mem_toFinset.mpr ((ctx.hnd.mem_erase_iff).mpr ⟨hne, List.mem_toFinset.mp hmem⟩)
    exact mem_achievableSet_iff.mpr
      ⟨w.Ks₁, hsub, 0, Nat.zero_le _, by simp [TrappedWitness.W₁]⟩
  have hz' : x + w.W₁ + w.w_star ∈ ctx.S' :=
    (ctx.mem_S'_iff_S_rest w.hK _).mpr (Or.inr ⟨x + w.W₁, hz_rest, rfl⟩)
  have hΔ_eq : w.W₁ + w.W₂ + w.w_star + ctx.X.card = ctx.Δ := by
    dsimp only [CaseIICtx.Δ]; omega
  have hAn : x + w.W₁ + w.w_star < countGe ctx.n 1 := by omega
  have hBm : ctx.d + ctx.Δ - (x + w.W₁ + w.w_star) < countGe ctx.m w.v := by
    have : ctx.d + ctx.Δ - (x + w.W₁ + w.w_star) = ctx.d - x + w.W₂ + ctx.X.card := by
      have := ctx.hS x hxS; omega
    rw [this]; rw [hkc0, add_zero] at hy_v_eq; omega
  have hle := layerW_shiftFam_ge_of_UV (k := ctx.k) (h := h) ctx.hn ctx.hm ctx.hS' hz'
    (by have := w.hh_bounds; omega) le_rfl w.hv1 (by rw [hk0]; have := w.huv; omega) hAn hBm
  change _ ≤ layerW ctx.F' h at hle
  have ⟨hW_sub, hW_pos⟩ := w.hWh_sub_Δ
  have hx_eq : w.x_u = countGe ctx.n 1 - (x + w.W₁) := by rw [hx_u_eq, hu1, hc0, add_zero]
  have hy_eq : w.y_v = countGe ctx.m w.v - (ctx.d - x + w.W₂ + ctx.X.card) := by rw [hy_v_eq, hkc0, add_zero]
  have hW_eq : layerW ctx.F h - ctx.Δ = countGe ctx.n 1 + countGe ctx.m w.v - (ctx.d + ctx.Δ) - 1 := by
    have := ctx.hS x hxS; omega
  omega

/-- For a non-fitting `w.u = 1` trapped witness `w` at `h`, `s_red := w.w_star - starPackCap w.a' (2*w.w_star + 1)`
satisfies `countGe w.a' 2 ≤ 3 * s_red + 1` and gives a zero-offset surplus `s_red` at `h`. -/
lemma bdry_nonfit_zo_surp {ctx : CaseIICtx} (hk0 : ctx.k = 0) {h : ℕ} (w : TrappedWitness ctx h)
    (hu1 : w.u = 1) (hnotfit : w.K_star.card < excessSum w.a' + 2 * w.a'.length) :
    let s_red := w.w_star - starPackCap w.a' (2 * w.w_star + 1)
    countGe w.a' 2 ≤ 3 * s_red + 1 ∧
    layerW ctx.F h + s_red ≤ ctx.Δ + tauAB ctx.H 0 (h - 1) := by
  intro s_red
  have ⟨hh2, _⟩ := w.hh_bounds
  have ⟨hsub, hdef⟩ := w.hWh_sub_Δ
  have hKcard := w.hK_card
  have hv_eq : w.v = h := by have := w.huv; omega
  have ha'_le : w.a'.length ≤ w.w_star := bdry_a'_len_le_wstar hk0 w hu1
  have hx_len : w.x_u = w.a'.length := by
    dsimp only [TrappedWitness.x_u]; rw [hu1, countGe_eq_card_fin]
    have hall : Finset.univ.filter (fun i : Fin w.a'.length => 1 ≤ w.a'[i]) = Finset.univ :=
      Finset.filter_eq_self.mpr (fun i _ => w.ha'.2.1 _ (List.getElem_mem _))
    rw [hall, Finset.card_univ, Fintype.card_fin]
  have hy_eq : countGe w.b' h = w.y_v := by dsimp only [TrappedWitness.y_v]; rw [hv_eq]
  have hy_pos : 1 ≤ countGe w.b' h := by
    rw [hy_eq]; have := w.hyv_lo; dsimp only [TrappedWitness.y_v, TrappedWitness.b', TrappedWitness.W₂]; omega
  have hu43 := caseII_u43_m_obstruction_symm w.ha w.hb w.hArr w.hK w.hKs₁ hh2 hy_pos hnotfit
  change w.a'.length + countGe w.b' h ≤ starPackCap w.a' w.K_star.card + 1 + tauAB ctx.H 0 (h - 1) at hu43
  rw [hKcard] at hu43
  have hcap_le : starPackCap w.a' (2 * w.w_star + 1) ≤ w.w_star := starPackCap_le_half w.ha' w.w_star
  have h2t := starPackCap_two_tier_one_two w.ha' (2 * w.w_star + 1)
  have hlen_ge : countGe w.a' 2 ≤ w.a'.length := by
    rw [countGe_eq_card_fin]
    exact le_trans (Finset.card_filter_le _ _) (by simp)
  exact ⟨by omega, by omega⟩

/-- For any `w.u = 1` trapped witness `w` at `h` with `(2*w + 1 + b)/(h + 1) < w.y_v`,
`lemma43_split_pack_obstruction_smart_symm` at `t = 0` gives a zero-offset surplus `w - q_h` at `h`
(valid for BOTH fitting and non-fitting `w`!). -/
lemma bdry_y_gt_q_zo_surp {ctx : CaseIICtx} {h : ℕ}
    (w : TrappedWitness ctx h) (hu1 : w.u = 1)
    (hy_gt : (2 * w.w_star + 1 + w.b_star) / (h + 1) < w.y_v) :
    layerW ctx.F h + (w.w_star - (2 * w.w_star + 1 + w.b_star) / (h + 1)) ≤
      ctx.Δ + tauAB ctx.H 0 (h - 1) := by
  have ⟨hh2, _⟩ := w.hh_bounds
  have ⟨hsub, _⟩ := w.hWh_sub_Δ
  have hKcard := w.hK_card
  have hv_eq : w.v = h := by have := w.huv; omega
  have hcap_eq : noTrigBCap w.b_star w.u w.v = w.b_star := by
    unfold noTrigBCap; rw [if_neg (by omega)]
  have hx_pos : 0 < countGe (w.a.drop (∑ K ∈ w.Ks₁, K.card / 2)) w.u := by
    have := w.hxu_lo; dsimp only [TrappedWitness.x_u, TrappedWitness.a', TrappedWitness.W₁] at *; omega
  have hcap_le : starPackCapGe w.b' w.v (w.K_star.card - 0 + (noTrigBCap w.b_star w.u w.v - 0)) ≤
      (2 * w.w_star + 1 + w.b_star) / (h + 1) := by
    rw [Nat.sub_zero, Nat.sub_zero, hKcard, hcap_eq, hv_eq]
    exact starPackCapGe_le_div w.b' h (2 * w.w_star + 1 + w.b_star)
  have hobs := lemma43_split_pack_obstruction_smart_symm w.ha w.hb w.hArr w.hK w.hKs₁
    w.hbstar_deg (by omega : 1 ≤ w.u) (by omega : 2 ≤ w.v) (Nat.zero_le _)
    (lt_of_le_of_lt hcap_le (by simpa [TrappedWitness.y_v, TrappedWitness.b', TrappedWitness.W₂] using hy_gt))
    hx_pos
  change w.x_u + w.y_v ≤ starPackCapGe w.b' w.v (w.K_star.card - 0 + (noTrigBCap w.b_star w.u w.v - 0)) +
    0 + 1 + tauAB ctx.H (w.u - 1) (w.v - 1) at hobs
  have hKb := ctx.hK_bounds w.hK
  have hq_le : (2 * w.w_star + 1 + w.b_star) / (h + 1) ≤ w.w_star := by
    have hlt := gap2Q_lt_w (w := w.w_star) (bstar := w.b_star) hKb.2.2.1
      (by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega) hh2
    unfold gap2Q at hlt; omega
  have htau_eq : tauAB ctx.H (w.u - 1) (w.v - 1) = tauAB ctx.H 0 (h - 1) := by rw [hu1, hv_eq]
  rw [htau_eq] at hobs
  omega

/-- For ANY trapped witness `w` (`ctx.k = 0`), `w.x_u ≤ w.w_star ∧ w.y_v ≤ w.w_star`
(otherwise placing `w.K_star` on the Red or Blue side achieves `layerW F' h ≥ layerW F h - Δ`,
contradicting `h ∈ ctx.T`). -/
lemma trappedWitness_xy_le_wstar {ctx : CaseIICtx} (hk0 : ctx.k = 0) {h : ℕ}
    (w : TrappedWitness ctx h) : w.x_u ≤ w.w_star ∧ w.y_v ≤ w.w_star := by
  obtain ⟨x, hxS, c, hc, _, _, hx_u_eq, hy_v_eq, _, _⟩ := trappedWitness_to_UV w
  have hc0 : c = 0 := by omega
  have hkc0 : ctx.k - c = 0 := by omega
  have hx_eq : w.x_u = countGe ctx.n w.u - (x + w.W₁) := by rw [hx_u_eq, hc0, add_zero]
  have hy_eq : w.y_v = countGe ctx.m w.v - (ctx.d - x + w.W₂ + ctx.X.card) := by rw [hy_v_eq, hkc0, add_zero]
  have hx_pos : 1 ≤ w.x_u := by
    have := w.hxu_lo; dsimp only [TrappedWitness.x_u, TrappedWitness.a', TrappedWitness.W₁]; omega
  have hy_pos : 1 ≤ w.y_v := by
    have := w.hyv_lo; dsimp only [TrappedWitness.y_v, TrappedWitness.b', TrappedWitness.W₂]; omega
  have hsum_W : w.W₁ + w.W₂ + w.w_star = (ctx.Ks.map (fun K => K.card / 2)).sum := by
    have hsum : ∑ K ∈ ctx.Ks.toFinset, K.card / 2 = (ctx.Ks.map (fun K => K.card / 2)).sum :=
      List.sum_toFinset _ ctx.hnd
    have her := Finset.add_sum_erase ctx.Ks.toFinset (fun K => K.card / 2) (List.mem_toFinset.mpr w.hK)
    have hsdiff := Finset.sum_sdiff w.hKs₁ (f := fun K => K.card / 2)
    dsimp only [TrappedWitness.W₁, TrappedWitness.W₂, TrappedWitness.w_star]; omega
  have hΔ_eq : w.W₁ + w.W₂ + w.w_star + ctx.X.card = ctx.Δ := by
    dsimp only [CaseIICtx.Δ]; omega
  have hz_rest : x + w.W₁ ∈ ctx.S_rest w.K_star := by
    dsimp only [CaseIICtx.S_rest]
    refine (mem_finsetAdd_iff ..).mpr ⟨x, hxS, w.W₁, ?_, rfl⟩
    have hsub : w.Ks₁ ⊆ (ctx.Ks.erase w.K_star).toFinset := by
      intro K hK
      have ⟨hne, hmem⟩ := Finset.mem_erase.mp (w.hKs₁ hK)
      exact List.mem_toFinset.mpr ((ctx.hnd.mem_erase_iff).mpr ⟨hne, List.mem_toFinset.mp hmem⟩)
    exact mem_achievableSet_iff.mpr ⟨w.Ks₁, hsub, 0, Nat.zero_le _, by simp [TrappedWitness.W₁]⟩
  have ⟨hW_sub, hW_pos⟩ := w.hWh_sub_Δ
  have hxS_le := ctx.hS x hxS
  have hW_eq : layerW ctx.F h - ctx.Δ = countGe ctx.n w.u + countGe ctx.m w.v - (ctx.d + ctx.Δ) - 1 := by omega
  constructor
  · by_contra hgt; push Not at hgt
    have hz' : x + w.W₁ + w.w_star ∈ ctx.S' :=
      (ctx.mem_S'_iff_S_rest w.hK _).mpr (Or.inr ⟨x + w.W₁, hz_rest, rfl⟩)
    have hAn : x + w.W₁ + w.w_star < countGe ctx.n w.u := by omega
    have hBm : ctx.d + ctx.Δ - (x + w.W₁ + w.w_star) < countGe ctx.m w.v := by omega
    have hle := layerW_shiftFam_ge_of_UV (k := ctx.k) (h := h) ctx.hn ctx.hm ctx.hS' hz'
      (by have := w.hh_bounds; omega) w.hu1 w.hv1 (by rw [hk0]; have := w.huv; omega) hAn hBm
    change _ ≤ layerW ctx.F' h at hle
    omega
  · by_contra hgt; push Not at hgt
    have hz' : x + w.W₁ ∈ ctx.S' :=
      (ctx.mem_S'_iff_S_rest w.hK _).mpr (Or.inl hz_rest)
    have hAn : x + w.W₁ < countGe ctx.n w.u := by omega
    have hBm : ctx.d + ctx.Δ - (x + w.W₁) < countGe ctx.m w.v := by omega
    have hle := layerW_shiftFam_ge_of_UV (k := ctx.k) (h := h) ctx.hn ctx.hm ctx.hS' hz'
      (by have := w.hh_bounds; omega) w.hu1 w.hv1 (by rw [hk0]; have := w.huv; omega) hAn hBm
    change _ ≤ layerW ctx.F' h at hle
    omega

/-! ### 3. Case 1 of Case B2: Interior `IsNoTrigBounded` (`¬ EE`) at `h_min ≥ 3` -/

/-- Closes Case B2 (`h_min < s₁`) whenever `h_min` has an `IsNoTrigBounded` witness `w₀`
(with `¬ (Even (w₀.u - 1) ∧ Even (w₀.v - 1))`). -/
theorem noTrig_close_zo_prefix_interior_NT (ctx : CaseIICtx) (htop : CaseIITopData ctx)
    (hnoFB : ¬ HasFitBdry ctx)
    (hallNT : ∀ h ∈ ctx.T, ¬ IsZOCovered ctx h → ∃ w : TrappedWitness ctx h, IsNoTrigBounded w)
    {h_min s₁ start : ℕ} (hs₁_gt : h_min < s₁) (hs₁_D : s₁ ≤ ctx.D)
    (hlow : ∀ h ∈ Finset.Icc 1 (h_min - 1), layerW ctx.F h ≤ ctx.Δ + layerW ctx.F' h)
    (hzo_pref : ∀ h ∈ Finset.Icc start (s₁ - 1), IsZOCovered ctx h)
    (hs₁_notZO : ¬ IsZOCovered ctx s₁)
    (w₀ : TrappedWitness ctx h_min) (hNT₀ : IsNoTrigBounded w₀)
    (hnotEE : ¬ (Even (w₀.u - 1) ∧ Even (w₀.v - 1)))
    (hs1_3_4_cross : h_min = 3 → s₁ = 4 →
      (∀ h ∈ Finset.Icc 1 2, layerW ctx.F h ≤ ctx.Δ + layerW ctx.F' h) →
      ∀ (w₁' : TrappedWitness ctx 3), IsNoTrigBounded w₁' →
      ∀ (w₂' : TrappedWitness ctx 4), IsNoTrigBounded w₂' →
      ((w₂'.u = 2 ∧ w₂'.v = 3 ∧ (2 * w₁'.w_star + 1 + w₁'.b_star) / 4 < countGe w₁'.b' 3) ∨
        (w₂'.u = 3 ∧ w₂'.v = 2 ∧ (2 * w₁'.w_star + 1 + w₁'.b_star) / 4 < countGe w₁'.a' 3)) →
      ctx.Goal)
    (hs1_3_ge5_ge3 : h_min = 3 → 5 ≤ s₁ →
      (∀ h ∈ Finset.Icc 1 2, layerW ctx.F h ≤ ctx.Δ + layerW ctx.F' h) →
      (∀ h ∈ Finset.Icc 4 (s₁ - 1), IsZOCovered ctx h) →
      ∀ (w₁' : TrappedWitness ctx 3), IsNoTrigBounded w₁' →
      ∀ (w₂' : TrappedWitness ctx s₁), IsNoTrigBounded w₂' →
      (3 ≤ w₂'.u ∧ 3 ≤ w₂'.v) → ctx.Goal)
    (hs1_4_untrap : h_min = 4 → 5 ≤ s₁ → s₁ ∉ ctx.T →
      (∀ h ∈ Finset.Icc 1 3, layerW ctx.F h ≤ ctx.Δ + layerW ctx.F' h) →
      (∀ h ∈ Finset.Icc 5 (s₁ - 1), IsZOCovered ctx h) →
      ∀ (w₁' : TrappedWitness ctx 4), IsNoTrigBounded w₁' →
      1 ≤ w₁'.b_star → (∀ h ∈ Finset.Icc (s₁ + 1) ctx.D, IsZOCovered ctx h) → ctx.Goal)
    (hstart : start ≤ h_min + 1 := by omega) : ctx.Goal := by
  have hu2 := hNT₀.1; have hv2 := hNT₀.2.1; have huv := w₀.huv
  have hh3 : 3 ≤ h_min := by omega
  have hzo_mid : ∀ h ∈ Finset.Icc (h_min + 1) (s₁ - 1), IsZOCovered ctx h := fun h hh =>
    hzo_pref h (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩)
  by_cases hge6 : 6 ≤ h_min
  · obtain ⟨M, rfl⟩ : ∃ M, h_min = M + 1 := ⟨h_min - 1, by omega⟩
    exact noTrig_close_ge6_at_M1_noEE ctx htop hnoFB (M := M) (s₂ := s₁)
      (by omega) (by omega) hs₁_D (by simpa using hlow) hzo_mid w₀ hNT₀ hnotEE
  · by_cases h5 : h_min = 5
    · subst h5
      exact noTrig_close_s1_5_noEE ctx htop hallNT hlow w₀ hNT₀ hnotEE (by omega) hs₁_D hzo_mid
    · by_cases h4 : h_min = 4
      · subst h4
        by_cases hs₁_T : s₁ ∈ ctx.T
        · obtain ⟨w₁, hNT₁⟩ := hallNT s₁ hs₁_T hs₁_notZO
          exact noTrig_close_s1_4_trapped_s2 ctx htop hallNT hlow w₀ hNT₀ (by omega) hs₁_D hzo_mid w₁ hNT₁
        · exact noTrig_close_s1_4_untrapped_s2 ctx htop hallNT hlow w₀ hNT₀ (by omega) hs₁_D hzo_mid
            hs₁_T hs₁_notZO (fun hb1 hhi => hs1_4_untrap rfl (by omega) hs₁_T hlow hzo_mid w₀ hNT₀ hb1 hhi)
      · have h3 : h_min = 3 := by omega
        subst h3
        have hs₁_T : s₁ ∈ ctx.T := u_le2_v_le2_all_bad_trapped htop.hk0 w₀ (by omega) (by omega)
          (Finset.mem_Icc.mpr ⟨by omega, hs₁_D⟩) hs₁_notZO
        obtain ⟨w₁, hNT₁⟩ := hallNT s₁ hs₁_T hs₁_notZO
        by_cases hs1_4 : s₁ = 4
        · subst hs1_4
          have huv1 := w₁.huv; have hu1_2 := hNT₁.1; have hv1_2 := hNT₁.2.1
          by_cases hu2eq : w₁.u = 2
          · have hv3eq : w₁.v = 3 := by omega
            by_cases htrig : (2 * w₀.w_star + 1 + w₀.b_star) / 4 < countGe w₀.b' 3
            · exact hs1_3_4_cross rfl rfl hlow w₀ hNT₀ w₁ hNT₁ (Or.inl ⟨hu2eq, hv3eq, htrig⟩)
            · exact noTrig_close_s1_3_s2_4_no_cross_rem ctx htop hallNT hlow w₀ hNT₀ w₁ hNT₁
                (Or.inl ⟨hu2eq, hv3eq, by omega⟩)
          · have hu3eq : w₁.u = 3 := by omega
            have hv2eq : w₁.v = 2 := by omega
            by_cases htrig : (2 * w₀.w_star + 1 + w₀.b_star) / 4 < countGe w₀.a' 3
            · exact hs1_3_4_cross rfl rfl hlow w₀ hNT₀ w₁ hNT₁ (Or.inr ⟨hu3eq, hv2eq, htrig⟩)
            · exact noTrig_close_s1_3_s2_4_no_cross_rem ctx htop hallNT hlow w₀ hNT₀ w₁ hNT₁
                (Or.inr ⟨hu3eq, hv2eq, by omega⟩)
        · have hs1_5 : 5 ≤ s₁ := by omega
          by_cases h33 : 3 ≤ w₁.u ∧ 3 ≤ w₁.v
          · exact hs1_3_ge5_ge3 rfl hs1_5 hlow hzo_mid w₀ hNT₀ w₁ hNT₁ h33
          · have hu2_or_v2 : w₁.u = 2 ∨ w₁.v = 2 := by have := hNT₁.1; have := hNT₁.2.1; omega
            exact noTrig_close_s1_3_s2_ge5_u2_rem ctx htop hallNT hlow w₀ hNT₀ hs1_5 hs₁_D hzo_mid
              w₁ hNT₁ hu2_or_v2

/-! ### 4. Cross-Layer Multi-Smart Packing on a Witness `w₀` -/

/-- Applies `lemma43_multi_smart` / `lemma43_multi_smart_symm` to `(w₀.a, w₀.b)` at any interior
pair `(u₁, v₁)` (`2 ≤ u₁, 2 ≤ v₁, u₁ + v₁ = s₁ + 1`) satisfying the cross-layer count bound
`E_{s₁} + w₀.w_star + 1 ≤ countGe w₀.a' u₁ + countGe w₀.b' v₁`. -/
lemma witness_cross_multi_smart_at {ctx : CaseIICtx} (htop : CaseIITopData ctx) {h₀ s₁ u₁ v₁ : ℕ}
    (w₀ : TrappedWitness ctx h₀) (hu₁ : 2 ≤ u₁) (hv₁ : 2 ≤ v₁)
    (hE_le : layerW ctx.F s₁ - ctx.Δ + w₀.w_star + 1 ≤ countGe w₀.a' u₁ + countGe w₀.b' v₁)
    (hbase : layerW ctx.F s₁ ≤ ctx.Δ + tauAB ctx.H (u₁ - 1) (v₁ - 1))
    (hxa : 1 ≤ countGe w₀.a' u₁) (hyb : 1 ≤ countGe w₀.b' v₁) :
    ∃ G_R G_B : ℕ,
      (w₀.b_star = 0 ∨ w₀.b_star ≤ 6 * (G_R + G_B) + 1) ∧
      (∀ t, t ≤ 2 * w₀.w_star + 1 → t < countGe w₀.b' v₁ + G_B →
        (2 * w₀.w_star + 1 - t + (w₀.b_star - t)) / (u₁ + 1) < countGe w₀.a' u₁ + G_R →
        layerW ctx.F s₁ + (w₀.w_star + G_R + G_B -
          (2 * w₀.w_star + 1 - t + (w₀.b_star - t)) / (u₁ + 1) - t) ≤
          ctx.Δ + tauAB ctx.H (u₁ - 1) (v₁ - 1)) ∧
      (∀ t, t ≤ 2 * w₀.w_star + 1 → t < countGe w₀.a' u₁ + G_R →
        (2 * w₀.w_star + 1 - t + (w₀.b_star - t)) / (v₁ + 1) < countGe w₀.b' v₁ + G_B →
        layerW ctx.F s₁ + (w₀.w_star + G_R + G_B -
          (2 * w₀.w_star + 1 - t + (w₀.b_star - t)) / (v₁ + 1) - t) ≤
          ctx.Δ + tauAB ctx.H (u₁ - 1) (v₁ - 1)) := by
  have hKcard := w₀.hK_card
  have hcap_le : noTrigBCap w₀.b_star u₁ v₁ ≤ w₀.b_star := by unfold noTrigBCap; split_ifs <;> omega
  have hbf : ∀ K ∈ ctx.Ks, ∑ x ∈ K, (delIntEdgesList ctx.G ctx.Ks).degree x ≤ bdryDef ctx.G ctx.D K :=
    fun K hKm => sum_degree_delIntEdgesList_le_bdryDef hKm (ctx.hcomp K hKm)
  by_cases hKs2 : 2 ≤ ctx.Ks.length
  · let Ks₂ := (ctx.Ks.toFinset.erase w₀.K_star) \ w₀.Ks₁
    let Q₁ := ∑ K ∈ w₀.Ks₁, (K.card + bdryDef ctx.G ctx.D K) / (u₁ + 1)
    let Q₂ := ∑ K ∈ Ks₂, (K.card + bdryDef ctx.G ctx.D K) / (v₁ + 1)
    have hQ_le_w : ∀ K ∈ ctx.Ks, ∀ d, 2 ≤ d → (K.card + bdryDef ctx.G ctx.D K) / (d + 1) ≤ K.card / 2 := by
      intro K hKm d hd
      have hKb := ctx.hK_bounds hKm; have hodd := ctx.hodd K hKm
      have h1 : (K.card + bdryDef ctx.G ctx.D K) / (d + 1) ≤ (2 * (K.card / 2) + 1 + bdryDef ctx.G ctx.D K) / 3 := by
        rw [← hodd]; exact Nat.div_le_div_left (by omega) (by omega)
      have h3 := Nat.mul_div_le (2 * (K.card / 2) + 1 + bdryDef ctx.G ctx.D K) 3
      omega
    have hQ₁_le : Q₁ ≤ w₀.W₁ := Finset.sum_le_sum (fun K hK =>
      hQ_le_w K (List.mem_toFinset.mp (Finset.mem_of_mem_erase (w₀.hKs₁ hK))) u₁ hu₁)
    have hQ₂_le : Q₂ ≤ w₀.W₂ := Finset.sum_le_sum (fun K hK =>
      hQ_le_w K (List.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hK).1)) v₁ hv₁)
    let G_R := w₀.W₁ - Q₁
    let G_B := w₀.W₂ - Q₂
    have hb_G : w₀.b_star ≤ 6 * (G_R + G_B) + 1 := by
      have hcard_er : 1 ≤ (ctx.Ks.toFinset.erase w₀.K_star).card := by
        rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr w₀.hK), List.toFinset_card_of_nodup ctx.hnd]; omega
      obtain ⟨K₂, hK₂e⟩ := Finset.card_pos.mp (by omega : 0 < (ctx.Ks.toFinset.erase w₀.K_star).card)
      have hK₂m : K₂ ∈ ctx.Ks := List.mem_toFinset.mp (Finset.mem_of_mem_erase hK₂e)
      have hKb1 := ctx.hK_bounds w₀.hK; have hKb2 := ctx.hK_bounds hK₂m
      have hodd2 := ctx.hodd K₂ hK₂m
      have hwb := (w_sub_q2_of_b ctx.hD5 hKb1.1 hKb2.2.2.2 hKb2.1).2
      have hgap : K₂.card / 2 - (2 * (K₂.card / 2) + 1 + bdryDef ctx.G ctx.D K₂) / 3 ≤ G_R + G_B := by
        by_cases hK₂1 : K₂ ∈ w₀.Ks₁
        · have he1 := Finset.add_sum_erase w₀.Ks₁ (fun K => K.card / 2) hK₂1
          have he2 := Finset.add_sum_erase w₀.Ks₁ (fun K => (K.card + bdryDef ctx.G ctx.D K) / (u₁ + 1)) hK₂1
          have hrest := Finset.sum_le_sum (s := w₀.Ks₁.erase K₂)
            (f := fun K => (K.card + bdryDef ctx.G ctx.D K) / (u₁ + 1)) (g := fun K => K.card / 2)
            (fun K hK => hQ_le_w K (List.mem_toFinset.mp (Finset.mem_of_mem_erase (w₀.hKs₁ (Finset.mem_of_mem_erase hK)))) u₁ hu₁)
          have hdiv : (K₂.card + bdryDef ctx.G ctx.D K₂) / (u₁ + 1) ≤
              (2 * (K₂.card / 2) + 1 + bdryDef ctx.G ctx.D K₂) / 3 := by
            rw [← hodd2]; exact Nat.div_le_div_left (by omega) (by omega)
          dsimp only [G_R, TrappedWitness.W₁, Q₁]; omega
        · have hK₂2 : K₂ ∈ Ks₂ := Finset.mem_sdiff.mpr ⟨hK₂e, hK₂1⟩
          have he1 := Finset.add_sum_erase Ks₂ (fun K => K.card / 2) hK₂2
          have he2 := Finset.add_sum_erase Ks₂ (fun K => (K.card + bdryDef ctx.G ctx.D K) / (v₁ + 1)) hK₂2
          have hrest := Finset.sum_le_sum (s := Ks₂.erase K₂)
            (f := fun K => (K.card + bdryDef ctx.G ctx.D K) / (v₁ + 1)) (g := fun K => K.card / 2)
            (fun K hK => hQ_le_w K (List.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hK)).1)) v₁ hv₁)
          have hdiv : (K₂.card + bdryDef ctx.G ctx.D K₂) / (v₁ + 1) ≤
              (2 * (K₂.card / 2) + 1 + bdryDef ctx.G ctx.D K₂) / 3 := by
            rw [← hodd2]; exact Nat.div_le_div_left (by omega) (by omega)
          dsimp only [G_B, TrappedWitness.W₂, Q₂, Ks₂] at he1 he2 hrest ⊢; omega
      dsimp only [TrappedWitness.b_star] at *; omega
    have hca : countGe w₀.a u₁ = w₀.W₁ + countGe w₀.a' u₁ := by
      have h1 := ns_countGe_drop_antitone w₀.ha.2.2 w₀.W₁ u₁
      change countGe w₀.a' u₁ = countGe w₀.a u₁ - w₀.W₁ at h1; omega
    have hcb : countGe w₀.b v₁ = w₀.W₂ + ctx.X.card + countGe w₀.b' v₁ := by
      have h1 := ns_countGe_drop_antitone w₀.hb.2.2 (w₀.W₂ + ctx.X.card) v₁
      change countGe w₀.b' v₁ = countGe w₀.b v₁ - (w₀.W₂ + ctx.X.card) at h1; omega
    have hcbX : countGe (w₀.b.drop ctx.X.card) v₁ = w₀.W₂ + countGe w₀.b' v₁ := by
      have h1 := ns_countGe_drop_antitone w₀.hb.2.2 ctx.X.card v₁; omega
    refine ⟨G_R, G_B, Or.inr hb_G, ?_, ?_⟩
    · intro t ht1 ht2 ht3
      have hcap_div : starPackCapGe w₀.a u₁ (w₀.K_star.card - t + (noTrigBCap w₀.b_star u₁ v₁ - t)) ≤
          (2 * w₀.w_star + 1 - t + (w₀.b_star - t)) / (u₁ + 1) := by
        calc starPackCapGe w₀.a u₁ (w₀.K_star.card - t + (noTrigBCap w₀.b_star u₁ v₁ - t))
            ≤ (w₀.K_star.card - t + (noTrigBCap w₀.b_star u₁ v₁ - t)) / (u₁ + 1) :=
              starPackCapGe_le_div _ _ _
          _ ≤ (2 * w₀.w_star + 1 - t + (w₀.b_star - t)) / (u₁ + 1) := by
              rw [hKcard]; exact Nat.div_le_div_right (by omega)
      have hobs := lemma43_multi_smart (X := ctx.X) (u := u₁) (v := v₁) (t := t) w₀.ha w₀.hb w₀.hArr ctx.hdisj
        w₀.hK w₀.hKs₁ hbf hu₁ (by omega) (by omega)
        (by
          change starPackCapGe w₀.a u₁ (w₀.K_star.card - t + (noTrigBCap w₀.b_star u₁ v₁ - t)) + Q₁ < countGe w₀.a u₁
          have hG1 : Q₁ + G_R = w₀.W₁ := by dsimp only [G_R]; omega
          omega)
        (by
          change Q₂ + ctx.X.card + t < countGe w₀.b v₁
          have hG2 : Q₂ + G_B = w₀.W₂ := by dsimp only [G_B]; omega
          omega)
      change countGe w₀.a u₁ + countGe w₀.b v₁ ≤
        starPackCapGe w₀.a u₁ (w₀.K_star.card - t + (noTrigBCap w₀.b_star u₁ v₁ - t)) +
        Q₁ + Q₂ + ctx.X.card + t + 1 + tauAB ctx.H (u₁ - 1) (v₁ - 1) at hobs
      omega
    · intro t ht1 ht2 ht3
      have hcap_div : starPackCapGe (w₀.b.drop ctx.X.card) v₁
          (w₀.K_star.card - t + (noTrigBCap w₀.b_star u₁ v₁ - t)) ≤
          (2 * w₀.w_star + 1 - t + (w₀.b_star - t)) / (v₁ + 1) := by
        calc starPackCapGe (w₀.b.drop ctx.X.card) v₁
              (w₀.K_star.card - t + (noTrigBCap w₀.b_star u₁ v₁ - t))
            ≤ (w₀.K_star.card - t + (noTrigBCap w₀.b_star u₁ v₁ - t)) / (v₁ + 1) :=
              starPackCapGe_le_div _ _ _
          _ ≤ (2 * w₀.w_star + 1 - t + (w₀.b_star - t)) / (v₁ + 1) := by
              rw [hKcard]; exact Nat.div_le_div_right (by omega)
      have hobs := lemma43_multi_smart_symm (X := ctx.X) (u := u₁) (v := v₁) (t := t) w₀.ha w₀.hb w₀.hArr ctx.hdisj
        w₀.hK w₀.hKs₁ hbf (by omega) hv₁ (by omega)
        (by
          change starPackCapGe (w₀.b.drop ctx.X.card) v₁ (w₀.K_star.card - t + (noTrigBCap w₀.b_star u₁ v₁ - t)) + Q₂ <
            countGe (w₀.b.drop ctx.X.card) v₁
          have hG2 : Q₂ + G_B = w₀.W₂ := by dsimp only [G_B]; omega
          omega)
        (by
          change Q₁ + t < countGe w₀.a u₁
          have hG1 : Q₁ + G_R = w₀.W₁ := by dsimp only [G_R]; omega
          omega)
      change countGe w₀.a u₁ + countGe (w₀.b.drop ctx.X.card) v₁ ≤
        starPackCapGe (w₀.b.drop ctx.X.card) v₁ (w₀.K_star.card - t + (noTrigBCap w₀.b_star u₁ v₁ - t)) +
        Q₁ + Q₂ + t + 1 + tauAB ctx.H (u₁ - 1) (v₁ - 1) at hobs
      omega
  · have hb0 : w₀.b_star = 0 := by
      by_contra hne
      have hpos : 1 ≤ (ctx.Ks.map (bdryDef ctx.G ctx.D)).sum :=
        le_trans (by dsimp only [TrappedWitness.b_star] at hne; omega)
          (List.le_sum_of_mem (List.mem_map_of_mem w₀.hK))
      exact hKs2 (htop.hb_pos_Ks2 hpos)
    refine ⟨0, 0, Or.inl hb0, ?_, ?_⟩
    · intro t ht1 ht2 ht3
      have hcap_div : starPackCapGe w₀.a' u₁ (w₀.K_star.card - t + (noTrigBCap w₀.b_star u₁ v₁ - t)) ≤
          (2 * w₀.w_star + 1 - t + (w₀.b_star - t)) / (u₁ + 1) := by
        calc starPackCapGe w₀.a' u₁ (w₀.K_star.card - t + (noTrigBCap w₀.b_star u₁ v₁ - t))
            ≤ (w₀.K_star.card - t + (noTrigBCap w₀.b_star u₁ v₁ - t)) / (u₁ + 1) :=
              starPackCapGe_le_div _ _ _
          _ ≤ (2 * w₀.w_star + 1 - t + (w₀.b_star - t)) / (u₁ + 1) := by
              rw [hKcard]; exact Nat.div_le_div_right (by omega)
      have hobs := lemma43_split_pack_obstruction_smart (X := ctx.X) (u := u₁) (v := v₁) (t := t) w₀.ha w₀.hb
        w₀.hArr w₀.hK w₀.hKs₁ w₀.hbstar_deg hu₁ (by omega) (by omega)
        (by
          have h1 : starPackCapGe w₀.a' u₁ (w₀.K_star.card - t + (noTrigBCap w₀.b_star u₁ v₁ - t)) < countGe w₀.a' u₁ :=
            lt_of_le_of_lt hcap_div (by omega)
          simpa only [TrappedWitness.a', TrappedWitness.W₁] using h1)
        (by simpa only [TrappedWitness.b', TrappedWitness.W₂] using (by omega : t < countGe w₀.b' v₁))
      change countGe w₀.a' u₁ + countGe w₀.b' v₁ ≤
        starPackCapGe w₀.a' u₁ (w₀.K_star.card - t + (noTrigBCap w₀.b_star u₁ v₁ - t)) +
        t + 1 + tauAB ctx.H (u₁ - 1) (v₁ - 1) at hobs
      omega
    · intro t ht1 ht2 ht3
      have hcap_div : starPackCapGe w₀.b' v₁ (w₀.K_star.card - t + (noTrigBCap w₀.b_star u₁ v₁ - t)) ≤
          (2 * w₀.w_star + 1 - t + (w₀.b_star - t)) / (v₁ + 1) := by
        calc starPackCapGe w₀.b' v₁ (w₀.K_star.card - t + (noTrigBCap w₀.b_star u₁ v₁ - t))
            ≤ (w₀.K_star.card - t + (noTrigBCap w₀.b_star u₁ v₁ - t)) / (v₁ + 1) :=
              starPackCapGe_le_div _ _ _
          _ ≤ (2 * w₀.w_star + 1 - t + (w₀.b_star - t)) / (v₁ + 1) := by
              rw [hKcard]; exact Nat.div_le_div_right (by omega)
      have hobs := lemma43_split_pack_obstruction_smart_symm (X := ctx.X) (u := u₁) (v := v₁) (t := t) w₀.ha w₀.hb
        w₀.hArr w₀.hK w₀.hKs₁ w₀.hbstar_deg (by omega) hv₁ (by omega)
        (by
          have h1 : starPackCapGe w₀.b' v₁ (w₀.K_star.card - t + (noTrigBCap w₀.b_star u₁ v₁ - t)) < countGe w₀.b' v₁ :=
            lt_of_le_of_lt hcap_div (by omega)
          simpa only [TrappedWitness.b', TrappedWitness.W₂] using h1)
        (by simpa only [TrappedWitness.a', TrappedWitness.W₁] using (by omega : t < countGe w₀.a' u₁))
      change countGe w₀.a' u₁ + countGe w₀.b' v₁ ≤
        starPackCapGe w₀.b' v₁ (w₀.K_star.card - t + (noTrigBCap w₀.b_star u₁ v₁ - t)) +
        t + 1 + tauAB ctx.H (u₁ - 1) (v₁ - 1) at hobs
      omega

/-! ### 5. Boundary (`w₀.u = 1`) Case B2 Closures (`h_min ≥ 4` and `h_min = 3`) -/

/-- Pure `ℕ` helper for `h_min ≥ 4`, `w₀.u = 1`, `q_{h_min} < w₀.y_v`, `s₁ ≥ 5` with `w₁.w_star ≤ w₀.w_star`:
`E₅(w₁, b₁) ≤ w₀ - q₄(w₀, b₀) + bon` (even with `G = 0`, `bon ≥ 1`!). -/
private lemma b2_hge4_ygt_arith {w₀ b₀ w₁ b₁ bon : ℕ}
    (_hw₀ : 3 ≤ w₀) (hb₀ : 3 * b₀ < 2 * w₀) (hw₁ : w₁ ≤ w₀) (hb₁ : 3 * b₁ < 2 * w₀)
    (hbon1 : 1 ≤ bon) :
    (2 * w₁ + 1 + b₁) / 3 + (2 * w₁ + 1 + b₁) / 5 - 1 - w₁ ≤
      (w₀ - (2 * w₀ + 1 + b₀) / 5) + bon := by
  have h3 := Nat.mul_div_le (2 * w₁ + 1 + b₁) 3
  have h5 := Nat.mul_div_le (2 * w₁ + 1 + b₁) 5
  have h50 := Nat.mul_div_le (2 * w₀ + 1 + b₀) 5
  omega

/-- Pure `ℕ` helper for `h_min ≥ 4`, `w₀.u = 1`, `q_{h_min} < w₀.y_v`, `s₁ ≥ 5`, `3 ≤ w₁.u, 3 ≤ w₁.v`:
`2 * q₃(w₁, b₁) - 1 - w₁ ≤ w₀ - q₄(w₀, b₀) + bon`. -/
private lemma b2_hge4_ygt_33_arith {w₀ b₀ w₁ b₁ bon : ℕ}
    (_hw₀ : 3 ≤ w₀) (hb₀ : 3 * b₀ < 2 * w₀) (_hw₁ : w₁ ≤ w₀) (hb₁ : 3 * b₁ < 2 * w₀)
    (hbon1 : 1 ≤ bon) :
    (2 * w₁ + 1 + b₁) / 4 + (2 * w₁ + 1 + b₁) / 4 - 1 - w₁ ≤
      (w₀ - (2 * w₀ + 1 + b₀) / 5) + bon := by
  have h4 := Nat.mul_div_le (2 * w₁ + 1 + b₁) 4
  have h50 := Nat.mul_div_le (2 * w₀ + 1 + b₀) 5
  omega

/-- Pure `ℕ` helper for `h_min ≥ 5`, `w₀.u = 1`, `w₀.y_v ≤ q_{h_min}` when `w₀` is cross-triggered
at `u₁ ≥ 3`: `q₅ ≤ (w + G - q₃) + bon`. -/
private lemma b2_hge5_yle_cross_trig_ge3 {w b G bon : ℕ}
    (_hw : 3 ≤ w) (hb : 3 * b < 2 * w) (hbon1 : 1 ≤ bon) (hG : b = 0 ∨ b ≤ 6 * G + 1) :
    (2 * w + 1 + b) / 6 ≤ (w + G - (2 * w + 1 + b) / 4) + bon := by
  have h4 := Nat.mul_div_le (2 * w + 1 + b) 4
  have h6 := Nat.mul_div_le (2 * w + 1 + b) 6
  rcases hG with rfl | hG <;> omega

/-- Prefix and suffix choose their offsets independently. All certified surpluses add. -/
lemma trig_close_skip_one_prefix_surplus (ctx : CaseIICtx) {M s : ℕ}
    (hM1 : 1 ≤ M) (hMs : M + 1 ≤ s) (hsD : s ≤ ctx.D)
    (hlow : ∀ h ∈ Finset.Icc 1 M, layerW ctx.F h ≤ ctx.Δ + layerW ctx.F' h)
    (mid tail : ℕ → ℕ)
    (hmid : ∀ h ∈ Finset.Icc (M + 1) (s - 1), ∃ α β, α + β = h - 1 ∧
      (α = 0 ∨ β = 0 ∨ (Even α ∧ Even β)) ∧ layerW ctx.F h + mid h ≤ ctx.Δ + tauAB ctx.H α β)
    (hhi : ∀ h ∈ Finset.Icc (s + 1) ctx.D,
      ∃ α β, α + β = h - 1 ∧ layerW ctx.F h + tail h ≤ ctx.Δ + tauAB ctx.H α β)
    (hpay : layerW ctx.F s ≤ ctx.Δ + (∑ h ∈ Finset.Icc (M + 1) (s - 1), mid h) +
      (∑ h ∈ Finset.Icc (s + 1) ctx.D, tail h) + ctx.Bonus) : ctx.Goal := by
  let rates (h : ℕ) : ℕ × ℕ :=
    if hm : h ∈ Finset.Icc (M + 1) (s - 1) then
      ⟨(hmid h hm).choose, (hmid h hm).choose_spec.choose⟩
    else if hh : h ∈ Finset.Icc (s + 1) ctx.D then
      ⟨(hhi h hh).choose, (hhi h hh).choose_spec.choose⟩
    else (0, 0)
  let surplus h := if h ∈ Finset.Icc (M + 1) (s - 1) then mid h else tail h
  have outside {h} (hh : h ∈ Finset.Icc (s + 1) ctx.D) : h ∉ Finset.Icc (M + 1) (s - 1) := by
    intro hm
    have := (Finset.mem_Icc.mp hh).1
    have := (Finset.mem_Icc.mp hm).2
    omega
  refine trig_close_skip_one ctx hM1 hMs hsD hlow (fun h => (rates h).1) (fun h => (rates h).2)
    surplus (fun h hh => ?_) (fun h hh => ?_) ?_
  · simpa only [rates, surplus, dif_pos hh, if_pos hh] using (hmid h hh).choose_spec.choose_spec
  · simpa only [rates, surplus, dif_neg (outside hh), dif_pos hh, if_neg (outside hh)] using
      (hhi h hh).choose_spec.choose_spec
  · rwa [Finset.sum_congr rfl (fun h hh => if_pos hh : ∀ h ∈ Finset.Icc (M + 1) (s - 1), surplus h = mid h),
      Finset.sum_congr rfl (fun h hh => if_neg (outside hh) : ∀ h ∈ Finset.Icc (s + 1) ctx.D, surplus h = tail h)]

lemma trig_close_skip_one_single_lo (ctx : CaseIICtx)
    (hallNT : ∀ h ∈ ctx.T, ¬ IsZOCovered ctx h → ∃ w : TrappedWitness ctx h, IsNoTrigBounded w)
    {M s h_s α_s β_s S : ℕ} (hM1 : 1 ≤ M) (hMs : M + 1 ≤ s) (hsD : s ≤ ctx.D)
    (hlow : ∀ h ∈ Finset.Icc 1 M, layerW ctx.F h ≤ ctx.Δ + layerW ctx.F' h)
    (hzo_mid : ∀ h ∈ Finset.Icc (M + 1) (s - 1), IsZOCovered ctx h)
    (hhs_lo : M + 1 ≤ h_s) (hhs_hi : h_s ≤ s - 1)
    (hsum_s : α_s + β_s = h_s - 1) (hzo_s : α_s = 0 ∨ β_s = 0 ∨ (Even α_s ∧ Even β_s))
    (hsurp_s : layerW ctx.F h_s + S ≤ ctx.Δ + tauAB ctx.H α_s β_s)
    (hpay : layerW ctx.F s ≤ ctx.Δ + S + ctx.Bonus) : ctx.Goal := by
  refine trig_close_skip_one_prefix_surplus ctx hM1 hMs hsD hlow
    (fun h => if h = h_s then S else 0) (fun _ => 0) (fun h hh => ?_) (fun h hh => ?_) ?_
  · by_cases he : h = h_s
    · subst h
      exact ⟨_, _, hsum_s, hzo_s, by simpa only [↓reduceIte] using hsurp_s⟩
    · simpa only [IsZOCovered, if_neg he, add_zero] using hzo_mid h hh
  · simpa only [add_zero] using noTrig_any_layer_covered ctx hallNT
      (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩)
  · have hmem := Finset.mem_Icc.mpr ⟨hhs_lo, hhs_hi⟩
    simpa only [Finset.sum_ite_eq', if_pos hmem, Finset.sum_const_zero, add_zero] using hpay

/-- Closes Case B2 when `h_min ≥ 4`, `w₀.u = 1`, `w₀.K_star = K_max`, `q_{h_min} < w₀.y_v`,
and `s₁ ∈ ctx.T` (works for BOTH fitting and non-fitting `w₀`!). -/
lemma noTrig_b2_bdry_hge4_ygt_trapped (ctx : CaseIICtx) (_htop : CaseIITopData ctx)
    (hallNT : ∀ h ∈ ctx.T, ¬ IsZOCovered ctx h → ∃ w : TrappedWitness ctx h, IsNoTrigBounded w)
    {h_min s₁ : ℕ} (hh4 : 4 ≤ h_min) (hs₁_gt : h_min < s₁) (hs₁_D : s₁ ≤ ctx.D)
    (hlow : ∀ h ∈ Finset.Icc 1 (h_min - 1), layerW ctx.F h ≤ ctx.Δ + layerW ctx.F' h)
    (hzo_pref : ∀ h ∈ Finset.Icc h_min (s₁ - 1), IsZOCovered ctx h)
    (hs₁_T : s₁ ∈ ctx.T) (hs₁_notZO : ¬ IsZOCovered ctx s₁)
    (w₀ : TrappedWitness ctx h_min) (hu1 : w₀.u = 1)
    (hK_max_ge : ∀ K ∈ ctx.Ks, K.card ≤ w₀.K_star.card)
    (hy_gt : (2 * w₀.w_star + 1 + w₀.b_star) / (h_min + 1) < w₀.y_v) : ctx.Goal := by
  obtain ⟨w₁, hNT₁⟩ := hallNT s₁ hs₁_T hs₁_notZO
  have hKb₀ := ctx.hK_bounds w₀.hK; have hKb₁ := ctx.hK_bounds w₁.hK
  have ⟨hW1_sub, _⟩ := w₁.hWh_sub_Δ
  have hw₁_le : w₁.w_star ≤ w₀.w_star := Nat.div_le_div_right (hK_max_ge w₁.K_star w₁.hK)
  have hb₀_lt : 3 * w₀.b_star < 2 * w₀.w_star := by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega
  have hb₁_lt : 3 * w₁.b_star < 2 * w₀.w_star := by
    dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega
  have hE₁_le : layerW ctx.F s₁ - ctx.Δ ≤ (w₀.w_star - (2 * w₀.w_star + 1 + w₀.b_star) / 5) + ctx.Bonus := by
    have hu2 := hNT₁.1; have hv2 := hNT₁.2.1; have huv := w₁.huv
    by_cases hu2e : w₁.u = 2
    · have hv4 : 4 ≤ w₁.v := by omega
      have hx : w₁.x_u ≤ (2 * w₁.w_star + 1 + w₁.b_star) / 3 := by simpa [hu2e] using hNT₁.2.2.1
      have hy : w₁.y_v ≤ (2 * w₁.w_star + 1 + w₁.b_star) / 5 :=
        le_trans hNT₁.2.2.2 (Nat.div_le_div_left (by omega) (by omega))
      have har := b2_hge4_ygt_arith hKb₀.2.2.1 hb₀_lt hw₁_le hb₁_lt ctx.hBonus_pos
      omega
    · have hu3 : 3 ≤ w₁.u := by omega
      by_cases hv2e : w₁.v = 2
      · have hu4 : 4 ≤ w₁.u := by omega
        have hx : w₁.x_u ≤ (2 * w₁.w_star + 1 + w₁.b_star) / 5 :=
          le_trans hNT₁.2.2.1 (Nat.div_le_div_left (by omega) (by omega))
        have hy : w₁.y_v ≤ (2 * w₁.w_star + 1 + w₁.b_star) / 3 := by simpa [hv2e] using hNT₁.2.2.2
        have har := b2_hge4_ygt_arith hKb₀.2.2.1 hb₀_lt hw₁_le hb₁_lt ctx.hBonus_pos
        omega
      · have hv3 : 3 ≤ w₁.v := by omega
        have hx : w₁.x_u ≤ (2 * w₁.w_star + 1 + w₁.b_star) / 4 :=
          le_trans hNT₁.2.2.1 (Nat.div_le_div_left (by omega) (by omega))
        have hy : w₁.y_v ≤ (2 * w₁.w_star + 1 + w₁.b_star) / 4 :=
          le_trans hNT₁.2.2.2 (Nat.div_le_div_left (by omega) (by omega))
        have har := b2_hge4_ygt_33_arith hKb₀.2.2.1 hb₀_lt hw₁_le hb₁_lt ctx.hBonus_pos
        omega
  have hsurp0 := bdry_y_gt_q_zo_surp w₀ hu1 hy_gt
  have hq_le : (2 * w₀.w_star + 1 + w₀.b_star) / (h_min + 1) ≤ (2 * w₀.w_star + 1 + w₀.b_star) / 5 :=
    Nat.div_le_div_left (by omega) (by omega)
  have hM_eq : h_min - 1 + 1 = h_min := by omega
  refine trig_close_skip_one_single_lo ctx hallNT (M := h_min - 1) (s := s₁) (h_s := h_min)
    (α_s := 0) (β_s := h_min - 1) (S := w₀.w_star - (2 * w₀.w_star + 1 + w₀.b_star) / (h_min + 1))
    (by omega) (by omega) hs₁_D hlow (by simpa [hM_eq] using hzo_pref)
    (by omega) (by omega) (by omega) (Or.inl rfl) hsurp0 ?_
  omega

/-- Helper: skip `M + 1` with a single surplus `S` at `s₁ ∈ Icc (M + 2) ctx.D`. -/
private lemma trig_close_skip_M1_single (ctx : CaseIICtx)
    (hallNT : ∀ h ∈ ctx.T, ¬ IsZOCovered ctx h → ∃ w : TrappedWitness ctx h, IsNoTrigBounded w)
    {M s₁ α₁ β₁ S : ℕ} (hM1 : 1 ≤ M) (hs₁_lo : M + 2 ≤ s₁) (hs₁_D : s₁ ≤ ctx.D)
    (hlow : ∀ h ∈ Finset.Icc 1 M, layerW ctx.F h ≤ ctx.Δ + layerW ctx.F' h)
    (hsum₁ : α₁ + β₁ = s₁ - 1)
    (hsurp₁ : layerW ctx.F s₁ + S ≤ ctx.Δ + tauAB ctx.H α₁ β₁)
    (hpay : layerW ctx.F (M + 1) ≤ ctx.Δ + S + ctx.Bonus) : ctx.Goal :=
  trig_close_skip_M1_single_surp ctx hallNT hM1 hs₁_lo hs₁_D hlow hsum₁ hsurp₁ hpay

/-- Closes Case B2 when `h_min ≥ 5` (`M ≥ 4`), `w₀.u = 1`, `hnotfit`, `w₀.y_v ≤ q_{h_min}`,
and `s₁` has an interior pair `(u₁, v₁)` (`2 ≤ u₁, 2 ≤ v₁, u₁ + v₁ = s₁ + 1`) with
`countGe w₀.a' u₁ ≤ q_2` and `countGe w₀.b' v₁ ≤ q_{h_min}` (exact `noTrig_caseB2_Mge4_yle` branch!). -/
lemma noTrig_b2_bdry_Mge4_yle_core (ctx : CaseIICtx) (htop : CaseIITopData ctx)
    (hallNT : ∀ h ∈ ctx.T, ¬ IsZOCovered ctx h → ∃ w : TrappedWitness ctx h, IsNoTrigBounded w)
    {h_min s₁ u₁ v₁ : ℕ} (hh5 : 5 ≤ h_min) (hs₁_gt : h_min < s₁) (hs₁_D : s₁ ≤ ctx.D)
    (hlow : ∀ h ∈ Finset.Icc 1 (h_min - 1), layerW ctx.F h ≤ ctx.Δ + layerW ctx.F' h)
    (hzo_pref : ∀ h ∈ Finset.Icc h_min (s₁ - 1), IsZOCovered ctx h)
    (w₀ : TrappedWitness ctx h_min) (hu1 : w₀.u = 1)
    (hnotfit : w₀.K_star.card < excessSum w₀.a' + 2 * w₀.a'.length)
    (hy₀_le : w₀.y_v ≤ (2 * w₀.w_star + 1 + w₀.b_star) / (h_min + 1))
    (hu₁ : 2 ≤ u₁) (hv₁ : h_min ≤ v₁) (huv₁ : u₁ + v₁ = s₁ + 1)
    (hE_le : layerW ctx.F s₁ - ctx.Δ + w₀.w_star + 1 ≤ countGe w₀.a' u₁ + countGe w₀.b' v₁)
    (hbase : layerW ctx.F s₁ ≤ ctx.Δ + tauAB ctx.H (u₁ - 1) (v₁ - 1))
    (hx_le : countGe w₀.a' u₁ ≤ (2 * w₀.w_star + 1 + w₀.b_star) / 3)
    (hy_le : countGe w₀.b' v₁ ≤ (2 * w₀.w_star + 1 + w₀.b_star) / (h_min + 1))
    (hE1_pos : 1 ≤ layerW ctx.F s₁ - ctx.Δ) : ctx.Goal := by
  have hKb₀ := ctx.hK_bounds w₀.hK
  have hb_lt : 3 * w₀.b_star < 2 * w₀.w_star := by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega
  have ha'_le : w₀.a'.length ≤ w₀.w_star := bdry_a'_len_le_wstar htop.hk0 w₀ hu1
  have ⟨hW0_sub, _⟩ := w₀.hWh_sub_Δ
  have hx_len : w₀.x_u = w₀.a'.length := by
    dsimp only [TrappedWitness.x_u]; rw [hu1, countGe_eq_card_fin]
    have hall : Finset.univ.filter (fun i : Fin w₀.a'.length => 1 ≤ w₀.a'[i]) = Finset.univ :=
      Finset.filter_eq_self.mpr (fun i _ => w₀.ha'.2.1 _ (List.getElem_mem _))
    rw [hall, Finset.card_univ, Fintype.card_fin]
  have hE0_le : layerW ctx.F h_min - ctx.Δ ≤ w₀.y_v - 1 := by omega
  have ⟨hsr, hsurp_red⟩ := bdry_nonfit_zo_surp htop.hk0 w₀ hu1 hnotfit
  set s_red := w₀.w_star - starPackCap w₀.a' (2 * w₀.w_star + 1)
  have hx_sr : countGe w₀.a' u₁ ≤ 3 * s_red + 1 :=
    le_trans (countGe_antitone_val w₀.a' hu₁) hsr
  have hsum_xy : w₀.w_star + 2 ≤ countGe w₀.a' u₁ + countGe w₀.b' v₁ := by omega
  have hxa : 1 ≤ countGe w₀.a' u₁ := by
    have hq_lt := gap2Q_lt_w (w := w₀.w_star) (bstar := w₀.b_star) hKb₀.2.2.1 hb_lt (by omega : 2 ≤ h_min)
    unfold gap2Q at hq_lt; omega
  have hyb : 1 ≤ countGe w₀.b' v₁ := by
    have hq_lt := gap2Q_lt_w (w := w₀.w_star) (bstar := w₀.b_star) hKb₀.2.2.1 hb_lt (by omega : 2 ≤ 2)
    unfold gap2Q at hq_lt; omega
  obtain ⟨G_R, G_B, hG, hRed, hBlue⟩ :=
    witness_cross_multi_smart_at htop w₀ hu₁ (by omega : 2 ≤ v₁) hE_le hbase hxa hyb
  have hbon1 := ctx.hBonus_pos
  have hbon2 : 1 ≤ w₀.b_star → 2 ≤ ctx.Bonus := fun hb => bonus_ge2_of_bdry_pos ctx htop w₀.hK hb
  have hM_eq : h_min - 1 + 1 = h_min := by omega
  have har := noTrig_caseB2_Mge4_yle (w := w₀.w_star) (b := w₀.b_star) (M := h_min - 1)
    (x := countGe w₀.a' u₁) (y := countGe w₀.b' v₁) (y₀ := w₀.y_v)
    (G_R := G_R) (G_B := G_B) (s_red := s_red) (bon := ctx.Bonus)
    hKb₀.2.2.1 hb_lt (by omega) hbon1 hbon2 hx_le
    (by rwa [show h_min - 1 + 2 = h_min + 1 by omega])
    (by rwa [show h_min - 1 + 2 = h_min + 1 by omega])
    hsum_xy hx_sr hG
  rcases har with h1 | h2 | ⟨t, ht1, ht2, ht3, ht4⟩ | ⟨t, ht1, ht2, ht3, ht4⟩
  · refine trig_close_skip_one_single_lo ctx hallNT (M := h_min - 1) (s := s₁) (h_s := h_min)
      (α_s := 0) (β_s := h_min - 1) (S := s_red) (by omega) (by omega) hs₁_D hlow
      (by simpa [hM_eq] using hzo_pref) (by omega) (by omega) (by omega) (Or.inl rfl) hsurp_red ?_
    omega
  · refine trig_close_skip_M1_single ctx hallNT (M := h_min - 1) (s₁ := s₁)
      (α₁ := u₁ - 1) (β₁ := v₁ - 1) (S := 0) (by omega) (by omega) hs₁_D hlow (by omega)
      (by simpa using hbase) ?_
    rw [hM_eq]; omega
  · have hdiv_le : (2 * w₀.w_star + 1 - t + (w₀.b_star - t)) / (u₁ + 1) ≤
        (2 * w₀.w_star + 1 - t + (w₀.b_star - t)) / 3 := Nat.div_le_div_left (by omega) (by omega)
    have hs := hRed t ht1 ht2 (lt_of_le_of_lt hdiv_le ht3)
    refine trig_close_skip_M1_single ctx hallNT (M := h_min - 1) (s₁ := s₁)
      (α₁ := u₁ - 1) (β₁ := v₁ - 1)
      (S := w₀.w_star + G_R + G_B - (2 * w₀.w_star + 1 - t + (w₀.b_star - t)) / (u₁ + 1) - t)
      (by omega) (by omega) hs₁_D hlow (by omega) hs ?_
    rw [hM_eq]; omega
  · have hdiv_le : (2 * w₀.w_star + 1 - t + (w₀.b_star - t)) / (v₁ + 1) ≤
        (2 * w₀.w_star + 1 - t + (w₀.b_star - t)) / (h_min - 1 + 2) :=
      Nat.div_le_div_left (by omega) (by omega)
    have hs := hBlue t ht1 ht2 (lt_of_le_of_lt hdiv_le ht3)
    refine trig_close_skip_M1_single ctx hallNT (M := h_min - 1) (s₁ := s₁)
      (α₁ := u₁ - 1) (β₁ := v₁ - 1)
      (S := w₀.w_star + G_R + G_B - (2 * w₀.w_star + 1 - t + (w₀.b_star - t)) / (v₁ + 1) - t)
      (by omega) (by omega) hs₁_D hlow (by omega) hs ?_
    rw [hM_eq]; omega

private lemma boundary_trigger_pays {w b q G bon : ℕ}
    (small : b ≤ 3*bon) (gain : b=0 ∨ b ≤ 6*G+1) (h6 : 6*q ≤ 2*w+1+b) :
    q ≤ w+G-(2*w+1+b)/3+bon+1 := by
  have h3 := Nat.mul_div_le (2*w+1+b) 3
  rcases gain with rfl | hb <;> omega

/-- At a blue boundary with small blue count, a later interior witness with at least
the boundary's blue degree pays for the skip. A red degree of three removes the
boundary-size restriction. -/
theorem noTrig_b2_boundary_later (c : CaseIICtx) (top : CaseIITopData c)
    (hall : ∀ h ∈ c.T, ¬ IsZOCovered c h → ∃ w : TrappedWitness c h, IsNoTrigBounded w)
    {m s : ℕ} (hm : 5 ≤ m) (hms : m < s) (hsD : s ≤ c.D)
    (low : ∀ h ∈ Icc 1 (m-1), layerW c.F h ≤ c.Δ + layerW c.F' h)
    (mid : ∀ h ∈ Icc m (s-1), IsZOCovered c h)
    (w : TrappedWitness c m) (one : w.u=1) (blue : w.y_v ≤ (2*w.w_star+1+w.b_star)/(m+1))
    (z : TrappedWitness c s) (nz : IsNoTrigBounded z) (hv : m ≤ z.v)
    (small : 3 ≤ z.u ∨ w.b_star ≤ 3*c.Bonus) : c.Goal := by
  let q := (2*w.w_star+1+w.b_star)/(m+1)
  have hq : q ≤ (2*w.w_star+1+w.b_star)/6 := Nat.div_le_div_left (by omega) (by decide)
  have h6 := (Nat.mul_le_mul_left 6 hq).trans (Nat.mul_div_le _ 6)
  have hden : w.v=m := by have := w.huv; omega
  have hlen : w.x_u=w.a'.length := by rw [TrappedWitness.x_u,one,countGe_one_eq_length w.ha']
  have blue' : countGe w.b' z.v ≤ q := by
    have h := countGe_antitone_val w.b' (hden ▸ hv)
    exact h.trans blue
  have ⟨we,wp⟩ := w.hWh_sub_Δ
  have ⟨ze,zp⟩ := z.hWh_sub_Δ
  have cross := witness_cross_countGe_sum_ge top.hk0 w z
  have hsum := z.huv
  have zu := nz.1
  have zv := nz.2.1
  have zpos : 1 ≤ layerW c.F s-c.Δ := by omega
  have bpos : 1 ≤ countGe w.b' z.v := by
    have red := (countGe_antitone_val w.a' (by omega : 1 ≤ z.u)).trans_eq (countGe_one_eq_length w.ha')
    have le := bdry_a'_len_le_wstar top.hk0 w one
    omega
  have wx : layerW c.F s-c.Δ+w.w_star+1 ≤ countGe w.a' z.u+countGe w.b' z.v := by omega
  have base := noTrig_layerW_le_add_tauAB c z.hhT z zu zv
  have close {S : ℕ} (surp : layerW c.F s + S ≤ c.Δ + tauAB c.H (z.u-1) (z.v-1))
      (pay : layerW c.F m ≤ c.Δ + S + c.Bonus) : c.Goal := by
    exact trig_close_skip_M1_single_surp c hall (M := m-1) (s₂ := s)
      (by omega) (by omega) hsD low (by omega) surp (by simpa only [Nat.sub_add_cancel (by omega : 1 ≤ m)] using pay)
  have hb : 3*w.b_star < 2*w.w_star := by
    have h := c.hK_bounds w.hK
    dsimp only [TrappedWitness.w_star,TrappedWitness.b_star]
    omega
  change w.y_v ≤ q at blue
  have elow : layerW c.F m ≤ c.Δ+w.a'.length+w.y_v-1-w.w_star := by omega
  by_cases fit : excessSum w.a'+2*w.a'.length ≤ w.K_star.card
  · have cost := mul_countGe_le_excessSum w.ha' zu
    have hK := w.hK_card
    apply close (S := 0) (by simpa only [add_zero] using base)
    rcases small with hu | hsmall
    · have two : 2*countGe w.a' z.u ≤ (z.u-1)*countGe w.a' z.u :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    · have le := Nat.le_mul_of_pos_left (countGe w.a' z.u) (by omega : 0 < z.u-1)
      omega
  · by_cases bounded : countGe w.a' z.u ≤ (2*w.w_star+1+w.b_star)/3
    · exact noTrig_b2_bdry_Mge4_yle_core c top hall hm hms hsD low mid w one (Nat.lt_of_not_ge fit)
        blue zu hv hsum wx base bounded blue' zpos
    have hdiv : (2*w.w_star+1+w.b_star)/(z.u+1) ≤ (2*w.w_star+1+w.b_star)/3 :=
      Nat.div_le_div_left (by omega) (by decide)
    obtain ⟨G,hG,_,surp⟩ := witness_cross_trig_red top top.hk0 w z zu zv ⟨rfl,rfl⟩ bpos
      (hdiv.trans_lt (lt_of_not_ge bounded))
    apply close surp
    have wl := bdry_a'_len_le_wstar top.hk0 w one
    rcases small with hu | hsmall
    · have h4 := Nat.mul_div_le (2*w.w_star+1+w.b_star) 4
      have hdiv4 : (2*w.w_star+1+w.b_star)/(z.u+1) ≤ (2*w.w_star+1+w.b_star)/4 :=
        Nat.div_le_div_left (by omega) (by decide)
      have bonus := c.hBonus_pos
      rcases hG with hz | hg <;> omega
    · have := boundary_trigger_pays hsmall hG h6
      omega

/-- A triggered blue count at a boundary pays every later bounded witness whose
component and boundary defect satisfy the comparison. This includes height two. -/
theorem noTrig_b2_boundary_trigger_low (c : CaseIICtx)
    (hall : ∀ h ∈ c.T, ¬ IsZOCovered c h → ∃ w : TrappedWitness c h, IsNoTrigBounded w)
    {m s : ℕ} (hms : m < s) (hsD : s ≤ c.D)
    (low : ∀ h ∈ Icc 1 (m-1), layerW c.F h ≤ c.Δ + layerW c.F' h)
    (mid : ∀ h ∈ Icc m (s-1), IsZOCovered c h)
    (w : TrappedWitness c m) (one : w.u=1) (blue : (2*w.w_star+1+w.b_star)/(m+1) < w.y_v)
    (z : TrappedWitness c s) (nz : IsNoTrigBounded z) (size : z.w_star ≤ w.w_star)
    (defects : w.b_star+2*z.b_star ≤ 3*c.Bonus) : c.Goal := by
  have hm := w.hh_bounds.1
  have s₀ := bdry_y_gt_q_zo_surp w one blue
  have pay : layerW c.F s ≤ c.Δ + (w.w_star - (2*w.w_star+1+w.b_star)/(m+1)) + c.Bonus := by
    have uz := nz.1
    have vz := nz.2.1
    have x := nz.2.2.1.trans (Nat.div_le_div_left (by omega : 3 ≤ z.u+1) (by decide))
    have y := nz.2.2.2.trans (Nat.div_le_div_left (by omega : 3 ≤ z.v+1) (by decide))
    have q : (2*w.w_star+1+w.b_star)/(m+1) ≤ (2*w.w_star+1+w.b_star)/3 :=
      Nat.div_le_div_left (by omega) (by decide)
    have q₀ := Nat.mul_div_le (2*w.w_star+1+w.b_star) 3
    have q₁ := Nat.mul_div_le (2*z.w_star+1+z.b_star) 3
    have hE := z.hWh_sub_Δ.1
    omega
  exact trig_close_skip_one_single_lo c hall (M := m-1) (s := s) (h_s := m)
    (by omega) (by omega) hsD low (by simpa only [Nat.sub_add_cancel (by omega : 1 ≤ m)] using mid)
    (by omega) (by omega) (Nat.zero_add _) (Or.inl rfl) s₀ pay

/-- A nonfitting red list gives a prefix surplus from its two-stars. The later
witness bounds the excess using its smaller of the two degree thresholds. -/
theorem noTrig_b2_nonfit_later_four (c : CaseIICtx) (top : CaseIITopData c)
    (hall : ∀ h ∈ c.T, ¬ IsZOCovered c h → ∃ w : TrappedWitness c h, IsNoTrigBounded w)
    {m s : ℕ} (hms : m < s) (hs4 : 4 ≤ s) (hsD : s ≤ c.D)
    (low : ∀ h ∈ Icc 1 (m-1), layerW c.F h ≤ c.Δ + layerW c.F' h)
    (mid : ∀ h ∈ Icc m (s-1), IsZOCovered c h)
    (w : TrappedWitness c m) (one : w.u=1) (blue : w.y_v ≤ (2*w.w_star+1+w.b_star)/(m+1))
    (nonfit : w.K_star.card < excessSum w.a'+2*w.a'.length)
    (z : TrappedWitness c s) (nz : IsNoTrigBounded z) (hv : m ≤ z.v) (size : z.w_star ≤ w.w_star)
    (defects : 2*w.b_star+7*z.b_star ≤ 18*c.Bonus+3) : c.Goal := by
  have hm := w.hh_bounds.1
  have hden : w.v=m := by have := w.huv; omega
  have ⟨charged,credit⟩ := bdry_nonfit_zo_surp top.hk0 w one nonfit
  have cross := witness_cross_countGe_sum_ge top.hk0 w z
  have red := (countGe_antitone_val w.a' nz.1).trans charged
  have bz := (countGe_antitone_val w.b' (hden ▸ hv)).trans blue
  have q : (2*w.w_star+1+w.b_star)/(m+1) ≤ (2*w.w_star+1+w.b_star)/3 :=
    Nat.div_le_div_left (by omega) (by decide)
  have zx := nz.2.2.1
  have zy := nz.2.2.2
  have ub : 12*(z.x_u+z.y_v) ≤ 7*(2*z.w_star+1+z.b_star) := by
    let p := 2*z.w_star+1+z.b_star
    have bound {i : ℕ} (hi : 2 ≤ i) : p/(i+1) ≤ p/3 := Nat.div_le_div_left (by omega) (by decide)
    have bound' {i : ℕ} (hi : 3 ≤ i) : p/(i+1) ≤ p/4 := Nat.div_le_div_left (by omega) (by decide)
    have thr := Nat.mul_div_le p 3
    have four := Nat.mul_div_le p 4
    change 12*(z.x_u+z.y_v) ≤ 7*p
    rcases (show 3 ≤ z.u ∨ 3 ≤ z.v by have := z.huv; omega) with hu | hv
    · have hx := zx.trans (bound' hu)
      have hy := zy.trans (bound nz.2.1)
      omega
    · have hx := zx.trans (bound nz.1)
      have hy := zy.trans (bound' hv)
      omega
  have q3 := Nat.mul_div_le (2*w.w_star+1+w.b_star) 3
  have pay : layerW c.F s ≤ c.Δ + (w.w_star-starPackCap w.a' (2*w.w_star+1)) + c.Bonus := by
    have he := z.hWh_sub_Δ.1
    have hp := z.hWh_sub_Δ.2
    omega
  exact trig_close_skip_one_single_lo c hall (M := m-1) (s := s) (h_s := m)
    (by omega) (by omega) hsD low (by simpa only [Nat.sub_add_cancel (by omega : 1 ≤ m)] using mid)
    (by omega) (by omega) (Nat.zero_add _) (Or.inl rfl) credit pay

/-- An uncovered, untrapped layer pays for an earlier skip whenever the smaller count at that skip
is at most one sixth of the component volume and its boundary defect fits the bonus. -/
lemma noTrig_untrapped_small_arm (c : CaseIICtx)
    (hall : ∀ h ∈ c.T, ¬ IsZOCovered c h → ∃ z : TrappedWitness c h, IsNoTrigBounded z)
    {m s : ℕ} (w : TrappedWitness c m) (hms : m < s) (hsD : s ≤ c.D)
    (low : ∀ h ∈ Finset.Icc 1 (m - 1), layerW c.F h ≤ c.Δ + layerW c.F' h)
    (untrapped : s ∉ c.T) (bad : ¬ IsZOCovered c s)
    (small : min w.x_u w.y_v ≤ (2*w.w_star+1+w.b_star)/6)
    (defect : w.b_star ≤ 2*c.Bonus+2) : c.Goal := by
  have hm := w.hh_bounds.1
  obtain ⟨u, v, hu, hv, sum, _, payment⟩ :=
    untrapped_bad_pack_obstruction c (Finset.mem_Icc.mpr ⟨by omega, hsD⟩) untrapped bad w.hK
  let credit := w.w_star - (2*w.w_star+1+w.b_star)/3
  have credit_bound (i : ℕ) (hi : 2 ≤ i) : credit ≤ w.w_star-gap2Q w.w_star w.b_star i :=
    Nat.sub_le_sub_left (Nat.div_le_div_left (by omega : 3 ≤ i+1) (by omega : 0 < 3)) _
  change _ + (w.w_star - gap2Q w.w_star w.b_star u) ≤ _ ∨ _ + (w.w_star - gap2Q w.w_star w.b_star v) ≤ _ at payment
  have cu := credit_bound u hu
  have cv := credit_bound v hv
  have available : layerW c.F s + credit ≤ c.Δ + tauAB c.H (u-1) (v-1) := by rcases payment with h | h <;> omega
  have x : w.x_u ≤ w.w_star := w.hxu_hi
  have y : w.y_v ≤ w.w_star - c.X.card := w.hyv_hi
  have width := w.hWh_sub_Δ
  have budget : layerW c.F m ≤ c.Δ + credit + c.Bonus := by
    unfold credit
    omega
  refine trig_close_skip_M1_single_surp c hall (M := m-1) (s₂ := s) (by omega) (by omega) hsD low
    (by omega : (u-1)+(v-1) = s-1) available ?_
  simpa only [Nat.sub_add_cancel (by omega : 1 ≤ m)] using budget

end Erdos561
