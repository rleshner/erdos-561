module

public import Erdos561.Gap2.CaseII.Gap2CaseIINoTrigS1Low

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

private lemma w4_smart_bRB_or_fail_rem {ctx : CaseIICtx} (htop : CaseIITopData ctx)
    (w₁ : TrappedWitness ctx 4) (hNT₁ : IsNoTrigBounded w₁) (tgt : ℕ) :
    ∃ G₁ bR bB : ℕ, bR + bB ≤ w₁.b_star ∧
      (w₁.b_star = 0 ∨ w₁.b_star ≤ 6 * G₁ + 1) ∧
      (∀ K₂ ∈ ctx.Ks, K₂ ≠ w₁.K_star →
        K₂.card / 2 - (2 * (K₂.card / 2) + 1 + bdryDef ctx.G ctx.D K₂) / 3 ≤ G₁) ∧
      12 * (w₁.w_star + 1 + (layerW ctx.F 4 - ctx.Δ)) ≤ 7 * (2 * w₁.w_star + 1 + w₁.b_star) ∧
      (layerW ctx.F 4 + tgt ≤ ctx.Δ + tauAB ctx.H (w₁.u - 1) (w₁.v - 1) ∨
        PairFail23 w₁.w_star w₁.b_star bR bB (layerW ctx.F 4 - ctx.Δ) G₁ tgt) := by
  have hKb := ctx.hK_bounds w₁.hK
  have ⟨hW_sub, hW_pos⟩ := w₁.hWh_sub_Δ
  have hu2 := hNT₁.1; have hv2 := hNT₁.2.1; have huv := w₁.huv
  have hsum_xy : w₁.w_star + 2 ≤ w₁.x_u + w₁.y_v := by omega
  have hb_lt : 3 * w₁.b_star < 2 * w₁.w_star := by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega
  obtain ⟨G_R, G_B, bR, bB, hbRB, hG, hgap, hRed, hBlue⟩ := witness_multi_smart_bRB_full htop w₁ hu2 hv2
  by_cases hu2eq : w₁.u = 2
  · have hv3eq : w₁.v = 3 := by omega
    have hx3 : 3 * w₁.x_u ≤ 2 * w₁.w_star + 1 + w₁.b_star := by
      have h1 : w₁.x_u ≤ (2 * w₁.w_star + 1 + w₁.b_star) / 3 := by simpa [hu2eq] using hNT₁.2.2.1
      exact le_trans (Nat.mul_le_mul_left 3 h1) (Nat.mul_div_le _ 3)
    have hy4 : 4 * w₁.y_v ≤ 2 * w₁.w_star + 1 + w₁.b_star := by
      have h1 : w₁.y_v ≤ (2 * w₁.w_star + 1 + w₁.b_star) / 4 := by simpa [hv3eq] using hNT₁.2.2.2
      exact le_trans (Nat.mul_le_mul_left 4 h1) (Nat.mul_div_le _ 4)
    refine ⟨G_R + G_B, bR, bB, hbRB, hG, hgap, by omega, ?_⟩
    rcases smart_pair23_or_fail (w := w₁.w_star) (b := w₁.b_star) (bR := bR) (bB := bB)
      (x := w₁.x_u) (y := w₁.y_v) (G_R := G_R) (G_B := G_B) (tgt := tgt)
      (by omega) (by omega) (by omega) (by omega) hx3 hy4 hsum_xy with
      ⟨t, ht1, ht2, ht3, ht4⟩ | ⟨t, ht1, ht2, ht3, ht4⟩ | hf
    · left
      have hd : (2 * w₁.w_star + 1 - t + (bR - t)) / (w₁.u + 1) = (2 * w₁.w_star + 1 - t + (bR - t)) / 3 := by rw [hu2eq]
      have hs := hRed t ht1 ht2 (by rw [hd]; exact ht3)
      rw [hd] at hs; exact le_trans (Nat.add_le_add_left ht4 _) hs
    · left
      have hd : (2 * w₁.w_star + 1 - t + (bB - t)) / (w₁.v + 1) = (2 * w₁.w_star + 1 - t + (bB - t)) / 4 := by rw [hv3eq]
      have hs := hBlue t ht1 ht2 (by rw [hd]; exact ht3)
      rw [hd] at hs; exact le_trans (Nat.add_le_add_left ht4 _) hs
    · right; rwa [hW_sub]
  · have hu3eq : w₁.u = 3 := by omega
    have hv2eq : w₁.v = 2 := by omega
    have hy3 : 3 * w₁.y_v ≤ 2 * w₁.w_star + 1 + w₁.b_star := by
      have h1 : w₁.y_v ≤ (2 * w₁.w_star + 1 + w₁.b_star) / 3 := by simpa [hv2eq] using hNT₁.2.2.2
      exact le_trans (Nat.mul_le_mul_left 3 h1) (Nat.mul_div_le _ 3)
    have hx4 : 4 * w₁.x_u ≤ 2 * w₁.w_star + 1 + w₁.b_star := by
      have h1 : w₁.x_u ≤ (2 * w₁.w_star + 1 + w₁.b_star) / 4 := by simpa [hu3eq] using hNT₁.2.2.1
      exact le_trans (Nat.mul_le_mul_left 4 h1) (Nat.mul_div_le _ 4)
    refine ⟨G_R + G_B, bB, bR, by omega, hG, hgap, by omega, ?_⟩
    rcases smart_pair23_or_fail (w := w₁.w_star) (b := w₁.b_star) (bR := bB) (bB := bR)
      (x := w₁.y_v) (y := w₁.x_u) (G_R := G_B) (G_B := G_R) (tgt := tgt)
      (by omega) (by omega) (by omega) (by omega) hy3 hx4 (by omega) with
      ⟨t, ht1, ht2, ht3, ht4⟩ | ⟨t, ht1, ht2, ht3, ht4⟩ | hf
    · left
      have hd : (2 * w₁.w_star + 1 - t + (bB - t)) / (w₁.v + 1) = (2 * w₁.w_star + 1 - t + (bB - t)) / 3 := by rw [hv2eq]
      have hs := hBlue t ht1 ht2 (by rw [hd]; exact ht3)
      rw [hd] at hs; exact le_trans (Nat.add_le_add_left (by omega) _) hs
    · left
      have hd : (2 * w₁.w_star + 1 - t + (bR - t)) / (w₁.u + 1) = (2 * w₁.w_star + 1 - t + (bR - t)) / 4 := by rw [hu3eq]
      have hs := hRed t ht1 ht2 (by rw [hd]; exact ht3)
      rw [hd] at hs; exact le_trans (Nat.add_le_add_left (by omega) _) hs
    · right
      have hE : w₁.y_v + w₁.x_u - 1 - w₁.w_star = layerW ctx.F 4 - ctx.Δ := by omega
      have hGcomm : G_B + G_R = G_R + G_B := add_comm _ _
      rwa [hE, hGcomm] at hf

private lemma delta_rest_add_eq (ctx : CaseIICtx) {K_star : Finset (Fin ctx.N)} (hK : K_star ∈ ctx.Ks) :
    ctx.Δ_rest K_star + K_star.card / 2 = ctx.Δ := by
  have hsum : ∑ K ∈ ctx.Ks.toFinset, K.card / 2 = (ctx.Ks.map (fun K => K.card / 2)).sum :=
    List.sum_toFinset _ ctx.hnd
  have her := Finset.add_sum_erase ctx.Ks.toFinset (fun K => K.card / 2) (List.mem_toFinset.mpr hK)
  have hrest : ∑ K ∈ (ctx.Ks.erase K_star).toFinset, K.card / 2 =
      ((ctx.Ks.erase K_star).map (fun K => K.card / 2)).sum :=
    List.sum_toFinset _ (ctx.hnd.erase K_star)
  have htoF : (ctx.Ks.erase K_star).toFinset = ctx.Ks.toFinset.erase K_star := by
    ext K; simp [ctx.hnd.mem_erase_iff]
  dsimp only [CaseIICtx.Δ_rest, CaseIICtx.Δ]
  rw [← hsum, ← hrest, htoF]; omega

/-- When `z_ref ∈ ctx.S_rest K_star` satisfies `z_ref < countGe ctx.n U'` and
`ctx.d + ctx.Δ_rest K_star - z_ref < exactRemQKCount ctx.m w b k V'`, then `ctx.F_blue K_star`
dominates `ctx.F'` at every layer `h` with `1 ≤ h ≤ min U' V'` (`ctx.k = 0`). -/
lemma layerW_F'_le_F_blue_of_UV (ctx : CaseIICtx) (hk0 : ctx.k = 0)
    {K_star : Finset (Fin ctx.N)} (hK : K_star ∈ ctx.Ks)
    (hmt : 1 ≤ exactRemQKCount ctx.m (K_star.card / 2) (bdryDef ctx.G ctx.D K_star) ctx.k 1)
    {z_ref U' V' : ℕ} (hz_ref : z_ref ∈ ctx.S_rest K_star)
    (hAn' : z_ref < countGe ctx.n U')
    (hBm' : ctx.d + ctx.Δ_rest K_star - z_ref <
      exactRemQKCount ctx.m (K_star.card / 2) (bdryDef ctx.G ctx.D K_star) ctx.k V')
    {h : ℕ} (hh1 : 1 ≤ h) (hh_le : h ≤ min U' V') :
    layerW ctx.F' h ≤ layerW (ctx.F_blue K_star) h := by
  by_cases hpos : 1 ≤ layerW ctx.F' h
  · obtain ⟨_, _, U, V, hU1, hV1, hUV, _, _, hEq⟩ :=
      layerW_shiftFam_achieved_UV ctx.hn ctx.hm ctx.hS' hh1 hpos
    change layerW ctx.F' h = countGe ctx.n U + countGe ctx.m V - (ctx.d + ctx.Δ) - 1 at hEq
    have hU_le : U ≤ U' := by have := le_min_iff.mp hh_le; rw [hk0] at hUV; omega
    have hV_le : V ≤ V' := by have := le_min_iff.mp hh_le; rw [hk0] at hUV; omega
    have hΔ_eq := delta_rest_add_eq ctx hK
    have hm_val := isValidSeq_exactRemQK ctx.m (K_star.card / 2) (bdryDef ctx.G ctx.D K_star) ctx.k hmt
    have hAn : z_ref < countGe ctx.n U := lt_of_lt_of_le hAn' (countGe_antitone_val ctx.n hU_le)
    have hBm : ctx.d + ctx.Δ_rest K_star - z_ref <
        countGe (exactRemQK ctx.m (K_star.card / 2) (bdryDef ctx.G ctx.D K_star) ctx.k) V := by
      rw [countGe_exactRemQK _ _ _ _ hV1]
      exact lt_of_lt_of_le hBm' (exactRemQKCount_antitone _ _ _ _ hV_le)
    have hge_drop : countGe ctx.m V - K_star.card / 2 ≤
        countGe (exactRemQK ctx.m (K_star.card / 2) (bdryDef ctx.G ctx.D K_star) ctx.k) V := by
      rw [countGe_exactRemQK _ _ _ _ hV1, ← ns_countGe_drop_antitone ctx.hm.2.2]
      exact exactRemQKCount_ge_drop ctx.m ctx.hm _ _ _
    have hle := layerW_shiftFam_ge_of_UV ctx.hn hm_val (ctx.hS_rest K_star) hz_ref hh1 hU1 hV1 hUV hAn hBm
    change _ ≤ layerW (ctx.F_blue K_star) h at hle
    omega
  · omega

/-- Symmetric Red version of `layerW_F'_le_F_blue_of_UV`. -/
lemma layerW_F'_le_F_red_of_UV (ctx : CaseIICtx) (hk0 : ctx.k = 0)
    {K_star : Finset (Fin ctx.N)} (hK : K_star ∈ ctx.Ks)
    (hnt : 1 ≤ exactRemQKCount ctx.n (K_star.card / 2) (bdryDef ctx.G ctx.D K_star) ctx.k 1)
    {z_ref U' V' : ℕ} (hz_ref : z_ref ∈ ctx.S_rest K_star)
    (hAn' : z_ref < exactRemQKCount ctx.n (K_star.card / 2) (bdryDef ctx.G ctx.D K_star) ctx.k U')
    (hBm' : ctx.d + ctx.Δ_rest K_star - z_ref < countGe ctx.m V')
    {h : ℕ} (hh1 : 1 ≤ h) (hh_le : h ≤ min U' V') :
    layerW ctx.F' h ≤ layerW (ctx.F_red K_star) h := by
  by_cases hpos : 1 ≤ layerW ctx.F' h
  · obtain ⟨_, _, U, V, hU1, hV1, hUV, _, _, hEq⟩ :=
      layerW_shiftFam_achieved_UV ctx.hn ctx.hm ctx.hS' hh1 hpos
    change layerW ctx.F' h = countGe ctx.n U + countGe ctx.m V - (ctx.d + ctx.Δ) - 1 at hEq
    have hU_le : U ≤ U' := by have := le_min_iff.mp hh_le; rw [hk0] at hUV; omega
    have hV_le : V ≤ V' := by have := le_min_iff.mp hh_le; rw [hk0] at hUV; omega
    have hΔ_eq := delta_rest_add_eq ctx hK
    have hn_val := isValidSeq_exactRemQK ctx.n (K_star.card / 2) (bdryDef ctx.G ctx.D K_star) ctx.k hnt
    have hAn : z_ref < countGe (exactRemQK ctx.n (K_star.card / 2) (bdryDef ctx.G ctx.D K_star) ctx.k) U := by
      rw [countGe_exactRemQK _ _ _ _ hU1]
      exact lt_of_lt_of_le hAn' (exactRemQKCount_antitone _ _ _ _ hU_le)
    have hBm : ctx.d + ctx.Δ_rest K_star - z_ref < countGe ctx.m V :=
      lt_of_lt_of_le hBm' (countGe_antitone_val ctx.m hV_le)
    have hge_drop : countGe ctx.n U - K_star.card / 2 ≤
        countGe (exactRemQK ctx.n (K_star.card / 2) (bdryDef ctx.G ctx.D K_star) ctx.k) U := by
      rw [countGe_exactRemQK _ _ _ _ hU1, ← ns_countGe_drop_antitone ctx.hn.2.2]
      exact exactRemQKCount_ge_drop ctx.n ctx.hn _ _ _
    have hle := layerW_shiftFam_ge_of_UV hn_val ctx.hm (ctx.hS_rest K_star) hz_ref hh1 hU1 hV1 hUV hAn hBm
    change _ ≤ layerW (ctx.F_red K_star) h at hle
    omega
  · omega

lemma noTrig_s1_4_untrapped_bpos_rem_arith {w b bR bB E₁ E₂ G₁ : ℕ}
    (_hb1 : 1 ≤ b) (hb_lt : 3 * b < 2 * w) (hbRB : bR + bB ≤ b)
    (hG₁ : b ≤ 6 * G₁ + 1)
    (hE₁_hi : 12 * (w + 1 + E₁) ≤ 7 * (2 * w + 1 + b))
    (hE₂_hi : E₂ + (w - (2 * w + 1 + b) / 3) ≤ E₁)
    (hf : PairFail23 w b bR bB E₁ G₁ (E₂ - 1)) : False := by
  have hdiv := Nat.mul_div_le (2 * w + 1 + b) 3
  have hq3_le : 3 * ((2 * w + 1 + b) / 3) ≤ 2 * w + 1 + b := hdiv
  have hq3_ge : 2 * w + 1 + b ≤ 3 * ((2 * w + 1 + b) / 3) + 2 := by omega
  rcases hf with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

/-- Closes `s₁ = 4, s₂ = 5, 5 ∉ ctx.T, 1 ≤ w₁.b_star, Bad = {4, 5}` completely via
`degree_peel_sum_topTau_zero_alpha1` (`M = 4`) + `trig_close_topTau_skip_alpha1` (`M = 3, s = 5`) +
`noTrig_h4_untrapped_s2_arith`. -/
theorem noTrig_close_s1_4_untrapped_s2_eq5 (ctx : CaseIICtx) (htop : CaseIITopData ctx)
    (hlow : ∀ h ∈ Finset.Icc 1 3, layerW ctx.F h ≤ ctx.Δ + layerW ctx.F' h)
    (w₁ : TrappedWitness ctx 4) (hNT₁ : IsNoTrigBounded w₁) (hb_pos : 1 ≤ w₁.b_star)
    (hs5_D : 5 ≤ ctx.D) (hs5_notT : 5 ∉ ctx.T) (hs5_notZO : ¬ IsZOCovered ctx 5)
    (hzo_hi : ∀ h ∈ Finset.Icc 6 ctx.D, IsZOCovered ctx h) : ctx.Goal := by
  have hKb₁ := ctx.hK_bounds w₁.hK
  have ⟨hW1_sub, hW1_pos⟩ := w₁.hWh_sub_Δ
  have hu1_2 := hNT₁.1; have hv1_2 := hNT₁.2.1; have huv1 := w₁.huv
  have hone1 : w₁.u - 1 = 1 ∨ w₁.v - 1 = 1 := by omega
  have hbon2 : 2 ≤ ctx.Bonus := bonus_ge2_of_bdry_pos ctx htop w₁.hK hb_pos
  have hKs2 : 2 ≤ ctx.Ks.length :=
    htop.hb_pos_Ks2 (le_trans hb_pos (List.le_sum_of_mem (List.mem_map_of_mem w₁.hK)))
  obtain ⟨u₂, v₂, G₂, hu₂, hv₂, huv₂, hnotEE₂, hG₂, hobs₂⟩ :=
    untrapped_bad_multi_obstruction ctx (Finset.mem_Icc.mpr ⟨by omega, hs5_D⟩) hs5_notT hs5_notZO w₁.hK hKs2
  have hone2 : u₂ - 1 = 1 ∨ v₂ - 1 = 1 := by
    by_cases h3 : u₂ = 3
    · exfalso; have : v₂ = 3 := by omega
      exact hnotEE₂ ⟨by rw [h3]; decide, by rw [this]; decide⟩
    · omega
  have hS₂_surp : layerW ctx.F 5 + (w₁.w_star + G₂ - (2 * w₁.w_star + 1 + w₁.b_star) / 3) ≤
      ctx.Δ + tauAB ctx.H (u₂ - 1) (v₂ - 1) := by
    have hw_eq : w₁.K_star.card / 2 = w₁.w_star := rfl
    have hb_eq : bdryDef ctx.G ctx.D w₁.K_star = w₁.b_star := rfl
    rw [hw_eq, hb_eq] at hobs₂
    have hq_u : gap2Q w₁.w_star w₁.b_star u₂ ≤ (2 * w₁.w_star + 1 + w₁.b_star) / 3 := by
      unfold gap2Q; exact Nat.div_le_div_left (by omega) (by omega)
    have hq_v : gap2Q w₁.w_star w₁.b_star v₂ ≤ (2 * w₁.w_star + 1 + w₁.b_star) / 3 := by
      unfold gap2Q; exact Nat.div_le_div_left (by omega) (by omega)
    have hWs5_le : layerW ctx.F 5 ≤ ctx.Δ + layerW ctx.F' 5 := by
      by_contra hgt; push Not at hgt
      exact hs5_notT (mem_trappedLayers_iff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hs5_D⟩, hgt⟩)
    by_cases h5pos : ctx.Δ < layerW ctx.F 5
    · rcases hobs₂ with h | h <;> omega
    · rcases hobs₂ with h | h <;> omega
  set E₁ := layerW ctx.F 4 - ctx.Δ
  set E₂ := layerW ctx.F 5 - ctx.Δ
  set S₂ := w₁.w_star + G₂ - (2 * w₁.w_star + 1 + w₁.b_star) / 3
  have hWs5_le : layerW ctx.F 5 ≤ ctx.Δ + layerW ctx.F' 5 := by
    by_contra hgt; push Not at hgt
    exact hs5_notT (mem_trappedLayers_iff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hs5_D⟩, hgt⟩)
  have hF'4_ge : E₂ ≤ layerW ctx.F' 4 := by
    have hanti := layerW_shiftFam_antitone (k := ctx.k) ctx.hn ctx.hm ctx.hS' (by omega : 1 ≤ 4) (by omega : 4 ≤ 5)
    change layerW ctx.F' 5 ≤ layerW ctx.F' 4 at hanti
    dsimp only [E₂]; omega
  by_cases hM4 : E₁ - E₂ + 1 ≤ S₂
  · -- Close via `degree_peel_sum_topTau_zero_alpha1` at `M = 4`!
    let αf : ℕ → ℕ := fun h => if hh : h ∈ Finset.Icc 6 ctx.D then (hzo_hi h hh).choose else 0
    let βf : ℕ → ℕ := fun h => if hh : h ∈ Finset.Icc 6 ctx.D then (hzo_hi h hh).choose_spec.choose else 0
    have hpeel := degree_peel_sum_topTau_zero_alpha1 (D := ctx.D) (M := 4)
      (α₀ := u₂ - 1) (β₀ := v₂ - 1) (by omega) (by omega) hone2
      ctx.hn ctx.hm ctx.hS' ctx.hH_arr ctx.hIH ctx.hF'_lt αf βf
      (fun h hh => by
        simp only [αf, βf, dif_pos hh]
        exact ⟨(hzo_hi h hh).choose_spec.choose_spec.1, (hzo_hi h hh).choose_spec.choose_spec.2.1⟩)
    change (∑ h ∈ Finset.Icc 1 4, layerW ctx.F' h) + tauAB ctx.H (u₂ - 1) (v₂ - 1) +
      (∑ h ∈ Finset.Icc 6 ctx.D, tauAB ctx.H (αf h) (βf h)) ≤ ctx.H.edgeSet.ncard + (if 4 = 3 then 1 else 4 / 2 + 1) at hpeel
    have hsplit : ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h =
        (∑ h ∈ Finset.Icc 1 4, layerW ctx.F h) + layerW ctx.F 5 + ∑ h ∈ Finset.Icc 6 ctx.D, layerW ctx.F h :=
      sum_Icc_split_M_M1 (fun h => layerW ctx.F h) (M := 4) (D := ctx.D) (by omega) hs5_D
    have hIcc4 : Finset.Icc 1 4 = insert 4 (Finset.Icc 1 3) := by ext x; simp; omega
    have hsum13 : ∑ h ∈ Finset.Icc 1 3, layerW ctx.F h ≤ 3 * ctx.Δ + ∑ h ∈ Finset.Icc 1 3, layerW ctx.F' h := by
      calc ∑ h ∈ Finset.Icc 1 3, layerW ctx.F h
          ≤ ∑ h ∈ Finset.Icc 1 3, (ctx.Δ + layerW ctx.F' h) := Finset.sum_le_sum hlow
        _ = 3 * ctx.Δ + ∑ h ∈ Finset.Icc 1 3, layerW ctx.F' h := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]; simp
    have hsum14 : ∑ h ∈ Finset.Icc 1 4, layerW ctx.F h ≤
        4 * ctx.Δ + (E₁ - E₂) + ∑ h ∈ Finset.Icc 1 4, layerW ctx.F' h := by
      rw [hIcc4, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      dsimp only [E₁, E₂] at *; omega
    have hsum6 : ∑ h ∈ Finset.Icc 6 ctx.D, layerW ctx.F h ≤
        (ctx.D - 5) * ctx.Δ + ∑ h ∈ Finset.Icc 6 ctx.D, tauAB ctx.H (αf h) (βf h) := by
      calc ∑ h ∈ Finset.Icc 6 ctx.D, layerW ctx.F h
          ≤ ∑ h ∈ Finset.Icc 6 ctx.D, (ctx.Δ + tauAB ctx.H (αf h) (βf h)) :=
            Finset.sum_le_sum (fun h hh => by simp only [αf, βf, dif_pos hh]; exact (hzo_hi h hh).choose_spec.choose_spec.2.2)
        _ = (ctx.D - 5) * ctx.Δ + ∑ h ∈ Finset.Icc 6 ctx.D, tauAB ctx.H (αf h) (βf h) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, smul_eq_mul]
            congr 1
    have hD_mul : 4 * ctx.Δ + ctx.Δ + (ctx.D - 5) * ctx.Δ = ctx.D * ctx.Δ := by
      have : 4 + 1 + (ctx.D - 5) = ctx.D := by omega
      calc 4 * ctx.Δ + ctx.Δ + (ctx.D - 5) * ctx.Δ = (4 + 1 + (ctx.D - 5)) * ctx.Δ := by ring
        _ = ctx.D * ctx.Δ := by rw [this]
    have hbon : ctx.need + ctx.Bonus = ctx.E_const := by have := ctx.hneed; dsimp only [CaseIICtx.Bonus]; omega
    have htot : ctx.D * ctx.Δ + ctx.E_const + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard := ctx.he_tot
    change (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤ ctx.G.edgeSet.ncard
    norm_num at hpeel; omega
  · -- `S₂ < E₁ - E₂ + 1`, so `E₂ + S₂ ≤ E₁`; apply `noTrig_h4_untrapped_s2_arith` + `trig_close_topTau_skip_alpha1`!
    have hhi_zero : ∀ h ∈ Finset.Icc 6 ctx.D,
        ∃ α β, α + β = h - 1 ∧ layerW ctx.F h + 0 ≤ ctx.Δ + tauAB ctx.H α β := fun h hh => by
      obtain ⟨α, β, hs, _, hle⟩ := hzo_hi h hh; exact ⟨α, β, hs, by simpa using hle⟩
    have hclose_skip5 : ∀ S₁ : ℕ, layerW ctx.F 4 + S₁ ≤ ctx.Δ + tauAB ctx.H (w₁.u - 1) (w₁.v - 1) →
        E₂ ≤ S₁ + 1 → ctx.Goal := fun S₁ hS₁ hle => by
      refine trig_close_topTau_skip_alpha1 ctx (M := 3) (s := 5) (α₀ := w₁.u - 1) (β₀ := w₁.v - 1)
        le_rfl (by omega) hs5_D (by omega) hone1 hlow (fun h hh => by simp at hh)
        (fun _ => 0) hhi_zero ?_
      simp only [Finset.sum_const_zero, add_zero]
      change layerW ctx.F 4 + layerW ctx.F 5 + (if 3 = 3 then 1 else 3 / 2 + 1) ≤ _
      simp only [↓reduceIte]; dsimp only [E₂] at hle; omega
    obtain ⟨bR, bB, hbRB, hRed, hBlue, _, _⟩ := witness_smart_bRB w₁ hu1_2 hv1_2
    have hb_lt : 3 * w₁.b_star < 2 * w₁.w_star := by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega
    have hsum_xy : w₁.w_star + 2 ≤ w₁.x_u + w₁.y_v := by omega
    have hE2_S2 : E₂ + S₂ ≤ E₁ := by omega
    by_cases hu2eq : w₁.u = 2
    · have hv3eq : w₁.v = 3 := by omega
      have hx : w₁.x_u ≤ (2 * w₁.w_star + 1 + w₁.b_star) / 3 := by simpa [hu2eq] using hNT₁.2.2.1
      have hy : w₁.y_v ≤ (2 * w₁.w_star + 1 + w₁.b_star) / 4 := by simpa [hv3eq] using hNT₁.2.2.2
      rcases noTrig_h4_untrapped_s2_arith (w := w₁.w_star) (b := w₁.b_star) (G := G₂)
          hKb₁.2.2.1 hb_lt hG₂ hx hy hsum_xy hbRB with
        h0 | ⟨t, ht1, ht2, ht3, ht4⟩ | ⟨t, ht1, ht2, ht3, ht4⟩
      · exact hclose_skip5 0 (by simpa using noTrig_layerW_le_add_tauAB ctx w₁.hhT w₁ hu1_2 hv1_2)
          (by change w₁.x_u + w₁.y_v - 1 - w₁.w_star ≤ S₂ + 1 at h0; omega)
      · have hd : (2 * w₁.w_star + 1 - t + (bR - t)) / (w₁.u + 1) = (2 * w₁.w_star + 1 - t + (bR - t)) / 3 := by rw [hu2eq]
        have hs := hRed t ht1 ht2 (by rw [hd]; exact ht3)
        rw [hd] at hs
        exact hclose_skip5 _ hs (by change w₁.x_u + w₁.y_v - 1 - w₁.w_star ≤ _ + S₂ + 1 at ht4; omega)
      · have hd : (2 * w₁.w_star + 1 - t + (bB - t)) / (w₁.v + 1) = (2 * w₁.w_star + 1 - t + (bB - t)) / 4 := by rw [hv3eq]
        have hs := hBlue t ht1 ht2 (by rw [hd]; exact ht3)
        rw [hd] at hs
        exact hclose_skip5 _ hs (by change w₁.x_u + w₁.y_v - 1 - w₁.w_star ≤ _ + S₂ + 1 at ht4; omega)
    · have hu3eq : w₁.u = 3 := by omega
      have hv2eq : w₁.v = 2 := by omega
      have hy : w₁.y_v ≤ (2 * w₁.w_star + 1 + w₁.b_star) / 3 := by simpa [hv2eq] using hNT₁.2.2.2
      have hx : w₁.x_u ≤ (2 * w₁.w_star + 1 + w₁.b_star) / 4 := by simpa [hu3eq] using hNT₁.2.2.1
      rcases noTrig_h4_untrapped_s2_arith (w := w₁.w_star) (b := w₁.b_star) (G := G₂)
          hKb₁.2.2.1 hb_lt hG₂ hy hx (by omega) (by omega : bB + bR ≤ w₁.b_star) with
        h0 | ⟨t, ht1, ht2, ht3, ht4⟩ | ⟨t, ht1, ht2, ht3, ht4⟩
      · exact hclose_skip5 0 (by simpa using noTrig_layerW_le_add_tauAB ctx w₁.hhT w₁ hu1_2 hv1_2)
          (by change w₁.y_v + w₁.x_u - 1 - w₁.w_star ≤ S₂ + 1 at h0; omega)
      · have hd : (2 * w₁.w_star + 1 - t + (bB - t)) / (w₁.v + 1) = (2 * w₁.w_star + 1 - t + (bB - t)) / 3 := by rw [hv2eq]
        have hs := hBlue t ht1 ht2 (by rw [hd]; exact ht3)
        rw [hd] at hs
        exact hclose_skip5 _ hs (by change w₁.y_v + w₁.x_u - 1 - w₁.w_star ≤ _ + S₂ + 1 at ht4; omega)
      · have hd : (2 * w₁.w_star + 1 - t + (bR - t)) / (w₁.u + 1) = (2 * w₁.w_star + 1 - t + (bR - t)) / 4 := by rw [hu3eq]
        have hs := hRed t ht1 ht2 (by rw [hd]; exact ht3)
        rw [hd] at hs
        exact hclose_skip5 _ hs (by change w₁.y_v + w₁.x_u - 1 - w₁.w_star ≤ _ + S₂ + 1 at ht4; omega)

/-- Universal monotonicity of `tauAB` across layers: whenever `α₂ + β₂ < α₁ + β₁`,
any `(α₂, β₂)`-colorable subgraph has max degree `≤ α₂ + β₂ < α₁ + β₁`, hence is
`(α₁, β₁)`-colorable by `hasABColoring_of_deg_lt_add`. -/
lemma tauAB_le_tauAB_of_add_lt {N α₁ β₁ α₂ β₂ : ℕ} {H : SimpleGraph (Fin N)}
    (hlt : α₂ + β₂ < α₁ + β₁) :
    tauAB H α₁ β₁ ≤ tauAB H α₂ β₂ := by
  obtain ⟨U, hcol, hcard⟩ := exists_min_tauAB H α₂ β₂
  rw [← hcard]
  refine tauAB_le_of_coloring (hasABColoring_of_deg_lt_add (fun v => ?_))
  obtain ⟨R, hRle, hRdeg, hBdeg⟩ := hcol
  set G' := deleteVertsEdges H U
  have hsub : G'.neighborFinset v ⊆ R.neighborFinset v ∪ (G' \ R).neighborFinset v := by
    intro w hw
    rw [Finset.mem_union, mem_neighborFinset, mem_neighborFinset]
    rw [mem_neighborFinset] at hw
    by_cases hR : R.Adj v w
    · exact Or.inl hR
    · exact Or.inr ⟨hw, hR⟩
  have hdeg : G'.degree v ≤ R.degree v + (G' \ R).degree v := by
    calc G'.degree v = (G'.neighborFinset v).card := (G'.card_neighborFinset_eq_degree v).symm
      _ ≤ (R.neighborFinset v ∪ (G' \ R).neighborFinset v).card := Finset.card_le_card hsub
      _ ≤ (R.neighborFinset v).card + ((G' \ R).neighborFinset v).card := Finset.card_union_le _ _
      _ = R.degree v + (G' \ R).degree v := by
          rw [R.card_neighborFinset_eq_degree v, (G' \ R).card_neighborFinset_eq_degree v]
  have := hRdeg v; have := hBdeg v; omega

/-- Closes the residual leaf `noTrig_close_s1_4_untrapped_s2_bpos_two_bad`:
`s₁ = 4 (M = 3)`, `s₂ ≥ 5`, `s₂ ∉ ctx.T`, `1 ≤ w₁.b_star`, and `Bad = {4, s₂}`. -/
theorem noTrig_close_s1_4_untrapped_s2_bpos_two_bad_rem (ctx : CaseIICtx) (htop : CaseIITopData ctx)
    (hallNT : ∀ h ∈ ctx.T, ¬ IsZOCovered ctx h → ∃ w : TrappedWitness ctx h, IsNoTrigBounded w)
    (hlow : ∀ h ∈ Finset.Icc 1 3, layerW ctx.F h ≤ ctx.Δ + layerW ctx.F' h)
    (w₁ : TrappedWitness ctx 4) (hNT₁ : IsNoTrigBounded w₁) (hb_pos : 1 ≤ w₁.b_star)
    {s₂ : ℕ} (hs₂_lo : 5 ≤ s₂) (hs₂_D : s₂ ≤ ctx.D)
    (hzo_mid : ∀ h ∈ Finset.Icc 5 (s₂ - 1), IsZOCovered ctx h)
    (hs₂_notT : s₂ ∉ ctx.T) (hs₂_notZO : ¬ IsZOCovered ctx s₂)
    (hzo_hi : ∀ h ∈ Finset.Icc (s₂ + 1) ctx.D, IsZOCovered ctx h) : ctx.Goal := by
  by_cases hs5 : s₂ = 5
  · subst hs5
    exact noTrig_close_s1_4_untrapped_s2_eq5 ctx htop hlow w₁ hNT₁ hb_pos hs₂_D hs₂_notT hs₂_notZO hzo_hi
  have hs6 : 6 ≤ s₂ := by omega
  have hKb₁ := ctx.hK_bounds w₁.hK
  have ⟨_, hW1_pos⟩ := w₁.hWh_sub_Δ
  have hu1_2 := hNT₁.1; have hv1_2 := hNT₁.2.1; have huv1 := w₁.huv
  have hone1 : w₁.u - 1 = 1 ∨ w₁.v - 1 = 1 := by omega
  have hbon2 : 2 ≤ ctx.Bonus := bonus_ge2_of_bdry_pos ctx htop w₁.hK hb_pos
  have hKs2 : 2 ≤ ctx.Ks.length :=
    htop.hb_pos_Ks2 (le_trans hb_pos (List.le_sum_of_mem (List.mem_map_of_mem w₁.hK)))
  obtain ⟨u₂, v₂, G₂, hu₂, hv₂, huv₂, _, hG₂, hobs₂⟩ :=
    untrapped_bad_multi_obstruction ctx (Finset.mem_Icc.mpr ⟨by omega, hs₂_D⟩) hs₂_notT hs₂_notZO w₁.hK hKs2
  set E₁ := layerW ctx.F 4 - ctx.Δ
  set E₂ := layerW ctx.F s₂ - ctx.Δ
  set S₂ := w₁.w_star + G₂ - (2 * w₁.w_star + 1 + w₁.b_star) / 3
  have hS₂_surp : layerW ctx.F s₂ + S₂ ≤ ctx.Δ + tauAB ctx.H (u₂ - 1) (v₂ - 1) := by
    have hw_eq : w₁.K_star.card / 2 = w₁.w_star := rfl
    have hb_eq : bdryDef ctx.G ctx.D w₁.K_star = w₁.b_star := rfl
    rw [hw_eq, hb_eq] at hobs₂
    have hq_u : gap2Q w₁.w_star w₁.b_star u₂ ≤ (2 * w₁.w_star + 1 + w₁.b_star) / 3 := by
      unfold gap2Q; exact Nat.div_le_div_left (by omega) (by omega)
    have hq_v : gap2Q w₁.w_star w₁.b_star v₂ ≤ (2 * w₁.w_star + 1 + w₁.b_star) / 3 := by
      unfold gap2Q; exact Nat.div_le_div_left (by omega) (by omega)
    by_cases hs2pos : ctx.Δ < layerW ctx.F s₂
    · rcases hobs₂ with h | h <;> dsimp only [S₂] <;> omega
    · rcases hobs₂ with h | h <;> dsimp only [S₂] <;> omega
  by_cases hskip4 : E₁ ≤ S₂ + 2
  · exact trig_close_skip_M1_single_surp ctx hallNT (M := 3) (s₂ := s₂) (α₂ := u₂ - 1) (β₂ := v₂ - 1)
      (S := S₂) (by omega) (by omega) hs₂_D hlow (by omega) hS₂_surp (by change layerW ctx.F 4 ≤ _; omega)
  have hS₂_ge_wq : w₁.w_star - (2 * w₁.w_star + 1 + w₁.b_star) / 3 ≤ S₂ := by dsimp only [S₂]; omega
  -- Either `E₂ + S₂ < E₁` (direct skip `s₂`) or `E₁ ≤ E₂ + S₂` (inherit `E₂ + S₂` at `s₂ - 1` via `tauAB_le_tauAB_of_add_lt`):
  have hmid_mem : s₂ - 1 ∈ Finset.Icc 5 (s₂ - 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  have hW_mid_le : layerW ctx.F (s₂ - 1) ≤ layerW ctx.F 4 :=
    layerW_shiftFam_antitone ctx.hn ctx.hm ctx.hS (by omega) (by omega)
  by_cases hE2_small : E₂ + S₂ < E₁
  · have hE₂_hi : E₂ + (w₁.w_star - (2 * w₁.w_star + 1 + w₁.b_star) / 3) + 1 ≤ E₁ := by omega
    have hhi_zero : ∀ h ∈ Finset.Icc (s₂ + 1) ctx.D,
        ∃ α β, α + β = h - 1 ∧ layerW ctx.F h + 0 ≤ ctx.Δ + tauAB ctx.H α β := fun h hh => by
      obtain ⟨α, β, hs, _, hle⟩ := hzo_hi h hh; exact ⟨α, β, hs, by simpa using hle⟩
    obtain ⟨G₁, bR, bB, hbRB, hG₁, _, hE₁_hi, hres₁⟩ := w4_smart_bRB_or_fail_rem htop w₁ hNT₁ (E₂ - 1)
    rcases hres₁ with hok₁ | hf₁
    · refine trig_close_topTau_skip_alpha1 ctx (M := 3) (s := s₂) (α₀ := w₁.u - 1) (β₀ := w₁.v - 1)
        le_rfl hs₂_lo hs₂_D (by omega) hone1 hlow hzo_mid (fun _ => 0) hhi_zero ?_
      simp only [Finset.sum_const_zero, add_zero]
      change layerW ctx.F 4 + layerW ctx.F s₂ + (if 3 = 3 then 1 else 3 / 2 + 1) ≤ _
      simp only [↓reduceIte]; dsimp only [E₂] at hok₁; omega
    · have hb_lt : 3 * w₁.b_star < 2 * w₁.w_star := by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega
      have hG₁_le : w₁.b_star ≤ 6 * G₁ + 1 := by
        rcases hG₁ with h0 | hle
        · omega
        · exact hle
      exact False.elim (noTrig_s1_4_untrapped_bpos_rem_arith hb_pos hb_lt hbRB hG₁_le hE₁_hi (by omega) hf₁)
  · -- `E₁ ≤ E₂ + S₂`: `s₂ - 1` inherits `E₂ + S₂ ≤ tauAB ctx.H (αf (s₂ - 1)) (βf (s₂ - 1))`!
    set T := E₁ - S₂
    have hT_hi : T + (w₁.w_star - (2 * w₁.w_star + 1 + w₁.b_star) / 3) ≤ E₁ := by
      dsimp only [T]; omega
    obtain ⟨G₁, bR, bB, hbRB, hG₁, _, hE₁_hi, hres₁⟩ := w4_smart_bRB_or_fail_rem htop w₁ hNT₁ (T - 1)
    rcases hres₁ with hok₁ | hf₁
    · let αf : ℕ → ℕ := fun h =>
        if h1 : h ∈ Finset.Icc 5 (s₂ - 1) then (hzo_mid h h1).choose
        else if h2 : h ∈ Finset.Icc (s₂ + 1) ctx.D then (hzo_hi h h2).choose else 0
      let βf : ℕ → ℕ := fun h =>
        if h1 : h ∈ Finset.Icc 5 (s₂ - 1) then (hzo_mid h h1).choose_spec.choose
        else if h2 : h ∈ Finset.Icc (s₂ + 1) ctx.D then (hzo_hi h h2).choose_spec.choose else 0
      have hpeel := degree_peel_sum_topTau_skip_alpha1 (D := ctx.D) (M := 3) (s := s₂)
        (α₀ := w₁.u - 1) (β₀ := w₁.v - 1) le_rfl hs₂_lo (by omega) hone1
        ctx.hn ctx.hm ctx.hS' ctx.hH_arr ctx.hIH ctx.hF'_lt αf βf
        (fun h hh => by
          simp only [αf, βf, dif_pos hh]
          exact ⟨(hzo_mid h hh).choose_spec.choose_spec.1, (hzo_mid h hh).choose_spec.choose_spec.2.1⟩)
        (fun h hh => by
          have hnot : h ∉ Finset.Icc 5 (s₂ - 1) := by
            simp only [Finset.mem_Icc]; have := (Finset.mem_Icc.mp hh).1; omega
          simp only [αf, βf, dif_neg hnot, dif_pos hh]
          exact (hzo_hi h hh).choose_spec.choose_spec.1)
      change (∑ h ∈ Finset.Icc 1 3, layerW ctx.F' h) + tauAB ctx.H (w₁.u - 1) (w₁.v - 1) +
        (∑ h ∈ Finset.Icc 5 (s₂ - 1), tauAB ctx.H (αf h) (βf h)) +
        (∑ h ∈ Finset.Icc (s₂ + 1) ctx.D, tauAB ctx.H (αf h) (βf h)) ≤
        ctx.H.edgeSet.ncard + 1 at hpeel
      have hmid_tau_ge : tauAB ctx.H (u₂ - 1) (v₂ - 1) ≤ tauAB ctx.H (αf (s₂ - 1)) (βf (s₂ - 1)) := by
        apply tauAB_le_tauAB_of_add_lt
        simp only [αf, βf, dif_pos hmid_mem]
        have hs := (hzo_mid (s₂ - 1) hmid_mem).choose_spec.choose_spec.1
        omega
      have hlow_sum : ∑ h ∈ Finset.Icc 1 3, layerW ctx.F h ≤
          3 * ctx.Δ + ∑ h ∈ Finset.Icc 1 3, layerW ctx.F' h := by
        calc ∑ h ∈ Finset.Icc 1 3, layerW ctx.F h
            ≤ ∑ h ∈ Finset.Icc 1 3, (ctx.Δ + layerW ctx.F' h) := Finset.sum_le_sum hlow
          _ = 3 * ctx.Δ + ∑ h ∈ Finset.Icc 1 3, layerW ctx.F' h := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, smul_eq_mul]
      have hmid_sum : (∑ h ∈ Finset.Icc 5 (s₂ - 1), layerW ctx.F h) + (E₂ + S₂ - E₁) ≤
          (s₂ - 5) * ctx.Δ + ∑ h ∈ Finset.Icc 5 (s₂ - 1), tauAB ctx.H (αf h) (βf h) := by
        have h1 := Finset.add_sum_erase (Finset.Icc 5 (s₂ - 1)) (fun h => layerW ctx.F h) hmid_mem
        have h2 := Finset.add_sum_erase (Finset.Icc 5 (s₂ - 1)) (fun h => tauAB ctx.H (αf h) (βf h)) hmid_mem
        have hrest : ∑ h ∈ (Finset.Icc 5 (s₂ - 1)).erase (s₂ - 1), layerW ctx.F h ≤
            (s₂ - 6) * ctx.Δ + ∑ h ∈ (Finset.Icc 5 (s₂ - 1)).erase (s₂ - 1), tauAB ctx.H (αf h) (βf h) := by
          calc ∑ h ∈ (Finset.Icc 5 (s₂ - 1)).erase (s₂ - 1), layerW ctx.F h
              ≤ ∑ h ∈ (Finset.Icc 5 (s₂ - 1)).erase (s₂ - 1), (ctx.Δ + tauAB ctx.H (αf h) (βf h)) :=
                Finset.sum_le_sum (fun h hh => by
                  have hm := Finset.mem_of_mem_erase hh
                  simp only [αf, βf, dif_pos hm]
                  exact (hzo_mid h hm).choose_spec.choose_spec.2.2)
            _ = (s₂ - 6) * ctx.Δ + ∑ h ∈ (Finset.Icc 5 (s₂ - 1)).erase (s₂ - 1), tauAB ctx.H (αf h) (βf h) := by
                rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
                    Finset.card_erase_of_mem hmid_mem, Nat.card_Icc]
                have : s₂ - 1 + 1 - 5 - 1 = s₂ - 6 := by omega
                rw [this]
        have hΔ_s : ctx.Δ + (s₂ - 6) * ctx.Δ = (s₂ - 5) * ctx.Δ := by
          have : 1 + (s₂ - 6) = s₂ - 5 := by omega
          calc ctx.Δ + (s₂ - 6) * ctx.Δ = (1 + (s₂ - 6)) * ctx.Δ := by ring
            _ = (s₂ - 5) * ctx.Δ := by rw [this]
        omega
      have hhi_sum : ∑ h ∈ Finset.Icc (s₂ + 1) ctx.D, layerW ctx.F h ≤
          (ctx.D - s₂) * ctx.Δ + ∑ h ∈ Finset.Icc (s₂ + 1) ctx.D, tauAB ctx.H (αf h) (βf h) := by
        calc ∑ h ∈ Finset.Icc (s₂ + 1) ctx.D, layerW ctx.F h
            ≤ ∑ h ∈ Finset.Icc (s₂ + 1) ctx.D, (ctx.Δ + tauAB ctx.H (αf h) (βf h)) :=
              Finset.sum_le_sum (fun h hh => by
                have hnot : h ∉ Finset.Icc 5 (s₂ - 1) := by
                  simp only [Finset.mem_Icc]; have := (Finset.mem_Icc.mp hh).1; omega
                simp only [αf, βf, dif_neg hnot, dif_pos hh]
                exact (hzo_hi h hh).choose_spec.choose_spec.2.2)
          _ = (ctx.D - s₂) * ctx.Δ + ∑ h ∈ Finset.Icc (s₂ + 1) ctx.D, tauAB ctx.H (αf h) (βf h) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, smul_eq_mul]
              have : ctx.D + 1 - (s₂ + 1) = ctx.D - s₂ := by omega
              rw [this]
      have hsplit := sum_Icc_split_skip (fun h => layerW ctx.F h) (M := 4) (s := s₂) (by omega) (by omega) hs₂_D
      change ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h =
        (∑ h ∈ Finset.Icc 1 4, layerW ctx.F h) + (∑ h ∈ Finset.Icc 5 (s₂ - 1), layerW ctx.F h) +
        layerW ctx.F s₂ + ∑ h ∈ Finset.Icc (s₂ + 1) ctx.D, layerW ctx.F h at hsplit
      have hIcc4 : ∑ h ∈ Finset.Icc 1 4, layerW ctx.F h =
          (∑ h ∈ Finset.Icc 1 3, layerW ctx.F h) + layerW ctx.F 4 := by
        have h1 : Finset.Icc 1 4 = insert 4 (Finset.Icc 1 3) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [h1, Finset.sum_insert (by simp), add_comm]
      have hD_mul : 3 * ctx.Δ + ctx.Δ + (s₂ - 5) * ctx.Δ + ctx.Δ + (ctx.D - s₂) * ctx.Δ = ctx.D * ctx.Δ := by
        have : 3 + 1 + (s₂ - 5) + 1 + (ctx.D - s₂) = ctx.D := by omega
        calc 3 * ctx.Δ + ctx.Δ + (s₂ - 5) * ctx.Δ + ctx.Δ + (ctx.D - s₂) * ctx.Δ
            = (3 + 1 + (s₂ - 5) + 1 + (ctx.D - s₂)) * ctx.Δ := by ring
          _ = ctx.D * ctx.Δ := by rw [this]
      have he_tot : ctx.D * ctx.Δ + ctx.E_const + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard := ctx.he_tot
      have hbon : ctx.need + ctx.Bonus = ctx.E_const := by
        have := ctx.hneed; dsimp only [CaseIICtx.Bonus]; omega
      change (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤ ctx.G.edgeSet.ncard
      have hs2_le : layerW ctx.F s₂ ≤ ctx.Δ + E₂ := by dsimp only [E₂]; omega
      have hT_add : E₂ + 1 ≤ (T - 1) + (E₂ + S₂ - E₁) + ctx.Bonus := by
        dsimp only [T]; omega
      linarith
    · have hb_lt : 3 * w₁.b_star < 2 * w₁.w_star := by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega
      have hG₁_le : w₁.b_star ≤ 6 * G₁ + 1 := by
        rcases hG₁ with h0 | hle
        · omega
        · exact hle
      exact False.elim (noTrig_s1_4_untrapped_bpos_rem_arith hb_pos hb_lt hbRB hG₁_le hE₁_hi hT_hi hf₁)

end Erdos561
