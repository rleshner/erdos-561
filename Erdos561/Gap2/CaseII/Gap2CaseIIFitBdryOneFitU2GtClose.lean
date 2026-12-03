module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOneFitU2Gt

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-! ### 1. Layer-1 `Z + H₀` Bound & `V ≥ 2` Achiever under `hnoRedFB` -/

/-- Layer-1 upper bound via `ctx.h1_untrapped` and peeling `Z` from `ctx.H`. -/
lemma fitBdry_f1_le_Z_H0 (ctx : CaseIICtx) (Z : Finset (Fin ctx.N)) :
    layerW ctx.F 1 ≤ ctx.Δ + Z.card + (deleteVertsEdges ctx.H Z).edgeSet.ncard := by
  have hW1_le : layerW ctx.F 1 ≤ ctx.Δ + layerW ctx.F' 1 := ctx.h1_untrapped
  have h1 := layerW_shiftFam_drop_card_le (k := ctx.k) ctx.hn ctx.hm ctx.hS' le_rfl Z.card
  have hH₀_arr : ArrowsFam (deleteVertsEdges ctx.H Z)
      (shiftFam ctx.n ctx.m (ctx.d + ctx.Δ + Z.card)
        (finsetAdd ctx.S' (Finset.range (Z.card + 1))) ctx.k) :=
    arrowsFam_shiftFam_deleteVertsEdges ctx.hn ctx.hm ctx.hS' ctx.hH_arr Z
  have hS₀ : ∀ x ∈ finsetAdd ctx.S' (Finset.range (Z.card + 1)), x ≤ ctx.d + ctx.Δ + Z.card := by
    intro x hx; rcases mem_finsetAdd_iff.mp hx with ⟨u, hu, v, hv, rfl⟩
    have := ctx.hS' u hu; have := Finset.mem_range.mp hv; omega
  have hL₀ : targetLFam (shiftFam ctx.n ctx.m (ctx.d + ctx.Δ + Z.card)
      (finsetAdd ctx.S' (Finset.range (Z.card + 1))) ctx.k) < ctx.L_bound :=
    lt_of_le_of_lt (targetLFam_shiftFam_full_shift_le ctx.hn ctx.hm ctx.hS' Z.card) ctx.hF'_lt
  have hIH₀ := le_trans (sum_layerW_Icc_le_targetLFam
    (isValidFam_shiftFam ctx.hn ctx.hm _ _ ctx.k) 1) (ctx.hIH le_rfl ctx.hn ctx.hm hS₀ hH₀_arr hL₀)
  have h11 : Finset.Icc 1 1 = {1} := by decide
  rw [h11, Finset.sum_singleton] at hIH₀
  change layerW ctx.F' 1 ≤ _ at h1
  omega

/-- If `H` arrows `(starForestL a, starForestL b)` with `1 ≤ countGe a h` (`2 ≤ h`) and
`1 ≤ b.length`, then `countGe a h + b.length - 1 ≤ tauAB H (h - 1) 0`. -/
lemma arrows_starForest_v1_le_tauAB {N : ℕ} {H : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows H (starForestL a) (starForestL b))
    {h : ℕ} (hh : 2 ≤ h) (ha_pos : 1 ≤ countGe a h) (hb_pos : 1 ≤ b.length) :
    countGe a h + b.length - 1 ≤ tauAB H (h - 1) 0 := by
  by_contra hlt; push Not at hlt
  obtain ⟨S, hS_col, hS_card⟩ := exists_min_tauAB H (h - 1) 0
  have hS_lt : S.card < countGe a h + b.length - 1 := by omega
  obtain ⟨S_B, hSB_sub, hSB_card⟩ :=
    Finset.exists_subset_card_eq (Nat.min_le_right (b.length - 1) S.card)
  let B : SimpleGraph (Fin N) := {
    Adj := fun u v => H.Adj u v ∧ (u ∈ S_B ∨ v ∈ S_B)
    symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
    loopless := ⟨fun _ h => H.loopless.irrefl _ h.1⟩
  }
  have hB_le : B ≤ H := fun _ _ h => h.1
  have hnoB : ¬ Nonempty ((starForestL b).Copy B) := by
    rintro ⟨cB⟩
    have hall : Finset.univ ⊆ Finset.univ.filter (fun i : Fin b.length =>
        ∃ l : Fin (b[i] + 1), cB ⟨i, l⟩ ∈ S_B) := by
      intro i _
      have hpos : 0 < b[i] := hb.2.1 b[i] (List.getElem_mem _)
      let l0 : Fin b[i] := ⟨0, hpos⟩
      have hadj := (cB.toHom.map_rel
        (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) i l0)).2
      rcases hadj with h0 | hl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, h0⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, l0.succ, hl⟩
    have hle := le_trans (Finset.card_le_card hall) (stars_touching_le_card cB S_B)
    rw [Finset.card_univ, Fintype.card_fin] at hle
    omega
  obtain ⟨cR⟩ := (hArr (H \ B) (fun _ _ h => h.1)).resolve_right (by
    rintro ⟨cB⟩; exact hnoB ⟨{
      toHom := {
        toFun := cB.toHom
        map_rel' := fun hadj => by
          have ⟨hH, hnot⟩ := cB.toHom.map_rel hadj
          by_contra hnotB; exact hnot ⟨hH, hnotB⟩
      }
      injective' := cB.injective
    }⟩)
  -- Every `≥ h`-star of `a` in `H \ B` must touch `S \ S_B`, since `deleteVertsEdges H S` has max degree `≤ h - 1`.
  have hdeg_del : ∀ v : Fin N, (deleteVertsEdges H S).degree v ≤ h - 1 := by
    rcases hS_col with ⟨R₀, hR₀_le, hR₀_deg, hB₀_deg⟩
    intro v
    have hle_eq : deleteVertsEdges H S ≤ R₀ := fun u w huw => by
      by_contra hnotR
      have hB0 : (deleteVertsEdges H S \ R₀).Adj u w := ⟨huw, hnotR⟩
      have hdeg0 := hB₀_deg u
      have hmem : w ∈ (deleteVertsEdges H S \ R₀).neighborFinset u := (mem_neighborFinset ..).mpr hB0
      have hpos : 1 ≤ (deleteVertsEdges H S \ R₀).degree u := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨w, hmem⟩
      omega
    exact le_trans (SimpleGraph.degree_le_of_le hle_eq) (hR₀_deg v)
  have hsub : Finset.univ.filter (fun i : Fin a.length => h ≤ a[i]) ⊆
      Finset.univ.filter (fun i : Fin a.length => ∃ l : Fin (a[i] + 1), cR ⟨i, l⟩ ∈ S \ S_B) := by
    intro i hi
    have hge : h ≤ a[i] := (Finset.mem_filter.mp hi).2
    by_contra hnot
    have hnot_del : ∀ l : Fin (a[i] + 1), cR ⟨i, l⟩ ∉ S := by
      intro l hlS
      by_cases hSB : cR ⟨i, l⟩ ∈ S_B
      · have hpos : 0 < a[i] := ha.2.1 a[i] (List.getElem_mem _)
        cases l using Fin.cases with
        | zero =>
          let l0 : Fin a[i] := ⟨0, hpos⟩
          have ⟨hH, hnotB⟩ := cR.toHom.map_rel
            (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l0)
          exact hnotB ⟨hH, Or.inl hSB⟩
        | succ l' =>
          have ⟨hH, hnotB⟩ := cR.toHom.map_rel
            (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l')
          exact hnotB ⟨hH, Or.inr hSB⟩
      · exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, Finset.mem_sdiff.mpr ⟨hlS, hSB⟩⟩)
    have hsub_n : (Finset.univ : Finset (Fin a[i])).image (fun l => cR ⟨i, l.succ⟩) ⊆
        (deleteVertsEdges H S).neighborFinset (cR ⟨i, 0⟩) := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨l, _, rfl⟩
      have hH := (cR.toHom.map_rel
        (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)).1
      exact (mem_neighborFinset ..).mpr ⟨hH, hnot_del 0, hnot_del l.succ⟩
    have hinj : Function.Injective (fun l : Fin a[i] => cR ⟨i, l.succ⟩) :=
      fun _ _ heq => Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cR.injective heq)).2)
    have hc := Finset.card_le_card hsub_n
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
      SimpleGraph.card_neighborFinset_eq_degree] at hc
    have := hdeg_del (cR ⟨i, 0⟩)
    omega
  have hle := le_trans (Finset.card_le_card hsub) (stars_touching_le_card cR (S \ S_B))
  rw [← countGe_eq_card_fin] at hle
  have hsdiff : (S \ S_B).card + S_B.card = S.card := Finset.card_sdiff_add_card_eq_card hSB_sub
  omega

/-- Under `hnoRedFB` (no non-ZO trapped witness has `v = 1`), every non-ZO layer `h ∈ Icc 2 ctx.D`
has an achieving pair `(U, V)` with `1 ≤ U`, `2 ≤ V`, `U + V = h + 1`, and
`layerW ctx.F h + w.w_star ≤ ctx.Δ + (countGe w.a' U + countGe w.b' V - 1)`. -/
lemma fitBdry_nonZO_uv_with_source {ctx : CaseIICtx} (hk0 : ctx.k = 0) {h₀ : ℕ}
    (w : TrappedWitness ctx h₀)
    (hnoRedFB : ∀ h ∈ ctx.T, ¬ IsZOCovered ctx h → ∀ w_R : TrappedWitness ctx h, w_R.v ≠ 1)
    {h : ℕ} (hh : h ∈ Finset.Icc 2 ctx.D) (hnotZO : ¬ IsZOCovered ctx h) :
    ∃ U V : ℕ, 1 ≤ U ∧ 2 ≤ V ∧ U + V = h + 1 ∧
      layerW ctx.F h + w.w_star ≤ ctx.Δ + (countGe w.a' U + countGe w.b' V - 1) ∧
      layerW ctx.F h+ctx.d+1 ≤ countGe ctx.n U+countGe ctx.m V ∧
      ∃ t ∈ ctx.S, t < countGe ctx.n U ∧ ctx.d-t < countGe ctx.m V := by
  have hh2 := (Finset.mem_Icc.mp hh).1
  have hWh_gt : ctx.Δ < layerW ctx.F h := by
    by_contra hle; push Not at hle
    exact hnotZO ⟨0, h - 1, by omega, Or.inl rfl, by omega⟩
  obtain ⟨_, x₀, hx₀S, c₀, hc₀, ha₀_eq, hb₀_eq⟩ := mem_shiftFam_iff.mp w.hmem
  dsimp only at ha₀_eq hb₀_eq
  have hc₀0 : c₀ = 0 := by omega
  subst hc₀0
  have ha_eq : w.a = ctx.n.drop x₀ := by
    rw [ha₀_eq]; exact dropSeqIter_zero (fun y hy => ctx.hn.2.1 y (List.mem_of_mem_drop hy))
  have hb_eq : w.b = ctx.m.drop (ctx.d - x₀) := by
    rw [hb₀_eq, hk0, Nat.sub_zero]
    exact dropSeqIter_zero (fun y hy => ctx.hm.2.1 y (List.mem_of_mem_drop hy))
  have hx₀d := ctx.hS x₀ hx₀S
  have ha'U : ∀ U, countGe w.a' U = countGe ctx.n U - x₀ - w.W₁ := fun U => by
    dsimp only [TrappedWitness.a']
    rw [ha_eq, List.drop_drop, ns_countGe_drop_antitone ctx.hn.2.2 (x₀ + w.W₁) U]; omega
  have hb'V : ∀ V, countGe w.b' V = countGe ctx.m V - (ctx.d - x₀) - (w.W₂ + ctx.X.card) := fun V => by
    dsimp only [TrappedWitness.b']
    rw [hb_eq, List.drop_drop, ns_countGe_drop_antitone ctx.hm.2.2 (ctx.d - x₀ + (w.W₂ + ctx.X.card)) V]
    omega
  have hsumΔ := w.hsumΔ
  by_cases hhT : h ∈ ctx.T
  · let w_h := ctx.witness_of_mem_T hhT
    have hv_ne1 : w_h.v ≠ 1 := hnoRedFB h hhT hnotZO w_h
    have hv2 : 2 ≤ w_h.v := by have := w_h.hv1; omega
    have hu1 : 1 ≤ w_h.u := w_h.hu1
    have huv : w_h.u + w_h.v = h + 1 := by have := w_h.huv; omega
    obtain ⟨_, x₁, hx₁S, c₁, hc₁, ha₁_eq, hb₁_eq⟩ := mem_shiftFam_iff.mp w_h.hmem
    dsimp only at ha₁_eq hb₁_eq
    have hc₁0 : c₁ = 0 := by omega
    subst hc₁0
    have ha1_eq : w_h.a = ctx.n.drop x₁ := by
      rw [ha₁_eq]; exact dropSeqIter_zero (fun y hy => ctx.hn.2.1 y (List.mem_of_mem_drop hy))
    have hb1_eq : w_h.b = ctx.m.drop (ctx.d - x₁) := by
      rw [hb₁_eq, hk0, Nat.sub_zero]
      exact dropSeqIter_zero (fun y hy => ctx.hm.2.1 y (List.mem_of_mem_drop hy))
    have hx₁d := ctx.hS x₁ hx₁S
    have hWh_eq := w_h.hWh_sub_Δ.1
    have hxh : w_h.x_u = countGe ctx.n w_h.u - x₁ - w_h.W₁ := by
      dsimp only [TrappedWitness.x_u, TrappedWitness.a']
      rw [ha1_eq, List.drop_drop, ns_countGe_drop_antitone ctx.hn.2.2 (x₁ + w_h.W₁) w_h.u]; omega
    have hyh : w_h.y_v = countGe ctx.m w_h.v - (ctx.d - x₁) - (w_h.W₂ + ctx.X.card) := by
      dsimp only [TrappedWitness.y_v, TrappedWitness.b']
      rw [hb1_eq, List.drop_drop, ns_countGe_drop_antitone ctx.hm.2.2 (ctx.d - x₁ + (w_h.W₂ + ctx.X.card)) w_h.v]
      omega
    have hsumΔ_h := w_h.hsumΔ
    have hAn := ha'U w_h.u
    have hBm := hb'V w_h.v
    have hxu1 : 1 ≤ w_h.x_u := by
      have := w_h.hxu_lo
      dsimp only [TrappedWitness.x_u, TrappedWitness.a', TrappedWitness.W₁] at this ⊢; omega
    have hyv1 : 1 ≤ w_h.y_v := by
      have := w_h.hyv_lo
      dsimp only [TrappedWitness.y_v, TrappedWitness.b', TrappedWitness.W₂] at this ⊢; omega
    dsimp only [TrappedWitness.w_star, TrappedWitness.W₁, TrappedWitness.W₂] at hsumΔ hsumΔ_h hAn hBm hxh hyh hWh_eq hxu1 hyv1 ⊢
    exact ⟨w_h.u, w_h.v, hu1, hv2, huv, by omega, by omega,x₁,hx₁S,by omega,by omega⟩
  · have huntrap : layerW ctx.F h ≤ ctx.Δ + layerW ctx.F' h := by
      by_contra hlt; push Not at hlt
      exact hhT (mem_trappedLayers_iff.mpr ⟨hh, hlt⟩)
    have hpos' : 1 ≤ layerW ctx.F' h := by omega
    obtain ⟨z', hz'S', U, V, hU1, hV1, hUV, hAn', hBm', hEq'⟩ :=
      layerW_shiftFam_achieved_UV ctx.hn ctx.hm ctx.hS' (by omega) hpos'
    have hz'd := ctx.hS' z' hz'S'
    have hV2 : 2 ≤ V := by
      by_contra hlt; have hV1_eq : V = 1 := by omega
      have hU_eq : U = h := by omega
      rw [hU_eq] at hAn' hEq'
      rw [hV1_eq] at hBm' hEq'
      let a' := ctx.n.drop z'
      let b' := ctx.m.drop (ctx.d + ctx.Δ - z')
      have ha'_cg : countGe a' h = countGe ctx.n h - z' := ns_countGe_drop_antitone ctx.hn.2.2 z' h
      have hb'_cg : countGe b' 1 = countGe ctx.m 1 - (ctx.d + ctx.Δ - z') :=
        ns_countGe_drop_antitone ctx.hm.2.2 (ctx.d + ctx.Δ - z') 1
      have ha'_ne : a' ≠ [] := by
        intro hnil; have h0 : countGe a' h = 0 := by rw [hnil]; simp [countGe]
        omega
      have hb'_ne : b' ≠ [] := by
        intro hnil; have h0 : countGe b' 1 = 0 := by rw [hnil]; simp [countGe]
        omega
      have hmem' : (a', b') ∈ ctx.F' := by
        unfold CaseIICtx.F'
        rw [mem_shiftFam_iff]
        exact ⟨⟨ha'_ne, hb'_ne⟩, z', hz'S', 0, Nat.zero_le _,
          (dropSeqIter_zero (fun y hy => ctx.hn.2.1 y (List.mem_of_mem_drop hy))).symm,
          by rw [hk0, Nat.sub_zero]; exact (dropSeqIter_zero (fun y hy => ctx.hm.2.1 y (List.mem_of_mem_drop hy))).symm⟩
      have hval' := ctx.hF'_val _ hmem'
      have hArr' := ctx.hH_arr _ hmem'
      rw [countGe_one_eq_length hval'.2] at hb'_cg
      have htau := arrows_starForest_v1_le_tauAB hval'.1 hval'.2 hArr' hh2
        (by dsimp only; rw [ha'_cg]; omega) (by dsimp only; rw [hb'_cg]; omega)
      dsimp only at htau
      rw [ha'_cg, hb'_cg] at htau
      change layerW ctx.F' h = countGe ctx.n h + countGe ctx.m 1 - (ctx.d + ctx.Δ) - 1 at hEq'
      exact hnotZO ⟨h - 1, 0, by omega, Or.inr (Or.inl rfl), by omega⟩
    have hAn := ha'U U
    have hBm := hb'V V
    change layerW ctx.F' h = countGe ctx.n U + countGe ctx.m V - (ctx.d + ctx.Δ) - 1 at hEq'
    dsimp only [TrappedWitness.w_star, TrappedWitness.W₁, TrappedWitness.W₂] at hsumΔ hAn hBm ⊢
    obtain ⟨t,ht,u,hu,eq⟩ := mem_finsetAdd_iff.mp hz'S'
    have le : u ≤ ctx.Δ := achievableSet_le_delta ctx.hnd hu
    have td := ctx.hS t ht
    exact ⟨U, V, hU1, hV2, by omega, by omega, by omega, t,ht,by omega,by omega⟩

lemma fitBdry_nonZO_uv_with_original_width {ctx : CaseIICtx} (hk0 : ctx.k = 0) {h₀ : ℕ}
    (w : TrappedWitness ctx h₀)
    (hnoRedFB : ∀ h ∈ ctx.T, ¬ IsZOCovered ctx h → ∀ w_R : TrappedWitness ctx h, w_R.v ≠ 1)
    {h : ℕ} (hh : h ∈ Finset.Icc 2 ctx.D) (hnotZO : ¬ IsZOCovered ctx h) :
    ∃ U V : ℕ, 1 ≤ U ∧ 2 ≤ V ∧ U + V = h + 1 ∧
      layerW ctx.F h + w.w_star ≤ ctx.Δ + (countGe w.a' U + countGe w.b' V - 1) ∧
      layerW ctx.F h+ctx.d+1 ≤ countGe ctx.n U+countGe ctx.m V := by
  obtain ⟨U,V,hu,hv,eq,bound,raw,_⟩ := fitBdry_nonZO_uv_with_source hk0 w hnoRedFB hh hnotZO
  exact ⟨U,V,hu,hv,eq,bound,raw⟩

lemma fitBdry_nonZO_uv_of_noRedFB {ctx : CaseIICtx} (hk0 : ctx.k = 0) {h₀ : ℕ}
    (w : TrappedWitness ctx h₀)
    (hnoRedFB : ∀ h ∈ ctx.T, ¬ IsZOCovered ctx h → ∀ w_R : TrappedWitness ctx h, w_R.v ≠ 1)
    {h : ℕ} (hh : h ∈ Finset.Icc 2 ctx.D) (hnotZO : ¬ IsZOCovered ctx h) :
    ∃ U V : ℕ, 1 ≤ U ∧ 2 ≤ V ∧ U + V = h + 1 ∧
      layerW ctx.F h + w.w_star ≤ ctx.Δ + (countGe w.a' U + countGe w.b' V - 1) := by
  obtain ⟨U,V,hu,hv,eq,bound,_⟩ := fitBdry_nonZO_uv_with_original_width hk0 w hnoRedFB hh hnotZO
  exact ⟨U,V,hu,hv,eq,bound⟩

/-! ### 2. Small-`y₂` (`3 * countGe w.b' 2 ≤ 2 * w* + 4`) Closure under `hnoRedFB` -/

/-- Closes `fitBdry_k0_oneFit_t_gt_w_close` when `hnoRedFB` holds, `3 * countGe w.b' 2 ≤ 2 * w* + 4`,
and no ZO layer `V ∈ Icc 3 ctx.D` is immediately followed by a non-ZO layer `V + 1` violating
single-slice domination. -/
lemma fitBdry_t_gt_w_y2_small_close (ctx : CaseIICtx) (htop : CaseIITopData ctx)
    {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hu1 : w.u = 1)
    (hfitA : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card)
    (hnotZO₀ : ¬ IsZOCovered ctx h₀)
    (hb_notfit : w.K_star.card < 2 * w.b'.length + excessSum w.b')
    (ht_gt : w.w_star + 1 ≤ w.b'.length)
    {h₁ : ℕ} (hh₁ : h₁ ∈ Finset.Icc 2 ctx.D) (hnotZO₁ : ¬ IsZOCovered ctx h₁)
    (hgt₁ : ctx.Δ + (countGe w.b' h₁ - (w.w_star + 1 - w.a'.length)) < layerW ctx.F h₁)
    (hnoRedFB : ∀ h ∈ ctx.T, ¬ IsZOCovered ctx h → ∀ w_R : TrappedWitness ctx h, w_R.v ≠ 1)
    (hy2_small : 3 * countGe w.b' 2 ≤ 2 * w.w_star + 4)
    (hno_V3_ZO : ∀ V ∈ Finset.Icc 3 ctx.D, IsZOCovered ctx V → V + 1 ∈ Finset.Icc 3 ctx.D →
      ¬ IsZOCovered ctx (V + 1) →
      layerW ctx.F (V + 1) ≤ ctx.Δ + (countGe w.b' (V + 1) - (w.w_star + 1 - w.a'.length))) :
    ctx.Goal := by
  have hD5 := ctx.hD5
  have hk0 : ctx.k = 0 := htop.hk0
  have hKcard := w.hK_card
  have hEa_lt_c := fitBdry_Ea_lt_c w hu1 hfitA hnotZO₀
  have hs_le : w.a'.length ≤ w.w_star := by omega
  have hsEa_le : w.a'.length + excessSum w.a' ≤ w.w_star := by omega
  have hx2_Ea : countGe w.a' 2 ≤ excessSum w.a' := by
    simpa using mul_countGe_le_excessSum w.ha' (by decide : 2 ≤ 2)
  have hx2_s : countGe w.a' 2 ≤ w.a'.length := by
    rw [← countGe_one_eq_length w.ha']; exact countGe_antitone_nat w.a' (by decide)
  have h2x2_le : 2 * countGe w.a' 2 ≤ w.w_star := by omega
  have hx3_3 : 3 * countGe w.a' 3 ≤ w.w_star := by
    have h23 : countGe w.a' 2 + countGe w.a' 3 ≤ excessSum w.a' := by
      have hseq_le := caseII_seq_le_D ctx w.hmem
      have ha'_le : ∀ z ∈ w.a', z ≤ ctx.D := fun z hz => hseq_le.1 z (List.mem_of_mem_drop hz)
      have hSa : ∑ k ∈ Finset.Icc 1 ctx.D, countGe w.a' k = w.a'.length + excessSum w.a' := by
        rw [sum_Icc_countGe_eq_sum w.ha' (by omega) ha'_le, list_sum_eq_len_add_excessSum w.ha']
      have hsub : ({1, 2, 3} : Finset ℕ) ⊆ Finset.Icc 1 ctx.D := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hle := Finset.sum_le_sum_of_subset hsub (f := fun k => countGe w.a' k)
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
        countGe_one_eq_length w.ha'] at hle
      omega
    have hx32 : countGe w.a' 3 ≤ countGe w.a' 2 := countGe_antitone_nat w.a' (by decide)
    omega
  -- From `h₁`: `w* + 2 ≤ x₂ + y₂`, forcing `w* + 2 ≤ 3 * x₂`, `2 ≤ x₂`, `b* < 2 * x₂`, `s + y₂ < x₂ + t`.
  obtain ⟨U₁, V₁, hU₁1, hV₁2, hUV₁, hle₁⟩ := fitBdry_nonZO_uv_of_noRedFB hk0 w hnoRedFB hh₁ hnotZO₁
  have hU₁_ge2 : 2 ≤ U₁ := by
    by_contra hlt; have hU1 : U₁ = 1 := by omega
    have hV1 : V₁ = h₁ := by omega
    rw [hU1, hV1, countGe_one_eq_length w.ha'] at hle₁; omega
  have hWh₁_gt : ctx.Δ < layerW ctx.F h₁ := by
    by_contra hle; push Not at hle
    exact hnotZO₁ ⟨0, h₁ - 1, by have := (Finset.mem_Icc.mp hh₁).1; omega, Or.inl rfl, by omega⟩
  have hx2_y2_ge : w.w_star + 2 ≤ countGe w.a' 2 + countGe w.b' 2 := by
    have h1 : countGe w.a' U₁ ≤ countGe w.a' 2 := countGe_antitone_nat w.a' hU₁_ge2
    have h2 : countGe w.b' V₁ ≤ countGe w.b' 2 := countGe_antitone_nat w.b' hV₁2
    omega
  have hx2_ge2 : 2 ≤ countGe w.a' 2 := by omega
  have hb_lt_2x2 : w.b_star < 2 * countGe w.a' 2 := by
    have hb3 := htop.hbdry3 w.K_star w.hK
    have hge := (ctx.hcomp w.K_star w.hK).hge
    change 3 * w.b_star ≤ ctx.D - 1 at hb3
    omega
  have hsy2_lt : w.a'.length + countGe w.b' 2 < countGe w.a' 2 + w.b'.length := by omega
  -- `h = 2` is dominated by `(2, 1)` (`x₂ + t - 1 - w*`) and is `IsZOCovered ctx 2`, hence `3 ≤ h₀`.
  have hf2_le : layerW ctx.F 2 + w.w_star ≤ ctx.Δ + (countGe w.a' 2 + w.b'.length - 1) := by
    by_cases hpos2 : 1 ≤ layerW ctx.F 2
    · obtain ⟨U2, V2, hU2, hV2, hUV2, hle2⟩ := fitBdry_k0_UV_le w hk0 (by decide : 1 ≤ 2) hpos2
      have hcases : (U2 = 1 ∧ V2 = 2) ∨ (U2 = 2 ∧ V2 = 1) := by omega
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [countGe_one_eq_length w.ha'] at hle2; omega
      · rw [countGe_one_eq_length w.hb'] at hle2; exact hle2
    · omega
  have h2_ZO : IsZOCovered ctx 2 := by
    have hnotfitB : w.K_star.card < excessSum w.b' + 2 * w.b'.length := by omega
    have hu43 := u43_m_obstruction_right w.ha w.hb w.hArr w.hK w.hKs₁ (by decide : 2 ≤ 2)
      (by omega : 1 ≤ countGe w.a' 2) hnotfitB
    change countGe w.a' 2 + w.b'.length ≤ starPackCap w.b' w.K_star.card + 1 + tauAB ctx.H 1 0 at hu43
    rw [hKcard] at hu43
    have hcap := starPackCap_le_half w.hb' w.w_star
    exact ⟨1, 0, rfl, Or.inr (Or.inl rfl), by omega⟩
  have hh₀_ge3 : 3 ≤ h₀ := by
    have hh₀2 := w.hh_bounds.1
    by_contra hlt; have hEq : h₀ = 2 := by omega
    exact hnotZO₀ (hEq ▸ h2_ZO)
  have hsy3_ge : w.w_star + 2 ≤ w.a'.length + countGe w.b' 3 := by
    have hv_eq : w.v = h₀ := by have := w.huv; omega
    have hx_len : w.x_u = w.a'.length := by
      dsimp only [TrappedWitness.x_u]; rw [hu1, countGe_one_eq_length w.ha']
    have hy_eq : w.y_v = countGe w.b' h₀ := by dsimp only [TrappedWitness.y_v]; rw [hv_eq]
    have hWh₀ := w.hWh_sub_Δ.1
    have hWh₀_gt : ctx.Δ < layerW ctx.F h₀ := by
      by_contra hle; push Not at hle
      exact hnotZO₀ ⟨0, h₀ - 1, by omega, Or.inl rfl, by omega⟩
    have hy_ant : countGe w.b' h₀ ≤ countGe w.b' 3 := countGe_antitone_nat w.b' hh₀_ge3
    omega
  -- Peel `ctx.H` via `peel_deg_gt_1_layers_z2` and apply `fitBdry_Z_card_tight_noBstar` on `Icc 3 D`.
  obtain ⟨Z, z, hH₀_deg, hZ_ge2, hz2_eq, _, he_peel, htau_le_z, hhit_le_z⟩ :=
    peel_deg_gt_1_layers_z2 (by omega : 2 ≤ ctx.D) ctx.H ctx.hdegH
  have hf1_le := fitBdry_f1_le_Z_H0 ctx Z
  have hZ_tight := fitBdry_Z_card_tight_noBstar w ht_gt (by omega) hb_lt_2x2 Z z
    hH₀_deg hZ_ge2 hhit_le_z (Finset.Icc 3 ctx.D)
    (fun h hh => Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩)
  -- For every non-ZO `h ∈ Icc 3 D`, either `f(h) ≤ s + y_h - 1 - w*` or `f(h) ≤ x₂ + y_{h-1} - 1 - w*`.
  let f : ℕ → ℕ := fun h => layerW ctx.F h - ctx.Δ
  have hnonZO_dich : ∀ h ∈ Finset.Icc 3 ctx.D, ¬ IsZOCovered ctx h →
      f h ≤ w.a'.length + countGe w.b' h - 1 - w.w_star ∨
      f h ≤ countGe w.a' 2 + countGe w.b' (h - 1) - 1 - w.w_star := by
    intro h hh hnotZO
    have hh2 : h ∈ Finset.Icc 2 ctx.D :=
      Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩
    obtain ⟨U, V, hU1, hV2, hUV, hle⟩ := fitBdry_nonZO_uv_of_noRedFB hk0 w hnoRedFB hh2 hnotZO
    have hf_pos : 1 ≤ f h := by
      by_contra h0; dsimp only [f] at h0
      exact hnotZO ⟨0, h - 1, by have := (Finset.mem_Icc.mp hh).1; omega, Or.inl rfl, by omega⟩
    by_cases hU_eq1 : U = 1
    · left; have hV_eq : V = h := by omega
      rw [hU_eq1, hV_eq, countGe_one_eq_length w.ha'] at hle
      dsimp only [f]; omega
    · by_cases hU_eq2 : U = 2
      · right; have hV_eq : V = h - 1 := by omega
        rw [hU_eq2, hV_eq] at hle
        dsimp only [f]; omega
      · exfalso
        have hU3 : 3 ≤ U := by omega
        have hxU_le : countGe w.a' U ≤ countGe w.a' 3 := countGe_antitone_nat w.a' hU3
        have hyV_le : countGe w.b' V ≤ countGe w.b' 2 := countGe_antitone_nat w.b' hV2
        dsimp only [f] at hf_pos; omega
  -- Define `isShift h` (`h ∈ Icc 4 D` is non-ZO and violates single-slice domination) and charge `2 * f h`
  -- to layer `h - 1` when `isShift h`, else to layer `h`.
  let isShift : ℕ → Prop := fun h =>
    h ∈ Finset.Icc 4 ctx.D ∧ ¬ IsZOCovered ctx h ∧
      ¬ (f h ≤ w.a'.length + countGe w.b' h - 1 - w.w_star)
  let own : ℕ → ℕ := fun V => if isShift V then 0 else 2 * f V
  let nxt : ℕ → ℕ := fun V => if isShift (V + 1) then 2 * f (V + 1) else 0
  have hsum_shift : ∑ h ∈ Finset.Icc 3 ctx.D, 2 * f h =
      ∑ V ∈ Finset.Icc 3 ctx.D, (own V + nxt V) := by
    have hsplit : ∑ V ∈ Finset.Icc 3 ctx.D, (own V + nxt V) =
        (∑ V ∈ Finset.Icc 3 ctx.D, own V) + ∑ V ∈ Finset.Icc 3 ctx.D, nxt V := Finset.sum_add_distrib
    rw [hsplit]
    have hnxt_eq : ∑ V ∈ Finset.Icc 3 ctx.D, nxt V =
        ∑ h ∈ Finset.Icc 3 ctx.D, (if isShift h then 2 * f h else 0) := by
      have hD_not : ¬ isShift (ctx.D + 1) := fun h => by have := (Finset.mem_Icc.mp h.1).2; omega
      have h3_not : ¬ isShift 3 := fun h => by have := (Finset.mem_Icc.mp h.1).1; omega
      have hI1 : Finset.Icc 3 ctx.D = insert ctx.D (Finset.Icc 3 (ctx.D - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hI2 : Finset.Icc 3 ctx.D = insert 3 (Finset.Icc 4 ctx.D) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      conv_lhs => rw [hI1, Finset.sum_insert (by simp; omega)]
      simp only [nxt, if_neg hD_not, zero_add]
      conv_rhs => rw [hI2, Finset.sum_insert (by simp)]
      simp only [if_neg h3_not, zero_add]
      refine Finset.sum_bij (fun V _ => V + 1) ?_ ?_ ?_ ?_
      · intro V hV; simp only [Finset.mem_Icc] at hV ⊢; omega
      · intro _ _ _ _ h; omega
      · intro h hh
        have hh' := Finset.mem_Icc.mp hh
        exact ⟨h - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro V _; rfl
    rw [hnxt_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun h _ => ?_)
    dsimp only [own]; split_ifs <;> omega
  have hper_V : ∀ V ∈ Finset.Icc 3 ctx.D,
      own V + nxt V ≤ 2 * z V + (countGe w.b' V - z V) := by
    intro V hV
    have hV3 := (Finset.mem_Icc.mp hV).1
    have hVD := (Finset.mem_Icc.mp hV).2
    have hyV_le2 : countGe w.b' V ≤ countGe w.b' 2 := countGe_antitone_nat w.b' (by omega)
    by_cases hsh1 : isShift (V + 1)
    · have hV1_I3 : V + 1 ∈ Finset.Icc 3 ctx.D :=
        Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hsh1.1).2⟩
      have hfV1 : f (V + 1) ≤ countGe w.a' 2 + countGe w.b' V - 1 - w.w_star := by
        have hd := (hnonZO_dich (V + 1) hV1_I3 hsh1.2.1).resolve_left hsh1.2.2
        simpa using hd
      have hV_notZO : ¬ IsZOCovered ctx V := by
        intro hZO
        have hle := hno_V3_ZO V hV hZO hV1_I3 hsh1.2.1
        apply hsh1.2.2; dsimp only [f]; omega
      have hnxt_eq : nxt V = 2 * f (V + 1) := if_pos hsh1
      by_cases hshV : isShift V
      · have hown_eq : own V = 0 := if_pos hshV
        rw [hown_eq, hnxt_eq]; omega
      · have hown_eq : own V = 2 * f V := if_neg hshV
        rw [hown_eq, hnxt_eq]
        by_cases hss : f V ≤ w.a'.length + countGe w.b' V - 1 - w.w_star
        · omega
        · have hmulti := (hnonZO_dich V hV hV_notZO).resolve_left hss
          have hV_eq3 : V = 3 := by
            by_contra hne
            exact hshV ⟨Finset.mem_Icc.mpr ⟨by omega, hVD⟩, hV_notZO, hss⟩
          subst hV_eq3
          change f 3 ≤ countGe w.a' 2 + countGe w.b' 2 - 1 - w.w_star at hmulti
          omega
    · have hnxt_eq : nxt V = 0 := if_neg hsh1
      rw [hnxt_eq, add_zero]
      by_cases hshV : isShift V
      · rw [show own V = 0 from if_pos hshV]; exact Nat.zero_le _
      · rw [show own V = 2 * f V from if_neg hshV]
        by_cases hZO : IsZOCovered ctx V
        · rcases hZO with ⟨α, β, hsum, hzo, hle⟩
          have htz := htau_le_z V (Finset.mem_Icc.mpr ⟨by omega, hVD⟩) α β hsum hzo
          dsimp only [f]; omega
        · by_cases hss : f V ≤ w.a'.length + countGe w.b' V - 1 - w.w_star
          · have hU := fitBdry_U_bound w hfitA (by omega : 2 ≤ V)
            have htz := htau_le_z V (Finset.mem_Icc.mpr ⟨by omega, hVD⟩) 0 (V - 1) (by omega) (Or.inl rfl)
            omega
          · have hmulti := (hnonZO_dich V hV hZO).resolve_left hss
            have hV3_eq : V = 3 := by
              by_contra hne
              exact hshV ⟨Finset.mem_Icc.mpr ⟨by omega, hVD⟩, hZO, hss⟩
            subst hV3_eq
            change f 3 ≤ countGe w.a' 2 + countGe w.b' 2 - 1 - w.w_star at hmulti
            omega
  have hsum3_le : ∑ h ∈ Finset.Icc 3 ctx.D, 2 * f h ≤
      2 * (∑ h ∈ Finset.Icc 3 ctx.D, z h) + ∑ h ∈ Finset.Icc 3 ctx.D, (countGe w.b' h - z h) := by
    rw [hsum_shift]
    calc ∑ V ∈ Finset.Icc 3 ctx.D, (own V + nxt V)
        ≤ ∑ V ∈ Finset.Icc 3 ctx.D, (2 * z V + (countGe w.b' V - z V)) := Finset.sum_le_sum hper_V
      _ = (∑ V ∈ Finset.Icc 3 ctx.D, 2 * z V) + ∑ V ∈ Finset.Icc 3 ctx.D, (countGe w.b' V - z V) :=
            Finset.sum_add_distrib
      _ = 2 * (∑ V ∈ Finset.Icc 3 ctx.D, z V) + ∑ V ∈ Finset.Icc 3 ctx.D, (countGe w.b' V - z V) := by
            rw [Finset.mul_sum]
  have hz_split : ∑ h ∈ Finset.Icc 2 ctx.D, z h = z 2 + ∑ h ∈ Finset.Icc 3 ctx.D, z h := by
    have h1 : Finset.Icc 2 ctx.D = insert 2 (Finset.Icc 3 ctx.D) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp)]
  have hf_split : ∑ h ∈ Finset.Icc 1 ctx.D, 2 * f h =
      2 * f 1 + 2 * f 2 + ∑ h ∈ Finset.Icc 3 ctx.D, 2 * f h := by
    have h1 : Finset.Icc 1 ctx.D = insert 1 (insert 2 (Finset.Icc 3 ctx.D)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]; ring
  have hf1_f : f 1 ≤ Z.card + (deleteVertsEdges ctx.H Z).edgeSet.ncard := by dsimp only [f]; omega
  have hf2_f : f 2 ≤ w.b'.length - w.w_star + countGe w.a' 2 - 1 := by dsimp only [f]; omega
  have h2sum_f : 2 * ∑ h ∈ Finset.Icc 1 ctx.D, f h ≤ 2 * ctx.H.edgeSet.ncard + 1 := by
    rw [Finset.mul_sum, hf_split]
    omega
  have hW_le : ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h ≤
      ctx.D * ctx.Δ + ∑ h ∈ Finset.Icc 1 ctx.D, f h := by
    calc ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h
        ≤ ∑ h ∈ Finset.Icc 1 ctx.D, (ctx.Δ + f h) :=
            Finset.sum_le_sum (fun h _ => by dsimp only [f]; omega)
      _ = ctx.D * ctx.Δ + ∑ h ∈ Finset.Icc 1 ctx.D, f h := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
  have hBonus : ctx.need + 1 ≤ ctx.E_const := by have := ctx.hneed; have := ctx.hKs_pos; omega
  have he : ctx.D * ctx.Δ + ctx.E_const + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard := ctx.he_tot
  show (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤ ctx.G.edgeSet.ncard
  omega

end Erdos561
