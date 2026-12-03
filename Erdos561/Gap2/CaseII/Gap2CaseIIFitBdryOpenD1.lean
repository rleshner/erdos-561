module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOneFitU2GtSub1Split
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOneFitU2GtSub1Dispatch
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenD1Cb

public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

private lemma nat_ss_of_f {W Δ w s y : ℕ} (_hs : 1 ≤ s) (h : (W - Δ) + w + 1 ≤ s + y) :
    W + w ≤ Δ + (s + y - 1) := by omega

private lemma nat_not_ss_of_gt {W Δ w s y : ℕ} (hs : s ≤ w) (hgt : Δ + (y - (w + 1 - s)) < W) :
    ¬ (W + w ≤ Δ + (s + y - 1)) := by omega

private lemma nat_f3_22_of_gt {W Δ w x y : ℕ} (hgt : Δ < W) (hle : W + w ≤ Δ + (x + y - 1)) :
    (W - Δ) + w + 1 ≤ x + y := by omega

set_option maxHeartbeats 350000 in
/-- Complete callback-free closure of Subcase 1 (`hnoRedFB ∧ 4 ≤ b* ∧ ∀ V ∈ Icc 2 D, y_V ≤ q_V`). -/
theorem fitBdry_sub1_close_open (S : Sub1Ctx) {h₁ : ℕ}
    (hh₁ : h₁ ∈ Finset.Icc 3 S.ctx.D) (hnotZO₁ : ¬ IsZOCovered S.ctx h₁)
    (hgt₁ : S.ctx.Δ + (countGe S.w.b' h₁ - (S.w.w_star + 1 - S.w.a'.length)) < layerW S.ctx.F h₁) :
    S.ctx.Goal := by
  have hh₁_2 : h₁ ∈ Finset.Icc 2 S.ctx.D := by
    have := Finset.mem_Icc.mp hh₁; exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
  by_cases hb_ge : 2 * (S.w.a'.length - 1) ≤ S.w.b_star
  · exact S.bstar_ge_2s_close hh₁_2 hnotZO₁ hgt₁ hb_ge
  · push Not at hb_ge
    have hD5 := S.ctx.hD5
    have h3b : 3 * S.w.b_star + 1 ≤ 2 * S.w.w_star := by have := S.h3b; have := S.hb4; omega
    have h3b_le : 3 * S.w.b_star ≤ 2 * S.w.w_star := le_of_lt h3b
    have hB2 := S.hB2
    have hb4 := S.hb4
    have hs_pos : 1 ≤ S.w.a'.length := isValidSeq_length_pos S.w.ha'
    have hx2_le_s := S.hx2_le_s
    have hx3_le_x2 : countGe S.w.a' 3 ≤ countGe S.w.a' 2 := countGe_antitone_nat S.w.a' (by decide)
    have hsEa := S.hsx2x3
    have hy2_q2 := S.hy_q (by decide : 2 ≤ 2) (by omega)
    have hy3_q3 := S.hy_q (by decide : 2 ≤ 3) (by omega)
    have hy4_q4 := S.hy_q (by decide : 2 ≤ 4) (by omega)
    have hy3_le_y2 : countGe S.w.b' 3 ≤ countGe S.w.b' 2 := countGe_antitone_nat S.w.b' (by decide)
    have hy4_le_y3 : countGe S.w.b' 4 ≤ countGe S.w.b' 3 := countGe_antitone_nat S.w.b' (by decide)
    set T₄ := (Finset.Icc 4 S.ctx.D).filter (fun h => ¬ IsZOCovered S.ctx h ∧
      layerW S.ctx.F h + S.w.w_star ≤ S.ctx.Δ + (S.w.a'.length + countGe S.w.b' h - 1))
    set M₄ := (Finset.Icc 4 S.ctx.D).filter (fun h => ¬ IsZOCovered S.ctx h ∧
      ¬ (layerW S.ctx.F h + S.w.w_star ≤ S.ctx.Δ + (S.w.a'.length + countGe S.w.b' h - 1)))
    have hT4_sub : T₄ ⊆ Finset.Icc 4 S.ctx.D := Finset.filter_subset ..
    have hM4_sub : M₄ ⊆ Finset.Icc 4 S.ctx.D := Finset.filter_subset ..
    have hdisj_TM : Disjoint T₄ M₄ := by
      rw [Finset.disjoint_left]; intro h h1 h2
      exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
    by_cases hM4_empty_f2 : M₄ = ∅ ∧
        layerW S.ctx.F 2 + S.w.w_star ≤ S.ctx.Δ + (S.w.a'.length + countGe S.w.b' 2 - 1)
    · obtain ⟨hM4_0, hf2_ss⟩ := hM4_empty_f2
      have h4_ss : ∀ h ∈ Finset.Icc 4 S.ctx.D, ¬ IsZOCovered S.ctx h →
          layerW S.ctx.F h + S.w.w_star ≤ S.ctx.Δ + (S.w.a'.length + countGe S.w.b' h - 1) := by
        intro h hh hnot; by_contra hviol
        exact Finset.notMem_empty h (hM4_0 ▸ Finset.mem_filter.mpr ⟨hh, hnot, hviol⟩)
      have hh₁_eq3 : h₁ = 3 := by
        by_contra hne3
        have hh₁4 : h₁ ∈ Finset.Icc 4 S.ctx.D := by
          have := Finset.mem_Icc.mp hh₁; exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
        have := h4_ss h₁ hh₁4 hnotZO₁; omega
      subst hh₁_eq3
      have hf3_le : layerW S.ctx.F 3 + S.w.w_star ≤ S.ctx.Δ + (countGe S.w.a' 2 + countGe S.w.b' 2 - 1) := by
        obtain ⟨U3, V3, hU3, hV3, hUV3, hle3⟩ :=
          fitBdry_nonZO_uv_of_noRedFB S.htop.hk0 S.w S.hnoRedFB hh₁_2 hnotZO₁
        by_cases hU1 : U3 = 1
        · have hV3' : V3 = 3 := by omega
          rw [hU1, hV3', countGe_one_eq_length S.w.ha'] at hle3; omega
        · have hU2 : U3 = 2 := by omega
          have hV2 : V3 = 2 := by omega
          rw [hU2, hV2] at hle3; exact hle3
      exact fitBdry_sub1_Mbad3_close S.ctx S.htop S.w S.hfitA S.hb_notfit S.ht_gt S.hb4
        S.hnoRedFB S.hy_le_q hf2_ss hf3_le hgt₁ h4_ss
    by_contra hnotGoal
    change ¬ ((∑ h ∈ Finset.Icc 1 S.ctx.D, layerW S.ctx.F h) + S.ctx.need ≤ S.ctx.G.edgeSet.ncard) at hnotGoal
    push Not at hnotGoal
    have hE_gt : S.ctx.D * S.ctx.Δ + S.ctx.Bonus + S.ctx.H.edgeSet.ncard <
        ∑ h ∈ Finset.Icc 1 S.ctx.D, layerW S.ctx.F h := by
      have he : S.ctx.D * S.ctx.Δ + S.ctx.E_const + S.ctx.H.edgeSet.ncard ≤ S.ctx.G.edgeSet.ncard := S.ctx.he_tot
      have hBonus : S.ctx.need + S.ctx.Bonus = S.ctx.E_const := by
        have := S.ctx.hneed; dsimp only [CaseIICtx.Bonus]; omega
      omega
    obtain ⟨Z, Z₃, z, E_tri, hZ3_sub, hz3_eq, hH₀_deg, hZ_ge2, hz2_eq, he_peel, h2tau,
      hEtri_sub, hEtri_spec, htau_le_z, hhit_le_z⟩ :=
      peel_deg_gt_1_layers_z2_tri (by omega : 3 ≤ S.ctx.D) S.ctx.H S.ctx.hdegH
    have hx2_le_z2 : countGe S.w.a' 2 ≤ Z.card := fitBdry_x2_le_Z_card S.w S.hb_notfit Z hH₀_deg
    have hz3_le_z2 : z 3 ≤ Z.card := by rw [← hz3_eq]; exact Finset.card_le_card hZ3_sub
    have hf2_dich := sub1_layer2_dichotomy S z htau_le_z
    have hf3_tri := sub1_layer3_trichotomy S z htau_le_z
    set M_2 := M₄.filter (fun h =>
      (layerW S.ctx.F h - S.ctx.Δ) + S.w.w_star + 1 ≤ countGe S.w.a' (h - 1) + countGe S.w.b' 2 ∧
      S.w.w_star + 2 ≤ countGe S.w.a' 3 + countGe S.w.b' 2)
    set M_ge3 := M₄ \ M_2
    have hM2_sub : M_2 ⊆ M₄ := Finset.filter_subset ..
    have hMge3_sub : M_ge3 ⊆ M₄ := Finset.sdiff_subset
    have hM4_gt : ∀ h ∈ M₄, S.ctx.Δ < layerW S.ctx.F h := fun h hh => by
      have h1 := Finset.mem_filter.mp hh
      by_contra hle; exact h1.2.1 ⟨0, h - 1, by have := (Finset.mem_Icc.mp h1.1).1; omega, Or.inl rfl, by omega⟩
    have hMge3_spec : ∀ h ∈ M_ge3,
        (h = 4 ∧ (layerW S.ctx.F 4 - S.ctx.Δ) + S.w.w_star + 1 ≤ countGe S.w.a' 2 + countGe S.w.b' 3 ∧
          layerW S.ctx.F 4 - S.ctx.Δ ≤ z 3 ∧ S.w.w_star + 2 ≤ countGe S.w.a' 2 + countGe S.w.b' 3) ∨
        (h = 5 ∧ (layerW S.ctx.F 5 - S.ctx.Δ) + S.w.w_star + 1 ≤ countGe S.w.a' 2 + countGe S.w.b' 4 ∧
          S.w.w_star + 2 ≤ countGe S.w.a' 2 + countGe S.w.b' 3) := by
      intro h hh
      have hhM4 := hMge3_sub hh
      have hnotM2 := (Finset.mem_sdiff.mp hh).2
      have hmf := Finset.mem_filter.mp hhM4
      have hpos_h := hM4_gt h hhM4
      rcases S.viol_classify hmf.1 hmf.2.1 hmf.2.2 with ⟨rfl, hle4, htau4⟩ | ⟨rfl, hle5, _⟩ | ⟨hleM, hx3y2⟩
      · have htau_le : tauAB S.ctx.H 1 2 ≤ z 3 :=
          le_trans (tauAB_le_of_le_d S.ctx.H (Nat.zero_le 1) le_rfl)
            (htau_le_z 3 (Finset.mem_Icc.mpr ⟨by decide, by omega⟩) 0 2 rfl (Or.inl rfl))
        exact Or.inl ⟨rfl, by omega, by omega, by omega⟩
      · exact Or.inr ⟨rfl, by omega, by omega⟩
      · exfalso; exact hnotM2 (Finset.mem_filter.mpr ⟨hhM4, by omega, hx3y2⟩)
    have hx2_pos : 1 ≤ countGe S.w.a' 2 := by
      by_cases hM4ne : M₄.Nonempty
      · obtain ⟨h, hh⟩ := hM4ne
        by_cases hh2 : h ∈ M_2
        · have := (Finset.mem_filter.mp hh2).2.2; omega
        · have hge := hMge3_spec h (Finset.mem_sdiff.mpr ⟨hh, hh2⟩)
          rcases hge with ⟨_, _, _, hw⟩ | ⟨_, _, hw⟩ <;> omega
      · have hM4_0 : M₄ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hM4ne
        have hh₁_eq3 : h₁ = 3 := by
          by_contra hne3
          have hh₁4 : h₁ ∈ Finset.Icc 4 S.ctx.D := by
            have := Finset.mem_Icc.mp hh₁; exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
          exact Finset.notMem_empty h₁ (hM4_0 ▸ Finset.mem_filter.mpr ⟨hh₁4, hnotZO₁, by omega⟩)
        subst hh₁_eq3
        obtain ⟨U3, V3, hU3, hV3, hUV3, hle3⟩ :=
          fitBdry_nonZO_uv_of_noRedFB S.htop.hk0 S.w S.hnoRedFB hh₁_2 hnotZO₁
        by_cases hU1 : U3 = 1
        · have hV3' : V3 = 3 := by omega
          rw [hU1, hV3', countGe_one_eq_length S.w.ha'] at hle3; omega
        · have hU2 : U3 = 2 := by omega
          have hV2 : V3 = 2 := by omega
          rw [hU2, hV2] at hle3; omega
    have hT34_sub : insert 3 T₄ ⊆ Finset.Icc 2 S.ctx.D := fun h hh => by
      rcases Finset.mem_insert.mp hh with rfl | hh4
      · exact Finset.mem_Icc.mpr ⟨by decide, by omega⟩
      · have := Finset.mem_Icc.mp (hT4_sub hh4); exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
    have hT234_sub : insert 2 (insert 3 T₄) ⊆ Finset.Icc 2 S.ctx.D := fun h hh => by
      rcases Finset.mem_insert.mp hh with rfl | hh34
      · exact Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
      · exact hT34_sub hh34
    have h3_not_T4 : 3 ∉ T₄ := fun h => by have := (Finset.mem_Icc.mp (hT4_sub h)).1; omega
    have h2_not_3T4 : 2 ∉ insert 3 T₄ := fun h => by
      rcases Finset.mem_insert.mp h with h23 | hh4
      · omega
      · have := (Finset.mem_Icc.mp (hT4_sub hh4)).1; omega
    obtain ⟨k_tri, hktri_or, _, hacc1_raw, _, hacc3_raw⟩ :=
      fitBdry_blue_accounting_noBstar_tri S.w S.hb_notfit hb_ge Z Z₃ z E_tri hZ3_sub hH₀_deg hZ_ge2
        hEtri_sub hEtri_spec hhit_le_z (insert 2 (insert 3 T₄)) hT234_sub S.ht_gt
    rw [Finset.sum_insert h2_not_3T4, Finset.sum_insert h3_not_T4] at hacc1_raw hacc3_raw
    have hmin2 : min (z 2) (Z.card - min (S.w.a'.length - 1) Z.card) =
        Z.card - min (S.w.a'.length - 1) Z.card := by
      rw [hz2_eq]; exact min_eq_right (Nat.sub_le ..)
    rw [hmin2] at hacc1_raw hacc3_raw
    have hZ_unif_raw := fitBdry_Z_card_tight_unified S.w S.ht_gt hx2_pos Z z hH₀_deg hZ_ge2
      hhit_le_z (insert 3 T₄) hT34_sub
    rw [Finset.sum_insert h3_not_T4, ← add_assoc] at hZ_unif_raw
    have h2tau' : 2 * tauAB S.ctx.H 1 1 ≤ Z.card + z 3 + E_tri.card := h2tau
    have hktri_or' : k_tri = E_tri.card ∨ 2 * (S.w.a'.length - 1) ≤ 2 * k_tri + 2 * z 3 + S.w.b_star := by
      rw [hz3_eq] at hktri_or; exact hktri_or
    obtain ⟨hfe'_raw, hfs'_raw⟩ := sub1_layer_sum_ineqs S Z z T₄ M₄ hT4_sub hM4_sub hdisj_TM
      (fun h hh => (Finset.mem_filter.mp hh).2.2)
      (fun h hhI hnotT hnotM => by
        by_contra hnotZO
        by_cases hss : layerW S.ctx.F h + S.w.w_star ≤ S.ctx.Δ + (S.w.a'.length + countGe S.w.b' h - 1)
        · exact hnotT (Finset.mem_filter.mpr ⟨hhI, hnotZO, hss⟩)
        · exact hnotM (Finset.mem_filter.mpr ⟨hhI, hnotZO, hss⟩))
      hz2_eq he_peel htau_le_z hE_gt
    set S4 := ∑ h ∈ T₄, (countGe S.w.b' h - z h)
    set S4_raw := ∑ h ∈ T₄, (countGe S.w.b' h - min (z h) (Z.card - min (S.w.a'.length - 1) Z.card))
    set Z4 := ∑ h ∈ T₄, z h
    set Y4 := ∑ h ∈ T₄, countGe S.w.b' h
    set T4c := T₄.card * (S.w.w_star + 1 - S.w.a'.length)
    have hfe' : Z.card + z 3 + Z4 + S.ctx.Bonus + T4c <
        (layerW S.ctx.F 2 - S.ctx.Δ) + (layerW S.ctx.F 3 - S.ctx.Δ) +
          (∑ h ∈ M₄, (layerW S.ctx.F h - S.ctx.Δ)) + Y4 := hfe'_raw
    have hfs' : (deleteVertsEdges S.ctx.H Z).edgeSet.ncard + 2 * Z.card + z 3 + Z4 + S.ctx.Bonus +
        S.w.w_star + 1 + T4c < S.w.a'.length + S.w.b'.length + (layerW S.ctx.F 2 - S.ctx.Δ) +
          (layerW S.ctx.F 3 - S.ctx.Δ) + (∑ h ∈ M₄, (layerW S.ctx.F h - S.ctx.Δ)) + Y4 := hfs'_raw
    have hS4_le : S4 ≤ S4_raw :=
      Finset.sum_le_sum (fun h _ => Nat.sub_le_sub_left (min_le_left ..) _)
    have hy3_sub_le : countGe S.w.b' 3 - z 3 ≤
        countGe S.w.b' 3 - min (z 3) (Z.card - min (S.w.a'.length - 1) Z.card) :=
      Nat.sub_le_sub_left (min_le_left ..) _
    have hY4_le : Y4 ≤ S4 + Z4 := by
      calc Y4 = ∑ h ∈ T₄, countGe S.w.b' h := rfl
        _ ≤ ∑ h ∈ T₄, ((countGe S.w.b' h - z h) + z h) := Finset.sum_le_sum (fun _ _ => by omega)
        _ = S4 + Z4 := Finset.sum_add_distrib
    have hY4_mul : Y4 ≤ T₄.card * countGe S.w.b' 4 := by
      calc Y4 ≤ ∑ _h ∈ T₄, countGe S.w.b' 4 :=
            Finset.sum_le_sum (fun h hh => countGe_antitone_nat S.w.b' (Finset.mem_Icc.mp (hT4_sub hh)).1)
        _ = T₄.card * countGe S.w.b' 4 := by rw [Finset.sum_const, smul_eq_mul]
    have hT4_cases := nat_T4_cases (Y4 := Y4) (S4 := S4) (Z4 := Z4) (T4c := T4c) (s := S.w.a'.length)
      T₄ hT4_sub rfl hy4_q4
      (fun h hh => countGe_antitone_nat S.w.b' (Finset.mem_Icc.mp (hT4_sub hh)).1)
      rfl (by omega) (fun h0 => ⟨by dsimp only [S4]; rw [h0, Finset.sum_empty],
        by dsimp only [Z4]; rw [h0, Finset.sum_empty]⟩)
    have hh₀_Tc : S.h₀ ∈ Finset.Icc 4 S.ctx.D → S.w.w_star + 1 ≤ S.w.a'.length + T4c := fun hh₀I => by
      have hWh₀ := S.w.hWh_sub_Δ.1
      have hWh₀_gt : S.ctx.Δ < layerW S.ctx.F S.h₀ := by
        by_contra hle0; exact S.hnotZO₀ ⟨0, S.h₀ - 1, by have := (Finset.mem_Icc.mp hh₀I).1; omega, Or.inl rfl, by omega⟩
      have hv_eq : S.w.v = S.h₀ := by have := S.w.huv; have := S.hu1; omega
      have hx_len : S.w.x_u = S.w.a'.length := by
        dsimp only [TrappedWitness.x_u]; rw [S.hu1, countGe_one_eq_length S.w.ha']
      have hy_eq : S.w.y_v = countGe S.w.b' S.h₀ := by dsimp only [TrappedWitness.y_v]; rw [hv_eq]
      have hmemT4 : S.h₀ ∈ T₄ := Finset.mem_filter.mpr ⟨hh₀I, S.hnotZO₀, by omega⟩
      have hc1 : 1 ≤ T₄.card := Finset.card_pos.mpr ⟨S.h₀, hmemT4⟩
      have hmul : S.w.w_star + 1 - S.w.a'.length ≤ T4c := Nat.le_mul_of_pos_left _ hc1
      omega
    have hTc_eq : T4c = T₄.card * (S.w.w_star + 1 - S.w.a'.length) := rfl
    have hacc1 : 2 * (S.w.a'.length + S.w.b'.length - 1) +
        (countGe S.w.b' 2 - (Z.card - min (S.w.a'.length - 1) Z.card)) +
        (countGe S.w.b' 3 - z 3) + S4 + 2 * k_tri ≤
        2 * S.w.w_star + 1 + 2 * ((deleteVertsEdges S.ctx.H Z).edgeSet.ncard + Z.card) := by
      refine le_trans ?_ hacc1_raw
      rw [add_assoc (2 * (S.w.a'.length + S.w.b'.length - 1)),
          add_assoc (2 * (S.w.a'.length + S.w.b'.length - 1)),
          add_assoc (countGe S.w.b' 2 - (Z.card - min (S.w.a'.length - 1) Z.card))]
      exact Nat.add_le_add_right (Nat.add_le_add_left
        (Nat.add_le_add_left (Nat.add_le_add hy3_sub_le hS4_le) _) _) _
    have hacc3 : S.w.a'.length + S.w.b'.length - 1 +
        2 * (countGe S.w.b' 2 - (Z.card - min (S.w.a'.length - 1) Z.card)) +
        (countGe S.w.b' 3 - z 3) + S4 + k_tri ≤
        2 * S.w.w_star + 1 + (deleteVertsEdges S.ctx.H Z).edgeSet.ncard + Z.card := by
      refine le_trans ?_ hacc3_raw
      have h2m : ∀ a b : ℕ, a + 2 * b = a + b + b := fun _ _ => by ring
      rw [h2m (S.w.a'.length + S.w.b'.length - 1),
          add_assoc (S.w.a'.length + S.w.b'.length - 1 + _),
          add_assoc (S.w.a'.length + S.w.b'.length - 1 + _),
          add_assoc (countGe S.w.b' 2 - (Z.card - min (S.w.a'.length - 1) Z.card))]
      exact Nat.add_le_add_right (Nat.add_le_add_left
        (Nat.add_le_add_left (Nat.add_le_add hy3_sub_le hS4_le) _) _) _
    clear S4_raw hacc1_raw hacc3_raw hS4_le hy3_sub_le
    have hS11 := fitBdry_tau11_S11_red S.w hx2_pos
      (by have hK := S.w.hK_card; have hf := S.hfitA; linarith only [hK, hf, hsEa, hx2_le_s])
    have hM2_sum_le : M_2 = ∅ ∨
        ((∑ h ∈ M_2, (layerW S.ctx.F h - S.ctx.Δ)) + S.w.a'.length + countGe S.w.a' 2 + 1 ≤ countGe S.w.b' 2 ∧
          S.w.w_star + 2 ≤ countGe S.w.a' 3 + countGe S.w.b' 2) := by
      by_cases h0 : M_2 = ∅
      · exact Or.inl h0
      · right
        obtain ⟨h, hh⟩ := Finset.nonempty_iff_ne_empty.mpr h0
        have hx3y2 := (Finset.mem_filter.mp hh).2.2
        have hM2_le : ∀ k ∈ M_2, layerW S.ctx.F k + S.w.w_star ≤
            S.ctx.Δ + (countGe S.w.a' (k - 1) + countGe S.w.b' 2 - 1) := fun k hk => by
          have := (Finset.mem_filter.mp hk).2.1
          have := hM4_gt k (hM2_sub hk); omega
        have hsum := (S.sum_M24_card_le M_2 (Finset.Subset.trans hM2_sub hM4_sub)
          (fun k hk => hM4_gt k (hM2_sub hk)) hM2_le).1
        have hcard1 : 1 ≤ M_2.card := Finset.card_pos.mpr ⟨h, hh⟩
        have h1mul : S.w.w_star + 1 - countGe S.w.b' 2 ≤ M_2.card * (S.w.w_star + 1 - countGe S.w.b' 2) :=
          Nat.le_mul_of_pos_left _ hcard1
        have hy2_le : countGe S.w.b' 2 ≤ S.w.w_star + 1 := by linarith only [hy2_q2, h3b, hb4]
        have hcan := Nat.sub_add_cancel hy2_le
        exact ⟨by linarith only [hsum, h1mul, hcan], hx3y2⟩
    by_cases hMge3 : M_ge3.Nonempty
    · have hw_x2y3 : S.w.w_star + 2 ≤ countGe S.w.a' 2 + countGe S.w.b' 3 := by
        obtain ⟨h, hh⟩ := hMge3
        rcases hMge3_spec h hh with ⟨_, _, _, hw⟩ | ⟨_, _, hw⟩ <;> exact hw
      have hbx_lt : S.w.b_star ≤ 2 * (countGe S.w.a' 2 - 1) := by
        have hx1 := Nat.sub_add_cancel hx2_pos
        linarith only [hw_x2y3, hy3_q3, h3b, hx1]
      have hZt3_raw : 2 * (S.w.b'.length - S.w.w_star + countGe S.w.a' 2 - 1) +
          (countGe S.w.b' 3 - z 3) + S4 ≤ 2 * Z.card + 1 := by
        have h := hZ_unif_raw
        rw [Nat.sub_eq_zero_of_le hbx_lt, add_zero] at h
        exact h
      obtain ⟨hZt3, hZt3b⟩ := nat_zt3_no_sub S.ht_gt hx2_pos hZt3_raw
      have hY4_T4c : 5 * Y4 ≤ 8 * T4c := by
        have hper : 5 * countGe S.w.b' 4 ≤ 8 * (S.w.w_star + 1 - S.w.a'.length) := by
          have hs_can := Nat.sub_add_cancel (show S.w.a'.length ≤ S.w.w_star + 1 by linarith only [hsEa])
          linarith only [hy4_q4, hy3_q3, hw_x2y3, hx2_le_s, h3b, hsEa, hs_can]
        calc 5 * Y4 ≤ 5 * (T₄.card * countGe S.w.b' 4) := Nat.mul_le_mul_left 5 hY4_mul
          _ = T₄.card * (5 * countGe S.w.b' 4) := by ring
          _ ≤ T₄.card * (8 * (S.w.w_star + 1 - S.w.a'.length)) := Nat.mul_le_mul_left _ hper
          _ = 8 * T4c := by rw [hTc_eq]; ring
      have hT4c_or : Y4 = 0 ∨ S.w.w_star + 1 ≤ S.w.a'.length + T4c := by
        rcases hT4_cases with ⟨hY0, _, _⟩ | ⟨_, hTc1⟩ | hTc2
        · exact Or.inl hY0
        · exact Or.inr (by linarith only [hTc1])
        · exact Or.inr (by linarith only [hTc2, hsEa])
      set f4 := if 4 ∈ M_ge3 then layerW S.ctx.F 4 - S.ctx.Δ else 0
      set f5 := if 5 ∈ M_ge3 then layerW S.ctx.F 5 - S.ctx.Δ else 0
      set fM := ∑ h ∈ M_2, (layerW S.ctx.F h - S.ctx.Δ)
      have hM4_eq : ∑ h ∈ M₄, (layerW S.ctx.F h - S.ctx.Δ) = f4 + f5 + fM := by
        have h1 := Finset.sum_sdiff (f := fun h => layerW S.ctx.F h - S.ctx.Δ) hM2_sub
        have hsub45 : M_ge3 ⊆ {4, 5} := fun h hh => by
          rcases hMge3_spec h hh with ⟨rfl, _, _, _⟩ | ⟨rfl, _, _⟩ <;> simp
        have hge3_eq : ∑ h ∈ M_ge3, (layerW S.ctx.F h - S.ctx.Δ) = f4 + f5 := by
          have h2 : ∑ h ∈ M_ge3, (layerW S.ctx.F h - S.ctx.Δ) =
              ∑ h ∈ ({4, 5} : Finset ℕ), if h ∈ M_ge3 then layerW S.ctx.F h - S.ctx.Δ else 0 := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub45]
          rw [h2, Finset.sum_pair (by decide)]
        change (∑ h ∈ M_ge3, _) + fM = _ at h1
        rw [← h1, hge3_eq]
      rw [hM4_eq] at hfe' hfs'
      have hf4_le : f4 = 0 ∨ (f4 + S.w.w_star + 1 ≤ countGe S.w.a' 2 + countGe S.w.b' 3 ∧ f4 ≤ z 3) := by
        by_cases h4 : 4 ∈ M_ge3
        · right; simp only [f4, if_pos h4]
          rcases hMge3_spec 4 h4 with ⟨_, hle, hz, _⟩ | ⟨h45, _, _⟩
          · exact ⟨hle, hz⟩
          · omega
        · left; simp only [f4, if_neg h4]
      have hf5_le : f5 = 0 ∨ f5 + S.w.w_star + 1 ≤ countGe S.w.a' 2 + countGe S.w.b' 4 := by
        by_cases h5 : 5 ∈ M_ge3
        · right; simp only [f5, if_pos h5]
          rcases hMge3_spec 5 h5 with ⟨h54, _, _, _⟩ | ⟨_, hle, _⟩
          · omega
          · exact hle
        · left; simp only [f5, if_neg h5]
      have hfM_le : fM = 0 ∨ (fM + S.w.a'.length + countGe S.w.a' 2 + 1 ≤ countGe S.w.b' 2 ∧
          S.w.a'.length + countGe S.w.a' 2 + countGe S.w.a' 3 ≤ S.w.w_star ∧
          countGe S.w.a' 3 ≤ countGe S.w.a' 2) := by
        rcases hM2_sum_le with h0 | ⟨hle, _⟩
        · left; simp only [fM, h0, Finset.sum_empty]
        · exact Or.inr ⟨hle, hsEa, hx3_le_x2⟩
      exact sub1_Mge3_gen_arith S.w.w_star S.w.b_star S.w.a'.length S.w.b'.length
        (countGe S.w.a' 2) (countGe S.w.a' 3) (countGe S.w.b' 2) (countGe S.w.b' 3) (countGe S.w.b' 4)
        S.ctx.Bonus (deleteVertsEdges S.ctx.H Z).edgeSet.ncard Z.card (z 3) k_tri S4 Z4 Y4 T4c
        (layerW S.ctx.F 2 - S.ctx.Δ) (layerW S.ctx.F 3 - S.ctx.Δ) f4 f5 fM
        h3b hB2 hx2_pos hx2_le_s hsEa S.ht_gt hy2_q2 hy3_q3 hy4_q4 hy3_le_y2 hy4_le_y3 hw_x2y3
        hY4_le hz3_le_z2 hY4_T4c hT4c_or
        (hf2_dich.imp id (fun h => ⟨hz2_eq ▸ h.2.1, h.2.2.1⟩))
        (hf3_tri.imp id (Or.imp id (fun h => ⟨h.2.1, h.2.2.1, h.2.2.2.imp id (fun h' => ⟨h'.1, hh₀_Tc h'.2⟩)⟩)))
        hf4_le hf5_le hfM_le hx3_le_x2
        hZt3 hZt3b hacc1 hacc3 (by linarith only [hfe']) (by linarith only [hfs'])
    · have hMge3_0 : M_ge3 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hMge3
      have hM4_eq_M2 : M₄ = M_2 := by
        apply Finset.Subset.antisymm _ hM2_sub
        intro h hh; by_contra hnot; exact Finset.notMem_empty h (hMge3_0 ▸ Finset.mem_sdiff.mpr ⟨hh, hnot⟩)
      by_cases hM2_0 : M_2 = ∅
      · have hM4_0 : M₄ = ∅ := hM4_eq_M2.trans hM2_0
        have hnot_f2 : ¬ ((layerW S.ctx.F 2 - S.ctx.Δ) + S.w.w_star + 1 ≤ S.w.a'.length + countGe S.w.b' 2) :=
          fun hf2' => hM4_empty_f2 ⟨hM4_0, nat_ss_of_f hs_pos hf2'⟩
        rcases hf2_dich with hf2' | ⟨_, hf2_z, hf2_21, hw_sy3⟩
        · exact False.elim (hnot_f2 hf2')
        · have hs_le : S.w.a'.length ≤ S.w.w_star := by linarith only [hsEa]
          have hh₁_eq3 : h₁ = 3 := by
            by_contra hne3
            have hh₁3 := (Finset.mem_Icc.mp hh₁).1
            have hh₁4 : h₁ ∈ Finset.Icc 4 S.ctx.D :=
              Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hh₁).2⟩
            exact Finset.notMem_empty h₁ (hM4_0 ▸ Finset.mem_filter.mpr ⟨hh₁4, hnotZO₁, nat_not_ss_of_gt hs_le hgt₁⟩)
          subst hh₁_eq3
          have hf3_22 : (layerW S.ctx.F 3 - S.ctx.Δ) + S.w.w_star + 1 ≤ countGe S.w.a' 2 + countGe S.w.b' 2 := by
            obtain ⟨U3, V3, hU3, hV3, hUV3, hle3⟩ :=
              fitBdry_nonZO_uv_of_noRedFB S.htop.hk0 S.w S.hnoRedFB hh₁_2 hnotZO₁
            by_cases hU1 : U3 = 1
            · have hV3' : V3 = 3 := by linarith only [hU1, hV3, hUV3]
              rw [hU1, hV3', countGe_one_eq_length S.w.ha'] at hle3
              exact False.elim (nat_not_ss_of_gt hs_le hgt₁ hle3)
            · have hU2 : U3 = 2 := by omega
              have hV2 : V3 = 2 := by linarith only [hU2, hUV3]
              rw [hU2, hV2] at hle3
              exact nat_f3_22_of_gt (lt_of_le_of_lt (Nat.le_add_right _ _) hgt₁) hle3
          have hM4_sum0 : ∑ h ∈ M₄, (layerW S.ctx.F h - S.ctx.Δ) = 0 := by rw [hM4_0, Finset.sum_empty]
          rw [hM4_sum0, add_zero] at hfe' hfs'
          exact sub1_ZO2_m1_arith S.w.w_star S.w.b_star S.w.a'.length S.w.b'.length
            (countGe S.w.a' 2) (countGe S.w.b' 2) (countGe S.w.b' 3) S.ctx.Bonus
            (deleteVertsEdges S.ctx.H Z).edgeSet.ncard Z.card (z 3) (tauAB S.ctx.H 1 1)
            E_tri.card k_tri S4 Z4 Y4 T4c (layerW S.ctx.F 2 - S.ctx.Δ) (layerW S.ctx.F 3 - S.ctx.Δ)
            h3b_le hB2 hx2_pos hx2_le_s (by linarith only [hsEa]) S.ht_gt hb_ge hy2_q2 hy3_q3 hw_sy3
            hY4_le hT4_cases hS11 h2tau' hktri_or' (hz2_eq ▸ hf2_z) hf2_21 hf3_22 hZ_unif_raw hacc1 hacc3
            (by linarith only [hfe']) (by linarith only [hfs'])
      · rcases hM2_sum_le with h0 | ⟨hfM, hw_x3y2⟩
        · exact False.elim (hM2_0 h0)
        · rw [hM4_eq_M2] at hfe' hfs'
          rcases hf3_tri with hf3_22 | hf3_other
          · rcases hf2_dich with hf2_ss | ⟨_, hf2_z, hf2_21, hw_sy3⟩
            · have hacc1_drop : 2 * (S.w.a'.length + S.w.b'.length - 1) +
                  (countGe S.w.b' 2 - (Z.card - min (S.w.a'.length - 1) Z.card)) + S4 + 2 * k_tri ≤
                  2 * S.w.w_star + 1 + 2 * ((deleteVertsEdges S.ctx.H Z).edgeSet.ncard + Z.card) := by
                linarith only [hacc1]
              have hacc3_drop : S.w.a'.length + S.w.b'.length - 1 +
                  2 * (countGe S.w.b' 2 - (Z.card - min (S.w.a'.length - 1) Z.card)) + S4 + k_tri ≤
                  2 * S.w.w_star + 1 + (deleteVertsEdges S.ctx.H Z).edgeSet.ncard + Z.card := by
                linarith only [hacc3]
              have hf_comb : (deleteVertsEdges S.ctx.H Z).edgeSet.ncard + 2 * Z.card + z 3 + Z4 + S.ctx.Bonus +
                  3 * S.w.w_star + 3 + T4c < (S.w.a'.length + S.w.b'.length - 1) + 3 * countGe S.w.b' 2 + Y4 := by
                have hst1 : 1 ≤ S.w.a'.length + S.w.b'.length := by linarith only [hs_pos]
                linarith only [hfs', hf2_ss, hf3_22, hfM, Nat.sub_add_cancel hst1]
              exact sub1_M2_ge2_arith S.w.w_star S.w.b_star S.w.a'.length S.w.b'.length
                (countGe S.w.a' 2) (countGe S.w.a' 3) (countGe S.w.b' 2) S.ctx.Bonus
                (deleteVertsEdges S.ctx.H Z).edgeSet.ncard Z.card (z 3) (tauAB S.ctx.H 1 1)
                E_tri.card k_tri S4 Z4 Y4 T4c
                h3b_le hB2 hx2_le_s hx3_le_x2 hsEa hb_ge hy2_q2 hw_x3y2 hY4_le hT4_cases
                hS11 h2tau' hktri_or' hx2_le_z2 hacc1_drop hacc3_drop hf_comb
            · set f_mid := (layerW S.ctx.F 3 - S.ctx.Δ) + ∑ h ∈ M_2, (layerW S.ctx.F h - S.ctx.Δ) with hf_mid_def
              have hfm2 : f_mid + S.w.a'.length + S.w.w_star + 2 ≤ 2 * countGe S.w.b' 2 := by
                linarith only [hf_mid_def, hf3_22, hfM]
              exact sub1_ZO2_m2_arith S.w.w_star S.w.b_star S.w.a'.length S.w.b'.length
                (countGe S.w.a' 2) (countGe S.w.a' 3) (countGe S.w.b' 2) (countGe S.w.b' 3) S.ctx.Bonus
                (deleteVertsEdges S.ctx.H Z).edgeSet.ncard Z.card (z 3) (tauAB S.ctx.H 1 1)
                E_tri.card k_tri S4 Z4 Y4 T4c (layerW S.ctx.F 2 - S.ctx.Δ) f_mid
                h3b_le hB2 hx2_pos hx2_le_s hx3_le_x2 hsEa S.ht_gt hb_ge hy2_q2 hy3_q3
                hw_sy3 hw_x3y2 hY4_le hT4_cases hS11 h2tau' hktri_or' (hz2_eq ▸ hf2_z) hf2_21 hfm2
                hZ_unif_raw hacc1 hacc3 (by linarith only [hf_mid_def, hfe']) (by linarith only [hf_mid_def, hfs'])
          · have hY4_T4c : 5 * Y4 ≤ 12 * T4c := by
              have hper : 5 * countGe S.w.b' 4 ≤ 12 * (S.w.w_star + 1 - S.w.a'.length) := by
                have hs_can := Nat.sub_add_cancel (show S.w.a'.length ≤ S.w.w_star + 1 by linarith only [hsEa])
                linarith only [hy4_q4, hy2_q2, hw_x3y2, hx3_le_x2, h3b, hsEa, hs_can]
              calc 5 * Y4 ≤ 5 * (T₄.card * countGe S.w.b' 4) := Nat.mul_le_mul_left 5 hY4_mul
                _ = T₄.card * (5 * countGe S.w.b' 4) := by ring
                _ ≤ T₄.card * (12 * (S.w.w_star + 1 - S.w.a'.length)) := Nat.mul_le_mul_left _ hper
                _ = 12 * T4c := by rw [hTc_eq]; ring
            have harith := fun (P : Prop) => @sub1_M24_f3other_arith P S.w.w_star S.w.b_star
              S.w.a'.length S.w.b'.length (countGe S.w.a' 2) (countGe S.w.a' 3) (countGe S.w.b' 2)
              (countGe S.w.b' 3) (countGe S.w.b' 4) S.ctx.Bonus (deleteVertsEdges S.ctx.H Z).edgeSet.ncard
              Z.card (z 3) k_tri S4 Z4 Y4 T4c (layerW S.ctx.F 2 - S.ctx.Δ) (layerW S.ctx.F 3 - S.ctx.Δ)
              (∑ h ∈ M_2, (layerW S.ctx.F h - S.ctx.Δ))
              h3b hB2 hx2_pos hx2_le_s hx3_le_x2 hsEa S.ht_gt hy2_q2 hy3_q3 hy4_q4
              hy3_le_y2 hy4_le_y3 hw_x3y2 hY4_le hY4_T4c hx2_le_z2 hz3_le_z2 hZ_unif_raw
              (hf2_dich.imp id (fun h => ⟨hz2_eq ▸ h.2.1, h.2.2.1⟩))
            rcases hf3_other with hf3_13 | ⟨_, hf3z, hf3t, hor⟩
            · exact harith False (Or.inl hf3_13) hfM hacc1 hacc3 hfe' hfs' (fun h _ _ => h)
            · by_cases hf2ss : (layerW S.ctx.F 2 - S.ctx.Δ) + S.w.w_star + 1 ≤ S.w.a'.length + countGe S.w.b' 2
              · exact harith True (Or.inr ⟨trivial, hf3z, hf3t, Or.inl hf2ss⟩) hfM hacc1 hacc3 hfe' hfs'
                  (fun _ hnf _ => hnf hf2ss)
              · by_cases hsZ : S.w.a'.length - 1 ≤ Z.card
                · exact not_lt_of_ge (S.open_cb T₄ M₄ M_2 hb_ge (fun _ => Finset.mem_filter)
                    (fun _ => Finset.mem_filter) hM4_eq_M2 hM4_gt (fun _ hh => (Finset.mem_filter.mp hh).2.1)
                    hM2_0 hZ_unif_raw hfM hacc1 hacc3 hfs' hY4_le hY4_T4c hsZ
                    (hf2_dich.resolve_left hf2ss).2.2.1 hf3z hf3t (hor.resolve_left hf2ss).1) hnotGoal
                · exact harith True (Or.inr ⟨trivial, hf3z, hf3t, Or.inr (hor.resolve_left hf2ss).1⟩)
                    hfM hacc1 hacc3 hfe' hfs' (fun _ _ h => absurd h hsZ)

end Erdos561
