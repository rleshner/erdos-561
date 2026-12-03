module

public import Erdos561.Gap3.Leaf3.Gap3Leaf3ChitNo2TMixed


public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-- **Gap 3 Leaf 3 `C_hit ≠ ∅`, `2 ∉ T(Ks)` Large-`W_{h_min}` Closure (`gap3_leaf3_chit_no2T_close`)**:
Closes `targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard` for `5 ≤ D` when `2 ∉ T(Ks)`,
`h_min ∈ Icc 3 (D - 1)` is minimal in `T(Ks)`, and `Δ + W ≤ layerW F h_min`. -/
theorem gap3_leaf3_chit_no2T_close
    {N D : ℕ} (hD : 5 ≤ D) {G : SimpleGraph (Fin N)} (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S 0)) (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hnu : matchingNum G ≤ lenFam (shiftFam n m d S 0) - 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    (a_top b_top : List ℕ) (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    (hW2 : 2 ≤ layerW (shiftFam n m d S 0) (D + 1))
    (_hChit : ∃ h ∈ Finset.Icc 3 D,
      max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1) + countGe b_top 2 - 1) <
      layerW (shiftFam n m d S 0) h)
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint) (hK2 : 2 ≤ Ks.length)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (hnuK : ∀ K ∈ Ks, matchingNum (inducedOn G K) = (K.card - 1) / 2)
    (he_del : G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard)
    (hWtop_2e : D * layerW (shiftFam n m d S 0) (D + 1) ≤
      2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    (X : Finset (Fin N))
    (hHdeg : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks) X).degree v ≤ D - 1)
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (h1_hit : ∃ y ∈ achievableSet Ks X, y < a_top.length ∧
      ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) - y < b_top.length)
    (hWD_bd : layerW (shiftFam n m d S 0) D + X.card + 1 ≤
      (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card)
    (hEr : ∀ K ∈ Ks, layerW (shiftFam n m d S 0) (D + 1) ≤
        ((Ks.erase K).map (fun K' => (D - bdryDef G D K') / 2)).sum →
      ∃ h' ∈ Finset.Icc 1 D,
        (((Ks.erase K).map (fun K' => (K'.card - 1) / 2)).sum + X.card) +
          layerW (shiftFam n m (d + (((Ks.erase K).map (fun K' => (K'.card - 1) / 2)).sum + X.card))
            (finsetAdd S (achievableSet (Ks.erase K) X)) 0) h' <
          layerW (shiftFam n m d S 0) h')
    (_h2_not_T : layerW (shiftFam n m d S 0) 2 ≤
      ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
      layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
        (finsetAdd S (achievableSet Ks X)) 0) 2)
    {h_min : ℕ} (hhmin_I : h_min ∈ Finset.Icc 3 (D - 1))
    (hhmin_lt : ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
      layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
        (finsetAdd S (achievableSet Ks X)) 0) h_min <
      layerW (shiftFam n m d S 0) h_min)
    (hlo_drop : ∀ h ∈ Finset.Icc 1 (h_min - 1),
      layerW (shiftFam n m d S 0) h ≤
        ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
        layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
          (finsetAdd S (achievableSet Ks X)) 0) h)
    (hWhmin_ge : ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
      layerW (shiftFam n m d S 0) (D + 1) ≤ layerW (shiftFam n m d S 0) h_min)
    (hNoSix : ¬ (D = 6 ∧ Ks.length = 3 ∧ layerW (shiftFam n m d S 0) (D+1) = 2 ∧
      ∃ C ∈ Ks, ∃ A ∈ Ks, ∃ B ∈ Ks,
        bdryDef G D C = 4 ∧ bdryDef G D A = 2 ∧ bdryDef G D B = 0)) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  by_cases h5 : D = 5
  · exact gap3_degree_five_no2T gap2_caseII_close hD hdeg hn hm hS hG hell hnu hIH
      a_top b_top hmem haD hb2 hW2 _hChit Ks hnd hdisj hK2 hcomp hnuK he_del hWtop_2e
      X hHdeg he_X h1_hit hWD_bd hEr _h2_not_T hhmin_I hhmin_lt hlo_drop hWhmin_ge h5
  by_cases hsingle :
      ((Icc 1 D).filter (fun h => layerW (shiftFam n m d S 0) h <
        (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) = {D})
  · exact gap3_single_low_layer_of_caseII gap2_caseII_close hD hdeg hn hm hS hG hell hnu hIH
      a_top b_top hmem haD hb2 _hChit Ks hnd hdisj hcomp hnuK he_X hW2 hWtop_2e
      hsingle hNoSix
  by_cases h6 : D=6
  · subst h6
    obtain ⟨A,hA,hmax⟩ := exists_max_mem Ks
      (by intro he; simp only [he,List.length_nil] at hK2; omega) (fun K => K.card/2)
    obtain hslack | hclosed := gap3_bottom_slack_of_caseII gap2_caseII_close hD hdeg hn hm hS hG hell hnu
      hIH a_top b_top hmem haD hb2 _hChit Ks hnd hdisj hcomp hnuK he_X hW2 hWtop_2e hNoSix A hA
    · apply gap3_six_layers hn hm hS hG hell hIH hmem haD hb2 hnd hdisj hcomp hmax
        he_del he_X hhmin_I hlo_drop hhmin_lt hWhmin_ge hslack hsingle
      norm_num only [show 6+1=7 by decide] at hWtop_2e
      omega
    · exact hclosed
  set F := shiftFam n m d S 0
  set w_tot := (Ks.map (fun K => (K.card - 1) / 2)).sum
  set e_const := (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum
  set Δ := w_tot + X.card
  set W := layerW F (D + 1)
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  have hhmin_I' := Finset.mem_Icc.mp hhmin_I
  by_cases hnoChit_min : layerW F h_min ≤
      max (countGe a_top h_min + b_top.length - 1) (countGe a_top (h_min - 1) + countGe b_top 2 - 1)
  · by_cases hbr2B : countGe a_top h_min + b_top.length - 1 <
        countGe a_top (h_min - 1) + countGe b_top 2 - 1
    · exact absurd (chit_noChit_br2B_hmin_false (by omega) hn hm hS hmem haD hb2 hnd hcomp hhmin_I
        hhmin_lt hWhmin_ge hnoChit_min hbr2B) False.elim
    · push Not at hbr2B
      exact chit_hmin_noChit_br2A_close hD hdeg hn hm hS hG hell hnu hIH a_top b_top hmem haD hb2
        hW2 Ks hnd hdisj hK2 hcomp hnuK he_del hWtop_2e X hHdeg he_X h1_hit hWD_bd hEr hhmin_I
        hhmin_lt hlo_drop hWhmin_ge hnoChit_min hbr2B hsingle
  push Not at hnoChit_min
  have hΔ_pos : 1 ≤ Δ := by
    have hKne : Ks.toFinset.Nonempty := by
      cases Ks with
      | nil => simp at hK2
      | cons K _ => exact ⟨K, List.mem_toFinset.mpr (List.mem_cons_self ..)⟩
    obtain ⟨K₀, hK₀⟩ := hKne
    have hK₀' := hcomp K₀ (List.mem_toFinset.mp hK₀)
    have h2w := oddDegDComp_two_mul_w_ge_D hK₀'
    have hodd := oddDegDComp_card_eq hK₀'
    have hle : (K₀.card - 1) / 2 ≤ w_tot :=
      List.le_sum_of_mem (List.mem_map.mpr ⟨K₀, List.mem_toFinset.mp hK₀, rfl⟩)
    dsimp only [Δ]; omega
  obtain ⟨K_max, hKmax_f, hKmax_ge⟩ := Finset.exists_max_image Ks.toFinset (fun K => K.card / 2) (by
    cases Ks with
    | nil => simp at hK2
    | cons K _ => exact ⟨K, List.mem_toFinset.mpr (List.mem_cons_self ..)⟩)
  have hKm : K_max ∈ Ks := List.mem_toFinset.mp hKmax_f
  have hKmax : ∀ K ∈ Ks, K.card / 2 ≤ K_max.card / 2 := fun K hK =>
    hKmax_ge K (List.mem_toFinset.mpr hK)
  obtain ⟨Us, hUtop, hUmono, hUdeg, hUe_raw, hUe_Flow⟩ :=
    uncapped_peel_bounds (by omega) hn hm hS hG hell hIH hnd hdisj hcomp hHdeg hΔ_pos
  have hlo_peel := peel_low_layers_bound (by omega) hhmin_I'.1 hhmin_I'.2 hn hm hS hG hell hIH
    hnd hdisj hcomp hΔ_pos hlo_drop (hUe_raw h_min (Finset.mem_Icc.mpr ⟨by omega, hhmin_I'.2⟩))
  set S_peel := ∑ h ∈ Finset.Icc h_min (D - 1), (Us h).card
  set I_pos := (Finset.Icc h_min (D - 1)).filter (fun h => Δ < layerW F h)
  set A_pos := ∑ h ∈ I_pos, (layerW F h - Δ)
  have hLF_sum : targetLFam F = (∑ h ∈ Finset.Icc 1 D, layerW F h) + W := by
    have h1 := targetLFam_eq_sum_layerW (isValidFam_shiftFam hn hm d S 0)
    rw [hell, show Finset.Icc 1 (D + 1) = insert (D + 1) (Finset.Icc 1 D) by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), add_comm] at h1
    exact h1
  have hsplit_1D : ∑ h ∈ Finset.Icc 1 D, layerW F h =
      (∑ h ∈ Finset.Icc 1 (h_min - 1), layerW F h) + (∑ h ∈ Finset.Icc h_min (D - 1), layerW F h) + layerW F D := by
    have hU : Finset.Icc 1 (D - 1) = Finset.Icc 1 (h_min - 1) ∪ Finset.Icc h_min (D - 1) := by
      ext h; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hd : Disjoint (Finset.Icc 1 (h_min - 1)) (Finset.Icc h_min (D - 1)) :=
      Finset.disjoint_left.mpr (fun h h1 h2 => by
        have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega)
    have h1 : ∑ h ∈ Finset.Icc 1 (D - 1), layerW F h =
        (∑ h ∈ Finset.Icc 1 (h_min - 1), layerW F h) + ∑ h ∈ Finset.Icc h_min (D - 1), layerW F h := by
      rw [hU, Finset.sum_union hd]
    have h2 : Finset.Icc 1 D = insert D (Finset.Icc 1 (D - 1)) := by
      ext h; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h2, Finset.sum_insert (by simp; omega), h1]; ring
  have hmid_ub : ∑ h ∈ Finset.Icc h_min (D - 1), layerW F h ≤ (D - h_min) * Δ + A_pos := by
    have h1 : ∑ h ∈ Finset.Icc h_min (D - 1), layerW F h ≤
        ∑ h ∈ Finset.Icc h_min (D - 1), (Δ + (layerW F h - Δ)) :=
      Finset.sum_le_sum (fun _ _ => by omega)
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
        show D - 1 + 1 - h_min = D - h_min by omega, smul_eq_mul] at h1
    have h2 : ∑ h ∈ Finset.Icc h_min (D - 1), (layerW F h - Δ) = A_pos := by
      dsimp only [A_pos, I_pos]
      rw [Finset.sum_subset (Finset.filter_subset ..)]
      intro h hh hnot
      have : layerW F h ≤ Δ := by by_contra hgt; push Not at hgt; exact hnot (Finset.mem_filter.mpr ⟨hh, hgt⟩)
      omega
    rwa [h2] at h1
  have hGe_lb : D * Δ + e_const + H.edgeSet.ncard ≤ G.edgeSet.ncard := by
    have hDmul : D * Δ = D * w_tot + D * X.card := Nat.mul_add ..
    linarith only [he_del, he_X, hDmul]
  by_cases hclose3 : A_pos + layerW F D + W ≤ Δ + e_const + S_peel
  · exact chit_step3_close_nat (by omega) hhmin_I'.2 (by linarith only [hLF_sum, hsplit_1D])
      hlo_peel hmid_ub hclose3 hGe_lb
  push Not at hclose3
  have hA_lb : e_const + S_peel + X.card + 2 ≤ A_pos + W := by omega
  by_cases hu1_big : ∀ h ∈ I_pos,
      layerW F h + 1 ≤ Δ + (Us h).card ∨
      ∃ x ∈ S, ∃ W_blue : ℕ,
        (n.drop x, m.drop (d - x)) ∈ F ∧
        1 ≤ countGe (m.drop (d - x)) h ∧
        layerW F h ≤ (n.drop x).length + countGe (m.drop (d - x)) h - 1 ∧
        K_max.card + bdryDef G D K_max < (h + 1) * countGe (m.drop (d - x)) h ∧
        K_max.card / 2 ≤ W_blue ∧
        (h + 1) * countGe (m.drop (d - x)) h ≤ 4 * W_blue + 2 * D - 2 ∧
        layerW F h - Δ ≤ (Us h).card + (countGe (m.drop (d - x)) h - 1 - W_blue)
  · exact absurd (chit_all_u1_big_close (by omega) hdeg hn hm hS hG hnd hdisj hK2 hcomp hWtop_2e
      (hUdeg 3 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) hKm hKmax hhmin_I hW2 hA_lb hu1_big)
      False.elim
  · exact chit_d5_hmin_chit_mixed_close hD hdeg hn hm hS hG hell hnu hIH a_top b_top hmem haD hb2
      hW2 Ks hnd hdisj hK2 hcomp hnuK he_del hWtop_2e X hHdeg he_X hWD_bd hEr hhmin_I hhmin_lt
      hlo_drop hWhmin_ge hnoChit_min hUtop hUmono hUdeg hUe_raw hUe_Flow hKm hKmax
      hclose3 hA_lb hu1_big hsingle

end Erdos561
