module

public import Erdos561.Gap3.Leaf3.Gap3Leaf3ChitBrA
public import Erdos561.Gap3.Leaf3.Gap3Leaf3ChitNo2T
public import Erdos561.Gap3.Leaf3.Gap3Leaf3MinKD4
public import Erdos561.Gap3.Leaf3.Gap3Leaf3W1MinK

public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-- **Gap 3 Leaf 3 `C_hit ≠ ∅` Closure (`gap3_leaf3_d4_multi_K_Chit`)**:
Closes `|Ks| ≥ 2`, `4 ≤ D`, `k = 0`, `1 ∉ T(Ks)`, `W_D(F) + r + 1 ≤ Δ`, `C_hit ≠ ∅`. -/
theorem gap3_leaf3_d4_multi_K_Chit
    {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)} (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S 0)) (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hnu : matchingNum G ≤ lenFam (shiftFam n m d S 0) - 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    (a_top b_top : List ℕ) (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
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
    (hT_ne : ∃ h ∈ Finset.Icc 1 D,
      ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
        layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
          (finsetAdd S (achievableSet Ks X)) 0) h <
        layerW (shiftFam n m d S 0) h)
    (hEr : ∀ K ∈ Ks, layerW (shiftFam n m d S 0) (D + 1) ≤
        ((Ks.erase K).map (fun K' => (D - bdryDef G D K') / 2)).sum →
      ∃ h' ∈ Finset.Icc 1 D,
        (((Ks.erase K).map (fun K' => (K'.card - 1) / 2)).sum + X.card) +
          layerW (shiftFam n m (d + (((Ks.erase K).map (fun K' => (K'.card - 1) / 2)).sum + X.card))
            (finsetAdd S (achievableSet (Ks.erase K) X)) 0) h' <
          layerW (shiftFam n m d S 0) h')
    (hChit : ∃ h ∈ Finset.Icc 3 D,
      max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1) + countGe b_top 2 - 1) <
      layerW (shiftFam n m d S 0) h)
    (hNoSix : ¬ (D = 6 ∧ Ks.length = 3 ∧ layerW (shiftFam n m d S 0) (D+1) = 2 ∧
      ∃ C ∈ Ks, ∃ A ∈ Ks, ∃ B ∈ Ks,
        bdryDef G D C = 4 ∧ bdryDef G D A = 2 ∧ bdryDef G D B = 0)) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  set F := shiftFam n m d S 0
  set Δ := (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card
  set F' := shiftFam n m (d + Δ) (finsetAdd S (achievableSet Ks X)) 0
  by_cases h2T : Δ + layerW F' 2 < layerW F 2
  · by_cases hbrB : countGe a_top 2 + b_top.length - 1 < a_top.length + countGe b_top 2 - 1
    · exact gap3_leaf3_d4_multi_K_2inT_brB_Chit hD hn hm hS hG hell hIH a_top b_top
        hmem haD hb2 hbrB Ks hnd hdisj hK2 hcomp hWtop_2e X he_X h1_hit hWD_bd h2T
    · by_cases hD4 : D = 4
      · subst hD4
        exact leaf3_d4_chit_close hn hm hS hG hell hIH a_top b_top hmem haD hb2 hChit
          Ks hnd hdisj hK2 hcomp he_del hWtop_2e X hHdeg he_X h1_hit hWD_bd (Or.inl ⟨h2T, by omega⟩)
      · have hD5 : 5 ≤ D := by omega
        by_cases hW1 : layerW F (D + 1) ≤ 1
        · exact gap3_leaf3_chit_w1_close hD5 hdeg hn hm hS hG hell hnu hIH a_top b_top hmem
            haD hb2 hW1 hChit Ks hnd hdisj hK2 hcomp hnuK hWtop_2e
        · exact gap3_leaf3_chit_brA_close hD5 hdeg hn hm hS hG hell hIH a_top b_top hmem
            haD hb2 (by change 2 ≤ layerW F (D + 1); omega) hChit Ks hnd hdisj hK2 hcomp
            he_del hWtop_2e X hHdeg he_X h1_hit hWD_bd hEr h2T (by omega)
  · have h2_not_T : layerW F 2 ≤ Δ + layerW F' 2 := by omega
    set T_set := (Finset.Icc 1 D).filter (fun h => Δ + layerW F' h < layerW F h)
    have hTne : T_set.Nonempty := by
      rcases hT_ne with ⟨h, hhI, hhlt⟩
      exact ⟨h, Finset.mem_filter.mpr ⟨hhI, hhlt⟩⟩
    set h_min := T_set.min' hTne
    have hhmin_mem : h_min ∈ T_set := Finset.min'_mem T_set hTne
    have hhmin_I := Finset.mem_Icc.mp (Finset.mem_filter.mp hhmin_mem).1
    have hhmin_lt : Δ + layerW F' h_min < layerW F h_min := (Finset.mem_filter.mp hhmin_mem).2
    have h1_not_T : layerW F 1 ≤ Δ + layerW F' 1 :=
      layerW_one_untrapped_of_h1_hit hn hm hS hmem hnd hcomp h1_hit
    have hmin_ge3 : 3 ≤ h_min := by
      by_contra hlt; push Not at hlt
      have : h_min = 1 ∨ h_min = 2 := by omega
      rcases this with h1 | h2
      · rw [h1] at hhmin_lt; omega
      · rw [h2] at hhmin_lt; omega
    have hmin_le : h_min ≤ D - 1 := by
      by_contra hgt; push Not at hgt
      have hD_eq : h_min = D := by omega
      rw [hD_eq] at hhmin_lt; omega
    have hlo_drop : ∀ h ∈ Finset.Icc 1 (h_min - 1), layerW F h ≤ Δ + layerW F' h := fun h hh => by
      by_contra hgt; push Not at hgt
      have hI := Finset.mem_Icc.mp hh
      have hm : h ∈ T_set := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hI.1, by omega⟩, hgt⟩
      have := Finset.min'_le T_set h hm
      omega
    by_cases hWhmin_small : layerW F h_min ≤ Δ + (layerW F (D + 1) - 1)
    · exact gap3_leaf3_d4_multi_K_small_whmin hD hn hm hS hG hell hIH hmem haD hb2
        hnd hdisj hK2 hcomp hWtop_2e he_X hWD_bd hmin_ge3 hmin_le hhmin_lt hlo_drop hWhmin_small
    · by_cases hD4 : D = 4
      · subst hD4
        exact leaf3_d4_chit_close hn hm hS hG hell hIH a_top b_top hmem haD hb2 hChit
          Ks hnd hdisj hK2 hcomp he_del hWtop_2e X hHdeg he_X h1_hit hWD_bd
          (Or.inr ⟨h2_not_T, h_min, Finset.mem_Icc.mpr ⟨hmin_ge3, hmin_le⟩,
            hhmin_lt, hlo_drop, by change Δ + layerW F (4 + 1) ≤ layerW F h_min; omega⟩)
      · have hD5 : 5 ≤ D := by omega
        by_cases hW1 : layerW F (D + 1) ≤ 1
        · exact gap3_leaf3_chit_w1_close hD5 hdeg hn hm hS hG hell hnu hIH a_top b_top hmem
            haD hb2 hW1 hChit Ks hnd hdisj hK2 hcomp hnuK hWtop_2e
        · exact gap3_leaf3_chit_no2T_close hD5 hdeg hn hm hS hG hell hnu hIH a_top b_top hmem
            haD hb2 (by change 2 ≤ layerW F (D + 1); omega) hChit Ks hnd hdisj hK2 hcomp hnuK
            he_del hWtop_2e X hHdeg he_X h1_hit hWD_bd hEr h2_not_T
            (Finset.mem_Icc.mpr ⟨hmin_ge3, hmin_le⟩) hhmin_lt hlo_drop
            (by change Δ + layerW F (D + 1) ≤ layerW F h_min; omega) hNoSix

end Erdos561
