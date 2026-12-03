module

public import Erdos561.Gap3.Leaf3.Gap3Leaf3No2TBrA

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-- **Complete Unconditional Closure of Gap 3 Leaf 3 Branch (2)**:
`D ≥ 4`, `|Ks| ≥ 2`, `k = 0`, `1 ∉ T(Ks)`, `2 ∉ T(Ks)`, `C_hit = ∅`, `W_D + r + 1 ≤ Δ`, `T(Ks) ≠ ∅`! -/
theorem gap3_leaf3_d4_multi_K_no2T_noChit {N D : ℕ} (hD : 4 ≤ D)
    {G : SimpleGraph (Fin N)} (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S_set : Finset ℕ}
    (hS : ∀ x ∈ S_set, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S_set 0))
    (hell : ellFam (shiftFam n m d S_set 0) 2 = D + 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S_set 0)))
    {a_top b_top : List ℕ} (hmem : (a_top, b_top) ∈ shiftFam n m d S_set 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S_set 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S_set 0 _ hmem).2) = 2)
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hK2 : 2 ≤ Ks.length) (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (he_del : G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard)
    (hWtop_2e : D * layerW (shiftFam n m d S_set 0) (D + 1) ≤
      2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    {X : Finset (Fin N)}
    (hHdeg : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks) X).degree v ≤ D - 1)
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (h1_hit : ∃ y ∈ achievableSet Ks X, y < a_top.length ∧
      ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) - y < b_top.length)
    (hWD_bd : layerW (shiftFam n m d S_set 0) D + X.card + 1 ≤
      (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card)
    (hT_ne : ∃ h ∈ Finset.Icc 1 D,
      ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
        layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
          (finsetAdd S_set (achievableSet Ks X)) 0) h <
        layerW (shiftFam n m d S_set 0) h)
    (hEr : ∀ K ∈ Ks, layerW (shiftFam n m d S_set 0) (D + 1) ≤
        ((Ks.erase K).map (fun K' => (D - bdryDef G D K') / 2)).sum →
      ∃ h' ∈ Finset.Icc 1 D,
        (((Ks.erase K).map (fun K' => (K'.card - 1) / 2)).sum + X.card) +
          layerW (shiftFam n m (d + (((Ks.erase K).map (fun K' => (K'.card - 1) / 2)).sum + X.card))
            (finsetAdd S_set (achievableSet (Ks.erase K) X)) 0) h' <
          layerW (shiftFam n m d S_set 0) h')
    (hno_Chit : ∀ h ∈ Finset.Icc 3 D,
      layerW (shiftFam n m d S_set 0) h ≤
        max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1) + countGe b_top 2 - 1))
    (h2_not_T : layerW (shiftFam n m d S_set 0) 2 ≤
      ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
        layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
          (finsetAdd S_set (achievableSet Ks X)) 0) 2) :
    targetLFam (shiftFam n m d S_set 0) ≤ G.edgeSet.ncard := by
  set F := shiftFam n m d S_set 0
  set Δ := (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card
  set F' := shiftFam n m (d + Δ) (finsetAdd S_set (achievableSet Ks X)) 0
  set T_set := (Finset.Icc 1 D).filter (fun h => Δ + layerW F' h < layerW F h)
  have hTne : T_set.Nonempty := by
    rcases hT_ne with ⟨h, hhI, hhlt⟩
    exact ⟨h, Finset.mem_filter.mpr ⟨hhI, hhlt⟩⟩
  set h_min := T_set.min' hTne
  have hhmin_mem : h_min ∈ T_set := Finset.min'_mem T_set hTne
  have hhmin_I := Finset.mem_Icc.mp (Finset.mem_filter.mp hhmin_mem).1
  have hhmin_lt : Δ + layerW F' h_min < layerW F h_min := (Finset.mem_filter.mp hhmin_mem).2
  have hF_val := isValidFam_shiftFam hn hm d S_set 0
  have ha_v : IsValidSeq a_top := (hF_val _ hmem).1
  have hb_v : IsValidSeq b_top := (hF_val _ hmem).2
  have h1_not_T : layerW F 1 ≤ Δ + layerW F' 1 := by
    rcases h1_hit with ⟨y, hyA, hya, hyb⟩
    have hca1 : countGe a_top 1 = a_top.length := by
      rw [countGe_eq_card_fin]
      rw [Finset.filter_true_of_mem (fun i _ => isValidSeq_pos ha_v i), Finset.card_univ, Fintype.card_fin]
    have hcb1 : countGe b_top 1 = b_top.length := by
      rw [countGe_eq_card_fin]
      rw [Finset.filter_true_of_mem (fun i _ => isValidSeq_pos hb_v i), Finset.card_univ, Fintype.card_fin]
    have h1 := layerW_drop_of_achievable_k0 hn hm hS hmem hnd (fun K hK => (hcomp K hK).hodd)
      hyA (h := 1) (u := 1) (v := 1) le_rfl (by omega) (by rwa [hca1]) (by rw [hcb1]; exact hyb)
    rw [hca1, hcb1] at h1
    change a_top.length + b_top.length - 1 ≤ Δ + layerW F' 1 at h1
    have hup1 : layerW F 1 = a_top.length + b_top.length - 1 :=
      (shiftFam_layerW_upper_k0 (by omega) hn hm hS hmem haD hb2).1
    omega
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
  by_cases hbr2B : countGe a_top h_min + b_top.length - 1 < countGe a_top (h_min - 1) + countGe b_top 2 - 1
  · exact gap3_leaf3_d4_multi_K_no2T_noChit_br2B hD hn hm hS hG hell hIH hmem haD hb2
      hnd hdisj hK2 hcomp hWtop_2e he_X hWD_bd hno_Chit hmin_ge3 hmin_le hhmin_lt hlo_drop hbr2B
  · exact gap3_leaf3_d4_multi_K_no2T_noChit_br2A hD hdeg hn hm hS hG hell hIH hmem haD hb2
      hnd hdisj hK2 hcomp he_del hWtop_2e hHdeg he_X h1_hit hWD_bd hEr hno_Chit
      hmin_ge3 hmin_le hhmin_lt hlo_drop (by omega)

end Erdos561
