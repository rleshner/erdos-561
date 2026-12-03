module

public import Erdos561.Gap3.Leaf3.Gap3Leaf3ChitBrABr2Master

public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

lemma brA_driver_sum_1D_Csat {D : ℕ} (hD : 5 ≤ D)
    {F : Finset (List ℕ × List ℕ)} {a_top b_top : List ℕ}
    (_ha_v : IsValidSeq a_top) (hb_v : IsValidSeq b_top)
    (hW1_eq : layerW F 1 = a_top.length + b_top.length - 1)
    {B C C_sat : Finset ℕ} (hB_sub : B ⊆ Finset.Icc 3 D) (hC_sub : C ⊆ Finset.Icc 3 D)
    (hBC_disj : Disjoint B C)
    (hWh_A : ∀ h ∈ Finset.Icc 2 D \ (B ∪ C), layerW F h ≤ countGe a_top h + b_top.length - 1)
    (hWh_B : ∀ h ∈ B, layerW F h ≤ countGe a_top (h - 1) + countGe b_top 2 - 1)
    (hCsat_C : C_sat ⊆ C)
    (hCsat_I : C_sat ⊆ Finset.Icc 3 (D - 1)) :
    ∑ h ∈ Finset.Icc 1 D, layerW F h ≤
      a_top.length + (∑ h ∈ Finset.Icc 2 D \ C_sat, countGe a_top h) +
      (if B = ∅ then 0 else countGe a_top 2 - countGe a_top D) +
      (D - B.card - C.card) * (b_top.length - 1) +
      B.card * (countGe b_top 2 - 1) +
      ∑ h ∈ C, layerW F h := by
  set A := Finset.Icc 2 D \ (B ∪ C)
  have ht_pos : 1 ≤ b_top.length := isValidSeq_length_pos hb_v
  have hBC_sub2 : B ∪ C ⊆ Finset.Icc 2 D := fun h hh => by
    have hI3 := (Finset.union_subset hB_sub hC_sub) hh
    exact Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hI3).1; omega, (Finset.mem_Icc.mp hI3).2⟩
  have hcard_A : A.card + B.card + C.card = D - 1 := by
    have h1 := Finset.card_sdiff_add_card_eq_card hBC_sub2
    rw [Finset.card_union_of_disjoint hBC_disj, Nat.card_Icc] at h1
    dsimp only [A]; omega
  have hIcc_split : Finset.Icc 1 D = insert 1 (Finset.Icc 2 D) := by ext x; simp; omega
  have h1_not : 1 ∉ Finset.Icc 2 D := by simp
  have hsplit_2D : ∑ h ∈ Finset.Icc 2 D, layerW F h =
      (∑ h ∈ A, layerW F h) + (∑ h ∈ B, layerW F h) + ∑ h ∈ C, layerW F h := by
    rw [← Finset.sum_sdiff hBC_sub2, Finset.sum_union hBC_disj, add_assoc]
  have hsum_A : ∑ h ∈ A, layerW F h ≤ (∑ h ∈ A, countGe a_top h) + A.card * (b_top.length - 1) := by
    calc ∑ h ∈ A, layerW F h
        ≤ ∑ h ∈ A, (countGe a_top h + (b_top.length - 1)) := Finset.sum_le_sum fun h hh => by
            have := hWh_A h hh; omega
      _ = (∑ h ∈ A, countGe a_top h) + A.card * (b_top.length - 1) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
  have hsum_B : ∑ h ∈ B, layerW F h ≤ (∑ h ∈ B, countGe a_top (h - 1)) + B.card * (countGe b_top 2 - 1) := by
    calc ∑ h ∈ B, layerW F h
        ≤ ∑ h ∈ B, (countGe a_top (h - 1) + (countGe b_top 2 - 1)) := Finset.sum_le_sum fun h hh => by
            have := hWh_B h hh; omega
      _ = (∑ h ∈ B, countGe a_top (h - 1)) + B.card * (countGe b_top 2 - 1) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
  have hCsat_sub2 : C_sat ⊆ Finset.Icc 2 D := fun h hh => by
    have := Finset.mem_Icc.mp (hCsat_I hh); exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have htele := antitone_ABC_sum_le (by omega : 3 ≤ D) (fun h => countGe a_top h)
    (fun u v _ huv _ => ns_countGe_antitone a_top huv) hB_sub hC_sub hBC_disj
  have hsplit_sat : (∑ h ∈ Finset.Icc 2 D \ C_sat, countGe a_top h) +
      (∑ h ∈ C_sat, countGe a_top h) = ∑ h ∈ Finset.Icc 2 D, countGe a_top h :=
    Finset.sum_sdiff hCsat_sub2
  have hsat_le_C : ∑ h ∈ C_sat, countGe a_top h ≤ ∑ h ∈ C, countGe a_top h :=
    Finset.sum_le_sum_of_subset hCsat_C
  have hca_bound : (∑ h ∈ A, countGe a_top h) + (∑ h ∈ B, countGe a_top (h - 1)) ≤
      (∑ h ∈ Finset.Icc 2 D \ C_sat, countGe a_top h) +
      (if B = ∅ then 0 else countGe a_top 2 - countGe a_top D) := by
    dsimp only [A] at htele ⊢
    linarith only [htele, hsplit_sat, hsat_le_C]
  have hmul_t : (D - B.card - C.card) * (b_top.length - 1) =
      (b_top.length - 1) + A.card * (b_top.length - 1) := by
    have : D - B.card - C.card = 1 + A.card := by omega
    rw [this, Nat.add_mul, one_mul]
  have hst : a_top.length + b_top.length - 1 = a_top.length + (b_top.length - 1) := by omega
  rw [hIcc_split, Finset.sum_insert h1_not, hW1_eq, hst, hsplit_2D]
  linarith only [hsum_A, hsum_B, hca_bound, hmul_t]

lemma brA_driver_sum_1D_Bsing {D v_st : ℕ} (hD : 5 ≤ D)
    {F : Finset (List ℕ × List ℕ)} {a_top b_top : List ℕ}
    (hb_v : IsValidSeq b_top)
    (hW1_eq : layerW F 1 = a_top.length + b_top.length - 1)
    {B C C_sat : Finset ℕ} (hBeq : B = {v_st})
    (hB_sub : B ⊆ Finset.Icc 3 D) (hC_sub : C ⊆ Finset.Icc 3 D)
    (hBC_disj : Disjoint B C)
    (hWh_A : ∀ h ∈ Finset.Icc 2 D \ (B ∪ C), layerW F h ≤ countGe a_top h + b_top.length - 1)
    (hWh_B : ∀ h ∈ B, layerW F h ≤ countGe a_top (h - 1) + countGe b_top 2 - 1)
    (hCsat_ins : C_sat ⊆ insert v_st C) :
    ∑ h ∈ Finset.Icc 1 D, layerW F h ≤
      a_top.length + (∑ h ∈ Finset.Icc 2 D \ C_sat, countGe a_top h) +
      countGe a_top 2 +
      (D - 1 - C.card) * (b_top.length - 1) +
      (countGe b_top 2 - 1) +
      ∑ h ∈ C, layerW F h := by
  set A := Finset.Icc 2 D \ (B ∪ C)
  have ht_pos : 1 ≤ b_top.length := isValidSeq_length_pos hb_v
  have hBC_sub2 : B ∪ C ⊆ Finset.Icc 2 D := fun h hh => by
    have hI3 := (Finset.union_subset hB_sub hC_sub) hh
    exact Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hI3).1; omega, (Finset.mem_Icc.mp hI3).2⟩
  have hB_card : B.card = 1 := by rw [hBeq, Finset.card_singleton]
  have hcard_A : A.card + 1 + C.card = D - 1 := by
    have h1 := Finset.card_sdiff_add_card_eq_card hBC_sub2
    rw [Finset.card_union_of_disjoint hBC_disj, hB_card, Nat.card_Icc] at h1
    dsimp only [A]; omega
  have hIcc_split : Finset.Icc 1 D = insert 1 (Finset.Icc 2 D) := by ext x; simp; omega
  have h1_not : 1 ∉ Finset.Icc 2 D := by simp
  have hsplit_2D : ∑ h ∈ Finset.Icc 2 D, layerW F h =
      (∑ h ∈ A, layerW F h) + (∑ h ∈ B, layerW F h) + ∑ h ∈ C, layerW F h := by
    rw [← Finset.sum_sdiff hBC_sub2, Finset.sum_union hBC_disj, add_assoc]
  have hsum_A : ∑ h ∈ A, layerW F h ≤ (∑ h ∈ A, countGe a_top h) + A.card * (b_top.length - 1) := by
    calc ∑ h ∈ A, layerW F h
        ≤ ∑ h ∈ A, (countGe a_top h + (b_top.length - 1)) := Finset.sum_le_sum fun h hh => by
            have := hWh_A h hh; omega
      _ = (∑ h ∈ A, countGe a_top h) + A.card * (b_top.length - 1) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
  have hv_mem : v_st ∈ B := hBeq ▸ Finset.mem_singleton_self v_st
  have hv_ge3 := (Finset.mem_Icc.mp (hB_sub hv_mem)).1
  have hsum_B : ∑ h ∈ B, layerW F h ≤ countGe a_top 2 + (countGe b_top 2 - 1) := by
    rw [hBeq, Finset.sum_singleton]
    have h1 := hWh_B v_st hv_mem
    have h2 : countGe a_top (v_st - 1) ≤ countGe a_top 2 := ns_countGe_antitone a_top (by omega)
    omega
  have hA_sub_sat : A ⊆ Finset.Icc 2 D \ C_sat := fun h hh => by
    rcases Finset.mem_sdiff.mp hh with ⟨hhI, hnotBC⟩
    refine Finset.mem_sdiff.mpr ⟨hhI, fun hsat => hnotBC ?_⟩
    rw [hBeq]
    rcases Finset.mem_insert.mp (hCsat_ins hsat) with rfl | hhC
    · exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
    · exact Finset.mem_union_right _ hhC
  have hca_A : ∑ h ∈ A, countGe a_top h ≤ ∑ h ∈ Finset.Icc 2 D \ C_sat, countGe a_top h :=
    Finset.sum_le_sum_of_subset hA_sub_sat
  have hmul_t : (D - 1 - C.card) * (b_top.length - 1) =
      (b_top.length - 1) + A.card * (b_top.length - 1) := by
    have : D - 1 - C.card = 1 + A.card := by omega
    rw [this, Nat.add_mul, one_mul]
  have hst : a_top.length + b_top.length - 1 = a_top.length + (b_top.length - 1) := by omega
  rw [hIcc_split, Finset.sum_insert h1_not, hW1_eq, hst, hsplit_2D]
  linarith only [hsum_A, hsum_B, hca_A, hmul_t]

lemma brA_driver_eq_cap_close {N D W : ℕ} (hD : 5 ≤ D) (hW2 : 2 ≤ W)
    {G : SimpleGraph (Fin N)} (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    {a_top b_top : List ℕ} (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    (ha_v : IsValidSeq a_top) (hb_v : IsValidSeq b_top)
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint) (hK2 : 2 ≤ Ks.length)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X : Finset (Fin N)}
    (_hHdeg : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks) X).degree v ≤ D - 1)
    {K_max K₂ K_star : Finset (Fin N)} (hKm : K_max ∈ Ks)
    (hKmax : ∀ K ∈ Ks, K.card / 2 ≤ K_max.card / 2)
    (hK₂_mem : K₂ ∈ Ks.erase K_max)
    (hWD_le_Kmax : layerW (shiftFam n m d S 0) D ≤
      ((Ks.erase K_max).map (fun K' => (K'.card - 1) / 2)).sum + K₂.card / 2 - 1)
    (ht_le_WD : b_top.length ≤ layerW (shiftFam n m d S 0) D)
    (ht_lt_Δ : b_top.length < (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card)
    (hK_mem : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁_sub : Ks₁ ⊆ Ks.toFinset.erase K_star)
    (hs_gt : (∑ K ∈ Ks₁, K.card / 2) + K_star.card / 2 < a_top.length)
    (hW2r_lt : (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card < b_top.length)
    (hWtop_2e : D * W ≤ 2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    (hLF_sum : targetLFam (shiftFam n m d S 0) =
      (∑ h ∈ Finset.Icc 1 D, layerW (shiftFam n m d S 0) h) + W)
    (hG_lb0 : D * ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum +
      (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤ G.edgeSet.ncard)
    (hW1_eq : layerW (shiftFam n m d S 0) 1 = a_top.length + b_top.length - 1)
    (hW2_val : layerW (shiftFam n m d S 0) 2 = countGe a_top 2 + b_top.length - 1)
    (h2_trap : ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
      layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
        (finsetAdd S (achievableSet Ks X)) 0) 2 <
      layerW (shiftFam n m d S 0) 2)
    (hca2_Δ : countGe a_top 2 ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card)
    (hcaD_pos : 1 ≤ countGe a_top D)
    (hWtop_ge : countGe a_top D + countGe b_top 2 - 1 ≤ W)
    {B C C_big : Finset ℕ} (hB_sub : B ⊆ Finset.Icc 3 D) (hC_sub : C ⊆ Finset.Icc 3 D)
    (hBC_disj : Disjoint B C)
    (hWh_A : ∀ h ∈ Finset.Icc 2 D \ (B ∪ C),
      layerW (shiftFam n m d S 0) h ≤ countGe a_top h + b_top.length - 1)
    (hWh_B : ∀ h ∈ B, layerW (shiftFam n m d S 0) h ≤ countGe a_top (h - 1) + countGe b_top 2 - 1)
    (hCbig_eq : C_big = C.filter (fun h =>
      (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card < layerW (shiftFam n m d S 0) h))
    (hCbig_sub : C_big ⊆ Finset.Icc 3 (D - 1))
    (hChit_cond : ∀ h ∈ C,
      max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1) + countGe b_top 2 - 1) <
        layerW (shiftFam n m d S 0) h)
    (hnot_close_er : ¬ (∑ h ∈ (Finset.Icc 1 D).filter
        (fun h => layerW (shiftFam n m d S 0) h <
          (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card),
        (layerW (shiftFam n m d S 0) h -
          (((Ks.erase K_max).map (fun K => (K.card - 1) / 2)).sum + X.card +
            layerW (shiftFam n m
              (d + (((Ks.erase K_max).map (fun K => (K.card - 1) / 2)).sum + X.card))
              (finsetAdd S (achievableSet (Ks.erase K_max) X)) 0) h)) + W ≤
      ((Ks.erase K_max).map (fun K => (D - bdryDef G D K) / 2)).sum))
    {W_red t_need : ℕ} (htneed_pos : 1 ≤ t_need)
    (hWt_eq : (b_top.length - 1) + (W_red - (t_need - 1)) =
      (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card)
    {Us_unc Us_c V_unc : ℕ → Finset (Fin N)}
    (hUdeg_unc : ∀ v ∈ Finset.Icc 2 D, ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) (Us_unc v)).degree w ≤ v - 1)
    (_hUc_top : Us_c D = ∅)
    (hUc_mono : ∀ v ∈ Finset.Icc 2 (D - 1), Us_c (v + 1) ⊆ Us_c v)
    (hUc_leM_all : ∀ v ∈ Finset.Icc 2 D, (Us_c v).card ≤ t_need - 1)
    (hUc_deg : ∀ h ∈ Finset.Icc 2 D,
      (Us_c h).card = t_need - 1 ∨
      ∀ v : Fin N, (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) (Us_c h)).degree v ≤ h - 1)
    (hU2_eq : (Us_c 2).card = t_need - 1)
    (hUB_e' : 2 * (t_need - 1) + (∑ v ∈ Finset.Icc 3 (D - 1), (Us_c v).card) +
      (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) (Us_c 2)).edgeSet.ncard ≤
      (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard)
    (hVunc_anti : ∀ u v, 3 ≤ u → u ≤ v → v ≤ D - 1 → V_unc v ⊆ V_unc u)
    (hVunc_deg : ∀ v ∈ Finset.Icc 3 D, ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) ((Us_c 2) ∪ V_unc v)).degree w ≤ v - 1)
    (hVunc_bd : ∀ C_sat ⊆ Finset.Icc 3 (D - 1),
      a_top.length + (∑ h ∈ Finset.Icc 2 D \ C_sat, countGe a_top h) +
        (∑ h ∈ C_sat, (V_unc h).card) ≤
      2 * W_red + (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) (Us_c 2)).edgeSet.ncard) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  set F := shiftFam n m d S 0
  set Δ := (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card
  set e_const := (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  set U := Us_c 2
  set H₂ := deleteVertsEdges H U
  set S_Us := ∑ v ∈ Finset.Icc 3 (D - 1), (Us_c v).card
  have ht_pos : 1 ≤ b_top.length := isValidSeq_length_pos hb_v
  have hcb2_pos : 1 ≤ countGe b_top 2 := List.length_pos_of_mem
    (List.mem_filter.mpr ⟨List.getElem_mem (isValidSeq_length_pos hb_v), by simp [hb2]⟩)
  have hW_cb2 : W + (countGe b_top 2 - 1) ≤ 2 * W - 1 := by
    have h1 := Nat.add_le_add_right hcaD_pos (countGe b_top 2 - 1)
    have h2 := (Nat.add_sub_assoc hcb2_pos (countGe a_top D)).symm
    exact Nat.le_sub_one_of_lt (by linarith only [h1, h2, hWtop_ge])
  have hW_le_2W1 : W ≤ 2 * W - 1 := le_trans (Nat.le_add_right W _) hW_cb2
  have hLF : targetLFam F = (∑ h ∈ Finset.Icc 1 D, layerW F h) + W := hLF_sum
  have hG_lb : D * Δ + e_const + H.edgeSet.ncard ≤ G.edgeSet.ncard := hG_lb0
  have hUB_e : 2 * (t_need - 1) + S_Us + H₂.edgeSet.ncard ≤ H.edgeSet.ncard := hUB_e'
  have hUc_sub : ∀ u v, 2 ≤ u → u ≤ v → v ≤ D → Us_c v ⊆ Us_c u := fun u v hu huv hv => by
    have hstep : ∀ k, u + k ≤ D → Us_c (u + k) ⊆ Us_c u := by
      intro k; induction k with
      | zero => intro _; exact Finset.Subset.rfl
      | succ k ih =>
        intro hk
        exact Finset.Subset.trans (hUc_mono (u + k) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
          (ih (by omega))
    have := hstep (v - u) (by omega)
    rwa [show u + (v - u) = v by omega] at this
  let Us_eff : ℕ → Finset (Fin N) := fun v =>
    if v ≤ 2 then Us_unc 2 else if (Us_c v).card < t_need - 1 then Us_c v else U ∪ V_unc v
  have hUdeg_eff : ∀ v ∈ Finset.Icc 2 D, ∀ w : Fin N,
      (deleteVertsEdges H (Us_eff v)).degree w ≤ v - 1 := fun v hv w => by
    have hvI := Finset.mem_Icc.mp hv
    by_cases hv2 : v = 2
    · subst hv2
      have hUv : Us_eff 2 = Us_unc 2 := by dsimp only [Us_eff]; exact if_pos le_rfl
      exact hUv ▸ hUdeg_unc 2 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) w
    · by_cases hltM : (Us_c v).card < t_need - 1
      · have hUv : Us_eff v = Us_c v := by
          dsimp only [Us_eff]; rw [if_neg (by omega), if_pos hltM]
        rcases hUc_deg v hv with hEq | hdegv
        · omega
        · exact hUv ▸ hdegv w
      · have hUv : Us_eff v = U ∪ V_unc v := by
          dsimp only [Us_eff]; rw [if_neg (by omega), if_neg hltM]
        exact hUv ▸ hVunc_deg v (Finset.mem_Icc.mpr ⟨by omega, hvI.2⟩) w
  have hUanti_eff : ∀ u v, 3 ≤ u → u ≤ v → v ≤ D - 1 → Us_eff v ⊆ Us_eff u :=
    fun u v hu huv hv => by
      have hv2 : ¬ v ≤ 2 := by omega
      have hu2 : ¬ u ≤ 2 := by omega
      dsimp only [Us_eff]
      rw [if_neg hv2, if_neg hu2]
      have hsub_uv : Us_c v ⊆ Us_c u := hUc_sub u v (by omega) huv (by omega)
      by_cases hlt_u : (Us_c u).card < t_need - 1
      · have hlt_v : (Us_c v).card < t_need - 1 := lt_of_le_of_lt (Finset.card_le_card hsub_uv) hlt_u
        rw [if_pos hlt_v, if_pos hlt_u]; exact hsub_uv
      · rw [if_neg hlt_u]
        by_cases hlt_v : (Us_c v).card < t_need - 1
        · rw [if_pos hlt_v]
          exact Finset.Subset.trans (hUc_sub 2 v le_rfl (by omega) (by omega)) Finset.subset_union_left
        · rw [if_neg hlt_v]
          exact Finset.union_subset_union Finset.Subset.rfl (hVunc_anti u v hu huv hv)
  have hBC_card_le : B.card + C.card ≤ D - 2 := by
    have h1 := Finset.card_le_card (Finset.union_subset hB_sub hC_sub)
    rw [Finset.card_union_of_disjoint hBC_disj, Nat.card_Icc] at h1; omega
  have h2Wred : 2 * W_red = 2 * (t_need - 1) + 2 * (Δ - (b_top.length - 1)) := by
    omega
  rcases brA_unified_C_bound_of_not_close_er hD hW2 hdeg hn hm hS hG hmem haD hb2 hnd hdisj hK2 hcomp
      hUdeg_eff hUanti_eff hKm hKmax hK₂_mem hWD_le_Kmax ht_le_WD hK_mem hKs₁_sub hs_gt hW2r_lt
      hWtop_2e hW1_eq hW2_val h2_trap hca2_Δ hcaD_pos hWtop_ge hB_sub hC_sub hBC_disj
      hWh_A hWh_B hCbig_eq hCbig_sub hChit_cond hnot_close_er with
    ⟨E_err, hsl_ec, hC_sum⟩ | ⟨v_st, hBeq, hv_sdiff, E_err, hec, hC_sum⟩
  · set C_sat := C_big.filter (fun h => ¬ (Us_c h).card < t_need - 1)
    have hCsat_I : C_sat ⊆ Finset.Icc 3 (D - 1) := (Finset.filter_subset _ _).trans hCbig_sub
    have hCsat_C : C_sat ⊆ C := (Finset.filter_subset _ _).trans (hCbig_eq ▸ Finset.filter_subset _ _)
    have hUs_sum : ∑ h ∈ C_big, (Us_eff h).card ≤ S_Us + ∑ h ∈ C_sat, (V_unc h).card := by
      have hpt : ∀ h ∈ C_big, (Us_eff h).card ≤
          (Us_c h).card + (if h ∈ C_sat then (V_unc h).card else 0) := fun h hh => by
        have hhI := Finset.mem_Icc.mp (hCbig_sub hh)
        dsimp only [Us_eff]; rw [if_neg (by omega)]
        by_cases hltM : (Us_c h).card < t_need - 1
        · rw [if_pos hltM]; simp only [C_sat, Finset.mem_filter, hltM, not_true_eq_false, and_false, ↓reduceIte, add_zero]; exact le_rfl
        · rw [if_neg hltM, if_pos (Finset.mem_filter.mpr ⟨hh, hltM⟩)]
          have hEqM : (Us_c h).card = t_need - 1 := by
            have := hUc_leM_all h (Finset.mem_Icc.mpr ⟨by omega, by omega⟩); omega
          exact le_trans (Finset.card_union_le U (V_unc h)) (by rw [show U = Us_c 2 from rfl, hU2_eq, hEqM])
      have h1 := Finset.sum_le_sum hpt
      rw [Finset.sum_add_distrib, ← Finset.sum_filter,
          show C_big.filter (· ∈ C_sat) = C_sat by ext h; simp only [Finset.mem_filter, C_sat]; tauto] at h1
      have h2 : ∑ h ∈ C_big, (Us_c h).card ≤ S_Us := Finset.sum_le_sum_of_subset hCbig_sub
      linarith only [h1, h2]
    have hsum1D : ∑ h ∈ Finset.Icc 1 D, layerW F h ≤
        a_top.length + (∑ h ∈ Finset.Icc 2 D \ C_sat, countGe a_top h) +
        (if B = ∅ then 0 else countGe a_top 2 - countGe a_top D) +
        (D - B.card - C.card) * (b_top.length - 1) + B.card * (countGe b_top 2 - 1) +
        ∑ h ∈ C, layerW F h :=
      brA_driver_sum_1D_Csat hD ha_v hb_v hW1_eq hB_sub hC_sub hBC_disj hWh_A hWh_B hCsat_C hCsat_I
    have hvbd : a_top.length + (∑ h ∈ Finset.Icc 2 D \ C_sat, countGe a_top h) +
        (∑ h ∈ C_sat, (V_unc h).card) ≤ 2 * W_red + H₂.edgeSet.ncard := hVunc_bd C_sat hCsat_I
    have hsl_ec' : 2 * W - 1 + E_err ≤ e_const + ((D - 2 - B.card - C.card) * (Δ - (b_top.length - 1)) +
        (B.card - 1) * (Δ - (countGe b_top 2 - 1))) := hsl_ec
    have hC_sum' : ∑ h ∈ C, layerW F h ≤ C.card * Δ + (∑ h ∈ C_big, (Us_eff h).card) + E_err := hC_sum
    by_cases hB0 : B = ∅
    · subst hB0
      simp only [Finset.card_empty, Nat.sub_zero, Nat.zero_sub, zero_mul, add_zero, zero_add, ↓reduceIte]
        at hsum1D hsl_ec' hBC_card_le
      have hmul_id : (D - C.card) * (b_top.length - 1) + 2 * (Δ - (b_top.length - 1)) +
          (D - 2 - C.card) * (Δ - (b_top.length - 1)) = (D - C.card) * Δ := by
        have hs : D - C.card = 2 + (D - 2 - C.card) := by omega
        have htΔ : (b_top.length - 1) + (Δ - (b_top.length - 1)) = Δ := by
          omega
        calc (D - C.card) * (b_top.length - 1) + 2 * (Δ - (b_top.length - 1)) + (D - 2 - C.card) * (Δ - (b_top.length - 1))
            = (2 + (D - 2 - C.card)) * ((b_top.length - 1) + (Δ - (b_top.length - 1))) := by rw [hs]; ring
          _ = (D - C.card) * Δ := by rw [← hs, htΔ]
      have hDC_eq : (D - C.card) * Δ + C.card * Δ = D * Δ := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      have hW_sl : W + E_err ≤ e_const + (D - 2 - C.card) * (Δ - (b_top.length - 1)) := by
        linarith only [hW_le_2W1, hsl_ec']
      linarith only [hLF, hsum1D, hC_sum', hUs_sum, hvbd, hUB_e, h2Wred, hmul_id, hDC_eq, hW_sl, hG_lb]
    · rw [if_neg hB0] at hsum1D
      have hB_pos : 1 ≤ B.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hB0)
      have hca_sub_Δ : countGe a_top 2 - countGe a_top D ≤ Δ :=
        le_trans (Nat.sub_le _ _) hca2_Δ
      have hcb2_Δ : countGe b_top 2 - 1 ≤ Δ := by
        have h1 : countGe b_top 2 ≤ b_top.length := List.length_filter_le ..
        omega
      have hmul_id : (D - B.card - C.card) * (b_top.length - 1) + 2 * (Δ - (b_top.length - 1)) +
          (D - 2 - B.card - C.card) * (Δ - (b_top.length - 1)) = (D - B.card - C.card) * Δ := by
        have hs : D - B.card - C.card = 2 + (D - 2 - B.card - C.card) := by omega
        have htΔ : (b_top.length - 1) + (Δ - (b_top.length - 1)) = Δ := by
          omega
        calc (D - B.card - C.card) * (b_top.length - 1) + 2 * (Δ - (b_top.length - 1)) +
            (D - 2 - B.card - C.card) * (Δ - (b_top.length - 1))
            = (2 + (D - 2 - B.card - C.card)) * ((b_top.length - 1) + (Δ - (b_top.length - 1))) := by rw [hs]; ring
          _ = (D - B.card - C.card) * Δ := by rw [← hs, htΔ]
      have hB_id : (B.card - 1) * (countGe b_top 2 - 1) + (B.card - 1) * (Δ - (countGe b_top 2 - 1)) =
          (B.card - 1) * Δ := by
        rw [← Nat.mul_add, Nat.add_sub_of_le hcb2_Δ]
      have hB_split : B.card * (countGe b_top 2 - 1) =
          (countGe b_top 2 - 1) + (B.card - 1) * (countGe b_top 2 - 1) := by
        conv_lhs => rw [show B.card = 1 + (B.card - 1) by omega, Nat.add_mul, one_mul]
      have hDC_eq : (D - B.card - C.card) * Δ + Δ + (B.card - 1) * Δ + C.card * Δ = D * Δ := by
        calc (D - B.card - C.card) * Δ + Δ + (B.card - 1) * Δ + C.card * Δ
            = (D - B.card - C.card + 1 + (B.card - 1) + C.card) * Δ := by ring
          _ = D * Δ := by rw [show D - B.card - C.card + 1 + (B.card - 1) + C.card = D by omega]
      have hW_sl : W + (countGe b_top 2 - 1) + E_err ≤
          e_const + ((D - 2 - B.card - C.card) * (Δ - (b_top.length - 1)) +
            (B.card - 1) * (Δ - (countGe b_top 2 - 1))) := by
        linarith only [hW_cb2, hsl_ec']
      linarith only [hLF, hsum1D, hC_sum', hUs_sum, hvbd, hUB_e, h2Wred, hmul_id, hB_id, hB_split,
        hDC_eq, hW_sl, hca_sub_Δ, hG_lb]
  · set C_ext_big := insert v_st C_big
    have hv_I3 : v_st ∈ Finset.Icc 3 (D - 1) := (Finset.mem_sdiff.mp hv_sdiff).1
    have hv_notC : v_st ∉ C := (Finset.mem_sdiff.mp hv_sdiff).2
    have hv_nbig : v_st ∉ C_big := fun hb => hv_notC (Finset.mem_filter.mp (hCbig_eq ▸ hb)).1
    have hCext_sub : C_ext_big ⊆ Finset.Icc 3 (D - 1) :=
      Finset.insert_subset_iff.mpr ⟨hv_I3, hCbig_sub⟩
    set C_sat := C_ext_big.filter (fun h => ¬ (Us_c h).card < t_need - 1)
    have hCsat_I : C_sat ⊆ Finset.Icc 3 (D - 1) :=
      Finset.Subset.trans (Finset.filter_subset _ _) hCext_sub
    have hCsat_ins : C_sat ⊆ insert v_st C :=
      Finset.Subset.trans (Finset.filter_subset _ _)
        (Finset.insert_subset_insert v_st (hCbig_eq ▸ Finset.filter_subset _ _))
    have hUs_sum : (∑ h ∈ C_big, (Us_eff h).card) + (Us_eff v_st).card ≤
        S_Us + ∑ h ∈ C_sat, (V_unc h).card := by
      have hins_eq : (∑ h ∈ C_big, (Us_eff h).card) + (Us_eff v_st).card =
          ∑ h ∈ C_ext_big, (Us_eff h).card := by
        dsimp only [C_ext_big]; rw [Finset.sum_insert hv_nbig, add_comm]
      rw [hins_eq]
      have hpt : ∀ h ∈ C_ext_big, (Us_eff h).card ≤
          (Us_c h).card + (if h ∈ C_sat then (V_unc h).card else 0) := fun h hh => by
        have hhI := Finset.mem_Icc.mp (hCext_sub hh)
        dsimp only [Us_eff]; rw [if_neg (by omega)]
        by_cases hltM : (Us_c h).card < t_need - 1
        · rw [if_pos hltM]; simp only [C_sat, Finset.mem_filter, hltM, not_true_eq_false, and_false, ↓reduceIte, add_zero]; exact le_rfl
        · have hhs : h ∈ C_sat := Finset.mem_filter.mpr ⟨hh, hltM⟩
          rw [if_neg hltM, if_pos hhs]
          have hEqM : (Us_c h).card = t_need - 1 := by
            have := hUc_leM_all h (Finset.mem_Icc.mpr ⟨by omega, by omega⟩); omega
          have hUcard : U.card = (Us_c h).card := by rw [show U = Us_c 2 from rfl, hU2_eq, hEqM]
          exact le_trans (Finset.card_union_le U (V_unc h)) (by rw [hUcard])
      have h1 := Finset.sum_le_sum hpt
      rw [Finset.sum_add_distrib, ← Finset.sum_filter] at h1
      have h2 : ∑ h ∈ C_ext_big, (Us_c h).card ≤ S_Us := Finset.sum_le_sum_of_subset hCext_sub
      have h3 : C_ext_big.filter (fun h => h ∈ C_sat) = C_sat := by
        ext h; simp only [Finset.mem_filter, C_sat]; tauto
      rw [h3] at h1; linarith only [h1, h2]
    have hsum1D : ∑ h ∈ Finset.Icc 1 D, layerW F h ≤
        a_top.length + (∑ h ∈ Finset.Icc 2 D \ C_sat, countGe a_top h) +
        countGe a_top 2 +
        (D - 1 - C.card) * (b_top.length - 1) +
        (countGe b_top 2 - 1) +
        ∑ h ∈ C, layerW F h :=
      brA_driver_sum_1D_Bsing hD hb_v hW1_eq hBeq hB_sub hC_sub hBC_disj
        hWh_A hWh_B hCsat_ins
    have hvbd : a_top.length + (∑ h ∈ Finset.Icc 2 D \ C_sat, countGe a_top h) +
        (∑ h ∈ C_sat, (V_unc h).card) ≤ 2 * W_red + H₂.edgeSet.ncard :=
      hVunc_bd C_sat hCsat_I
    have hec' : 2 * W - 1 + E_err ≤ e_const := hec
    have hC_sum' : ∑ h ∈ C, layerW F h ≤
        C.card * Δ + (∑ h ∈ C_big, (Us_eff h).card) + (Us_eff v_st).card + E_err := hC_sum
    have hca2_Δ' : countGe a_top 2 ≤ Δ := hca2_Δ
    have hB_card : B.card = 1 := by rw [hBeq, Finset.card_singleton]
    have hmul_le : (D - 1 - C.card) * (b_top.length - 1) + 2 * (Δ - (b_top.length - 1)) ≤
        (D - 1 - C.card) * Δ := by
      have h2le : 2 ≤ D - 1 - C.card := by omega
      have h1 : 2 * (Δ - (b_top.length - 1)) ≤ (D - 1 - C.card) * (Δ - (b_top.length - 1)) :=
        Nat.mul_le_mul_right _ h2le
      have htΔ : (b_top.length - 1) + (Δ - (b_top.length - 1)) = Δ := by
        omega
      have h2 : (D - 1 - C.card) * (b_top.length - 1) + (D - 1 - C.card) * (Δ - (b_top.length - 1)) =
          (D - 1 - C.card) * Δ := by
        rw [← Nat.mul_add, htΔ]
      linarith only [h1, h2]
    have hDC_eq : (D - 1 - C.card) * Δ + Δ + C.card * Δ = D * Δ := by
      calc (D - 1 - C.card) * Δ + Δ + C.card * Δ
          = (D - 1 - C.card + 1 + C.card) * Δ := by ring
        _ = D * Δ := by rw [show D - 1 - C.card + 1 + C.card = D by omega]
    have hW_ec : W + (countGe b_top 2 - 1) + E_err ≤ e_const := by
      linarith only [hW_cb2, hec']
    linarith only [hLF, hsum1D, hC_sum', hUs_sum, hvbd, hUB_e, h2Wred, hmul_le, hDC_eq,
      hca2_Δ', hW_ec, hG_lb]

end Erdos561
