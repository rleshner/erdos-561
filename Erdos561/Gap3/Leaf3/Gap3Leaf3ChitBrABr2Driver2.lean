module

public import Erdos561.Gap3.Leaf3.Gap3Leaf3ChitBrABr2Driver
public import Erdos561.Gap3.Leaf3.Gap3Leaf3ChitBrAKr1

public section

open SimpleGraph

namespace Erdos561

open scoped Classical

lemma brA_vst_Us_sum_bound {N D v_st : ℕ} (hD : 5 ≤ D)
    {Us_c : ℕ → Finset (Fin N)} (hUc_top : Us_c D = ∅)
    (hUc_mono : ∀ v ∈ Finset.Icc 2 (D - 1), Us_c (v + 1) ⊆ Us_c v)
    {C C_big : Finset ℕ} (hCbig_sub_C : C_big ⊆ C) (hCbig_sub : C_big ⊆ Finset.Icc 3 (D - 1))
    (hv_sdiff : v_st ∈ Finset.Icc 3 (D - 1) \ C) :
    let S_Us := ∑ v ∈ Finset.Icc 3 (D - 1), (Us_c v).card
    let S_C := (∑ h ∈ C_big, (Us_c h).card) + (Us_c v_st).card
    S_C ≤ S_Us ∧
    (∑ h ∈ Finset.Icc 2 D \ C, (Us_c h).card) + 2 * S_C ≤ 2 * (Us_c 2).card + 2 * S_Us := by
  intro S_Us S_C
  have hv_I3 : v_st ∈ Finset.Icc 3 (D - 1) := (Finset.mem_sdiff.mp hv_sdiff).1
  have hv_notC : v_st ∉ C := (Finset.mem_sdiff.mp hv_sdiff).2
  have hv_nbig : v_st ∉ C_big := fun hb => hv_notC (hCbig_sub_C hb)
  have hSC_ins : S_C = ∑ h ∈ insert v_st C_big, (Us_c h).card := by
    dsimp only [S_C]; rw [Finset.sum_insert hv_nbig, add_comm]
  have hins_sub : insert v_st C_big ⊆ Finset.Icc 3 (D - 1) :=
    Finset.insert_subset_iff.mpr ⟨hv_I3, hCbig_sub⟩
  have hSC_le : S_C ≤ S_Us := by
    rw [hSC_ins]; exact Finset.sum_le_sum_of_subset hins_sub
  have hv_le_2 : (Us_c v_st).card ≤ (Us_c 2).card := by
    have hstep : ∀ k, 2 + k ≤ D → Us_c (2 + k) ⊆ Us_c 2 := by
      intro k; induction k with
      | zero => intro _; exact Finset.Subset.rfl
      | succ k ih =>
        intro hk
        exact (hUc_mono (2 + k) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).trans (ih (by omega))
    have hvI := Finset.mem_Icc.mp hv_I3
    have hsub := hstep (v_st - 2) (by omega)
    rw [show 2 + (v_st - 2) = v_st by omega] at hsub
    exact Finset.card_le_card hsub
  have hsum_AC : (∑ h ∈ Finset.Icc 2 D \ C, (Us_c h).card) + (∑ h ∈ C_big, (Us_c h).card) ≤
      (Us_c 2).card + S_Us := by
    have hdisj : Disjoint (Finset.Icc 2 D \ C) C_big :=
      Finset.disjoint_left.mpr fun h h1 h2 => (Finset.mem_sdiff.mp h1).2 (hCbig_sub_C h2)
    rw [← Finset.sum_union hdisj]
    have hsub_2D : (Finset.Icc 2 D \ C) ∪ C_big ⊆ Finset.Icc 2 D :=
      Finset.union_subset Finset.sdiff_subset (fun h hh => by
        have hhI := Finset.mem_Icc.mp (hCbig_sub hh)
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hsum_2D : ∑ h ∈ Finset.Icc 2 D, (Us_c h).card = (Us_c 2).card + S_Us := by
      have hI1 : Finset.Icc 2 D = insert D (Finset.Icc 2 (D - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hI2 : Finset.Icc 2 (D - 1) = insert 2 (Finset.Icc 3 (D - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hI1, Finset.sum_insert (by simp; omega), hUc_top, Finset.card_empty, zero_add,
          hI2, Finset.sum_insert (by simp)]
    exact le_trans (Finset.sum_le_sum_of_subset hsub_2D) (le_of_eq hsum_2D)
  refine ⟨hSC_le, ?_⟩
  dsimp only [S_C] at hSC_le ⊢
  linarith only [hsum_AC, hSC_le, hv_le_2]

lemma brA_kr1_two_SC_close {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {F : Finset (List ℕ × List ℕ)}
    {a_top b_top : List ℕ} (hb_v : IsValidSeq b_top)
    (hArr_ab : Arrows G (starForestL a_top) (starForestL b_top))
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X U_B : Finset (Fin N)}
    {W e_const w_tot Δ S_Us S_C E_err W_red W_out t_need k₁ k₂ eHR : ℕ}
    (_hW2 : 2 ≤ W) (hW_ec : 2 * W - 1 + E_err ≤ e_const)
    (hLF_sum : targetLFam F = (∑ h ∈ Finset.Icc 1 D, layerW F h) + W)
    (hG_lb : D * Δ + e_const + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤ G.edgeSet.ncard)
    (hW1_eq : layerW F 1 = a_top.length + b_top.length - 1)
    {C : Finset ℕ} (hC_sub : C ⊆ Finset.Icc 3 D) (hCne : C.Nonempty)
    (hWh_A : ∀ h ∈ Finset.Icc 2 D \ C, layerW F h ≤ countGe a_top h + b_top.length - 1)
    {K_red : Finset (Finset (Fin N))} (hKred_sub : K_red ⊆ Ks.toFinset) (hKr1 : K_red.card = 1)
    (hWred_eq : W_red = ∑ K ∈ K_red, K.card / 2)
    (hW_split : W_out + W_red = w_tot)
    (hw_tot_eq : w_tot = ∑ K ∈ Ks.toFinset, K.card / 2)
    (htneed_eq : t_need = b_top.length - (W_out + X.card))
    (htneed_pos : 1 ≤ t_need) (htneed_lt_Wred : t_need ≤ W_red - 1)
    (hk₂_eq : k₂ = U_B.card) (hk_eq : k₁ + k₂ = t_need - 1) (hk_le_Wred : k₁ + k₂ ≤ W_red)
    (hbd1' : 2 * a_top.length + (∑ h ∈ Finset.Icc 2 D \ C, countGe a_top h) + C.card ≤
      2 * W_red + 1 + 2 * eHR)
    (heH_use : 2 * k₂ + k₁ + S_Us + eHR ≤ (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard)
    (hD_C_t : (D - C.card) * (b_top.length - 1) + (D - C.card) * (W_red - (k₁ + k₂)) = (D - C.card) * Δ)
    (hD_C_Δ : (D - C.card) * Δ + C.card * Δ = D * Δ)
    {Us_c : ℕ → Finset (Fin N)}
    (hUc_deg : ∀ h ∈ Finset.Icc 2 D, ∀ v,
      (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) (Us_c h)).degree v ≤ h - 1)
    (hC_tot_SC : ∑ h ∈ C, layerW F h ≤ C.card * Δ + (S_C + E_err))
    (h2SA_SC : (∑ h ∈ Finset.Icc 2 D \ C, (Us_c h).card) + 2 * S_C ≤ 2 * U_B.card + 2 * S_Us) :
    targetLFam F ≤ G.edgeSet.ncard := by
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  set A_set := Finset.Icc 2 D \ C
  set E_A := ∑ h ∈ A_set, countGe a_top h
  set r := D - C.card
  have hC_pos : 1 ≤ C.card := Finset.card_pos.mpr hCne
  have hC_sub2 : C ⊆ Finset.Icc 2 D := fun h hh => by
    have := Finset.mem_Icc.mp (hC_sub hh); exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
  have hC_card_le : C.card ≤ D - 2 := by
    have h1 := Finset.card_le_card hC_sub; rw [Nat.card_Icc] at h1; omega
  have hr1 : 1 ≤ r := by dsimp only [r]; omega
  have hcard_A : A_set.card = r - 1 := by
    have h1 := Finset.card_sdiff_add_card_eq_card hC_sub2
    rw [Nat.card_Icc] at h1; dsimp only [A_set, r] at h1 ⊢; omega
  obtain ⟨K₀, hK₀_eq⟩ := Finset.card_eq_one.mp hKr1
  have hK₀_tf : K₀ ∈ Ks.toFinset := hKred_sub (hK₀_eq ▸ Finset.mem_singleton_self K₀)
  have hK₀_mem : K₀ ∈ Ks := List.mem_toFinset.mp hK₀_tf
  have hWred_K₀ : W_red = K₀.card / 2 := by rw [hWred_eq, hK₀_eq, Finset.sum_singleton]
  have hWout_K₀ : W_out = ∑ K ∈ Ks.toFinset.erase K₀, K.card / 2 := by
    have her := Finset.add_sum_erase Ks.toFinset (fun K => K.card / 2) hK₀_tf
    omega
  obtain ⟨Z', _, hZ'card, R_z, hRz_cov, ⟨cA_z⟩⟩ :=
    kr1_split_K0_red_copy hb_v hArr_ab hnd hdisj hcomp hK₀_mem hWout_K₀ htneed_eq htneed_pos
      (by rw [← hWred_K₀]; exact htneed_lt_Wred)
  have hZ'_eq : Z'.card = 2 * (W_red - (k₁ + k₂)) := by rw [hZ'card, hWred_K₀, hk_eq]
  have hWE1 : W + E_err + 1 ≤ e_const := by omega
  have hA_sub2D : A_set ⊆ Finset.Icc 2 D := Finset.sdiff_subset
  have hr_id : 2 * W_red + 2 * (r - 1) * (W_red - (k₁ + k₂)) =
      2 * r * (W_red - (k₁ + k₂)) + 2 * (k₁ + k₂) := by
    zify [hk_le_Wred, hr1]; ring
  have hEA_ub : E_A ≤ 2 * (r - 1) * (W_red - (k₁ + k₂)) + ∑ h ∈ A_set, (Us_c h).card := by
    calc E_A ≤ ∑ h ∈ A_set, (Z'.card + (Us_c h).card) := Finset.sum_le_sum fun h hh => by
            have hhI := Finset.mem_Icc.mp (hA_sub2D hh)
            exact kr1_countGe_le_Z_add_Uh hhI.1 (hUc_deg h (hA_sub2D hh)) hRz_cov cA_z
      _ = A_set.card * Z'.card + ∑ h ∈ A_set, (Us_c h).card := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
      _ = 2 * (r - 1) * (W_red - (k₁ + k₂)) + ∑ h ∈ A_set, (Us_c h).card := by
            rw [hcard_A, hZ'_eq]; ring
  have ht_pos : 1 ≤ b_top.length := isValidSeq_length_pos hb_v
  have hsum_SC : ∑ h ∈ Finset.Icc 1 D, layerW F h ≤
      a_top.length + E_A + r * (b_top.length - 1) + C.card * Δ + (S_C + E_err) := by
    have hIcc_split : Finset.Icc 1 D = insert 1 (Finset.Icc 2 D) := by ext x; simp; omega
    have h1_not : 1 ∉ Finset.Icc 2 D := by simp
    have hsplit_2D : ∑ h ∈ Finset.Icc 2 D, layerW F h =
        (∑ h ∈ A_set, layerW F h) + ∑ h ∈ C, layerW F h := (Finset.sum_sdiff hC_sub2).symm
    have hsum_A : ∑ h ∈ A_set, layerW F h ≤ E_A + A_set.card * (b_top.length - 1) := by
      calc ∑ h ∈ A_set, layerW F h
          ≤ ∑ h ∈ A_set, (countGe a_top h + (b_top.length - 1)) := Finset.sum_le_sum fun h hh => by
              have := hWh_A h hh; omega
        _ = E_A + A_set.card * (b_top.length - 1) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    have hmul_t : r * (b_top.length - 1) = (b_top.length - 1) + A_set.card * (b_top.length - 1) := by
      have : r = 1 + A_set.card := by omega
      rw [this, Nat.add_mul, one_mul]
    have hst1 : a_top.length + b_top.length - 1 = a_top.length + (b_top.length - 1) :=
      Nat.add_sub_assoc ht_pos a_top.length
    rw [hIcc_split, Finset.sum_insert h1_not, hW1_eq, hsplit_2D]
    linarith only [hsum_A, hC_tot_SC, hmul_t, hst1]
  have h2SA_SC' : (∑ h ∈ A_set, (Us_c h).card) + 2 * S_C ≤ 2 * k₂ + 2 * S_Us := by
    rw [hk₂_eq]; exact h2SA_SC
  have hbd1'' : 2 * a_top.length + E_A + C.card ≤ 2 * W_red + 1 + 2 * eHR := hbd1'
  have h2goal : 2 * (a_top.length + E_A + S_C + (W + E_err)) ≤
      2 * (r * (W_red - (k₁ + k₂)) + e_const + (2 * k₂ + k₁ + S_Us + eHR)) := by
    linarith only [hbd1'', hEA_ub, hr_id, hWE1, hC_pos, h2SA_SC']
  have hgoal : a_top.length + E_A + S_C + (W + E_err) ≤
      r * (W_red - (k₁ + k₂)) + e_const + (2 * k₂ + k₁ + S_Us + eHR) :=
    Nat.le_of_mul_le_mul_left h2goal (by positivity)
  have heH_use' : 2 * k₂ + k₁ + S_Us + eHR ≤ H.edgeSet.ncard := heH_use
  have hG_lb' : D * Δ + e_const + H.edgeSet.ncard ≤ G.edgeSet.ncard := hG_lb
  have hD_C_t' : r * (b_top.length - 1) + r * (W_red - (k₁ + k₂)) = r * Δ := hD_C_t
  have hD_C_Δ' : r * Δ + C.card * Δ = D * Δ := hD_C_Δ
  linarith only [hLF_sum, hsum_SC, hgoal, heH_use', hD_C_t', hD_C_Δ', hG_lb']

lemma brA_driver_lt_cap_Bne_close {N D W : ℕ} (hD : 5 ≤ D) (hW2 : 2 ≤ W)
    {G : SimpleGraph (Fin N)} (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    {a_top b_top : List ℕ} (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    (ha_v : IsValidSeq a_top) (hb_v : IsValidSeq b_top)
    (ha_le_D : ∀ i : Fin a_top.length, a_top[i] ≤ D)
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint) (hK2 : 2 ≤ Ks.length)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X : Finset (Fin N)}
    (hHdeg : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks) X).degree v ≤ D - 1)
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
    (hBC_disj : Disjoint B C) (hBne : B.Nonempty)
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
    {K_red : Finset (Finset (Fin N))}
    (hdisj_Kred : (K_red : Set (Finset (Fin N))).PairwiseDisjoint id)
    (hodd_Kred : ∀ K ∈ K_red, Odd K.card)
    {W_red t_need : ℕ} (hWred_eq : W_red = ∑ K ∈ K_red, K.card / 2)
    (htneed_le_t : t_need ≤ b_top.length)
    (hKred_card_le : K_red.card ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card - b_top.length)
    (hWt_eq : (b_top.length - 1) + (W_red - (t_need - 1)) =
      (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card)
    (hred_of : ∀ U : Finset (Fin N), U.card ≤ t_need - 1 →
      ∃ R, (∀ x y, R.Adj x y → (∃ K ∈ K_red, x ∈ K ∧ y ∈ K) ∨
        (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) U).Adj x y) ∧
        Nonempty ((starForestL a_top).Copy R))
    {Us_unc Us_c : ℕ → Finset (Fin N)}
    (hUdeg_unc : ∀ v ∈ Finset.Icc 2 D, ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) (Us_unc v)).degree w ≤ v - 1)
    (hUc_top : Us_c D = ∅)
    (hUc_mono : ∀ v ∈ Finset.Icc 2 (D - 1), Us_c (v + 1) ⊆ Us_c v)
    (hUc_deg : ∀ h ∈ Finset.Icc 2 D,
      (Us_c h).card = t_need - 1 ∨
      ∀ v : Fin N, (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) (Us_c h)).degree v ≤ h - 1)
    (hU2_lt : (Us_c 2).card < t_need - 1)
    (hUB_e' : 2 * (Us_c 2).card + (∑ v ∈ Finset.Icc 3 (D - 1), (Us_c v).card) +
      (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) (Us_c 2)).edgeSet.ncard ≤
      (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard)
    (hk1_le : (t_need - 1) - (Us_c 2).card ≤
      (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) (Us_c 2)).edgeSet.ncard) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  set F := shiftFam n m d S 0
  set Δ := (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card
  set e_const := (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  set H₂ := deleteVertsEdges H (Us_c 2)
  set S_Us := ∑ v ∈ Finset.Icc 3 (D - 1), (Us_c v).card
  set k₂ := (Us_c 2).card
  set k₁ := (t_need - 1) - k₂
  have ht_pos : 1 ≤ b_top.length := isValidSeq_length_pos hb_v
  have hcb2_pos : 1 ≤ countGe b_top 2 := List.length_pos_of_mem
    (List.mem_filter.mpr ⟨List.getElem_mem ht_pos, by simp [hb2]⟩)
  have hW_cb2 : W + (countGe b_top 2 - 1) ≤ 2 * W - 1 := by
    have h1 := Nat.add_le_add_right hcaD_pos (countGe b_top 2 - 1)
    have h2 := (Nat.add_sub_assoc hcb2_pos (countGe a_top D)).symm
    exact Nat.le_sub_one_of_lt (by linarith only [h1, h2, hWtop_ge])
  have hUc_sub : ∀ u v, 2 ≤ u → u ≤ v → v ≤ D → Us_c v ⊆ Us_c u := fun u v hu huv hv => by
    have hstep : ∀ k, u + k ≤ D → Us_c (u + k) ⊆ Us_c u := by
      intro k; induction k with
      | zero => intro _; exact Finset.Subset.rfl
      | succ k ih =>
        intro hk
        exact (hUc_mono (u + k) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).trans (ih (by omega))
    have := hstep (v - u) (by omega)
    rwa [show u + (v - u) = v by omega] at this
  let Us_eff : ℕ → Finset (Fin N) := fun v => if v ≤ 2 then Us_unc 2 else Us_c v
  have hUdeg_eff : ∀ v ∈ Finset.Icc 2 D, ∀ w : Fin N,
      (deleteVertsEdges H (Us_eff v)).degree w ≤ v - 1 := fun v hv w => by
    have hvI := Finset.mem_Icc.mp hv
    by_cases hv2 : v = 2
    · subst hv2
      have hUv : Us_eff 2 = Us_unc 2 := by dsimp only [Us_eff]; exact if_pos le_rfl
      exact hUv ▸ hUdeg_unc 2 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) w
    · have hUv : Us_eff v = Us_c v := by dsimp only [Us_eff]; exact if_neg (by omega)
      by_cases hvD : v = D
      · subst v
        have hdegD : (deleteVertsEdges H (Us_c D)).degree w ≤ D - 1 := by
          rw [hUc_top, deleteVertsEdges_empty]; exact hHdeg w
        exact hUv ▸ hdegD
      · have hltM : (Us_c v).card < t_need - 1 :=
          lt_of_le_of_lt (Finset.card_le_card (hUc_sub 2 v le_rfl hvI.1 hvI.2)) hU2_lt
        rcases hUc_deg v hv with hEq | hdegv
        · omega
        · exact hUv ▸ hdegv w
  have hUanti_eff : ∀ u v, 3 ≤ u → u ≤ v → v ≤ D - 1 → Us_eff v ⊆ Us_eff u :=
    fun u v hu huv hv => by
      dsimp only [Us_eff]; rw [if_neg (by omega), if_neg (by omega)]
      exact hUc_sub u v (by omega) huv (by omega)
  have hdeg1 : ∀ v, H₂.degree v ≤ 1 := by
    rcases hUc_deg 2 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) with hEq | hdegv
    · omega
    · exact hdegv
  obtain ⟨U₁, hU₁_eq, hU₁_e, _⟩ :=
    peel_bdry_first_from_H2 H₂ hdeg1 (K_red.biUnion id) (k₁ := k₁) hk1_le
  set H_R := deleteVertsEdges H₂ U₁
  have hHR_deg : ∀ v : Fin N, H_R.degree v ≤ 1 := fun v =>
    le_trans (degree_le_of_le (deleteVertsEdges_le H₂ U₁)) (hdeg1 v)
  have hUc_card : (Us_c 2 ∪ U₁).card ≤ t_need - 1 := by
    have h1 := Finset.card_union_le (Us_c 2) U₁
    rw [hU₁_eq] at h1; dsimp only [k₁, k₂] at h1; omega
  obtain ⟨R, hRsub, ⟨cA⟩⟩ := hred_of (Us_c 2 ∪ U₁) hUc_card
  have hRsub' : ∀ x y, R.Adj x y → (∃ K ∈ K_red, x ∈ K ∧ y ∈ K) ∨ H_R.Adj x y :=
    fun x y hxy => (hRsub x y hxy).imp_right fun hadj => by
      dsimp only [H_R, H₂]; rwa [deleteVertsEdges_union]
  have hVred_card : (K_red.biUnion id).card = 2 * W_red + K_red.card := by
    rw [Finset.card_biUnion hdisj_Kred]; simp only [id_eq]
    have h1 : ∀ K ∈ K_red, K.card = 2 * (K.card / 2) + 1 := fun K hK => by
      rcases hodd_Kred K hK with ⟨q, hq⟩; omega
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
        ← Finset.mul_sum, ← hWred_eq]
  have hbd22 : countGe a_top 2 + a_top.length + excessSum a_top ≤
      2 * W_red + K_red.card + H_R.edgeSet.ncard := by
    have h := (uncond_Vin_vertex_edge_bounds hdisj_Kred hodd_Kred hRsub' ha_v cA).2.2 hHR_deg
    rwa [hVred_card] at h
  have hsum2D : ∑ h ∈ Finset.Icc 2 D, countGe a_top h = excessSum a_top := by
    have hsum_all := sum_countGe_eq_excessSum_add_len ha_v ha_le_D
    have hIcc_split : Finset.Icc 1 D = insert 1 (Finset.Icc 2 D) := by ext x; simp; omega
    rw [hIcc_split, Finset.sum_insert (by simp), ns_countGe_one_eq_length ha_v] at hsum_all
    omega
  have hsum1D : ∑ h ∈ Finset.Icc 1 D, layerW F h ≤
      a_top.length + excessSum a_top + countGe a_top 2 +
      (D - B.card - C.card) * (b_top.length - 1) + B.card * (countGe b_top 2 - 1) +
      ∑ h ∈ C, layerW F h := by
    have h0 := brA_driver_sum_1D_Csat hD ha_v hb_v hW1_eq hB_sub hC_sub hBC_disj
      hWh_A hWh_B (Finset.empty_subset C) (Finset.empty_subset (Finset.Icc 3 (D - 1)))
    rw [Finset.sdiff_empty, hsum2D, if_neg (Finset.nonempty_iff_ne_empty.mp hBne)] at h0
    have hsub2 : countGe a_top 2 - countGe a_top D ≤ countGe a_top 2 := Nat.sub_le _ _
    linarith only [h0, hsub2]
  have hsl_unified : ∃ E_err : ℕ,
      2 * W - 1 + E_err ≤ e_const + ((D - 2 - B.card - C.card) * (Δ - (b_top.length - 1)) +
        (B.card - 1) * (Δ - (countGe b_top 2 - 1))) ∧
      ∑ h ∈ C, layerW F h ≤ C.card * Δ + S_Us + E_err := by
    rcases brA_unified_C_bound_of_not_close_er hD hW2 hdeg hn hm hS hG hmem haD hb2 hnd hdisj hK2 hcomp
        hUdeg_eff hUanti_eff hKm hKmax hK₂_mem hWD_le_Kmax ht_le_WD hK_mem hKs₁_sub hs_gt hW2r_lt
        hWtop_2e hW1_eq hW2_val h2_trap hca2_Δ hcaD_pos hWtop_ge hB_sub hC_sub hBC_disj
        hWh_A hWh_B hCbig_eq hCbig_sub hChit_cond hnot_close_er with
      ⟨E_err, hsl_ec, hC_sum⟩ | ⟨v_st, _, hv_sdiff, E_err, hec, hC_sum⟩
    · refine ⟨E_err, hsl_ec, ?_⟩
      have h1 : ∑ h ∈ C_big, (Us_eff h).card = ∑ h ∈ C_big, (Us_c h).card :=
        Finset.sum_congr rfl fun h hh => by
          have := (Finset.mem_Icc.mp (hCbig_sub hh)).1
          dsimp only [Us_eff]; exact congrArg Finset.card (if_neg (show ¬ h ≤ 2 by omega))
      have h2 : ∑ h ∈ C_big, (Us_c h).card ≤ S_Us := Finset.sum_le_sum_of_subset hCbig_sub
      have hC_sum' : ∑ h ∈ C, layerW F h ≤ C.card * Δ + (∑ h ∈ C_big, (Us_eff h).card) + E_err := hC_sum
      rw [h1] at hC_sum'; linarith only [hC_sum', h2]
    · refine ⟨E_err, le_trans hec (Nat.le_add_right _ _), ?_⟩
      have hv_I3 : v_st ∈ Finset.Icc 3 (D - 1) := (Finset.mem_sdiff.mp hv_sdiff).1
      have hv_notC : v_st ∉ C := (Finset.mem_sdiff.mp hv_sdiff).2
      have hv_nbig : v_st ∉ C_big := fun hb => hv_notC (Finset.mem_filter.mp (hCbig_eq ▸ hb)).1
      have h1 : (∑ h ∈ C_big, (Us_eff h).card) + (Us_eff v_st).card =
          ∑ h ∈ insert v_st C_big, (Us_c h).card := by
        have hsum_eq : ∑ h ∈ C_big, (Us_eff h).card = ∑ h ∈ C_big, (Us_c h).card :=
          Finset.sum_congr rfl fun h hh => by
            have := (Finset.mem_Icc.mp (hCbig_sub hh)).1
            dsimp only [Us_eff]; exact congrArg Finset.card (if_neg (show ¬ h ≤ 2 by omega))
        have hv_eq : (Us_eff v_st).card = (Us_c v_st).card := by
          have := (Finset.mem_Icc.mp hv_I3).1
          dsimp only [Us_eff]; exact congrArg Finset.card (if_neg (show ¬ v_st ≤ 2 by omega))
        rw [Finset.sum_insert hv_nbig, add_comm, hsum_eq, hv_eq]
      have h2 : ∑ h ∈ insert v_st C_big, (Us_c h).card ≤ S_Us :=
        Finset.sum_le_sum_of_subset (Finset.insert_subset_iff.mpr ⟨hv_I3, hCbig_sub⟩)
      have hC_sum' : ∑ h ∈ C, layerW F h ≤
          C.card * Δ + ((∑ h ∈ C_big, (Us_eff h).card) + (Us_eff v_st).card) + E_err := by
        have hc0 : ∑ h ∈ C, layerW F h ≤
            C.card * Δ + (∑ h ∈ C_big, (Us_eff h).card) + (Us_eff v_st).card + E_err := hC_sum
        linarith only [hc0]
      rw [h1] at hC_sum'; linarith only [hC_sum', h2]
  obtain ⟨E_err, hsl_ec, hC_sum⟩ := hsl_unified
  have hBC_card_le : B.card + C.card ≤ D - 2 := by
    have h1 := Finset.card_le_card (Finset.union_subset hB_sub hC_sub)
    rw [Finset.card_union_of_disjoint hBC_disj, Nat.card_Icc] at h1; omega
  have hB_pos : 1 ≤ B.card := Finset.card_pos.mpr hBne
  have hk_sum : k₁ + k₂ = t_need - 1 := by dsimp only [k₁, k₂]; omega
  have h2Wred : 2 * W_red = 2 * (k₁ + k₂) + 2 * (Δ - (b_top.length - 1)) := by
    omega
  have heH_use : 2 * k₂ + k₁ + S_Us + H_R.edgeSet.ncard ≤ H.edgeSet.ncard := by
    have hUB : 2 * k₂ + S_Us + H₂.edgeSet.ncard ≤ H.edgeSet.ncard := hUB_e'
    have hU1 : H_R.edgeSet.ncard + k₁ = H₂.edgeSet.ncard := hU₁_e
    linarith only [hUB, hU1]
  have hk1_Kr_le_Δ : k₁ + K_red.card ≤ Δ := by
    have hk1_t : k₁ ≤ b_top.length - 1 := by omega
    omega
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
    linarith only [hW_cb2, hsl_ec]
  have hLF : targetLFam F = (∑ h ∈ Finset.Icc 1 D, layerW F h) + W := hLF_sum
  have hG_lb : D * Δ + e_const + H.edgeSet.ncard ≤ G.edgeSet.ncard := hG_lb0
  linarith only [hLF, hsum1D, hC_sum, hbd22, h2Wred, heH_use, hk1_Kr_le_Δ,
    hmul_id, hB_id, hB_split, hDC_eq, hW_sl, hG_lb]

end Erdos561
