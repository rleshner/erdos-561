module

public import Erdos561.Gap3.Leaf3.Gap3Leaf3ChitBrABr2Driver2

public section

open SimpleGraph

namespace Erdos561

open scoped Classical

private lemma bal_to_ub {S L δ u e : ℕ} (hbal : S + δ + u = L + e) : S ≤ L + (e - (δ + u)) := by omega
private lemma frac_err_mul2_le_d3 {w Δ u la cb : ℕ} (hla : 1 ≤ la) (hcb : 1 ≤ cb)
    (hw : w ≤ la + cb - 1) (ha : la ≤ Δ + u - (cb - 1) / 2) : 2 * ((w - Δ) - u) ≤ cb := by omega
private lemma frac_cb_ge2_d3 {w la cb u : ℕ} (hgt : u < w) (hcb : 1 ≤ cb)
    (hw : w ≤ la + cb - 1) (ha : la ≤ u - (cb - 1) / 2) : 2 ≤ cb := by omega
private lemma cb2_sub2_add1_le_W_d3 {ca cb W : ℕ} (hW : 2 ≤ W) (hca : 1 ≤ ca)
    (hle : ca + cb - 1 ≤ W) : (cb - 2) + 1 ≤ W := by omega

lemma brA_C_bound_or_wmax_deficit {N D W : ℕ} (hD : 5 ≤ D) (hW2 : 2 ≤ W)
    {G : SimpleGraph (Fin N)} (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    {a_top b_top : List ℕ} (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint) (hK2 : 2 ≤ Ks.length)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X : Finset (Fin N)} {Us : ℕ → Finset (Fin N)}
    (hUdeg : ∀ v ∈ Finset.Icc 2 D, ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) (Us v)).degree w ≤ v - 1)
    (hUanti : ∀ u v, 3 ≤ u → u ≤ v → v ≤ D - 1 → Us v ⊆ Us u)
    {K_max : Finset (Fin N)} (hKm : K_max ∈ Ks)
    (hKmax : ∀ K ∈ Ks, K.card / 2 ≤ K_max.card / 2)
    (hca2_Δ : countGe a_top 2 ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card)
    (hWtop_2e : D * W ≤ 2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    {C C_big : Finset ℕ} (hC_sub : C ⊆ Finset.Icc 3 D)
    (hCbig_eq : C_big = C.filter (fun h =>
      (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card < layerW (shiftFam n m d S 0) h))
    (hCbig_sub : C_big ⊆ Finset.Icc 3 (D - 1))
    (hChit_cond : ∀ h ∈ C,
      max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1) + countGe b_top 2 - 1) <
        layerW (shiftFam n m d S 0) h) :
    let F := shiftFam n m d S 0
    let Δ := (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card
    let e_const := (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum
    ∃ E_err : ℕ, 2 * W - 1 + E_err ≤ e_const + K_max.card / 2 ∧
      ∑ h ∈ C, layerW F h ≤ C.card * Δ + (∑ h ∈ C_big, (Us h).card) + E_err := by
  intro F Δ e_const
  rcases brA_C_bound_or_deficit hD hdeg hn hm hS hG hmem haD hb2 hnd hdisj hK2 hcomp
      hUdeg hKm hKmax hca2_Δ hW2 hWtop_2e hC_sub hCbig_eq hCbig_sub hChit_cond with
    ⟨E_err, hec, hC_sum⟩ | ⟨hCbr_ne, _, _, _, _, hbal⟩
  · exact ⟨E_err, le_trans hec (Nat.le_add_right _ _), hC_sum⟩
  · have herr_sh0 := brA_Csh_err_zero_of_Cbr_pos hD hn hm hS hG hmem haD hb2 hnd hdisj hK2 hcomp
      hUdeg hUanti hKm hKmax hca2_Δ hC_sub hCbig_eq hCbig_sub hChit_cond hCbr_ne
    set C_sh := C_big.filter (fun h => ChitHu1BigAt D G n m d S Ks X Us K_max h)
    set C_br_pos := (C_big.filter (fun h => ¬ ChitHu1BigAt D G n m d S Ks X Us K_max h)).filter
      (fun h => Δ + (Us h).card < layerW F h)
    set δ_lo := ∑ h ∈ C \ C_big, (Δ - layerW F h)
    set un_big := ∑ h ∈ C_big, ((Δ + (Us h).card) - layerW F h)
    set err_br := ∑ h ∈ C_br_pos, ((layerW F h - Δ) - (Us h).card)
    change ∑ h ∈ C_sh, ((layerW F h - Δ) - (Us h).card) = 0 at herr_sh0
    change (∑ h ∈ C, layerW F h) + δ_lo + un_big =
      C.card * Δ + (∑ h ∈ C_big, (Us h).card) +
        (∑ h ∈ C_sh, ((layerW F h - Δ) - (Us h).card)) + err_br at hbal
    rw [herr_sh0, add_zero] at hbal
    set e_er := ((Ks.erase K_max).map (fun K => (D - bdryDef G D K) / 2)).sum
    set b_max := bdryDef G D K_max
    have hKm_c := hcomp K_max hKm
    have hKm_odd := oddDegDComp_card_eq hKm_c
    have hKm_card : K_max.card = 2 * (K_max.card / 2) + 1 := by omega
    have hsum_e : e_const = (D - b_max) / 2 + e_er := by
      simpa [e_const, e_er, b_max, List.map_cons, List.sum_cons] using
        (((List.perm_cons_erase hKm).map (fun K => (D - bdryDef G D K) / 2)).sum_eq)
    have he_ge : e_er ≤ e_const := by omega
    have hb_ub : b_max + 2 * (e_const - e_er) ≤ D :=
      brA_bmax_add_two_sub_le_D (by have := hKm_c.hb_le; omega) hKm_c.hb_par hsum_e
    have herr_br_bud : 2 * err_br + 5 ≤ 2 * (K_max.card / 2) + b_max := by
      have hCbr_sub_big : C_br_pos ⊆ C_big :=
        (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
      have hCbr_sub : C_br_pos ⊆ Finset.Icc 3 (D - 1) := hCbr_sub_big.trans hCbig_sub
      have hIu1_spec : ∀ h ∈ C_br_pos,
          ¬ ChitHu1BigAt D G n m d S Ks X Us K_max h ∧
          ∃ x ∈ S, (n.drop x, m.drop (d - x)) ∈ F ∧
            1 ≤ countGe (m.drop (d - x)) h ∧
            layerW F h ≤ (n.drop x).length + countGe (m.drop (d - x)) h - 1 := fun h hh => by
        have hf := Finset.mem_filter.mp (hCbig_eq ▸ hCbr_sub_big hh)
        obtain ⟨x, hxS, u, v, _, _, _, huv, hpx, _, hcv, hWh_le, hWh_au, _⟩ :=
          chit_layer_sharp_dichotomy (by omega) hn hm hS hG hmem haD hb2 hnd hdisj hK2 hcomp
            hUdeg hKm hKmax (hC_sub hf.1) (hChit_cond h hf.1)
        have hu1 : u = 1 := by
          by_contra hne'; have := ns_countGe_antitone a_top (by omega : 2 ≤ u); omega
        have hv_eq : v = h := by omega
        subst u v
        rw [ns_countGe_one_eq_length ((isValidFam_shiftFam hn hm d S 0 _ hpx).1)] at hWh_le
        exact ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hh).1).2, x, hxS, hpx, hcv, hWh_le⟩
      obtain ⟨x_m, _, hpx_m, hprops_m, hbud_m⟩ :=
        chit_Iu1_vertex_budget_le (by omega) hn hm hS hG hnd hdisj hK2 hcomp hUdeg hKm hKmax
          hCbr_sub hCbr_ne hIu1_spec
      have hF_val := isValidFam_shiftFam hn hm d S 0
      have ha_m : IsValidSeq (n.drop x_m) := (hF_val _ hpx_m).1
      have hb_m : IsValidSeq (m.drop (d - x_m)) := (hF_val _ hpx_m).2
      have ha_pos_m : 1 ≤ (n.drop x_m).length := isValidSeq_length_pos ha_m
      have h2_ub : 2 * err_br ≤ ∑ h ∈ C_br_pos, countGe (m.drop (d - x_m)) h := by
        dsimp only [err_br]; rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun h hh => ?_
        obtain ⟨hcb_pos, hWh_le, hcb_bud⟩ := hprops_m h hh
        have hhI := Finset.mem_Icc.mp (hCbr_sub hh)
        have hcb_le_card : countGe (m.drop (d - x_m)) h ≤ K_max.card := by
          have h4 : 4 * countGe (m.drop (d - x_m)) h ≤ (h + 1) * countGe (m.drop (d - x_m)) h :=
            Nat.mul_le_mul_right _ (by omega)
          change (h + 1) * countGe (m.drop (d - x_m)) h ≤ K_max.card + b_max at hcb_bud
          have := oddDegDComp_two_mul_w_ge_D hKm_c; omega
        have hfrac := brA_fractional_Kmax_split (by omega : 2 ≤ h) hnd hdisj hcomp hKm
          (hUdeg h (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) ha_m hb_m (hG _ hpx_m) hcb_pos hcb_le_card
        change (n.drop x_m).length ≤ Δ + (Us h).card - (countGe (m.drop (d - x_m)) h - 1) / 2 at hfrac
        exact frac_err_mul2_le_d3 ha_pos_m hcb_pos hWh_le hfrac
      set h₁ := C_br_pos.min' hCbr_ne
      have hh₁_mem : h₁ ∈ C_br_pos := Finset.min'_mem C_br_pos hCbr_ne
      have hh₁_I := Finset.mem_Icc.mp (hCbr_sub hh₁_mem)
      have hh₁_gt : Δ + (Us h₁).card < layerW F h₁ := (Finset.mem_filter.mp hh₁_mem).2
      have hcb1_ge2 : 2 ≤ countGe (m.drop (d - x_m)) h₁ := by
        have hp1 := hprops_m h₁ hh₁_mem
        have hfrac := brA_fractional_Kmax_split (by omega : 2 ≤ h₁) hnd hdisj hcomp hKm
          (hUdeg h₁ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) ha_m hb_m (hG _ hpx_m) hp1.1
          (by
            have h4 : 4 * countGe (m.drop (d - x_m)) h₁ ≤ (h₁ + 1) * countGe (m.drop (d - x_m)) h₁ :=
              Nat.mul_le_mul_right _ (by omega)
            have hb1 := hp1.2.2; change (h₁ + 1) * _ ≤ K_max.card + b_max at hb1
            have := oddDegDComp_two_mul_w_ge_D hKm_c; omega)
        change (n.drop x_m).length ≤ Δ + (Us h₁).card - (countGe (m.drop (d - x_m)) h₁ - 1) / 2 at hfrac
        exact frac_cb_ge2_d3 hh₁_gt hp1.1 hp1.2.1 hfrac
      have h6 : 6 ≤ h₁ * countGe (m.drop (d - x_m)) h₁ :=
        le_trans (by omega : 6 ≤ 3 * 2) (Nat.mul_le_mul hh₁_I.1 hcb1_ge2)
      change h₁ * countGe (m.drop (d - x_m)) h₁ + ∑ h ∈ C_br_pos, countGe (m.drop (d - x_m)) h ≤
        K_max.card + b_max at hbud_m
      linarith only [h6, h2_ub, hbud_m, hKm_card]
    refine ⟨err_br - (δ_lo + un_big), ?_, bal_to_ub hbal⟩
    by_contra hgt; push Not at hgt
    have h0 : 0 ≤ δ_lo + un_big := Nat.zero_le _
    have herr' : 2 * err_br + 3 ≤ 2 * (K_max.card / 2 + δ_lo + un_big) + b_max := by
      linarith only [herr_br_bud, h0]
    exact brA_err_br_contradiction hD hW2 hWtop_2e he_ge hb_ub herr' (by omega)

lemma brA_B0_not_close_er_C_cases {N D W : ℕ} (hD : 5 ≤ D) (hW2 : 2 ≤ W)
    {G : SimpleGraph (Fin N)} (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    {a_top b_top : List ℕ} (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint) (hK2 : 2 ≤ Ks.length)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X : Finset (Fin N)} {Us : ℕ → Finset (Fin N)}
    (hUdeg : ∀ v ∈ Finset.Icc 2 D, ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) (Us v)).degree w ≤ v - 1)
    (hUanti : ∀ u v, 3 ≤ u → u ≤ v → v ≤ D - 1 → Us v ⊆ Us u)
    {K_max K₂ K_star : Finset (Fin N)} (hKm : K_max ∈ Ks)
    (hKmax : ∀ K ∈ Ks, K.card / 2 ≤ K_max.card / 2)
    (hK₂_mem : K₂ ∈ Ks.erase K_max)
    (hWD_le_Kmax : layerW (shiftFam n m d S 0) D ≤
      ((Ks.erase K_max).map (fun K' => (K'.card - 1) / 2)).sum + K₂.card / 2 - 1)
    (ht_le_WD : b_top.length ≤ layerW (shiftFam n m d S 0) D)
    (hK_mem : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁_sub : Ks₁ ⊆ Ks.toFinset.erase K_star)
    (hs_gt : (∑ K ∈ Ks₁, K.card / 2) + K_star.card / 2 < a_top.length)
    (hW2r_lt : (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card < b_top.length)
    (hWtop_2e : D * W ≤ 2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    (hW1_eq : layerW (shiftFam n m d S 0) 1 = a_top.length + b_top.length - 1)
    (hW2_val : layerW (shiftFam n m d S 0) 2 = countGe a_top 2 + b_top.length - 1)
    (h2_trap : ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
      layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
        (finsetAdd S (achievableSet Ks X)) 0) 2 <
      layerW (shiftFam n m d S 0) 2)
    (hca2_Δ : countGe a_top 2 ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card)
    (hcaD_pos : 1 ≤ countGe a_top D)
    (hWtop_ge : countGe a_top D + countGe b_top 2 - 1 ≤ W)
    {C C_big : Finset ℕ} (hC_sub : C ⊆ Finset.Icc 3 D)
    (hWh_A0 : ∀ h ∈ Finset.Icc 2 D \ C,
      layerW (shiftFam n m d S 0) h ≤ countGe a_top h + b_top.length - 1)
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
      ((Ks.erase K_max).map (fun K => (D - bdryDef G D K) / 2)).sum)) :
    let F := shiftFam n m d S 0
    let Δ := (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card
    let Δ_er := ((Ks.erase K_max).map (fun K => (K.card - 1) / 2)).sum + X.card
    let e_const := (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum
    (∃ E_err : ℕ, 2 * W - 1 + E_err ≤ e_const ∧
      ∑ h ∈ C, layerW F h ≤ C.card * Δ + (∑ h ∈ C_big, (Us h).card) + E_err) ∨
    (∃ v_st ∈ Finset.Icc 3 (D - 1) \ C, ∃ E_err : ℕ, 2 * W - 1 + E_err ≤ e_const ∧
      ∑ h ∈ C, layerW F h ≤ C.card * Δ + ((∑ h ∈ C_big, (Us h).card) + (Us v_st).card) + E_err) ∨
    (b_top.length ≤ Δ_er ∧ 3 ≤ D - C.card ∧
      ∃ E_err : ℕ, 2 * W - 1 + E_err ≤ e_const + K_max.card / 2 ∧
        ∑ h ∈ C, layerW F h ≤ C.card * Δ + (∑ h ∈ C_big, (Us h).card) + E_err) := by
  intro F Δ Δ_er e_const
  have hWh_A_emp : ∀ h ∈ Finset.Icc 2 D \ (∅ ∪ C), layerW F h ≤ countGe a_top h + b_top.length - 1 := by
    simpa only [Finset.empty_union] using hWh_A0
  have hWh_B_emp : ∀ h ∈ (∅ : Finset ℕ), layerW F h ≤ countGe a_top (h - 1) + countGe b_top 2 - 1 :=
    fun _ hh => absurd hh (Finset.notMem_empty _)
  by_cases hr3 : 3 ≤ D - C.card
  · by_cases hgt_t : Δ_er < b_top.length
    · have heer : 2 * W - 1 ≤ ((Ks.erase K_max).map (fun K => (D - bdryDef G D K) / 2)).sum :=
        brA_ks_er_ebudget_ge_two_W_sub_one hD hW2 hKm hWtop_2e
      have h2_gt_Δ : Δ < layerW F 2 := by dsimp only [F, Δ] at h2_trap ⊢; omega
      have hnot_er := Nat.succ_le_of_lt (Nat.not_le.mp hnot_close_er)
      have hJ_sub := (brA_Jlt_not_close_er_lb hD hn hm hS hmem hnd hcomp hKm hK_mem hKs₁_sub hs_gt
        hW2r_lt hW1_eq h2_gt_Δ hW2 hWtop_2e hnot_close_er).2.1
      have hAB_ub := brA_AB_err_sum_le_of_gt_er hD hn hm hS hmem haD hb2 hnd hcomp hKm
        hJ_sub hWh_A_emp hWh_B_emp hgt_t
      have hAB_W := le_trans (Nat.add_le_add_right hAB_ub 1) (cb2_sub2_add1_le_W_d3 hW2 hcaD_pos hWtop_ge)
      have hex_st := (brA_exists_C_small_pos_of_AB_ub heer hCbig_eq hAB_W hnot_er).2.2
      rcases brA_C_bound_of_C_small_pos hD hW2 hdeg hn hm hS hG hmem haD hb2 hnd hdisj hK2 hcomp
          hUdeg hUanti hKm hKmax hca2_Δ hWtop_2e hC_sub hCbig_eq hCbig_sub hChit_cond hex_st with
        ⟨E_err, hec, hC_sum⟩ | ⟨v_st, hv_sdiff, _, E_err, hec, hC_sum⟩
      · exact Or.inl ⟨E_err, hec, hC_sum⟩
      · have hC_sum' : ∑ h ∈ C, layerW F h ≤
            C.card * Δ + (∑ h ∈ C_big, (Us h).card) + (Us v_st).card + E_err := hC_sum
        exact Or.inr (Or.inl ⟨v_st, hv_sdiff, E_err, hec, by linarith only [hC_sum']⟩)
    · refine Or.inr (Or.inr ⟨not_lt.mp hgt_t, hr3, ?_⟩)
      exact brA_C_bound_or_wmax_deficit hD hW2 hdeg hn hm hS hG hmem haD hb2 hnd hdisj hK2 hcomp
        hUdeg hUanti hKm hKmax hca2_Δ hWtop_2e hC_sub hCbig_eq hCbig_sub hChit_cond
  · rcases brA_unified_C_bound_of_not_close_er hD hW2 hdeg hn hm hS hG hmem haD hb2 hnd hdisj hK2 hcomp
        hUdeg hUanti hKm hKmax hK₂_mem hWD_le_Kmax ht_le_WD hK_mem hKs₁_sub hs_gt hW2r_lt
        hWtop_2e hW1_eq hW2_val h2_trap hca2_Δ hcaD_pos hWtop_ge
        (Finset.empty_subset _) hC_sub (Finset.disjoint_empty_left C)
        hWh_A_emp hWh_B_emp hCbig_eq hCbig_sub hChit_cond hnot_close_er with
      ⟨E_err, hsl_ec, hC_sum⟩ | ⟨v_st, hBeq, _⟩
    · left; refine ⟨E_err, ?_, hC_sum⟩
      have hsl_ec' : 2 * W - 1 + E_err ≤ e_const + ((D - 2 - 0 - C.card) * (Δ - (b_top.length - 1)) +
        (0 - 1) * (Δ - (countGe b_top 2 - 1))) := by simpa only [Finset.card_empty] using hsl_ec
      have hsub0 : D - 2 - 0 - C.card = 0 := by omega
      simpa only [hsub0, Nat.zero_sub, zero_mul, add_zero] using hsl_ec'
    · exact absurd hBeq.symm (Finset.singleton_ne_empty v_st)

private lemma mul_Wred_add_3m_le {m W_red g : ℕ} (hm2 : 2 ≤ m) (h3m : 3 * m ≤ W_red)
    (hmW : (m - 1) * W_red ≤ m * g) :
    2 * W_red + 3 * m ≤ 4 * g + 9 := by
  by_cases hm3 : m ≤ 3
  · rcases (show m = 2 ∨ m = 3 by omega) with rfl | rfl
    · simp only [Nat.reduceSub, one_mul] at hmW; linarith only [hmW]
    · simp only [Nat.reduceSub] at hmW; linarith only [hmW]
  ·
    have h1 : 2 * ((m - 1) * W_red) ≤ 2 * (m * g) := Nat.mul_le_mul_left 2 hmW
    have h2 : (m - 1) * (3 * m) ≤ m * g := le_trans (Nat.mul_le_mul_left (m - 1) h3m) hmW
    have h3 : (m - 1) * (2 * W_red + 3 * m) ≤ 3 * m * g := by
      calc (m - 1) * (2 * W_red + 3 * m)
          = 2 * ((m - 1) * W_red) + (m - 1) * (3 * m) := by ring
        _ ≤ 2 * (m * g) + m * g := Nat.add_le_add h1 h2
        _ = 3 * m * g := by ring
    have h4 : 3 * m * g ≤ (m - 1) * (4 * g) := by
      have : 3 * m ≤ (m - 1) * 4 := by omega
      calc 3 * m * g ≤ ((m - 1) * 4) * g := Nat.mul_le_mul_right g this
        _ = (m - 1) * (4 * g) := by ring
    have h5 : 2 * W_red + 3 * m ≤ 4 * g :=
      Nat.le_of_mul_le_mul_left (le_trans h3 h4) (by omega)
    linarith only [h5]

lemma brA_driver_lt_cap_B0_deficit_close {N D W Δ e_const S_Us E_err W_red t_need : ℕ}
    (hD : 5 ≤ D) (hW2 : 2 ≤ W) {G : SimpleGraph (Fin N)}
    {F : Finset (List ℕ × List ℕ)} {a_top b_top : List ℕ}
    (ha_v : IsValidSeq a_top) (hb_v : IsValidSeq b_top)
    (ha_le_D : ∀ i : Fin a_top.length, a_top[i] ≤ D)
    (hcaD_pos : 1 ≤ countGe a_top D)
    {Ks : List (Finset (Fin N))} (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X U_B : Finset (Fin N)}
    {C : Finset ℕ} (hC_sub : C ⊆ Finset.Icc 3 D) (hr3 : 3 ≤ D - C.card)
    (hWh_A0 : ∀ h ∈ Finset.Icc 2 D \ C, layerW F h ≤ countGe a_top h + b_top.length - 1)
    (hW1_eq : layerW F 1 = a_top.length + b_top.length - 1)
    (hLF_sum : targetLFam F = (∑ h ∈ Finset.Icc 1 D, layerW F h) + W)
    (hG_lb : D * Δ + e_const + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤ G.edgeSet.ncard)
    (ht_lt_Δ : b_top.length < Δ)
    {w_max : ℕ} (hKmax_le : ∀ K ∈ Ks, K.card / 2 ≤ w_max)
    (hw_max_le_g : w_max ≤ Δ - b_top.length)
    (hdef_ec : 2 * W - 1 + E_err ≤ e_const + w_max)
    (hC_tot : ∑ h ∈ C, layerW F h ≤ C.card * Δ + S_Us + E_err)
    {K_red : Finset (Finset (Fin N))} (hKred_sub : K_red ⊆ Ks.toFinset)
    (hKred_ne : K_red.Nonempty)
    (hdisj_Kred : (K_red : Set (Finset (Fin N))).PairwiseDisjoint id)
    (hodd_Kred : ∀ K ∈ K_red, Odd K.card)
    (hWred_eq : W_red = ∑ K ∈ K_red, K.card / 2)
    (hKred_prop : (∀ K ∈ K_red, W_red - K.card / 2 ≤ Δ - b_top.length) ∨
      (K_red.card = 1 ∧ ∃ K₀ ∈ Ks.toFinset, K_red = {K₀} ∧ Δ - b_top.length < K₀.card / 2 ∧
        ∀ K ∈ Ks.toFinset, K.card / 2 ≤ Δ - b_top.length ∨ K₀.card / 2 ≤ K.card / 2))
    (hWt_eq : (b_top.length - 1) + (W_red - (t_need - 1)) = Δ)
    (hred_of : ∀ U : Finset (Fin N), U.card ≤ t_need - 1 →
      ∃ R, (∀ x y, R.Adj x y → (∃ K ∈ K_red, x ∈ K ∧ y ∈ K) ∨
        (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) U).Adj x y) ∧
        Nonempty ((starForestL a_top).Copy R))
    (hU2_lt : U_B.card < t_need - 1)
    (hUB_e : 2 * U_B.card + S_Us +
      (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) U_B).edgeSet.ncard ≤
      (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard)
    (hH₂_deg : ∀ v, (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) U_B).degree v ≤ 1)
    (hk1_le : (t_need - 1) - U_B.card ≤
      (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) U_B).edgeSet.ncard) :
    targetLFam F ≤ G.edgeSet.ncard := by
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  set H₂ := deleteVertsEdges H U_B
  set k₂ := U_B.card
  set k₁ := (t_need - 1) - k₂
  set g := Δ - b_top.length
  set r := D - C.card
  set A_set := Finset.Icc 2 D \ C
  set E_A := ∑ h ∈ A_set, countGe a_top h
  have ht_pos : 1 ≤ b_top.length := isValidSeq_length_pos hb_v
  have hk_sum : k₁ + k₂ = t_need - 1 := by dsimp only [k₁, k₂]; omega
  have hWred_split : W_red = k₁ + k₂ + g + 1 := by
    dsimp only [g]; omega
  have hW_E_le : W + E_err ≤ e_const + g := by
    have h1 : W + 1 ≤ 2 * W - 1 := by omega
    have h2 : w_max ≤ g := hw_max_le_g
    linarith only [h1, h2, hdef_ec]
  have hmin_er : ∀ K ∈ K_red, W_red - K.card / 2 ≤ g := by
    rcases hKred_prop with hmin | ⟨_, K₀, hK₀_tf, _, hK₀_gt, _⟩
    · exact hmin
    · exfalso
      linarith only [hKmax_le K₀ (List.mem_toFinset.mp hK₀_tf), hw_max_le_g, hK₀_gt]
  have hm2 : 2 ≤ K_red.card := by
    by_contra hlt
    obtain ⟨K₀, hK₀_eq⟩ := Finset.card_eq_one.mp (show K_red.card = 1 by have := hKred_ne.card_pos; omega)
    have hK₀_mem : K₀ ∈ K_red := hK₀_eq ▸ Finset.mem_singleton_self K₀
    have hW0 : W_red = K₀.card / 2 := by rw [hWred_eq, hK₀_eq, Finset.sum_singleton]
    linarith only [hW0, hKmax_le K₀ (List.mem_toFinset.mp (hKred_sub hK₀_mem)), hw_max_le_g, hWred_split]
  have hmW : (K_red.card - 1) * W_red ≤ K_red.card * g := by
    have hsum : ∑ _K ∈ K_red, W_red ≤ ∑ K ∈ K_red, (g + K.card / 2) :=
      Finset.sum_le_sum fun K hK => by have := hmin_er K hK; omega
    rw [Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
        ← hWred_eq] at hsum
    have hsplit : K_red.card * W_red = (K_red.card - 1) * W_red + W_red := by
      conv_lhs => rw [show K_red.card = (K_red.card - 1) + 1 by omega, Nat.add_mul, one_mul]
    linarith only [hsum, hsplit]
  have h3m : 3 * K_red.card ≤ W_red := by
    calc 3 * K_red.card = ∑ _K ∈ K_red, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ K ∈ K_red, K.card / 2 := Finset.sum_le_sum fun K hK => by
          have := oddDegDComp_two_mul_w_ge_D (hcomp K (List.mem_toFinset.mp (hKred_sub hK)))
          omega
      _ = W_red := hWred_eq.symm
  have h2W_3m := mul_Wred_add_3m_le hm2 h3m hmW
  obtain ⟨U₁, hU₁_eq, hU₁_e, _⟩ :=
    peel_bdry_first_from_H2 H₂ hH₂_deg (K_red.biUnion id) (k₁ := k₁) hk1_le
  set H_R := deleteVertsEdges H₂ U₁
  have hHR_deg : ∀ v : Fin N, H_R.degree v ≤ 1 := fun v =>
    le_trans (degree_le_of_le (deleteVertsEdges_le H₂ U₁)) (hH₂_deg v)
  have hUc_card : (U_B ∪ U₁).card ≤ t_need - 1 := by
    have h1 := Finset.card_union_le U_B U₁
    rw [hU₁_eq] at h1; dsimp only [k₁, k₂] at h1; omega
  obtain ⟨R, hRsub, ⟨cA⟩⟩ := hred_of (U_B ∪ U₁) hUc_card
  have hRsub' : ∀ x y, R.Adj x y → (∃ K ∈ K_red, x ∈ K ∧ y ∈ K) ∨ H_R.Adj x y :=
    fun x y hxy => (hRsub x y hxy).imp_right fun hadj => by
      dsimp only [H_R, H₂]; rwa [deleteVertsEdges_union]
  have hVred_card : (K_red.biUnion id).card = 2 * W_red + K_red.card := by
    rw [Finset.card_biUnion hdisj_Kred]; simp only [id_eq]
    have h1 : ∀ K ∈ K_red, K.card = 2 * (K.card / 2) + 1 := fun K hK => by
      rcases hodd_Kred K hK with ⟨q, hq⟩; omega
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
        ← Finset.mul_sum, ← hWred_eq]
  have hbounds := uncond_Vin_vertex_edge_bounds hdisj_Kred hodd_Kred hRsub' ha_v cA
  have hbd1 : a_top.length + excessSum a_top ≤ 2 * W_red + H_R.edgeSet.ncard := by
    rw [← hWred_eq] at hbounds; exact hbounds.1
  have hbd21 : 2 * a_top.length + excessSum a_top ≤ 2 * W_red + K_red.card + 2 * H_R.edgeSet.ncard := by
    have h := hbounds.2.1; rwa [hVred_card] at h
  have hbd22 : countGe a_top 2 + a_top.length + excessSum a_top ≤
      2 * W_red + K_red.card + H_R.edgeSet.ncard := by
    have h := hbounds.2.2 hHR_deg; rwa [hVred_card] at h
  have hC_sub2 : C ⊆ Finset.Icc 2 D := fun h hh => by
    have := Finset.mem_Icc.mp (hC_sub hh); exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
  have hsum2D : ∑ h ∈ Finset.Icc 2 D, countGe a_top h = excessSum a_top := by
    have hsum_all := sum_countGe_eq_excessSum_add_len ha_v ha_le_D
    have hIcc_split : Finset.Icc 1 D = insert 1 (Finset.Icc 2 D) := by ext x; simp; omega
    rw [hIcc_split, Finset.sum_insert (by simp), ns_countGe_one_eq_length ha_v] at hsum_all
    omega
  have hex_split : excessSum a_top = E_A + ∑ h ∈ C, countGe a_top h := by
    rw [← hsum2D]; exact (Finset.sum_sdiff hC_sub2).symm
  have hC_le_caC : C.card ≤ ∑ h ∈ C, countGe a_top h := by
    calc C.card = ∑ _h ∈ C, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ ∑ h ∈ C, countGe a_top h := Finset.sum_le_sum fun h hh =>
          le_trans hcaD_pos (ns_countGe_antitone a_top (Finset.mem_Icc.mp (hC_sub hh)).2)
  have hcard_A : A_set.card + C.card = D - 1 := by
    have h1 := Finset.card_sdiff_add_card_eq_card hC_sub2
    rw [Nat.card_Icc] at h1; exact h1
  have hsum_1D : ∑ h ∈ Finset.Icc 1 D, layerW F h ≤
      a_top.length + E_A + r * (b_top.length - 1) + C.card * Δ + S_Us + E_err := by
    have hIcc_split : Finset.Icc 1 D = insert 1 (Finset.Icc 2 D) := by ext x; simp; omega
    have hsplit_2D : ∑ h ∈ Finset.Icc 2 D, layerW F h =
        (∑ h ∈ A_set, layerW F h) + ∑ h ∈ C, layerW F h := (Finset.sum_sdiff hC_sub2).symm
    have hsum_A : ∑ h ∈ A_set, layerW F h ≤ E_A + A_set.card * (b_top.length - 1) := by
      calc ∑ h ∈ A_set, layerW F h
          ≤ ∑ h ∈ A_set, (countGe a_top h + (b_top.length - 1)) := Finset.sum_le_sum fun h hh => by
              have := hWh_A0 h hh; omega
        _ = E_A + A_set.card * (b_top.length - 1) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    have hmul_t : r * (b_top.length - 1) = (b_top.length - 1) + A_set.card * (b_top.length - 1) := by
      have : r = 1 + A_set.card := by dsimp only [r]; omega
      rw [this, Nat.add_mul, one_mul]
    have hst1 : a_top.length + b_top.length - 1 = a_top.length + (b_top.length - 1) :=
      Nat.add_sub_assoc ht_pos a_top.length
    rw [hIcc_split, Finset.sum_insert (by simp), hW1_eq, hsplit_2D]
    linarith only [hsum_A, hC_tot, hmul_t, hst1]
  have heH_use : 2 * k₂ + k₁ + S_Us + H_R.edgeSet.ncard ≤ H.edgeSet.ncard := by
    have hUB : 2 * k₂ + S_Us + H₂.edgeSet.ncard ≤ H.edgeSet.ncard := hUB_e
    have hU1 : H_R.edgeSet.ncard + k₁ = H₂.edgeSet.ncard := hU₁_e
    linarith only [hUB, hU1]
  have hr_t_id : r * (b_top.length - 1) + r * (g + 1) = r * Δ := by
    rw [← Nat.mul_add, show (b_top.length - 1) + (g + 1) = Δ by
      dsimp only [g]; omega]
  have hr_C_Δ : r * Δ + C.card * Δ = D * Δ := by
    rw [← Nat.add_mul, show r + C.card = D by
      have hc := Finset.card_le_card hC_sub; rw [Nat.card_Icc] at hc; dsimp only [r]; omega]
  have hG_lb' : D * Δ + e_const + H.edgeSet.ncard ≤ G.edgeSet.ncard := hG_lb
  by_cases hr4 : 4 ≤ r
  · have h4g : 4 * (g + 1) ≤ r * (g + 1) := Nat.mul_le_mul_right (g + 1) hr4
    have hk1_g : k₁ ≤ g := by linarith only [h2W_3m, hWred_split, hm2]
    have hEA_ex : E_A ≤ excessSum a_top := by linarith only [hex_split, hC_le_caC]
    linarith only [hLF_sum, hsum_1D, hbd1, hEA_ex, hWred_split, hk1_g, hW_E_le,
      heH_use, h4g, hr_t_id, hr_C_Δ, hG_lb']
  · have hr_eq3 : r = 3 := by omega
    have hC_ge2 : 2 ≤ C.card := by
      have hc := Finset.card_le_card hC_sub; rw [Nat.card_Icc] at hc; dsimp only [r] at hr_eq3; omega
    have hA_card2 : A_set.card = 2 := by dsimp only [r] at hr_eq3; omega
    have hEA_2ca2 : E_A ≤ 2 * countGe a_top 2 := by
      calc E_A ≤ ∑ _h ∈ A_set, countGe a_top 2 := Finset.sum_le_sum fun h hh =>
            ns_countGe_antitone a_top (Finset.mem_Icc.mp (Finset.sdiff_subset hh)).1
        _ = 2 * countGe a_top 2 := by rw [Finset.sum_const, smul_eq_mul, hA_card2]
    have h4goal : 4 * (a_top.length + E_A + S_Us + W + E_err) ≤
        4 * (H.edgeSet.ncard + e_const + r * (g + 1)) := by
      rw [hr_eq3]
      linarith only [hbd22, hbd21, hex_split, hC_le_caC, hEA_2ca2, hC_ge2,
        hWred_split, h2W_3m, hW_E_le, heH_use]
    have hgoal : a_top.length + E_A + S_Us + W + E_err ≤
        H.edgeSet.ncard + e_const + r * (g + 1) :=
      Nat.le_of_mul_le_mul_left h4goal (by positivity)
    linarith only [hLF_sum, hsum_1D, hgoal, hr_t_id, hr_C_Δ, hG_lb']

end Erdos561
