module

public import Erdos561.Gap3.Leaf3.Gap3Leaf3ChitBrABr2Final

public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

private lemma frac_err_mul2_le' {lw Δ us la cb : ℕ} (hla : 1 ≤ la) (hcb : 1 ≤ cb)
    (hw : lw ≤ la + cb - 1) (hf : la ≤ Δ + us - (cb - 1) / 2) :
    2 * ((lw - Δ) - us) ≤ cb := by omega

private lemma frac_cb_ge2' {lw Δ us la cb : ℕ} (hgt : Δ + us < lw) (hcb : 1 ≤ cb)
    (hw : lw ≤ la + cb - 1) (hf : la ≤ Δ + us - (cb - 1) / 2) :
    2 ≤ cb := by omega

private lemma bal_to_ub0 {S δ un CΔ U eb : ℕ}
    (hbal : S + δ + un = CΔ + U + eb) :
    S ≤ CΔ + U + (eb - (δ + un)) := by omega

private lemma cb2_sub1_add1_le_W {caD cb2 W : ℕ} (hW : 2 ≤ W) (h1 : 1 ≤ caD) (h2 : caD + cb2 - 1 ≤ W) :
    (cb2 - 1) + 1 ≤ W := by omega

private lemma cb2_sub2_add1_le_W {caD cb2 W : ℕ} (hW : 2 ≤ W) (h1 : 1 ≤ caD) (h2 : caD + cb2 - 1 ≤ W) :
    (cb2 - 2) + 1 ≤ W := by omega

private lemma slack_from_gt_er {wm wer x t δ cA slack : ℕ}
    (hδ : wer + x + 1 ≤ δ)
    (ht : t ≤ 2 * wer - 1) (hw_pos : 1 ≤ wer)
    (hcA : 1 ≤ cA)
    (hsl : cA * (wm + wer + x - (t - 1)) ≤ slack) :
    wm + 1 ≤ slack + δ := by
  have h1 : wm + x + 2 ≤ (wm + wer + x - (t - 1)) + wer := by omega
  have h2 : wm + wer + x - (t - 1) ≤ cA * (wm + wer + x - (t - 1)) :=
    Nat.le_mul_of_pos_left _ hcA
  linarith only [hδ, h1, h2, hsl]

lemma brA_unified_C_bound_of_not_close_er {N D W : ℕ} (hD : 5 ≤ D) (hW2 : 2 ≤ W)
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
      ((Ks.erase K_max).map (fun K => (D - bdryDef G D K) / 2)).sum)) :
    let F := shiftFam n m d S 0
    let Δ := (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card
    let e_const := (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum
    let slack := (D - 2 - B.card - C.card) * (Δ - (b_top.length - 1)) +
      (B.card - 1) * (Δ - (countGe b_top 2 - 1))
    (∃ E_err : ℕ, 2 * W - 1 + E_err ≤ e_const + slack ∧
      ∑ h ∈ C, layerW F h ≤ C.card * Δ + (∑ h ∈ C_big, (Us h).card) + E_err) ∨
    (∃ v_st, B = {v_st} ∧ v_st ∈ Finset.Icc 3 (D - 1) \ C ∧
      ∃ E_err : ℕ, 2 * W - 1 + E_err ≤ e_const ∧
        ∑ h ∈ C, layerW F h ≤ C.card * Δ + (∑ h ∈ C_big, (Us h).card) + (Us v_st).card + E_err) := by
  intro F Δ e_const slack
  rcases brA_C_bound_or_deficit hD hdeg hn hm hS hG hmem haD hb2 hnd hdisj hK2 hcomp
      hUdeg hKm hKmax hca2_Δ hW2 hWtop_2e hC_sub hCbig_eq hCbig_sub hChit_cond with
    ⟨E_err, hec, hC_sum⟩ | ⟨hCbr_ne, hforb, _, _, _, hbal⟩
  · exact Or.inl ⟨E_err, by omega, hC_sum⟩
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
    set Ks_er := Ks.erase K_max
    set w_er := (Ks_er.map (fun K => (K.card - 1) / 2)).sum
    set Δ_er := w_er + X.card
    set e_er := (Ks_er.map (fun K => (D - bdryDef G D K) / 2)).sum
    set b_max := bdryDef G D K_max
    have hKm_c := hcomp K_max hKm
    have hKm_odd := oddDegDComp_card_eq hKm_c
    have hKm_card : K_max.card = 2 * (K_max.card / 2) + 1 := by omega
    have hperm_w := ((List.perm_cons_erase hKm).map (fun K => (K.card - 1) / 2)).sum_eq
    rw [List.map_cons, List.sum_cons] at hperm_w
    have hΔ_eq : Δ = K_max.card / 2 + w_er + X.card := by
      have hdiv : (K_max.card - 1) / 2 = K_max.card / 2 := by omega
      rw [hdiv] at hperm_w; dsimp only [Δ, w_er, Ks_er]; linarith only [hperm_w]
    have hsum_e : e_const = (D - b_max) / 2 + e_er := by
      simpa [e_const, e_er, b_max, Ks_er, List.map_cons, List.sum_cons] using
        (((List.perm_cons_erase hKm).map (fun K => (D - bdryDef G D K) / 2)).sum_eq)
    have he_ge : e_er ≤ e_const := by omega
    have hb_ub : b_max + 2 * (e_const - e_er) ≤ D :=
      brA_bmax_add_two_sub_le_D (by have := hKm_c.hb_le; omega) hKm_c.hb_par hsum_e
    have herr_br_bud : 2 * err_br + 5 ≤ 2 * (K_max.card / 2) + b_max := by
      have hCbr_sub_big : C_br_pos ⊆ C_big :=
        Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hCbr_sub : C_br_pos ⊆ Finset.Icc 3 (D - 1) := Finset.Subset.trans hCbr_sub_big hCbig_sub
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
        exact frac_err_mul2_le' ha_pos_m hcb_pos hWh_le hfrac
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
        exact frac_cb_ge2' hh₁_gt hp1.1 hp1.2.1 hfrac
      have h6 : 6 ≤ h₁ * countGe (m.drop (d - x_m)) h₁ :=
        le_trans (by omega : 6 ≤ 3 * 2) (Nat.mul_le_mul hh₁_I.1 hcb1_ge2)
      change h₁ * countGe (m.drop (d - x_m)) h₁ + ∑ h ∈ C_br_pos, countGe (m.drop (d - x_m)) h ≤
        K_max.card + b_max at hbud_m
      linarith only [h6, h2_ub, hbud_m, hKm_card]
    have hleft_of_slack : K_max.card / 2 + 1 ≤ slack + δ_lo + un_big →
        ∃ E_err : ℕ, 2 * W - 1 + E_err ≤ e_const + slack ∧
          ∑ h ∈ C, layerW F h ≤ C.card * Δ + (∑ h ∈ C_big, (Us h).card) + E_err := fun hsl => by
      refine ⟨err_br - (δ_lo + un_big), ?_, bal_to_ub0 hbal⟩
      by_contra hgt; push Not at hgt
      have herr' : 2 * err_br + 3 ≤ 2 * (slack + δ_lo + un_big) + b_max := by
        linarith only [herr_br_bud, hsl]
      exact brA_err_br_contradiction hD hW2 hWtop_2e he_ge hb_ub herr' (by omega)
    have heer : 2 * W - 1 ≤ e_er := brA_ks_er_ebudget_ge_two_W_sub_one hD hW2 hKm hWtop_2e
    have h2_gt_Δ : Δ < layerW F 2 := by dsimp only [F, Δ] at h2_trap ⊢; omega
    have hnot_er : e_er + 1 ≤
        (∑ h ∈ (Finset.Icc 1 D).filter (fun h => layerW F h < Δ),
          (layerW F h - (Δ_er + layerW (shiftFam n m (d + Δ_er)
            (finsetAdd S (achievableSet Ks_er X)) 0) h))) + W :=
      Nat.succ_le_of_lt (Nat.not_le.mp hnot_close_er)
    have hJ_sub := (brA_Jlt_not_close_er_lb hD hn hm hS hmem hnd hcomp hKm hK_mem hKs₁_sub hs_gt
      hW2r_lt hW1_eq h2_gt_Δ hW2 hWtop_2e hnot_close_er).2.1
    change (Finset.Icc 1 D).filter (fun h => layerW F h < Δ) ⊆ Finset.Icc 3 D at hJ_sub
    by_cases hgt_t : Δ_er < b_top.length
    · have hca2_wm : countGe a_top 2 ≤ K_max.card / 2 :=
        brA_gt_er_ca2_le_wmax hn hm hS hmem hnd hcomp hKm hW2_val h2_trap hgt_t
      have hAB_ub := brA_AB_err_sum_le_of_gt_er hD hn hm hS hmem haD hb2 hnd hcomp hKm
        hJ_sub hWh_A hWh_B hgt_t
      have hAB_W : (∑ h ∈ ((Finset.Icc 1 D).filter (fun h => layerW F h < Δ)) \ C,
          (layerW F h - (Δ_er + layerW (shiftFam n m (d + Δ_er)
            (finsetAdd S (achievableSet Ks_er X)) 0) h))) + 1 ≤ W :=
        le_trans (Nat.add_le_add_right hAB_ub 1) (cb2_sub2_add1_le_W hW2 hcaD_pos hWtop_ge)
      have hex_st := (brA_exists_C_small_pos_of_AB_ub heer hCbig_eq hAB_W hnot_er).2.2
      rcases brA_C_bound_of_C_small_pos hD hW2 hdeg hn hm hS hG hmem haD hb2 hnd hdisj hK2 hcomp
          hUdeg hUanti hKm hKmax hca2_Δ hWtop_2e hC_sub hCbig_eq hCbig_sub hChit_cond hex_st with
        ⟨E_err, hec, hC_sum⟩ | ⟨v_st, hv_sdiff, hv_gt_Δ, _⟩
      · exact Or.inl ⟨E_err, by omega, hC_sum⟩
      · left; refine hleft_of_slack ?_
        have hv_I3 : v_st ∈ Finset.Icc 3 D := by
          have h1 := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hv_sdiff).1
          exact Finset.mem_Icc.mpr ⟨h1.1, by omega⟩
        have hv_notC : v_st ∉ C := (Finset.mem_sdiff.mp hv_sdiff).2
        have heer_le_wer : e_er ≤ w_er := (brA_e_er_lb hD hW2 hcomp hKm hWtop_2e).2
        have hv_notB : v_st ∉ B := fun hvB => by
          have hWB := hWh_B v_st hvB
          have hca_v : countGe a_top (v_st - 1) ≤ K_max.card / 2 :=
            le_trans (ns_countGe_antitone a_top (by have := (Finset.mem_Icc.mp hv_I3).1; omega)) hca2_wm
          have hcb2_wer : countGe b_top 2 ≤ w_er := by omega
          have h0x := Nat.zero_le X.card
          have : layerW F v_st ≤ K_max.card / 2 + w_er + X.card := by
            have h1 : countGe a_top (v_st - 1) + countGe b_top 2 - 1 ≤
                countGe a_top (v_st - 1) + countGe b_top 2 := Nat.sub_le _ _
            change layerW F v_st ≤ countGe a_top (v_st - 1) + countGe b_top 2 - 1 at hWB
            linarith only [hWB, h1, hca_v, hcb2_wer, h0x]
          rw [← hΔ_eq] at this; omega
        have hcA_pos : 1 ≤ D - 2 - B.card - C.card := by
          have hsub : insert v_st (B ∪ C) ⊆ Finset.Icc 3 D :=
            Finset.insert_subset_iff.mpr ⟨hv_I3, Finset.union_subset hB_sub hC_sub⟩
          have hv_notBC : v_st ∉ B ∪ C := fun h => (Finset.mem_union.mp h).elim hv_notB hv_notC
          have hc := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem hv_notBC, Finset.card_union_of_disjoint hBC_disj,
              Nat.card_Icc] at hc
          omega
        obtain ⟨h_st, hh_st_sdiff, herr_st_pos⟩ := hex_st
        have hh_st_C : h_st ∈ C := (Finset.mem_sdiff.mp hh_st_sdiff).1
        have hh_st_le_Δ : layerW F h_st ≤ Δ := by
          by_contra hgt
          exact (Finset.mem_sdiff.mp hh_st_sdiff).2 (hCbig_eq ▸ Finset.mem_filter.mpr ⟨hh_st_C, not_le.mp hgt⟩)
        obtain ⟨_, _, _, u_st, _, hu2, _, _, _, _, _, _, _, hWh_ca, _⟩ :=
          brA_C_small_err_er_props hD hn hm hS hmem haD hb2 hnd hcomp hKm hforb
            (hC_sub hh_st_C) (hChit_cond h_st hh_st_C) hh_st_le_Δ herr_st_pos
        have hδ_lb : w_er + X.card + 1 ≤ δ_lo := by
          have hca_u : countGe a_top u_st ≤ K_max.card / 2 :=
            le_trans (ns_countGe_antitone a_top hu2) hca2_wm
          have h1 : w_er + X.card + 1 ≤ Δ - layerW F h_st := by
            change layerW F h_st ≤ countGe a_top u_st - 1 at hWh_ca
            have hpos_ca : 1 ≤ countGe a_top u_st := by
              have hcaD := hcaD_pos
              have hu_le_D : u_st ≤ D := by
                have := (Finset.mem_Icc.mp (hC_sub hh_st_C)).2; omega
              exact le_trans hcaD (ns_countGe_antitone a_top hu_le_D)
            rw [hΔ_eq]; omega
          exact le_trans h1 (Finset.single_le_sum (f := fun h => Δ - layerW F h)
            (fun _ _ => Nat.zero_le _) hh_st_sdiff)
        have hK2_le_wer : K₂.card / 2 ≤ w_er := by
          have hK2_c := hcomp K₂ (List.mem_of_mem_erase hK₂_mem)
          have h1 : K₂.card / 2 = (K₂.card - 1) / 2 := by
            have := oddDegDComp_card_eq hK2_c; omega
          rw [h1]
          exact List.le_sum_of_mem (List.mem_map.mpr ⟨K₂, hK₂_mem, rfl⟩)
        have hwer_pos : 1 ≤ w_er := by
          have := oddDegDComp_two_mul_w_ge_D (hcomp K₂ (List.mem_of_mem_erase hK₂_mem)); omega
        have ht_2wer : b_top.length ≤ 2 * w_er - 1 := by
          have h1 : b_top.length ≤ layerW F D := ht_le_WD
          have h2 : layerW F D ≤ w_er + K₂.card / 2 - 1 := hWD_le_Kmax
          have h3 : w_er + K₂.card / 2 - 1 ≤ 2 * w_er - 1 :=
            Nat.sub_le_sub_right (by linarith only [hK2_le_wer]) 1
          exact le_trans h1 (le_trans h2 h3)
        have hsl_part : (D - 2 - B.card - C.card) * (K_max.card / 2 + w_er + X.card - (b_top.length - 1)) ≤ slack := by
          rw [← hΔ_eq]; dsimp only [slack]; omega
        have h0u := Nat.zero_le un_big
        have hmain := slack_from_gt_er hδ_lb ht_2wer hwer_pos hcA_pos hsl_part
        linarith only [hmain, h0u]
    · push Not at hgt_t
      by_cases hsl_cases : 1 ≤ D - 2 - B.card - C.card ∨ 2 ≤ B.card
      · left; refine hleft_of_slack ?_
        have hcb2_le_t : countGe b_top 2 ≤ b_top.length := List.length_filter_le ..
        have hwm_t : K_max.card / 2 + 1 ≤ Δ - (b_top.length - 1) := by
          have ht_pos : 1 ≤ b_top.length := isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2
          rw [hΔ_eq]; dsimp only [Δ_er] at hgt_t; omega
        have hwm_b : K_max.card / 2 + 1 ≤ Δ - (countGe b_top 2 - 1) := by
          have hcb2_pos : 1 ≤ countGe b_top 2 :=
            Nat.succ_le_of_lt ((getElem_ge_iff_lt_countGe
              (isValidFam_shiftFam hn hm d S 0 _ hmem).2.2.2
              (isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) 2).mp (le_of_eq hb2.symm))
          rw [hΔ_eq]; dsimp only [Δ_er] at hgt_t; omega
        rcases hsl_cases with hcA | hcB
        · have h1 := le_trans hwm_t (Nat.le_mul_of_pos_left _ hcA)
          dsimp only [slack]; omega
        · have h1 := le_trans hwm_b (Nat.le_mul_of_pos_left _ (show 1 ≤ B.card - 1 by omega))
          dsimp only [slack]; omega
      · push Not at hsl_cases
        have hBC_card : (B ∪ C).card = (Finset.Icc 3 D).card := by
          have hsub : B ∪ C ⊆ Finset.Icc 3 D := Finset.union_subset hB_sub hC_sub
          have hle := Finset.card_le_card hsub
          rw [Finset.card_union_of_disjoint hBC_disj, Nat.card_Icc] at hle ⊢
          omega
        have hBC_eq : B ∪ C = Finset.Icc 3 D :=
          Finset.eq_of_subset_of_card_le (Finset.union_subset hB_sub hC_sub) (by omega)
        have hJC_sub_B : ((Finset.Icc 1 D).filter (fun h => layerW F h < Δ)) \ C ⊆ B ∩ Finset.Icc 3 D :=
          fun h hh => by
            rcases Finset.mem_sdiff.mp hh with ⟨hhJ, hhC⟩
            have hhI3 := hJ_sub hhJ
            have hhBC : h ∈ B ∪ C := hBC_eq.symm ▸ hhI3
            exact Finset.mem_inter.mpr ⟨(Finset.mem_union.mp hhBC).resolve_right hhC, hhI3⟩
        have hAB_B := (brA_Jlt_AB_err_ub hD hn hm hS hmem haD hb2 hnd hcomp hKm (X := X) hWh_A hWh_B).2
        set err_er := fun h => layerW F h - (Δ_er + layerW (shiftFam n m (d + Δ_er)
          (finsetAdd S (achievableSet Ks_er X)) 0) h)
        have hsum_AB : (∑ h ∈ ((Finset.Icc 1 D).filter (fun h => layerW F h < Δ)) \ C, err_er h) + 1 ≤ W := by
          have h1 : ∑ h ∈ ((Finset.Icc 1 D).filter (fun h => layerW F h < Δ)) \ C, err_er h ≤
              ∑ h ∈ B ∩ Finset.Icc 3 D, err_er h := Finset.sum_le_sum_of_subset hJC_sub_B
          have h2 : ∑ h ∈ B ∩ Finset.Icc 3 D, err_er h ≤
              ∑ _h ∈ B ∩ Finset.Icc 3 D, (countGe b_top 2 - 1) :=
            Finset.sum_le_sum fun h hh => (hAB_B h hh).1
          rw [Finset.sum_const, smul_eq_mul] at h2
          have hcard_le1 : (B ∩ Finset.Icc 3 D).card ≤ 1 :=
            le_trans (Finset.card_le_card Finset.inter_subset_left) (by omega)
          have hmul_le : (B ∩ Finset.Icc 3 D).card * (countGe b_top 2 - 1) ≤ countGe b_top 2 - 1 := by
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard_le1 with h0 | h1'
            · rw [h0, zero_mul]; exact Nat.zero_le _
            · rw [h1', one_mul]
          have hcb_W := cb2_sub1_add1_le_W hW2 hcaD_pos hWtop_ge
          linarith only [h1, h2, hmul_le, hcb_W]
        have hex_st := (brA_exists_C_small_pos_of_AB_ub heer hCbig_eq hsum_AB hnot_er).2.2
        rcases brA_C_bound_of_C_small_pos hD hW2 hdeg hn hm hS hG hmem haD hb2 hnd hdisj hK2 hcomp
            hUdeg hUanti hKm hKmax hca2_Δ hWtop_2e hC_sub hCbig_eq hCbig_sub hChit_cond hex_st with
          ⟨E_err, hec, hC_sum⟩ | ⟨v_st, hv_sdiff, _, E_err, hec, hC_sum⟩
        · exact Or.inl ⟨E_err, by omega, hC_sum⟩
        · right
          have hv_I3 : v_st ∈ Finset.Icc 3 D := by
            have h1 := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hv_sdiff).1
            exact Finset.mem_Icc.mpr ⟨h1.1, by omega⟩
          have hv_notC : v_st ∉ C := (Finset.mem_sdiff.mp hv_sdiff).2
          have hv_B : v_st ∈ B := (Finset.mem_union.mp (hBC_eq.symm ▸ hv_I3)).resolve_right hv_notC
          have hB_eq : B = {v_st} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hv_B, fun y hy => by
            have hcard1 : B.card ≤ 1 := by omega
            exact Finset.card_le_one.mp hcard1 y hy v_st hv_B⟩
          exact ⟨v_st, hB_eq, hv_sdiff, E_err, hec, hC_sum⟩

end Erdos561
