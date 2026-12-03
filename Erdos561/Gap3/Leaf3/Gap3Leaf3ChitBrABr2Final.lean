module

public import Erdos561.Gap3.Leaf3.Gap3Leaf3ChitBrABr2End

public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

private lemma sub_ub_un_lb {wm der us la cb un : ℕ} (hla : la ≤ der + us) (hcb : 1 ≤ cb)
    (h : wm + der + us ≤ la + cb - 1 + un) :
    wm ≤ un + (cb - (der + us + 1 - la)) := by omega

private lemma sub_ub_ufree_lb {wm N ub ufree δ : ℕ}
    (hub : ub ≤ ufree) (hw : wm + 1 ≤ δ + N) :
    4 * wm + 4 ≤ 4 * δ + 4 * (N - ub) + 4 * ufree := by omega

private lemma frac_err_mul2_le {lw Δ us la cb : ℕ} (hla : 1 ≤ la) (hcb : 1 ≤ cb)
    (hw : lw ≤ la + cb - 1) (hf : la ≤ Δ + us - (cb - 1) / 2) :
    2 * ((lw - Δ) - us) ≤ cb := by omega

private lemma frac_cb_ge2 {lw Δ us la cb : ℕ} (hgt : Δ + us < lw) (hcb : 1 ≤ cb)
    (hw : lw ≤ la + cb - 1) (hf : la ≤ Δ + us - (cb - 1) / 2) :
    2 ≤ cb := by omega

private lemma ha_gt_of_h1 {lw wm der us la cb : ℕ}
    (hgt : wm + der + us < lw) (hw : lw ≤ la + cb - 1) (hcb : cb ≤ wm - 1) :
    der + us + 1 ≤ la := by omega

private lemma bal_to_ub {S δ un CΔ U ufree eb : ℕ}
    (hbal : S + δ + un = CΔ + U + eb) :
    S ≤ CΔ + U + ufree + (eb - (δ + un + ufree)) := by omega

lemma brA_bmax_add_two_sub_le_D {D b_max ec eer : ℕ}
    (hle : b_max ≤ D) (hpar : (D - b_max) % 2 = 0) (he : ec = (D - b_max) / 2 + eer) :
    b_max + 2 * (ec - eer) ≤ D := by omega

lemma brA_err_br_contradiction {D W e_const e_er b_max δ_tot err_br : ℕ}
    (hD : 5 ≤ D) (hW : 2 ≤ W)
    (hDW : D * W ≤ 2 * e_const)
    (he_ge : e_er ≤ e_const)
    (hb_ub : b_max + 2 * (e_const - e_er) ≤ D)
    (herr : 2 * err_br + 3 ≤ 2 * δ_tot + b_max)
    (hle_false : e_const + δ_tot < 2 * W - 1 + err_br) : False := by
  have h5 : 5 * (W - 1) ≤ D * (W - 1) := Nat.mul_le_mul_right (W - 1) hD
  have hDW_split : D * (W - 1) + D = D * W := by zify [show 1 ≤ W by omega]; ring
  have h1 : 4 * W + D ≤ D * W + 5 := by omega
  have h2 : b_max + 2 * e_const ≤ D + 2 * e_er := by omega
  have h3 : 2 * e_const + 2 * δ_tot + 4 ≤ 4 * W + 2 * err_br := by omega
  linarith only [hDW, he_ge, herr, h1, h2, h3]

lemma brA_C_bound_of_C_small_pos {N D W : ℕ} (hD : 5 ≤ D) (hW2 : 2 ≤ W)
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
    {K_max : Finset (Fin N)} (hKm : K_max ∈ Ks) (hKmax : ∀ K ∈ Ks, K.card / 2 ≤ K_max.card / 2)
    (hca2_Δ : countGe a_top 2 ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card)
    (hWtop_2e : D * W ≤ 2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    {C C_big : Finset ℕ} (hC_sub : C ⊆ Finset.Icc 3 D)
    (hCbig_eq : C_big = C.filter (fun h =>
      (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card < layerW (shiftFam n m d S 0) h))
    (hCbig_sub : C_big ⊆ Finset.Icc 3 (D - 1))
    (hChit_cond : ∀ h ∈ C,
      max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1) + countGe b_top 2 - 1) <
        layerW (shiftFam n m d S 0) h)
    (hex_st : ∃ h_st ∈ C \ C_big, 0 < layerW (shiftFam n m d S 0) h_st -
      ((((Ks.erase K_max).map (fun K => (K.card - 1) / 2)).sum + X.card) +
        layerW (shiftFam n m
          (d + (((Ks.erase K_max).map (fun K => (K.card - 1) / 2)).sum + X.card))
          (finsetAdd S (achievableSet (Ks.erase K_max) X)) 0) h_st)) :
    let F := shiftFam n m d S 0
    let Δ := (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card
    let e_const := (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum
    (∃ E_err : ℕ, 2 * W - 1 + E_err ≤ e_const ∧
      ∑ h ∈ C, layerW F h ≤ C.card * Δ + (∑ h ∈ C_big, (Us h).card) + E_err) ∨
    (∃ v_st ∈ Finset.Icc 3 (D - 1) \ C, Δ < layerW F v_st ∧
      ∃ E_err : ℕ, 2 * W - 1 + E_err ≤ e_const ∧
        ∑ h ∈ C, layerW F h ≤ C.card * Δ + (∑ h ∈ C_big, (Us h).card) + (Us v_st).card + E_err) := by
  intro F Δ e_const
  rcases brA_C_bound_or_deficit hD hdeg hn hm hS hG hmem haD hb2 hnd hdisj hK2 hcomp
      hUdeg hKm hKmax hca2_Δ hW2 hWtop_2e hC_sub hCbig_eq hCbig_sub hChit_cond with
    hdone | ⟨hCbr_ne, hforb, _, hle_false, _, hbal⟩
  · exact Or.inl hdone
  · have herr_sh0 := brA_Csh_err_zero_of_Cbr_pos hD hn hm hS hG hmem haD hb2 hnd hdisj hK2 hcomp
      hUdeg hUanti hKm hKmax hca2_Δ hC_sub hCbig_eq hCbig_sub hChit_cond hCbr_ne
    set C_sh := C_big.filter (fun h => ChitHu1BigAt D G n m d S Ks X Us K_max h)
    set C_br_pos := (C_big.filter (fun h => ¬ ChitHu1BigAt D G n m d S Ks X Us K_max h)).filter
      (fun h => Δ + (Us h).card < layerW F h)
    set δ_lo := ∑ h ∈ C \ C_big, (Δ - layerW F h)
    set un_big := ∑ h ∈ C_big, ((Δ + (Us h).card) - layerW F h)
    set err_br := ∑ h ∈ C_br_pos, ((layerW F h - Δ) - (Us h).card)
    change ∑ h ∈ C_sh, ((layerW F h - Δ) - (Us h).card) = 0 at herr_sh0
    change e_const + δ_lo + un_big <
      2 * W - 1 + (∑ h ∈ C_sh, ((layerW F h - Δ) - (Us h).card)) + err_br at hle_false
    change (∑ h ∈ C, layerW F h) + δ_lo + un_big =
      C.card * Δ + (∑ h ∈ C_big, (Us h).card) +
        (∑ h ∈ C_sh, ((layerW F h - Δ) - (Us h).card)) + err_br at hbal
    rw [herr_sh0, add_zero] at hle_false hbal
    obtain ⟨h_st, hh_st_sdiff, herr_st_pos⟩ := hex_st
    have hh_st_C : h_st ∈ C := (Finset.mem_sdiff.mp hh_st_sdiff).1
    have hh_st_nbig : h_st ∉ C_big := (Finset.mem_sdiff.mp hh_st_sdiff).2
    have hh_st_le_Δ : layerW F h_st ≤ Δ := by
      by_contra hgt; exact hh_st_nbig (hCbig_eq ▸ Finset.mem_filter.mpr ⟨hh_st_C, not_le.mp hgt⟩)
    obtain ⟨_, x_st, hx_st_S, u_st, v_st, _, hv3, huv_eq, hpx_st, _, hcu_le_er, hcv2,
        hWh_st_le, _, hst_id⟩ :=
      brA_C_small_err_er_props hD hn hm hS hmem haD hb2 hnd hcomp hKm hforb
        (hC_sub hh_st_C) (hChit_cond h_st hh_st_C) hh_st_le_Δ herr_st_pos
    set Ks_er := Ks.erase K_max
    set Δ_er := (Ks_er.map (fun K => (K.card - 1) / 2)).sum + X.card
    set e_er := (Ks_er.map (fun K => (D - bdryDef G D K) / 2)).sum
    set b_max := bdryDef G D K_max
    have hδ_st_le : Δ - layerW F h_st ≤ δ_lo :=
      Finset.single_le_sum (f := fun h => Δ - layerW F h) (fun _ _ => Nat.zero_le _) hh_st_sdiff
    have hv_I : v_st ∈ Finset.Icc 3 (D - 1) := by
      have := (Finset.mem_Icc.mp (hC_sub hh_st_C)).2; exact Finset.mem_Icc.mpr ⟨hv3, by omega⟩
    have hu1_wit : ∀ h ∈ C_big, ∃ x ∈ S, (n.drop x, m.drop (d - x)) ∈ F ∧
        1 ≤ countGe (m.drop (d - x)) h ∧
        layerW F h ≤ (n.drop x).length + countGe (m.drop (d - x)) h - 1 := fun h hh => by
      have hf := Finset.mem_filter.mp (hCbig_eq ▸ hh)
      obtain ⟨x, hxS, u, v, _, _, _, huv, hpx, _, hcv, hWh_le, hWh_au, _⟩ :=
        chit_layer_sharp_dichotomy (by omega) hn hm hS hG hmem haD hb2 hnd hdisj hK2 hcomp
          hUdeg hKm hKmax (hC_sub hf.1) (hChit_cond h hf.1)
      have hu1 : u = 1 := by
        by_contra hne'; have := ns_countGe_antitone a_top (by omega : 2 ≤ u); omega
      have hv_eq : v = h := by omega
      subst u v
      rw [ns_countGe_one_eq_length ((isValidFam_shiftFam hn hm d S 0 _ hpx).1)] at hWh_le
      exact ⟨x, hxS, hpx, hcv, hWh_le⟩
    have hCbr_sub_big : C_br_pos ⊆ C_big :=
      Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hCbr_sub : C_br_pos ⊆ Finset.Icc 3 (D - 1) := Finset.Subset.trans hCbr_sub_big hCbig_sub
    have hIu1_spec : ∀ h ∈ C_br_pos,
        ¬ ChitHu1BigAt D G n m d S Ks X Us K_max h ∧
        ∃ x ∈ S, (n.drop x, m.drop (d - x)) ∈ F ∧
          1 ≤ countGe (m.drop (d - x)) h ∧
          layerW F h ≤ (n.drop x).length + countGe (m.drop (d - x)) h - 1 := fun h hh =>
      ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hh).1).2, hu1_wit h (hCbr_sub_big hh)⟩
    have hex_extra : ∃ x_ex ∈ S, x_st ≤ x_ex ∧ (n.drop x_ex, m.drop (d - x_ex)) ∈ F ∧
        (v_st ∈ C_big → layerW F v_st ≤ (n.drop x_ex).length + countGe (m.drop (d - x_ex)) v_st - 1) := by
      by_cases hv_big : v_st ∈ C_big
      · obtain ⟨x_v, hx_v_S, hpx_v, _, hWv_le⟩ := hu1_wit v_st hv_big
        by_cases hle : x_v ≤ x_st
        · refine ⟨x_st, hx_st_S, le_rfl, hpx_st, fun _ => ?_⟩
          have hb_st : IsValidSeq (m.drop (d - x_st)) := (isValidFam_shiftFam hn hm d S 0 _ hpx_st).2
          have ha_st : IsValidSeq (n.drop x_st) := (isValidFam_shiftFam hn hm d S 0 _ hpx_st).1
          have hx1 := hS x_v hx_v_S; have hx2 := hS x_st hx_st_S
          have hdrop : (m.drop (d - x_st)).drop (x_st - x_v) = m.drop (d - x_v) := by
            rw [List.drop_drop, show (d - x_st) + (x_st - x_v) = d - x_v by omega]
          have hcb_eq : countGe (m.drop (d - x_v)) v_st =
              countGe (m.drop (d - x_st)) v_st - (x_st - x_v) := by
            rw [← hdrop]; exact ns_countGe_drop_antitone hb_st.2.2 (x_st - x_v) v_st
          have ha1 : (n.drop x_v).length = n.length - x_v := List.length_drop
          have ha2 : (n.drop x_st).length = n.length - x_st := List.length_drop
          have hap : 1 ≤ (n.drop x_st).length := isValidSeq_length_pos ha_st
          omega
        · exact ⟨x_v, hx_v_S, by omega, hpx_v, fun _ => hWv_le⟩
      · exact ⟨x_st, hx_st_S, le_rfl, hpx_st, fun h => absurd h hv_big⟩
    obtain ⟨x_ex, hx_ex_S, hst_le_ex, hpx_ex, hv_at_ex⟩ := hex_extra
    obtain ⟨x_all, hx_all_S, hex_le_all, hpx_all, hprops, hbud_all⟩ :=
      chit_Iu1_with_extra_x_budget_le (by omega) hn hm hS hG hnd hdisj hK2 hcomp hUdeg hKm hKmax
        hCbr_sub hCbr_ne hIu1_spec hx_ex_S hpx_ex
    have hst_le_all : x_st ≤ x_all := le_trans hst_le_ex hex_le_all
    have hF_val := isValidFam_shiftFam hn hm d S 0
    have ha_all : IsValidSeq (n.drop x_all) := (hF_val _ hpx_all).1
    have hb_all : IsValidSeq (m.drop (d - x_all)) := (hF_val _ hpx_all).2
    have ha_pos_all : 1 ≤ (n.drop x_all).length := isValidSeq_length_pos ha_all
    have hKm_c := hcomp K_max hKm
    have hKm_odd := oddDegDComp_card_eq hKm_c
    have hKm_card : K_max.card = 2 * (K_max.card / 2) + 1 := by omega
    have herr_2_ub : 2 * err_br ≤ ∑ h ∈ C_br_pos, countGe (m.drop (d - x_all)) h := by
      dsimp only [err_br]
      have hpt : ∀ h ∈ C_br_pos, 2 * ((layerW F h - Δ) - (Us h).card) ≤
          countGe (m.drop (d - x_all)) h := fun h hh => by
        have hhI := Finset.mem_Icc.mp (hCbr_sub hh)
        obtain ⟨hcb_pos, hWh_le, hcb_bud⟩ := hprops h hh
        have hcb_le_card : countGe (m.drop (d - x_all)) h ≤ K_max.card := by
          have h4 : 4 * countGe (m.drop (d - x_all)) h ≤ (h + 1) * countGe (m.drop (d - x_all)) h :=
            Nat.mul_le_mul_right _ (by omega)
          change (h + 1) * countGe (m.drop (d - x_all)) h ≤ K_max.card + b_max at hcb_bud
          have := hKm_c.hb_le; have := oddDegDComp_two_mul_w_ge_D hKm_c; omega
        have hfrac := brA_fractional_Kmax_split (by omega : 2 ≤ h) hnd hdisj hcomp hKm
          (hUdeg h (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) ha_all hb_all (hG _ hpx_all) hcb_pos hcb_le_card
        change (n.drop x_all).length ≤ Δ + (Us h).card - (countGe (m.drop (d - x_all)) h - 1) / 2 at hfrac
        exact frac_err_mul2_le ha_pos_all hcb_pos hWh_le hfrac
      rw [Finset.mul_sum]; exact Finset.sum_le_sum hpt
    set N_st := countGe (m.drop (d - x_all)) v_st
    have hNst_ge_st : countGe (m.drop (d - x_st)) v_st ≤ N_st := by
      have hx1 := hS x_st hx_st_S; have hx2 := hS x_all hx_all_S
      have hdrop : (m.drop (d - x_all)).drop (x_all - x_st) = m.drop (d - x_st) := by
        rw [List.drop_drop, show (d - x_all) + (x_all - x_st) = d - x_st by omega]
      dsimp only [N_st]; rw [← hdrop]
      rw [ns_countGe_drop_antitone hb_all.2.2 (x_all - x_st) v_st]; omega
    have hNst_ge2 : 2 ≤ N_st := le_trans hcv2 hNst_ge_st
    have hw_le_δN : K_max.card / 2 + 1 ≤ δ_lo + N_st := by
      have h1 : layerW F h_st - Δ_er ≤ N_st - 1 := by
        change layerW F h_st ≤ countGe (n.drop x_st) u_st + countGe (m.drop (d - x_st)) v_st - 1 at hWh_st_le
        change countGe (n.drop x_st) u_st ≤ Δ_er at hcu_le_er
        omega
      change (layerW F h_st - Δ_er) + (Δ - layerW F h_st) = K_max.card / 2 at hst_id
      omega
    set h₁ := C_br_pos.min' hCbr_ne
    have hh₁_mem : h₁ ∈ C_br_pos := Finset.min'_mem C_br_pos hCbr_ne
    have hh₁_I := Finset.mem_Icc.mp (hCbr_sub hh₁_mem)
    have hh₁_gt : Δ + (Us h₁).card < layerW F h₁ := (Finset.mem_filter.mp hh₁_mem).2
    have hsum_e : e_const = (D - b_max) / 2 + e_er := by
      simpa [e_const, e_er, b_max, Ks_er, List.map_cons, List.sum_cons] using
        (((List.perm_cons_erase hKm).map (fun K => (D - bdryDef G D K) / 2)).sum_eq)
    have he_ge : e_er ≤ e_const := by omega
    have hb_ub : b_max + 2 * (e_const - e_er) ≤ D :=
      brA_bmax_add_two_sub_le_D (by have := hKm_c.hb_le; omega) hKm_c.hb_par hsum_e
    have hclose_of : 2 * err_br + 3 ≤ 2 * (δ_lo + un_big) + b_max → False := fun herr =>
      brA_err_br_contradiction hD hW2 hWtop_2e he_ge hb_ub herr (by omega)
    by_cases hge : h₁ ≤ v_st
    · exfalso; refine hclose_of ?_
      have hN_le_h1 : N_st ≤ countGe (m.drop (d - x_all)) h₁ := ns_countGe_antitone _ hge
      have h3N : 3 * N_st ≤ h₁ * countGe (m.drop (d - x_all)) h₁ :=
        le_trans (Nat.mul_le_mul_right _ hh₁_I.1) (Nat.mul_le_mul_left h₁ hN_le_h1)
      have h0u := Nat.zero_le un_big
      change h₁ * countGe (m.drop (d - x_all)) h₁ + ∑ h ∈ C_br_pos, countGe (m.drop (d - x_all)) h ≤
        K_max.card + b_max at hbud_all
      linarith only [h3N, herr_2_ub, hbud_all, hKm_card, hw_le_δN, hNst_ge2, h0u]
    · push Not at hge
      have hh1_ge4 : 4 ≤ h₁ := by omega
      have hcb1_ge2 : 2 ≤ countGe (m.drop (d - x_all)) h₁ := by
        have hp1 := hprops h₁ hh₁_mem
        have hfrac := brA_fractional_Kmax_split (by omega : 2 ≤ h₁) hnd hdisj hcomp hKm
          (hUdeg h₁ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) ha_all hb_all (hG _ hpx_all) hp1.1
          (by
            have h4 : 4 * countGe (m.drop (d - x_all)) h₁ ≤ (h₁ + 1) * countGe (m.drop (d - x_all)) h₁ :=
              Nat.mul_le_mul_right _ (by omega)
            have hb1 := hp1.2.2; change (h₁ + 1) * _ ≤ K_max.card + b_max at hb1
            have := oddDegDComp_two_mul_w_ge_D hKm_c; omega)
        change (n.drop x_all).length ≤ Δ + (Us h₁).card - (countGe (m.drop (d - x_all)) h₁ - 1) / 2 at hfrac
        exact frac_cb_ge2 hh₁_gt hp1.1 hp1.2.1 hfrac
      have h8_bud : 8 + 2 * err_br ≤ 2 * (K_max.card / 2) + 1 + b_max := by
        have h8 : 8 ≤ h₁ * countGe (m.drop (d - x_all)) h₁ :=
          le_trans (by omega : 8 ≤ 4 * 2) (Nat.mul_le_mul hh1_ge4 hcb1_ge2)
        change h₁ * countGe (m.drop (d - x_all)) h₁ + ∑ h ∈ C_br_pos, countGe (m.drop (d - x_all)) h ≤
          K_max.card + b_max at hbud_all
        linarith only [h8, herr_2_ub, hbud_all, hKm_card]
      have hp1 := hprops h₁ hh₁_mem
      have h5cb1 : 5 * countGe (m.drop (d - x_all)) h₁ ≤ K_max.card + bdryDef G D K_max :=
        le_trans (Nat.mul_le_mul_right _ (by omega : 5 ≤ h₁ + 1)) hp1.2.2
      have hcb1_lt : countGe (m.drop (d - x_all)) h₁ ≤ K_max.card / 2 - 1 := by
        have := oddDegDComp_two_mul_w_ge_D hKm_c; omega
      have hperm := ((List.perm_cons_erase hKm).map (fun K => (K.card - 1) / 2)).sum_eq
      rw [List.map_cons, List.sum_cons] at hperm
      have hΔ_eq : Δ = K_max.card / 2 + Δ_er := by
        have hdiv : (K_max.card - 1) / 2 = K_max.card / 2 := by omega
        rw [hdiv] at hperm; dsimp only [Δ, Δ_er, Ks_er]; linarith only [hperm]
      have ha_gt : Δ_er + (Us h₁).card + 1 ≤ (n.drop x_all).length :=
        ha_gt_of_h1 (by rw [← hΔ_eq]; exact hh₁_gt) hp1.2.1 hcb1_lt
      have hUs_sub : Us h₁ ⊆ Us v_st := hUanti v_st h₁ hv3 (by omega) hh₁_I.2
      have hsplit_bud := chit_vD_lt_h1_split_Us_budget hnd hcomp hKm hUdeg hCbr_sub hCbr_ne
        hv3 hge hUs_sub ha_all (hG _ hpx_all) ha_gt
      set ub := Δ_er + (Us v_st).card + 1 - (n.drop x_all).length
      change (v_st + 1) * (N_st - ub) + ∑ h ∈ C_br_pos, countGe (m.drop (d - x_all)) h ≤
        K_max.card + b_max at hsplit_bud
      have h4_split : 4 * (N_st - ub) + 2 * err_br ≤ 2 * (K_max.card / 2) + 1 + b_max := by
        have h4 : 4 * (N_st - ub) ≤ (v_st + 1) * (N_st - ub) :=
          Nat.mul_le_mul_right _ (by omega)
        linarith only [h4, hsplit_bud, herr_2_ub, hKm_card]
      by_cases hv_big : v_st ∈ C_big
      · exfalso; refine hclose_of ?_
        by_cases hub0 : Δ_er + (Us v_st).card + 1 ≤ (n.drop x_all).length
        · have hub_eq0 : ub = 0 := by dsimp only [ub]; omega
          rw [hub_eq0, Nat.sub_zero] at h4_split
          have h0u := Nat.zero_le un_big
          linarith only [h4_split, hw_le_δN, hNst_ge2, h0u]
        · have hla_le : (n.drop x_all).length ≤ Δ_er + (Us v_st).card := by omega
          have hWv_all : layerW F v_st ≤ (n.drop x_all).length + N_st - 1 := by
            have hWv_ex := hv_at_ex hv_big
            have hx1 := hS x_ex hx_ex_S; have hx2 := hS x_all hx_all_S
            have hb_ex : IsValidSeq (m.drop (d - x_ex)) := (hF_val _ hpx_ex).2
            have hdrop : (m.drop (d - x_all)).drop (x_all - x_ex) = m.drop (d - x_ex) := by
              rw [List.drop_drop, show (d - x_all) + (x_all - x_ex) = d - x_ex by omega]
            have hcb_pos_ex : 1 ≤ countGe (m.drop (d - x_ex)) v_st := by
              have hdrop2 : (m.drop (d - x_ex)).drop (x_ex - x_st) = m.drop (d - x_st) := by
                rw [List.drop_drop, show (d - x_ex) + (x_ex - x_st) = d - x_st by omega]
              rw [← hdrop2] at hcv2
              rw [ns_countGe_drop_antitone hb_ex.2.2 (x_ex - x_st) v_st] at hcv2; omega
            have hcb_eq : countGe (m.drop (d - x_ex)) v_st = N_st - (x_all - x_ex) := by
              dsimp only [N_st]; rw [← hdrop]; exact ns_countGe_drop_antitone hb_all.2.2 (x_all - x_ex) v_st
            have ha1 : (n.drop x_ex).length = n.length - x_ex := List.length_drop
            have ha2 : (n.drop x_all).length = n.length - x_all := List.length_drop
            omega
          set un_v := (Δ + (Us v_st).card) - layerW F v_st
          have hun_le : un_v ≤ un_big :=
            Finset.single_le_sum (f := fun h => (Δ + (Us h).card) - layerW F h)
              (fun _ _ => Nat.zero_le _) hv_big
          have hv_le_ΔU : layerW F v_st ≤ Δ + (Us v_st).card := by
            by_contra hgt; push Not at hgt
            by_cases hsh : ChitHu1BigAt D G n m d S Ks X Us K_max v_st
            · have hv_sh : v_st ∈ C_sh := Finset.mem_filter.mpr ⟨hv_big, hsh⟩
              have hle0 := Finset.single_le_sum (f := fun h => (layerW F h - Δ) - (Us h).card)
                (fun _ _ => Nat.zero_le _) hv_sh
              omega
            · have hv_br : v_st ∈ C_br_pos :=
                Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hv_big, hsh⟩, hgt⟩
              have := Finset.min'_le C_br_pos v_st hv_br
              omega
          have hun_id : K_max.card / 2 + Δ_er + (Us v_st).card ≤
              (n.drop x_all).length + N_st - 1 + un_v := by
            have : layerW F v_st + un_v = Δ + (Us v_st).card := by dsimp only [un_v]; omega
            linarith only [hWv_all, this, hΔ_eq]
          have hsub_lb : K_max.card / 2 ≤ un_v + (N_st - ub) :=
            sub_ub_un_lb hla_le (by omega : 1 ≤ N_st) hun_id
          have h0d := Nat.zero_le δ_lo
          linarith only [h8_bud, hsub_lb, h4_split, hun_le, h0d]
      · by_cases hv_le_Δ : layerW F v_st ≤ Δ
        · exfalso; refine hclose_of ?_
          have hall_le_Wv : (n.drop x_all).length + N_st - 1 ≤ layerW F v_st := by
            have h1 : 1 ≤ countGe (n.drop x_all) 1 := by
              rw [ns_countGe_one_eq_length ha_all]; exact ha_pos_all
            have hsing := layerW_singleton_ge_of_countGe ha_all hb_all (u := 1) (v := v_st)
              h1 (by dsimp only [N_st] at hNst_ge2; omega)
            rw [show 1 + v_st - 1 = v_st by omega, ns_countGe_one_eq_length ha_all] at hsing
            rw [layerW_eq_sup_singleton hF_val v_st (by omega)]
            exact le_trans hsing (Finset.le_sup
              (f := fun q : List ℕ × List ℕ => layerW ({q} : Finset (List ℕ × List ℕ)) v_st) hpx_all)
          have hN_lt_cb1 : N_st + 1 ≤ countGe (m.drop (d - x_all)) h₁ := by
            have h12 := hp1.2.1
            have : (n.drop x_all).length + N_st - 1 + 1 < (n.drop x_all).length + countGe (m.drop (d - x_all)) h₁ - 1 + 1 := by
              linarith only [hall_le_Wv, hv_le_Δ, hh₁_gt, h12]
            omega
          have h4N : 4 * N_st + 4 ≤ h₁ * countGe (m.drop (d - x_all)) h₁ :=
            le_trans (by omega : 4 * N_st + 4 ≤ 4 * (N_st + 1))
              (le_trans (Nat.mul_le_mul_left 4 hN_lt_cb1) (Nat.mul_le_mul_right _ hh1_ge4))
          have h0u := Nat.zero_le un_big
          change h₁ * countGe (m.drop (d - x_all)) h₁ + ∑ h ∈ C_br_pos, countGe (m.drop (d - x_all)) h ≤
            K_max.card + b_max at hbud_all
          linarith only [h4N, herr_2_ub, hbud_all, hKm_card, hw_le_δN, hNst_ge2, h0u]
        · right; push Not at hv_le_Δ
          have hv_notC : v_st ∉ C := fun hvC =>
            hv_big (hCbig_eq ▸ Finset.mem_filter.mpr ⟨hvC, hv_le_Δ⟩)
          refine ⟨v_st, Finset.mem_sdiff.mpr ⟨hv_I, hv_notC⟩, hv_le_Δ,
            err_br - (δ_lo + un_big + (Us v_st).card), ?_, bal_to_ub hbal⟩
          by_contra hgt; push Not at hgt
          have hub_le : ub ≤ (Us v_st).card := by
            have hla_ge := hforb x_all hx_all_S hpx_all
            change Δ_er + 1 ≤ (n.drop x_all).length at hla_ge
            dsimp only [ub]; omega
          have huf := sub_ub_ufree_lb hub_le hw_le_δN
          have h0u := Nat.zero_le un_big
          have herr' : 2 * err_br + 3 ≤ 2 * (δ_lo + un_big + (Us v_st).card) + b_max := by
            linarith only [h8_bud, h4_split, huf, h0u]
          exact brA_err_br_contradiction hD hW2 hWtop_2e he_ge hb_ub herr' (by omega)

end Erdos561
