module

public import Erdos561.Gap3.Leaf3.Gap3Leaf3ChitBrABr2Wire

public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

private lemma sub_ub_lb {wm der us la cb : ℕ} (hla : la ≤ der + us)
    (h : wm + der + us + 1 ≤ la + cb - 1) :
    wm + 1 ≤ cb - (der + us + 1 - la) := by omega

private lemma ha_gt_of_h1 {lw wm der us la cb : ℕ}
    (hgt : wm + der + us < lw) (hw : lw ≤ la + cb - 1) (hcb : cb ≤ wm - 1) :
    der + us + 1 ≤ la := by omega

lemma brA_exists_C_small_pos_of_AB_ub {D W Δ e_er : ℕ}
    (heer : 2 * W - 1 ≤ e_er)
    {lw err_er : ℕ → ℕ} {C C_big : Finset ℕ}
    (hCbig_eq : C_big = C.filter (fun h => Δ < lw h))
    (hAB_W : (∑ h ∈ ((Finset.Icc 1 D).filter (fun h => lw h < Δ)) \ C, err_er h) + 1 ≤ W)
    (hnot : e_er + 1 ≤ (∑ h ∈ (Finset.Icc 1 D).filter (fun h => lw h < Δ), err_er h) + W) :
    e_er + 2 - 2 * W ≤ ∑ h ∈ C \ C_big, err_er h ∧
    1 ≤ ∑ h ∈ C \ C_big, err_er h ∧
    ∃ h_st ∈ C \ C_big, 0 < err_er h_st := by
  set J_lt := (Finset.Icc 1 D).filter (fun h => lw h < Δ)
  have hJ_split : ∑ h ∈ J_lt, err_er h = (∑ h ∈ J_lt \ C, err_er h) + ∑ h ∈ J_lt ∩ C, err_er h := by
    have h1 := Finset.sum_sdiff (Finset.inter_subset_left : J_lt ∩ C ⊆ J_lt) (f := err_er)
    have h2 : J_lt \ (J_lt ∩ C) = J_lt \ C := by ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
    rw [h2] at h1; exact h1.symm
  have hJC_sub : J_lt ∩ C ⊆ C \ C_big := fun h hh => by
    rcases Finset.mem_inter.mp hh with ⟨hhJ, hhC⟩
    have hlt : lw h < Δ := (Finset.mem_filter.mp hhJ).2
    refine Finset.mem_sdiff.mpr ⟨hhC, fun hbig => ?_⟩
    rw [hCbig_eq] at hbig
    have hgt : Δ < lw h := (Finset.mem_filter.mp hbig).2
    omega
  have hJC_le : ∑ h ∈ J_lt ∩ C, err_er h ≤ ∑ h ∈ C \ C_big, err_er h :=
    Finset.sum_le_sum_of_subset hJC_sub
  have hlb1 : e_er + 2 - 2 * W ≤ ∑ h ∈ C \ C_big, err_er h := by omega
  have hlb2 : 1 ≤ ∑ h ∈ C \ C_big, err_er h := by omega
  refine ⟨hlb1, hlb2, ?_⟩
  by_contra hall0; push Not at hall0
  have hz : ∑ h ∈ C \ C_big, err_er h = 0 := Finset.sum_eq_zero fun h hh => by
    have := hall0 h hh; omega
  omega

lemma brA_Csh_err_zero_of_Cbr_pos {N D : ℕ} (hD : 5 ≤ D) {G : SimpleGraph (Fin N)}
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
    {C C_big : Finset ℕ} (hC_sub : C ⊆ Finset.Icc 3 D)
    (hCbig_eq : C_big = C.filter (fun h =>
      (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card < layerW (shiftFam n m d S 0) h))
    (hCbig_sub : C_big ⊆ Finset.Icc 3 (D - 1))
    (hChit_cond : ∀ h ∈ C,
      max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1) + countGe b_top 2 - 1) <
        layerW (shiftFam n m d S 0) h)
    (hCbr_ne : ((C_big.filter (fun h => ¬ ChitHu1BigAt D G n m d S Ks X Us K_max h)).filter
      (fun h => (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card + (Us h).card <
        layerW (shiftFam n m d S 0) h)).Nonempty) :
    let F := shiftFam n m d S 0
    let Δ := (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card
    let C_sh := C_big.filter (fun h => ChitHu1BigAt D G n m d S Ks X Us K_max h)
    ∑ h ∈ C_sh, ((layerW F h - Δ) - (Us h).card) = 0 := by
  intro F Δ C_sh
  set C_br_pos := (C_big.filter (fun h => ¬ ChitHu1BigAt D G n m d S Ks X Us K_max h)).filter
    (fun h => Δ + (Us h).card < layerW F h)
  have hCbr_sub_big : C_br_pos ⊆ C_big :=
    Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hCbr_sub : C_br_pos ⊆ Finset.Icc 3 (D - 1) := Finset.Subset.trans hCbr_sub_big hCbig_sub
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
  have hIu1_spec : ∀ h ∈ C_br_pos,
      ¬ ChitHu1BigAt D G n m d S Ks X Us K_max h ∧
      ∃ x ∈ S, (n.drop x, m.drop (d - x)) ∈ F ∧
        1 ≤ countGe (m.drop (d - x)) h ∧
        layerW F h ≤ (n.drop x).length + countGe (m.drop (d - x)) h - 1 := fun h hh =>
    ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hh).1).2, hu1_wit h (hCbr_sub_big hh)⟩
  set h₁ := C_br_pos.min' hCbr_ne
  have hh₁_mem : h₁ ∈ C_br_pos := Finset.min'_mem C_br_pos hCbr_ne
  have hh₁_I : h₁ ∈ Finset.Icc 3 (D - 1) := hCbr_sub hh₁_mem
  have hh₁_gt : Δ + (Us h₁).card < layerW F h₁ := (Finset.mem_filter.mp hh₁_mem).2
  obtain ⟨x₁, hx₁S, hpx₁, hcb₁_pos, hWh₁_le⟩ := (hIu1_spec h₁ hh₁_mem).2
  have hKm_c := hcomp K_max hKm
  have hKm_odd := oddDegDComp_card_eq hKm_c
  have hKm_D := oddDegDComp_two_mul_w_ge_D hKm_c
  have hKm_hb := hKm_c.hb_le
  have hperm := ((List.perm_cons_erase hKm).map (fun K => (K.card - 1) / 2)).sum_eq
  rw [List.map_cons, List.sum_cons] at hperm
  have hKm_div : (K_max.card - 1) / 2 = K_max.card / 2 := by omega
  rw [hKm_div] at hperm
  refine Finset.sum_eq_zero fun v hv => ?_
  have hv_big : v ∈ C_big := (Finset.mem_filter.mp hv).1
  have hv_sh : ChitHu1BigAt D G n m d S Ks X Us K_max v := (Finset.mem_filter.mp hv).2
  have hv_I := Finset.mem_Icc.mp (hCbig_sub hv_big)
  by_cases hge : h₁ ≤ v
  · exact chit_Ibig_err_zero_of_ge_u1 (by omega) hn hm hS hG hnd hdisj hK2 hcomp hUdeg hKm hKmax
      hh₁_I hx₁S hpx₁ hcb₁_pos hWh₁_le (hIu1_spec h₁ hh₁_mem).1 hge hv_sh
  · push Not at hge
    by_contra hpos
    have herr_pos : Δ + (Us v).card + 1 ≤ layerW F v := by omega
    rcases hv_sh with hle_false_v | ⟨x_v, hx_v_S, _, hpx_v, hcb_v_pos, hWv_le, hbig_cb_v, _, _, _⟩
    · dsimp only [F, Δ] at herr_pos hle_false_v; omega
    obtain ⟨x_all, hx_all_S, hle_xv, hpx_all, hprops, _⟩ :=
      chit_Iu1_with_extra_x_budget_le (by omega) hn hm hS hG hnd hdisj hK2 hcomp hUdeg hKm hKmax
        hCbr_sub hCbr_ne hIu1_spec hx_v_S hpx_v
    have hF_val := isValidFam_shiftFam hn hm d S 0
    have ha_v_seq : IsValidSeq (n.drop x_v) := (hF_val _ hpx_v).1
    have hb_v_seq : IsValidSeq (m.drop (d - x_v)) := (hF_val _ hpx_v).2
    have ha_all : IsValidSeq (n.drop x_all) := (hF_val _ hpx_all).1
    have hb_all : IsValidSeq (m.drop (d - x_all)) := (hF_val _ hpx_all).2
    have hx_v_d := hS x_v hx_v_S
    have hx_all_d := hS x_all hx_all_S
    have hla_xv : (n.drop x_v).length ≤
        ((Ks.erase K_max).map (fun K => (K.card - 1) / 2)).sum + X.card + (Us v).card := by
      have hsub_Km : ({K_max} : Finset (Finset (Fin N))) ⊆ Ks.toFinset :=
        Finset.singleton_subset_iff.mpr (List.mem_toFinset.mpr hKm)
      have hcov := (red_star_and_deg2_cover_of_deg_v_pack (K_blue := {K_max})
        (by omega : 2 ≤ v) hnd hdisj hcomp (hUdeg v (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
        ha_v_seq hb_v_seq (hG _ hpx_v) hsub_Km (by simpa using hbig_cb_v)).1
      have hsdiff := Finset.sum_sdiff hsub_Km (f := fun K : Finset (Fin N) => K.card / 2)
      rw [Finset.sum_singleton, List.sum_toFinset _ hnd] at hsdiff
      have hw_eq : (Ks.map (fun K => K.card / 2)).sum = (Ks.map (fun K => (K.card - 1) / 2)).sum := by
        congr 1; exact List.map_congr_left fun K hK => by
          have := oddDegDComp_card_eq (hcomp K hK); omega
      rw [hw_eq, hperm] at hsdiff
      have her_eq : ∑ K ∈ Ks.toFinset \ {K_max}, K.card / 2 =
          ((Ks.erase K_max).map (fun K => (K.card - 1) / 2)).sum := by omega
      rw [her_eq] at hcov; exact hcov
    have hdrop_b : (m.drop (d - x_all)).drop (x_all - x_v) = m.drop (d - x_v) := by
      rw [List.drop_drop, show (d - x_all) + (x_all - x_v) = d - x_v by omega]
    have hcb_eq : countGe (m.drop (d - x_v)) v =
        countGe (m.drop (d - x_all)) v - (x_all - x_v) := by
      rw [← hdrop_b]; exact ns_countGe_drop_antitone hb_all.2.2 (x_all - x_v) v
    have ha_len_all : (n.drop x_all).length = n.length - x_all := List.length_drop
    have ha_len_v : (n.drop x_v).length = n.length - x_v := List.length_drop
    have ha_pos_all : 1 ≤ (n.drop x_all).length := isValidSeq_length_pos ha_all
    have hla_all : (n.drop x_all).length ≤
        ((Ks.erase K_max).map (fun K => (K.card - 1) / 2)).sum + X.card + (Us v).card := by
      have : (n.drop x_all).length ≤ (n.drop x_v).length := by omega
      exact le_trans this hla_xv
    have hp1 := hprops h₁ hh₁_mem
    have h5cb1 : 5 * countGe (m.drop (d - x_all)) h₁ ≤ K_max.card + bdryDef G D K_max := by
      have h5 : 5 * countGe (m.drop (d - x_all)) h₁ ≤ (h₁ + 1) * countGe (m.drop (d - x_all)) h₁ :=
        Nat.mul_le_mul_right _ (by omega)
      exact le_trans h5 hp1.2.2
    have hcb1_lt : countGe (m.drop (d - x_all)) h₁ ≤ K_max.card / 2 - 1 := by omega
    set Δ_er := ((Ks.erase K_max).map (fun K => (K.card - 1) / 2)).sum + X.card
    have hΔ_eq_v : Δ = K_max.card / 2 + Δ_er := by dsimp only [Δ, Δ_er]; linarith only [hperm]
    have ha_gt : Δ_er + (Us h₁).card + 1 ≤ (n.drop x_all).length :=
      ha_gt_of_h1 (by rw [← hΔ_eq_v]; exact hh₁_gt) hp1.2.1 hcb1_lt
    have hUs_sub : Us h₁ ⊆ Us v := hUanti v h₁ hv_I.1 (by omega) (Finset.mem_Icc.mp hh₁_I).2
    have hsplit_bud := chit_vD_lt_h1_split_Us_budget hnd hcomp hKm hUdeg hCbr_sub hCbr_ne
      hv_I.1 hge hUs_sub ha_all (hG _ hpx_all) ha_gt
    set ub := Δ_er + (Us v).card + 1 - (n.drop x_all).length
    change (v + 1) * (countGe (m.drop (d - x_all)) v - ub) +
      ∑ h ∈ C_br_pos, countGe (m.drop (d - x_all)) h ≤ K_max.card + bdryDef G D K_max at hsplit_bud
    have hsum_xv_all : (n.drop x_v).length + countGe (m.drop (d - x_v)) v =
        (n.drop x_all).length + countGe (m.drop (d - x_all)) v := by omega
    have hWv_all : K_max.card / 2 + Δ_er + (Us v).card + 1 ≤
        (n.drop x_all).length + countGe (m.drop (d - x_all)) v - 1 := by
      have h1 : layerW F v ≤ (n.drop x_all).length + countGe (m.drop (d - x_all)) v - 1 := by
        rw [← hsum_xv_all]; exact hWv_le
      rw [← hΔ_eq_v]; exact le_trans herr_pos h1
    have hdiff_ge : K_max.card / 2 + 1 ≤ countGe (m.drop (d - x_all)) v - ub :=
      sub_ub_lb hla_all hWv_all
    have h4 : 4 * (K_max.card / 2 + 1) ≤ (v + 1) * (countGe (m.drop (d - x_all)) v - ub) :=
      le_trans (Nat.mul_le_mul_right _ (by omega : 4 ≤ v + 1)) (Nat.mul_le_mul_left _ hdiff_ge)
    have h0 := Nat.zero_le (∑ h ∈ C_br_pos, countGe (m.drop (d - x_all)) h)
    have hKm_card : K_max.card = 2 * (K_max.card / 2) + 1 := by omega
    have hb_le_D : bdryDef G D K_max + 1 ≤ D := by omega
    linarith only [h4, hsplit_bud, h0, hKm_card, hb_le_D, hKm_D]

end Erdos561
