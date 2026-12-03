module

public import Erdos561.Gap3.Core.Gap3CaseIIC2NotInT
public import Erdos561.Gap3.Leaf3.Gap3Leaf3ChitCommon
import all Erdos561.Gap3.Leaf3.Gap3Leaf3MinKD4
public import Erdos561.Gap3.Leaf2.Sub2

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

alias leaf2_layerW_drop_of_achievable_split := sub3_layerW_drop_of_achievable

/-- Helper: `K_star.card / 2 + X.card ∈ achievableSet [K_star] X`. -/
lemma leaf2_delta_mem_achievable {N : ℕ} (K_star X : Finset (Fin N)) :
    K_star.card / 2 + X.card ∈ achievableSet [K_star] X := by
  unfold achievableSet
  refine Finset.mem_biUnion.mpr ⟨K_star.card / 2, ?_,
    Finset.mem_image.mpr ⟨X.card, Finset.mem_range.mpr (by omega), rfl⟩⟩
  exact Finset.mem_image.mpr ⟨{K_star}, Finset.mem_powerset.mpr (fun K hK => by simpa using hK), by simp⟩

/-- At degree four, the small red count forces the fourth layer below the shift
budget, so a singleton can use the same layer proof as a larger collection. -/
theorem singleton_d4_small_red_chit {N : ℕ} {G : SimpleGraph (Fin N)}
    (hdeg : ∀ v : Fin N, G.degree v ≤ 4)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = 5)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    {a_top b_top : List ℕ} (hmem : (a_top,b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = 4)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    {K_star X : Finset (Fin N)} (hK : OddDegDComp G 4 K_star) (hb0 : bdryDef G 4 K_star = 0)
    (hHdeg : ∀ v : Fin N, (deleteVertsEdges (delIntEdges G K_star) X).degree v ≤ 3)
    (hex : 4 * X.card + (deleteVertsEdges (delIntEdgesList G [K_star]) X).edgeSet.ncard ≤
      (delIntEdgesList G [K_star]).edgeSet.ncard)
    (hW5 : layerW (shiftFam n m d S 0) 5 = 1)
    (hChit : ∃ h ∈ Finset.Icc 3 4,
      max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1)) < layerW (shiftFam n m d S 0) h)
    (hbig_c2 : countGe a_top 2 ≤ K_star.card/2 + X.card)
    (h1T : let Δ := K_star.card/2 + X.card
      layerW (shiftFam n m d S 0) 1 ≤ Δ +
        layerW (shiftFam n m (d+Δ) (finsetAdd S (achievableSet [K_star] X)) 0) 1)
    (hT0 : let Δ := K_star.card/2 + X.card
      ¬ ∀ h ∈ Icc 1 4, layerW (shiftFam n m d S 0) h ≤ Δ +
        layerW (shiftFam n m (d+Δ) (finsetAdd S (achievableSet [K_star] X)) 0) h) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  let F := shiftFam n m d S 0
  let w_star := K_star.card/2
  let r := X.card
  let Δ := w_star+r
  let F' := shiftFam n m (d+Δ) (finsetAdd S (achievableSet [K_star] X)) 0
  change layerW F 5 = 1 at hW5
  change countGe a_top 2 ≤ Δ at hbig_c2
  change layerW F 1 ≤ Δ + layerW F' 1 at h1T
  change ¬ ∀ h ∈ Icc 1 4, layerW F h ≤ Δ + layerW F' h at hT0
  let hF_val := isValidFam_shiftFam hn hm d S 0
  have ha_val := (hF_val _ hmem).1
  have hb_val := (hF_val _ hmem).2
  have hw_eq : (K_star.card-1)/2 = K_star.card/2 := by have := oddDegDComp_card_eq hK; omega
  have hlayers := shiftFam_layerW_upper_k0 (by decide : 3 ≤ 4) hn hm hS hmem haD hb2
  have hW2_eq := hlayers.2.1
  change layerW F 2 = _ at hW2_eq
  have htwo := hlayers.2.2.2
  change countGe a_top 4 + countGe b_top 2 - 1 ≤ layerW F 5 at htwo
  have hca := (getElem_ge_iff_lt_countGe ha_val.2.2 (isValidSeq_length_pos ha_val) 4).mp haD.ge
  have hcb := (getElem_ge_iff_lt_countGe hb_val.2.2 (isValidSeq_length_pos hb_val) 2).mp hb2.ge
  change 0 < countGe a_top 4 at hca
  change 0 < countGe b_top 2 at hcb
  have hcaD1 : countGe a_top 4 = 1 := by omega
  have hcb2 : countGe b_top 2 = 1 := by omega
  let Ks := [K_star]
  have hnKs : Ks.Nodup := List.nodup_singleton _
  have hdKs : Ks.Pairwise Disjoint := List.pairwise_singleton ..
  have hcKs : ∀ K ∈ Ks, OddDegDComp G 4 K := by
    intro K h
    exact List.mem_singleton.mp h ▸ hK
  have hmKs : (Ks.map (fun K => (K.card - 1)/2)).sum + X.card = Δ := by
    simp only [Ks,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,hw_eq,Δ,r,w_star]
  have hdel := delIntEdgesList_edges_oddDegD G Ks hdKs hcKs
  have hs : (Ks.map (fun K => (4 - bdryDef G 4 K)/2)).sum = (4 - bdryDef G 4 K_star)/2 := by
    simp [Ks]
  have ht := sub2_t_le_Delta hHdeg ha_val hb_val haD (hG _ hmem)
  have hw4 : layerW F 4 ≤ Δ := by
    by_contra! hhi
    have hm3 := ns_countGe_antitone a_top (show 2 ≤ 4-1 by decide)
    have hstrict : max (countGe a_top 4 + b_top.length - 1)
        (countGe a_top (4-1) + countGe b_top 2 - 1) < layerW F 4 := by
      change b_top.length ≤ Δ at ht
      omega
    obtain ⟨_,_,_,_,x,hx,u,v,_,hp,hu,_,huv,_,hcv,hW,_,_,_,hred,_⟩ :=
      chit_achiever_props (by decide : 3 ≤ 4) hn hm hS hmem haD hb2 (by decide : 4 ∈ Icc 3 4) hstrict
    change layerW F 4 ≤ _ at hW
    have hu1 : u = 1 := by
      by_contra hu'
      have hmono := ns_countGe_antitone a_top (show 2 ≤ u by omega)
      omega
    have hv : v = 4 := by omega
    subst u; subst v
    rw [ns_countGe_one_eq_length ((isValidFam_shiftFam hn hm d S 0) _ hp).1] at hW
    have hbound := singleton_d4_blue_endpoint_bound hdeg hK hHdeg
      ((isValidFam_shiftFam hn hm d S 0) _ hp).1 (hG _ hp) hcv
    exact (not_lt_of_ge hhi.le) (hW.trans_lt hbound)
  have hcb5 : countGe b_top 2 ≤ layerW F 5 := by omega
  have hcomp_e : 2 * layerW F 5 ≤ (Ks.map (fun K => (4-bdryDef G 4 K)/2)).sum := by
    rw [hs,hb0,hW5]
  have hΔpos : 1 ≤ Δ := by have := hK.hge; dsimp only [Δ,w_star,r]; omega
  have hw4' : layerW F 4 ≤ (Ks.map (fun K => (K.card-1)/2)).sum + X.card := hmKs.symm ▸ hw4
  have h1u : layerW F 1 ≤ ((Ks.map (fun K => (K.card-1)/2)).sum+X.card) +
       layerW (shiftFam n m (d+((Ks.map (fun K => (K.card-1)/2)).sum+X.card))
       (finsetAdd S (achievableSet Ks X)) 0) 1 := by simpa only [hmKs] using h1T
  have h4zo : IsZOCoveredL3 (deleteVertsEdges (delIntEdgesList G Ks) X)
      ((Ks.map (fun K => (K.card-1)/2)).sum+X.card) F 4 := ⟨0,3,rfl, Or.inl rfl, by omega⟩
  obtain ⟨h,hh,hCh⟩ := hChit
  have hch : max (countGe a_top h+b_top.length-1) (countGe a_top (h-1)+countGe b_top 2-1) < layerW F h := by
    simpa only [hcb2,Nat.add_sub_cancel] using hCh
  have hca2 : 1 ≤ countGe a_top 2 := by have := ns_countGe_antitone a_top (show 2 ≤ 4 by decide); omega
  by_cases h2 : Δ + layerW F' 2 < layerW F 2
  · have hbr : a_top.length + countGe b_top 2 - 1 ≤ countGe a_top 2 + b_top.length - 1 := by
      by_contra! hgt
      have hwidth : layerW F 2 = a_top.length := by rw [hW2_eq,hcb2]; omega
      have hspan : Δ ∈ achievableSet [K_star] X := leaf2_delta_mem_achievable K_star X
      have hdrop := leaf2_layerW_drop_of_achievable_split hn hm hS hmem (h:=2) (u:=1) (v:=2)
        (by decide) le_rfl (by decide) (by decide) hspan (by rw [ns_countGe_one_eq_length ha_val]; change Δ < a_top.length; omega)
        (by rw [hcb2]; change Δ-Δ < 1; omega)
      rw [ns_countGe_one_eq_length ha_val] at hdrop
      change a_top.length + countGe b_top 2 - 1 ≤ Δ + layerW F' 2 at hdrop
      omega
    by_cases hzo : IsZOCoveredL3 (deleteVertsEdges (delIntEdgesList G Ks) X)
        ((Ks.map (fun K => (K.card-1)/2)).sum+X.card) F 2
    · refine leaf3_d4_case_2zo hn hm hS hG hell hIH a_top b_top hmem haD hb2 hca2 hcb5
        hW5.ge hh hch Ks hnKs hdKs hcKs hdel hcomp_e X hHdeg hex (hmKs.symm ▸ hΔpos)
        h1u hzo hw4' h4zo (Or.inl ⟨?_,hbr⟩)
      simpa only [hmKs] using h2
    · apply leaf3_d4_case_2notzo hn hm hS hG hell a_top b_top hmem haD hb2 hca2 hcb5
        hW5.ge hh hch Ks hnKs hdKs hcKs hdel hcomp_e X hHdeg hex hw4' hzo _ hbr
      simpa only [hmKs] using h2
  · have h2u := Nat.le_of_not_gt h2
    have h2u' : layerW F 2 ≤ ((Ks.map (fun K => (K.card-1)/2)).sum+X.card) +
       layerW (shiftFam n m (d+((Ks.map (fun K => (K.card-1)/2)).sum+X.card))
       (finsetAdd S (achievableSet Ks X)) 0) 2 := by simpa only [hmKs] using h2u
    have hzo := not_trapped_two_isZO hn hm hS hG (Ks := Ks) hnKs hdKs hcKs (X := X) h2u'
    have h3 : Δ + layerW F' 3 < layerW F 3 := by
      by_contra! hh
      apply hT0
      intro j hj
      have := Finset.mem_Icc.mp hj
      rcases (show j=1 ∨ j=2 ∨ j=3 ∨ j=4 by omega) with rfl | rfl | rfl | rfl <;> omega
    apply leaf3_d4_case_2zo hn hm hS hG hell hIH a_top b_top hmem haD hb2 hca2 hcb5
      hW5.ge hh hch Ks hnKs hdKs hcKs hdel hcomp_e X hHdeg hex (hmKs.symm ▸ hΔpos)
      h1u hzo hw4' h4zo
    right
    rw [hmKs]
    refine ⟨h2u,3, by decide,h3,?_,?_⟩
    · intro j hj
      have hi := Finset.mem_Icc.mp hj
      rcases (show j=1 ∨ j=2 by omega) with rfl | rfl
      · exact h1T
      · exact h2u
    · change Δ + layerW F 5 ≤ layerW F 3
      omega

/-- Singleton dispatcher for a strict upper-layer hit and an even maximum degree. -/
theorem gap3_leaf2_d4_single_K_Chit
    {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)} (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S 0)) (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hnu : matchingNum G ≤ lenFam (shiftFam n m d S 0) - 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    (a_top b_top : List ℕ) (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    (K_star X : Finset (Fin N)) (hK : OddDegDComp G D K_star)
    (hb0 : bdryDef G D K_star = 0) (hD_even2 : 2 * (D / 2) = D)
    (hr_lt_w : X.card + 2 ≤ K_star.card / 2)
    (hnuK : matchingNum (inducedOn G K_star) = K_star.card / 2)
    (hHdeg : ∀ v : Fin N, (deleteVertsEdges (delIntEdges G K_star) X).degree v ≤ D - 1)
    (hG_lb : D * (K_star.card / 2 + X.card) + (D - bdryDef G D K_star) / 2 +
      (deleteVertsEdges (delIntEdges G K_star) X).edgeSet.ncard ≤ G.edgeSet.ncard)
    (hWtop : layerW (shiftFam n m d S 0) (D + 1) ≤ (D - bdryDef G D K_star) / 2)
    (hW1' : layerW (shiftFam n m d S 0) (D + 1) ≤ 1)
    (hChit : ∃ h ∈ Finset.Icc 3 D, max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1)) <
      layerW (shiftFam n m d S 0) h) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  set F := shiftFam n m d S 0
  set w_star := K_star.card / 2
  set r := X.card
  set Δ := w_star + r
  set H := deleteVertsEdges (delIntEdges G K_star) X
  set F' := shiftFam n m (d + Δ) (finsetAdd S (achievableSet [K_star] X)) 0
  have hF_val : IsValidFam F := isValidFam_shiftFam hn hm d S 0
  have ha_val := (hF_val _ hmem).1
  have hb_val := (hF_val _ hmem).2
  have hodd := oddDegDComp_card_eq hK
  have hw_eq : (K_star.card - 1) / 2 = w_star := by omega
  have hmem_x0 : ∃ x₀ ∈ S, a_top = n.drop x₀ ∧ b_top = m.drop (d - x₀) := by
    rcases mem_shiftFam_iff.mp hmem with ⟨_, x₀, hx₀S, c₀, hc₀, ha_eq, hb_eq⟩
    have hc₀z : c₀ = 0 := by omega
    subst hc₀z
    rw [dropSeqIter_zero (fun z hz => hn.2.1 z (List.mem_of_mem_drop hz))] at ha_eq
    rw [Nat.sub_zero, dropSeqIter_zero (fun z hz => hm.2.1 z (List.mem_of_mem_drop hz))] at hb_eq
    exact ⟨x₀, hx₀S, ha_eq, hb_eq⟩
  obtain ⟨x₀, hx₀S, ha_eq, hb_eq⟩ := hmem_x0
  have hlayers := shiftFam_layerW_upper_k0 (by omega : 3 ≤ D) hn hm hS hmem haD hb2
  have hW1_eq : layerW F 1 = a_top.length + b_top.length - 1 := hlayers.1
  have hW2_eq : layerW F 2 = max (countGe a_top 2 + b_top.length - 1) (a_top.length + countGe b_top 2 - 1) :=
    hlayers.2.1
  have hWtop_lb : countGe a_top D + countGe b_top 2 - 1 ≤ layerW F (D + 1) := hlayers.2.2.2
  have hcaD1 : countGe a_top D = 1 := by
    have h1 : 1 ≤ countGe a_top D := (getElem_ge_iff_lt_countGe ha_val.2.2 (isValidSeq_length_pos ha_val) D).mp
      (le_of_eq haD.symm)
    have h2 : 1 ≤ countGe b_top 2 := (getElem_ge_iff_lt_countGe hb_val.2.2 (isValidSeq_length_pos hb_val) 2).mp
      (le_of_eq hb2.symm)
    omega
  have hcb2 : countGe b_top 2 = 1 := by
    have h2 : 1 ≤ countGe b_top 2 := (getElem_ge_iff_lt_countGe hb_val.2.2 (isValidSeq_length_pos hb_val) 2).mp
      (le_of_eq hb2.symm)
    omega
  have hW2_max : layerW F 2 ≤ max (countGe a_top 2 + b_top.length - 1) a_top.length := by
    rw [hW2_eq, hcb2]; simp only [Nat.add_sub_cancel]; exact le_rfl
  have hlen_eq : lenFam F = a_top.length + b_top.length - 1 := by
    have hge : a_top.length + b_top.length - 1 ≤ lenFam F :=
      Finset.le_sup (f := fun r : List ℕ × List ℕ => r.1.length + r.2.length - 1) hmem
    have hle : lenFam F ≤ a_top.length + b_top.length - 1 := by
      refine Finset.sup_le (fun p hp => ?_)
      rcases mem_shiftFam_iff.mp hp with ⟨_, xp, hxpS, cp, hcp, hp1, hp2⟩
      have hcpz : cp = 0 := by omega
      subst hcpz
      rw [dropSeqIter_zero (fun z hz => hn.2.1 z (List.mem_of_mem_drop hz))] at hp1
      rw [Nat.sub_zero, dropSeqIter_zero (fun z hz => hm.2.1 z (List.mem_of_mem_drop hz))] at hp2
      have hxp_le := hS xp hxpS; have hx₀_le := hS x₀ hx₀S
      have h1p : 1 ≤ p.1.length := isValidSeq_length_pos (hF_val p hp).1
      have h2p : 1 ≤ p.2.length := isValidSeq_length_pos (hF_val p hp).2
      rw [hp1, List.length_drop] at h1p ⊢; rw [hp2, List.length_drop] at h2p ⊢
      have h1a : a_top.length = n.length - x₀ := by rw [ha_eq, List.length_drop]
      have h2a : b_top.length = m.length - (d - x₀) := by rw [hb_eq, List.length_drop]
      omega
    omega
  have hnu_ab : matchingNum G ≤ a_top.length + b_top.length - 2 := by
    have h1 := isValidSeq_length_pos ha_val; have h2 := isValidSeq_length_pos hb_val
    rw [hlen_eq] at hnu; omega
  have hWh_ub : ∀ h ∈ Finset.Icc 3 D,
      layerW F h ≤ max (max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1))) (a_top.length - 1) := by
    intro h hh
    have hh3 := (Finset.mem_Icc.mp hh).1
    rcases shiftFam_layerW_h_cases hn hm hS hx₀S ha_eq hb_eq hb_val hb2 hcb2 hh3 with h1 | h2 | h3
    · change layerW F h ≤ _ at h1; exact le_trans h1 (le_max_left ..)
    · rcases h2 with ⟨x, hxS, hlt, hmem_x, _, hWle⟩
      change layerW F h ≤ _ at hWle
      have hant := shiftFam_gt_x0_antitone hn hm (hS x₀ hx₀S) (hS x hxS) hlt ha_eq hb_eq hb_val hb2 hcb2
        (isValidSeq_length_pos (hF_val _ hmem_x).1)
      have hcb_le := hant.2.1 h hh3
      exact le_trans (show layerW F h ≤ a_top.length - 1 by omega) (le_max_right ..)
    · rcases h3 with ⟨x, hxS, u, v, hlt, hmem_x, _, hv3, _, _, _, hWle⟩
      change layerW F h ≤ _ at hWle
      have hant := shiftFam_gt_x0_antitone hn hm (hS x₀ hx₀S) (hS x hxS) hlt ha_eq hb_eq hb_val hb2 hcb2
        (isValidSeq_length_pos (hF_val _ hmem_x).1)
      have hca_le : countGe (n.drop x) u ≤ (n.drop x).length := List.length_filter_le ..
      have hcb_le := hant.2.1 v hv3
      exact le_trans (show layerW F h ≤ a_top.length - 1 by omega) (le_max_right ..)
  -- Branch 0: `T = ∅`
  by_cases hT0 : ∀ h ∈ Finset.Icc 1 D, layerW F h ≤ Δ + layerW F' h
  · exact gap3_leaf2_T_empty hD hn hm hS hG hell hIH hK hG_lb hWtop hT0
  -- Branch 1: `1 ∈ T`
  by_cases h1T : Δ + layerW F' 1 < layerW F 1
  · have ha_pos : 1 ≤ a_top.length := isValidSeq_length_pos ha_val
    have hb_pos : 1 ≤ b_top.length := isValidSeq_length_pos hb_val
    have htr1 := single_K_trapped_bounds (K_star := K_star) (X := X)
      ha_pos hb_pos (by omega) (fun y hyA hya hyb => by
        have hc1a : countGe a_top 1 = a_top.length := ns_countGe_one_eq_length ha_val
        have hc1b : countGe b_top 1 = b_top.length := ns_countGe_one_eq_length hb_val
        have hdrop := leaf2_layerW_drop_of_achievable_split hn hm hS hmem (h := 1) (u := 1) (v := 1)
          le_rfl le_rfl le_rfl (by omega) hyA (by rw [hc1a]; exact hya) (by rw [hc1b]; exact hyb)
        rw [hc1a, hc1b] at hdrop
        change a_top.length + b_top.length - 1 ≤ Δ + layerW F' 1 at hdrop; omega)
    exact gap3_leaf2_1_in_T hD hF_val hell hmem haD hG hnu_ab hK hnuK hWtop hG_lb
      htr1.2.1 htr1.2.2.1 htr1.2.2.2 (le_of_eq hW1_eq) hW2_max hWh_ub hChit
  push Not at h1T
  by_cases hd5 : 5 ≤ D
  · exact singleton_zero_boundary_high_degree hd5 hdeg hn hm hS hG hell hnu hIH hmem haD hb2
      hK hb0 hHdeg hG_lb hW1' h1T hT0
  have h4 : D = 4 := by omega
  subst h4
  -- Branch 2: `Δ + 1 ≤ countGe a_top 2`
  by_cases hbig_c2 : Δ + 1 ≤ countGe a_top 2
  · exact gap3_leaf2_sub2_four_close hD hdeg hn hm hS hG hell hnu hIH a_top b_top hmem
      haD hb2 K_star X hK hb0 rfl hr_lt_w hHdeg hG_lb hWtop hW1' hChit h1T hbig_c2
  push Not at hbig_c2
  have hex := (singleton_extraction_edges hK hG_lb).2
  apply singleton_d4_small_red_chit hdeg hn hm hS hG hell hIH hmem haD hb2
      hK hb0 hHdeg hex (le_antisymm hW1' (by change 1 ≤ layerW F (4+1); omega)) hChit (by change countGe a_top 2 ≤ Δ; omega) h1T hT0

end Erdos561
