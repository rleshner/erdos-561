module

public import Erdos561.Gap3.Leaf2.Gap3DegreeFour
import all Erdos561.Gap3.Leaf3.Gap3Leaf3W1MinK

public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

private lemma sub2_arrows_right_len_ge_two {N : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    (hnu : matchingNum G ≤ a.length + b.length - 2) :
    2 ≤ b.length := by
  have hcA : starForestL a ⊑ G := by
    rcases hArr G le_rfl with hred | ⟨⟨cB⟩⟩
    · exact hred
    · exfalso
      have hpos := isValidSeq_pos hb ⟨0, isValidSeq_length_pos hb⟩
      have hadj := cB.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r])
        ⟨0, isValidSeq_length_pos hb⟩ ⟨0, hpos⟩)
      exact hadj.2 hadj.1
  have hle : a.length ≤ matchingNum G := by
    by_contra hlt; push Not at hlt
    exact not_copy_starForest_of_matchingNum_lt ha hlt hcA
  have ha_pos := isValidSeq_length_pos ha
  have hb_pos := isValidSeq_length_pos hb
  omega

private lemma sub2_layerW_2_not_T {N : ℕ} {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
    {d : ℕ} {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d)
    {K_star X : Finset (Fin N)}
    {a_top b_top : List ℕ} (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (ha_val : IsValidSeq a_top) (hb_val : IsValidSeq b_top)
    (hcb2 : countGe b_top 2 = 1)
    (hW2_eq : layerW (shiftFam n m d S 0) 2 = max (countGe a_top 2 + b_top.length - 1) a_top.length)
    (hbig_c2 : K_star.card / 2 + X.card + 1 ≤ countGe a_top 2) :
    let Δ := K_star.card / 2 + X.card
    layerW (shiftFam n m d S 0) 2 ≤
      Δ + layerW (shiftFam n m (d + Δ) (finsetAdd S (achievableSet [K_star] X)) 0) 2 := by
  intro Δ
  set F := shiftFam n m d S 0
  set F' := shiftFam n m (d + Δ) (finsetAdd S (achievableSet [K_star] X)) 0
  by_contra hgt; push Not at hgt
  have hle_s : countGe a_top 2 ≤ a_top.length := List.length_filter_le ..
  have hb_pos : 1 ≤ b_top.length := isValidSeq_length_pos hb_val
  have hc1a : countGe a_top 1 = a_top.length := ns_countGe_one_eq_length ha_val
  have hc1b : countGe b_top 1 = b_top.length := ns_countGe_one_eq_length hb_val
  rw [hW2_eq] at hgt
  by_cases hmx : a_top.length ≤ countGe a_top 2 + b_top.length - 1
  · rw [max_eq_left hmx] at hgt
    have htr := single_K_trapped_bounds (K_star := K_star) (X := X)
      (A := countGe a_top 2) (B := b_top.length) (by omega) hb_pos (by omega)
      (fun y hyA hya hyb => by
        have hd := sub3_layerW_drop_of_achievable hn hm hS hmem (h := 2) (u := 2) (v := 1)
          (by decide) (by decide) le_rfl (by decide) hyA hya (by rw [hc1b]; exact hyb)
        rw [hc1b] at hd
        change countGe a_top 2 + b_top.length - 1 ≤ Δ + layerW F' 2 at hd
        omega)
    omega
  · rw [max_eq_right (le_of_not_ge hmx)] at hgt
    have htr := single_K_trapped_bounds (K_star := K_star) (X := X)
      (A := a_top.length) (B := countGe b_top 2) (by omega) (by omega) (by rw [hcb2]; omega)
      (fun y hyA hya hyb => by
        have hd := sub3_layerW_drop_of_achievable hn hm hS hmem (h := 2) (u := 1) (v := 2)
          (by decide) le_rfl (by decide) (by decide) hyA (by rw [hc1a]; exact hya) hyb
        rw [hc1a, hcb2, Nat.add_sub_cancel] at hd
        change a_top.length ≤ Δ + layerW F' 2 at hd
        omega)
    omega

/-- Recover both singleton edge estimates from the combined deletion budget. -/
theorem singleton_extraction_edges {N D : ℕ} {G : SimpleGraph (Fin N)} {K X : Finset (Fin N)}
    (hK : OddDegDComp G D K)
    (hG_lb : D * (K.card / 2 + X.card) + (D - bdryDef G D K) / 2 +
      (deleteVertsEdges (delIntEdges G K) X).edgeSet.ncard ≤ G.edgeSet.ncard) :
    G.edgeSet.ncard = D * ((K.card-1)/2) + (D - bdryDef G D K)/2 +
      (delIntEdgesList G [K]).edgeSet.ncard ∧
    D * X.card + (deleteVertsEdges (delIntEdgesList G [K]) X).edgeSet.ncard ≤
      (delIntEdgesList G [K]).edgeSet.ncard := by
  have heq := delIntEdgesList_edges_oddDegD G [K] (List.pairwise_singleton ..)
    (fun C hC => (List.mem_singleton.mp hC) ▸ hK)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at heq
  have hw : (K.card-1)/2 = K.card/2 := by have := oddDegDComp_card_eq hK; omega
  refine ⟨heq, ?_⟩
  rw [Nat.mul_add] at hG_lb
  rw [hw] at heq
  change D * X.card + (deleteVertsEdges (delIntEdges G K) X).edgeSet.ncard ≤ _
  linarith only [heq, hG_lb]

/-- The zero-boundary singleton at even degree at least six is a Gap 2 Case II
instance as soon as the first layer is untrapped and some layer is trapped. -/
theorem singleton_zero_boundary_high_degree {N D : ℕ} (hD : 5 ≤ D) {G : SimpleGraph (Fin N)}
    (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = D+1)
    (hnu : matchingNum G ≤ lenFam (shiftFam n m d S 0)-1) (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    {a b : List ℕ} (hab : (a,b) ∈ shiftFam n m d S 0)
    (haD : a[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hab).1)=D)
    (hb2 : b[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hab).2)=2)
    {K X : Finset (Fin N)} (hK : OddDegDComp G D K) (hb : bdryDef G D K = 0)
    (hdegH : ∀ v : Fin N, (deleteVertsEdges (delIntEdges G K) X).degree v ≤ D-1)
    (hG_lb : D*(K.card/2+X.card) + (D-bdryDef G D K)/2 +
      (deleteVertsEdges (delIntEdges G K) X).edgeSet.ncard ≤ G.edgeSet.ncard)
    (hW : layerW (shiftFam n m d S 0) (D+1) ≤ 1)
    (h1 : let Δ := K.card/2+X.card
      layerW (shiftFam n m d S 0) 1 ≤ Δ +
      layerW (shiftFam n m (d+Δ) (finsetAdd S (achievableSet [K] X)) 0) 1)
    (hT : let Δ := K.card/2+X.card
      ¬ ∀ h ∈ Finset.Icc 1 D, layerW (shiftFam n m d S 0) h ≤ Δ +
        layerW (shiftFam n m (d+Δ) (finsetAdd S (achievableSet [K] X)) 0) h) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  have hvalid := isValidFam_shiftFam hn hm d S 0 _ hab
  have hca : 1 ≤ countGe a D :=
    (getElem_ge_iff_lt_countGe hvalid.1.2.2 (isValidSeq_length_pos hvalid.1) D).mp haD.ge
  have hcb : 1 ≤ countGe b 2 :=
    (getElem_ge_iff_lt_countGe hvalid.2.2.2 (isValidSeq_length_pos hvalid.2) 2).mp hb2.ge
  have hcap := (shiftFam_layerW_upper_k0 (by omega : 3 ≤ D) hn hm hS hab haD hb2).2.2.2
  obtain ⟨heq, heX⟩ := singleton_extraction_edges hK hG_lb
  apply close_w1_single_K_bdry0 hD hdeg hn hm hS hG hell hnu hIH a b hab haD hb2 (by omega)
    K X hK hb hdegH heq heX h1
  push Not at hT
  exact hT

theorem gap3_leaf2_sub2_four_close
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
    (hb0 : bdryDef G D K_star = 0) (hfour : D = 4)
    (hr_lt_w : X.card + 2 ≤ K_star.card / 2)
    (hHdeg : ∀ v : Fin N, (deleteVertsEdges (delIntEdges G K_star) X).degree v ≤ D - 1)
    (hG_lb : D * (K_star.card / 2 + X.card) + (D - bdryDef G D K_star) / 2 +
      (deleteVertsEdges (delIntEdges G K_star) X).edgeSet.ncard ≤ G.edgeSet.ncard)
    (hWtop : layerW (shiftFam n m d S 0) (D + 1) ≤ (D - bdryDef G D K_star) / 2)
    (hW1' : layerW (shiftFam n m d S 0) (D + 1) ≤ 1)
    (_hChit : ∃ h ∈ Finset.Icc 3 D, max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1)) <
      layerW (shiftFam n m d S 0) h)
    (h1_notT : layerW (shiftFam n m d S 0) 1 ≤ (K_star.card / 2 + X.card) +
      layerW (shiftFam n m (d + (K_star.card / 2 + X.card))
        (finsetAdd S (achievableSet [K_star] X)) 0) 1)
    (hbig_c2 : (K_star.card / 2 + X.card) + 1 ≤ countGe a_top 2) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  set F := shiftFam n m d S 0
  set Δ := K_star.card / 2 + X.card
  set F' := shiftFam n m (d + Δ) (finsetAdd S (achievableSet [K_star] X)) 0
  by_cases hT0 : ∀ h ∈ Finset.Icc 1 D, layerW F h ≤ Δ + layerW F' h
  · exact gap3_leaf2_T_empty hD hn hm hS hG hell hIH hK hG_lb hWtop hT0
  · have hF_val : IsValidFam F := isValidFam_shiftFam hn hm d S 0
    have ha_val := (hF_val _ hmem).1
    have hb_val := (hF_val _ hmem).2
    obtain ⟨x₀, hx₀S, ha_eq, hb_eq⟩ : ∃ x₀ ∈ S, a_top = n.drop x₀ ∧ b_top = m.drop (d - x₀) := by
      rcases mem_shiftFam_iff.mp hmem with ⟨_, x₀, hx₀S, c₀, hc₀, ha_eq, hb_eq⟩
      have hc₀z : c₀ = 0 := by omega
      subst hc₀z
      rw [dropSeqIter_zero (fun z hz => hn.2.1 z (List.mem_of_mem_drop hz))] at ha_eq
      rw [Nat.sub_zero, dropSeqIter_zero (fun z hz => hm.2.1 z (List.mem_of_mem_drop hz))] at hb_eq
      exact ⟨x₀, hx₀S, ha_eq, hb_eq⟩
    have hlayers := shiftFam_layerW_upper_k0 (by omega : 3 ≤ D) hn hm hS hmem haD hb2
    have hW1_eq : layerW F 1 = a_top.length + b_top.length - 1 := hlayers.1
    have hWtop_lb0 : countGe a_top D + countGe b_top 2 - 1 ≤ layerW F (D + 1) := hlayers.2.2.2
    have hcaD_ge1 : 1 ≤ countGe a_top D :=
      (getElem_ge_iff_lt_countGe ha_val.2.2 (isValidSeq_length_pos ha_val) D).mp (le_of_eq haD.symm)
    have hcb2_ge1 : 1 ≤ countGe b_top 2 :=
      (getElem_ge_iff_lt_countGe hb_val.2.2 (isValidSeq_length_pos hb_val) 2).mp (le_of_eq hb2.symm)
    have hcaD1 : countGe a_top D = 1 := by omega
    have hcb2 : countGe b_top 2 = 1 := by omega
    have hW2_eq : layerW F 2 = max (countGe a_top 2 + b_top.length - 1) a_top.length := by
      have h2 := hlayers.2.1; rw [hcb2, Nat.add_sub_cancel] at h2; exact h2
    have hWtop_lb : 1 ≤ layerW F (D + 1) := by omega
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
      have := isValidSeq_length_pos ha_val; have := isValidSeq_length_pos hb_val
      rw [hlen_eq] at hnu; omega
    have hbt_ge2 : 2 ≤ b_top.length := sub2_arrows_right_len_ge_two ha_val hb_val (hG _ hmem) hnu_ab
    have h2_notT : layerW F 2 ≤ Δ + layerW F' 2 :=
      sub2_layerW_2_not_T hn hm hS hmem ha_val hb_val hcb2 hW2_eq hbig_c2
    let ctx : Sub2Ctx :=
      { N := N, D := D, G := G, hdeg := hdeg,
        n := n, m := m, hn := hn, hm := hm, d := d, S := S, hS := hS,
        hG := hG, hell := hell, a_top := a_top, b_top := b_top,
        x₀ := x₀, hx₀S := hx₀S, hmem := hmem, ha_eq := ha_eq, hb_eq := hb_eq,
        ha_val := ha_val, hb_val := hb_val, haD := haD, hb2 := hb2,
        hcaD1 := hcaD1, hcb2 := hcb2, hbt_ge2 := hbt_ge2,
        K_star := K_star, X := X, hK := hK, hHdeg := hHdeg,
        hWtop_lb := hWtop_lb, hW1_eq := hW1_eq, hW2_eq := hW2_eq,
        hTne := hT0, h1T := h1_notT, hbig_c2 := hbig_c2 }
    exact sub2_degree_four_by_width ctx hfour hb0 hr_lt_w hIH hG_lb hW1' h2_notT _hChit

end Erdos561
