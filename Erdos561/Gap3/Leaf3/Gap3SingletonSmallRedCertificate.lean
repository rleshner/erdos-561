module

public import Erdos561.Gap3.Core.Gap3CaseIIC2NotInT
import Erdos561.Gap3.Leaf3.Gap3Leaf3ChitCommon
import Erdos561.Gap3.Leaf2.Gap3Leaf2CaseB
import Erdos561.Gap3.Leaf2.Gap3Leaf2Sub3a
import Erdos561.Gap3.Leaf2.Gap3Leaf2Sub3b

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-- When every strict C-hit is untrapped, the trapped rows are bounded by the red endpoint. -/
private lemma leaf2_branch_ChitT_empty
    {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d x₀ : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hx₀S : x₀ ∈ S)
    (hG : ArrowsFam G (shiftFam n m d S 0)) (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    {a_top b_top : List ℕ} (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (ha_eq : a_top = n.drop x₀) (hb_eq : b_top = m.drop (d - x₀))
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    (hcaD1 : countGe a_top D = 1) (hcb2 : countGe b_top 2 = 1)
    (hnu_ab : matchingNum G ≤ a_top.length + b_top.length - 2)
    (hW1_eq : layerW (shiftFam n m d S 0) 1 = a_top.length + b_top.length - 1)
    (hW2_max : layerW (shiftFam n m d S 0) 2 ≤ max (countGe a_top 2 + b_top.length - 1) a_top.length)
    (hWh_ub : ∀ h ∈ Finset.Icc 3 D,
      layerW (shiftFam n m d S 0) h ≤
        max (max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1))) (a_top.length - 1))
    (hChit : ∃ h ∈ Finset.Icc 3 D, max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1)) <
      layerW (shiftFam n m d S 0) h)
    {K_star X : Finset (Fin N)} (hK : OddDegDComp G D K_star)
    (hnuK : matchingNum (inducedOn G K_star) = K_star.card / 2)
    (hHdeg : ∀ v : Fin N, (deleteVertsEdges (delIntEdges G K_star) X).degree v ≤ D - 1)
    (hG_lb : D * (K_star.card / 2 + X.card) + (D - bdryDef G D K_star) / 2 +
      (deleteVertsEdges (delIntEdges G K_star) X).edgeSet.ncard ≤ G.edgeSet.ncard)
    (hWtop : layerW (shiftFam n m d S 0) (D + 1) ≤ (D - bdryDef G D K_star) / 2)
    (hArr_F' : ArrowsFam (deleteVertsEdges (delIntEdges G K_star) X)
      (shiftFam n m (d + (K_star.card / 2 + X.card)) (finsetAdd S (achievableSet [K_star] X)) 0))
    {Us : ℕ → Finset (Fin N)}
    (hUs_deg_3Dm1 : ∀ h ∈ Finset.Icc 3 (D - 1), ∀ v : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us h)).degree v ≤ h - 1)
    (hUs_e : 2 * (Us 3).card + (∑ h ∈ Finset.Icc 3 (D - 1), (Us h).card) +
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us 3)).edgeSet.ncard ≤
      (deleteVertsEdges (delIntEdges G K_star) X).edgeSet.ncard)
    (hnotT_le_Us : ∀ h ∈ Finset.Icc 3 D,
      layerW (shiftFam n m d S 0) h ≤ (K_star.card / 2 + X.card) +
        layerW (shiftFam n m (d + (K_star.card / 2 + X.card)) (finsetAdd S (achievableSet [K_star] X)) 0) h →
      layerW (shiftFam n m d S 0) h ≤ (K_star.card / 2 + X.card) + (if h ≤ D - 1 then (Us h).card else 0))
    (hT_ne : ∃ h ∈ Finset.Icc 1 D, (K_star.card / 2 + X.card) +
      layerW (shiftFam n m (d + (K_star.card / 2 + X.card)) (finsetAdd S (achievableSet [K_star] X)) 0) h <
      layerW (shiftFam n m d S 0) h)
    (h1notT : layerW (shiftFam n m d S 0) 1 ≤ (K_star.card / 2 + X.card) +
      layerW (shiftFam n m (d + (K_star.card / 2 + X.card)) (finsetAdd S (achievableSet [K_star] X)) 0) 1)
    (hc2_le_Δ : countGe a_top 2 ≤ K_star.card / 2 + X.card)
    (hC_not_T : ∀ h ∈ Finset.Icc 3 D,
      layerW (shiftFam n m d S 0) h ≤ max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1)) ∨
      layerW (shiftFam n m d S 0) h ≤ (K_star.card / 2 + X.card) +
        layerW (shiftFam n m (d + (K_star.card / 2 + X.card)) (finsetAdd S (achievableSet [K_star] X)) 0) h) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  set F := shiftFam n m d S 0
  set w_star := K_star.card / 2
  set r := X.card
  set Δ := w_star + r
  set H := deleteVertsEdges (delIntEdges G K_star) X
  set F' := shiftFam n m (d + Δ) (finsetAdd S (achievableSet [K_star] X)) 0
  have hF_val : IsValidFam F := isValidFam_shiftFam hn hm d S 0
  have hF'_val : IsValidFam F' := isValidFam_shiftFam hn hm (d + Δ) _ 0
  have ha_val : IsValidSeq a_top := (hF_val _ hmem).1
  have hb_val : IsValidSeq b_top := (hF_val _ hmem).2
  have htrap_pair : ∀ h ∈ Finset.Icc 1 D,
      Δ + layerW F' h < countGe a_top h + b_top.length - 1 →
      r < countGe a_top h ∧ countGe a_top h ≤ w_star ∧ r < b_top.length ∧ b_top.length ≤ w_star := fun h hh hgt => by
    have hhI := Finset.mem_Icc.mp hh
    have hca_pos : 1 ≤ countGe a_top h := by have := ns_countGe_antitone a_top hhI.2; omega
    refine single_K_trapped_bounds hca_pos (isValidSeq_length_pos hb_val) (by omega) (fun y hyA hya hyb => ?_)
    have hdrop := sub3_layerW_drop_of_achievable hn hm hS hmem (h := h) (u := h) (v := 1)
      hhI.1 hhI.1 le_rfl (by omega) hyA hya (by rw [ns_countGe_one_eq_length hb_val]; exact hyb)
    rw [ns_countGe_one_eq_length hb_val] at hdrop
    change countGe a_top h + b_top.length - 1 ≤ Δ + layerW F' h at hdrop; omega
  have h2_not_trapped : layerW F 2 ≤ a_top.length → layerW F 2 ≤ Δ + layerW F' 2 := fun hle => by
    by_cases hleΔ : layerW F 2 ≤ Δ
    · omega
    · have hc1 : countGe a_top 1 = a_top.length := ns_countGe_one_eq_length ha_val
      have hdrop := sub3_layerW_drop_of_achievable hn hm hS hmem (h := 2) (u := 1) (v := 2)
        (by omega) le_rfl (by omega) (by omega) (sub3_delta_mem_achievable K_star X)
        (by rw [hc1]; omega) (by omega)
      rw [hc1, hcb2] at hdrop
      change a_top.length + 1 - 1 ≤ Δ + layerW F' 2 at hdrop; omega
  by_cases h2T : Δ + layerW F' 2 < layerW F 2
  · have hW2_ca : layerW F 2 ≤ countGe a_top 2 + b_top.length - 1 := by
      by_contra hgt; push Not at hgt
      have hle_a : layerW F 2 ≤ a_top.length := by
        rcases max_cases (countGe a_top 2 + b_top.length - 1) a_top.length with ⟨heq, _⟩ | ⟨heq, _⟩ <;> omega
      have := h2_not_trapped hle_a; omega
    have htr2 := htrap_pair 2 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega)
    by_cases hs_le : a_top.length ≤ w_star
    · exact gap3_leaf2_1_in_T hD hF_val hell hmem haD hG hnu_ab hK hnuK hWtop hG_lb
        hs_le htr2.2.2.1 htr2.2.2.2 (le_of_eq hW1_eq) hW2_max hWh_ub hChit
    · push Not at hs_le
      exact gap3_caseII_k0_single_K_2inT hD hn hm hS hell hx₀S ha_eq hb_eq ha_val hb_val
        haD hcb2 hmem hG hnu_ab hK hnuK hHdeg hWtop hG_lb hArr_F' hs_le htr2.2.2.1 htr2.2.2.2 htr2.2.1
        (le_of_eq hW1_eq) hW2_ca hC_not_T
  · push Not at h2T
    let T_set := (Finset.Icc 3 D).filter (fun h => Δ + layerW F' h < layerW F h)
    have hTne : T_set.Nonempty := by
      rcases hT_ne with ⟨h, hhI, hhgt⟩
      rcases Finset.mem_Icc.mp hhI with ⟨h1, hD'⟩
      have h3 : 3 ≤ h := by
        by_contra hlt; have : h = 1 ∨ h = 2 := by omega
        rcases this with rfl | rfl <;> omega
      exact ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h3, hD'⟩, hhgt⟩⟩
    have hT_props : ∀ h ∈ T_set, h ≤ D - 1 ∧ layerW F h ≤ countGe a_top h + b_top.length - 1 ∧
        r < countGe a_top h ∧ countGe a_top h ≤ w_star ∧ r < b_top.length ∧ b_top.length ≤ w_star := by
      intro h hh
      have hhI := (Finset.mem_filter.mp hh).1
      have hhT := (Finset.mem_filter.mp hh).2
      have hle_max : layerW F h ≤ max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1)) := by
        rcases hC_not_T h hhI with h1 | h2; exact h1; omega
      have hca : layerW F h ≤ countGe a_top h + b_top.length - 1 := by
        have := ns_countGe_antitone a_top (show 2 ≤ h - 1 by have := (Finset.mem_Icc.mp hhI).1; omega)
        omega
      have htr := htrap_pair h (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hhI).1; omega,
        (Finset.mem_Icc.mp hhI).2⟩) (by omega)
      have hltD : h ≤ D - 1 := by
        by_contra hge; have hEq : h = D := by have := (Finset.mem_Icc.mp hhI).2; omega
        subst hEq; omega
      exact ⟨hltD, hca, htr⟩
    obtain ⟨h₀, hh₀_mem⟩ := hTne
    have hp₀ := hT_props h₀ hh₀_mem
    have hh₀I := (Finset.mem_filter.mp hh₀_mem).1
    have hh₀T := (Finset.mem_filter.mp hh₀_mem).2
    by_cases hs_le_w : a_top.length ≤ w_star
    · exact gap3_leaf2_1_in_T hD hF_val hell hmem haD hG hnu_ab hK hnuK hWtop hG_lb
        hs_le_w hp₀.2.2.2.2.1 hp₀.2.2.2.2.2 (le_of_eq hW1_eq) hW2_max hWh_ub hChit
    · push Not at hs_le_w
      by_cases hs_le_D1 : a_top.length ≤ Δ + 1
      · exact gap3_caseII_k0_single_K_2notT_s_le hD hF_val hell hmem haD hG hnu_ab hK hnuK hHdeg hWtop hG_lb
          hs_le_w hp₀.2.2.2.2.1 hp₀.2.2.2.2.2 (Finset.mem_Icc.mp hh₀I).1 hp₀.1 hp₀.2.2.2.1 (by omega)
          hs_le_D1 (le_of_eq hW1_eq) hW2_max hWh_ub
      · push Not at hs_le_D1
        have hT_sub : T_set ⊆ Finset.Icc 3 (D - 1) := fun h hh =>
          Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hh).1).1, (hT_props h hh).1⟩
        have hWh_out : ∀ h ∈ Finset.Icc 3 D \ T_set, layerW F h ≤ Δ + (if h ≤ D - 1 then (Us h).card else 0) :=
          fun h hh => hnotT_le_Us h (Finset.mem_sdiff.mp hh).1 (by
            by_contra hgt; push Not at hgt
            exact (Finset.mem_sdiff.mp hh).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hh).1, hgt⟩))
        have hWh_in : ∀ h ∈ T_set, layerW F h ≤ countGe a_top h + b_top.length - 1 := fun h hh => (hT_props h hh).2.1
        have hW2_tau : layerW F 2 ≤ Δ + (Us 3).card + tauK (deleteVertsEdges H (Us 3)) 1 := by
          have h1 := layerW_two_le_tauK1 hF'_val hArr_F'
          have h2 := tauK_one_le_add_deleteVertsEdges H (Us 3)
          omega
        exact gap3_leaf2_2c_5a hD hF_val hell hmem haD hb2 hG hnu_ab hK hnuK hHdeg hWtop hG_lb
          hUs_deg_3Dm1 hUs_e (by omega) hp₀.2.2.2.2.1 hp₀.2.2.2.2.2 (le_of_eq hW1_eq) hW2_max
          hW2_tau hT_sub hWh_out hWh_in

/-- A trapped C-hit is attained at the blue endpoint. Choose the largest such shift
to bound all these rows using the same pair of sequences. -/
private lemma leaf2_branch_ChitT_nonempty
    {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)} (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d x₀ : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hx₀S : x₀ ∈ S)
    (hG : ArrowsFam G (shiftFam n m d S 0)) (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    {a_top b_top : List ℕ} (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (ha_eq : a_top = n.drop x₀) (hb_eq : b_top = m.drop (d - x₀))
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    (hcaD1 : countGe a_top D = 1) (hcb2 : countGe b_top 2 = 1) (hbt_ge2 : 2 ≤ b_top.length)
    (hnu_ab : matchingNum G ≤ a_top.length + b_top.length - 2)
    (hW1_eq : layerW (shiftFam n m d S 0) 1 = a_top.length + b_top.length - 1)
    (hW2_max : layerW (shiftFam n m d S 0) 2 ≤ max (countGe a_top 2 + b_top.length - 1) a_top.length)
    {K_star X : Finset (Fin N)} (hK : OddDegDComp G D K_star)
    (hnuK : matchingNum (inducedOn G K_star) = K_star.card / 2)
    (hHdeg : ∀ v : Fin N, (deleteVertsEdges (delIntEdges G K_star) X).degree v ≤ D - 1)
    (hG_lb : D * (K_star.card / 2 + X.card) + (D - bdryDef G D K_star) / 2 +
      (deleteVertsEdges (delIntEdges G K_star) X).edgeSet.ncard ≤ G.edgeSet.ncard)
    (hWtop : layerW (shiftFam n m d S 0) (D + 1) ≤ (D - bdryDef G D K_star) / 2)
    (hW1' : layerW (shiftFam n m d S 0) (D + 1) ≤ 1)
    (hArr_F' : ArrowsFam (deleteVertsEdges (delIntEdges G K_star) X)
      (shiftFam n m (d + (K_star.card / 2 + X.card)) (finsetAdd S (achievableSet [K_star] X)) 0))
    {Us : ℕ → Finset (Fin N)}
    (hUs_mono : ∀ h ∈ Finset.Icc 3 (D - 1), Us (h + 1) ⊆ Us h)
    (hUs_deg_3D : ∀ h ∈ Finset.Icc 3 D, ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (if h ≤ D - 1 then Us h else ∅)).degree w ≤ h - 1)
    (hUs_e : 2 * (Us 3).card + (∑ h ∈ Finset.Icc 3 (D - 1), (Us h).card) +
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us 3)).edgeSet.ncard ≤
      (deleteVertsEdges (delIntEdges G K_star) X).edgeSet.ncard)
    (hc2_le_Δ : countGe a_top 2 ≤ K_star.card / 2 + X.card)
    (hX_pos : 0 < X.card)
    (hChitT : ∃ h ∈ Finset.Icc 3 D,
      max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1)) < layerW (shiftFam n m d S 0) h ∧
      (K_star.card / 2 + X.card) +
        layerW (shiftFam n m (d + (K_star.card / 2 + X.card)) (finsetAdd S (achievableSet [K_star] X)) 0) h <
        layerW (shiftFam n m d S 0) h) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  set F := shiftFam n m d S 0
  set w_star := K_star.card / 2
  set r := X.card
  set Δ := w_star + r
  set H := deleteVertsEdges (delIntEdges G K_star) X
  set F' := shiftFam n m (d + Δ) (finsetAdd S (achievableSet [K_star] X)) 0
  have hF_val : IsValidFam F := isValidFam_shiftFam hn hm d S 0
  have hb_val : IsValidSeq b_top := (hF_val _ hmem).2
  have hu1_of_ChitT : ∀ h ∈ Finset.Icc 3 D,
      max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1)) < layerW F h →
      Δ + layerW F' h < layerW F h →
      ∃ x ∈ S, x₀ < x ∧ (n.drop x, m.drop (d - x)) ∈ F ∧
        (n.drop x).length ≤ w_star ∧ 1 ≤ countGe (m.drop (d - x)) h ∧
        layerW F h ≤ (n.drop x).length + countGe (m.drop (d - x)) h - 1 := by
    intro h hh hCh hTh
    rcases shiftFam_layerW_h_cases hn hm hS hx₀S ha_eq hb_eq hb_val hb2 hcb2 (Finset.mem_Icc.mp hh).1 with
      h1 | h2 | h3
    · change layerW F h ≤ _ at h1; omega
    · rcases h2 with ⟨x, hxS, hlt, hmem_x, hcb_pos, hWle⟩
      change layerW F h ≤ _ at hWle
      have hax_le : (n.drop x).length ≤ w_star := by
        have hax_pos : 1 ≤ (n.drop x).length := isValidSeq_length_pos (hF_val _ hmem_x).1
        have htr := single_K_trapped_bounds (K_star := K_star) (X := X) hax_pos hcb_pos (by omega)
          (fun y hyA hya hyb => by
            have hc1 : countGe (n.drop x) 1 = (n.drop x).length := ns_countGe_one_eq_length (hF_val _ hmem_x).1
            have hdrop := sub3_layerW_drop_of_achievable hn hm hS hmem_x (h := h) (u := 1) (v := h)
              (by have := (Finset.mem_Icc.mp hh).1; omega) le_rfl (by have := (Finset.mem_Icc.mp hh).1; omega)
              (by omega) hyA (by rw [hc1]; exact hya) hyb
            rw [hc1] at hdrop
            change (n.drop x).length + countGe (m.drop (d - x)) h - 1 ≤ Δ + layerW F' h at hdrop
            omega)
        exact htr.2.1
      exact ⟨x, hxS, hlt, hmem_x, hax_le, hcb_pos, hWle⟩
    · exfalso
      rcases h3 with ⟨x, hxS, u, v, hlt, hmem_x, hu2, hv3, _, hca_pos, _, hWle⟩
      change layerW F h ≤ _ at hWle
      have hant := shiftFam_gt_x0_antitone hn hm (hS x₀ hx₀S) (hS x hxS) hlt ha_eq hb_eq hb_val hb2 hcb2
        (isValidSeq_length_pos (hF_val _ hmem_x).1)
      have hcb_le := hant.2.1 v hv3
      have hca_x : countGe (n.drop x) u = countGe n u - x := ns_countGe_drop_antitone hn.2.2 x u
      have hca_t : countGe a_top u = countGe n u - x₀ := by rw [ha_eq]; exact ns_countGe_drop_antitone hn.2.2 x₀ u
      have hca_u2 : countGe a_top u ≤ countGe a_top 2 := ns_countGe_antitone a_top hu2
      omega
  let S_u1 := S.filter (fun x => x₀ < x ∧ (n.drop x, m.drop (d - x)) ∈ F ∧ (n.drop x).length ≤ w_star)
  have hSu1_ne : S_u1.Nonempty := by
    rcases hChitT with ⟨h₀, hh₀I, hh₀C, hh₀T⟩
    rcases hu1_of_ChitT h₀ hh₀I hh₀C hh₀T with ⟨x, hxS, hlt, hmem_x, hax_le, _, _⟩
    exact ⟨x, Finset.mem_filter.mpr ⟨hxS, hlt, hmem_x, hax_le⟩⟩
  obtain ⟨x_star, hx_mem, hx_max⟩ := Finset.exists_max_image S_u1 id hSu1_ne
  have hx_S : x_star ∈ S := (Finset.mem_filter.mp hx_mem).1
  have hx_gt : x₀ < x_star := (Finset.mem_filter.mp hx_mem).2.1
  have hmem_x : (n.drop x_star, m.drop (d - x_star)) ∈ F := (Finset.mem_filter.mp hx_mem).2.2.1
  have hax_le : (n.drop x_star).length ≤ w_star := (Finset.mem_filter.mp hx_mem).2.2.2
  set a_x := n.drop x_star
  set b_x := m.drop (d - x_star)
  have hax_val := (hF_val _ hmem_x).1
  have hbx_val := (hF_val _ hmem_x).2
  have hant_x := shiftFam_gt_x0_antitone hn hm (hS x₀ hx₀S) (hS x_star hx_S) hx_gt ha_eq hb_eq hb_val hb2 hcb2
    (isValidSeq_length_pos hax_val)
  have hbx_len : a_x.length + b_x.length = a_top.length + b_top.length := by
    have h1 : a_x.length + (x_star - x₀) = a_top.length := hant_x.2.2.1
    have h2 : b_x.length = b_top.length + (x_star - x₀) := hant_x.2.2.2
    omega
  have hcbx2 : countGe b_x 2 = (a_top.length - a_x.length) + 1 := by
    have h1 : countGe b_x 2 = (x_star - x₀) + 1 := hant_x.1
    have h2 : a_x.length + (x_star - x₀) = a_top.length := hant_x.2.2.1
    omega
  have hbx_leD (i : Fin b_x.length) : b_x[i] ≤ D :=
    (isValidSeq_antitone hbx_val (show (⟨0, isValidSeq_length_pos hbx_val⟩ : Fin b_x.length) ≤ i
      from Fin.mk_le_mk.mpr (Nat.zero_le _))).trans
        (head_le_of_arrows_deg_le hax_val hbx_val hdeg (hG _ hmem_x)).2
  let C_T := (Finset.Icc 3 D).filter (fun h =>
    Δ < a_x.length + countGe b_x h - 1 ∧ layerW F h ≤ a_x.length + countGe b_x h - 1)
  have hCT_sub : C_T ⊆ Finset.Icc 3 D := Finset.filter_subset ..
  have hCT_gt : ∀ h ∈ C_T, Δ < a_x.length + countGe b_x h - 1 := fun h hh => (Finset.mem_filter.mp hh).2.1
  have hWh_in : ∀ h ∈ C_T, layerW F h ≤ a_x.length + countGe b_x h - 1 := fun h hh => (Finset.mem_filter.mp hh).2.2
  have hx_max' : ∀ y ∈ S, x₀ < y → (n.drop y, m.drop (d - y)) ∈ F → (n.drop y).length ≤ w_star → y ≤ x_star :=
    fun y hyS hlt hmy hlen => hx_max y (Finset.mem_filter.mpr ⟨hyS, hlt, hmy, hlen⟩)
  have hCT_ne : C_T.Nonempty := by
    rcases hChitT with ⟨h₀, hh₀I, hh₀C, hh₀T⟩
    rcases hu1_of_ChitT h₀ hh₀I hh₀C hh₀T with ⟨x, hxS, hlt, hmem_x', _, hcb_pos, hWle⟩
    have hEq := (u1_le_xstar_sum_eq hn hm hS hx_S hxS hmem_x hmem_x' hax_le hx_max' hlt hcb_pos).2.2
    change (n.drop x).length + countGe (m.drop (d - x)) h₀ = a_x.length + countGe b_x h₀ at hEq
    exact ⟨h₀, Finset.mem_filter.mpr ⟨hh₀I, by omega, by omega⟩⟩
  by_cases hW2_tau : layerW F 2 ≤ Δ + (Us 3).card + tauK (deleteVertsEdges H (Us 3)) 1
  · by_cases hWh_out : ∀ h ∈ Finset.Icc 3 D \ C_T,
        layerW F h ≤ Δ + (if h ≤ D - 1 then (Us h).card else 0)
    · by_cases hcase1A : a_x.length - 1 ≤ r + (Us 3).card + matchingNum (deleteVertsEdges H (Us 3))
      · exact gap3_leaf2_u1_case1_and_A hD hF_val hell hG hK hUs_deg_3D hUs_e hG_lb hWtop
          hmem_x hbx_leD hax_le (by omega) hW2_tau hCT_sub hWh_out hWh_in hcase1A
      · push Not at hcase1A
        by_cases h3_in_CT : 3 ∈ C_T
        · by_cases hWD_char : layerW F D ≤ max (max b_top.length (countGe a_top 3))
              (if countGe b_x D = 0 then 0 else a_x.length + countGe b_x D - 1)
          · exact gap3_leaf2_u1_caseB_of_pos hD hF_val hell hG hK hHdeg hUs_deg_3D hUs_e hG_lb hWtop
              hmem hmem_x haD hb2 hbx_leD hbt_ge2 hax_le hbx_len hcbx2
              hW1_eq.le hW2_tau hCT_sub h3_in_CT hCT_gt hWh_out hWh_in hWD_char hcase1A hX_pos
          · exact gap3_leaf2_sub3d hD hn hm hS hx₀S hx_S hG hell hmem hmem_x ha_eq hb_eq
              haD hb2 hcaD1 hcb2 hbt_ge2 hW1_eq hW2_max hK hG_lb hWtop hUs_deg_3D hUs_e
              hc2_le_Δ hax_le hx_max' hbx_len hcbx2 hbx_leD hCT_sub h3_in_CT hCT_gt hWh_out hWh_in
              hW2_tau hcase1A hWD_char
        · exact gap3_leaf2_sub3c hD hn hm hS hx₀S hx_S hG hell hmem hmem_x ha_eq hb_eq
            hb2 hcb2 hbt_ge2 hW1_eq hK hG_lb hWtop hUs_deg_3D hUs_e hc2_le_Δ hax_le hx_max'
            hbx_len hcbx2 hbx_leD rfl hW2_tau hWh_out hcase1A hCT_ne h3_in_CT
    · exact gap3_leaf2_sub3b hD hn hm hS hx₀S hx_S hG hell hmem hmem_x ha_eq hb_eq
        haD hb2 hcaD1 hcb2 hbt_ge2 hnu_ab hW1_eq hW2_max hK hnuK hHdeg hG_lb hWtop hW1' hArr_F'
        hUs_mono hUs_deg_3D hUs_e hc2_le_Δ hax_le hx_max' hbx_len hcbx2 hbx_leD hChitT hW2_tau hWh_out
  · push Not at hW2_tau
    exact gap3_leaf2_sub3a hD hn hm hS hx₀S hx_S hG hell hmem hmem_x ha_eq hb_eq
      haD hb2 hcaD1 hcb2 hbt_ge2 hnu_ab hW1_eq hW2_max hK hnuK hG_lb hWtop hW1' hArr_F'
      hUs_deg_3D hUs_e hax_le hx_max' hbx_len hcbx2 hbx_leD hChitT hW2_tau

/-- A nonempty extraction set and a red count within the singleton shift suffice
for the edge bound in the width-one C-hit case. -/
theorem singleton_small_red_independent_certificate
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
    (hnuK : matchingNum (inducedOn G K_star) = K_star.card / 2)
    (hHdeg : ∀ v : Fin N, (deleteVertsEdges (delIntEdges G K_star) X).degree v ≤ D - 1)
    (hG_lb : D * (K_star.card / 2 + X.card) + (D - bdryDef G D K_star) / 2 +
      (deleteVertsEdges (delIntEdges G K_star) X).edgeSet.ncard ≤ G.edgeSet.ncard)
    (hWtop : layerW (shiftFam n m d S 0) (D + 1) ≤ (D - bdryDef G D K_star) / 2)
    (hW1' : layerW (shiftFam n m d S 0) (D + 1) ≤ 1)
    (hsmall_c2 : countGe a_top 2 ≤ K_star.card / 2 + X.card)
    (hChit : ∃ h ∈ Finset.Icc 3 D, max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1)) <
      layerW (shiftFam n m d S 0) h) (hX_pos : 0 < X.card) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  set F := shiftFam n m d S 0
  set w_star := K_star.card / 2
  set r := X.card
  set Δ := w_star + r
  set H := deleteVertsEdges (delIntEdges G K_star) X
  set F' := shiftFam n m (d + Δ) (finsetAdd S (achievableSet [K_star] X)) 0
  have hF_val : IsValidFam F := isValidFam_shiftFam hn hm d S 0
  have ha_val : IsValidSeq a_top := (hF_val _ hmem).1
  have hb_val : IsValidSeq b_top := (hF_val _ hmem).2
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
  change layerW F (D + 1) ≤ 1 at hW1'
  have ha_pos : 0 < countGe a_top D := (getElem_ge_iff_lt_countGe ha_val.2.2 (isValidSeq_length_pos ha_val) D).mp haD.ge
  have hb_pos : 0 < countGe b_top 2 := (getElem_ge_iff_lt_countGe hb_val.2.2 (isValidSeq_length_pos hb_val) 2).mp hb2.ge
  have hcaD1 : countGe a_top D = 1 := by omega
  have hcb2 : countGe b_top 2 = 1 := by omega
  have hW2_max : layerW F 2 ≤ max (countGe a_top 2 + b_top.length - 1) a_top.length := by
    rw [hW2_eq, hcb2]; simp only [Nat.add_sub_cancel]; exact le_rfl
  have hlen : lenFam F ≤ layerW F 1 := by
    refine Finset.sup_le fun ⟨a, b⟩ hab => ?_
    obtain ⟨ha, hb⟩ := hF_val _ hab
    simpa only [ns_countGe_one_eq_length ha, ns_countGe_one_eq_length hb] using
      (layerW_ge_countGe_add_of_mem hF_val hab (h := 1) (u := 1) (v := 1) le_rfl
        (by rw [ns_countGe_one_eq_length ha]; exact isValidSeq_length_pos ha)
        (by rw [ns_countGe_one_eq_length hb]; exact isValidSeq_length_pos hb))
  have hnu_ab : matchingNum G ≤ a_top.length + b_top.length - 2 := by omega
  have hbt_ge2 : 2 ≤ b_top.length := by
    obtain ⟨k, hk, hkb, _⟩ := cpw_of_arrows_lt_len (by omega : 3 ≤ D) G hdeg hb_val ha_val
      (arrows_symm (hG _ hmem)) (by simpa only [Nat.add_comm b_top.length] using hnu_ab)
    omega
  have hArr_F' : ArrowsFam H F' := by
    have h1 := arrowsFam_shiftFam_of_oddDegD_extract hn hm hS hG [K_star]
      (List.nodup_singleton _) (List.pairwise_singleton ..) X
    simpa [List.map_cons, List.map_nil, hw_eq, delIntEdgesList, F', Δ, H] using h1
  have hWh_ub : ∀ h ∈ Finset.Icc 3 D,
      layerW F h ≤ max (max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1))) (a_top.length - 1) := by
    intro h hh
    simpa only [hcb2, Nat.add_sub_cancel] using hlayers.2.2.1 h hh
  by_cases hT0 : ∀ h ∈ Finset.Icc 1 D, layerW F h ≤ Δ + layerW F' h
  · exact gap3_leaf2_T_empty hD hn hm hS hG hell hIH hK hG_lb hWtop hT0
  by_cases h1T : Δ + layerW F' 1 < layerW F 1
  · have ha_pos : 1 ≤ a_top.length := isValidSeq_length_pos ha_val
    have hb_pos : 1 ≤ b_top.length := isValidSeq_length_pos hb_val
    have htr1 := single_K_trapped_bounds (K_star := K_star) (X := X)
      ha_pos hb_pos (by omega) (fun y hyA hya hyb => by
        have hc1a : countGe a_top 1 = a_top.length := ns_countGe_one_eq_length ha_val
        have hc1b : countGe b_top 1 = b_top.length := ns_countGe_one_eq_length hb_val
        have hdrop := sub3_layerW_drop_of_achievable hn hm hS hmem (h := 1) (u := 1) (v := 1)
          le_rfl le_rfl le_rfl (by omega) hyA (by rw [hc1a]; exact hya) (by rw [hc1b]; exact hyb)
        rw [hc1a, hc1b] at hdrop
        change a_top.length + b_top.length - 1 ≤ Δ + layerW F' 1 at hdrop; omega)
    exact gap3_leaf2_1_in_T hD hF_val hell hmem haD hG hnu_ab hK hnuK hWtop hG_lb
      htr1.2.1 htr1.2.2.1 htr1.2.2.2 (le_of_eq hW1_eq) hW2_max hWh_ub hChit
  push Not at h1T
  change countGe a_top 2 ≤ Δ at hsmall_c2
  obtain ⟨Us, _, _, hUs_mono, hUs_deg_raw, hUs_e⟩ :=
    greedy_peel_downwards H (h_min := 3) (d_hi := D - 1) (by omega) (by omega) hHdeg
  have hUs_deg_3D : ∀ h ∈ Finset.Icc 3 D, ∀ w : Fin N,
      (deleteVertsEdges H (if h ≤ D - 1 then Us h else ∅)).degree w ≤ h - 1 := by
    intro h hh w
    by_cases hD1 : h ≤ D - 1
    · rw [if_pos hD1]
      exact hUs_deg_raw h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, by omega⟩) w
    · rw [if_neg hD1]
      have hEqD : h = D := by have := (Finset.mem_Icc.mp hh).2; omega
      rw [hEqD, deleteVertsEdges_empty]; exact hHdeg w
  have hUs_deg_3Dm1 : ∀ h ∈ Finset.Icc 3 (D - 1), ∀ v : Fin N,
      (deleteVertsEdges H (Us h)).degree v ≤ h - 1 := fun h hh v =>
    hUs_deg_raw h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; omega⟩) v
  have hnotT_le_Us : ∀ h ∈ Finset.Icc 3 D, layerW F h ≤ Δ + layerW F' h →
      layerW F h ≤ Δ + (if h ≤ D - 1 then (Us h).card else 0) := by
    intro h hh hleF'
    have hdic := layerW_F'_dichotomy hn hm hS hArr_F' hx₀S hb_val ha_eq hb_eq hb2 hcb2
      (Finset.mem_Icc.mp hh).1 (hUs_deg_3D h hh)
    dsimp only at hdic
    have hc_hm1 : countGe a_top (h - 1) ≤ countGe a_top 2 := ns_countGe_antitone a_top (by have := (Finset.mem_Icc.mp hh).1; omega)
    rcases hdic with h1 | h2
    · change layerW F' h ≤ (if h ≤ D - 1 then Us h else ∅).card at h1
      by_cases hD1 : h ≤ D - 1
      · rw [if_pos hD1] at h1 ⊢; omega
      · rw [if_neg hD1] at h1 ⊢; simp at h1; omega
    · change Δ + layerW F' h ≤ max (countGe a_top (h - 1)) (countGe a_top 2 - 1) at h2
      omega
  by_cases hChitT : ∃ h ∈ Finset.Icc 3 D,
      max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1)) < layerW F h ∧
      Δ + layerW F' h < layerW F h
  · exact leaf2_branch_ChitT_nonempty hD hdeg hn hm hS hx₀S hG hell hmem ha_eq hb_eq
      haD hb2 hcaD1 hcb2 hbt_ge2 hnu_ab hW1_eq hW2_max hK hnuK hHdeg hG_lb hWtop hW1' hArr_F'
      hUs_mono hUs_deg_3D hUs_e hsmall_c2 hX_pos hChitT
  · push Not at hChitT
    have hC_not_T : ∀ h ∈ Finset.Icc 3 D,
        layerW F h ≤ max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1)) ∨
        layerW F h ≤ Δ + layerW F' h := fun h hh => by
      by_cases hC : max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1)) < layerW F h
      · exact Or.inr (hChitT h hh hC)
      · exact Or.inl (by omega)
    push Not at hT0
    exact leaf2_branch_ChitT_empty hD hn hm hS hx₀S hG hell hmem ha_eq hb_eq
      haD hb2 hcaD1 hcb2 hnu_ab hW1_eq hW2_max hWh_ub hChit hK hnuK hHdeg hG_lb hWtop
      hArr_F' hUs_deg_3Dm1 hUs_e hnotT_le_Us hT0 h1T hsmall_c2 hC_not_T

end Erdos561
