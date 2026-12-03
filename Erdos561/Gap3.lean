module

public import Erdos561.Gap3.Core.ShiftFamK0
public import Erdos561.Gap3.Core.Gap3CaseIK0
public import Erdos561.Gap3.Core.Gap3CaseIISub12Main
public import Erdos561.Gap3.Core.Gap3CaseIIC2inT
public import Erdos561.Gap3.Leaf2
public import Erdos561.Gap3.Leaf3

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

private lemma layerW_one_drop_of_hit {N : ℕ} {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
    {d : ℕ} {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d)
    {a b : List ℕ} (hmem : (a, b) ∈ shiftFam n m d S 0)
    (hW1 : layerW (shiftFam n m d S 0) 1 ≤ a.length + b.length - 1)
    {K_star X : Finset (Fin N)}
    {y : ℕ} (hyA : y ∈ achievableSet [K_star] X)
    (hy_lt_a : y < a.length) (hy_lt_b : (K_star.card / 2 + X.card) - y < b.length) :
    layerW (shiftFam n m d S 0) 1 ≤ (K_star.card / 2 + X.card) +
      layerW (shiftFam n m (d + (K_star.card / 2 + X.card))
        (finsetAdd S (achievableSet [K_star] X)) 0) 1 := by
  have hF := isValidFam_shiftFam hn hm d S 0
  have hc1 : countGe a 1 = a.length := ns_countGe_one_eq_length (hF _ hmem).1
  have hc2 : countGe b 1 = b.length := ns_countGe_one_eq_length (hF _ hmem).2
  have h := leaf2_layerW_drop_of_achievable_split hn hm hS hmem (h := 1) (u := 1) (v := 1)
    le_rfl le_rfl le_rfl le_rfl hyA (hc1.symm ▸ hy_lt_a) (hc2.symm ▸ hy_lt_b)
  rw [hc1, hc2] at h; omega

set_option maxHeartbeats 400000 in
/-- The non-shift edge bound for a shift family with `k = 0`. -/
theorem gap3_nonshift_k0
    {N D : ℕ} (hD : 3 ≤ D) {G : SimpleGraph (Fin N)}
    (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ}
    {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hnu : matchingNum G ≤ lenFam (shiftFam n m d S 0) - 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    (a_top b_top : List ℕ) (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    (hW_cg : layerW (shiftFam n m d S 0) (D + 1) ≤ countGe a_top D + countGe b_top 2 - 1)
    (hW_tau : layerW (shiftFam n m d S 0) (D + 1) ≤ tauAB G 1 (D - 1)) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  set F := shiftFam n m d S 0
  have hF_val := isValidFam_shiftFam hn hm d S 0
  have hW_pos : 1 ≤ layerW F (D + 1) := by
    have h1 : 1 ≤ a_top.length := isValidSeq_length_pos (hF_val _ hmem).1
    have h2 : 1 ≤ b_top.length := isValidSeq_length_pos (hF_val _ hmem).2
    have hle : a_top.length + b_top.length - 1 ≤ lenFam F :=
      Finset.le_sup (f := fun r : List ℕ × List ℕ => r.1.length + r.2.length - 1) hmem
    unfold layerW
    exact Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by omega⟩⟩
  obtain ⟨Ks, hnd, hdisj, hKne, hcomp, hnuK, he_del, _, he_tau, hNoSixTau⟩ :=
    exists_vd_small_comps_nu_no_six hD hdeg (le_trans hW_pos hW_tau)
  obtain ⟨X, hHdeg, _, he_X⟩ := greedy_deg_extract (delIntEdgesList G Ks) D (by omega)
  have hcredit := (Nat.mul_le_mul_left D hW_tau).trans he_tau
  change D * layerW F (D + 1) ≤ 2 * prefixCredit G D Ks at hcredit
  by_cases hbudget : ExtractionTrapBudget G D n m d S Ks X
  · have hw := Nat.mul_le_mul_right (layerW F (D + 1)) (show 2 ≤ D by omega)
    exact extraction_close_of_trap_budget hD hn hm hS hG hell hIH hnd hdisj hcomp he_X he_del
      hW_pos (by change layerW F (D + 1) ≤ prefixCredit G D Ks; omega) hbudget
  by_cases reserve : HasComponentReserve G D (layerW F (D+1)) Ks
  · exact shiftFam_close_of_reserved_components hD hdeg hn hm hS hG hell hIH hnd hdisj hcomp reserve
  obtain ⟨X, hHdeg, _, he_X⟩ := greedy_deg_extract (delIntEdgesList G Ks) D (by omega)
  by_cases hshift : (∀ K ∈ Ks, K.card / 2 ≤ X.card + 1) ∨
      (∃ K₁ ∈ Ks, 2 * (K₁.card / 2) ≤ (Ks.map (fun K => K.card / 2)).sum + X.card + 1 ∧
        ∀ K ∈ Ks, K ≠ K₁ → K.card / 2 ≤ X.card + 1)
  · exact shiftFam_vd_shift_close_le hD hn hm hS hG hell hIH hW_tau
      Ks hnd hdisj hKne hcomp he_del he_tau X he_X hshift
  ·
    by_cases hno_hit : ∀ y ∈ achievableSet Ks X, y < a_top.length →
        ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) - y < b_top.length → False
    · exact gap3_caseI_k0 hD hdeg hn hm hS hG hell hnu hIH a_top b_top hmem haD hb2
        hW_cg hW_tau Ks hnd hdisj hcomp hnuK he_del he_tau X he_X hno_hit
    ·
      by_cases hK2 : 2 ≤ Ks.length
      · exact gap3_leaf3_close hD hdeg hn hm hS hG hell hnu hIH a_top b_top hmem haD hb2
          Ks hnd hdisj hK2 hcomp hnuK he_del hcredit X hHdeg he_X hno_hit (by
            rintro ⟨h6,hq,hW,hs⟩
            exact hNoSixTau ⟨h6, hW.ge.trans hW_tau, hq, hs⟩)
      ·
        clear hNoSixTau
        have hlen1 : Ks.length = 1 := by
          cases Ks with
          | nil => exact absurd rfl hKne
          | cons _ t => simp at hK2 ⊢; omega
        obtain ⟨K_star, rfl⟩ := List.length_eq_one_iff.mp hlen1
        have hK : OddDegDComp G D K_star := hcomp K_star (List.mem_cons_self ..)
        have hnuK1 : matchingNum (inducedOn G K_star) = K_star.card / 2 := by
          have h1 := hnuK K_star (List.mem_cons_self ..)
          have hodd := oddDegDComp_card_eq hK; omega
        have hdel1 : delIntEdgesList G [K_star] = delIntEdges G K_star := by simp [delIntEdgesList]
        rw [hdel1] at hHdeg he_X he_del
        have hodd := oddDegDComp_card_eq hK
        have hw_eq : (K_star.card - 1) / 2 = K_star.card / 2 := by omega
        have he_tau1 : D * layerW F (D + 1) ≤ 2 * ((D - bdryDef G D K_star) / 2) := by
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at he_tau
          exact le_trans (Nat.mul_le_mul_left D hW_tau) he_tau
        -- A positive top width forces the singleton boundary defect to vanish and D to be even.
        have hb0 : bdryDef G D K_star = 0 := by
          have hmul : D * 1 ≤ D * layerW F (D + 1) := Nat.mul_le_mul_left D hW_pos
          omega
        have hD_even2 : 2 * (D / 2) = D := by
          have hmul : D * 1 ≤ D * layerW F (D + 1) := Nat.mul_le_mul_left D hW_pos
          omega
        have hr_lt_w : X.card + 2 ≤ K_star.card / 2 := by
          by_contra hle; push Not at hle
          apply hshift
          left; intro K hKm; rw [List.mem_singleton.mp hKm]; omega
        have hD4 : 4 ≤ D := by omega
        have hWtop_le : layerW F (D + 1) ≤ (D - bdryDef G D K_star) / 2 := by
          have h3 : 3 * layerW F (D + 1) ≤ D * layerW F (D + 1) := Nat.mul_le_mul_right _ hD
          omega
        have hG_lb : D * (K_star.card / 2 + X.card) + (D - bdryDef G D K_star) / 2 +
            (deleteVertsEdges (delIntEdges G K_star) X).edgeSet.ncard ≤ G.edgeSet.ncard := by
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hw_eq] at he_del
          have hmul : D * (K_star.card / 2 + X.card) = D * (K_star.card / 2) + D * X.card := Nat.mul_add ..
          omega
        set Δ := K_star.card / 2 + X.card
        set F' := shiftFam n m (d + Δ) (finsetAdd S (achievableSet [K_star] X)) 0
        by_cases hT0 : ∀ h ∈ Finset.Icc 1 D, layerW F h ≤ Δ + layerW F' h
        · exact gap3_case0_close hD hn hm hS hG hell hIH [K_star] hnd hdisj hKne hcomp X
            (by rw [hdel1]; exact he_X)
            (by simpa using hWtop_le)
            (by simpa [List.map_cons, List.map_nil, hw_eq] using hT0)
        · -- An achievable split keeps layer one out of the trapped set.
          have hlayers := shiftFam_layerW_upper_k0 hD hn hm hS hmem haD hb2
          have hW1_eq : layerW F 1 = a_top.length + b_top.length - 1 := hlayers.1
          have hW2_eq : layerW F 2 = max (countGe a_top 2 + b_top.length - 1) (a_top.length + countGe b_top 2 - 1) := hlayers.2.1
          have hWh_ub := hlayers.2.2.1
          have hWtop_lb := hlayers.2.2.2
          have h1_drop : layerW F 1 ≤ Δ + layerW F' 1 := by
            push Not at hno_hit
            obtain ⟨y, hyA, hya, hyb⟩ := hno_hit
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hw_eq] at hyb
            exact layerW_one_drop_of_hit hn hm hS hmem (by omega) hyA hya hyb.1
          have hnu_ab : matchingNum G ≤ a_top.length + b_top.length - 2 := by
            have hlen : lenFam F ≤ layerW F 1 := by
              refine Finset.sup_le fun ⟨a, b⟩ hab => ?_
              obtain ⟨ha, hb⟩ := hF_val _ hab
              simpa only [ns_countGe_one_eq_length ha, ns_countGe_one_eq_length hb] using
                (layerW_ge_countGe_add_of_mem hF_val hab (h := 1) (u := 1) (v := 1) le_rfl
                  (by rw [ns_countGe_one_eq_length ha]; exact isValidSeq_length_pos ha)
                  (by rw [ns_countGe_one_eq_length hb]; exact isValidSeq_length_pos hb))
            omega
          have hW1' : layerW F (D + 1) ≤ 1 := by
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at he_tau
            by_contra hgt; push Not at hgt
            have hmul := Nat.mul_le_mul_left D hgt; omega
          have hWtop_lb' : countGe a_top D + countGe b_top 2 - 1 ≤ layerW F (D + 1) := hWtop_lb
          have hcaD1 : countGe a_top D = 1 := by
            have h1 : 1 ≤ countGe a_top D := (getElem_ge_iff_lt_countGe (hF_val _ hmem).1.2.2
              (isValidSeq_length_pos (hF_val _ hmem).1) D).mp (le_of_eq haD.symm)
            have h2 : 1 ≤ countGe b_top 2 := (getElem_ge_iff_lt_countGe (hF_val _ hmem).2.2.2
              (isValidSeq_length_pos (hF_val _ hmem).2) 2).mp (le_of_eq hb2.symm)
            omega
          have hcb2 : countGe b_top 2 = 1 := by
            have h2 : 1 ≤ countGe b_top 2 := (getElem_ge_iff_lt_countGe (hF_val _ hmem).2.2.2
              (isValidSeq_length_pos (hF_val _ hmem).2) 2).mp (le_of_eq hb2.symm)
            omega
          have hArr_F' : ArrowsFam (deleteVertsEdges (delIntEdges G K_star) X) F' := by
            have h1 := arrowsFam_shiftFam_of_oddDegD_extract hn hm hS hG [K_star] hnd hdisj X
            simpa [List.map_cons, List.map_nil, hw_eq, hdel1, F', Δ] using h1
          have hmem_x0 : ∃ x₀ ∈ S, a_top = n.drop x₀ ∧ b_top = m.drop (d - x₀) := by
            rcases mem_shiftFam_iff.mp hmem with ⟨_, x₀, hx₀S, c₀, hc₀, ha_eq, hb_eq⟩
            have hc₀z : c₀ = 0 := by omega
            subst hc₀z
            rw [dropSeqIter_zero (fun z hz => hn.2.1 z (List.mem_of_mem_drop hz))] at ha_eq
            rw [Nat.sub_zero, dropSeqIter_zero (fun z hz => hm.2.1 z (List.mem_of_mem_drop hz))] at hb_eq
            exact ⟨x₀, hx₀S, ha_eq, hb_eq⟩
          obtain ⟨x₀, hx₀S, ha_eq, hb_eq⟩ := hmem_x0
          have htrap_pair : ∀ h ∈ Finset.Icc 2 D,
              Δ + layerW F' h < countGe a_top h + b_top.length - 1 →
              X.card < countGe a_top h ∧ countGe a_top h ≤ K_star.card / 2 ∧
              X.card < b_top.length ∧ b_top.length ≤ K_star.card / 2 := fun h hh hgt => by
            have hhI := Finset.mem_Icc.mp hh
            have hca_pos : 1 ≤ countGe a_top h := by
              have := ns_countGe_antitone a_top hhI.2; omega
            have hcb_pos : 1 ≤ b_top.length := isValidSeq_length_pos (hF_val _ hmem).2
            refine single_K_trapped_bounds hca_pos hcb_pos (by omega) (fun y hyA hya hyb => ?_)
            have hdrop := leaf2_layerW_drop_of_achievable_split hn hm hS hmem (h := h) (u := h) (v := 1)
              (by omega) (by omega) (by omega) (by omega) hyA hya
              (by rw [ns_countGe_one_eq_length (hF_val _ hmem).2]; exact hyb)
            rw [ns_countGe_one_eq_length (hF_val _ hmem).2] at hdrop
            change countGe a_top h + b_top.length - 1 ≤ Δ + layerW F' h at hdrop
            omega
          have h2_not_trapped :
              layerW F 2 ≤ a_top.length + countGe b_top 2 - 1 → layerW F 2 ≤ Δ + layerW F' 2 := fun hle => by
            by_cases hleΔ : layerW F 2 ≤ Δ
            · omega
            · have hΔ_mem : Δ ∈ achievableSet [K_star] X := leaf2_delta_mem_achievable K_star X
              have hc1 : countGe a_top 1 = a_top.length := ns_countGe_one_eq_length (hF_val _ hmem).1
              have hdrop := leaf2_layerW_drop_of_achievable_split hn hm hS hmem (h := 2) (u := 1) (v := 2)
                (by omega) (by omega) (by omega) (by omega) hΔ_mem
                (by rw [hc1]; omega) (by omega)
              rw [hc1] at hdrop
              change a_top.length + countGe b_top 2 - 1 ≤ Δ + layerW F' 2 at hdrop
              omega
          have hW1' : layerW F (D + 1) ≤ 1 :=
            Nat.le_of_mul_le_mul_left (show D * layerW F (D + 1) ≤ D * 1 by omega) (by omega)
          by_cases hChit : ∃ h ∈ Finset.Icc 3 D,
              max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1)) < layerW F h
          · exact gap3_leaf2_d4_single_K_Chit hD4 hdeg hn hm hS hG hell hnu hIH a_top b_top hmem
              haD hb2 K_star X hK hb0 hD_even2 hr_lt_w hnuK1 hHdeg hG_lb hWtop_le hW1' hChit
          ·
            push Not at hChit
            have hlong : b_top.length ≤ K_star.card / 2 → K_star.card / 2 < a_top.length := by
              intro hb
              push Not at hno_hit
              obtain ⟨y, hy, ha, ht⟩ := hno_hit
              simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hw_eq] at ht
              obtain ⟨ks, hks, t, htX, he⟩ := mem_achievableSet_iff.mp hy
              have hsub : ks ⊆ {K_star} := by simpa using hks
              rcases Finset.subset_singleton_iff.mp hsub with rfl | rfl <;> simp at he <;> omega
            by_cases h2T : Δ + layerW F' 2 < layerW F 2
            · have hW2_le_ca : layerW F 2 ≤ countGe a_top 2 + b_top.length - 1 := by
                by_contra hgt; push Not at hgt
                have h1 := h2_not_trapped (by omega)
                omega
              have htr2 := htrap_pair 2 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) (by omega)
              have hs_gt : K_star.card / 2 < a_top.length := hlong htr2.2.2.2
              exact gap3_caseII_k0_single_K_2inT hD4 hn hm hS hell hx₀S ha_eq hb_eq
                (hF_val _ hmem).1 (hF_val _ hmem).2 haD hcb2 hmem hG hnu_ab
                hK hnuK1 hHdeg hWtop_le hG_lb hArr_F' hs_gt htr2.2.2.1 htr2.2.2.2 htr2.2.1
                (by omega) hW2_le_ca (fun h hh => Or.inl (hChit h hh))
            ·
              push Not at h2T
              set T_set := (Finset.Icc 3 D).filter (fun h => Δ + layerW F' h < layerW F h)
              have hTne : T_set.Nonempty := by
                push Not at hT0; obtain ⟨h, hhI, hhgt⟩ := hT0
                rcases Finset.mem_Icc.mp hhI with ⟨h1, hD'⟩
                have h3 : 3 ≤ h := by
                  by_contra hlt; have : h = 1 ∨ h = 2 := by omega
                  rcases this with rfl | rfl <;> omega
                exact ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h3, hD'⟩, hhgt⟩⟩
              obtain ⟨h₀, hh₀_mem⟩ := hTne
              have hh₀_I := (Finset.mem_filter.mp hh₀_mem).1
              have hh₀_T := (Finset.mem_filter.mp hh₀_mem).2
              have hh₀_ge3 := (Finset.mem_Icc.mp hh₀_I).1
              have hh₀_leD := (Finset.mem_Icc.mp hh₀_I).2
              have hh₀_gt_prev : countGe a_top (h₀ - 1) < countGe a_top h₀ + b_top.length - 1 := by
                by_contra hle; push Not at hle
                have hc := hChit h₀ hh₀_I
                have hle_prev : layerW F h₀ ≤ countGe a_top (h₀ - 1) := by omega
                have hΔ_mem : Δ ∈ achievableSet [K_star] X := leaf2_delta_mem_achievable K_star X
                have hdrop := leaf2_layerW_drop_of_achievable_split hn hm hS hmem (h := h₀) (u := h₀ - 1) (v := 2)
                  (by omega) (by omega) (by omega) (by omega) hΔ_mem (by omega) (by omega)
                change countGe a_top (h₀ - 1) + countGe b_top 2 - 1 ≤ Δ + layerW F' h₀ at hdrop
                omega
              have hh₀_le_ca : layerW F h₀ ≤ countGe a_top h₀ + b_top.length - 1 := by
                have hc := hChit h₀ hh₀_I; omega
              have htr₀ := htrap_pair h₀ (Finset.mem_Icc.mpr ⟨by omega, hh₀_leD⟩) (by omega)
              have hh₀_ltD : h₀ ≤ D - 1 := by
                by_contra hgt; have hEqD : h₀ = D := by omega
                subst hEqD; omega
              have hs_gt : K_star.card / 2 < a_top.length := hlong htr₀.2.2.2
              by_cases h2_sub11 : countGe a_top 2 ≤ K_star.card / 2 ∧
                  max a_top.length Δ < countGe a_top 2 + b_top.length - 1
              · exact gap3_caseII_k0_single_K_2inT hD4 hn hm hS hell hx₀S ha_eq hb_eq
                  (hF_val _ hmem).1 (hF_val _ hmem).2 haD hcb2 hmem hG hnu_ab
                  hK hnuK1 hHdeg hWtop_le hG_lb hArr_F' hs_gt htr₀.2.2.1 htr₀.2.2.2 h2_sub11.1
                  (by omega) (by rw [hW2_eq, hcb2]; omega) (fun h hh => Or.inl (hChit h hh))
              · set C_set := (Finset.Icc 3 (D - 1)).filter (fun h =>
                  countGe a_top h ≤ K_star.card / 2 ∧
                  max (countGe a_top (h - 1)) Δ < countGe a_top h + b_top.length - 1)
                have hCne : C_set.Nonempty :=
                  ⟨h₀, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hh₀_ge3, hh₀_ltD⟩, htr₀.2.1, by omega⟩⟩
                obtain ⟨h_min, hmin_mem, hmin_le_all⟩ := Finset.exists_min_image C_set id hCne
                have hmin_I := (Finset.mem_filter.mp hmin_mem).1
                have hmin_P := (Finset.mem_filter.mp hmin_mem).2
                have hmin_ge3 := (Finset.mem_Icc.mp hmin_I).1
                have hmin_ltD := (Finset.mem_Icc.mp hmin_I).2
                have hmin_W_lb : countGe a_top h_min + b_top.length - 1 ≤ layerW F h_min := by
                  have hcu : 1 ≤ countGe a_top h_min := by
                    have := ns_countGe_antitone a_top (show h_min ≤ D by omega); omega
                  have hb := (hF_val _ hmem).2
                  simpa only [ns_countGe_one_eq_length hb] using
                    (layerW_ge_countGe_add_of_mem hF_val hmem (h := h_min) (u := h_min) (v := 1)
                      le_rfl hcu (by rw [ns_countGe_one_eq_length hb]; exact isValidSeq_length_pos hb))
                have hmin_le_ca : layerW F h_min ≤ countGe a_top h_min + b_top.length - 1 := by
                  have hc := hChit h_min (Finset.mem_Icc.mpr ⟨hmin_ge3, by omega⟩); omega
                have hWh_lo_untrapped : ∀ h ∈ Finset.Icc 2 (h_min - 1),
                    (countGe a_top h + b_top.length - 1 ≤ max (countGe a_top (h - 1)) Δ ∨
                      K_star.card / 2 < countGe a_top h) := fun h hh => by
                  by_cases hbig : K_star.card / 2 < countGe a_top h
                  · exact Or.inr hbig
                  · left; push Not at hbig
                    have hhI := Finset.mem_Icc.mp hh
                    by_cases h2 : h = 2
                    · subst h2
                      have hc1 := ns_countGe_one_eq_length (hF_val _ hmem).1
                      rw [show (2 : ℕ) - 1 = 1 by rfl, hc1]
                      by_contra hgt; push Not at hgt; exact h2_sub11 ⟨hbig, hgt⟩
                    · by_contra hgt; push Not at hgt
                      have hm' : h ∈ C_set := Finset.mem_filter.mpr
                        ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hbig, hgt⟩
                      have := hmin_le_all h hm'; dsimp only [id] at this; omega
                exact gap3_caseII_k0_subcase12 hD4 hdeg hF_val hell hIH hmem haD hb2 (hG _ hmem)
                  hK hHdeg hWtop_le hG_lb hs_gt htr₀.2.2.1 htr₀.2.2.2 hcaD1 hcb2
                  hmin_ge3 hmin_ltD hmin_P.1 (by omega) (by omega)
                  (by rw [hW2_eq, hcb2]; simp)
                  (fun h hh => hChit h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; omega⟩))
                  hWh_lo_untrapped hmin_le_ca
                  (fun h hh => hChit h (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩))

end Erdos561
