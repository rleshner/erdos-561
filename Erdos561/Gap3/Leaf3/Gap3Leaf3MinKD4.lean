module

public import Erdos561.Gap3.Leaf3.Gap3Leaf3MinKD5

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-- `D = 4` subcase where layer 2 is already ZO-covered. -/
private theorem leaf3_d4_case_2zo {N : ℕ} {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S 0)) (hell : ellFam (shiftFam n m d S 0) 2 = 5)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    (a_top b_top : List ℕ) (htop : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ htop).1) = 4)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ htop).2) = 2)
    (hca_top2 : 1 ≤ countGe a_top 2) (hW_ge_cb2 : countGe b_top 2 ≤ layerW (shiftFam n m d S 0) 5)
    (hW1 : 1 ≤ layerW (shiftFam n m d S 0) 5)
    {h_C : ℕ} (hh_C_mem : h_C ∈ Finset.Icc 3 4)
    (hChit_hC : max (countGe a_top h_C + b_top.length - 1) (countGe a_top (h_C - 1) + countGe b_top 2 - 1) <
      layerW (shiftFam n m d S 0) h_C)
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G 4 K)
    (he_del : G.edgeSet.ncard = 4 * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (4 - bdryDef G 4 K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard)
    (h2W_le : 2 * layerW (shiftFam n m d S 0) 5 ≤ (Ks.map (fun K => (4 - bdryDef G 4 K) / 2)).sum)
    (X : Finset (Fin N))
    (hHdeg : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks) X).degree v ≤ 3)
    (he_X : 4 * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (hΔ_pos : 1 ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card)
    (h1_untrap : layerW (shiftFam n m d S 0) 1 ≤
      ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
      layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
        (finsetAdd S (achievableSet Ks X)) 0) 1)
    (h2_zo : IsZOCoveredL3 (deleteVertsEdges (delIntEdgesList G Ks) X)
      ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) (shiftFam n m d S 0) 2)
    (hW4_le : layerW (shiftFam n m d S 0) 4 ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card)
    (h4_zo : IsZOCoveredL3 (deleteVertsEdges (delIntEdgesList G Ks) X)
      ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) (shiftFam n m d S 0) 4)
    (hrem_branch :
      (((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
          layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
            (finsetAdd S (achievableSet Ks X)) 0) 2 <
        layerW (shiftFam n m d S 0) 2 ∧
        a_top.length + countGe b_top 2 - 1 ≤ countGe a_top 2 + b_top.length - 1) ∨
      (layerW (shiftFam n m d S 0) 2 ≤
          ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
          layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
            (finsetAdd S (achievableSet Ks X)) 0) 2 ∧
        ∃ h_min ∈ Finset.Icc 3 3,
          ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
            layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
              (finsetAdd S (achievableSet Ks X)) 0) h_min <
            layerW (shiftFam n m d S 0) h_min ∧
          (∀ h ∈ Finset.Icc 1 (h_min - 1),
            layerW (shiftFam n m d S 0) h ≤
              ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
              layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
                (finsetAdd S (achievableSet Ks X)) 0) h) ∧
          ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) + layerW (shiftFam n m d S 0) 5 ≤
            layerW (shiftFam n m d S 0) h_min)) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  set F := shiftFam n m d S 0
  set w_tot := (Ks.map (fun K => (K.card - 1) / 2)).sum
  set e_const := (Ks.map (fun K => (4 - bdryDef G 4 K) / 2)).sum
  set Δ := w_tot + X.card
  set F' := shiftFam n m (d + Δ) (finsetAdd S (achievableSet Ks X)) 0
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  set W := layerW F 5
  have he_tot : 4 * Δ + e_const + H.edgeSet.ncard ≤ G.edgeSet.ncard := by
    omega
  have htL : targetLFam F = (∑ h ∈ Finset.Icc 1 4, layerW F h) + W := by
    rw [targetLFam_eq_sum_layerW_D (isValidFam_shiftFam hn hm d S 0) hell,
      Finset.sum_Icc_succ_top (by omega)]
  by_cases h3_zo : IsZOCoveredL3 H Δ F 3
  · exact leaf3_minK_dpZ_close (D := 4) (h_min := 2) le_rfl le_rfl (by omega) hn hm hS hG hell hIH
      hnd hdisj hcomp hΔ_pos (by change W ≤ e_const; omega) he_del he_X
      (fun h hh => by have heq : h = 1 := by have := Finset.mem_Icc.mp hh; omega
                      subst heq; exact h1_untrap)
      (fun h hh => by
        have : h = 2 ∨ h = 3 ∨ h = 4 := by have := Finset.mem_Icc.mp hh; omega
        rcases this with rfl | rfl | rfl
        · exact h2_zo
        · exact h3_zo
        · exact h4_zo)
  · by_cases hW3_small : layerW F 3 ≤ Δ + W - 1
    · exact leaf3_skip_one_close (D := 4) (M := 1) (s := 3) (by omega) le_rfl (by omega) (by omega)
        hn hm hS hG hell hIH hnd hdisj hcomp hΔ_pos hHdeg he_del he_X
        (fun h hh => by have heq : h = 1 := by have := Finset.mem_Icc.mp hh; omega
                        subst heq; exact h1_untrap)
        (fun h hh => by have heq : h = 2 := by have := Finset.mem_Icc.mp hh; omega
                        subst heq; exact h2_zo)
        (fun h hh => by have := Finset.mem_Icc.mp hh; omega)
        hW4_le (by change layerW F 3 + W ≤ Δ + e_const; omega)
    · have h3_trap : Δ + layerW F' 3 < layerW F 3 := by
        by_contra h3_untrap; push Not at h3_untrap
        rcases hrem_branch with ⟨htrap2, hbrA⟩ | ⟨_, h_min, hh_min_mem, htrap_min, _, _⟩
        · have hca_le := countGe_atop_two_le_of_2inT_brA hn hm hS htop hnd hcomp htrap2 hbrA
          have hW3'_pos : 1 ≤ layerW F' 3 := by omega
          have hw_eq : (Ks.map (fun K => K.card / 2)).sum = w_tot := by
            congr 1; exact List.map_congr_left fun K hKm => by have := oddDegDComp_card_eq (hcomp K hKm); omega
          have hS'_le : ∀ z ∈ finsetAdd S (achievableSet Ks X), z ≤ d + Δ := fun z hz => by
            rw [finsetAdd, Finset.mem_biUnion] at hz; obtain ⟨x', hx', hz'⟩ := hz
            rw [Finset.mem_image] at hz'; obtain ⟨y', hy', rfl⟩ := hz'
            have := hS x' hx'; have := achievableSet_le_delta hnd hy'; dsimp only [Δ]; omega
          obtain ⟨x', hx'S', u', v', hu', hv', huv', hAn', hBm', hEq'⟩ :=
            layerW_shiftFam_achieved_UV hn hm hS'_le (by omega : 1 ≤ 3) hW3'_pos
          have hx'_le : x' ≤ d + Δ := hS'_le x' hx'S'
          have hArr' : ArrowsFam H F' := by
            have h1 := arrowsFam_shiftFam_of_oddDegD_extract hn hm hS hG Ks hnd hdisj X
            simpa only [hw_eq, Δ, F', H] using h1
          have hcases : (u' = 1 ∧ v' = 3) ∨ (u' = 3 ∧ v' = 1) ∨ (u' = 2 ∧ v' = 2) := by omega
          rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · set a' := n.drop x'; set b' := m.drop ((d + Δ) - x')
            have hca' : countGe a' 1 = countGe n 1 - x' := ns_countGe_drop_antitone hn.2.2 x' 1
            have hcb' : countGe b' 3 = countGe m 3 - ((d + Δ) - x') := ns_countGe_drop_antitone hm.2.2 _ 3
            have hmem' : (a', b') ∈ F' := by
              rw [mem_shiftFam_iff]
              refine ⟨⟨List.ne_nil_of_length_pos (by have : countGe a' 1 ≤ a'.length := List.length_filter_le ..; dsimp only; omega),
                List.ne_nil_of_length_pos (by have : countGe b' 3 ≤ b'.length := List.length_filter_le ..; dsimp only; omega)⟩,
                x', hx'S', 0, le_rfl,
                (dropSeqIter_zero (fun z hz => hn.2.1 z (List.mem_of_mem_drop hz))).symm,
                by rw [Nat.sub_zero]; exact (dropSeqIter_zero (fun z hz => hm.2.1 z (List.mem_of_mem_drop hz))).symm⟩
            have hca'_pos : 1 ≤ countGe a' 1 := by omega
            have hcb'_pos : 1 ≤ countGe b' 3 := by omega
            have htau := tauAB_ge_of_arrows (hArr' (a', b') hmem') (u := 1) (v := 3) le_rfl (by omega) hca'_pos hcb'_pos
            change countGe a' 1 + countGe b' 3 - 1 ≤ tauAB H 0 2 at htau
            have hEq3' : layerW F' 3 = countGe a' 1 + countGe b' 3 - 1 := by
              change layerW F' 3 = countGe n 1 + countGe m 3 - (d + Δ + 1) at hEq'; omega
            exact h3_zo ⟨0, 2, rfl, Or.inl rfl, by omega⟩
          · set a' := n.drop x'; set b' := m.drop ((d + Δ) - x')
            have hca' : countGe a' 3 = countGe n 3 - x' := ns_countGe_drop_antitone hn.2.2 x' 3
            have hcb' : countGe b' 1 = countGe m 1 - ((d + Δ) - x') := ns_countGe_drop_antitone hm.2.2 _ 1
            have hmem' : (a', b') ∈ F' := by
              rw [mem_shiftFam_iff]
              refine ⟨⟨List.ne_nil_of_length_pos (by have : countGe a' 3 ≤ a'.length := List.length_filter_le ..; dsimp only; omega),
                List.ne_nil_of_length_pos (by have : countGe b' 1 ≤ b'.length := List.length_filter_le ..; dsimp only; omega)⟩,
                x', hx'S', 0, le_rfl,
                (dropSeqIter_zero (fun z hz => hn.2.1 z (List.mem_of_mem_drop hz))).symm,
                by rw [Nat.sub_zero]; exact (dropSeqIter_zero (fun z hz => hm.2.1 z (List.mem_of_mem_drop hz))).symm⟩
            have hca'_pos : 1 ≤ countGe a' 3 := by omega
            have hcb'_pos : 1 ≤ countGe b' 1 := by omega
            have htau := tauAB_ge_of_arrows (hArr' (a', b') hmem') (u := 3) (v := 1) (by omega) le_rfl hca'_pos hcb'_pos
            change countGe a' 3 + countGe b' 1 - 1 ≤ tauAB H 2 0 at htau
            have hEq3' : layerW F' 3 = countGe a' 3 + countGe b' 1 - 1 := by
              change layerW F' 3 = countGe n 3 + countGe m 1 - (d + Δ + 1) at hEq'; omega
            exact h3_zo ⟨2, 0, rfl, Or.inr (Or.inl rfl), by omega⟩
          · have htop_copy := htop
            rw [mem_shiftFam_iff] at htop_copy
            obtain ⟨_, x_top, hx_top_S, k_top, hk0, ha_eq, hb_eq⟩ := htop_copy
            have hk_top : k_top = 0 := Nat.le_zero.mp hk0; subst hk_top; dsimp only at ha_eq hb_eq
            have ha_top_eq : a_top = n.drop x_top := by
              rw [ha_eq]; exact dropSeqIter_zero (fun z hz => hn.2.1 z (List.mem_of_mem_drop hz))
            have hb_top_eq : b_top = m.drop (d - x_top) := by
              rw [hb_eq, Nat.sub_zero]; exact dropSeqIter_zero (fun z hz => hm.2.1 z (List.mem_of_mem_drop hz))
            have hx_top_le : x_top ≤ d := hS x_top hx_top_S
            have hca_t : countGe a_top 2 = countGe n 2 - x_top := by
              rw [ha_top_eq]; exact ns_countGe_drop_antitone hn.2.2 x_top 2
            have hcb_t : countGe b_top 2 = countGe m 2 - (d - x_top) := by
              rw [hb_top_eq]; exact ns_countGe_drop_antitone hm.2.2 (d - x_top) 2
            change layerW F' 3 = _ at hEq'; omega
        · have : h_min = 3 := by have := Finset.mem_Icc.mp hh_min_mem; omega
          subst this; omega
      obtain ⟨x, u₃, v₃, K_star, Ks₁, hxS, hu₃, hv₃, huv₃, hK, hKs₁,
        hmem, hW3_eq, hxu_ge, hxu_le, hyv_ge, hyv_le, hst⟩ :=
        leaf3_minK_trapped_witness (D := 4) (h := 3) le_rfl (by omega) (by omega) hn hm hS hnd hcomp h3_trap
      set W₁ := ∑ K ∈ Ks₁, K.card / 2
      set W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
      set a := n.drop x; set b := m.drop (d - x)
      have hval := isValidFam_shiftFam hn hm d S 0 (a, b) hmem
      dsimp only at hval
      have hw_eq : (Ks.map (fun K => K.card / 2)).sum = w_tot := by
        congr 1; exact List.map_congr_left fun K hKm => by have := oddDegDComp_card_eq (hcomp K hKm); omega
      have hΔ_eq : Δ = W₁ + W₂ + X.card + K_star.card / 2 := by
        have hsum_all : ∑ K ∈ Ks.toFinset, K.card / 2 = w_tot := by rw [List.sum_toFinset _ hnd, hw_eq]
        have herase : K_star.card / 2 + ∑ K ∈ Ks.toFinset.erase K_star, K.card / 2 = w_tot := by
          rw [← hsum_all]; exact Finset.add_sum_erase Ks.toFinset (fun K => K.card / 2) (List.mem_toFinset.mpr hK)
        have hpart : W₂ + W₁ = ∑ K ∈ Ks.toFinset.erase K_star, K.card / 2 := Finset.sum_sdiff hKs₁
        dsimp only [Δ]; omega
      have hcases : (u₃ = 2 ∧ v₃ = 2) ∨ (u₃ = 1 ∧ v₃ = 3) ∨ (u₃ = 3 ∧ v₃ = 1) := by omega
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hca_eq : countGe (a.drop W₁) 2 = countGe a 2 - W₁ := ns_countGe_drop_antitone hval.1.2.2 W₁ 2
        have hcb_eq : countGe (b.drop (W₂ + X.card)) 2 = countGe b 2 - (W₂ + X.card) :=
          ns_countGe_drop_antitone hval.2.2.2 (W₂ + X.card) 2
        have hW3_eq' : layerW F 3 = W₁ + W₂ + X.card + countGe (a.drop W₁) 2 + countGe (b.drop (W₂ + X.card)) 2 - 1 := hW3_eq
        have hbd := btop2_v2_trapped_le_add_W (D := 4) (h := 3) (by omega) hn hm hS htop haD hb2
          hnd hcomp h3_trap hmem (by change 1 ≤ countGe a 2; omega) (by omega)
          (by change countGe a 2 ≤ Δ; omega) (by change layerW F 3 = countGe a 2 + countGe b 2 - 1; omega)
        change layerW F 3 ≤ Δ + W - 1 at hbd; omega
      ·
        have hW3_eq' : layerW F 3 = W₁ + W₂ + X.card + countGe (a.drop W₁) 1 + countGe (b.drop (W₂ + X.card)) 3 - 1 := hW3_eq
        have hca1 : countGe (a.drop W₁) 1 = (a.drop W₁).length := by
          have ha'_v : IsValidSeq (a.drop W₁) := isValidSeq_drop hval.1 W₁ (by
            have : countGe (a.drop W₁) 1 ≤ (a.drop W₁).length := List.length_filter_le ..
            have : (a.drop W₁).length = a.length - W₁ := List.length_drop ..; omega)
          exact ns_countGe_one_eq_length ha'_v
        have hs_pos : 1 ≤ (a.drop W₁).length := by omega
        have ht_pos : 1 ≤ (b.drop (W₂ + X.card)).length := by
          have : countGe (b.drop (W₂ + X.card)) 3 ≤ (b.drop (W₂ + X.card)).length := List.length_filter_le ..; omega
        have hst_len : K_star.card / 2 + 2 ≤ (a.drop W₁).length + (b.drop (W₂ + X.card)).length := by
          have : countGe (b.drop (W₂ + X.card)) 3 ≤ (b.drop (W₂ + X.card)).length := List.length_filter_le ..; omega
        have hfitA : excessSum (a.drop W₁) + 2 * (a.drop W₁).length ≤ K_star.card := by
          by_contra hnf; push Not at hnf
          exact h3_zo (leaf3_minK_zo_of_nonfit_or_evenTrig (D := 4) (h := 3) le_rfl (by omega)
            (isValidFam_shiftFam hn hm d S 0) hG hnd hcomp hmem le_rfl (by omega) rfl hK hKs₁
            hW3_eq (by change 1 ≤ countGe (a.drop W₁) 1; omega) hxu_le
            (by change 1 ≤ countGe (b.drop (W₂ + X.card)) 3; omega)
            (by change countGe (b.drop (W₂ + X.card)) 3 ≤ K_star.card / 2; omega)
            (Or.inl ⟨rfl, by change K_star.card < excessSum (a.drop W₁) + 2 * (a.drop W₁).length; omega⟩))
        by_cases hfitB : excessSum (b.drop (W₂ + X.card)) + 2 * (b.drop (W₂ + X.card)).length ≤ K_star.card
        · rcases hrem_branch with ⟨_, hbrA⟩ | ⟨_, _, _, _, _, _⟩
          · obtain ⟨Z, z, _, _, he_peel, _, _⟩ := peel_deg_gt_1_layers (by omega : 2 ≤ 4) H hHdeg
            exact leaf3_bothFit_close_of_not_pure_u1 le_rfl hn hm hS hG hell htop hca_top2
              hh_C_mem hChit_hC hnd hcomp he_del he_X (by change W ≤ e_const; omega) hK hKs₁ hmem hs_pos ht_pos
              hfitA hfitB hst_len Z (by change Z.card + (deleteVertsEdges H Z).edgeSet.ncard ≤ H.edgeSet.ncard; omega) (Or.inl hbrA)
          · let w : FitBdryL3 := {
              N := N, D := 4, hD := le_rfl, G := G, Ks := Ks, hcomp := hcomp,
              X := X, K_star := K_star, hK := hK, Ks₁ := Ks₁, hKs₁ := hKs₁,
              a := a, b := b, ha := hval.1, hb := hval.2, hArr := hG (a, b) hmem
            }
            have hmc := fitBdryL3_maxcut_bound w (by change 3 ≤ 4; omega) hs_pos
              (by change (a.drop W₁).length ≤ K_star.card / 2; omega)
              (h := 3) (by omega) (by change 4 < 2 * 3; omega)
              (fun v hv => le_of_eq ((hcomp K_star hK).hdeg_G v hv))
            have hb_le : bdryDef G 4 K_star ≤ 2 := (hcomp K_star hK).hb_le
            have hW3_mc : layerW F 3 ≤ Δ + tauAB H 0 2 + 1 := by
              have hmc' : countGe (b.drop (W₂ + X.card)) 3 ≤ (K_star.card / 2 + 1 - (a.drop W₁).length) +
                bdryDef G 4 K_star / 2 + tauAB H 0 2 := hmc
              omega
            exact leaf3_dpZ_extra_close (D := 4) (h_min := 2) le_rfl le_rfl (by omega) hn hm hS hG hell hIH
              hnd hdisj hcomp hΔ_pos he_del he_X
              (fun h hh => by have heq : h = 1 := by have := Finset.mem_Icc.mp hh; omega
                              subst heq; exact h1_untrap)
              (fun h => if h = 3 then 1 else 0)
              (by
                have hsum1 : ∑ h ∈ Finset.Icc 2 4, (if h = 3 then 1 else 0) = 1 := by decide
                change W + _ ≤ e_const; rw [hsum1]; omega)
              (fun h hh => by
                have : h = 2 ∨ h = 3 ∨ h = 4 := by have := Finset.mem_Icc.mp hh; omega
                rcases this with rfl | rfl | rfl
                · rcases h2_zo with ⟨α, β, h1, h2, h3⟩; exact ⟨α, β, h1, h2, by simp; omega⟩
                · exact ⟨0, 2, rfl, Or.inl rfl, by simp; exact hW3_mc⟩
                · rcases h4_zo with ⟨α, β, h1, h2, h3⟩; exact ⟨α, β, h1, h2, by simp; omega⟩)
        · push Not at hfitB
          let w : FitBdryL3 := {
            N := N, D := 4, hD := le_rfl, G := G, Ks := Ks, hcomp := hcomp,
            X := X, K_star := K_star, hK := hK, Ks₁ := Ks₁, hKs₁ := hKs₁,
            a := a, b := b, ha := hval.1, hb := hval.2, hArr := hG (a, b) hmem
          }
          have hW1_bd : layerW F 1 + w.w_star ≤ Δ + w.a'.length + w.b'.length - 1 := by
            have ⟨u₁, v₁, hu₁, hv₁, huv₁, hle₁, _⟩ :=
              layerW_shiftFam_uv_on_witness (X := X) hn hm hS htop hnd hcomp hK hKs₁ hmem hs_pos le_rfl
            have : u₁ = 1 := by omega
            have : v₁ = 1 := by omega
            subst_vars
            have hb'_v : IsValidSeq w.b' := isValidSeq_drop hval.2 (W₂ + X.card) (by
              have : (b.drop (W₂ + X.card)).length = b.length - (W₂ + X.card) := List.length_drop ..; omega)
            have hcb1 : countGe w.b' 1 = w.b'.length := ns_countGe_one_eq_length hb'_v
            have hle₁' : layerW F 1 + w.w_star + 1 ≤ Δ + countGe w.a' 1 + countGe w.b' 1 := hle₁
            have hca1' : countGe w.a' 1 = w.a'.length := hca1
            omega
          rw [htL]
          exact fitBdryL3_master_oneFit_close w F Δ W e_const le_rfl (by omega) he_tot hHdeg
            hs_pos hfitA (by change K_star.card < 2 * (b.drop (W₂ + X.card)).length + excessSum (b.drop (W₂ + X.card)); omega)
            hW1_bd {3} (Finset.singleton_subset_iff.mpr (Finset.mem_Icc.mpr ⟨by omega, by change 3 ≤ 4; omega⟩))
            (fun h hh => by
              have heq : h = 3 := Finset.mem_singleton.mp hh; subst heq
              change layerW F 3 ≤ Δ + (countGe (b.drop (W₂ + X.card)) 3 - (K_star.card / 2 + 1 - (a.drop W₁).length))
              omega)
            (fun h hh => by
              have : h = 2 ∨ h = 4 := by
                simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_singleton] at hh
                change (2 ≤ h ∧ h ≤ 4) ∧ h ≠ 3 at hh; omega
              rcases this with rfl | rfl
              · exact h2_zo
              · exact h4_zo)
      ·
        have hW3_eq' : layerW F 3 = W₁ + W₂ + X.card + countGe (a.drop W₁) 3 + countGe (b.drop (W₂ + X.card)) 1 - 1 := hW3_eq
        have hca_R : countGe (a.drop (W₁ + X.card)) 3 = countGe (a.drop W₁) 3 - X.card := by
          rw [ns_countGe_drop_antitone hval.1.2.2, ns_countGe_drop_antitone hval.1.2.2, Nat.sub_sub]
        have hcb_R : countGe (b.drop W₂) 1 = (b.drop W₂).length := by
          have hb'_v : IsValidSeq (b.drop W₂) := isValidSeq_drop hval.2 W₂ (by
            have : countGe (b.drop (W₂ + X.card)) 1 ≤ (b.drop (W₂ + X.card)).length := List.length_filter_le ..
            have : (b.drop (W₂ + X.card)).length = b.length - (W₂ + X.card) := List.length_drop ..
            omega)
          exact ns_countGe_one_eq_length hb'_v
        have hcb_R_eq : (b.drop W₂).length = countGe (b.drop (W₂ + X.card)) 1 + X.card := by
          have h1 := ns_countGe_drop_antitone hval.2.2.2 (W₂ + X.card) 1
          have h2 := ns_countGe_drop_antitone hval.2.2.2 W₂ 1
          omega
        have hs_pos_R : 1 ≤ (a.drop (W₁ + X.card)).length := by
          have : countGe (a.drop (W₁ + X.card)) 3 ≤ (a.drop (W₁ + X.card)).length := List.length_filter_le ..; omega
        have ht_pos_R : 1 ≤ (b.drop W₂).length := by omega
        have hst_R : K_star.card / 2 + 2 ≤ (a.drop (W₁ + X.card)).length + (b.drop W₂).length := by
          have : countGe (a.drop (W₁ + X.card)) 3 ≤ (a.drop (W₁ + X.card)).length := List.length_filter_le ..; omega
        set Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
        have hKs₂_sub : Ks₂ ⊆ Ks.toFinset.erase K_star := Finset.sdiff_subset
        have hsdiff_eq : (Ks.toFinset.erase K_star) \ Ks₂ = Ks₁ := Finset.sdiff_sdiff_eq_self hKs₁
        have hfitB_R : excessSum (b.drop W₂) + 2 * (b.drop W₂).length ≤ K_star.card := by
          by_contra hnf; push Not at hnf
          have hFsw_val : IsValidFam (F.image Prod.swap) := fun p hp => by
            rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
            exact ⟨(isValidFam_shiftFam hn hm d S 0 q hq).2, (isValidFam_shiftFam hn hm d S 0 q hq).1⟩
          have hGsw : ArrowsFam G (F.image Prod.swap) := fun p hp => by
            rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩; exact arrows_swap (hG q hq)
          have hzo' := leaf3_minK_zo_of_nonfit_or_evenTrig (D := 4) (h := 3) (X_min := X) (u := 1) (v := 3)
            le_rfl (by omega) hFsw_val hGsw hnd hcomp (Finset.mem_image.mpr ⟨(a, b), hmem, rfl⟩)
            le_rfl (by omega) rfl hK hKs₂_sub
            (by rw [layerW_image_swap, hsdiff_eq]; change layerW F 3 = W₂ + W₁ + X.card + countGe (b.drop W₂) 1 + countGe (a.drop (W₁ + X.card)) 3 - 1; omega)
            (by change 1 ≤ countGe (b.drop W₂) 1; omega) (by change countGe (b.drop W₂) 1 ≤ K_star.card / 2; omega)
            (by rw [hsdiff_eq]; change 1 ≤ countGe (a.drop (W₁ + X.card)) 3; omega)
            (by rw [hsdiff_eq]; change countGe (a.drop (W₁ + X.card)) 3 ≤ K_star.card / 2; omega)
            (Or.inl ⟨rfl, by change K_star.card < excessSum (b.drop W₂) + 2 * (b.drop W₂).length; omega⟩)
          rcases hzo' with ⟨α, β, h1, h2, h3⟩
          rw [layerW_image_swap] at h3
          exact h3_zo ⟨α, β, h1, h2, h3⟩
        by_cases hfitA_R : excessSum (a.drop (W₁ + X.card)) + 2 * (a.drop (W₁ + X.card)).length ≤ K_star.card
        · have hhC_ne3 : h_C ≠ 3 := by
            intro hEq3; subst hEq3
            have hca_p : 1 ≤ countGe a 3 := by have := ns_countGe_drop_antitone hval.1.2.2 W₁ 3; omega
            have hcb_p : 1 ≤ countGe b 1 := by have := ns_countGe_drop_antitone hval.2.2.2 (W₂ + X.card) 1; omega
            have hEq3' : layerW F 3 = countGe a 3 + countGe b 1 - 1 := by
              have h1 := ns_countGe_drop_antitone hval.1.2.2 W₁ 3
              have h2 := ns_countGe_drop_antitone hval.2.2.2 (W₂ + X.card) 1; omega
            have hv3_ge := chit_witness_v_ge3 hn hm hS htop le_rfl hChit_hC hmem le_rfl rfl hca_p hcb_p hEq3'
            omega
          obtain ⟨Z, z, _, _, he_peel, _, _⟩ := peel_deg_gt_1_layers (by omega : 2 ≤ 4) H hHdeg
          exact leaf3_bothFit_red_close_of_not_pure_u1 le_rfl hn hm hS hG hell htop hca_top2
            hh_C_mem hChit_hC hnd hcomp he_del he_X (by change W ≤ e_const; omega) hK hKs₁ hmem hs_pos_R ht_pos_R
            hfitA_R hfitB_R hst_R Z (by change Z.card + (deleteVertsEdges H Z).edgeSet.ncard ≤ H.edgeSet.ncard; omega)
            (Or.inr ⟨3, by decide, 3, 1, by omega, le_rfl, rfl, Or.inl (Ne.symm hhC_ne3),
              by change layerW F 3 + K_star.card / 2 + 1 ≤ Δ + countGe (a.drop (W₁ + X.card)) 3 + countGe (b.drop W₂) 1; omega⟩)
        · push Not at hfitA_R
          have hW1_bd : layerW F 1 + K_star.card / 2 ≤ Δ + (b.drop W₂).length + (a.drop (W₁ + X.card)).length - 1 := by
            by_cases hW1_0 : layerW F 1 = 0
            · omega
            · obtain ⟨x₁, hx₁S, u₁, v₁, hu₁, hv₁, huv₁, hAn, hBm, hEq⟩ :=
                layerW_shiftFam_achieved_UV hn hm hS le_rfl (Nat.pos_of_ne_zero hW1_0)
              have : u₁ = 1 := by omega
              have : v₁ = 1 := by omega
              subst_vars
              have hx₁_le : x₁ ≤ d := hS x₁ hx₁S
              set a₁ := n.drop x₁; set b₁ := m.drop (d - x₁)
              have hca₁ : countGe a₁ 1 = countGe n 1 - x₁ := ns_countGe_drop_antitone hn.2.2 x₁ 1
              have hcb₁ : countGe b₁ 1 = countGe m 1 - (d - x₁) := ns_countGe_drop_antitone hm.2.2 (d - x₁) 1
              have hmem₁ : (a₁, b₁) ∈ F := by
                rw [mem_shiftFam_iff]
                refine ⟨⟨List.ne_nil_of_length_pos (by have : countGe a₁ 1 ≤ a₁.length := List.length_filter_le ..; dsimp only; omega),
                  List.ne_nil_of_length_pos (by have : countGe b₁ 1 ≤ b₁.length := List.length_filter_le ..; dsimp only; omega)⟩,
                  x₁, hx₁S, 0, le_rfl,
                  (dropSeqIter_zero (fun z hz => hn.2.1 z (List.mem_of_mem_drop hz))).symm,
                  by rw [Nat.sub_zero]; exact (dropSeqIter_zero (fun z hz => hm.2.1 z (List.mem_of_mem_drop hz))).symm⟩
              have htr := shiftFam_uv_le_of_mem hn hm hS hmem hmem₁ (u := 1) (v := 1) (by omega) (by omega)
              have hca_l : countGe a 1 = a.length := ns_countGe_one_eq_length hval.1
              have hcb_l : countGe b 1 = b.length := ns_countGe_one_eq_length hval.2
              have hda : (a.drop (W₁ + X.card)).length = a.length - (W₁ + X.card) := List.length_drop ..
              have hdb : (b.drop W₂).length = b.length - W₂ := List.length_drop ..
              change layerW F 1 = _ at hEq; omega
          rw [htL]
          exact fitBdryL3_master_oneFit_red_close le_rfl Ks hcomp X K_star hK Ks₁ hKs₁
            a b hval.1 hval.2 (hG (a, b) hmem) F Δ W e_const (by omega) he_tot hHdeg
            ht_pos_R hfitB_R (by change K_star.card < 2 * (a.drop (W₁ + X.card)).length + excessSum (a.drop (W₁ + X.card)); omega)
            hW1_bd {3} (by decide)
            (fun h hh => by
              have : h = 3 := Finset.mem_singleton.mp hh; subst this
              change layerW F 3 ≤ Δ + (countGe (a.drop (W₁ + X.card)) 3 - (K_star.card / 2 + 1 - (b.drop W₂).length))
              omega)
            (fun h hh => by
              have : h = 2 ∨ h = 4 := by
                simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_singleton] at hh; omega
              rcases this with rfl | rfl
              · exact h2_zo
              · exact h4_zo)

/-- Universal `D = 4` bound at `h = 3` when `2 ∈ T` Branch A (`countGe a_top 2 ≤ Δ`):
`layerW F 3 ≤ Δ + tauAB H 0 2 + W` ALWAYS holds (via `btop2_v2_trapped_le_add_W` for `(2, 2)` and
`fitBdryL3_maxcut_bound` + `leaf3_minK_zo_of_nonfit_or_evenTrig` for `(1, 3)` and `(3, 1)`). -/
private lemma leaf3_d4_h3_universal {N : ℕ} {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (a_top b_top : List ℕ) (htop : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ htop).1) = 4)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ htop).2) = 2)
    (hW_ge_cb2 : countGe b_top 2 ≤ layerW (shiftFam n m d S 0) 5)
    (hW1 : 1 ≤ layerW (shiftFam n m d S 0) 5)
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G 4 K) (X : Finset (Fin N))
    (hca_top_le : countGe a_top 2 ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) :
    layerW (shiftFam n m d S 0) 3 ≤
      ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
      tauAB (deleteVertsEdges (delIntEdgesList G Ks) X) 0 2 +
      layerW (shiftFam n m d S 0) 5 := by
  set F := shiftFam n m d S 0
  set w_tot := (Ks.map (fun K => (K.card - 1) / 2)).sum
  set Δ := w_tot + X.card
  set F' := shiftFam n m (d + Δ) (finsetAdd S (achievableSet Ks X)) 0
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  set W := layerW F 5
  by_cases hW3_small : layerW F 3 ≤ Δ + W
  · omega
  · have hw_eq : (Ks.map (fun K => K.card / 2)).sum = w_tot := by
      congr 1; exact List.map_congr_left fun K hKm => by have := oddDegDComp_card_eq (hcomp K hKm); omega
    by_cases h3_trap : Δ + layerW F' 3 < layerW F 3
    · obtain ⟨x, u₃, v₃, K_star, Ks₁, hxS, hu₃, hv₃, huv₃, hK, hKs₁,
        hmem, hW3_eq, hxu_ge, hxu_le, hyv_ge, hyv_le, hst⟩ :=
        leaf3_minK_trapped_witness (D := 4) (h := 3) le_rfl (by omega) (by omega) hn hm hS hnd hcomp h3_trap
      set W₁ := ∑ K ∈ Ks₁, K.card / 2
      set W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
      set a := n.drop x; set b := m.drop (d - x)
      have hval := isValidFam_shiftFam hn hm d S 0 (a, b) hmem; dsimp only at hval
      have hΔ_eq : Δ = W₁ + W₂ + X.card + K_star.card / 2 := by
        have hsum_all : ∑ K ∈ Ks.toFinset, K.card / 2 = w_tot := by rw [List.sum_toFinset _ hnd, hw_eq]
        have herase : K_star.card / 2 + ∑ K ∈ Ks.toFinset.erase K_star, K.card / 2 = w_tot := by
          rw [← hsum_all]; exact Finset.add_sum_erase Ks.toFinset (fun K => K.card / 2) (List.mem_toFinset.mpr hK)
        have hpart : W₂ + W₁ = ∑ K ∈ Ks.toFinset.erase K_star, K.card / 2 := Finset.sum_sdiff hKs₁
        dsimp only [Δ]; omega
      have hcases : (u₃ = 2 ∧ v₃ = 2) ∨ (u₃ = 1 ∧ v₃ = 3) ∨ (u₃ = 3 ∧ v₃ = 1) := by omega
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hca_eq : countGe (a.drop W₁) 2 = countGe a 2 - W₁ := ns_countGe_drop_antitone hval.1.2.2 W₁ 2
        have hcb_eq : countGe (b.drop (W₂ + X.card)) 2 = countGe b 2 - (W₂ + X.card) :=
          ns_countGe_drop_antitone hval.2.2.2 (W₂ + X.card) 2
        have hW3_eq' : layerW F 3 = W₁ + W₂ + X.card + countGe (a.drop W₁) 2 + countGe (b.drop (W₂ + X.card)) 2 - 1 := hW3_eq
        have hbd := btop2_v2_trapped_le_add_W (D := 4) (h := 3) (by omega) hn hm hS htop haD hb2
          hnd hcomp h3_trap hmem (by change 1 ≤ countGe a 2; omega) (by omega)
          (by change countGe a 2 ≤ Δ; omega) (by change layerW F 3 = countGe a 2 + countGe b 2 - 1; omega)
        change layerW F 3 ≤ Δ + W - 1 at hbd; omega
      ·
        have hW3_eq' : layerW F 3 = W₁ + W₂ + X.card + countGe (a.drop W₁) 1 + countGe (b.drop (W₂ + X.card)) 3 - 1 := hW3_eq
        have hca1 : countGe (a.drop W₁) 1 = (a.drop W₁).length := by
          have ha'_v : IsValidSeq (a.drop W₁) := isValidSeq_drop hval.1 W₁ (by
            have : countGe (a.drop W₁) 1 ≤ (a.drop W₁).length := List.length_filter_le ..
            have : (a.drop W₁).length = a.length - W₁ := List.length_drop ..; omega)
          exact ns_countGe_one_eq_length ha'_v
        have hs_pos : 1 ≤ (a.drop W₁).length := by omega
        let w : FitBdryL3 := {
          N := N, D := 4, hD := le_rfl, G := G, Ks := Ks, hcomp := hcomp,
          X := X, K_star := K_star, hK := hK, Ks₁ := Ks₁, hKs₁ := hKs₁,
          a := a, b := b, ha := hval.1, hb := hval.2, hArr := hG (a, b) hmem
        }
        have hmc := fitBdryL3_maxcut_bound w (by change 3 ≤ 4; omega) hs_pos
          (by change (a.drop W₁).length ≤ K_star.card / 2; omega)
          (h := 3) (by omega) (by change 4 < 2 * 3; omega)
          (fun v hv => le_of_eq ((hcomp K_star hK).hdeg_G v hv))
        have hb_le : bdryDef G 4 K_star ≤ 2 := (hcomp K_star hK).hb_le
        have hmc' : countGe (b.drop (W₂ + X.card)) 3 ≤ (K_star.card / 2 + 1 - (a.drop W₁).length) +
          bdryDef G 4 K_star / 2 + tauAB H 0 2 := hmc
        omega
      ·
        have hW3_eq' : layerW F 3 = W₁ + W₂ + X.card + countGe (a.drop W₁) 3 + countGe (b.drop (W₂ + X.card)) 1 - 1 := hW3_eq
        have hca_R : countGe (a.drop (W₁ + X.card)) 3 = countGe (a.drop W₁) 3 - X.card := by
          rw [ns_countGe_drop_antitone hval.1.2.2, ns_countGe_drop_antitone hval.1.2.2, Nat.sub_sub]
        have hcb_R : countGe (b.drop W₂) 1 = (b.drop W₂).length := by
          have hb'_v : IsValidSeq (b.drop W₂) := isValidSeq_drop hval.2 W₂ (by
            have : countGe (b.drop (W₂ + X.card)) 1 ≤ (b.drop (W₂ + X.card)).length := List.length_filter_le ..
            have : (b.drop (W₂ + X.card)).length = b.length - (W₂ + X.card) := List.length_drop ..
            omega)
          exact ns_countGe_one_eq_length hb'_v
        have hcb_R_eq : (b.drop W₂).length = countGe (b.drop (W₂ + X.card)) 1 + X.card := by
          have h1 := ns_countGe_drop_antitone hval.2.2.2 (W₂ + X.card) 1
          have h2 := ns_countGe_drop_antitone hval.2.2.2 W₂ 1
          omega
        set Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
        have hKs₂_sub : Ks₂ ⊆ Ks.toFinset.erase K_star := Finset.sdiff_subset
        have hsdiff_eq : (Ks.toFinset.erase K_star) \ Ks₂ = Ks₁ := Finset.sdiff_sdiff_eq_self hKs₁
        let w_sw : FitBdryL3 := {
          N := N, D := 4, hD := le_rfl, G := G, Ks := Ks, hcomp := hcomp,
          X := X, K_star := K_star, hK := hK, Ks₁ := Ks₂, hKs₁ := hKs₂_sub,
          a := b, b := a, ha := hval.2, hb := hval.1, hArr := arrows_swap (hG (a, b) hmem)
        }
        have hmc := fitBdryL3_maxcut_bound w_sw (by change 3 ≤ 4; omega)
          (by change 1 ≤ (b.drop W₂).length; omega)
          (by change (b.drop W₂).length ≤ K_star.card / 2; omega)
          (h := 3) (by omega) (by change 4 < 2 * 3; omega)
          (fun v hv => le_of_eq ((hcomp K_star hK).hdeg_G v hv))
        have hb_le : bdryDef G 4 K_star ≤ 2 := (hcomp K_star hK).hb_le
        have hmc' : countGe (a.drop (W₁ + X.card)) 3 ≤ (K_star.card / 2 + 1 - (b.drop W₂).length) +
          bdryDef G 4 K_star / 2 + tauAB H 0 2 := by
          have h1 : w_sw.b' = a.drop (W₁ + X.card) := by
            change a.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₂, K.card / 2) + X.card) = _; rw [hsdiff_eq]
          rw [h1] at hmc; exact hmc
        omega
    · push Not at h3_trap
      have hS'_le : ∀ z ∈ finsetAdd S (achievableSet Ks X), z ≤ d + Δ := fun z hz => by
        rw [finsetAdd, Finset.mem_biUnion] at hz; obtain ⟨x', hx', hz'⟩ := hz
        rw [Finset.mem_image] at hz'; obtain ⟨y', hy', rfl⟩ := hz'
        have := hS x' hx'; have := achievableSet_le_delta hnd hy'; dsimp only [Δ]; omega
      have hArr' : ArrowsFam H F' := by
        have h1 := arrowsFam_shiftFam_of_oddDegD_extract hn hm hS hG Ks hnd hdisj X
        simpa only [hw_eq, Δ, F', H] using h1
      obtain ⟨x', hx'S', u', v', hu', hv', huv', hAn', hBm', hEq'⟩ :=
        layerW_shiftFam_achieved_UV (k := 0) hn hm hS'_le (by omega : 1 ≤ 3) (by change 1 ≤ layerW F' 3; omega)
      have hx'_le : x' ≤ d + Δ := hS'_le x' hx'S'
      have hcases : (u' = 1 ∧ v' = 3) ∨ (u' = 3 ∧ v' = 1) ∨ (u' = 2 ∧ v' = 2) := by omega
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · set a' := n.drop x'; set b' := m.drop ((d + Δ) - x')
        have hca' : countGe a' 1 = countGe n 1 - x' := ns_countGe_drop_antitone hn.2.2 x' 1
        have hcb' : countGe b' 3 = countGe m 3 - ((d + Δ) - x') := ns_countGe_drop_antitone hm.2.2 _ 3
        have hmem' : (a', b') ∈ F' := by
          rw [mem_shiftFam_iff]
          refine ⟨⟨List.ne_nil_of_length_pos (by have : countGe a' 1 ≤ a'.length := List.length_filter_le ..; dsimp only; omega),
            List.ne_nil_of_length_pos (by have : countGe b' 3 ≤ b'.length := List.length_filter_le ..; dsimp only; omega)⟩,
            x', hx'S', 0, le_rfl,
            (dropSeqIter_zero (fun z hz => hn.2.1 z (List.mem_of_mem_drop hz))).symm,
            by rw [Nat.sub_zero]; exact (dropSeqIter_zero (fun z hz => hm.2.1 z (List.mem_of_mem_drop hz))).symm⟩
        have hca'_pos : 1 ≤ countGe a' 1 := by omega
        have hcb'_pos : 1 ≤ countGe b' 3 := by omega
        have htau := tauAB_ge_of_arrows (hArr' (a', b') hmem') (u := 1) (v := 3) le_rfl (by omega) hca'_pos hcb'_pos
        change countGe a' 1 + countGe b' 3 - 1 ≤ tauAB H 0 2 at htau
        change layerW F' 3 = countGe n 1 + countGe m 3 - (d + Δ + 1) at hEq'; omega
      · set a' := n.drop x'; set b' := m.drop ((d + Δ) - x')
        have hca' : countGe a' 3 = countGe n 3 - x' := ns_countGe_drop_antitone hn.2.2 x' 3
        have hcb' : countGe b' 1 = countGe m 1 - ((d + Δ) - x') := ns_countGe_drop_antitone hm.2.2 _ 1
        have hmem' : (a', b') ∈ F' := by
          rw [mem_shiftFam_iff]
          refine ⟨⟨List.ne_nil_of_length_pos (by have : countGe a' 3 ≤ a'.length := List.length_filter_le ..; dsimp only; omega),
            List.ne_nil_of_length_pos (by have : countGe b' 1 ≤ b'.length := List.length_filter_le ..; dsimp only; omega)⟩,
            x', hx'S', 0, le_rfl,
            (dropSeqIter_zero (fun z hz => hn.2.1 z (List.mem_of_mem_drop hz))).symm,
            by rw [Nat.sub_zero]; exact (dropSeqIter_zero (fun z hz => hm.2.1 z (List.mem_of_mem_drop hz))).symm⟩
        have hca'_pos : 1 ≤ countGe a' 3 := by omega
        have hcb'_pos : 1 ≤ countGe b' 1 := by omega
        have htau := tauAB_ge_of_arrows (hArr' (a', b') hmem') (u := 3) (v := 1) (by omega) le_rfl hca'_pos hcb'_pos
        change countGe a' 3 + countGe b' 1 - 1 ≤ tauAB H 2 0 at htau
        rw [tauAB_comm] at htau
        change layerW F' 3 = countGe n 3 + countGe m 1 - (d + Δ + 1) at hEq'; omega
      · have htop_copy := htop
        rw [mem_shiftFam_iff] at htop_copy
        obtain ⟨_, x_top, hx_top_S, k_top, hk0, ha_eq, hb_eq⟩ := htop_copy
        have hk_top : k_top = 0 := Nat.le_zero.mp hk0; subst hk_top; dsimp only at ha_eq hb_eq
        have ha_top_eq : a_top = n.drop x_top := by
          rw [ha_eq]; exact dropSeqIter_zero (fun z hz => hn.2.1 z (List.mem_of_mem_drop hz))
        have hb_top_eq : b_top = m.drop (d - x_top) := by
          rw [hb_eq, Nat.sub_zero]; exact dropSeqIter_zero (fun z hz => hm.2.1 z (List.mem_of_mem_drop hz))
        have hx_top_le : x_top ≤ d := hS x_top hx_top_S
        have hca_t : countGe a_top 2 = countGe n 2 - x_top := by
          rw [ha_top_eq]; exact ns_countGe_drop_antitone hn.2.2 x_top 2
        have hcb_t : countGe b_top 2 = countGe m 2 - (d - x_top) := by
          rw [hb_top_eq]; exact ns_countGe_drop_antitone hm.2.2 (d - x_top) 2
        change layerW F' 3 = _ at hEq'; omega

/-- `D = 4` subcase where layer 2 is NOT ZO-covered (hence `2 ∈ T` Branch A). -/
private theorem leaf3_d4_case_2notzo {N : ℕ} {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S 0)) (hell : ellFam (shiftFam n m d S 0) 2 = 5)
    (a_top b_top : List ℕ) (htop : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ htop).1) = 4)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ htop).2) = 2)
    (hca_top2 : 1 ≤ countGe a_top 2) (hW_ge_cb2 : countGe b_top 2 ≤ layerW (shiftFam n m d S 0) 5)
    (hW1 : 1 ≤ layerW (shiftFam n m d S 0) 5)
    {h_C : ℕ} (hh_C_mem : h_C ∈ Finset.Icc 3 4)
    (hChit_hC : max (countGe a_top h_C + b_top.length - 1) (countGe a_top (h_C - 1) + countGe b_top 2 - 1) <
      layerW (shiftFam n m d S 0) h_C)
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G 4 K)
    (he_del : G.edgeSet.ncard = 4 * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (4 - bdryDef G 4 K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard)
    (h2W_le : 2 * layerW (shiftFam n m d S 0) 5 ≤ (Ks.map (fun K => (4 - bdryDef G 4 K) / 2)).sum)
    (X : Finset (Fin N))
    (hHdeg : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks) X).degree v ≤ 3)
    (he_X : 4 * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (hW4_le : layerW (shiftFam n m d S 0) 4 ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card)
    (h2_notzo : ¬ IsZOCoveredL3 (deleteVertsEdges (delIntEdgesList G Ks) X)
      ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) (shiftFam n m d S 0) 2)
    (htrap2 : ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
      layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
        (finsetAdd S (achievableSet Ks X)) 0) 2 < layerW (shiftFam n m d S 0) 2)
    (hbrA : a_top.length + countGe b_top 2 - 1 ≤ countGe a_top 2 + b_top.length - 1) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  set F := shiftFam n m d S 0
  set w_tot := (Ks.map (fun K => (K.card - 1) / 2)).sum
  set e_const := (Ks.map (fun K => (4 - bdryDef G 4 K) / 2)).sum
  set Δ := w_tot + X.card
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  set W := layerW F 5
  have he_tot : 4 * Δ + e_const + H.edgeSet.ncard ≤ G.edgeSet.ncard := by
    omega
  have htL : targetLFam F = (∑ h ∈ Finset.Icc 1 4, layerW F h) + W := by
    rw [targetLFam_eq_sum_layerW_D (isValidFam_shiftFam hn hm d S 0) hell,
      Finset.sum_Icc_succ_top (by omega)]
  have hca_top_le : countGe a_top 2 ≤ Δ :=
    countGe_atop_two_le_of_2inT_brA hn hm hS htop hnd hcomp htrap2 hbrA
  have hW3_univ : layerW F 3 ≤ Δ + tauAB H 0 2 + W :=
    leaf3_d4_h3_universal hn hm hS hG a_top b_top htop haD hb2 hW_ge_cb2 hW1 Ks hnd hdisj hcomp X hca_top_le
  obtain ⟨x, u₂, v₂, K_star, Ks₁, hxS, hu₂, hv₂, huv₂, hK, hKs₁,
    hmem, hW2_eq, hxu_ge, hxu_le, hyv_ge, hyv_le, hst⟩ :=
    leaf3_minK_trapped_witness (D := 4) (h := 2) le_rfl le_rfl (by omega) hn hm hS hnd hcomp htrap2
  set W₁ := ∑ K ∈ Ks₁, K.card / 2
  set W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
  set a := n.drop x; set b := m.drop (d - x)
  have hval := isValidFam_shiftFam hn hm d S 0 (a, b) hmem; dsimp only at hval
  have hw_eq : (Ks.map (fun K => K.card / 2)).sum = w_tot := by
    congr 1; exact List.map_congr_left fun K hKm => by have := oddDegDComp_card_eq (hcomp K hKm); omega
  have hΔ_eq : Δ = W₁ + W₂ + X.card + K_star.card / 2 := by
    have hsum_all : ∑ K ∈ Ks.toFinset, K.card / 2 = w_tot := by rw [List.sum_toFinset _ hnd, hw_eq]
    have herase : K_star.card / 2 + ∑ K ∈ Ks.toFinset.erase K_star, K.card / 2 = w_tot := by
      rw [← hsum_all]; exact Finset.add_sum_erase Ks.toFinset (fun K => K.card / 2) (List.mem_toFinset.mpr hK)
    have hpart : W₂ + W₁ = ∑ K ∈ Ks.toFinset.erase K_star, K.card / 2 := Finset.sum_sdiff hKs₁
    dsimp only [Δ]; omega
  obtain ⟨Z, z, hH₀_deg, _, he_peel, htau_le_z, hhit_le_z⟩ := peel_deg_gt_1_layers (by omega : 2 ≤ 4) H hHdeg
  have hcases : (u₂ = 1 ∧ v₂ = 2) ∨ (u₂ = 2 ∧ v₂ = 1) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  ·
    have hW2_eq' : layerW F 2 = W₁ + W₂ + X.card + countGe (a.drop W₁) 1 + countGe (b.drop (W₂ + X.card)) 2 - 1 := hW2_eq
    have hca1 : countGe (a.drop W₁) 1 = (a.drop W₁).length := by
      have ha'_v : IsValidSeq (a.drop W₁) := isValidSeq_drop hval.1 W₁ (by
        have : countGe (a.drop W₁) 1 ≤ (a.drop W₁).length := List.length_filter_le ..
        have : (a.drop W₁).length = a.length - W₁ := List.length_drop ..; omega)
      exact ns_countGe_one_eq_length ha'_v
    have hs_pos : 1 ≤ (a.drop W₁).length := by omega
    have ht_pos : 1 ≤ (b.drop (W₂ + X.card)).length := by
      have : countGe (b.drop (W₂ + X.card)) 2 ≤ (b.drop (W₂ + X.card)).length := List.length_filter_le ..; omega
    have hst_len : K_star.card / 2 + 2 ≤ (a.drop W₁).length + (b.drop (W₂ + X.card)).length := by
      have : countGe (b.drop (W₂ + X.card)) 2 ≤ (b.drop (W₂ + X.card)).length := List.length_filter_le ..; omega
    have hfitA : excessSum (a.drop W₁) + 2 * (a.drop W₁).length ≤ K_star.card := by
      by_contra hnf; push Not at hnf
      exact h2_notzo (leaf3_minK_zo_of_nonfit_or_evenTrig (D := 4) (h := 2) le_rfl le_rfl
        (isValidFam_shiftFam hn hm d S 0) hG hnd hcomp hmem le_rfl (by omega) rfl hK hKs₁
        hW2_eq (by change 1 ≤ countGe (a.drop W₁) 1; omega) hxu_le
        (by change 1 ≤ countGe (b.drop (W₂ + X.card)) 2; omega)
        (by change countGe (b.drop (W₂ + X.card)) 2 ≤ K_star.card / 2; omega)
        (Or.inl ⟨rfl, by change K_star.card < excessSum (a.drop W₁) + 2 * (a.drop W₁).length; omega⟩))
    by_cases hfitB : excessSum (b.drop (W₂ + X.card)) + 2 * (b.drop (W₂ + X.card)).length ≤ K_star.card
    · exact leaf3_bothFit_close_of_not_pure_u1 le_rfl hn hm hS hG hell htop hca_top2
        hh_C_mem hChit_hC hnd hcomp he_del he_X (by change W ≤ e_const; omega) hK hKs₁ hmem hs_pos ht_pos
        hfitA hfitB hst_len Z (by change Z.card + (deleteVertsEdges H Z).edgeSet.ncard ≤ H.edgeSet.ncard; omega) (Or.inl hbrA)
    · push Not at hfitB
      let w : FitBdryL3 := {
        N := N, D := 4, hD := le_rfl, G := G, Ks := Ks, hcomp := hcomp,
        X := X, K_star := K_star, hK := hK, Ks₁ := Ks₁, hKs₁ := hKs₁,
        a := a, b := b, ha := hval.1, hb := hval.2, hArr := hG (a, b) hmem
      }
      have hs_le_ZH₀ : w.a'.length - 1 ≤ Z.card + (deleteVertsEdges w.H Z).edgeSet.ncard :=
        fitBdryL3_notfit_implies_s_le_ZH₀ w hs_pos
          (by change K_star.card < 2 * (b.drop (W₂ + X.card)).length + excessSum (b.drop (W₂ + X.card)); omega) Z
      have hW1_bd : layerW F 1 + w.w_star ≤ Δ + w.a'.length + w.b'.length - 1 := by
        have ⟨u₁, v₁, hu₁, hv₁, huv₁, hle₁, _⟩ :=
          layerW_shiftFam_uv_on_witness (X := X) hn hm hS htop hnd hcomp hK hKs₁ hmem hs_pos le_rfl
        have : u₁ = 1 := by omega
        have : v₁ = 1 := by omega
        subst_vars
        have hb'_v : IsValidSeq w.b' := isValidSeq_drop hval.2 (W₂ + X.card) (by
          have : (b.drop (W₂ + X.card)).length = b.length - (W₂ + X.card) := List.length_drop ..; omega)
        have hcb1 : countGe w.b' 1 = w.b'.length := ns_countGe_one_eq_length hb'_v
        have hle₁' : layerW F 1 + w.w_star + 1 ≤ Δ + countGe w.a' 1 + countGe w.b' 1 := hle₁
        have hca1' : countGe w.a' 1 = w.a'.length := hca1; omega
      rw [htL]
      exact fitBdryL3_master_of_le_ZH0 w F Δ W e_const le_rfl he_tot hs_pos hfitA hW1_bd
        {2} (Finset.singleton_subset_iff.mpr (Finset.mem_Icc.mpr ⟨le_rfl, by change 2 ≤ 4; omega⟩))
        (fun h hh => by
          have heq : h = 2 := Finset.mem_singleton.mp hh; subst heq
          change layerW F 2 ≤ Δ + (countGe (b.drop (W₂ + X.card)) 2 - (K_star.card / 2 + 1 - (a.drop W₁).length)); omega)
        (fun h => if h = 3 then W else 0)
        (by have hsd : Finset.Icc 2 w.D \ {2} = {3, 4} := by change Finset.Icc 2 4 \ {2} = {3, 4}; decide
            rw [hsd]; simp; omega)
        (fun h hh => by
          have : h = 3 ∨ h = 4 := by
            simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_singleton] at hh
            change (2 ≤ h ∧ h ≤ 4) ∧ h ≠ 2 at hh; omega
          rcases this with rfl | rfl
          · exact ⟨0, 2, rfl, Or.inl rfl, by simp; exact hW3_univ⟩
          · exact ⟨0, 3, rfl, Or.inl rfl, by simp; omega⟩)
        Z z hH₀_deg (by change (∑ h ∈ Finset.Icc 2 4, z h) + Z.card + (deleteVertsEdges H Z).edgeSet.ncard ≤ H.edgeSet.ncard; omega)
        htau_le_z hhit_le_z hs_le_ZH₀
  ·
    have hW2_eq' : layerW F 2 = W₁ + W₂ + X.card + countGe (a.drop W₁) 2 + countGe (b.drop (W₂ + X.card)) 1 - 1 := hW2_eq
    have hca_R : countGe (a.drop (W₁ + X.card)) 2 = countGe (a.drop W₁) 2 - X.card := by
      rw [ns_countGe_drop_antitone hval.1.2.2, ns_countGe_drop_antitone hval.1.2.2, Nat.sub_sub]
    have hcb_R : countGe (b.drop W₂) 1 = (b.drop W₂).length := by
      have hb'_v : IsValidSeq (b.drop W₂) := isValidSeq_drop hval.2 W₂ (by
        have : countGe (b.drop (W₂ + X.card)) 1 ≤ (b.drop (W₂ + X.card)).length := List.length_filter_le ..
        have : (b.drop (W₂ + X.card)).length = b.length - (W₂ + X.card) := List.length_drop ..
        omega)
      exact ns_countGe_one_eq_length hb'_v
    have hcb_R_eq : (b.drop W₂).length = countGe (b.drop (W₂ + X.card)) 1 + X.card := by
      have h1 := ns_countGe_drop_antitone hval.2.2.2 (W₂ + X.card) 1
      have h2 := ns_countGe_drop_antitone hval.2.2.2 W₂ 1
      omega
    have hs_pos_R : 1 ≤ (a.drop (W₁ + X.card)).length := by
      have : countGe (a.drop (W₁ + X.card)) 2 ≤ (a.drop (W₁ + X.card)).length := List.length_filter_le ..; omega
    have ht_pos_R : 1 ≤ (b.drop W₂).length := by omega
    have hst_R : K_star.card / 2 + 2 ≤ (a.drop (W₁ + X.card)).length + (b.drop W₂).length := by
      have : countGe (a.drop (W₁ + X.card)) 2 ≤ (a.drop (W₁ + X.card)).length := List.length_filter_le ..; omega
    set Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
    have hKs₂_sub : Ks₂ ⊆ Ks.toFinset.erase K_star := Finset.sdiff_subset
    have hsdiff_eq : (Ks.toFinset.erase K_star) \ Ks₂ = Ks₁ := Finset.sdiff_sdiff_eq_self hKs₁
    have hfitB_R : excessSum (b.drop W₂) + 2 * (b.drop W₂).length ≤ K_star.card := by
      by_contra hnf; push Not at hnf
      have hFsw_val : IsValidFam (F.image Prod.swap) := fun p hp => by
        rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
        exact ⟨(isValidFam_shiftFam hn hm d S 0 q hq).2, (isValidFam_shiftFam hn hm d S 0 q hq).1⟩
      have hGsw : ArrowsFam G (F.image Prod.swap) := fun p hp => by
        rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩; exact arrows_swap (hG q hq)
      have hzo' := leaf3_minK_zo_of_nonfit_or_evenTrig (D := 4) (h := 2) (X_min := X) (u := 1) (v := 2)
        le_rfl le_rfl hFsw_val hGsw hnd hcomp (Finset.mem_image.mpr ⟨(a, b), hmem, rfl⟩)
        le_rfl (by omega) rfl hK hKs₂_sub
        (by rw [layerW_image_swap, hsdiff_eq]; change layerW F 2 = W₂ + W₁ + X.card + countGe (b.drop W₂) 1 + countGe (a.drop (W₁ + X.card)) 2 - 1; omega)
        (by change 1 ≤ countGe (b.drop W₂) 1; omega) (by change countGe (b.drop W₂) 1 ≤ K_star.card / 2; omega)
        (by rw [hsdiff_eq]; change 1 ≤ countGe (a.drop (W₁ + X.card)) 2; omega)
        (by rw [hsdiff_eq]; change countGe (a.drop (W₁ + X.card)) 2 ≤ K_star.card / 2; omega)
        (Or.inl ⟨rfl, by change K_star.card < excessSum (b.drop W₂) + 2 * (b.drop W₂).length; omega⟩)
      rcases hzo' with ⟨α, β, h1, h2, h3⟩; rw [layerW_image_swap] at h3
      exact h2_notzo ⟨α, β, h1, h2, h3⟩
    by_cases hfitA_R : excessSum (a.drop (W₁ + X.card)) + 2 * (a.drop (W₁ + X.card)).length ≤ K_star.card
    · exact leaf3_bothFit_red_close_of_not_pure_u1 le_rfl hn hm hS hG hell htop hca_top2
        hh_C_mem hChit_hC hnd hcomp he_del he_X (by change W ≤ e_const; omega) hK hKs₁ hmem hs_pos_R ht_pos_R
        hfitA_R hfitB_R hst_R Z (by change Z.card + (deleteVertsEdges H Z).edgeSet.ncard ≤ H.edgeSet.ncard; omega) (Or.inl hbrA)
    · push Not at hfitA_R
      let w_sw : FitBdryL3 := {
        N := N, D := 4, hD := le_rfl, G := G, Ks := Ks, hcomp := hcomp,
        X := X, K_star := K_star, hK := hK, Ks₁ := Ks₂, hKs₁ := hKs₂_sub,
        a := b, b := a, ha := hval.2, hb := hval.1, hArr := arrows_swap (hG (a, b) hmem)
      }
      have ht_le_ZH₀ : (b.drop W₂).length - 1 ≤ Z.card + (deleteVertsEdges H Z).edgeSet.ncard := by
        have hnf_sw : w_sw.K_star.card < 2 * w_sw.b'.length + excessSum w_sw.b' := by
          change K_star.card < 2 * (a.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₂, K.card / 2) + X.card)).length +
            excessSum (a.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₂, K.card / 2) + X.card))
          rw [hsdiff_eq]; change K_star.card < 2 * (a.drop (W₁ + X.card)).length + excessSum (a.drop (W₁ + X.card)); omega
        exact fitBdryL3_notfit_implies_s_le_ZH₀ w_sw ht_pos_R hnf_sw Z
      have hW1_bd : layerW F 1 + K_star.card / 2 ≤ Δ + (b.drop W₂).length + (a.drop (W₁ + X.card)).length - 1 := by
        by_cases hW1_0 : layerW F 1 = 0
        · omega
        · obtain ⟨x₁, hx₁S, u₁, v₁, hu₁, hv₁, huv₁, hAn, hBm, hEq⟩ :=
            layerW_shiftFam_achieved_UV (k := 0) hn hm hS le_rfl (Nat.pos_of_ne_zero hW1_0)
          have : u₁ = 1 := by omega
          have : v₁ = 1 := by omega
          subst_vars
          have hx₁_le : x₁ ≤ d := hS x₁ hx₁S
          set a₁ := n.drop x₁; set b₁ := m.drop (d - x₁)
          have hca₁ : countGe a₁ 1 = countGe n 1 - x₁ := ns_countGe_drop_antitone hn.2.2 x₁ 1
          have hcb₁ : countGe b₁ 1 = countGe m 1 - (d - x₁) := ns_countGe_drop_antitone hm.2.2 (d - x₁) 1
          have hmem₁ : (a₁, b₁) ∈ F := by
            rw [mem_shiftFam_iff]
            refine ⟨⟨List.ne_nil_of_length_pos (by have : countGe a₁ 1 ≤ a₁.length := List.length_filter_le ..; dsimp only; omega),
              List.ne_nil_of_length_pos (by have : countGe b₁ 1 ≤ b₁.length := List.length_filter_le ..; dsimp only; omega)⟩,
              x₁, hx₁S, 0, le_rfl,
              (dropSeqIter_zero (fun z hz => hn.2.1 z (List.mem_of_mem_drop hz))).symm,
              by rw [Nat.sub_zero]; exact (dropSeqIter_zero (fun z hz => hm.2.1 z (List.mem_of_mem_drop hz))).symm⟩
          have htr := shiftFam_uv_le_of_mem hn hm hS hmem hmem₁ (u := 1) (v := 1) (by omega) (by omega)
          have hca_l : countGe a 1 = a.length := ns_countGe_one_eq_length hval.1
          have hcb_l : countGe b 1 = b.length := ns_countGe_one_eq_length hval.2
          have hda : (a.drop (W₁ + X.card)).length = a.length - (W₁ + X.card) := List.length_drop ..
          have hdb : (b.drop W₂).length = b.length - W₂ := List.length_drop ..
          change layerW F 1 = _ at hEq; omega
      rw [htL]
      exact fitBdryL3_master_of_le_ZH0_red le_rfl hcomp hK hKs₁ a b hval.1 hval.2 (hG (a, b) hmem)
        F Δ W e_const he_tot ht_pos_R hfitB_R hW1_bd {2} (by decide)
        (fun h hh => by
          have heq : h = 2 := Finset.mem_singleton.mp hh; subst heq
          change layerW F 2 ≤ Δ + (countGe (a.drop (W₁ + X.card)) 2 - (K_star.card / 2 + 1 - (b.drop W₂).length)); omega)
        (fun h => if h = 3 then W else 0)
        (by have hsd : Finset.Icc 2 4 \ {2} = {3, 4} := by decide
            rw [hsd]; simp; omega)
        (fun h hh => by
          have : h = 3 ∨ h = 4 := by
            simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_singleton] at hh; omega
          rcases this with rfl | rfl
          · exact ⟨0, 2, rfl, Or.inl rfl, by simp; exact hW3_univ⟩
          · exact ⟨0, 3, rfl, Or.inl rfl, by simp; omega⟩)
        Z z hH₀_deg (by change (∑ h ∈ Finset.Icc 2 4, z h) + Z.card + (deleteVertsEdges H Z).edgeSet.ncard ≤ H.edgeSet.ncard; omega)
        htau_le_z hhit_le_z ht_le_ZH₀

/-- The `D = 4` case with `C_hit ≠ ∅` holds for all `W ≥ 1`. -/
theorem leaf3_d4_chit_close {N : ℕ} {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S 0)) (hell : ellFam (shiftFam n m d S 0) 2 = 5)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    (a_top b_top : List ℕ) (htop : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ htop).1) = 4)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ htop).2) = 2)
    (hChit : ∃ h ∈ Finset.Icc 3 4,
      max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1) + countGe b_top 2 - 1) <
      layerW (shiftFam n m d S 0) h)
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint) (hK2 : 2 ≤ Ks.length)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G 4 K)
    (he_del : G.edgeSet.ncard = 4 * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (4 - bdryDef G 4 K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard)
    (hWtop_2e : 4 * layerW (shiftFam n m d S 0) 5 ≤
      2 * (Ks.map (fun K => (4 - bdryDef G 4 K) / 2)).sum)
    (X : Finset (Fin N))
    (hHdeg : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks) X).degree v ≤ 3)
    (he_X : 4 * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (h1_hit : ∃ y ∈ achievableSet Ks X, y < a_top.length ∧
      ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) - y < b_top.length)
    (hWD_bd : layerW (shiftFam n m d S 0) 4 + X.card + 1 ≤
      (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card)
    (hrem_branch :
      (((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
          layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
            (finsetAdd S (achievableSet Ks X)) 0) 2 <
        layerW (shiftFam n m d S 0) 2 ∧
        a_top.length + countGe b_top 2 - 1 ≤ countGe a_top 2 + b_top.length - 1) ∨
      (layerW (shiftFam n m d S 0) 2 ≤
          ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
          layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
            (finsetAdd S (achievableSet Ks X)) 0) 2 ∧
        ∃ h_min ∈ Finset.Icc 3 3,
          ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
            layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
              (finsetAdd S (achievableSet Ks X)) 0) h_min <
            layerW (shiftFam n m d S 0) h_min ∧
          (∀ h ∈ Finset.Icc 1 (h_min - 1),
            layerW (shiftFam n m d S 0) h ≤
              ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
              layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
                (finsetAdd S (achievableSet Ks X)) 0) h) ∧
          ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) + layerW (shiftFam n m d S 0) 5 ≤
            layerW (shiftFam n m d S 0) h_min)) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  set F := shiftFam n m d S 0
  set Δ := (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  have hval_top := isValidFam_shiftFam hn hm d S 0 (a_top, b_top) htop; dsimp only at hval_top
  have hca_top4 : 1 ≤ countGe a_top 4 := by
    have hpos := isValidSeq_length_pos hval_top.1
    cases h_eq : a_top with
    | nil => simp [h_eq] at hpos
    | cons x xs => simp only [h_eq, List.getElem_cons_zero] at haD; simp [countGe, haD]
  have hca_top2 : 1 ≤ countGe a_top 2 := by
    have := ns_countGe_antitone a_top (by omega : 2 ≤ 4); omega
  have hcb_top2 : 1 ≤ countGe b_top 2 := by
    have hpos := isValidSeq_length_pos hval_top.2
    cases h_eq : b_top with
    | nil => simp [h_eq] at hpos
    | cons x xs => simp only [h_eq, List.getElem_cons_zero] at hb2; simp [countGe, hb2]
  have hW_ge_cb2 : countGe b_top 2 ≤ layerW F 5 := by
    have hsing := layerW_singleton_ge_of_countGe hval_top.1 hval_top.2 hca_top4 hcb_top2
    have hsup : layerW ({(a_top, b_top)} : Finset (List ℕ × List ℕ)) 5 ≤ layerW F 5 := by
      rw [layerW_eq_sup_singleton (isValidFam_shiftFam hn hm d S 0) 5 (by omega)]
      exact Finset.le_sup (f := fun p => layerW ({p} : Finset (List ℕ × List ℕ)) 5) htop
    change countGe a_top 4 + countGe b_top 2 - 1 ≤ layerW ({(a_top, b_top)} : Finset (List ℕ × List ℕ)) 5 at hsing
    omega
  have hW1 : 1 ≤ layerW F 5 := by omega
  have h2W_le : 2 * layerW F 5 ≤ (Ks.map (fun K => (4 - bdryDef G 4 K) / 2)).sum := by omega
  have hΔ_pos : 1 ≤ Δ := by
    cases hKeq : Ks with
    | nil => simp [hKeq] at hK2
    | cons K Ks' =>
      have hc := (hcomp K (by simp [hKeq])).hge
      simp only [Δ, hKeq, List.map_cons, List.sum_cons]; omega
  have h1_untrap := layerW_one_untrapped_of_h1_hit hn hm hS htop hnd hcomp h1_hit
  have hW4_le : layerW F 4 ≤ Δ := by omega
  have h4_zo : IsZOCoveredL3 H Δ F 4 := ⟨0, 3, rfl, Or.inl rfl, by omega⟩
  obtain ⟨h_C, hh_C_mem, hChit_hC⟩ := hChit
  by_cases h2_zo : IsZOCoveredL3 H Δ F 2
  · exact leaf3_d4_case_2zo hn hm hS hG hell hIH a_top b_top htop haD hb2
      hca_top2 hW_ge_cb2 hW1 hh_C_mem hChit_hC Ks hnd hdisj hcomp he_del h2W_le X hHdeg he_X
      hΔ_pos h1_untrap h2_zo hW4_le h4_zo hrem_branch
  · have htrap2 : Δ + layerW (shiftFam n m (d + Δ) (finsetAdd S (achievableSet Ks X)) 0) 2 < layerW F 2 := by
      by_contra h2u; push Not at h2u
      exact h2_zo (not_trapped_two_isZO hn hm hS hG hnd hdisj hcomp h2u)
    have hbrA : a_top.length + countGe b_top 2 - 1 ≤ countGe a_top 2 + b_top.length - 1 := by
      rcases hrem_branch with ⟨_, hbr⟩ | ⟨h2u, _⟩
      · exact hbr
      · omega
    exact leaf3_d4_case_2notzo hn hm hS hG hell a_top b_top htop haD hb2 hca_top2 hW_ge_cb2 hW1
      hh_C_mem hChit_hC Ks hnd hdisj hcomp he_del h2W_le X hHdeg he_X hW4_le h2_zo htrap2 hbrA

end Erdos561
