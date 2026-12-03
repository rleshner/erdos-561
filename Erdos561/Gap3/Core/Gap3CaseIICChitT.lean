module

public import Erdos561.Gap3.Core.Gap3CaseITools

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-- Peeling vertices of degree at least two pays for a maximum matching and a set
whose deletion leaves maximum degree one. -/
lemma matchingNum_add_tauK_one_le_edges {N : ℕ} (H_2 : SimpleGraph (Fin N)) :
    matchingNum H_2 + tauK H_2 1 ≤ H_2.edgeSet.ncard := by
  obtain ⟨U_2, _, _, hU2_e, hU2_end⟩ := greedy_peel_deg_ge H_2 (d_min := 2) (by omega) N
  set H_mid := deleteVertsEdges H_2 U_2
  have hdeg1 : ∀ v : Fin N, H_mid.degree v ≤ 1 := by
    rcases hU2_end with hfull | hdeg1
    · intro v
      have hUall : U_2 = Finset.univ := Finset.eq_univ_of_card U_2 (by simp [hfull])
      have h0 : H_mid.degree v = 0 := by
        rw [← H_mid.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro w hw; rw [SimpleGraph.mem_neighborFinset] at hw
        exact hw.2.1 (hUall ▸ Finset.mem_univ v)
      omega
    · intro v; have := hdeg1 v; omega
  have htau1_le : tauK H_2 1 ≤ U_2.card := by
    unfold tauK
    exact Nat.sInf_le ⟨U_2, rfl, (hasABColoring_zero_iff H_mid 1).mpr hdeg1⟩
  have hnu_le : matchingNum H_2 ≤ U_2.card + H_mid.edgeSet.ncard := by
    obtain ⟨M, hMle, hMdeg, hMcard⟩ := hasMatchingOfSize_matchingNum H_2
    have hsplit : M.edgeFinset ⊆
        (M.edgeFinset.filter (fun e => ∃ u ∈ U_2, u ∈ e)) ∪ H_mid.edgeFinset := by
      intro e he
      induction e using Sym2.ind with
      | _ x y =>
        have hMxy : M.Adj x y := M.mem_edgeFinset.mp he
        by_cases hx : x ∈ U_2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, x, hx, Sym2.mem_mk_left ..⟩)
        · by_cases hy : y ∈ U_2
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, y, hy, Sym2.mem_mk_right ..⟩)
          · exact Finset.mem_union_right _ (H_mid.mem_edgeFinset.mpr ⟨hMle hMxy, hx, hy⟩)
    have hhit_le : (M.edgeFinset.filter (fun e => ∃ u ∈ U_2, u ∈ e)).card ≤ U_2.card := by
      let S_hit := M.edgeFinset.filter (fun e => ∃ u ∈ U_2, u ∈ e)
      by_cases hSne : S_hit.Nonempty
      · obtain ⟨e0, he0⟩ := hSne
        obtain ⟨u0, _, _⟩ := (Finset.mem_filter.mp he0).2
        have hex : ∀ e ∈ S_hit, ∃ u ∈ U_2, u ∈ e := fun e he => (Finset.mem_filter.mp he).2
        choose f hfU hfe using hex
        refine Finset.card_le_card_of_injOn (fun e => if he : e ∈ S_hit then f e he else u0) ?_ ?_
        · intro e he; have he' := Finset.mem_coe.mp he; dsimp only; rw [dif_pos he']
          exact Finset.mem_coe.mpr (hfU e he')
        · intro e1 he1 e2 he2 hEq
          have he1' := Finset.mem_coe.mp he1; have he2' := Finset.mem_coe.mp he2
          dsimp only at hEq; rw [dif_pos he1', dif_pos he2'] at hEq
          set u := f e1 he1'
          have hu1 : u ∈ e1 := hfe e1 he1'
          have hu2 : u ∈ e2 := hEq ▸ hfe e2 he2'
          have hM1 := M.mem_edgeFinset.mp (Finset.mem_filter.mp he1').1
          have hM2 := M.mem_edgeFinset.mp (Finset.mem_filter.mp he2').1
          obtain ⟨v1, he1_eq⟩ := Sym2.mem_iff_exists.mp hu1
          obtain ⟨v2, he2_eq⟩ := Sym2.mem_iff_exists.mp hu2
          rw [he1_eq] at hM1; rw [he2_eq] at hM2
          have h1 : v1 ∈ M.neighborFinset u := (M.mem_neighborFinset u v1).mpr hM1
          have h2 : v2 ∈ M.neighborFinset u := (M.mem_neighborFinset u v2).mpr hM2
          have hcard1 : (M.neighborFinset u).card ≤ 1 := by rw [M.card_neighborFinset_eq_degree]; exact hMdeg u
          have hv12 : v1 = v2 := Finset.card_le_one.mp hcard1 v1 h1 v2 h2
          rw [he1_eq, he2_eq, hv12]
      · rw [Finset.not_nonempty_iff_eq_empty] at hSne
        change S_hit.card ≤ U_2.card; rw [hSne]; simp
    have hcard_le := le_trans (Finset.card_le_card hsplit) (Finset.card_union_le ..)
    rw [← M.coe_edgeFinset, Set.ncard_coe_finset] at hMcard
    rw [← H_mid.coe_edgeFinset, Set.ncard_coe_finset]
    omega
  omega

/-- Subadditivity of `tauK`: `tauK H 1 ≤ U.card + tauK (deleteVertsEdges H U) 1`. -/
lemma tauK_one_le_add_deleteVertsEdges {N : ℕ} (H : SimpleGraph (Fin N)) (U : Finset (Fin N)) :
    tauK H 1 ≤ U.card + tauK (deleteVertsEdges H U) 1 := by
  have hne : {k : ℕ | ∃ W : Finset (Fin N), W.card = k ∧ HasABColoring (deleteVertsEdges (deleteVertsEdges H U) W) 1 0}.Nonempty := by
    refine ⟨N, Finset.univ, by simp, (hasABColoring_zero_iff _ 1).mpr (fun v => ?_)⟩
    have h0 : (deleteVertsEdges (deleteVertsEdges H U) Finset.univ).degree v = 0 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro w hw; rw [SimpleGraph.mem_neighborFinset] at hw; exact hw.2.1 (Finset.mem_univ v)
    omega
  obtain ⟨W, hWcard, hWcol⟩ := Nat.sInf_mem hne
  have hdel_eq : deleteVertsEdges H (U ∪ W) = deleteVertsEdges (deleteVertsEdges H U) W := by
    ext x y; simp only [deleteVertsEdges, Finset.mem_union, not_or]; tauto
  have hle : tauK H 1 ≤ (U ∪ W).card := by
    unfold tauK; exact Nat.sInf_le ⟨U ∪ W, rfl, by rw [hdel_eq]; exact hWcol⟩
  have hunion := Finset.card_union_le U W
  have hW_eq : W.card = tauK (deleteVertsEdges H U) 1 := hWcard
  omega

/-- For ANY valid family `F'` arrowed by `H`, `layerW F' 2 ≤ tauK H 1`!
(Because `h = 2` ONLY has `(2, 1)` and `(1, 2)` — zero Lovász needed!) -/
lemma layerW_two_le_tauK1 {N : ℕ} {H : SimpleGraph (Fin N)}
    {F' : Finset (List ℕ × List ℕ)} (hF'_val : IsValidFam F') (hArr : ArrowsFam H F') :
    layerW F' 2 ≤ tauK H 1 := by
  by_cases hW0 : layerW F' 2 = 0
  · omega
  · have hpos2 : 0 < layerW F' 2 := by omega
    have hne_W : ((Finset.Icc 2 (lenFam F' + 1)).filter (fun k => 2 ≤ ellFam F' k)).Nonempty :=
      Finset.card_pos.mp hpos2
    obtain ⟨k_max, hk_mem, hk_ge⟩ := Finset.exists_max_image _ id hne_W
    have hk_lb : layerW F' 2 + 1 ≤ k_max := by
      have hsub : (Finset.Icc 2 (lenFam F' + 1)).filter (fun k => 2 ≤ ellFam F' k) ⊆ Finset.Icc 2 k_max :=
        fun j hj => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1, hk_ge j hj⟩
      have hc := Finset.card_le_card hsub; rw [Nat.card_Icc] at hc
      change layerW F' 2 ≤ k_max + 1 - 2 at hc; omega
    have hk_ell : 2 ≤ ellFam F' k_max := (Finset.mem_filter.mp hk_mem).2
    have hF'_ne : F'.Nonempty := by
      by_contra hne; rw [Finset.not_nonempty_iff_eq_empty] at hne
      have : ellFam F' k_max = 0 := by simp [ellFam, hne]
      omega
    obtain ⟨p, hpF', hp_ell⟩ := Finset.exists_mem_eq_sup F' hF'_ne (fun q : List ℕ × List ℕ => ellPair q.1 q.2 k_max)
    have hp_ell' : 2 ≤ ellPair p.1 p.2 k_max := by
      change ellFam F' k_max = ellPair p.1 p.2 k_max at hp_ell; omega
    let S_k := (Finset.univ : Finset (Fin p.1.length × Fin p.2.length)).filter
      (fun q => q.1.val + 1 + (q.2.val + 1) = k_max)
    have hSk_ne : S_k.Nonempty := by
      by_contra hne; rw [Finset.not_nonempty_iff_eq_empty] at hne
      have : ellPair p.1 p.2 k_max = 0 := by unfold ellPair ell; change S_k.sup _ = 0; rw [hne]; simp
      omega
    obtain ⟨⟨i, j⟩, hij, hij_eq⟩ := Finset.exists_mem_eq_sup S_k hSk_ne (fun q => p.1[q.1] + p.2[q.2] - 1)
    have hk_eq : i.val + 1 + (j.val + 1) = k_max := (Finset.mem_filter.mp hij).2
    have hval : 2 ≤ p.1[i] + p.2[j] - 1 := by
      change ellPair p.1 p.2 k_max = p.1[i] + p.2[j] - 1 at hij_eq; omega
    have hp1_v := (hF'_val p hpF').1
    have hp2_v := (hF'_val p hpF').2
    have h1p : 1 ≤ p.1[i] := isValidSeq_pos hp1_v i
    have h2p : 1 ≤ p.2[j] := isValidSeq_pos hp2_v j
    by_cases hu2 : 2 ≤ p.1[i]
    · have hi_lt : i.val < countGe p.1 2 := (getElem_ge_iff_lt_countGe hp1_v.2.2 i.isLt 2).mp hu2
      have htau := tauK_ge_of_arrows_left hp2_v (hArr p hpF') (k := 1) (by rw [show (1 : ℕ) + 1 = 2 by rfl]; omega)
      rw [show (1 : ℕ) + 1 = 2 by rfl] at htau
      omega
    · have hv2 : 2 ≤ p.2[j] := by omega
      have hj_lt : j.val < countGe p.2 2 := (getElem_ge_iff_lt_countGe hp2_v.2.2 j.isLt 2).mp hv2
      have htau := tauK_ge_of_arrows_right hp1_v (hArr p hpF') (k := 1) (by rw [show (1 : ℕ) + 1 = 2 by rfl]; omega)
      rw [show (1 : ℕ) + 1 = 2 by rfl] at htau
      omega

end Erdos561
