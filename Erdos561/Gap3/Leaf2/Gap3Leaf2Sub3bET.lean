module

public import Erdos561.Gap3.Leaf2.Gap3Leaf2RegimeIIB
public import Erdos561.Gap3.Leaf2.Gap3Leaf2Sub3Helpers

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-- `H_out` degree-≤-2 graph bounds involving `tau1_out := tauK H_out 1`. -/
lemma sub3b_Hout_tau1_bounds {N : ℕ} {G : SimpleGraph (Fin N)}
    {K_star X U : Finset (Fin N)}
    (hH2_deg2 : ∀ v : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) U).degree v ≤ 2) :
    let H_2 := deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) U
    let H_out := deleteVertsEdges H_2 K_star
    let e := H_2.edgeSet.ncard
    let tau1 := tauK H_2 1
    let nu_out := matchingNum H_out
    let tau1_out := tauK H_out 1
    let b2 := bdryEdgeCount H_2 K_star
    tau1_out ≤ tau1 ∧ tau1_out ≤ nu_out ∧ nu_out + tau1_out + b2 ≤ e ∧
      e ≤ b2 + nu_out + 2 * tau1_out := by
  intro H_2 H_out e tau1 nu_out tau1_out b2
  have hHout_deg2 : ∀ v : Fin N, H_out.degree v ≤ 2 := fun v =>
    le_trans (degree_le_of_le (deleteVertsEdges_le H_2 K_star)) (hH2_deg2 v)
  have h1 : tau1_out ≤ tau1 := tauK_mono_subgraph (deleteVertsEdges_le H_2 K_star) 1
  have h2 : tau1_out ≤ nu_out := deg_le_two_tauK1_le_matchingNum hHout_deg2
  have h3 : nu_out + tau1_out ≤ H_out.edgeSet.ncard := matchingNum_add_tauK_one_le_edges H_out
  have h4 : H_out.edgeSet.ncard ≤ nu_out + 2 * tau1_out := deg_le_two_e_le_nu_add_two_tau1 hHout_deg2
  have he : H_out.edgeSet.ncard + b2 = e := Hout_edges_add_bdry
  exact ⟨h1, h2, by linarith only [h3, he], by linarith only [h4, he]⟩

/-- `R_H` and `R_V1` `E_T` bounds from `red_Kstar_SR_RH_ET_bound` (for `1 ≤ E_T`). -/
theorem sub3b_ET_RV1_RH_bounds {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {K_star X : Finset (Fin N)} (hK : OddDegDComp G D K_star)
    {Us : ℕ → Finset (Fin N)}
    (hUs_deg : ∀ h ∈ Finset.Icc 3 (D - 1), ∀ v : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us h)).degree v ≤ h - 1)
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hb2 : b[0]'(isValidSeq_length_pos hb) = 2)
    (hArr : Arrows G (starForestL a) (starForestL b))
    (hsp_pos : K_star.card / 2 + X.card < a.length)
    {T : Finset ℕ} (hT_sub : T ⊆ Finset.Icc 3 (D - 1))
    (hET_pos : 1 ≤ ∑ h ∈ T, (countGe a h - 1 - X.card - (Us h).card)) :
    let w := K_star.card / 2; let r := X.card; let U := (Us 3).card
    let H_2 := deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us 3)
    let e := H_2.edgeSet.ncard; let nu := matchingNum H_2; let tau1 := tauK H_2 1
    let sp := a.length - (w + r); let t := b.length
    let E_T := ∑ h ∈ T, (countGe a h - 1 - r - (Us h).card)
    (2 * sp + 2 * t + E_T + 2 * tau1 ≤ 2 * U + 2 * e + 1) ∧
    (2 * sp + 2 * t + E_T ≤ 2 * U + 2 * nu + 3) ∧
    (2 * sp + E_T + 1 ≤ 2 * U + 2 * tau1) := by
  intro w r U H_2 e nu tau1 sp t E_T
  have hH2_deg2 : ∀ v : Fin N, H_2.degree v ≤ 2 :=
    hUs_deg 3 (Finset.mem_Icc.mpr ⟨le_rfl, by clear * - hD; omega⟩)
  have hsp_eq : sp + w + r = a.length := by
    have : sp + (w + r) = a.length := Nat.sub_add_cancel (le_of_lt hsp_pos)
    linarith only [this]
  set q := sp + E_T / 2
  set q_U := min q U
  set q_H := q - q_U
  have hqH_le : q_H ≤ nu := by
    by_contra hgt; push Not at hgt
    rcases hArr G le_rfl with ⟨⟨cA⟩⟩ | ⟨⟨cB⟩⟩
    · have hcov : ∀ x y, G.Adj x y → (x ∈ K_star ∧ y ∈ K_star) ∨ x ∈ X ∪ Us 3 ∨ y ∈ X ∪ Us 3 ∨ H_2.Adj x y :=
        fun x y hGxy => by
          by_cases hK' : x ∈ K_star ∧ y ∈ K_star; exact Or.inl hK'
          by_cases hx : x ∈ X ∪ Us 3; exact Or.inr (Or.inl hx)
          by_cases hy : y ∈ X ∪ Us 3; exact Or.inr (Or.inr (Or.inl hy))
          exact Or.inr (Or.inr (Or.inr ⟨⟨⟨hGxy, fun h => hK' ⟨h.1, h.2.1⟩⟩,
            fun h => hx (Finset.mem_union_left _ h), fun h => hy (Finset.mem_union_left _ h)⟩,
            fun h => hx (Finset.mem_union_right _ h), fun h => hy (Finset.mem_union_right _ h)⟩))
      have hbd := red_Kstar_SR_RH_ET_bound hD hK hUs_deg le_rfl hH2_deg2 hcov ha cA hT_sub hET_pos
      change 2 * a.length + E_T + 2 ≤ 2 * w + 2 * (X ∪ Us 3).card + 2 * nu at hbd
      have hcu : (X ∪ Us 3).card ≤ r + U := Finset.card_union_le X (Us 3)
      have hqU_eq : q_U = U := Nat.min_eq_right (by clear * - hgt; omega)
      clear * - hbd hcu hsp_eq hgt hqU_eq; omega
    · rw [sdiff_self] at cB
      have hb0 : 1 ≤ b[(⟨0, isValidSeq_length_pos hb⟩ : Fin b.length)] := isValidSeq_pos hb _
      exact cB.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun i => b[i])
        ⟨0, isValidSeq_length_pos hb⟩ ⟨0, hb0⟩)
  obtain ⟨U_R, hUR_sub, hUR_card⟩ := Finset.exists_subset_card_eq (show q_U ≤ (Us 3).card from Nat.min_le_right ..)
  have hRH_gen : ∀ R_H : SimpleGraph (Fin N), R_H ≤ H_2 → matchingNum R_H ≤ q_H →
      t ≤ (U - q_U) + matchingNum (H_2 \ R_H) := by
    intro R_H hRH_le hRH_nu
    have hRH_deg2 : ∀ v : Fin N, R_H.degree v ≤ 2 := fun v => le_trans (degree_le_of_le hRH_le) (hH2_deg2 v)
    let R : SimpleGraph (Fin N) :=
      { Adj := fun x y => G.Adj x y ∧ ((x ∈ K_star ∧ y ∈ K_star) ∨ x ∈ X ∪ U_R ∨ y ∈ X ∪ U_R ∨ R_H.Adj x y)
        symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.elim (fun ⟨a1, a2⟩ => Or.inl ⟨a2, a1⟩)
          (fun h => h.elim (fun h3 => Or.inr (Or.inr (Or.inl h3)))
            (fun h => h.elim (fun h3 => Or.inr (Or.inl h3)) (fun h3 => Or.inr (Or.inr (Or.inr h3.symm)))))⟩⟩
        loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
    obtain ⟨cB⟩ : Nonempty ((starForestL b).Copy (G \ R)) := by
      rcases hArr R (fun _ _ h => h.1) with ⟨⟨cA⟩⟩ | hblue
      · exfalso
        have hbd := red_Kstar_SR_RH_ET_bound (R := R) hD hK hUs_deg (fun _ _ h => h.1) hRH_deg2
          (fun _ _ h => h.2) ha cA hT_sub hET_pos
        change 2 * a.length + E_T + 2 ≤ 2 * w + 2 * (X ∪ U_R).card + 2 * matchingNum R_H at hbd
        have hcu : (X ∪ U_R).card ≤ r + q_U := by
          have := Finset.card_union_le X U_R; change (X ∪ U_R).card ≤ r + U_R.card at this
          linarith only [this, hUR_card]
        clear * - hbd hcu hsp_eq hRH_nu; omega
      · exact hblue
    have hB_cov : ∀ x y, (G \ R).Adj x y → (false = true ∧ x ∈ K_star ∧ y ∈ K_star) ∨
        x ∈ Us 3 \ U_R ∨ y ∈ Us 3 \ U_R ∨ (H_2 \ R_H).Adj x y := fun x y ⟨hGxy, hnotR⟩ => by
      by_contra hno; push Not at hno; rcases hno with ⟨_, hxU, hyU, hnotH⟩
      have hnotK : ¬ (x ∈ K_star ∧ y ∈ K_star) := fun h => hnotR ⟨hGxy, Or.inl h⟩
      have hxX : x ∉ X := fun h => hnotR ⟨hGxy, Or.inr (Or.inl (Finset.mem_union_left _ h))⟩
      have hyX : y ∉ X := fun h => hnotR ⟨hGxy, Or.inr (Or.inr (Or.inl (Finset.mem_union_left _ h)))⟩
      have hxUR : x ∉ U_R := fun h => hnotR ⟨hGxy, Or.inr (Or.inl (Finset.mem_union_right _ h))⟩
      have hyUR : y ∉ U_R := fun h => hnotR ⟨hGxy, Or.inr (Or.inr (Or.inl (Finset.mem_union_right _ h)))⟩
      have hxU' : x ∉ Us 3 := fun h => hxU (Finset.mem_sdiff.mpr ⟨h, hxUR⟩)
      have hyU' : y ∉ Us 3 := fun h => hyU (Finset.mem_sdiff.mpr ⟨h, hyUR⟩)
      exact hnotH ⟨⟨⟨⟨hGxy, fun h => hnotK ⟨h.1, h.2.1⟩⟩, hxX, hyX⟩, hxU', hyU'⟩,
        fun hRH => hnotR ⟨hGxy, Or.inr (Or.inr (Or.inr hRH))⟩⟩
    have hb_le := starForest_len_le_cover_matching false hB_cov hb cB
    simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hb_le
    have hUsdiff : (Us 3 \ U_R).card = U - q_U := by rw [Finset.card_sdiff_of_subset hUR_sub, hUR_card]
    rw [hUsdiff] at hb_le; exact hb_le
  have hbd1 : 2 * sp + 2 * t + E_T + 2 * tau1 ≤ 2 * U + 2 * e + 1 := by
    obtain ⟨R_H, hRH_le, hRH_nu, hRH_bd⟩ := deg_le_two_subgraph_remove H_2 hH2_deg2 q_H
    rw [Nat.min_eq_left hqH_le] at hRH_bd
    have ht_le := hRH_gen R_H hRH_le hRH_nu
    have hq_add : q_U + q_H = q := Nat.add_sub_of_le (Nat.min_le_left ..)
    have hU_ge : q_U ≤ U := Nat.min_le_right ..
    clear * - ht_le hRH_bd hq_add hU_ge; omega
  have hbd2 : 2 * sp + 2 * t + E_T ≤ 2 * U + 2 * nu + 3 := by
    obtain ⟨R_H, hRH_le, hRH_nu, hRH_bd⟩ := deg_le_two_nu_split_succ H_2 hH2_deg2 q_H
    rw [Nat.min_eq_left hqH_le] at hRH_bd
    have ht_le := hRH_gen R_H hRH_le hRH_nu
    have hq_add : q_U + q_H = q := Nat.add_sub_of_le (Nat.min_le_left ..)
    have hU_ge : q_U ≤ U := Nat.min_le_right ..
    clear * - ht_le hRH_bd hq_add hU_ge; omega
  have hbd3 : 2 * sp + E_T + 1 ≤ 2 * U + 2 * tau1 := by
    have htau_ne : {k : ℕ | ∃ W : Finset (Fin N), W.card = k ∧ HasABColoring (deleteVertsEdges H_2 W) 1 0}.Nonempty := by
      refine ⟨N, Finset.univ, by simp, (hasABColoring_zero_iff _ 1).mpr (fun v => ?_)⟩
      have h0 : (deleteVertsEdges H_2 Finset.univ).degree v = 0 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro u hu; rw [SimpleGraph.mem_neighborFinset] at hu; exact hu.2.1 (Finset.mem_univ v)
      linarith only [h0]
    obtain ⟨V_1, hV1_card, hV1_col⟩ := Nat.sInf_mem htau_ne
    change V_1.card = tau1 at hV1_card
    have hV1_deg1 : ∀ v : Fin N, (deleteVertsEdges H_2 V_1).degree v ≤ 1 :=
      (hasABColoring_zero_iff (deleteVertsEdges H_2 V_1) 1).mp hV1_col
    set S_V1 := X ∪ Us 3 ∪ V_1
    let R_V1 : SimpleGraph (Fin N) :=
      { Adj := fun x y => G.Adj x y ∧ ((x ∈ K_star ∧ y ∈ K_star) ∨ x ∈ S_V1 ∨ y ∈ S_V1)
        symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.elim (fun ⟨a1, a2⟩ => Or.inl ⟨a2, a1⟩)
          (fun h => h.elim (fun h3 => Or.inr (Or.inr h3)) (fun h3 => Or.inr (Or.inl h3)))⟩⟩
        loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
    obtain ⟨cA⟩ : Nonempty ((starForestL a).Copy R_V1) := by
      rcases hArr R_V1 (fun _ _ h => h.1) with hred | ⟨⟨cB⟩⟩
      · exact hred
      · exfalso
        have hGR_le : G \ R_V1 ≤ deleteVertsEdges H_2 V_1 := fun x y ⟨hGxy, hnotR⟩ => by
          have hnotK : ¬ (x ∈ K_star ∧ y ∈ K_star) := fun h => hnotR ⟨hGxy, Or.inl h⟩
          have hxS : x ∉ S_V1 := fun h => hnotR ⟨hGxy, Or.inr (Or.inl h)⟩
          have hyS : y ∉ S_V1 := fun h => hnotR ⟨hGxy, Or.inr (Or.inr h)⟩
          exact ⟨⟨⟨⟨hGxy, fun h => hnotK ⟨h.1, h.2.1⟩⟩,
            fun h => hxS (Finset.mem_union_left _ (Finset.mem_union_left _ h)),
            fun h => hyS (Finset.mem_union_left _ (Finset.mem_union_left _ h))⟩,
            fun h => hxS (Finset.mem_union_left _ (Finset.mem_union_right _ h)),
            fun h => hyS (Finset.mem_union_left _ (Finset.mem_union_right _ h))⟩,
            fun h => hxS (Finset.mem_union_right _ h), fun h => hyS (Finset.mem_union_right _ h)⟩
        let i0 : Fin b.length := ⟨0, isValidSeq_length_pos hb⟩
        have hb0_ge2 : 2 ≤ b[i0] := by change 2 ≤ b[0]'(isValidSeq_length_pos hb); rw [hb2]
        have hdeg_ge2 : 2 ≤ (G \ R_V1).degree (cB ⟨i0, 0⟩) := by
          let S_l : Finset (Fin b[i0]) := Finset.univ
          have hsub : S_l.image (fun l => cB ⟨i0, l.succ⟩) ⊆ (G \ R_V1).neighborFinset (cB ⟨i0, 0⟩) := by
            intro u hu; rcases Finset.mem_image.mp hu with ⟨l, _, rfl⟩
            exact (mem_neighborFinset ..).mpr (cB.toHom.map_rel
              (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) i0 l))
          have hinj : Function.Injective (fun l : Fin b[i0] => cB ⟨i0, l.succ⟩) := fun l₁ l₂ h =>
            Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cB.injective h)).2)
          have hc := Finset.card_le_card hsub
          rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
            SimpleGraph.card_neighborFinset_eq_degree] at hc
          linarith only [hc, hb0_ge2]
        have hdeg_le1 := le_trans (degree_le_of_le hGR_le) (hV1_deg1 (cB ⟨i0, 0⟩))
        linarith only [hdeg_ge2, hdeg_le1]
    have hbot_nu : matchingNum (⊥ : SimpleGraph (Fin N)) = 0 := by
      obtain ⟨M, hMle, _, hMc⟩ := hasMatchingOfSize_matchingNum (⊥ : SimpleGraph (Fin N))
      have := Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hMle) (Set.toFinite _)
      simp at this; linarith only [hMc, this]
    have hbd := red_Kstar_SR_RH_ET_bound (R := R_V1) (R_H := ⊥) hD hK hUs_deg
      (fun _ _ h => h.1)
      (fun v => by convert (show (⊥ : SimpleGraph (Fin N)).degree v ≤ 2 by simp))
      (fun _ _ h => by rcases h.2 with h1 | h2 | h3; exact Or.inl h1; exact Or.inr (Or.inl h2); exact Or.inr (Or.inr (Or.inl h3)))
      ha cA hT_sub hET_pos
    rw [hbot_nu] at hbd
    have hSV1_le : S_V1.card ≤ r + U + tau1 := by
      have h1 := Finset.card_union_le (X ∪ Us 3) V_1
      have h2 := Finset.card_union_le X (Us 3)
      change S_V1.card ≤ (X ∪ Us 3).card + V_1.card at h1
      change (X ∪ Us 3).card ≤ r + U at h2
      linarith only [h1, h2, hV1_card]
    change 2 * a.length + E_T + 2 ≤ 2 * w + 2 * S_V1.card + 2 * 0 at hbd
    linarith only [hbd, hSV1_le, hsp_eq]
  exact ⟨hbd1, hbd2, hbd3⟩

end Erdos561
