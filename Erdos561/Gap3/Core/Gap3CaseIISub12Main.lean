module

public import Erdos561.Gap3.Core.Gap3CaseIHelpers
public import Erdos561.Gap3.Core.Gap3CaseIISub12

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

private lemma layerW_singleton_lb {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    {h u v : ℕ} (huv : h + 1 ≤ u + v)
    (hcu : 1 ≤ countGe a u) (hcv : 1 ≤ countGe b v) :
    countGe a u + countGe b v - 1 ≤ layerW ({(a, b)} : Finset (List ℕ × List ℕ)) h := by
  exact (layerW_singleton_ge_of_countGe ha hb hcu hcv).trans (layerW_antitone_h _ (by omega))

private lemma targetLFam_le_of_subset {F₁ F₂ : Finset (List ℕ × List ℕ)} (hsub : F₁ ⊆ F₂) :
    targetLFam F₁ ≤ targetLFam F₂ := by
  unfold targetLFam
  have hlen : lenFam F₁ ≤ lenFam F₂ := Finset.sup_mono hsub
  calc ∑ j ∈ Finset.Icc 2 (lenFam F₁ + 1), ellFam F₁ j
      ≤ ∑ j ∈ Finset.Icc 2 (lenFam F₁ + 1), ellFam F₂ j :=
        Finset.sum_le_sum (fun j _ => Finset.sup_mono hsub)
    _ ≤ ∑ j ∈ Finset.Icc 2 (lenFam F₂ + 1), ellFam F₂ j :=
        Finset.sum_le_sum_of_subset (fun j hj => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, by
          have := (Finset.mem_Icc.mp hj).2; omega⟩)

set_option maxHeartbeats 400000 in
/-- **Gap 3 Case II Subcase 1.2 (`|Ks| = 1`, `2 ∉ T`, `C ∩ T = ∅`, ALL `D ≥ 4`, ALL `r ≥ 0`)**:
Closes `targetLFam F ≤ G.edgeSet.ncard` via `greedy_peel_downwards`, `kstar_forced_absorb_bound`,
`kstar_IK_le_kK`, `starForestL_copy_drop_of_keep`, and `hIH`! -/
theorem gap3_caseII_k0_subcase12 {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    {F : Finset (List ℕ × List ℕ)} (hF_val : IsValidFam F) (hell : ellFam F 2 = D + 1)
    (hIH : IH_shift_k0 (targetLFam F))
    {a b : List ℕ} (hmem : (a, b) ∈ F)
    (haD : a[0]'(isValidSeq_length_pos (hF_val _ hmem).1) = D)
    (hb2 : b[0]'(isValidSeq_length_pos (hF_val _ hmem).2) = 2)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {K_star X : Finset (Fin N)} (hK : OddDegDComp G D K_star)
    (hHdeg : ∀ v : Fin N, (deleteVertsEdges (delIntEdges G K_star) X).degree v ≤ D - 1)
    (hWtop : layerW F (D + 1) ≤ (D - bdryDef G D K_star) / 2)
    (hG_lb : D * (K_star.card / 2 + X.card) + (D - bdryDef G D K_star) / 2 +
      (deleteVertsEdges (delIntEdges G K_star) X).edgeSet.ncard ≤ G.edgeSet.ncard)
    (hs_gt : K_star.card / 2 < a.length)
    (ht_pos : X.card < b.length)
    (ht_le : b.length ≤ K_star.card / 2)
    (hcD1 : countGe a D = 1)
    (hcb1 : countGe b 2 = 1)
    {h_min : ℕ} (hmin_ge3 : 3 ≤ h_min) (hmin_le : h_min ≤ D - 1)
    (hcmin_le : countGe a h_min ≤ K_star.card / 2)
    (hWmin_gt : K_star.card / 2 + X.card < layerW F h_min)
    (hW1 : layerW F 1 ≤ a.length + b.length - 1)
    (hW2 : layerW F 2 ≤ max (countGe a 2 + b.length - 1) a.length)
    (hWh_lo : ∀ h ∈ Finset.Icc 3 (h_min - 1),
      layerW F h ≤ max (countGe a h + b.length - 1) (countGe a (h - 1)))
    (hWh_lo_untrapped : ∀ h ∈ Finset.Icc 2 (h_min - 1),
      (countGe a h + b.length - 1 ≤ max (countGe a (h - 1)) (K_star.card / 2 + X.card) ∨
        K_star.card / 2 < countGe a h))
    (hWh_min : layerW F h_min ≤ countGe a h_min + b.length - 1)
    (hWh_hi : ∀ h ∈ Finset.Icc (h_min + 1) D,
      layerW F h ≤ max (countGe a h + b.length - 1) (countGe a (h - 1))) :
    targetLFam F ≤ G.edgeSet.ncard := by
  have ha : IsValidSeq a := (hF_val _ hmem).1
  have hb : IsValidSeq b := (hF_val _ hmem).2
  set w_star := K_star.card / 2
  set r := X.card
  set Δ := w_star + r
  set H := deleteVertsEdges (delIntEdges G K_star) X
  have hK_card : K_star.card = 2 * w_star + 1 := by have := oddDegDComp_card_eq hK; omega
  have hb_le : bdryDef G D K_star ≤ D - 2 := hK.hb_le
  have ha_leD : ∀ i : Fin a.length, a[i] ≤ D := fun i => by
    have h0 : a[i] ≤ a[0]'(isValidSeq_length_pos ha) :=
      isValidSeq_antitone ha (show (⟨0, isValidSeq_length_pos ha⟩ : Fin a.length) ≤ i from Fin.mk_le_mk.mpr (Nat.zero_le _))
    omega
  -- Step 1: Greedy downward peeling `U_{D-1}..U_{h_min}` from `H`!
  obtain ⟨Us, hUtop, hUpos, _, hUdeg, hUe⟩ := greedy_peel_downwards H (h_min := h_min) (d_hi := D - 1)
    (by omega) (by omega) hHdeg
  have hD_eq : D - 1 + 1 = D := by omega
  rw [hD_eq] at hUtop hUdeg
  set U := Us h_min
  set H_low := deleteVertsEdges H U
  have hXU_disj : Disjoint X U := Finset.disjoint_left.mpr (fun v hvX hvU => by
    have hpos := hUpos v hvU
    have h0 : H.degree v = 0 := by
      rw [← H.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro w hw; rw [mem_neighborFinset] at hw; exact hw.2.1 hvX
    omega)
  -- Step 2: Forced-absorption bound `k_K ≤ w_star`!
  set Q := (Finset.Icc h_min (D - 1)).filter (fun h => countGe a h ≤ (Us h).card + r)
  set E_val := ∑ h ∈ Finset.Icc h_min (D - 1), (countGe a h - 1 - r - (Us h).card)
  let k_K : ℕ :=
    if E_val = 0 then w_star
    else if r = 0 then (2 * w_star - (E_val + 1)) / 2
    else min w_star ((2 * w_star + Q.card - E_val) / 2)
  have hkK_le : k_K ≤ w_star := by dsimp only [k_K]; split_ifs <;> omega
  have hIK_le_kK : ∀ (R : SimpleGraph (Fin N)) (S_R : Finset (Fin N)),
      R ≤ G →
      (∀ x y, R.Adj x y → (x ∈ K_star ∧ y ∈ K_star) ∨ x ∈ S_R ∩ X ∨ y ∈ S_R ∩ X ∨ H.Adj x y) →
      ∀ c : (starForestL a).Copy R,
      ((Finset.univ : Finset (Fin a.length)).filter
        (fun i => ∃ l : Fin a[i], c ⟨i, 0⟩ ∈ K_star ∧ c ⟨i, l.succ⟩ ∈ K_star)).card ≤ k_K ∧
      (r = 0 → 1 ≤ ((Finset.univ : Finset (Fin a.length)).filter
        (fun i => ∃ l : Fin a[i], c ⟨i, 0⟩ ∈ K_star ∧ c ⟨i, l.succ⟩ ∈ K_star)).card) ∧
      E_val ≤ 2 * (w_star - k_K) + (if 1 ≤ r then Q.card + 1 else 0) := by
    intro R S_R hRG hR_cov c
    obtain ⟨_, hIK_w, hbud, hkh_lb⟩ := kstar_forced_absorb_bound hRG hdeg hUdeg hR_cov ha ha_leD c
    set I_K := (Finset.univ : Finset (Fin a.length)).filter
      (fun i => ∃ l : Fin a[i], c ⟨i, 0⟩ ∈ K_star ∧ c ⟨i, l.succ⟩ ∈ K_star)
    set k_h : ℕ → ℕ := fun h => (I_K.filter (fun i => h ≤ a[i])).card
    have hSRX_le : (S_R ∩ X).card ≤ r := Finset.card_le_card Finset.inter_subset_right
    exact kstar_IK_le_kK hD hmin_ge3 hmin_le hb_le (fun h => countGe a h) (fun h => (Us h).card) k_h
      (by omega) (by rw [hUtop]; simp)
      (fun hle => Finset.card_le_card (fun i hi => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1, le_trans hle (Finset.mem_filter.mp hi).2⟩))
      (Finset.card_le_card (Finset.filter_subset ..)) hIK_w
      (by change 2 * I_K.card + (∑ h ∈ Finset.Icc 2 D, k_h h) ≤ K_star.card + bdryDef G D K_star at hbud; omega)
      (fun h hh => by have := hkh_lb h hh; omega)
  have hG_copy : ∃ c : (starForestL a).Copy G, True := by
    rcases hArr G le_rfl with ⟨⟨c⟩⟩ | ⟨⟨c⟩⟩
    · exact ⟨c, trivial⟩
    · exfalso
      have hbot : G \ G = ⊥ := sdiff_self
      rw [hbot] at c
      have hb0_pos : 1 ≤ b[(⟨0, isValidSeq_length_pos hb⟩ : Fin b.length)] := isValidSeq_pos hb ⟨0, isValidSeq_length_pos hb⟩
      exact c.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun i => b[i])
        ⟨0, isValidSeq_length_pos hb⟩ ⟨0, hb0_pos⟩)
  have hG_facts : (1 ≤ k_K + r + U.card) ∧ (E_val ≤ 2 * (w_star - k_K) + (if 1 ≤ r then Q.card + 1 else 0)) := by
    obtain ⟨c, _⟩ := hG_copy
    have h1 := hIK_le_kK G X le_rfl (fun x y hG => by
      by_cases hK' : x ∈ K_star ∧ y ∈ K_star
      · exact Or.inl hK'
      · by_cases hxX : x ∈ X
        · exact Or.inr (Or.inl (Finset.mem_inter.mpr ⟨hxX, hxX⟩))
        · by_cases hyX : y ∈ X
          · exact Or.inr (Or.inr (Or.inl (Finset.mem_inter.mpr ⟨hyX, hyX⟩)))
          · exact Or.inr (Or.inr (Or.inr ⟨(delIntEdges_adj ..).mpr ⟨hG, hK'⟩, hxX, hyX⟩))) c
    have h1pos : 1 ≤ k_K + r + U.card := by
      by_cases hr0 : r = 0
      · have := h1.2.1 hr0; omega
      · omega
    exact ⟨h1pos, h1.2.2⟩
  have hshift_pos : 1 ≤ k_K + r + U.card := hG_facts.1
  have hE_cancel : E_val ≤ 2 * (w_star - k_K) + (if 1 ≤ r then Q.card + 1 else 0) := hG_facts.2
  -- Step 3: `ArrowsFam H_low F_low` using `starForestL_copy_drop_of_keep`!
  have ha'_v : IsValidSeq (a.drop k_K) := isValidSeq_drop ha k_K (by omega)
  set d_low := r + U.card
  set F_low := shiftFam (a.drop k_K) b d_low (Finset.range (d_low + 1)) 0
  have hArr_low : ArrowsFam H_low F_low := by
    intro p hp R_low hR_low
    rcases mem_shiftFam_iff.mp hp with ⟨_, y, hy, c0, hc0, hp1_eq, hp2_eq⟩
    have hc0z : c0 = 0 := by omega
    subst hc0z
    have hy_le : y ≤ d_low := by have := Finset.mem_range.mp hy; omega
    have hXU_card : (X ∪ U).card = d_low := Finset.card_union_of_disjoint hXU_disj
    obtain ⟨S_R, hSR_sub, hSR_card⟩ := Finset.exists_subset_card_eq (show y ≤ (X ∪ U).card by omega)
    set S_B := (X ∪ U) \ S_R
    have hSB_card : S_B.card = d_low - y := by
      have := Finset.card_sdiff_add_card_eq_card hSR_sub; dsimp only [S_B]; omega
    let R : SimpleGraph (Fin N) :=
      { Adj := fun x y' => G.Adj x y' ∧
          ((x ∈ K_star ∧ y' ∈ K_star) ∨ x ∈ S_R ∩ X ∨ y' ∈ S_R ∩ X ∨
           (H.Adj x y' ∧ (x ∈ S_R ∩ U ∨ y' ∈ S_R ∩ U)) ∨ R_low.Adj x y')
        symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by
          rcases h2 with ⟨hx, hy'⟩ | h | h | ⟨hH, hU⟩ | hRl
          · exact Or.inl ⟨hy', hx⟩
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hH.symm, hU.elim Or.inr Or.inl⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr hRl.symm)))⟩⟩
        loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
    rcases hArr R (fun _ _ h => h.1) with ⟨⟨cA⟩⟩ | ⟨⟨cB⟩⟩
    · left
      have hR_cov : ∀ x y', R.Adj x y' → (x ∈ K_star ∧ y' ∈ K_star) ∨ x ∈ S_R ∩ X ∨ y' ∈ S_R ∩ X ∨ H.Adj x y' :=
        fun x y' h => by
          rcases h.2 with h1 | h2 | h3 | ⟨h4, _⟩ | h5
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr (Or.inl h3))
          · exact Or.inr (Or.inr (Or.inr h4))
          · exact Or.inr (Or.inr (Or.inr (deleteVertsEdges_le H U (hR_low h5))))
      have hIK_le := (hIK_le_kK R S_R (fun _ _ h => h.1) hR_cov cA).1
      have hIS_le := (kstar_forced_absorb_bound (R := R) (fun _ _ h => h.1) hdeg hUdeg hR_cov ha ha_leD cA).1
      let starVerts : Fin a.length → Finset (Fin N) := fun i =>
        (Finset.univ : Finset (Fin (a[i] + 1))).image (fun l => cA ⟨i, l⟩)
      let I_K := (Finset.univ : Finset (Fin a.length)).filter
        (fun i => ∃ l : Fin a[i], cA ⟨i, 0⟩ ∈ K_star ∧ cA ⟨i, l.succ⟩ ∈ K_star)
      let I_S := (Finset.univ \ I_K).filter (fun i => ¬ Disjoint (starVerts i) S_R)
      let I_keep := Finset.univ \ (I_K ∪ I_S)
      have hrem_card : a.length - (k_K + y) ≤ I_keep.card := by
        have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (I_K ∪ I_S))
        simp only [Finset.card_univ, Fintype.card_fin] at h1
        have h2 := Finset.card_union_le I_K I_S
        change I_keep.card + (I_K ∪ I_S).card = a.length at h1
        change I_K.card ≤ k_K at hIK_le
        change I_S.card ≤ S_R.card at hIS_le; omega
      have hp1_drop : p.1 = a.drop (k_K + y) := by
        rw [hp1_eq, dropSeqIter_zero (fun z hz => ha'_v.2.1 z (List.mem_of_mem_drop hz)), List.drop_drop]
      have hcopyA : starForestL (a.drop (k_K + y)) ⊑ R_low := by
        refine starForestL_copy_drop_of_keep ha cA hrem_card (fun i hi l => ?_)
        have hRadj := cA.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)
        have hnotK : i ∉ I_K := fun h => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_left _ h)
        have hnotS : i ∉ I_S := fun h => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_right _ h)
        have hdisjS : Disjoint (starVerts i) S_R := by
          by_contra hnd; exact hnotS (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotK⟩, hnd⟩)
        have hv0 : cA ⟨i, 0⟩ ∉ S_R := Finset.disjoint_left.mp hdisjS (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩)
        have hvl : cA ⟨i, l.succ⟩ ∉ S_R := Finset.disjoint_left.mp hdisjS (Finset.mem_image.mpr ⟨l.succ, Finset.mem_univ _, rfl⟩)
        rcases hRadj.2 with ⟨hK0, hKl⟩ | hX0 | hXl | ⟨_, hU0 | hUl⟩ | hRl
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨l, hK0, hKl⟩⟩) hnotK
        · exact absurd (Finset.mem_inter.mp hX0).1 hv0
        · exact absurd (Finset.mem_inter.mp hXl).1 hvl
        · exact absurd (Finset.mem_inter.mp hU0).1 hv0
        · exact absurd (Finset.mem_inter.mp hUl).1 hvl
        · exact hRl
      rwa [← hp1_drop] at hcopyA
    · right
      have hB_cov : ∀ x y', (G \ R).Adj x y' → x ∈ S_B ∨ y' ∈ S_B ∨ (H_low \ R_low).Adj x y' := by
        intro x y' ⟨hG, hnotR⟩
        have hnotK : ¬ (x ∈ K_star ∧ y' ∈ K_star) := fun hK' => hnotR ⟨hG, Or.inl hK'⟩
        have hdel : (delIntEdges G K_star).Adj x y' := (delIntEdges_adj ..).mpr ⟨hG, hnotK⟩
        by_cases hxX : x ∈ X
        · by_cases hxSR : x ∈ S_R
          · exact absurd ⟨hG, Or.inr (Or.inl (Finset.mem_inter.mpr ⟨hxSR, hxX⟩))⟩ hnotR
          · exact Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hxX, hxSR⟩)
        by_cases hyX : y' ∈ X
        · by_cases hySR : y' ∈ S_R
          · exact absurd ⟨hG, Or.inr (Or.inr (Or.inl (Finset.mem_inter.mpr ⟨hySR, hyX⟩)))⟩ hnotR
          · exact Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hyX, hySR⟩))
        have hHadj : H.Adj x y' := ⟨hdel, hxX, hyX⟩
        by_cases hxU : x ∈ U
        · by_cases hxSR : x ∈ S_R
          · exact absurd ⟨hG, Or.inr (Or.inr (Or.inr (Or.inl ⟨hHadj, Or.inl (Finset.mem_inter.mpr ⟨hxSR, hxU⟩)⟩)))⟩ hnotR
          · exact Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hxU, hxSR⟩)
        by_cases hyU : y' ∈ U
        · by_cases hySR : y' ∈ S_R
          · exact absurd ⟨hG, Or.inr (Or.inr (Or.inr (Or.inl ⟨hHadj, Or.inr (Finset.mem_inter.mpr ⟨hySR, hyU⟩)⟩)))⟩ hnotR
          · exact Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hyU, hySR⟩))
        exact Or.inr (Or.inr ⟨⟨hHadj, hxU, hyU⟩, fun hRl => hnotR ⟨hG, Or.inr (Or.inr (Or.inr (Or.inr hRl)))⟩⟩)
      let starVertsB : Fin b.length → Finset (Fin N) := fun i =>
        (Finset.univ : Finset (Fin (b[i] + 1))).image (fun l => cB ⟨i, l⟩)
      let I_SB := (Finset.univ : Finset (Fin b.length)).filter (fun i => ¬ Disjoint (starVertsB i) S_B)
      have hSVB_disj : ∀ i j : Fin b.length, i ≠ j → Disjoint (starVertsB i) (starVertsB j) := fun i j hij =>
        Finset.disjoint_left.mpr (fun v hv1 hv2 => by
          rcases Finset.mem_image.mp hv1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp hv2 with ⟨_, _, hEq⟩
          exact hij (Sigma.ext_iff.mp (cB.injective hEq)).1.symm)
      have hISB_le : I_SB.card ≤ S_B.card := by
        have hex : ∀ i ∈ I_SB, ∃ v ∈ S_B, v ∈ starVertsB i := fun i hi => by
          have hnd := (Finset.mem_filter.mp hi).2; rw [Finset.not_disjoint_iff] at hnd
          rcases hnd with ⟨v, hv1, hv2⟩; exact ⟨v, hv2, hv1⟩
        choose f hfS hfSV using hex
        refine Finset.card_le_card_of_injOn (fun i => if hi : i ∈ I_SB then f i hi else cB ⟨i, 0⟩)
          (fun i hi => by have hi' := Finset.mem_coe.mp hi; dsimp only; rw [dif_pos hi']; exact Finset.mem_coe.mpr (hfS i hi')) ?_
        intro i hi j hj hEq
        have hi' := Finset.mem_coe.mp hi; have hj' := Finset.mem_coe.mp hj
        dsimp only at hEq; rw [dif_pos hi', dif_pos hj'] at hEq
        by_contra hij; exact Finset.disjoint_left.mp (hSVB_disj i j hij) (hfSV i hi') (hEq ▸ hfSV j hj')
      let I_keepB := Finset.univ \ I_SB
      have hremB : b.length - (d_low - y) ≤ I_keepB.card := by
        have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I_SB)
        simp only [Finset.card_univ, Fintype.card_fin] at h1
        change I_keepB.card + I_SB.card = b.length at h1; omega
      have hp2_drop : p.2 = b.drop (d_low - y) := by
        rw [hp2_eq, Nat.sub_zero, dropSeqIter_zero (fun z hz => hb.2.1 z (List.mem_of_mem_drop hz))]
      have hcopyB : starForestL (b.drop (d_low - y)) ⊑ H_low \ R_low := by
        refine starForestL_copy_drop_of_keep hb cB hremB (fun i hi l => ?_)
        have hBadj := cB.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) i l)
        have hdisjSB : Disjoint (starVertsB i) S_B := by
          by_contra hnd; exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnd⟩)
        rcases hB_cov _ _ hBadj with hx | hy' | hHl
        · exact absurd hx (Finset.disjoint_left.mp hdisjSB (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩))
        · exact absurd hy' (Finset.disjoint_left.mp hdisjSB (Finset.mem_image.mpr ⟨l.succ, Finset.mem_univ _, rfl⟩))
        · exact hHl
      rwa [← hp2_drop] at hcopyB
  -- Step 4: `targetLFam F_low < targetLFam F`, apply `hIH`, and close!
  set F_sing := shiftFam (a.drop k_K) b 0 {0} 0
  have hFsing_eq : F_sing = {(a.drop k_K, b)} := shiftFam_zero_singleton ha'_v hb
  have hL_low_eq : targetLFam F_low =
      ∑ h ∈ Finset.Icc 1 (ellFam F_sing 2), (layerW F_sing h - d_low) := by
    have h1 := targetLFam_shiftFam_full_shift ha'_v hb 0 0 (S := {0}) (fun x hx => by rw [Finset.mem_singleton] at hx; omega) d_low
    have hS0 : finsetAdd ({0} : Finset ℕ) (Finset.range (d_low + 1)) = Finset.range (d_low + 1) := by
      ext z; simp [mem_finsetAdd_iff]
    rw [zero_add, hS0] at h1; exact h1
  have hL_low_lt : targetLFam F_low < targetLFam F := by
    have hsub_F : ({(a, b)} : Finset (List ℕ × List ℕ)) ⊆ F := Finset.singleton_subset_iff.mpr hmem
    have hle_F : targetLFam ({(a, b)} : Finset (List ℕ × List ℕ)) ≤ targetLFam F := targetLFam_le_of_subset hsub_F
    have hF_low_sub : F_low ⊆ shiftFam a b (k_K + d_low) (Finset.range (k_K + d_low + 1)) 0 := by
      intro p hp
      rcases mem_shiftFam_iff.mp hp with ⟨hne, y, hy, c0, hc0, hp1, hp2⟩
      have hc0z : c0 = 0 := by omega
      subst hc0z
      have hy_le : y ≤ d_low := by have := Finset.mem_range.mp hy; omega
      refine mem_shiftFam_iff.mpr ⟨hne, k_K + y, Finset.mem_range.mpr (by omega), 0, le_rfl, ?_, ?_⟩
      · rw [hp1, dropSeqIter_zero (fun z hz => ha'_v.2.1 z (List.mem_of_mem_drop hz)), List.drop_drop,
            dropSeqIter_zero (fun z hz => ha.2.1 z (List.mem_of_mem_drop hz))]
      · rw [hp2, Nat.sub_zero, dropSeqIter_zero (fun z hz => hb.2.1 z (List.mem_of_mem_drop hz)),
            dropSeqIter_zero (fun z hz => hb.2.1 z (List.mem_of_mem_drop hz))]
        congr 1; omega
    have hle_full := targetLFam_le_of_subset hF_low_sub
    have hfull_eq := targetLFam_shiftFam_full_shift ha hb 0 0 (S := {0}) (fun x hx => by rw [Finset.mem_singleton] at hx; omega) (k_K + d_low)
    have hS0 : finsetAdd ({0} : Finset ℕ) (Finset.range (k_K + d_low + 1)) = Finset.range (k_K + d_low + 1) := by
      ext z; simp [mem_finsetAdd_iff]
    rw [zero_add, hS0, shiftFam_zero_singleton ha hb] at hfull_eq
    have hell_ab : ellFam ({(a, b)} : Finset (List ℕ × List ℕ)) 2 = D + 1 := by
      have h1 : ellFam ({(a, b)} : Finset (List ℕ × List ℕ)) 2 ≤ ellFam F 2 := Finset.sup_mono hsub_F
      have hmem0 : ((⟨0, isValidSeq_length_pos ha⟩ : Fin a.length), (⟨0, isValidSeq_length_pos hb⟩ : Fin b.length)) ∈
          (Finset.univ : Finset (Fin a.length × Fin b.length)).filter (fun q => q.1.val + 1 + (q.2.val + 1) = 2) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      have h2 : a[0]'(isValidSeq_length_pos ha) + b[0]'(isValidSeq_length_pos hb) - 1 ≤ ellPair a b 2 :=
        Finset.le_sup (f := fun q : Fin a.length × Fin b.length => a[q.1] + b[q.2] - 1) hmem0
      have h3 : ellPair a b 2 ≤ ellFam ({(a, b)} : Finset (List ℕ × List ℕ)) 2 :=
        Finset.le_sup (f := fun q : List ℕ × List ℕ => ellPair q.1 q.2 2) (Finset.mem_singleton_self (a, b))
      omega
    rw [hell_ab] at hfull_eq
    have hsum_ab := targetLFam_eq_sum_layerW_D (isValidFam_shiftFam ha hb 0 {0} 0) (by rw [shiftFam_zero_singleton ha hb]; exact hell_ab)
    rw [shiftFam_zero_singleton ha hb] at hsum_ab
    have hW1_ab_pos : 1 ≤ layerW ({(a, b)} : Finset (List ℕ × List ℕ)) 1 := by
      have h1 : a.length + b.length - 1 ≤ lenFam ({(a, b)} : Finset (List ℕ × List ℕ)) :=
        Finset.le_sup (f := fun q : List ℕ × List ℕ => q.1.length + q.2.length - 1) (Finset.mem_singleton_self (a, b))
      exact Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by omega⟩⟩
    have hadd : (∑ h ∈ Finset.Icc 1 (D + 1), (layerW ({(a, b)} : Finset (List ℕ × List ℕ)) h - (k_K + d_low))) +
        (∑ h ∈ Finset.Icc 1 (D + 1), min (layerW ({(a, b)} : Finset (List ℕ × List ℕ)) h) (k_K + d_low)) =
        targetLFam ({(a, b)} : Finset (List ℕ × List ℕ)) := by
      rw [← Finset.sum_add_distrib, hsum_ab]
      exact Finset.sum_congr rfl (fun _ _ => by omega)
    have hmin_pos : 1 ≤ ∑ h ∈ Finset.Icc 1 (D + 1), min (layerW ({(a, b)} : Finset (List ℕ × List ℕ)) h) (k_K + d_low) := by
      have hmem1 : 1 ∈ Finset.Icc 1 (D + 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
      have hsingle := Finset.single_le_sum (f := fun h => min (layerW ({(a, b)} : Finset (List ℕ × List ℕ)) h) (k_K + d_low))
        (fun _ _ => Nat.zero_le _) hmem1
      omega
    calc targetLFam F_low
        ≤ targetLFam (shiftFam a b (k_K + d_low) (Finset.range (k_K + d_low + 1)) 0) := hle_full
      _ = ∑ h ∈ Finset.Icc 1 (D + 1), (layerW ({(a, b)} : Finset (List ℕ × List ℕ)) h - (k_K + d_low)) := hfull_eq
      _ < targetLFam ({(a, b)} : Finset (List ℕ × List ℕ)) := by omega
      _ ≤ targetLFam F := hle_F
  have hIH_low : targetLFam F_low ≤ H_low.edgeSet.ncard :=
    hIH le_rfl ha'_v hb (fun x hx => by have := Finset.mem_range.mp hx; omega) hArr_low hL_low_lt
  -- Step 5: Sum layers `1 .. h_min - 1`, `h_min .. D - 1`, `D`, `D + 1`!
  have hsum_low_ge : ∑ h ∈ Finset.Icc 1 (h_min - 1), (layerW F_sing h - d_low) ≤ targetLFam F_low := by
    rw [hL_low_eq]
    have hzero : ∀ h, ellFam F_sing 2 < h → layerW F_sing h = 0 := fun h hh => by
      unfold layerW; rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro j hj; rcases Finset.mem_filter.mp hj with ⟨hjI, hj_ell⟩
      have hanti := ellFam_antitone (isValidFam_shiftFam ha'_v hb 0 {0} 0) le_rfl (Finset.mem_Icc.mp hjI).1
      change ellFam F_sing j ≤ ellFam F_sing 2 at hanti; omega
    by_cases hle : h_min - 1 ≤ ellFam F_sing 2
    · exact Finset.sum_le_sum_of_subset (fun x hx => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hx).1, by
        have := (Finset.mem_Icc.mp hx).2; omega⟩)
    · rw [show Finset.Icc 1 (h_min - 1) = Finset.Icc 1 (ellFam F_sing 2) ∪ Finset.Icc (ellFam F_sing 2 + 1) (h_min - 1) by
          ext x; simp; omega,
          Finset.sum_union (Finset.disjoint_left.mpr (fun x h1 h2 => by
            have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega))]
      have hz : ∑ h ∈ Finset.Icc (ellFam F_sing 2 + 1) (h_min - 1), (layerW F_sing h - d_low) = 0 :=
        Finset.sum_eq_zero (fun h hh => by rw [hzero h (by have := (Finset.mem_Icc.mp hh).1; omega)]; simp)
      omega
  have hlo_drop : ∀ h ∈ Finset.Icc 1 (h_min - 1),
      layerW F h ≤ (k_K + d_low) + (layerW F_sing h - d_low) := by
    intro h hh
    have hhI := Finset.mem_Icc.mp hh
    have hWh_gt : Δ < layerW F h := lt_of_lt_of_le hWmin_gt (layerW_antitone_h F (by omega))
    have hc1_a : countGe (a.drop k_K) 1 = a.length - k_K := by rw [ns_countGe_one_eq_length ha'_v, List.length_drop]
    have hc1_b : countGe b 1 = b.length := ns_countGe_one_eq_length hb
    by_cases h1 : h = 1
    · subst h1
      have hws := layerW_singleton_lb ha'_v hb (h := 1) (u := 1) (v := 1) (by omega) (by omega) (by omega)
      rw [← hFsing_eq] at hws; omega
    · have hh2 : h ∈ Finset.Icc 2 (h_min - 1) := Finset.mem_Icc.mpr ⟨by omega, hhI.2⟩
      have hca_h : countGe (a.drop k_K) h = countGe a h - k_K := ns_countGe_drop_antitone ha.2.2 k_K h
      have hca_hm1 : countGe (a.drop k_K) (h - 1) = countGe a (h - 1) - k_K := ns_countGe_drop_antitone ha.2.2 k_K (h - 1)
      have hWh_max : layerW F h ≤ max (countGe a h + b.length - 1) (countGe a (h - 1)) := by
        by_cases h2 : h = 2
        · subst h2; rw [ns_countGe_one_eq_length ha]; exact hW2
        · exact hWh_lo h (Finset.mem_Icc.mpr ⟨by omega, hhI.2⟩)
      rcases hWh_lo_untrapped h hh2 with hle_max | hgt_w
      · have hca_gt : w_star < countGe a (h - 1) := by omega
        have hws := layerW_singleton_lb ha'_v hb (h := h) (u := h - 1) (v := 2) (by omega) (by omega) (by omega)
        rw [← hFsing_eq] at hws; omega
      · by_cases hA_wins : countGe a (h - 1) ≤ countGe a h + b.length - 1
        · have hws := layerW_singleton_lb ha'_v hb (h := h) (u := h) (v := 1) (by omega) (by omega) (by omega)
          rw [← hFsing_eq] at hws; omega
        · have hca_gt : w_star < countGe a (h - 1) := by omega
          have hws := layerW_singleton_lb ha'_v hb (h := h) (u := h - 1) (v := 2) (by omega) (by omega) (by omega)
          rw [← hFsing_eq] at hws; omega
  have hsum_lo_F : ∑ h ∈ Finset.Icc 1 (h_min - 1), layerW F h ≤
      (h_min - 1) * Δ + (h_min - 1) * U.card + targetLFam F_low - 2 * (w_star - k_K) := by
    have h1 : ∑ h ∈ Finset.Icc 1 (h_min - 1), layerW F h ≤
        ∑ h ∈ Finset.Icc 1 (h_min - 1), ((k_K + d_low) + (layerW F_sing h - d_low)) :=
      Finset.sum_le_sum hlo_drop
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, smul_eq_mul] at h1
    have hcard : h_min - 1 + 1 - 1 = h_min - 1 := by omega
    rw [hcard] at h1
    have hmul_a : (h_min - 1) * (k_K + d_low) + (h_min - 1) * (w_star - k_K) =
        (h_min - 1) * Δ + (h_min - 1) * U.card := by
      rw [← Nat.mul_add, ← Nat.mul_add]; congr 1; omega
    have hge2 : 2 * (w_star - k_K) ≤ (h_min - 1) * (w_star - k_K) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hWh_hi_le : ∀ h ∈ Finset.Icc h_min (D - 1),
      layerW F h ≤ Δ + (Us h).card + (countGe a h - 1 - r - (Us h).card) ∧
      (1 ≤ r → h ∈ Q → layerW F h + 1 ≤ Δ + (Us h).card) := by
    intro h hh
    have hhI := Finset.mem_Icc.mp hh
    have hWh_b : layerW F h ≤ max (countGe a h + b.length - 1) w_star := by
      by_cases heq : h = h_min
      · subst heq; exact le_trans hWh_min (le_max_left ..)
      · have h1 := hWh_hi h (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        have h2 : countGe a (h - 1) ≤ w_star := le_trans (ns_countGe_antitone a (by omega)) hcmin_le
        omega
    refine ⟨by omega, fun hr1 hQ => ?_⟩
    have hQle := (Finset.mem_filter.mp hQ).2
    omega
  have hWD_le : layerW F D + r ≤ Δ := by
    have h1 := hWh_hi D (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    have hcaDm1 : countGe a (D - 1) ≤ w_star := le_trans (ns_countGe_antitone a (by omega)) hcmin_le
    omega
  have hLF_eq : targetLFam F = (∑ h ∈ Finset.Icc 1 (h_min - 1), layerW F h) +
      (∑ h ∈ Finset.Icc h_min (D - 1), layerW F h) + layerW F D + layerW F (D + 1) := by
    rw [targetLFam_eq_sum_layerW_D hF_val hell,
        show Finset.Icc 1 (D + 1) = insert (D + 1) (insert D (Finset.Icc 1 (D - 1))) by ext x; simp; omega,
        Finset.sum_insert (by simp), Finset.sum_insert (by simp; omega)]
    rw [show Finset.Icc 1 (D - 1) = Finset.Icc 1 (h_min - 1) ∪ Finset.Icc h_min (D - 1) by ext x; simp; omega,
        Finset.sum_union (Finset.disjoint_left.mpr (fun x h1 h2 => by
          have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega))]
    omega
  have hsum_mid_F :
      (∑ h ∈ Finset.Icc h_min (D - 1), layerW F h) + (if 1 ≤ r then Q.card else 0) ≤
        (D - h_min) * Δ + (∑ h ∈ Finset.Icc h_min (D - 1), (Us h).card) + E_val := by
    have hcard_mid : (Finset.Icc h_min (D - 1)).card = D - h_min := by rw [Nat.card_Icc]; omega
    split_ifs with hr1
    · have hQ_sub : Q ⊆ Finset.Icc h_min (D - 1) := Finset.filter_subset ..
      have h1 : (∑ h ∈ Finset.Icc h_min (D - 1), layerW F h) + Q.card =
          (∑ h ∈ Q, (layerW F h + 1)) + ∑ h ∈ (Finset.Icc h_min (D - 1)) \ Q, layerW F h := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
        have := Finset.sum_sdiff (f := fun h => layerW F h) hQ_sub; omega
      have h2 : ∑ h ∈ Q, (layerW F h + 1) ≤ ∑ h ∈ Q, (Δ + (Us h).card + (countGe a h - 1 - r - (Us h).card)) :=
        Finset.sum_le_sum (fun h hQ => le_trans ((hWh_hi_le h (hQ_sub hQ)).2 hr1 hQ) (Nat.le_add_right ..))
      have h3 : ∑ h ∈ (Finset.Icc h_min (D - 1)) \ Q, layerW F h ≤
          ∑ h ∈ (Finset.Icc h_min (D - 1)) \ Q, (Δ + (Us h).card + (countGe a h - 1 - r - (Us h).card)) :=
        Finset.sum_le_sum (fun h hh => (hWh_hi_le h (Finset.sdiff_subset hh)).1)
      have h4 := Finset.sum_sdiff (f := fun h => Δ + (Us h).card + (countGe a h - 1 - r - (Us h).card)) hQ_sub
      have h5 : ∑ h ∈ Finset.Icc h_min (D - 1), (Δ + (Us h).card + (countGe a h - 1 - r - (Us h).card)) =
          (D - h_min) * Δ + (∑ h ∈ Finset.Icc h_min (D - 1), (Us h).card) + E_val := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, hcard_mid, smul_eq_mul]
      omega
    · calc ∑ h ∈ Finset.Icc h_min (D - 1), layerW F h
          ≤ ∑ h ∈ Finset.Icc h_min (D - 1), (Δ + (Us h).card + (countGe a h - 1 - r - (Us h).card)) :=
            Finset.sum_le_sum (fun h hh => (hWh_hi_le h hh).1)
        _ = (D - h_min) * Δ + (∑ h ∈ Finset.Icc h_min (D - 1), (Us h).card) + E_val := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, hcard_mid, smul_eq_mul]
  have hD_split : (h_min - 1) * Δ + (D - h_min) * Δ + Δ = D * Δ := by
    rw [← Nat.add_mul, ← Nat.add_one_mul]; congr 1; omega
  have h2_le : 2 * (w_star - k_K) ≤ (h_min - 1) * Δ + (h_min - 1) * U.card + targetLFam F_low := by
    have : 2 * w_star ≤ (h_min - 1) * w_star := Nat.mul_le_mul_right _ (by omega)
    have : (h_min - 1) * w_star ≤ (h_min - 1) * Δ := Nat.mul_le_mul_left _ (by omega)
    omega
  have hsum_lo_F' : (∑ h ∈ Finset.Icc 1 (h_min - 1), layerW F h) + 2 * (w_star - k_K) ≤
      (h_min - 1) * Δ + (h_min - 1) * U.card + targetLFam F_low := by omega
  by_cases hr1 : 1 ≤ r
  · rw [if_pos hr1] at hsum_mid_F hE_cancel
    have hsum_all : ∑ h ∈ Finset.Icc 1 (h_min - 1), layerW F h +
        ∑ h ∈ Finset.Icc h_min (D - 1), layerW F h + layerW F D ≤
        D * Δ + H.edgeSet.ncard := by
      have h1 : ∑ h ∈ Finset.Icc 1 (h_min - 1), layerW F h +
          ∑ h ∈ Finset.Icc h_min (D - 1), layerW F h + layerW F D + 2 * (w_star - k_K) + Q.card + 1 ≤
          ((h_min - 1) * Δ + (D - h_min) * Δ + Δ) +
          ((h_min - 1) * U.card + ∑ h ∈ Finset.Icc h_min (D - 1), (Us h).card + targetLFam F_low) +
          E_val := by omega
      omega
    omega
  · rw [if_neg hr1] at hsum_mid_F hE_cancel
    have hsum_all : ∑ h ∈ Finset.Icc 1 (h_min - 1), layerW F h +
        ∑ h ∈ Finset.Icc h_min (D - 1), layerW F h + layerW F D ≤
        D * Δ + H.edgeSet.ncard := by
      have h1 : ∑ h ∈ Finset.Icc 1 (h_min - 1), layerW F h +
          ∑ h ∈ Finset.Icc h_min (D - 1), layerW F h + layerW F D + 2 * (w_star - k_K) ≤
          ((h_min - 1) * Δ + (D - h_min) * Δ + Δ) +
          ((h_min - 1) * U.card + ∑ h ∈ Finset.Icc h_min (D - 1), (Us h).card + targetLFam F_low) +
          E_val := by omega
      omega
    omega

end Erdos561
