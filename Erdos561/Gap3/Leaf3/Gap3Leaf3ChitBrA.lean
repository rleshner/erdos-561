module

public import Erdos561.Gap3.Leaf3.Gap3Leaf3ChitBrABr2Driver3

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

private lemma sum_layerW_k0_drop_Cw {D W₁ W₂ r w_star : ℕ} (hD : 3 ≤ D)
    {F : Finset (List ℕ × List ℕ)} {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (ha_le_D : ∀ i : Fin a.length, a[i] ≤ D)
    (hW1_lt : W₁ < a.length) (hW2r_lt : W₂ + r < b.length)
    (hW1 : layerW F 1 = a.length + b.length - 1)
    {B C : Finset ℕ} (hB_sub : B ⊆ Finset.Icc 3 D) (hC_sub : C ⊆ Finset.Icc 3 D)
    (hBC_disj : Disjoint B C) (hBne : B.Nonempty)
    (hWh_A : ∀ h ∈ (Finset.Icc 2 D) \ (B ∪ C), layerW F h ≤ countGe a h + b.length - 1)
    (hWh_B : ∀ h ∈ B, layerW F h ≤ countGe a (h - 1) + countGe b 2 - 1)
    (hWh_C : ∀ h ∈ C, layerW F h ≤ (W₁ + W₂ + r) + w_star) :
    let Δ' := W₁ + W₂ + r
    let a' := a.drop W₁
    let b' := b.drop (W₂ + r)
    ∑ h ∈ Finset.Icc 1 D, layerW F h + countGe a' D ≤
      D * Δ' + (excessSum a' + a'.length) + countGe a' 2 +
      (D - B.card - C.card) * (b'.length - 1) +
      B.card * (countGe b' 2 - 1) + C.card * w_star := by
  intro Δ' a' b'
  set A_set := (Finset.Icc 2 D) \ (B ∪ C)
  have hB_sub2 : B ⊆ Finset.Icc 2 D := fun h hh => by
    have := Finset.mem_Icc.mp (hB_sub hh); exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
  have hC_sub2 : C ⊆ Finset.Icc 2 D := fun h hh => by
    have := Finset.mem_Icc.mp (hC_sub hh); exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
  have hBC_sub : B ∪ C ⊆ Finset.Icc 2 D := Finset.union_subset hB_sub2 hC_sub2
  have hcard_part : B.card + C.card + A_set.card = D - 1 := by
    have h1 := Finset.card_sdiff_add_card_eq_card hBC_sub
    have h2 := Finset.card_union_of_disjoint hBC_disj
    dsimp only [A_set]
    rw [Nat.card_Icc] at h1; omega
  have ha'_v : IsValidSeq a' := isValidSeq_drop ha W₁ hW1_lt
  have ha'_len : a'.length = a.length - W₁ := List.length_drop
  have hb'_len : b'.length = b.length - (W₂ + r) := List.length_drop
  have ha'_le_D : ∀ i : Fin a'.length, a'[i] ≤ D := fun i => by
    have hi' : W₁ + i.val < a.length := by have hlt := i.isLt; simp only [ha'_len] at hlt; omega
    have hget : a'[i.val]'(i.isLt) = a[W₁ + i.val]'hi' := List.getElem_drop
    change a'[i.val]'(i.isLt) ≤ D; rw [hget]; exact ha_le_D ⟨W₁ + i.val, hi'⟩
  have hIcc_split : Finset.Icc 1 D = insert 1 (Finset.Icc 2 D) := by ext x; simp; omega
  have h1_not : 1 ∉ Finset.Icc 2 D := by simp
  have hsum_all := sum_countGe_eq_excessSum_add_len ha'_v ha'_le_D
  have hcg1 : countGe a' 1 = a'.length := ns_countGe_one_eq_length ha'_v
  have hsum2D : ∑ h ∈ Finset.Icc 2 D, countGe a' h = excessSum a' := by
    rw [hIcc_split, Finset.sum_insert h1_not, hcg1] at hsum_all; omega
  have hsum_disj : ∑ h ∈ Finset.Icc 2 D, layerW F h =
      (∑ h ∈ A_set, layerW F h) + (∑ h ∈ B, layerW F h) + (∑ h ∈ C, layerW F h) := by
    have h1 := (Finset.sum_sdiff hBC_sub (f := fun h => layerW F h)).symm
    have h2 := Finset.sum_union hBC_disj (f := fun h => layerW F h)
    change ∑ h ∈ Finset.Icc 2 D, layerW F h = (∑ h ∈ A_set, layerW F h) + ∑ h ∈ B ∪ C, layerW F h at h1
    omega
  have hsum_A : ∑ h ∈ A_set, layerW F h ≤
      A_set.card * Δ' + (∑ h ∈ A_set, countGe a' h) + A_set.card * (b'.length - 1) := by
    calc ∑ h ∈ A_set, layerW F h
        ≤ ∑ h ∈ A_set, (Δ' + countGe a' h + (b'.length - 1)) := Finset.sum_le_sum fun h hh => by
            have h1 := hWh_A h hh
            have h2 := countGe_le_add_drop ha.2.2 W₁ h
            dsimp only [a', Δ'] at h2 ⊢; omega
      _ = A_set.card * Δ' + (∑ h ∈ A_set, countGe a' h) + A_set.card * (b'.length - 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
              smul_eq_mul, smul_eq_mul]
  have hsum_B : ∑ h ∈ B, layerW F h ≤
      B.card * Δ' + (∑ h ∈ B, countGe a' (h - 1)) + B.card * (countGe b' 2 - 1) := by
    calc ∑ h ∈ B, layerW F h
        ≤ ∑ h ∈ B, (Δ' + countGe a' (h - 1) + (countGe b' 2 - 1)) := Finset.sum_le_sum fun h hh => by
            have h1 := hWh_B h hh
            have h2 := countGe_le_add_drop ha.2.2 W₁ (h - 1)
            have h3 := countGe_le_add_drop hb.2.2 (W₂ + r) 2
            dsimp only [a', b', Δ'] at h2 h3 ⊢
            by_cases hcb : 1 ≤ countGe b' 2
            · omega
            · have hcb0 : countGe b' 2 = 0 := by omega
              rw [hcb0] at h3 ⊢; omega
      _ = B.card * Δ' + (∑ h ∈ B, countGe a' (h - 1)) + B.card * (countGe b' 2 - 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
              smul_eq_mul, smul_eq_mul]
  have hsum_C : ∑ h ∈ C, layerW F h ≤ C.card * Δ' + C.card * w_star := by
    calc ∑ h ∈ C, layerW F h
        ≤ ∑ _h ∈ C, (Δ' + w_star) := Finset.sum_le_sum fun h hh => hWh_C h hh
      _ = C.card * Δ' + C.card * w_star := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
  have hanti : ∑ h ∈ A_set, countGe a' h + ∑ h ∈ B, countGe a' (h - 1) + ∑ h ∈ C, countGe a' h ≤
      excessSum a' + (countGe a' 2 - countGe a' D) := by
    have h1 := antitone_ABC_sum_le hD (fun h => countGe a' h)
      (fun u v _ huv _ => ns_countGe_antitone a' huv) hB_sub hC_sub hBC_disj
    rw [if_neg (Finset.nonempty_iff_ne_empty.mp hBne), hsum2D] at h1
    exact h1
  have hcaD_le2 : countGe a' D ≤ countGe a' 2 := ns_countGe_antitone a' (by omega)
  have hW_tot : ∑ h ∈ Finset.Icc 1 D, layerW F h =
      (Δ' + a'.length + b'.length - 1) + ∑ h ∈ Finset.Icc 2 D, layerW F h := by
    rw [hIcc_split, Finset.sum_insert h1_not, hW1]; dsimp only [Δ']; omega
  have hmul_D : D * Δ' = Δ' + A_set.card * Δ' + B.card * Δ' + C.card * Δ' := by
    have : D = 1 + A_set.card + B.card + C.card := by omega
    rw [this, Nat.add_mul, Nat.add_mul, Nat.add_mul, one_mul]
  have hmul_t : (D - B.card - C.card) * (b'.length - 1) =
      (b'.length - 1) + A_set.card * (b'.length - 1) := by
    have : D - B.card - C.card = 1 + A_set.card := by omega
    rw [this, Nat.add_mul, one_mul]
  have hb'_pos : 1 ≤ b'.length := by omega
  omega

private lemma chit_brA_Cbig_empty_Bne
    {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {F : Finset (List ℕ × List ℕ)}
    {a_top b_top : List ℕ} (ha_v : IsValidSeq a_top) (hb_v : IsValidSeq b_top)
    (hArr_ab : Arrows G (starForestL a_top) (starForestL b_top))
    (ha_le_D : ∀ i : Fin a_top.length, a_top[i] ≤ D)
    {Ks : List (Finset (Fin N))} (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {K_star : Finset (Fin N)} (hK_mem : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁_sub : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)}
    {e_const W Δ' : ℕ}
    (h2W_ec : 2 * W ≤ e_const)
    (hLF_sum : targetLFam F = (∑ h ∈ Finset.Icc 1 D, layerW F h) + W)
    (hG_lb : D * Δ' + D * (K_star.card / 2) + e_const +
        (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤ G.edgeSet.ncard)
    (hca2_le : countGe a_top 2 ≤ (∑ K ∈ Ks₁, K.card / 2) + K_star.card / 2)
    (hs_gt : (∑ K ∈ Ks₁, K.card / 2) + K_star.card / 2 < a_top.length)
    (hW2r_lt : (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card < b_top.length)
    (ht_le : b_top.length ≤ (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + K_star.card / 2)
    (hΔ'_eq : Δ' = (∑ K ∈ Ks₁, K.card / 2) + (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)
    (hW1_eq : layerW F 1 = a_top.length + b_top.length - 1)
    (hcaD_pos : 1 ≤ countGe a_top D)
    (hWtop_ge : countGe a_top D + countGe b_top 2 - 1 ≤ W)
    {B C : Finset ℕ} (hB_sub : B ⊆ Finset.Icc 3 D) (hC_sub : C ⊆ Finset.Icc 3 D)
    (hBC_disj : Disjoint B C) (hBne : B.Nonempty)
    (hWh_A : ∀ h ∈ Finset.Icc 2 D \ (B ∪ C), layerW F h ≤ countGe a_top h + b_top.length - 1)
    (hWh_B : ∀ h ∈ B, layerW F h ≤ countGe a_top (h - 1) + countGe b_top 2 - 1)
    (hC_le_Δ : ∀ h ∈ C, layerW F h ≤ Δ' + K_star.card / 2) :
    targetLFam F ≤ G.edgeSet.ncard := by
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  set Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
  set W₁ := ∑ K ∈ Ks₁, K.card / 2
  set W₂ := ∑ K ∈ Ks₂, K.card / 2
  set w_star := K_star.card / 2
  set s := a_top.length
  set t := b_top.length
  set s' := s - W₁
  set t' := t - (W₂ + X.card)
  set a' := a_top.drop W₁
  set b' := b_top.drop (W₂ + X.card)
  have hK_card : K_star.card = 2 * w_star + 1 := by
    have := oddDegDComp_card_eq (hcomp K_star hK_mem); omega
  have hW1_lt_s : W₁ < s := by dsimp only [W₁, w_star, s] at hs_gt ⊢; omega
  have hs'_gt : w_star < s' := by dsimp only [W₁, w_star, s, s'] at hs_gt ⊢; omega
  have ht'_pos : 1 ≤ t' := by dsimp only [W₂, Ks₂, t, t'] at hW2r_lt ⊢; omega
  have ht'_le : t' ≤ w_star := by dsimp only [W₂, Ks₂, w_star, t, t'] at ht_le ⊢; omega
  have ha'_len : a'.length = s' := List.length_drop
  have hb'_len : b'.length = t' := List.length_drop
  have hca'2_le : countGe a' 2 ≤ w_star := by
    rw [ns_countGe_drop_antitone ha_v.2.2 W₁ 2]
    dsimp only [W₁, w_star] at hca2_le ⊢; omega
  have hca'2_le_s' : countGe a' 2 ≤ s' := by rw [← ha'_len]; exact List.length_filter_le ..
  have hcb'2_eq : countGe b' 2 = countGe b_top 2 - (W₂ + X.card) :=
    ns_countGe_drop_antitone hb_v.2.2 (W₂ + X.card) 2
  have hcb'2_le_t' : countGe b' 2 ≤ t' := by rw [← hb'_len]; exact List.length_filter_le ..
  have hcb'2_le_W : countGe b' 2 ≤ W := by omega
  have hB_pos : 1 ≤ B.card := Finset.card_pos.mpr hBne
  have hBC_card_le : B.card + C.card ≤ D - 2 := by
    have h1 : B ∪ C ⊆ Finset.Icc 3 D := Finset.union_subset hB_sub hC_sub
    have h2 := Finset.card_le_card h1
    rw [Finset.card_union_of_disjoint hBC_disj, Nat.card_Icc] at h2; omega
  have hD_BC_ge2 : 2 ≤ D - B.card - C.card := by omega
  have hdrop_B1 := sum_layerW_k0_drop_Cw (by omega) ha_v hb_v ha_le_D hW1_lt_s hW2r_lt hW1_eq
    hB_sub hC_sub hBC_disj hBne hWh_A hWh_B
    (fun h hh => by rw [← hΔ'_eq]; exact hC_le_Δ h hh)
  change ∑ h ∈ Finset.Icc 1 D, layerW F h + countGe a' D ≤
    D * (W₁ + W₂ + X.card) + (excessSum a' + a'.length) + countGe a' 2 +
    (D - B.card - C.card) * (b'.length - 1) +
    B.card * (countGe b' 2 - 1) + C.card * w_star at hdrop_B1
  rw [ha'_len, hb'_len, ← hΔ'_eq] at hdrop_B1
  have hred_of : ∀ (U : Finset (Fin N)), U.card ≤ t' - 1 →
      ∃ (R : SimpleGraph (Fin N)),
        (∀ x y, R.Adj x y → (∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K) ∨ (x ∈ K_star ∧ y ∈ K_star) ∨
          (deleteVertsEdges H U).Adj x y) ∧
        Nonempty ((starForestL a_top).Copy R) := by
    intro U hUc
    let H_R := deleteVertsEdges H U
    let R : SimpleGraph (Fin N) :=
      { Adj := fun x y => G.Adj x y ∧
          ((∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K) ∨ (x ∈ K_star ∧ y ∈ K_star) ∨ H_R.Adj x y)
        symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.elim (fun ⟨K, hKm, hx, hy⟩ => Or.inl ⟨K, hKm, hy, hx⟩)
          (fun h => h.elim (fun ⟨hx, hy⟩ => Or.inr (Or.inl ⟨hy, hx⟩)) (fun hH => Or.inr (Or.inr hH.symm)))⟩⟩
        loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
    rcases hArr_ab R (fun _ _ h => h.1) with hred | hblue
    · exact ⟨R, fun _ _ h => h.2, hred⟩
    · obtain ⟨cB⟩ := hblue; exfalso
      have hB_cov : ∀ x y, (G \ R).Adj x y →
          (∃ K ∈ Ks₂, x ∈ K ∧ y ∈ K) ∨ x ∈ X ∨ y ∈ X ∨ x ∈ U ∨ y ∈ U ∨ (⊥ : SimpleGraph (Fin N)).Adj x y := by
        intro x y ⟨hGxy, hnotR⟩
        by_cases hexK : ∃ K ∈ Ks, x ∈ K ∧ y ∈ K
        · obtain ⟨K, hKm, hxK, hyK⟩ := hexK
          by_cases hEq : K = K_star
          · exact absurd ⟨hGxy, Or.inr (Or.inl ⟨hEq ▸ hxK, hEq ▸ hyK⟩)⟩ hnotR
          · by_cases h1 : K ∈ Ks₁
            · exact absurd ⟨hGxy, Or.inl ⟨K, h1, hxK, hyK⟩⟩ hnotR
            · exact Or.inl ⟨K, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hEq, List.mem_toFinset.mpr hKm⟩, h1⟩, hxK, hyK⟩
        · have hGrem : (delIntEdgesList G Ks).Adj x y :=
            (delIntEdgesList_adj_iff_l3 G Ks x y).mpr ⟨hGxy, fun K hKm hxy => hexK ⟨K, hKm, hxy⟩⟩
          by_cases hxX : x ∈ X; · exact Or.inr (Or.inl hxX)
          by_cases hyX : y ∈ X; · exact Or.inr (Or.inr (Or.inl hyX))
          by_cases hxU : x ∈ U; · exact Or.inr (Or.inr (Or.inr (Or.inl hxU)))
          by_cases hyU : y ∈ U; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hyU))))
          exact absurd ⟨hGxy, Or.inr (Or.inr ⟨⟨hGrem, hxX, hyX⟩, hxU, hyU⟩)⟩ hnotR
      have hle := blue_starForest_le_starCover (Ks₂ := Ks₂) (X := X) (U₂ := U) (H₂ := ⊥) hb_v hB_cov cB
      simp only [SimpleGraph.edgeSet_bot, Set.ncard_empty, add_zero] at hle
      dsimp only [Ks₂, W₂, t, t'] at hle hUc ht'_pos; omega
  obtain ⟨U_B, hUB_le, _, hUB_e, hUB_end⟩ := greedy_peel_deg_ge H (d_min := 2) (by omega) (t' - 1)
  rcases hUB_end with hUB_eq | hUB_deg1
  · obtain ⟨R, hRsub, ⟨cA⟩⟩ := hred_of U_B (by omega)
    have h1 := (red_Kstar_HR_edge_bounds (R := R) (H_R := deleteVertsEdges H U_B) (Ks₁ := Ks₁)
      (K_star := K_star) hRsub ha_v cA).1
    change excessSum a' + a'.length ≤ 2 * w_star + (deleteVertsEdges H U_B).edgeSet.ncard at h1
    rw [ha'_len] at h1
    have heH_use : 2 * (t' - 1) + (deleteVertsEdges H U_B).edgeSet.ncard ≤ H.edgeSet.ncard := by
      rw [← hUB_eq]; exact hUB_e
    have hsplit_t : (D - B.card - C.card) * (t' - 1) =
        2 * (t' - 1) + (D - B.card - C.card - 2) * (t' - 1) := by
      have : D - B.card - C.card = 2 + (D - B.card - C.card - 2) := by omega
      conv_lhs => rw [this, Nat.add_mul]
    have hsplit_b : B.card * (countGe b' 2 - 1) = (countGe b' 2 - 1) + (B.card - 1) * (countGe b' 2 - 1) := by
      have : B.card = 1 + (B.card - 1) := by omega
      conv_lhs => rw [this, Nat.add_mul, one_mul]
    have hrem_t : (D - B.card - C.card - 2) * (t' - 1) ≤ (D - B.card - C.card - 2) * w_star :=
      Nat.mul_le_mul_left _ (by omega)
    have hrem_b : (B.card - 1) * (countGe b' 2 - 1) ≤ (B.card - 1) * w_star :=
      Nat.mul_le_mul_left _ (by omega)
    have hwD : 2 * w_star + w_star + (D - B.card - C.card - 2) * w_star +
        (B.card - 1) * w_star + C.card * w_star = D * w_star := by
      have : 2 + 1 + (D - B.card - C.card - 2) + (B.card - 1) + C.card = D := by omega
      calc 2 * w_star + w_star + (D - B.card - C.card - 2) * w_star +
            (B.card - 1) * w_star + C.card * w_star
          = (2 + 1 + (D - B.card - C.card - 2) + (B.card - 1) + C.card) * w_star := by ring
        _ = D * w_star := by rw [this]
    have hcb_m1_W : countGe b' 2 - 1 ≤ W := by omega
    linarith only [hLF_sum, hdrop_B1, h1, heH_use, hsplit_t, hsplit_b, hrem_t, hrem_b, hwD,
      hca'2_le, hcb_m1_W, h2W_ec, hG_lb]
  · set H₂ := deleteVertsEdges H U_B
    set k₂ := U_B.card
    set k₁ := (t' - 1) - k₂
    have hH₂_deg : ∀ v, H₂.degree v ≤ 1 := fun v => by have := hUB_deg1 v; omega
    have hD_BC_m1 : 1 ≤ D - B.card - C.card - 1 := by omega
    have hsplit_t1 : (D - B.card - C.card) * (t' - 1) =
        (t' - 1) + (D - B.card - C.card - 1) * (t' - 1) := by
      have : D - B.card - C.card = 1 + (D - B.card - C.card - 1) := by omega
      conv_lhs => rw [this, Nat.add_mul, one_mul]
    have hsplit_b1 : B.card * (countGe b' 2 - 1) =
        (countGe b' 2 - 1) + (B.card - 1) * (countGe b' 2 - 1) := by
      have : B.card = 1 + (B.card - 1) := by omega
      conv_lhs => rw [this, Nat.add_mul, one_mul]
    have hrem_t1 : (D - B.card - C.card - 1) * (t' - 1) + (D - B.card - C.card - 1) ≤
        (D - B.card - C.card - 1) * w_star := by
      calc (D - B.card - C.card - 1) * (t' - 1) + (D - B.card - C.card - 1)
          = (D - B.card - C.card - 1) * ((t' - 1) + 1) := by rw [Nat.mul_add, mul_one]
        _ = (D - B.card - C.card - 1) * t' := by rw [Nat.sub_add_cancel ht'_pos]
        _ ≤ (D - B.card - C.card - 1) * w_star := Nat.mul_le_mul_left _ ht'_le
    have hrem_b1 : (B.card - 1) * (countGe b' 2 - 1) ≤ (B.card - 1) * w_star :=
      Nat.mul_le_mul_left _ (by omega)
    have hwD2 : 2 * w_star + (D - B.card - C.card - 1) * w_star +
        (B.card - 1) * w_star + C.card * w_star = D * w_star := by
      have : 2 + (D - B.card - C.card - 1) + (B.card - 1) + C.card = D := by omega
      calc 2 * w_star + (D - B.card - C.card - 1) * w_star +
            (B.card - 1) * w_star + C.card * w_star
          = (2 + (D - B.card - C.card - 1) + (B.card - 1) + C.card) * w_star := by ring
        _ = D * w_star := by rw [this]
    by_cases htau_lt : k₂ + H₂.edgeSet.ncard < t'
    · have hiso := vertex_isolation_bound_with_U (Ks := Ks) (K_star := K_star) (Ks₁ := Ks₁)
        (X := X) (U₂ := U_B) ha_v hb_v hArr_ab hK_mem hKs₁_sub
        (by dsimp only [H₂, H, k₂, Ks₂, W₂, t, t'] at htau_lt ⊢; omega)
        (by dsimp only [H₂, H, k₂, Ks₂, W₂, t, t'] at htau_lt ht'_le ⊢; omega)
      change excessSum a' + 2 * a'.length + t' ≤ K_star.card + 1 + (k₂ + H₂.edgeSet.ncard) at hiso
      rw [ha'_len, hK_card] at hiso
      have htau_eH : k₂ + H₂.edgeSet.ncard ≤ H.edgeSet.ncard := by
        change 2 * k₂ + H₂.edgeSet.ncard ≤ H.edgeSet.ncard at hUB_e; omega
      have ht'_sub : (t' - 1) + 1 = t' := Nat.sub_add_cancel ht'_pos
      have hcb_m1_W : countGe b' 2 - 1 ≤ W := by omega
      linarith only [hLF_sum, hdrop_B1, hiso, hca'2_le_s', htau_eH, ht'_sub,
        hsplit_t1, hsplit_b1, hrem_t1, hrem_b1, hwD2, hcb_m1_W, h2W_ec, hG_lb, hD_BC_m1]
    · by_cases hk2_lt : k₂ < countGe b' 2
      · have hiso := vertex_isolation_bound_with_U_deg2 (Ks := Ks) (K_star := K_star) (Ks₁ := Ks₁)
          (X := X) (U₂ := U_B) ha_v hb_v hArr_ab hK_mem hKs₁_sub hH₂_deg
          (by dsimp only [k₂, Ks₂, W₂, b'] at hk2_lt ⊢; exact hk2_lt)
          (by dsimp only [k₂, Ks₂, W₂, b'] at hk2_lt hcb'2_le_t' ht'_le ⊢; omega)
        change excessSum a' + 2 * a'.length + countGe b' 2 ≤ K_star.card + 1 + k₂ at hiso
        rw [ha'_len, hK_card] at hiso
        have hk2_eH : (t' - 1) + k₂ ≤ H.edgeSet.ncard := by
          change 2 * k₂ + H₂.edgeSet.ncard ≤ H.edgeSet.ncard at hUB_e; omega
        have hcb_sub : (countGe b' 2 - 1) + 1 = countGe b' 2 := Nat.sub_add_cancel (by omega)
        have hW_ec : W ≤ e_const := by linarith only [h2W_ec]
        linarith only [hLF_sum, hdrop_B1, hiso, hca'2_le_s', hk2_eH, hcb_sub,
          hsplit_t1, hsplit_b1, hrem_t1, hrem_b1, hwD2, hW_ec, hG_lb, hD_BC_m1]
      · push Not at hk2_lt
        obtain ⟨U₁, hU₁_eq, hU₁_e, _⟩ :=
          peel_bdry_first_from_H2 H₂ hH₂_deg ∅ (k₁ := k₁) (by omega)
        set H_R := deleteVertsEdges H₂ U₁
        have hHR_deg : ∀ v, H_R.degree v ≤ 1 := fun v =>
          le_trans (degree_le_of_le (deleteVertsEdges_le _ _)) (hH₂_deg v)
        have hdel_un : deleteVertsEdges H (U_B ∪ U₁) = H_R :=
          (deleteVertsEdges_union H U_B U₁).symm
        have hUc : (U_B ∪ U₁).card ≤ t' - 1 := by
          have h1 := Finset.card_union_le U_B U₁
          have h2 : k₂ + k₁ = t' - 1 := Nat.add_sub_of_le hUB_le
          change (U_B ∪ U₁).card ≤ U_B.card + U₁.card at h1
          rw [hU₁_eq] at h1
          exact le_trans h1 (le_of_eq h2)
        obtain ⟨R, hRsub, ⟨cA⟩⟩ := hred_of (U_B ∪ U₁) hUc
        have hRsub' : ∀ x y, R.Adj x y → (∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K) ∨
            (x ∈ K_star ∧ y ∈ K_star) ∨ H_R.Adj x y := hdel_un ▸ hRsub
        have hRed_cg2 := (red_Kstar_HR_extra_bounds (R := R) (H_R := H_R) (Ks₁ := Ks₁) (K_star := K_star)
          hRsub' ha_v cA).2 hHR_deg
        change countGe a' 2 + excessSum a' + a'.length ≤ K_star.card + H_R.edgeSet.ncard at hRed_cg2
        rw [ha'_len, hK_card] at hRed_cg2
        have heH_HR : (t' - 1) + k₂ + H_R.edgeSet.ncard ≤ H.edgeSet.ncard := by
          change 2 * k₂ + H₂.edgeSet.ncard ≤ H.edgeSet.ncard at hUB_e
          have hk12 : k₂ + k₁ = t' - 1 := Nat.add_sub_of_le hUB_le
          linarith only [hUB_e, hU₁_e, hk12]
        have hW_ec : W ≤ e_const := by linarith only [h2W_ec]
        have hcb_le_k2 : countGe b' 2 - 1 ≤ k₂ := Nat.sub_le_of_le_add (le_trans hk2_lt (Nat.le_add_right _ _))
        linarith only [hLF_sum, hdrop_B1, hRed_cg2, heH_HR, hcb_le_k2,
          hsplit_t1, hsplit_b1, hrem_t1, hrem_b1, hwD2, hW_ec, hG_lb, hD_BC_m1]

private lemma arith_B0_single {C D W_red t Δ : ℕ}
    (hC1 : 1 ≤ C) (hCD : C + 2 ≤ D) (hW : 2 * W_red + t ≤ 2 * Δ) (ht : t ≤ Δ) :
    (C + 1) * W_red + (D - C) * t ≤ D * Δ := by
  by_cases h2D : 3 * C + 1 ≤ 2 * D
  · have h1 : (C + 1) * (2 * W_red + t) ≤ (C + 1) * (2 * Δ) := Nat.mul_le_mul_left _ hW
    have h2 : (2 * D - 3 * C - 1) * t ≤ (2 * D - 3 * C - 1) * Δ := Nat.mul_le_mul_left _ ht
    have hcoef : 2 * (D - C) = (C + 1) + (2 * D - 3 * C - 1) := by omega
    have h3 : 2 * ((C + 1) * W_red + (D - C) * t) =
        (C + 1) * (2 * W_red + t) + (2 * D - 3 * C - 1) * t := by
      calc 2 * ((C + 1) * W_red + (D - C) * t)
          = (C + 1) * (2 * W_red) + 2 * (D - C) * t := by ring
        _ = (C + 1) * (2 * W_red) + ((C + 1) + (2 * D - 3 * C - 1)) * t := by rw [hcoef]
        _ = (C + 1) * (2 * W_red + t) + (2 * D - 3 * C - 1) * t := by ring
    have h4 : (C + 1) * (2 * Δ) + (2 * D - 3 * C - 1) * Δ ≤ 2 * D * Δ := by
      have h5 : (C + 1) * 2 + (2 * D - 3 * C - 1) ≤ 2 * D := by omega
      nlinarith only [h5]
    linarith only [h1, h2, h3, h4]
  · push Not at h2D
    have h1 : (C + 1) * (2 * W_red + t) ≤ (C + 1) * (2 * Δ) := Nat.mul_le_mul_left _ hW
    have h2 : 2 * ((C + 1) * W_red + (D - C) * t) ≤ (C + 1) * (2 * W_red + t) := by
      have h3 : 2 * (D - C) ≤ C + 1 := by omega
      nlinarith only [h3]
    have h3 : (C + 1) * (2 * Δ) ≤ 2 * D * Δ := by
      have h4 : (C + 1) * 2 ≤ 2 * D := by omega
      nlinarith only [h4]
    linarith only [h1, h2, h3]

private lemma arith_B0_kr2 {C D W_red t Δ : ℕ}
    (hC1 : 1 ≤ C) (hCD : C + 2 ≤ D) (hW1 : W_red ≤ Δ) (hW2 : W_red ≤ 2 * (Δ - t)) (ht : t ≤ Δ) :
    (C + 1) * W_red + (D - C) * t ≤ D * Δ := by
  by_cases h2t : 2 * t ≤ Δ
  · have h1 : (C + 1) * W_red ≤ (C + 1) * Δ := Nat.mul_le_mul_left _ hW1
    have h2 : (D - C) * (2 * t) ≤ (D - C) * Δ := Nat.mul_le_mul_left _ h2t
    have h3 : (2 * (C + 1) + (D - C)) * Δ ≤ 2 * D * Δ := by
      have h4 : 2 * (C + 1) + (D - C) ≤ 2 * D := by omega
      exact Nat.mul_le_mul_right Δ h4
    nlinarith only [h1, h2, h3]
  · push Not at h2t
    have h1 : (C + 1) * W_red ≤ (C + 1) * (2 * (Δ - t)) := Nat.mul_le_mul_left _ hW2
    have h2 : 2 * ((C + 1) * (Δ - t)) + (D - C) * t ≤ D * Δ := by
      zify [show C ≤ D by omega, ht]
      have hDc : (C : ℤ) ≤ D - 2 := by omega
      have h2t' : (Δ : ℤ) ≤ 2 * t := by omega
      have hc1 : (1 : ℤ) ≤ C := by omega
      nlinarith only [hDc, h2t', hc1, ht]
    linarith only [h1, h2]

private lemma arith_B0_kr3 {C D W_red t Δ : ℕ}
    (hCD : C + 2 ≤ D) (hW1 : W_red ≤ Δ) (hW2 : 2 * W_red ≤ 3 * (Δ - t)) (ht : t ≤ Δ) :
    4 * ((C + 1) * W_red + (D - C) * t) + W_red ≤ 4 * D * Δ := by
  by_cases h3t : 3 * t ≤ Δ
  · have h1 : (4 * C + 5) * W_red ≤ (4 * C + 5) * Δ := Nat.mul_le_mul_left _ hW1
    have h2 : 4 * (D - C) * (3 * t) ≤ 4 * (D - C) * Δ := Nat.mul_le_mul_left _ h3t
    have h3 : 3 * (4 * C + 5) + 4 * (D - C) ≤ 12 * D := by omega
    have h4 : (3 * (4 * C + 5) + 4 * (D - C)) * Δ ≤ 12 * D * Δ := Nat.mul_le_mul_right Δ h3
    nlinarith only [h1, h2, h4]
  · push Not at h3t
    have h1 : (4 * C + 5) * (2 * W_red) ≤ (4 * C + 5) * (3 * (Δ - t)) := Nat.mul_le_mul_left _ hW2
    have h2 : 3 * (4 * C + 5) * (Δ - t) + 8 * (D - C) * t ≤ 8 * D * Δ := by
      zify [show C ≤ D by omega, ht]
      have hDc : (0 : ℤ) ≤ 24 * ((D : ℤ) - C) - 45 := by omega
      have h3t' : (0 : ℤ) ≤ 3 * t - Δ := by omega
      have hdt : (0 : ℤ) ≤ Δ - t := by omega
      have hc0 : (0 : ℤ) ≤ 12 * C := by omega
      have hid : 3 * ((8 : ℤ) * D * Δ - (3 * (4 * C + 5) * (Δ - t) + 8 * (D - C) * t)) =
          (3 * t - Δ) * (12 * C) + (Δ - t) * (24 * (D - C) - 45) := by ring
      nlinarith only [hid, hDc, h3t', hdt, hc0]
    linarith only [h1, h2]

private lemma uncond_Vin_vertex_edge_bdry_bound {N : ℕ} {R H_R : SimpleGraph (Fin N)}
    {K_red : Finset (Finset (Fin N))}
    (hR_cov : ∀ x y, R.Adj x y → (∃ K ∈ K_red, x ∈ K ∧ y ∈ K) ∨ H_R.Adj x y)
    {a : List ℕ} (ha : IsValidSeq a) (c : (starForestL a).Copy R) :
    let V_red := K_red.biUnion id
    2 * a.length + excessSum a + bdryEdgeCount H_R V_red ≤ V_red.card + 2 * H_R.edgeSet.ncard := by
  intro V_red
  let E_bd := H_R.edgeFinset.filter (fun e => ∃ v ∈ V_red, v ∈ e)
  let E_out := H_R.edgeFinset \ E_bd
  have hE_disj : Disjoint E_bd E_out := Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h2).2 h1
  have hE_un : E_bd ∪ E_out = H_R.edgeFinset := Finset.union_sdiff_of_subset (Finset.filter_subset ..)
  have hE_tot : E_bd.card + E_out.card = H_R.edgeSet.ncard := by
    rw [← Finset.card_union_of_disjoint hE_disj, hE_un, ← H_R.coe_edgeFinset, Set.ncard_coe_finset]
  have hEbd_eq : E_bd.card = bdryEdgeCount H_R V_red := rfl
  let V_bd := E_bd.biUnion (fun e : Sym2 (Fin N) => e.toFinset \ V_red)
  let V_out := E_out.biUnion (fun e : Sym2 (Fin N) => e.toFinset)
  have hVbd_le : V_bd.card ≤ E_bd.card := by
    calc V_bd.card ≤ ∑ e ∈ E_bd, (e.toFinset \ V_red).card := Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ E_bd, 1 := Finset.sum_le_sum fun e he => by
          obtain ⟨v, hvV, hve⟩ := (Finset.mem_filter.mp he).2
          induction e using Sym2.ind with | _ x y =>
            rw [Sym2.toFinset_mk_eq]; simp only [Sym2.mem_iff] at hve
            have hv_in : v ∈ ({x, y} : Finset (Fin N)) := by simp [hve]
            have hss : ({v} : Finset (Fin N)) ⊆ {x, y} := Finset.singleton_subset_iff.mpr hv_in
            have hd := Finset.card_sdiff_add_card_eq_card hss
            have hsub : ({x, y} \ V_red : Finset (Fin N)) ⊆ {x, y} \ {v} :=
              Finset.sdiff_subset_sdiff Subset.rfl (Finset.singleton_subset_iff.mpr hvV)
            have hc2 := Finset.card_le_card hsub
            have hc : ({x, y} : Finset (Fin N)).card ≤ 2 := Finset.card_le_two
            simp only [Finset.card_singleton] at hd; omega
      _ = E_bd.card := by simp
  have hVout_le : V_out.card ≤ 2 * E_out.card := by
    calc V_out.card ≤ ∑ e ∈ E_out, e.toFinset.card := Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ E_out, 2 := Finset.sum_le_sum fun e _ => by
          induction e using Sym2.ind with | _ x y => rw [Sym2.toFinset_mk_eq]; exact Finset.card_le_two
      _ = 2 * E_out.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  let starV (i : Fin a.length) : Finset (Fin N) :=
    (Finset.univ : Finset (Fin (a[i] + 1))).image (fun j => c ⟨i, j⟩)
  have hsub_V : (Finset.univ : Finset (Fin a.length)).biUnion starV ⊆ V_red ∪ V_bd ∪ V_out := by
    intro w hw; rcases Finset.mem_biUnion.mp hw with ⟨i, _, hw'⟩
    rcases Finset.mem_image.mp hw' with ⟨j, _, rfl⟩
    have hpos := isValidSeq_pos ha i
    let j' : Fin (a[i] + 1) := if j = 0 then ⟨1, Nat.succ_lt_succ hpos⟩ else 0
    have hadj : R.Adj (c ⟨i, j⟩) (c ⟨i, j'⟩) := by
      refine c.toHom.map_rel ?_
      by_cases hj : j = 0
      · subst hj; simp only [j', ↓reduceIte, starForestL, starForest_adj]
        exact ⟨fun h => by have := congrArg Fin.val (eq_of_heq (Sigma.mk.inj h).2); simp at this,
          trivial, Or.inl rfl⟩
      · simp only [j', hj, ↓reduceIte, starForestL, starForest_adj]
        exact ⟨fun h => hj (eq_of_heq (Sigma.mk.inj h).2), trivial, Or.inr rfl⟩
    rcases hR_cov _ _ hadj with ⟨K, hK, h1K, _⟩ | hH
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨K, hK, h1K⟩))
    · by_cases hwV : c ⟨i, j⟩ ∈ V_red
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hwV)
      · have heH : s(c ⟨i, j⟩, c ⟨i, j'⟩) ∈ H_R.edgeFinset := H_R.mem_edgeFinset.mpr hH
        by_cases hebd : s(c ⟨i, j⟩, c ⟨i, j'⟩) ∈ E_bd
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨_, hebd, Finset.mem_sdiff.mpr ⟨Sym2.mem_toFinset.mpr (Sym2.mem_mk_left ..), hwV⟩⟩))
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨_, Finset.mem_sdiff.mpr ⟨heH, hebd⟩, Sym2.mem_toFinset.mpr (Sym2.mem_mk_left ..)⟩)
  have hdisj_sv : ((Finset.univ : Finset (Fin a.length)) : Set (Fin a.length)).PairwiseDisjoint starV :=
    fun i₁ _ i₂ _ hne => by
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro w hw₁ hw₂
    rcases Finset.mem_image.mp hw₁ with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hw₂ with ⟨_, _, heq⟩
    exact hne (congrArg Sigma.fst (c.injective heq)).symm
  have hcard_sv : ∀ i : Fin a.length, (starV i).card = a[i] + 1 := fun i => by
    dsimp only [starV]
    have hinj : Set.InjOn (fun j : Fin (a[i] + 1) => c ⟨i, j⟩) (Finset.univ : Finset (Fin (a[i] + 1))) :=
      fun j₁ _ j₂ _ h => eq_of_heq (Sigma.mk.inj (c.injective h)).2
    rw [Finset.card_image_of_injOn hinj, Finset.card_univ, Fintype.card_fin]
  have hsum_sv : 2 * a.length + excessSum a =
      ((Finset.univ : Finset (Fin a.length)).biUnion starV).card := by
    rw [Finset.card_biUnion hdisj_sv]
    have h1 : ∀ i : Fin a.length, (starV i).card = 2 + (a[i] - 1) := fun i => by
      rw [hcard_sv i]; have := isValidSeq_pos ha i; omega
    rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
    rfl
  have hVall : (V_red ∪ V_bd ∪ V_out).card ≤ V_red.card + V_bd.card + V_out.card :=
    le_trans (Finset.card_union_le ..) (Nat.add_le_add_right (Finset.card_union_le ..) _)
  have hle_all := Finset.card_le_card hsub_V
  omega

private lemma arith_k1_le_case1 {r m C W e_const W_red k₁ k₂ : ℕ}
    (hr : 2 ≤ r) (hm : 2 ≤ m) (h2m : 2 * m ≤ W_red) (hW_ec : W ≤ e_const)
    (hC : 1 ≤ C) (hmul : m * (k₁ + k₂ + 1) ≤ W_red) :
    2 * r * W_red + r * m + (r + 1) * W ≤
      (r + 1) * (r * W_red + e_const + 2 * k₂ + k₁) - (r + 1) * r * (k₁ + k₂) + r * C := by
  have h2k : 2 * (k₁ + k₂ + 1) ≤ W_red := le_trans (Nat.mul_le_mul_right _ hm) hmul
  have hkle : (r + 1) * r * (k₁ + k₂) ≤ (r + 1) * (r * W_red + e_const + 2 * k₂ + k₁) := by
    have h1 : (r + 1) * (k₁ + k₂) ≤ r * W_red := by nlinarith only [h2k, hr]
    have h2 : (r + 1) * r * (k₁ + k₂) = r * ((r + 1) * (k₁ + k₂)) := by ring
    have h3 : r * (r * W_red) ≤ (r + 1) * (r * W_red + e_const + 2 * k₂ + k₁) := by nlinarith only [hr]
    nlinarith only [h1, h2, h3]
  zify [hkle]
  have hm0 : (0 : ℤ) ≤ m := by omega
  have hr0 : (0 : ℤ) ≤ r := by omega
  have hr1 : (0 : ℤ) ≤ r - 1 := by omega
  have hkm : (m : ℤ) * (k₁ + k₂) ≤ W_red - m := by
    have h1 : m * (k₁ + k₂) + m ≤ W_red := by
      have : m * (k₁ + k₂ + 1) = m * (k₁ + k₂) + m := by ring
      linarith only [hmul, this]
    zify at h1; exact le_sub_iff_add_le.mpr h1
  have hcore_m : ((m : ℤ) * r - r - 1) * W_red + (r + 1) * m ≤
      (m : ℤ) * (r * W_red - (r + 1) * (k₁ + k₂)) := by
    have h1 : (r + 1 : ℤ) * (m * (k₁ + k₂)) ≤ (r + 1) * (W_red - m) := by nlinarith only [hkm, hr0]
    nlinarith only [h1]
  have hW_lb : (2 * (r : ℤ) * m - r - 1) * m ≤
      ((m : ℤ) * r - r - 1) * W_red + (r + 1) * m := by
    have hcoeff : (0 : ℤ) ≤ m * r - r - 1 := by nlinarith only [hm, hr]
    have h1 : ((m : ℤ) * r - r - 1) * (2 * m) ≤ ((m : ℤ) * r - r - 1) * W_red := by
      nlinarith only [h2m, hcoeff]
    linarith only [h1]
  have hm_sq : (r : ℤ) * m * m ≤ (r - 1) * ((2 * r * m - r - 1) * m) := by
    have h1 : (0 : ℤ) ≤ (2 * r ^ 2 - 3 * r) * m - (r ^ 2 - 1) := by
      have hquad : (0 : ℤ) ≤ 2 * r ^ 2 - 3 * r := by nlinarith only [hr]
      have hdiff : (0 : ℤ) ≤ (2 * r ^ 2 - 3 * r) * 2 - (r ^ 2 - 1) := by nlinarith only [hr]
      nlinarith only [hm, hquad, hdiff]
    nlinarith only [h1, hm0]
  have hstep : (r : ℤ) * m * m ≤
      (r - 1) * (m * (r * (W_red : ℤ) - (r + 1) * (k₁ + k₂))) := by
    have h1 : (r - 1) * ((2 * (r : ℤ) * m - r - 1) * m) ≤
        (r - 1) * ((m : ℤ) * (r * W_red - (r + 1) * (k₁ + k₂))) := by
      nlinarith only [hcore_m, hW_lb, hr1]
    linarith only [hm_sq, h1]
  have hcomb_m : (m : ℤ) * ((r : ℤ) * m + (r + 1) * W - (r + 1) * e_const) ≤
      (m : ℤ) * ((r - 1) * (r * (W_red : ℤ) - (r + 1) * (k₁ + k₂))) := by
    have hW1 : (r + 1 : ℤ) * W ≤ (r + 1) * e_const := by nlinarith only [hW_ec, hr0]
    have h2 : (m : ℤ) * ((r : ℤ) * m + (r + 1) * W - (r + 1) * e_const) ≤ (r : ℤ) * m * m := by
      nlinarith only [hW1, hm0]
    nlinarith only [h2, hstep]
  have hfin : (r : ℤ) * m + (r + 1) * W - (r + 1) * e_const ≤
      (r - 1) * (r * (W_red : ℤ) - (r + 1) * (k₁ + k₂)) := by
    nlinarith only [hcomb_m, hm]
  have hC0 : (0 : ℤ) ≤ r * C := by positivity
  have hk20 : (0 : ℤ) ≤ (r + 1) * k₂ := by positivity
  have hid : ((r : ℤ) + 1) * (r * W_red + e_const + 2 * k₂ + k₁) - (r + 1) * r * (k₁ + k₂) =
      2 * r * W_red + (r - 1) * (r * W_red - (r + 1) * (k₁ + k₂)) + (r + 1) * k₂ + (r + 1) * e_const := by ring
  linarith only [hfin, hC0, hk20, hid]

private lemma arith_comb_r {r s E_A C W_red m H_R c2 bdry : ℕ} (hr : 2 ≤ r)
    (h1 : 2 * s + E_A + C + bdry ≤ 2 * W_red + m + 2 * H_R)
    (h2 : 2 * c2 + E_A + C ≤ 2 * W_red + m + bdry)
    (h3 : E_A ≤ (r - 1) * c2) :
    (r + 1) * (s + E_A) + r * C ≤ 2 * r * W_red + r * m + (r + 1) * H_R := by
  zify [show 1 ≤ r by omega] at h1 h2 h3 ⊢
  have hr0 : (0 : ℤ) ≤ r + 1 := by omega
  have hr1 : (0 : ℤ) ≤ r - 1 := by omega
  have hbd0 : (0 : ℤ) ≤ bdry := by omega
  have h1m : ((r : ℤ) + 1) * (2 * s + E_A + C + bdry) ≤
      (r + 1) * (2 * W_red + m + 2 * H_R) := by nlinarith only [h1, hr0]
  have h2m : ((r : ℤ) - 1) * (2 * c2 + E_A + C) ≤
      (r - 1) * (2 * W_red + m + bdry) := by nlinarith only [h2, hr1]
  nlinarith only [h1m, h2m, h3, hbd0]

private lemma chit_brA_Cbig_empty_B0_ge_k1
    {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    {a_top b_top : List ℕ} (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (ha_v : IsValidSeq a_top) (hb_v : IsValidSeq b_top)
    (hArr_ab : Arrows G (starForestL a_top) (starForestL b_top))
    (ha_le_D : ∀ i : Fin a_top.length, a_top[i] ≤ D)
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X : Finset (Fin N)}
    {W e_const w_tot Δ S_Us E_err : ℕ}
    (hW2 : 2 ≤ W) (hW_ec : 2 * W - 1 + E_err ≤ e_const)
    (hLF_sum : targetLFam (shiftFam n m d S 0) =
      (∑ h ∈ Finset.Icc 1 D, layerW (shiftFam n m d S 0) h) + W)
    (hG_lb : D * Δ + e_const + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤ G.edgeSet.ncard)
    (hΔ_eq : Δ = w_tot + X.card)
    (hW1_eq : layerW (shiftFam n m d S 0) 1 = a_top.length + b_top.length - 1)
    (ht_lt_Δ' : b_top.length < Δ)
    {C : Finset ℕ} (hC_sub : C ⊆ Finset.Icc 3 D) (hCne : C.Nonempty)
    (hWh_A : ∀ h ∈ Finset.Icc 2 D \ C,
      layerW (shiftFam n m d S 0) h ≤ countGe a_top h + b_top.length - 1)
    (ht_lt_s : b_top.length + 1 ≤ a_top.length)
    (hcaD_pos : 1 ≤ countGe a_top D)
    (hC_tot : ∑ h ∈ C, layerW (shiftFam n m d S 0) h ≤ C.card * Δ + (S_Us + E_err))
    {K_red : Finset (Finset (Fin N))} (hKred_sub : K_red ⊆ Ks.toFinset) (hKred_ne : K_red.Nonempty)
    (hdisj_Kred : (K_red : Set (Finset (Fin N))).PairwiseDisjoint id)
    (hodd_Kred : ∀ K ∈ K_red, Odd K.card)
    {W_red W_out t_need : ℕ}
    (hWred_eq : W_red = ∑ K ∈ K_red, K.card / 2)
    (hW_split : W_out + W_red = w_tot)
    (htneed_eq : t_need = b_top.length - (W_out + X.card))
    (htneed_pos : 1 ≤ t_need) (htneed_lt_Wred : t_need ≤ W_red - 1)
    (hKred_prop :
      (∀ K ∈ K_red, W_red - K.card / 2 ≤ Δ - b_top.length) ∨
        K_red.card = 1 ∧ ∃ K₀ ∈ Ks.toFinset, K_red = {K₀} ∧ Δ - b_top.length < K₀.card / 2 ∧
          ∀ K ∈ Ks.toFinset, K.card / 2 ≤ Δ - b_top.length ∨ K₀.card / 2 ≤ K.card / 2)
    (hred_of : ∀ (U : Finset (Fin N)), U.card ≤ t_need - 1 →
      ∃ R, (∀ x y, R.Adj x y → (∃ K ∈ K_red, x ∈ K ∧ y ∈ K) ∨
          (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) U).Adj x y) ∧
        Nonempty ((starForestL a_top).Copy R))
    {U_B : Finset (Fin N)} (hUB_le : U_B.card ≤ t_need - 1)
    (hUB_e : 2 * U_B.card + S_Us + (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) U_B).edgeSet.ncard ≤
      (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard)
    (hH₂_deg : ∀ v, (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) U_B).degree v ≤ 1)
    (hk1_le : (t_need - 1) - U_B.card ≤
      (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) U_B).edgeSet.ncard)
    (hw_tot_eq : w_tot = ∑ K ∈ Ks.toFinset, K.card / 2)
    (hS_Us_split : S_Us = 0 ∨
      ∃ (Us_c : ℕ → Finset (Fin N)) (S_C : ℕ),
        (∀ h ∈ Finset.Icc 2 D, ∀ v,
          (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) (Us_c h)).degree v ≤ h - 1) ∧
        ∑ h ∈ C, layerW (shiftFam n m d S 0) h ≤ C.card * Δ + (S_C + E_err) ∧
        S_C ≤ S_Us ∧
        (∑ h ∈ Finset.Icc 2 D \ C, (Us_c h).card) + 2 * S_C ≤ 2 * U_B.card + 2 * S_Us) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  set F := shiftFam n m d S 0
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  set H₂ := deleteVertsEdges H U_B
  set k₂ := U_B.card
  set k₁ := (t_need - 1) - k₂
  set s := a_top.length
  set t := b_top.length
  have hs_pos : 1 ≤ s := isValidSeq_length_pos ha_v
  have ht_pos : 1 ≤ t := isValidSeq_length_pos hb_v
  have hC_pos : 1 ≤ C.card := Finset.card_pos.mpr hCne
  have hC_sub2 : C ⊆ Finset.Icc 2 D := fun h hh => by
    have := Finset.mem_Icc.mp (hC_sub hh); exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
  have hC_card_le : C.card ≤ D - 2 := by
    have h1 := Finset.card_le_card hC_sub
    rw [Nat.card_Icc] at h1; omega
  have hD_C_ge2 : 2 ≤ D - C.card := by omega
  have ht_need_eq : Δ - (t - 1) = W_red - (t_need - 1) := by
    dsimp only [t] at htneed_eq ht_lt_Δ' ⊢; subst htneed_eq; omega
  obtain ⟨U₁, hU₁_eq, hU₁_e, _⟩ :=
    peel_bdry_first_from_H2 H₂ hH₂_deg (K_red.biUnion id) (k₁ := k₁) hk1_le
  set H_R := deleteVertsEdges H₂ U₁
  have hHR_deg : ∀ v : Fin N, H_R.degree v ≤ 1 := fun v =>
    le_trans (degree_le_of_le (deleteVertsEdges_le H₂ U₁)) (hH₂_deg v)
  have hUc : (U_B ∪ U₁).card ≤ t_need - 1 := by
    have h1 := Finset.card_union_le U_B U₁
    change (U_B ∪ U₁).card ≤ U_B.card + U₁.card at h1
    rw [hU₁_eq] at h1; dsimp only [k₁] at h1; omega
  obtain ⟨R, hRsub, ⟨cA⟩⟩ := hred_of (U_B ∪ U₁) hUc
  have hdel_un : deleteVertsEdges H (U_B ∪ U₁) = H_R := (deleteVertsEdges_union H U_B U₁).symm
  have hRsub' : ∀ x y, R.Adj x y → (∃ K ∈ K_red, x ∈ K ∧ y ∈ K) ∨ H_R.Adj x y :=
    hdel_un ▸ hRsub
  have hVred_card : (K_red.biUnion id).card = 2 * W_red + K_red.card := by
    rw [Finset.card_biUnion hdisj_Kred]; simp only [id_eq]
    have h1 : ∀ K ∈ K_red, K.card = 2 * (K.card / 2) + 1 := fun K hK => by
      rcases hodd_Kred K hK with ⟨m, hm⟩; omega
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
        ← Finset.mul_sum, ← hWred_eq]
  have hbd1 : 2 * s + excessSum a_top + bdryEdgeCount H_R (K_red.biUnion id) ≤
      2 * W_red + K_red.card + 2 * H_R.edgeSet.ncard := by
    have h := uncond_Vin_vertex_edge_bdry_bound hRsub' ha_v cA
    change 2 * s + excessSum a_top + bdryEdgeCount H_R (K_red.biUnion id) ≤
        (K_red.biUnion id).card + 2 * H_R.edgeSet.ncard at h
    rwa [hVred_card] at h
  have hbd2 : 2 * countGe a_top 2 + excessSum a_top ≤
      2 * W_red + K_red.card + bdryEdgeCount H_R (K_red.biUnion id) := by
    have h := k_red_bdry_deg2_bound hHR_deg hRsub' ha_v cA
    change 2 * countGe a_top 2 + excessSum a_top ≤
        (K_red.biUnion id).card + bdryEdgeCount H_R (K_red.biUnion id) at h
    rwa [hVred_card] at h
  set A_set := Finset.Icc 2 D \ C
  set E_A := ∑ h ∈ A_set, countGe a_top h
  have hcard_A : A_set.card = D - C.card - 1 := by
    have h1 := Finset.card_sdiff_add_card_eq_card hC_sub2
    rw [Nat.card_Icc] at h1
    dsimp only [A_set] at h1 ⊢
    omega
  have hsum_exact : ∑ h ∈ Finset.Icc 1 D, layerW F h ≤
      s + E_A + (D - C.card) * (t - 1) + C.card * Δ + (S_Us + E_err) := by
    have hIcc_split : Finset.Icc 1 D = insert 1 (Finset.Icc 2 D) := by ext x; simp; omega
    have h1_not : 1 ∉ Finset.Icc 2 D := by simp
    have hsplit_2D : ∑ h ∈ Finset.Icc 2 D, layerW F h =
        (∑ h ∈ A_set, layerW F h) + ∑ h ∈ C, layerW F h := (Finset.sum_sdiff hC_sub2).symm
    have hsum_A : ∑ h ∈ A_set, layerW F h ≤ E_A + A_set.card * (t - 1) := by
      calc ∑ h ∈ A_set, layerW F h
          ≤ ∑ h ∈ A_set, (countGe a_top h + (t - 1)) := Finset.sum_le_sum fun h hh => by
              have := hWh_A h hh; omega
        _ = E_A + A_set.card * (t - 1) := by rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    have hmul_t : (D - C.card) * (t - 1) = (t - 1) + A_set.card * (t - 1) := by
      have : D - C.card = 1 + A_set.card := by
        rw [hcard_A, add_comm, Nat.sub_add_cancel (le_trans (by decide : 1 ≤ 2) hD_C_ge2)]
      rw [this, Nat.add_mul, one_mul]
    have hst1 : s + t - 1 = s + (t - 1) := Nat.add_sub_assoc ht_pos s
    rw [hIcc_split, Finset.sum_insert h1_not, hW1_eq, hsplit_2D]
    linarith only [hsum_A, hC_tot, hmul_t, hst1]
  have hex_split : E_A + ∑ h ∈ C, countGe a_top h = excessSum a_top := by
    have hsum_all := sum_countGe_eq_excessSum_add_len ha_v ha_le_D
    have hIcc_split : Finset.Icc 1 D = insert 1 (Finset.Icc 2 D) := by ext x; simp; omega
    have h1_not : 1 ∉ Finset.Icc 2 D := by simp
    have hcg1 : countGe a_top 1 = s := ns_countGe_one_eq_length ha_v
    have hsum2D : ∑ h ∈ Finset.Icc 2 D, countGe a_top h = excessSum a_top := by
      rw [hIcc_split, Finset.sum_insert h1_not, hcg1] at hsum_all; linarith only [hsum_all]
    rw [← hsum2D]; exact Finset.sum_sdiff hC_sub2
  have hC_le_caC : C.card ≤ ∑ h ∈ C, countGe a_top h := by
    calc C.card = ∑ _h ∈ C, 1 := by simp
      _ ≤ ∑ h ∈ C, countGe a_top h := Finset.sum_le_sum fun h hh => by
          have hhI := Finset.mem_Icc.mp (hC_sub hh)
          exact le_trans hcaD_pos (ns_countGe_antitone a_top hhI.2)
  have hEA_le_ca2 : E_A ≤ (D - C.card - 1) * countGe a_top 2 := by
    calc E_A ≤ ∑ _h ∈ A_set, countGe a_top 2 := Finset.sum_le_sum fun h hh =>
            ns_countGe_antitone a_top (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hh).1).1
      _ = (D - C.card - 1) * countGe a_top 2 := by rw [Finset.sum_const, smul_eq_mul, hcard_A]
  have heH_use : 2 * k₂ + k₁ + S_Us + H_R.edgeSet.ncard ≤ H.edgeSet.ncard := by
    linarith only [hUB_e, hU₁_e]
  have hCD_eq : C.card + (D - C.card) = D := by
    have : C.card ≤ D := by omega
    exact Nat.add_sub_cancel' this
  have hk_eq : k₁ + k₂ = t_need - 1 := by dsimp only [k₁]; exact Nat.sub_add_cancel hUB_le
  have hk_le_Wred : k₁ + k₂ ≤ W_red := by
    rw [hk_eq]; exact le_trans (Nat.sub_le t_need 1) (le_trans htneed_lt_Wred (Nat.sub_le W_red 1))
  have hD_C_t : (D - C.card) * (t - 1) + (D - C.card) * (W_red - (k₁ + k₂)) = (D - C.card) * Δ := by
    have ht_diff : (t - 1) + (W_red - (k₁ + k₂)) = Δ := by
      have h1 : t - 1 ≤ Δ := le_trans (Nat.sub_le t 1) ht_lt_Δ'.le
      have h2 : Δ - (t - 1) + (t - 1) = Δ := Nat.sub_add_cancel h1
      rw [hk_eq, ← ht_need_eq, add_comm, h2]
    rw [← Nat.mul_add, ht_diff]
  have hKred_2_le_Wred : 2 * K_red.card ≤ W_red := by
    have h1 : ∑ _K ∈ K_red, 2 ≤ ∑ K ∈ K_red, K.card / 2 := Finset.sum_le_sum fun K hK => by
      have := oddDegDComp_two_mul_w_ge_D (hcomp K (List.mem_toFinset.mp (hKred_sub hK))); omega
    rw [Finset.sum_const, smul_eq_mul, mul_comm] at h1; linarith only [h1, hWred_eq]
  set r := D - C.card
  have hr2 : 2 ≤ r := hD_C_ge2
  have hD_C_Δ : r * Δ + C.card * Δ = D * Δ := by
    have : r + C.card = D := by linarith only [hCD_eq]
    calc r * Δ + C.card * Δ = (r + C.card) * Δ := by ring
      _ = D * Δ := by rw [this]
  have hcomb_r : (r + 1) * (s + E_A) + r * C.card ≤
      2 * r * W_red + r * K_red.card + (r + 1) * H_R.edgeSet.ncard :=
    arith_comb_r (bdry := bdryEdgeCount H_R (K_red.biUnion id)) hr2
      (by linarith only [hbd1, hex_split, hC_le_caC])
      (by linarith only [hbd2, hex_split, hC_le_caC]) hEA_le_ca2
  have hWE_le_ec : W + E_err ≤ e_const := by omega
  have hkr1_le_s2 : K_red.card = 1 → H₂.edgeSet.ncard ≤ s - 2 → targetLFam F ≤ G.edgeSet.ncard := by
    intro hKr1 heH2_lt
    have hs2 : 2 ≤ s := by linarith only [ht_lt_s, ht_pos]
    have h1 : s + excessSum a_top + k₁ + 1 ≤ 2 * W_red + H_R.edgeSet.ncard := by
      have h0 : H_R.edgeSet.ncard + k₁ = H₂.edgeSet.ncard := hU₁_e
      have hbd1' : 2 * s + excessSum a_top ≤ 2 * W_red + 1 + 2 * H_R.edgeSet.ncard := by
        have : K_red.card = 1 := hKr1
        linarith only [hbd1, this]
      zify [hs2] at heH2_lt h0 hbd1' ⊢
      linarith only [hbd1', h0, heH2_lt]
    have h2 : s + E_A + (W + E_err) ≤ r * (W_red - (k₁ + k₂)) + e_const + 2 * k₂ + k₁ + H_R.edgeSet.ncard := by
      zify [hk_le_Wred, hr2] at h1 ⊢
      have hrm : (0 : ℤ) ≤ (r - 2) * (W_red - (k₁ + k₂)) := by
        have h_r2 : (0 : ℤ) ≤ r - 2 := by omega
        have h_wk : (0 : ℤ) ≤ W_red - (k₁ + k₂) := by omega
        positivity
      have hk0 : (0 : ℤ) ≤ k₂ := by omega
      have hid : (r : ℤ) * (W_red - (k₁ + k₂)) =
          2 * W_red - 2 * (k₁ + k₂) + (r - 2) * (W_red - (k₁ + k₂)) := by ring
      nlinarith only [h1, hWE_le_ec, hex_split, hC_le_caC, hid, hrm, hk0]
    linarith only [hLF_sum, hsum_exact, h2, heH_use, hD_C_t, hD_C_Δ, hG_lb]
  have hkr1_ratio : K_red.card = 1 → (r + 1) * (k₁ + k₂) ≤ r * W_red →
      targetLFam F ≤ G.edgeSet.ncard := by
    intro hKr1 hrat
    have hsplit_r : (r + 1) * (r * (W_red - (k₁ + k₂)) + e_const + 2 * k₂ + k₁ + H_R.edgeSet.ncard) =
        2 * r * W_red + (r - 1) * (r * W_red - (r + 1) * (k₁ + k₂)) + (r + 1) * k₂ +
        (r + 1) * e_const + (r + 1) * H_R.edgeSet.ncard := by
      zify [hk_le_Wred, hrat, show 1 ≤ r by omega]; ring
    have hW_sub : (r + 1) * (W + E_err) ≤ (r + 1) * e_const := Nat.mul_le_mul_left _ hWE_le_ec
    have hC1 : r ≤ r * C.card := Nat.le_mul_of_pos_right r hC_pos
    have hcomb_goal : (r + 1) * (s + E_A + (W + E_err)) ≤
        (r + 1) * (r * (W_red - (k₁ + k₂)) + e_const + 2 * k₂ + k₁ + H_R.edgeSet.ncard) := by
      have h0 : r * K_red.card = r := by rw [hKr1, mul_one]
      have h1 : (r + 1) * (s + E_A + (W + E_err)) = (r + 1) * (s + E_A) + (r + 1) * (W + E_err) := by ring
      have hrem1 := Nat.zero_le ((r - 1) * (r * W_red - (r + 1) * (k₁ + k₂)))
      have hrem2 := Nat.zero_le ((r + 1) * k₂)
      linarith only [h1, hsplit_r, hcomb_r, h0, hW_sub, hC1, hrem1, hrem2]
    have hgoal : s + E_A + (W + E_err) ≤ r * (W_red - (k₁ + k₂)) + e_const + 2 * k₂ + k₁ + H_R.edgeSet.ncard :=
      Nat.le_of_mul_le_mul_left hcomb_goal (by positivity)
    linarith only [hLF_sum, hsum_exact, hgoal, heH_use, hD_C_t, hD_C_Δ, hG_lb]
  have hkr1_big_close : K_red.card = 1 → ¬ H₂.edgeSet.ncard ≤ s - 2 →
      ¬ (r + 1) * (k₁ + k₂) ≤ r * W_red → targetLFam F ≤ G.edgeSet.ncard := by
    intro hKr1 _heH2_nlt _hrat_nle
    have hbd1' : 2 * s + E_A + C.card ≤ 2 * W_red + 1 + 2 * H_R.edgeSet.ncard := by
      have : K_red.card = 1 := hKr1
      linarith only [hbd1, hex_split, hC_le_caC, this]
    rcases hS_Us_split with hS0 | ⟨Us_c, S_C, hUc_deg, hC_tot_SC, _hSC_le, h2SA_SC⟩
    · exact chit_brA_kr1_big_close hD hb_v hArr_ab hnd hdisj hcomp hW2 hW_ec hLF_sum hG_lb
        hW1_eq hC_sub hCne hWh_A hKred_sub hKr1 hWred_eq hW_split hw_tot_eq htneed_eq htneed_pos
        htneed_lt_Wred rfl hk_eq hk_le_Wred hUB_e hH₂_deg hU₁_e hbd1' hsum_exact heH_use hD_C_t
        hD_C_Δ (Or.inl hS0)
    · exact brA_kr1_two_SC_close hD hb_v hArr_ab hnd hdisj hcomp hW2 hW_ec hLF_sum hG_lb
        hW1_eq hC_sub hCne hWh_A hKred_sub hKr1 hWred_eq hW_split hw_tot_eq htneed_eq htneed_pos
        htneed_lt_Wred rfl hk_eq hk_le_Wred hbd1' heH_use hD_C_t hD_C_Δ hUc_deg hC_tot_SC h2SA_SC
  rcases hKred_prop with hmin_er | ⟨hKr1, _⟩
  · by_cases hKr1 : K_red.card = 1
    · by_cases heH2_lt : H₂.edgeSet.ncard ≤ s - 2
      · exact hkr1_le_s2 hKr1 heH2_lt
      · by_cases hrat : (r + 1) * (k₁ + k₂) ≤ r * W_red
        · exact hkr1_ratio hKr1 hrat
        · exact hkr1_big_close hKr1 heH2_lt hrat
    · have hm2 : 2 ≤ K_red.card := by have := hKred_ne.card_pos; omega
      obtain ⟨K_min, hKm_mem, hKm_min⟩ := Finset.exists_min_image K_red (fun K => K.card / 2) hKred_ne
      have hKm_mul : K_red.card * (K_min.card / 2) ≤ W_red := by
        calc K_red.card * (K_min.card / 2) = ∑ _K ∈ K_red, K_min.card / 2 := by
              rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ K ∈ K_red, K.card / 2 := Finset.sum_le_sum fun K hK => hKm_min K hK
          _ = W_red := hWred_eq.symm
      have hKm_er := hmin_er K_min hKm_mem
      have hmul_k : K_red.card * (k₁ + k₂ + 1) ≤ W_red := by
        have hKm_er' : W_red - K_min.card / 2 ≤ Δ - t := hKm_er
        have hKm_le_W : K_min.card / 2 ≤ W_red := by
          have : 1 * (K_min.card / 2) ≤ K_red.card * (K_min.card / 2) := Nat.mul_le_mul_right _ (by omega)
          linarith only [this, hKm_mul]
        have h1 : Δ - (t - 1) = (Δ - t) + 1 := by
          have htm1 : t - 1 ≤ Δ := le_trans (Nat.sub_le t 1) ht_lt_Δ'.le
          zify [htm1, ht_lt_Δ'.le, ht_pos]; omega
        have h2 : W_red - (k₁ + k₂) = (Δ - t) + 1 := by
          rw [hk_eq, ← ht_need_eq, h1]
        have h3 : (Δ - t) + (k₁ + k₂ + 1) = W_red := by
          zify [hk_le_Wred, ht_lt_Δ'.le] at h2 ⊢; omega
        have : k₁ + k₂ + 1 ≤ K_min.card / 2 := by
          zify [hKm_le_W, ht_lt_Δ'.le] at hKm_er' h3; omega
        exact le_trans (Nat.mul_le_mul_left _ this) hKm_mul
      have har := arith_k1_le_case1 hr2 hm2 hKred_2_le_Wred hWE_le_ec hC_pos hmul_k
      have hmul_r : r * (k₁ + k₂) ≤ r * W_red := Nat.mul_le_mul_left r hk_le_Wred
      have hsplit_r : (r + 1) * (r * (W_red - (k₁ + k₂)) + e_const + 2 * k₂ + k₁ + H_R.edgeSet.ncard) =
          (r + 1) * (r * W_red + e_const + 2 * k₂ + k₁) - (r + 1) * r * (k₁ + k₂) +
          (r + 1) * H_R.edgeSet.ncard := by
        zify [hk_le_Wred, show (r + 1) * r * (k₁ + k₂) ≤ (r + 1) * (r * W_red + e_const + 2 * k₂ + k₁) by
          nlinarith only [hmul_r]]
        ring
      have hcomb_goal : (r + 1) * (s + E_A + (W + E_err)) ≤
          (r + 1) * (r * (W_red - (k₁ + k₂)) + e_const + 2 * k₂ + k₁ + H_R.edgeSet.ncard) := by
        have h1 : (r + 1) * (s + E_A + (W + E_err)) = (r + 1) * (s + E_A) + (r + 1) * (W + E_err) := by ring
        linarith only [h1, hsplit_r, hcomb_r, har]
      have hgoal : s + E_A + (W + E_err) ≤ r * (W_red - (k₁ + k₂)) + e_const + 2 * k₂ + k₁ + H_R.edgeSet.ncard :=
        Nat.le_of_mul_le_mul_left hcomb_goal (by positivity)
      linarith only [hLF_sum, hsum_exact, hgoal, heH_use, hD_C_t, hD_C_Δ, hG_lb]
  · by_cases heH2_lt : H₂.edgeSet.ncard ≤ s - 2
    · exact hkr1_le_s2 hKr1 heH2_lt
    · by_cases hrat : (r + 1) * (k₁ + k₂) ≤ r * W_red
      · exact hkr1_ratio hKr1 hrat
      · exact hkr1_big_close hKr1 heH2_lt hrat

private lemma chit_brA_B0_lt_k1
    {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} {d : ℕ} {S : Finset ℕ}
    {a_top b_top : List ℕ}
    (ha_v : IsValidSeq a_top) (hb_v : IsValidSeq b_top)
    (ha_le_D : ∀ i : Fin a_top.length, a_top[i] ≤ D)
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {K_max K₂ : Finset (Fin N)} (hKm : K_max ∈ Ks) (hKmax : ∀ K ∈ Ks, K.card / 2 ≤ K_max.card / 2)
    (hK₂_mem : K₂ ∈ Ks.erase K_max)
    (hWD_le_Kmax : layerW (shiftFam n m d S 0) D ≤
      ((Ks.erase K_max).map (fun K' => (K'.card - 1) / 2)).sum + K₂.card / 2 - 1)
    (ht_le_WD : b_top.length ≤ layerW (shiftFam n m d S 0) D)
    {X : Finset (Fin N)}
    {W e_const w_tot Δ : ℕ}
    (h2W_ec : 2 * W ≤ e_const)
    (hLF_sum : targetLFam (shiftFam n m d S 0) =
      (∑ h ∈ Finset.Icc 1 D, layerW (shiftFam n m d S 0) h) + W)
    (hG_lb : D * Δ + e_const + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤ G.edgeSet.ncard)
    (hec_ge_len : Ks.length ≤ e_const)
    (hw_tot_eq : (Ks.map (fun K => (K.card - 1) / 2)).sum = w_tot)
    (hΔ_eq : Δ = w_tot + X.card)
    (hW1_eq : layerW (shiftFam n m d S 0) 1 = a_top.length + b_top.length - 1)
    (ht_lt_Δ' : b_top.length < Δ)
    {C : Finset ℕ} (hC_sub : C ⊆ Finset.Icc 3 D) (hCne : C.Nonempty)
    (hWh_A : ∀ h ∈ Finset.Icc 2 D \ C,
      layerW (shiftFam n m d S 0) h ≤ countGe a_top h + b_top.length - 1)
    (hC_le_s : ∀ h ∈ C, layerW (shiftFam n m d S 0) h ≤ a_top.length - 1)
    {K_red : Finset (Finset (Fin N))} (hKred_sub : K_red ⊆ Ks.toFinset) (hKred_ne : K_red.Nonempty)
    (hdisj_Kred : (K_red : Set (Finset (Fin N))).PairwiseDisjoint id)
    (hodd_Kred : ∀ K ∈ K_red, Odd K.card)
    {W_red W_out t_need : ℕ}
    (hWred_eq : W_red = ∑ K ∈ K_red, K.card / 2)
    (hW_split : W_out + W_red = w_tot)
    (htneed_eq : t_need = b_top.length - (W_out + X.card))
    (hKred_prop :
      (∀ K ∈ K_red, W_red - K.card / 2 ≤ Δ - b_top.length) ∨
        K_red.card = 1 ∧ ∃ K₀ ∈ Ks.toFinset, K_red = {K₀} ∧ Δ - b_top.length < K₀.card / 2 ∧
          ∀ K ∈ Ks.toFinset, K.card / 2 ≤ Δ - b_top.length ∨ K₀.card / 2 ≤ K.card / 2)
    (hred_of : ∀ (U : Finset (Fin N)), U.card ≤ t_need - 1 →
      ∃ R, (∀ x y, R.Adj x y → (∃ K ∈ K_red, x ∈ K ∧ y ∈ K) ∨
          (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) U).Adj x y) ∧
        Nonempty ((starForestL a_top).Copy R))
    {U_B : Finset (Fin N)}
    (hH₂_deg : ∀ v, (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) U_B).degree v ≤ 1)
    (hk1_gt : (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) U_B).edgeSet.ncard <
      (t_need - 1) - U_B.card) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  set F := shiftFam n m d S 0
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  set H₂ := deleteVertsEdges H U_B
  set k₂ := U_B.card
  set k₁ := (t_need - 1) - k₂
  set s := a_top.length
  set t := b_top.length
  have ht_pos : 1 ≤ t := isValidSeq_length_pos hb_v
  have hC_pos : 1 ≤ C.card := Finset.card_pos.mpr hCne
  have hC_sub2 : C ⊆ Finset.Icc 2 D := fun h hh => by
    have := Finset.mem_Icc.mp (hC_sub hh); exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
  have hC_card_le : C.card ≤ D - 2 := by
    have h1 := Finset.card_le_card hC_sub; rw [Nat.card_Icc] at h1; omega
  obtain ⟨U₁, hU₁_eq, hU₁_e, _⟩ :=
    peel_bdry_first_from_H2 H₂ hH₂_deg ∅ (k₁ := H₂.edgeSet.ncard) le_rfl
  have hHR_bot : deleteVertsEdges H₂ U₁ = ⊥ := by
    rw [SimpleGraph.ext_iff]; funext x y; apply propext
    simp only [SimpleGraph.bot_adj, iff_false]
    intro h
    have hpos : 0 < (deleteVertsEdges H₂ U₁).edgeFinset.card :=
      Finset.card_pos.mpr ⟨s(x, y), (deleteVertsEdges H₂ U₁).mem_edgeFinset.mpr h⟩
    rw [← Set.ncard_coe_finset, (deleteVertsEdges H₂ U₁).coe_edgeFinset] at hpos
    omega
  have hUc : (U_B ∪ U₁).card ≤ t_need - 1 := by
    have h1 := Finset.card_union_le U_B U₁
    have h2 : k₂ + H₂.edgeSet.ncard < t_need - 1 := by dsimp only [k₁] at hk1_gt; omega
    change (U_B ∪ U₁).card ≤ U_B.card + U₁.card at h1
    rw [hU₁_eq] at h1; exact le_trans h1 (le_of_lt h2)
  obtain ⟨R, hRsub, ⟨cA⟩⟩ := hred_of (U_B ∪ U₁) hUc
  have hdel_un : deleteVertsEdges H (U_B ∪ U₁) = ⊥ :=
    (deleteVertsEdges_union H U_B U₁).symm.trans hHR_bot
  have hRsub' : ∀ x y, R.Adj x y → (∃ K ∈ K_red, x ∈ K ∧ y ∈ K) ∨
      (⊥ : SimpleGraph (Fin N)).Adj x y := hdel_un ▸ hRsub
  have hRsub_cov : ∀ x y, R.Adj x y → (∃ K ∈ K_red, x ∈ K ∧ y ∈ K) ∨
      x ∈ (∅ : Finset (Fin N)) ∨ y ∈ (∅ : Finset (Fin N)) ∨
      x ∈ (∅ : Finset (Fin N)) ∨ y ∈ (∅ : Finset (Fin N)) ∨ (⊥ : SimpleGraph (Fin N)).Adj x y :=
    fun x y h => (hRsub' x y h).elim Or.inl (fun h0 => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h0)))))
  have hs_le_Wred : s ≤ W_red := by
    have h1 := blue_starForest_le_starCover (Ks₂ := K_red) (X := ∅) (U₂ := ∅) (H₂ := ⊥) ha_v hRsub_cov cA
    simp only [Finset.card_empty, SimpleGraph.edgeSet_bot, Set.ncard_empty, add_zero] at h1
    rw [← hWred_eq] at h1; exact h1
  have h2s_ex : 2 * s + excessSum a_top ≤ 2 * W_red + K_red.card := by
    have h2 := (uncond_Vin_vertex_edge_bounds hdisj_Kred hodd_Kred hRsub' ha_v cA).2.1
    rw [SimpleGraph.edgeSet_bot, Set.ncard_empty, mul_zero, add_zero, Finset.card_biUnion hdisj_Kred] at h2
    simp only [id_eq] at h2
    have hVcard : ∑ K ∈ K_red, K.card = 2 * W_red + K_red.card := by
      have h1 : ∀ K ∈ K_red, K.card = 2 * (K.card / 2) + 1 := fun K hK => by
        rcases hodd_Kred K hK with ⟨m, hm⟩; omega
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
          ← Finset.mul_sum, ← hWred_eq]
    rw [hVcard] at h2
    omega
  have hsum : ∑ h ∈ Finset.Icc 1 D, layerW F h ≤
      s + excessSum a_top + (D - C.card) * (t - 1) + C.card * (s - 1) := by
    set A_set := Finset.Icc 2 D \ C
    have hIcc_split : Finset.Icc 1 D = insert 1 (Finset.Icc 2 D) := by ext x; simp; omega
    have h1_not : 1 ∉ Finset.Icc 2 D := by simp
    have hsum_all := sum_countGe_eq_excessSum_add_len ha_v ha_le_D
    have hcg1 : countGe a_top 1 = s := ns_countGe_one_eq_length ha_v
    have hsum2D : ∑ h ∈ Finset.Icc 2 D, countGe a_top h = excessSum a_top := by
      rw [hIcc_split, Finset.sum_insert h1_not, hcg1] at hsum_all; omega
    have hcard_A : A_set.card + C.card = D - 1 := by
      have h1 := Finset.card_sdiff_add_card_eq_card hC_sub2
      rw [Nat.card_Icc] at h1; exact h1
    have hsplit_2D : ∑ h ∈ Finset.Icc 2 D, layerW F h =
        (∑ h ∈ A_set, layerW F h) + ∑ h ∈ C, layerW F h := (Finset.sum_sdiff hC_sub2).symm
    have hsum_A : ∑ h ∈ A_set, layerW F h ≤ (∑ h ∈ A_set, countGe a_top h) + A_set.card * (t - 1) := by
      calc ∑ h ∈ A_set, layerW F h
          ≤ ∑ h ∈ A_set, (countGe a_top h + (t - 1)) := Finset.sum_le_sum fun h hh => by
              have := hWh_A h hh; omega
        _ = (∑ h ∈ A_set, countGe a_top h) + A_set.card * (t - 1) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    have hsum_C : ∑ h ∈ C, layerW F h ≤ C.card * (s - 1) := by
      calc ∑ h ∈ C, layerW F h ≤ ∑ _h ∈ C, (s - 1) := Finset.sum_le_sum fun h hh => hC_le_s h hh
        _ = C.card * (s - 1) := by rw [Finset.sum_const, smul_eq_mul]
    have hca_A_le : ∑ h ∈ A_set, countGe a_top h ≤ excessSum a_top := by
      rw [← hsum2D]; exact Finset.sum_le_sum_of_subset Finset.sdiff_subset
    have hmul_t : (D - C.card) * (t - 1) = (t - 1) + A_set.card * (t - 1) := by
      have : D - C.card = 1 + A_set.card := by omega
      rw [this, Nat.add_mul, one_mul]
    rw [hIcc_split, Finset.sum_insert h1_not, hW1_eq, hsplit_2D]
    omega
  have hcomb_s : (s + excessSum a_top) + C.card * (s - 1) + C.card ≤
      (C.card + 1) * W_red + K_red.card := by
    have h1 : s - 1 ≤ W_red - 1 := by omega
    have hWred_pos : 1 ≤ W_red := by omega
    have h2 : (C.card - 1) * (s - 1) ≤ (C.card - 1) * (W_red - 1) := Nat.mul_le_mul_left _ h1
    have h3 : C.card * (s - 1) = (s - 1) + (C.card - 1) * (s - 1) := by
      have : C.card = 1 + (C.card - 1) := by omega
      conv_lhs => rw [this, Nat.add_mul, one_mul]
    have h4 : (C.card + 1) * W_red = 2 * W_red + (C.card - 1) * W_red := by
      have : C.card + 1 = 2 + (C.card - 1) := by omega
      rw [this, Nat.add_mul]
    have h5 : (C.card - 1) * (W_red - 1) + (C.card - 1) = (C.card - 1) * W_red := by
      rw [← Nat.mul_add_one, Nat.sub_add_cancel hWred_pos]
    have h6 : (s - 1) + 1 = s := Nat.sub_add_cancel (isValidSeq_length_pos ha_v)
    have hC1 : (C.card - 1) + 1 = C.card := Nat.sub_add_cancel hC_pos
    linarith only [h2s_ex, h2, h3, h4, h5, h6, hC1]
  have hKred_le_ec : K_red.card ≤ e_const := by
    have h1 : K_red.card ≤ Ks.toFinset.card := Finset.card_le_card hKred_sub
    rw [List.toFinset_card_of_nodup hnd] at h1
    omega
  have hWred_le_Δ : W_red ≤ Δ := by
    have h1 : ∑ K ∈ K_red, K.card / 2 ≤ ∑ K ∈ Ks.toFinset, K.card / 2 :=
      Finset.sum_le_sum_of_subset hKred_sub
    have h2 : (Ks.map (fun K => K.card / 2)).sum = w_tot := by
      rw [← hw_tot_eq]; congr 1
      exact List.map_congr_left fun K hK => by have := oddDegDComp_card_eq (hcomp K hK); omega
    rw [List.sum_toFinset _ hnd, h2] at h1
    omega
  have hKred_2_le_Wred : 2 * K_red.card ≤ W_red := by
    have h1 : ∑ _K ∈ K_red, 2 ≤ ∑ K ∈ K_red, K.card / 2 := Finset.sum_le_sum fun K hK => by
      have := oddDegDComp_two_mul_w_ge_D (hcomp K (List.mem_toFinset.mp (hKred_sub hK))); omega
    rw [Finset.sum_const, smul_eq_mul, mul_comm] at h1; omega
  have hD_C_t : (D - C.card) * (t - 1) + (D - C.card) = (D - C.card) * t := by
    rw [← Nat.mul_add_one, Nat.sub_add_cancel ht_pos]
  have hCD_eq : C.card + (D - C.card) = D := by omega
  have hG_ge : D * Δ + e_const ≤ G.edgeSet.ncard := by omega
  have hcomb_singleton : ∀ K₀ ∈ Ks.toFinset, K_red = {K₀} →
      (C.card + 1) * W_red + (D - C.card) * t ≤ D * Δ := by
    intro K₀ hK₀_Ks hKreq
    have hw₀_le_Km : K₀.card / 2 ≤ K_max.card / 2 := hKmax K₀ (List.mem_toFinset.mp hK₀_Ks)
    have hK₂_le_er : K₂.card / 2 ≤ ((Ks.erase K_max).map (fun K' => (K'.card - 1) / 2)).sum := by
      have h1 : (K₂.card - 1) / 2 ≤ ((Ks.erase K_max).map (fun K' => (K'.card - 1) / 2)).sum :=
        List.le_sum_of_mem (List.mem_map.mpr ⟨K₂, hK₂_mem, rfl⟩)
      have h2 := oddDegDComp_card_eq (hcomp K₂ (List.mem_of_mem_erase hK₂_mem))
      omega
    have hsum_er_tot : ((Ks.erase K_max).map (fun K' => (K'.card - 1) / 2)).sum + K_max.card / 2 = w_tot := by
      have h1 := ((List.perm_cons_erase hKm).map (fun K' => (K'.card - 1) / 2)).sum_eq
      rw [List.map_cons, List.sum_cons] at h1
      have h2 := oddDegDComp_card_eq (hcomp K_max hKm)
      omega
    have hw₀_t : 2 * W_red + t ≤ 2 * Δ := by
      have hw₀_eq : W_red = K₀.card / 2 := by rw [hWred_eq, hKreq, Finset.sum_singleton]
      have h1 : t + 1 ≤ ((Ks.erase K_max).map (fun K' => (K'.card - 1) / 2)).sum + K₂.card / 2 := by
        have := le_trans ht_le_WD hWD_le_Kmax; omega
      have h2 : w_tot ≤ Δ := by rw [hΔ_eq]; exact Nat.le_add_right _ _
      linarith only [hw₀_eq, h1, hw₀_le_Km, hK₂_le_er, hsum_er_tot, h2, ht_pos]
    exact arith_B0_single hC_pos (by omega) hw₀_t (by linarith only [ht_lt_Δ'])
  rcases hKred_prop with hmin_er | ⟨hKr1, K₀, hK₀_Ks, hKreq, _, _⟩
  · by_cases hKr1 : K_red.card = 1
    · obtain ⟨K₀, hKreq⟩ := Finset.card_eq_one.mp hKr1
      have hK₀_Ks : K₀ ∈ Ks.toFinset := hKred_sub (hKreq ▸ Finset.mem_singleton_self K₀)
      have hcomb_arith := hcomb_singleton K₀ hK₀_Ks hKreq
      have hW_ec : W + 1 ≤ e_const + D := by linarith only [h2W_ec, hD]
      have hKr1' : K_red.card = 1 := hKr1
      linarith only [hLF_sum, hsum, hcomb_s, hcomb_arith, hW_ec, hKr1', hD_C_t, hCD_eq, hG_ge]
    · by_cases hKr3 : K_red.card ≤ 2
      · have h2c : K_red.card = 2 := by have := hKred_ne.card_pos; omega
        obtain ⟨a, b, hne, hKreq⟩ := Finset.card_eq_two.mp h2c
        have hWred_2g : W_red ≤ 2 * (Δ - t) := by
          have ha_le := hmin_er a (hKreq ▸ Finset.mem_insert_self a {b})
          have hb_le := hmin_er b (hKreq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
          have hsum2 : W_red = a.card / 2 + b.card / 2 := by
            rw [hWred_eq, hKreq, Finset.sum_insert (Finset.notMem_singleton.mpr hne), Finset.sum_singleton]
          omega
        have hcomb_arith : (C.card + 1) * W_red + (D - C.card) * t ≤ D * Δ :=
          arith_B0_kr2 hC_pos (by omega) hWred_le_Δ hWred_2g (by linarith only [ht_lt_Δ'])
        have hKW_ec : K_red.card + W ≤ e_const + D := by omega
        linarith only [hLF_sum, hsum, hcomb_s, hcomb_arith, hKW_ec, hD_C_t, hCD_eq, hG_ge]
      · push Not at hKr3
        have hsum_er : (K_red.card - 1) * W_red ≤ K_red.card * (Δ - t) := by
          have h1 := Finset.sum_le_sum fun K hK => hmin_er K hK
          rw [Finset.sum_const, smul_eq_mul] at h1
          have h2 : ∑ K ∈ K_red, (W_red - K.card / 2) + W_red = K_red.card * W_red := by
            have hle : ∀ K ∈ K_red, K.card / 2 ≤ W_red := fun K hK => by
              rw [hWred_eq]; exact Finset.single_le_sum (f := fun K : Finset (Fin N) => K.card / 2)
                (fun _ _ => Nat.zero_le _) hK
            have h3 : ∑ K ∈ K_red, (W_red - K.card / 2) + ∑ K ∈ K_red, K.card / 2 =
                ∑ _K ∈ K_red, W_red := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun K hK => Nat.sub_add_cancel (hle K hK)
            rw [Finset.sum_const, smul_eq_mul, ← hWred_eq] at h3; exact h3
          have h3 : (K_red.card - 1) * W_red + W_red = K_red.card * W_red := by
            rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
          omega
        have h2Wred_3 : 2 * W_red ≤ 3 * (Δ - t) := by
          have h1 : 2 * K_red.card ≤ 3 * (K_red.card - 1) := by omega
          have h4 : (K_red.card - 1) * (2 * W_red) ≤ (K_red.card - 1) * (3 * (Δ - t)) := by
            nlinarith only [hsum_er, h1]
          exact Nat.le_of_mul_le_mul_left h4 (by omega)
        have hcomb_arith : 4 * ((C.card + 1) * W_red + (D - C.card) * t) + W_red ≤ 4 * D * Δ :=
          arith_B0_kr3 (by omega) hWred_le_Δ h2Wred_3 (by linarith only [ht_lt_Δ'])
        have hKW_ec : 4 * (K_red.card + W) ≤ W_red + 4 * e_const := by
          linarith only [hKred_le_ec, hKred_2_le_Wred, h2W_ec]
        linarith only [hLF_sum, hsum, hcomb_s, hcomb_arith, hKW_ec, hD_C_t, hCD_eq, hG_ge]
  · have hcomb_arith := hcomb_singleton K₀ hK₀_Ks hKreq
    have hW_ec : W + 1 ≤ e_const + D := by linarith only [h2W_ec, hD]
    linarith only [hLF_sum, hsum, hcomb_s, hcomb_arith, hW_ec, hKr1, hD_C_t, hCD_eq, hG_ge]

private lemma chit_brA_B0_min_Kred
    {N : ℕ} {Ks : List (Finset (Fin N))}
    {w_tot : ℕ} (hsum_Ks : ∑ K ∈ Ks.toFinset, K.card / 2 = w_tot)
    {X : Finset (Fin N)} {t Δ : ℕ} (hΔ_eq : Δ = w_tot + X.card) (hwt_gap_lt : Δ - t < w_tot) :
    ∃ K_red ⊆ Ks.toFinset, K_red.Nonempty ∧
      w_tot - (∑ K ∈ K_red, K.card / 2) + X.card < t ∧
      ((∀ K ∈ K_red, (∑ K' ∈ K_red, K'.card / 2) - K.card / 2 ≤ Δ - t) ∨
        (K_red.card = 1 ∧ ∃ K₀ ∈ Ks.toFinset, K_red = {K₀} ∧ Δ - t < K₀.card / 2 ∧
          ∀ K ∈ Ks.toFinset, K.card / 2 ≤ Δ - t ∨ K₀.card / 2 ≤ K.card / 2)) := by
  let S_small := Ks.toFinset.filter (fun K => K.card / 2 ≤ Δ - t)
  by_cases hbig : Δ - t < ∑ K ∈ S_small, K.card / 2
  · let Cand := S_small.powerset.filter (fun S' => Δ - t < ∑ K ∈ S', K.card / 2)
    have hCand_ne : Cand.Nonempty := ⟨S_small, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, hbig⟩⟩
    obtain ⟨K_red, hKr_mem, hKr_min⟩ := Finset.exists_min_image Cand Finset.card hCand_ne
    have hKr_f := Finset.mem_filter.mp hKr_mem
    have hKr_subS : K_red ⊆ S_small := Finset.mem_powerset.mp hKr_f.1
    have hKr_sub : K_red ⊆ Ks.toFinset := Finset.Subset.trans hKr_subS (Finset.filter_subset ..)
    have hKr_gt : Δ - t < ∑ K ∈ K_red, K.card / 2 := hKr_f.2
    have hKr_ne : K_red.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hemp => by
      subst hemp; simp at hKr_gt
    have hmin_er : ∀ K ∈ K_red, (∑ K' ∈ K_red, K'.card / 2) - K.card / 2 ≤ Δ - t := fun K hK => by
      have her_not : K_red.erase K ∉ Cand := fun hm => by
        have hc := hKr_min (K_red.erase K) hm
        have hlt_c := Finset.card_erase_lt_of_mem hK; omega
      have her_le : ∑ K' ∈ K_red.erase K, K'.card / 2 ≤ Δ - t := by
        by_contra hgt; push Not at hgt
        exact her_not (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
          (Finset.Subset.trans (Finset.erase_subset ..) hKr_subS), hgt⟩)
      have hadd := Finset.add_sum_erase K_red (fun K' => K'.card / 2) hK
      omega
    exact ⟨K_red, hKr_sub, hKr_ne, by omega, Or.inl hmin_er⟩
  · push Not at hbig
    set S_big := Ks.toFinset \ S_small
    have hSbig_ne : S_big.Nonempty := Finset.sdiff_nonempty.mpr fun hsub => by
      have h1 := Finset.sum_le_sum_of_subset (f := fun K : Finset (Fin N) => K.card / 2) hsub
      omega
    obtain ⟨K₀, hK₀_mem, hK₀_min⟩ := Finset.exists_min_image S_big (fun K => K.card / 2) hSbig_ne
    have hK₀_Ks : K₀ ∈ Ks.toFinset := (Finset.mem_sdiff.mp hK₀_mem).1
    have hK₀_not : K₀ ∉ S_small := (Finset.mem_sdiff.mp hK₀_mem).2
    have hK₀_gt : Δ - t < K₀.card / 2 := by
      by_contra hle; push Not at hle
      exact hK₀_not (Finset.mem_filter.mpr ⟨hK₀_Ks, hle⟩)
    have hw_sum : K₀.card / 2 ≤ w_tot := by
      rw [← hsum_Ks]
      exact Finset.single_le_sum (f := fun K : Finset (Fin N) => K.card / 2) (fun _ _ => Nat.zero_le _) hK₀_Ks
    refine ⟨{K₀}, Finset.singleton_subset_iff.mpr hK₀_Ks, Finset.singleton_nonempty K₀,
      by rw [Finset.sum_singleton]; omega, Or.inr ⟨rfl, K₀, hK₀_Ks, rfl, hK₀_gt, fun K hK => ?_⟩⟩
    by_cases hSm : K ∈ S_small
    · exact Or.inl (Finset.mem_filter.mp hSm).2
    · exact Or.inr (hK₀_min K (Finset.mem_sdiff.mpr ⟨hK, hSm⟩))

private lemma chit_brA_Cbig_empty_B0
    {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    {a_top b_top : List ℕ} (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (ha_v : IsValidSeq a_top) (hb_v : IsValidSeq b_top)
    (hArr_ab : Arrows G (starForestL a_top) (starForestL b_top))
    (ha_le_D : ∀ i : Fin a_top.length, a_top[i] ≤ D)
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X : Finset (Fin N)}
    (hhe_del : G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard)
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    {K_max K₂ : Finset (Fin N)} (hKm : K_max ∈ Ks) (hKmax : ∀ K ∈ Ks, K.card / 2 ≤ K_max.card / 2)
    (hK₂_mem : K₂ ∈ Ks.erase K_max)
    (hWD_le_Kmax : layerW (shiftFam n m d S 0) D ≤
      ((Ks.erase K_max).map (fun K' => (K'.card - 1) / 2)).sum + K₂.card / 2 - 1)
    (ht_le_WD : b_top.length ≤ layerW (shiftFam n m d S 0) D)
    (hWD_bd : layerW (shiftFam n m d S 0) D + X.card + 1 ≤
      (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card)
    {K_star : Finset (Fin N)} (hK_mem : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁_sub : Ks₁ ⊆ Ks.toFinset.erase K_star)
    (hW2r_lt : (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card < b_top.length)
    {W : ℕ} (hW2 : 2 ≤ W) (h2W_ec : 2 * W ≤ (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    (hLF_sum : targetLFam (shiftFam n m d S 0) =
      (∑ h ∈ Finset.Icc 1 D, layerW (shiftFam n m d S 0) h) + W)
    (hW1_eq : layerW (shiftFam n m d S 0) 1 = a_top.length + b_top.length - 1)
    {C : Finset ℕ} (hC_sub : C ⊆ Finset.Icc 3 D) (hCne : C.Nonempty)
    (hWh_A : ∀ h ∈ Finset.Icc 2 D \ C,
      layerW (shiftFam n m d S 0) h ≤ countGe a_top h + b_top.length - 1)
    (hC_le_Δ : ∀ h ∈ C,
      layerW (shiftFam n m d S 0) h ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card)
    (hC_le_s : ∀ h ∈ C, layerW (shiftFam n m d S 0) h ≤ a_top.length - 1)
    (ht_lt_s : b_top.length + 1 ≤ a_top.length) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  set F := shiftFam n m d S 0
  set w_tot := (Ks.map (fun K => (K.card - 1) / 2)).sum
  set e_const := (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum
  set Δ := w_tot + X.card
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  set s := a_top.length
  set t := b_top.length
  have hw_eq : (Ks.map (fun K => K.card / 2)).sum = w_tot := by
    congr 1; exact List.map_congr_left fun K hK => by have := oddDegDComp_card_eq (hcomp K hK); omega
  have hsum_Ks : ∑ K ∈ Ks.toFinset, K.card / 2 = w_tot := by rw [List.sum_toFinset _ hnd, hw_eq]
  have hG_lb : D * Δ + e_const + H.edgeSet.ncard ≤ G.edgeSet.ncard := by
    have h1 : D * Δ = D * w_tot + D * X.card := Nat.mul_add ..
    dsimp only [Δ, w_tot, e_const, H] at hhe_del he_X h1 ⊢; omega
  have ht_pos : 1 ≤ t := isValidSeq_length_pos hb_v
  have hs_pos : 1 ≤ s := isValidSeq_length_pos ha_v
  have ht_lt_Δ : t + X.card + 1 ≤ Δ := by dsimp only [Δ, w_tot] at hWD_bd ⊢; omega
  have ht_lt_Δ' : t < Δ := by omega
  have hC_sub2 : C ⊆ Finset.Icc 2 D := fun h hh => by
    have := Finset.mem_Icc.mp (hC_sub hh); exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
  have hC_card_le : C.card ≤ D - 2 := by
    have h1 := Finset.card_le_card hC_sub; rw [Nat.card_Icc] at h1; omega
  have hD_C_ge2 : 2 ≤ D - C.card := by omega
  -- `lenFam F = s + t - 1`, so `matchingNum G ≤ s + t - 2`
  have hlen_eq : lenFam F = s + t - 1 := by
    have hF_val := isValidFam_shiftFam hn hm d S 0
    rcases mem_shiftFam_iff.mp hmem with ⟨_, x₀, hx₀S, c0, hc0, ha_eq0, hb_eq0⟩
    have hc0z : c0 = 0 := by omega
    subst hc0z
    rw [dropSeqIter_zero (fun y hy => hn.2.1 y (List.mem_of_mem_drop hy))] at ha_eq0
    rw [Nat.sub_zero, dropSeqIter_zero (fun y hy => hm.2.1 y (List.mem_of_mem_drop hy))] at hb_eq0
    have hge : s + t - 1 ≤ lenFam F :=
      Finset.le_sup (f := fun r : List ℕ × List ℕ => r.1.length + r.2.length - 1) hmem
    have hle : lenFam F ≤ s + t - 1 := Finset.sup_le fun p hp => by
      rcases mem_shiftFam_iff.mp hp with ⟨_, xp, hxpS, cp, hcp, hp1, hp2⟩
      have hcpz : cp = 0 := by omega
      subst hcpz
      rw [dropSeqIter_zero (fun z hz => hn.2.1 z (List.mem_of_mem_drop hz))] at hp1
      rw [Nat.sub_zero, dropSeqIter_zero (fun z hz => hm.2.1 z (List.mem_of_mem_drop hz))] at hp2
      have hxp_le := hS xp hxpS; have hx₀_le := hS x₀ hx₀S
      have h1p : 1 ≤ p.1.length := isValidSeq_length_pos (hF_val p hp).1
      have h2p : 1 ≤ p.2.length := isValidSeq_length_pos (hF_val p hp).2
      rw [hp1, List.length_drop] at h1p ⊢
      rw [hp2, List.length_drop] at h2p ⊢
      dsimp only at ha_eq0 hb_eq0
      have ha_l : s = n.length - x₀ := by dsimp only [s]; rw [ha_eq0, List.length_drop]
      have hb_l : t = m.length - (d - x₀) := by dsimp only [t]; rw [hb_eq0, List.length_drop]
      omega
    exact le_antisymm hle hge
  have hec_ge_len : Ks.length ≤ e_const := by
    have h1 : (Ks.map (fun _ => 1)).sum ≤ (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum :=
      List.sum_le_sum fun K hK => by have := (hcomp K hK).hb_le; omega
    simpa using h1
  -- Extract minimal `K_red` (with `∀ K ∈ K_red, W_red - K.card / 2 ≤ Δ - t` in Case 1!)
  have hpart_st : (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) +
      (K_star.card / 2 + ∑ K ∈ Ks₁, K.card / 2) = w_tot := by
    have h1 := Finset.sum_sdiff hKs₁_sub (f := fun K : Finset (Fin N) => K.card / 2)
    have h2 := Finset.add_sum_erase Ks.toFinset (fun K => K.card / 2) (List.mem_toFinset.mpr hK_mem)
    omega
  have hwt_gap_lt : Δ - t < w_tot := by omega
  obtain ⟨K_red, hKred_sub, hKred_ne, hWout_lt, hKred_prop⟩ :=
    chit_brA_B0_min_Kred hsum_Ks rfl hwt_gap_lt
  set K_out := Ks.toFinset \ K_red
  set W_red := ∑ K ∈ K_red, K.card / 2
  set W_out := ∑ K ∈ K_out, K.card / 2
  have hW_split : W_out + W_red = w_tot := by
    rw [← hsum_Ks]; exact Finset.sum_sdiff hKred_sub
  have hWout_lt' : W_out + X.card < t := by
    have h1 : W_out = w_tot - W_red := by omega
    rw [h1]; exact hWout_lt
  set t_need := t - (W_out + X.card)
  have htneed_pos : 1 ≤ t_need := by omega
  have ht_need_eq : Δ - (t - 1) = W_red - (t_need - 1) := by dsimp only [Δ, t_need]; omega
  have htneed_lt_Wred : t_need ≤ W_red - 1 := by dsimp only [t_need]; omega
  -- Sum of `layerW F h` over `Icc 1 D` with `C` bounded by `min (s - 1) Δ`
  have hsum_1D_gen : ∀ M : ℕ, (∀ h ∈ C, layerW F h ≤ M) →
      ∑ h ∈ Finset.Icc 1 D, layerW F h ≤
        s + excessSum a_top + (D - C.card) * (t - 1) + C.card * M := by
    intro M hCM
    set A_set := Finset.Icc 2 D \ C
    have hIcc_split : Finset.Icc 1 D = insert 1 (Finset.Icc 2 D) := by ext x; simp; omega
    have h1_not : 1 ∉ Finset.Icc 2 D := by simp
    have hsum_all := sum_countGe_eq_excessSum_add_len ha_v ha_le_D
    have hcg1 : countGe a_top 1 = s := ns_countGe_one_eq_length ha_v
    have hsum2D : ∑ h ∈ Finset.Icc 2 D, countGe a_top h = excessSum a_top := by
      rw [hIcc_split, Finset.sum_insert h1_not, hcg1] at hsum_all; omega
    have hcard_A : A_set.card + C.card = D - 1 := by
      have h1 := Finset.card_sdiff_add_card_eq_card hC_sub2
      rw [Nat.card_Icc] at h1; exact h1
    have hsplit_2D : ∑ h ∈ Finset.Icc 2 D, layerW F h =
        (∑ h ∈ A_set, layerW F h) + ∑ h ∈ C, layerW F h := (Finset.sum_sdiff hC_sub2).symm
    have hsum_A : ∑ h ∈ A_set, layerW F h ≤ (∑ h ∈ A_set, countGe a_top h) + A_set.card * (t - 1) := by
      calc ∑ h ∈ A_set, layerW F h
          ≤ ∑ h ∈ A_set, (countGe a_top h + (t - 1)) := Finset.sum_le_sum fun h hh => by
              have := hWh_A h hh; omega
        _ = (∑ h ∈ A_set, countGe a_top h) + A_set.card * (t - 1) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    have hsum_C : ∑ h ∈ C, layerW F h ≤ C.card * M := by
      calc ∑ h ∈ C, layerW F h ≤ ∑ _h ∈ C, M := Finset.sum_le_sum fun h hh => hCM h hh
        _ = C.card * M := by rw [Finset.sum_const, smul_eq_mul]
    have hca_A_le : ∑ h ∈ A_set, countGe a_top h ≤ excessSum a_top := by
      rw [← hsum2D]; exact Finset.sum_le_sum_of_subset Finset.sdiff_subset
    have hmul_t : (D - C.card) * (t - 1) = (t - 1) + A_set.card * (t - 1) := by
      have : D - C.card = 1 + A_set.card := by omega
      rw [this, Nat.add_mul, one_mul]
    rw [hIcc_split, Finset.sum_insert h1_not, hW1_eq, hsplit_2D]
    omega
  -- Helper: for any `U` with `|U| ≤ t_need - 1`, RED = `K_red ∪ (H - U)` embeds `a_top`!
  have hred_of : ∀ (U : Finset (Fin N)), U.card ≤ t_need - 1 →
      ∃ (R : SimpleGraph (Fin N)),
        (∀ x y, R.Adj x y → (∃ K ∈ K_red, x ∈ K ∧ y ∈ K) ∨ (deleteVertsEdges H U).Adj x y) ∧
        Nonempty ((starForestL a_top).Copy R) := by
    intro U hUc
    let H_R := deleteVertsEdges H U
    let R : SimpleGraph (Fin N) :=
      { Adj := fun x y => G.Adj x y ∧ ((∃ K ∈ K_red, x ∈ K ∧ y ∈ K) ∨ H_R.Adj x y)
        symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.elim (fun ⟨K, hKm, hx, hy⟩ => Or.inl ⟨K, hKm, hy, hx⟩)
          (fun hH => Or.inr hH.symm)⟩⟩
        loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
    rcases hArr_ab R (fun _ _ h => h.1) with hred | hblue
    · exact ⟨R, fun _ _ h => h.2, hred⟩
    · obtain ⟨cB⟩ := hblue; exfalso
      have hB_cov : ∀ x y, (G \ R).Adj x y →
          (∃ K ∈ K_out, x ∈ K ∧ y ∈ K) ∨ x ∈ X ∨ y ∈ X ∨ x ∈ U ∨ y ∈ U ∨ (⊥ : SimpleGraph (Fin N)).Adj x y := by
        intro x y ⟨hGxy, hnotR⟩
        by_cases hexK : ∃ K ∈ Ks, x ∈ K ∧ y ∈ K
        · obtain ⟨K, hKm, hxK, hyK⟩ := hexK
          by_cases hKr : K ∈ K_red
          · exact absurd ⟨hGxy, Or.inl ⟨K, hKr, hxK, hyK⟩⟩ hnotR
          · exact Or.inl ⟨K, Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hKm, hKr⟩, hxK, hyK⟩
        · have hGrem : (delIntEdgesList G Ks).Adj x y :=
            (delIntEdgesList_adj_iff_l3 G Ks x y).mpr ⟨hGxy, fun K hKm hxy => hexK ⟨K, hKm, hxy⟩⟩
          by_cases hxX : x ∈ X; · exact Or.inr (Or.inl hxX)
          by_cases hyX : y ∈ X; · exact Or.inr (Or.inr (Or.inl hyX))
          by_cases hxU : x ∈ U; · exact Or.inr (Or.inr (Or.inr (Or.inl hxU)))
          by_cases hyU : y ∈ U; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hyU))))
          exact absurd ⟨hGxy, Or.inr ⟨⟨hGrem, hxX, hyX⟩, hxU, hyU⟩⟩ hnotR
      have hle := blue_starForest_le_starCover (Ks₂ := K_out) (X := X) (U₂ := U) (H₂ := ⊥) hb_v hB_cov cB
      simp only [SimpleGraph.edgeSet_bot, Set.ncard_empty, add_zero] at hle
      dsimp only [t_need, W_out] at hle hUc htneed_pos; omega
  have hdisj_Kred : (K_red : Set (Finset (Fin N))).PairwiseDisjoint id := fun K₁ h1 K₂ h2 hne =>
    hdisj.forall (List.mem_toFinset.mp (hKred_sub h1)) (List.mem_toFinset.mp (hKred_sub h2)) hne
  have hodd_Kred : ∀ K ∈ K_red, Odd K.card := fun K hK =>
    (hcomp K (List.mem_toFinset.mp (hKred_sub hK))).hodd
  -- Peel `U_B` of min-degree `≥ 2` in `H` capped at `t_need - 1`
  obtain ⟨U_B, hUB_le, _, hUB_e, hUB_end⟩ := greedy_peel_deg_ge H (d_min := 2) (by omega) (t_need - 1)
  rcases hUB_end with hUB_eq | hUB_deg1
  · -- **Subcase (`d_B^* ≥ 2`)**: closes immediately for all `B = ∅`!
    obtain ⟨R, hRsub, ⟨cA⟩⟩ := hred_of U_B (by omega)
    have h1 := (uncond_Vin_vertex_edge_bounds hdisj_Kred hodd_Kred hRsub ha_v cA).1
    change s + excessSum a_top ≤ 2 * W_red + (deleteVertsEdges H U_B).edgeSet.ncard at h1
    have hsum := hsum_1D_gen Δ hC_le_Δ
    have heH_use : 2 * (t_need - 1) + (deleteVertsEdges H U_B).edgeSet.ncard ≤ H.edgeSet.ncard := by
      rw [← hUB_eq]; exact hUB_e
    have hdiff : (D - C.card) * (t - 1) + 2 * (W_red - (t_need - 1)) ≤ (D - C.card) * Δ := by
      have hle1 : 2 * (W_red - (t_need - 1)) ≤ (D - C.card) * (W_red - (t_need - 1)) :=
        Nat.mul_le_mul_right _ hD_C_ge2
      have hmul : (D - C.card) * (t - 1) + (D - C.card) * (W_red - (t_need - 1)) = (D - C.card) * Δ := by
        rw [← Nat.mul_add]; congr 1; omega
      omega
    have hD_C : (D - C.card) * Δ + C.card * Δ = D * Δ := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have hW_ec : W ≤ e_const := by linarith only [h2W_ec]
    have ht_le_W : t_need - 1 ≤ W_red := by omega
    have h2_sub : 2 * (t_need - 1) + 2 * (W_red - (t_need - 1)) = 2 * W_red := by omega
    linarith only [hLF_sum, hsum, h1, heH_use, hdiff, hD_C, hW_ec, h2_sub, hG_lb]
  · -- **Subcase (`Δ(H₂) ≤ 1`)**:
    set H₂ := deleteVertsEdges H U_B
    set k₂ := U_B.card
    set k₁ := (t_need - 1) - k₂
    have hH₂_deg : ∀ v, H₂.degree v ≤ 1 := fun v => by have := hUB_deg1 v; omega
    by_cases hk1_gt : H₂.edgeSet.ncard < k₁
    · exact chit_brA_B0_lt_k1 hD ha_v hb_v ha_le_D hnd hcomp hKm hKmax hK₂_mem
        hWD_le_Kmax ht_le_WD h2W_ec hLF_sum hG_lb hec_ge_len rfl rfl hW1_eq ht_lt_Δ'
        hC_sub hCne hWh_A hC_le_s hKred_sub hKred_ne hdisj_Kred hodd_Kred rfl hW_split rfl hKred_prop hred_of hH₂_deg hk1_gt
    · push Not at hk1_gt
      have hcaD_pos : 1 ≤ countGe a_top D :=
        Nat.succ_le_of_lt ((getElem_ge_iff_lt_countGe ha_v.2.2 (isValidSeq_length_pos ha_v) D).mp (by omega))
      have hC_tot : ∑ h ∈ C, layerW F h ≤ C.card * Δ + (0 + 0) := by
        calc ∑ h ∈ C, layerW F h ≤ ∑ _h ∈ C, Δ := Finset.sum_le_sum fun h hh => hC_le_Δ h hh
          _ = C.card * Δ := by rw [Finset.sum_const, smul_eq_mul]
          _ = C.card * Δ + (0 + 0) := by omega
      exact chit_brA_Cbig_empty_B0_ge_k1 hD hn hm hmem haD ha_v hb_v hArr_ab
        ha_le_D hnd hdisj hcomp hW2 (by omega)
        hLF_sum hG_lb rfl hW1_eq ht_lt_Δ' hC_sub hCne hWh_A ht_lt_s hcaD_pos hC_tot
        hKred_sub hKred_ne hdisj_Kred hodd_Kred rfl hW_split rfl htneed_pos htneed_lt_Wred
        hKred_prop hred_of hUB_le (by simpa using hUB_e) hH₂_deg hk1_gt
        (by rw [List.sum_toFinset _ hnd]; exact hw_eq.symm) (Or.inl rfl)


private lemma peel_H2_down_to_3 {N D : ℕ} (H₂ : SimpleGraph (Fin N))
    (hH2_deg : ∀ v : Fin N, H₂.degree v ≤ D - 1) :
    ∃ (V : Finset (Fin N)) (k_deg : Fin N → ℕ) (Drop : Fin N → Finset (Sym2 (Fin N))),
      (∀ u ∈ V, 3 ≤ k_deg u ∧ k_deg u ≤ D - 1) ∧
      (∀ u ∈ V, Drop u ⊆ H₂.edgeFinset) ∧
      (∀ u ∈ V, ∀ e ∈ Drop u, u ∈ e) ∧
      (∀ u ∈ V, (Drop u).card = k_deg u) ∧
      (V : Set (Fin N)).PairwiseDisjoint Drop ∧
      (∀ h ∈ Finset.Icc 3 D, ∀ w : Fin N,
        (deleteVertsEdges H₂ (V.filter (fun u => h ≤ k_deg u))).degree w ≤ h - 1) := by
  suffices hrec : ∀ k : ℕ, ∀ (V : Finset (Fin N)) (k_deg : Fin N → ℕ)
      (Drop : Fin N → Finset (Sym2 (Fin N))),
      (Finset.univ \ V).card ≤ k →
      (∀ u ∈ V, 3 ≤ k_deg u ∧ k_deg u ≤ D - 1) →
      (∀ u ∈ V, Drop u ⊆ (deleteVertsEdges H₂ ∅).edgeFinset) →
      (∀ u ∈ V, ∀ e ∈ Drop u, u ∈ e) →
      (∀ u ∈ V, (Drop u).card = k_deg u) →
      (V : Set (Fin N)).PairwiseDisjoint Drop →
      (∀ h ∈ Finset.Icc 3 D, (∀ u ∈ V, h ≤ k_deg u) ∨
        ∀ w : Fin N, (deleteVertsEdges H₂ (V.filter (fun u => h ≤ k_deg u))).degree w ≤ h - 1) →
      ∃ (V' : Finset (Fin N)) (k_deg' : Fin N → ℕ) (Drop' : Fin N → Finset (Sym2 (Fin N))),
        (∀ u ∈ V', 3 ≤ k_deg' u ∧ k_deg' u ≤ D - 1) ∧
        (∀ u ∈ V', Drop' u ⊆ H₂.edgeFinset) ∧
        (∀ u ∈ V', ∀ e ∈ Drop' u, u ∈ e) ∧
        (∀ u ∈ V', (Drop' u).card = k_deg' u) ∧
        (V' : Set (Fin N)).PairwiseDisjoint Drop' ∧
        (∀ h ∈ Finset.Icc 3 D, ∀ w : Fin N,
          (deleteVertsEdges H₂ (V'.filter (fun u => h ≤ k_deg' u))).degree w ≤ h - 1) by
    exact hrec N ∅ (fun _ => 0) (fun _ => ∅) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (fun h _ => Or.inl (by simp))
  intro k; induction k with
  | zero =>
    intro V k_deg Drop hk hVk hDsub hDinc hDcard hDdisj hpre
    have hV_univ : V = Finset.univ := by
      have h1 : (Finset.univ \ V).card = 0 := by omega
      rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at h1
      exact Finset.Subset.antisymm (Finset.subset_univ _) h1
    refine ⟨V, k_deg, Drop, hVk, fun u hu => ?_, hDinc, hDcard, hDdisj, fun h hh w => ?_⟩
    · have := hDsub u hu; rwa [deleteVertsEdges_empty] at this
    · rcases hpre h hh with hall | hdeg_ok
      · have hflt : V.filter (fun u => h ≤ k_deg u) = Finset.univ := by
          ext u; simp only [Finset.mem_filter, Finset.mem_univ, iff_true]
          exact ⟨hV_univ ▸ Finset.mem_univ u, hall u (hV_univ ▸ Finset.mem_univ u)⟩
        rw [hflt]
        have h0 : (deleteVertsEdges H₂ Finset.univ).degree w = 0 := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro z hz; rw [mem_neighborFinset] at hz; exact hz.2.1 (Finset.mem_univ _)
        omega
      · exact hdeg_ok w
  | succ k ih =>
    intro V k_deg Drop hk hVk hDsub hDinc hDcard hDdisj hpre
    let H_cur := deleteVertsEdges H₂ V
    by_cases hex : ∃ w : Fin N, 3 ≤ H_cur.degree w
    · obtain ⟨u, _, hu_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin N)) (fun w => H_cur.degree w)
        ⟨Classical.choose hex, Finset.mem_univ _⟩
      have hu_ge3 : 3 ≤ H_cur.degree u := le_trans (Classical.choose_spec hex) (hu_max _ (Finset.mem_univ _))
      have hu_notV : u ∉ V := fun huV => by
        have h0 : H_cur.degree u = 0 := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro z hz; rw [mem_neighborFinset] at hz; exact hz.2.1 huV
        omega
      have hdu_le : H_cur.degree u ≤ D - 1 :=
        le_trans (degree_le_of_le (deleteVertsEdges_le H₂ V)) (hH2_deg u)
      let Drop_u : Finset (Sym2 (Fin N)) := H_cur.edgeFinset.filter (fun e => u ∈ e)
      have hDropu_sub : Drop_u ⊆ (deleteVertsEdges H₂ ∅).edgeFinset := fun e he => by
        rw [deleteVertsEdges_empty]
        induction e using Sym2.ind with | _ a b =>
          exact H₂.mem_edgeFinset.mpr ((deleteVertsEdges_le H₂ V) (H_cur.mem_edgeFinset.mp (Finset.mem_filter.mp he).1))
      have hDropu_card : Drop_u.card = H_cur.degree u := by
        have heq : Drop_u = (H_cur.neighborFinset u).image (fun w => s(u, w)) := by
          ext e; simp only [Drop_u, Finset.mem_filter, Finset.mem_image, mem_neighborFinset]
          constructor
          · rintro ⟨he, hue⟩
            induction e using Sym2.ind with | _ x y =>
              have hadj := H_cur.mem_edgeFinset.mp he
              simp only [Sym2.mem_iff] at hue
              rcases hue with rfl | rfl
              · exact ⟨y, hadj, rfl⟩
              · exact ⟨x, hadj.symm, Sym2.eq_swap⟩
          · rintro ⟨w, hadj, rfl⟩
            exact ⟨H_cur.mem_edgeFinset.mpr hadj, Sym2.mem_mk_left ..⟩
        have hinj : Set.InjOn (fun w : Fin N => s(u, w)) (H_cur.neighborFinset u) := fun w₁ hw₁ w₂ hw₂ h => by
          rw [Finset.mem_coe, mem_neighborFinset] at hw₁ hw₂
          rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact h2
          · exact absurd h1 (H_cur.ne_of_adj hw₂)
        rw [heq, Finset.card_image_of_injOn hinj, H_cur.card_neighborFinset_eq_degree]
      let V' := insert u V
      let k_deg' := Function.update k_deg u (H_cur.degree u)
      let Drop' := Function.update Drop u Drop_u
      have hk' : (Finset.univ \ V').card ≤ k := by
        have hs : Finset.univ \ V' = (Finset.univ \ V).erase u := by
          ext x; simp only [V', Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_erase, Finset.mem_insert]
          tauto
        rw [hs, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu_notV⟩)]
        omega
      refine ih V' k_deg' Drop' hk' ?_ ?_ ?_ ?_ ?_ ?_
      · intro w hw; rcases Finset.mem_insert.mp hw with rfl | hwV
        · simp only [k_deg', Function.update_self]; exact ⟨hu_ge3, hdu_le⟩
        · have hne : w ≠ u := fun h => hu_notV (h ▸ hwV)
          simp only [k_deg', Function.update_of_ne hne]; exact hVk w hwV
      · intro w hw; rcases Finset.mem_insert.mp hw with rfl | hwV
        · simp only [Drop', Function.update_self]; exact hDropu_sub
        · have hne : w ≠ u := fun h => hu_notV (h ▸ hwV)
          simp only [Drop', Function.update_of_ne hne]; exact hDsub w hwV
      · intro w hw e he; rcases Finset.mem_insert.mp hw with rfl | hwV
        · simp only [Drop', Function.update_self] at he; exact (Finset.mem_filter.mp he).2
        · have hne : w ≠ u := fun h => hu_notV (h ▸ hwV)
          simp only [Drop', Function.update_of_ne hne] at he; exact hDinc w hwV e he
      · intro w hw; rcases Finset.mem_insert.mp hw with rfl | hwV
        · simp only [Drop', k_deg', Function.update_self]; exact hDropu_card
        · have hne : w ≠ u := fun h => hu_notV (h ▸ hwV)
          simp only [Drop', k_deg', Function.update_of_ne hne]; exact hDcard w hwV
      · intro x hx y hy hxy
        dsimp only [Function.onFun]
        have hdisj_u : ∀ w ∈ V, Disjoint Drop_u (Drop w) := fun w hwV => by
          rw [Finset.disjoint_left]; intro e he1 he2
          have heH : e ∈ H_cur.edgeFinset := (Finset.mem_filter.mp he1).1
          have hw_e : w ∈ e := hDinc w hwV e he2
          induction e using Sym2.ind with | _ a b =>
            have hadj := H_cur.mem_edgeFinset.mp heH
            simp only [Sym2.mem_iff] at hw_e
            rcases hw_e with rfl | rfl
            · exact hadj.2.1 hwV
            · exact hadj.2.2 hwV
        by_cases hxu : x = u
        · subst hxu
          have hyV : y ∈ V := by rcases Finset.mem_insert.mp hy with rfl | hyV; exact absurd rfl hxy; exact hyV
          have hne : y ≠ x := hxy.symm
          simp only [Drop', Function.update_self, Function.update_of_ne hne]
          exact hdisj_u y hyV
        · have hxV : x ∈ V := (Finset.mem_insert.mp hx).resolve_left hxu
          by_cases hyu : y = u
          · subst hyu
            simp only [Drop', Function.update_self, Function.update_of_ne hxu]
            exact (hdisj_u x hxV).symm
          · have hyV : y ∈ V := (Finset.mem_insert.mp hy).resolve_left hyu
            simp only [Drop', Function.update_of_ne hxu, Function.update_of_ne hyu]
            exact hDdisj hxV hyV hxy
      · intro h hh
        rcases hpre h hh with hall | hdeg_ok
        · by_cases hh_du : h ≤ H_cur.degree u
          · left; intro w hw; rcases Finset.mem_insert.mp hw with rfl | hwV
            · simp only [k_deg', Function.update_self]; exact hh_du
            · have hne : w ≠ u := fun h => hu_notV (h ▸ hwV)
              simp only [k_deg', Function.update_of_ne hne]; exact hall w hwV
          · right
            have hflt : V'.filter (fun w => h ≤ k_deg' w) = V := by
              ext w; simp only [V', Finset.mem_filter, Finset.mem_insert]
              constructor
              · rintro ⟨rfl | hwV, hle⟩
                · simp only [k_deg', Function.update_self] at hle; omega
                · exact hwV
              · intro hwV
                have hne : w ≠ u := fun h => hu_notV (h ▸ hwV)
                refine ⟨Or.inr hwV, ?_⟩
                simp only [k_deg', Function.update_of_ne hne]; exact hall w hwV
            rw [hflt]
            intro w
            have hle := hu_max w (Finset.mem_univ _)
            change (deleteVertsEdges H₂ V).degree w ≤ H_cur.degree u at hle
            omega
        · right
          have hsub : V.filter (fun w => h ≤ k_deg w) ⊆ V'.filter (fun w => h ≤ k_deg' w) := by
            intro w hw; have hwf := Finset.mem_filter.mp hw
            have hne : w ≠ u := fun h => hu_notV (h ▸ hwf.1)
            refine Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hwf.1, ?_⟩
            simp only [k_deg', Function.update_of_ne hne]; exact hwf.2
          have hle_G : deleteVertsEdges H₂ (V'.filter (fun w => h ≤ k_deg' w)) ≤
              deleteVertsEdges H₂ (V.filter (fun w => h ≤ k_deg w)) := fun _ _ ⟨h1, h2, h3⟩ =>
            ⟨h1, fun h => h2 (hsub h), fun h => h3 (hsub h)⟩
          intro w
          exact le_trans (degree_le_of_le hle_G) (hdeg_ok w)
    · push Not at hex
      refine ⟨V, k_deg, Drop, hVk, fun u hu => ?_, hDinc, hDcard, hDdisj, fun h hh w => ?_⟩
      · have := hDsub u hu; rwa [deleteVertsEdges_empty] at this
      · rcases hpre h hh with hall | hdeg_ok
        · have hflt : V.filter (fun u => h ≤ k_deg u) = V :=
            Finset.filter_eq_self.mpr (fun u hu => hall u hu)
          rw [hflt]
          have hh3 := (Finset.mem_Icc.mp hh).1
          have := hex w; dsimp only [H_cur] at this; omega
        · exact hdeg_ok w

private lemma red_Kpack_Irem_bound {N : ℕ}
    {R H₂ : SimpleGraph (Fin N)}
    {Ks₁ K_pack : Finset (Finset (Fin N))}
    (hdisj : (K_pack : Set (Finset (Fin N))).PairwiseDisjoint id)
    (hodd : ∀ K ∈ K_pack, Odd K.card)
    (hR_cov : ∀ x y, R.Adj x y →
      (∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K) ∨ (∃ K ∈ K_pack, x ∈ K ∧ y ∈ K) ∨ H₂.Adj x y)
    {a : List ℕ} (c : (starForestL a).Copy R) :
    let RK₁ : SimpleGraph (Fin N) :=
      { Adj := fun x y => R.Adj x y ∧ ∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K
        symm := ⟨fun _ _ ⟨h1, K, hK, hx, hy⟩ => ⟨h1.symm, K, hK, hy, hx⟩⟩
        loopless := ⟨fun x h => R.loopless.irrefl x h.1⟩ }
    let I₁ := Finset.univ.filter (fun i : Fin a.length => ∃ l : Fin a[i], RK₁.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
    let I_rem := Finset.univ \ I₁
    let usedE : Fin a.length → Finset (Sym2 (Fin N)) := fun i =>
      ((Finset.univ : Finset (Fin a[i])).filter (fun l => H₂.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))).image
        (fun l => s(c ⟨i, 0⟩, c ⟨i, l.succ⟩))
    (I_rem : Set (Fin a.length)).PairwiseDisjoint usedE ∧
    I_rem.biUnion usedE ⊆ H₂.edgeFinset ∧
    (∀ i ∈ I_rem, (usedE i).card ≤ a[i]) ∧
    ∑ i ∈ I_rem, a[i] ≤ 2 * (∑ K ∈ K_pack, K.card / 2) + (I_rem.biUnion usedE).card := by
  intro RK₁ I₁ I_rem usedE
  have hused_disj : (I_rem : Set (Fin a.length)).PairwiseDisjoint usedE := by
    intro i _ j _ hij; rw [Function.onFun, Finset.disjoint_left]; intro e he1 he2
    rcases Finset.mem_image.mp he1 with ⟨l1, _, rfl⟩
    rcases Finset.mem_image.mp he2 with ⟨l2, _, hEq⟩
    rcases Sym2.eq_iff.mp hEq with ⟨h0, _⟩ | ⟨h0, _⟩ <;>
      exact hij (congrArg Sigma.fst (c.injective h0.symm))
  have hused_sub : I_rem.biUnion usedE ⊆ H₂.edgeFinset := by
    intro e he; rcases Finset.mem_biUnion.mp he with ⟨i, _, hei⟩
    rcases Finset.mem_image.mp hei with ⟨l, hl, rfl⟩
    exact H₂.mem_edgeFinset.mpr (Finset.mem_filter.mp hl).2
  have hused_card : ∀ i ∈ I_rem, (usedE i).card =
      ((Finset.univ : Finset (Fin a[i])).filter (fun l => H₂.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))).card := by
    intro i _; refine Finset.card_image_of_injOn fun l1 _ l2 _ hEq => ?_
    rcases Sym2.eq_iff.mp hEq with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h2)).2)
    · exfalso; exact Fin.succ_ne_zero _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h1)).2).symm
  have hused_le_a : ∀ i ∈ I_rem, (usedE i).card ≤ a[i] := fun i hi => by
    rw [hused_card i hi]
    exact le_trans (Finset.card_filter_le ..) (by rw [Finset.card_univ, Fintype.card_fin])
  set I_inK := I_rem.filter (fun i => ∃ K ∈ K_pack, c ⟨i, 0⟩ ∈ K)
  set I_O := I_rem \ I_inK
  have hIO_all : ∀ i ∈ I_O, (usedE i).card = a[i] := fun i hi => by
    have hi_rem := (Finset.mem_sdiff.mp hi).1
    have hnotK : ∀ K ∈ K_pack, c ⟨i, 0⟩ ∉ K := fun K hK hc =>
      (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨hi_rem, K, hK, hc⟩)
    rw [hused_card i hi_rem]
    have hall : (Finset.univ : Finset (Fin a[i])).filter (fun l => H₂.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩)) = Finset.univ := by
      ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have hadj := c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)
      rcases hR_cov _ _ hadj with ⟨K, hK, h0K, hlK⟩ | ⟨K, hK, h0K, _⟩ | hH
      · exfalso
        exact (Finset.mem_sdiff.mp hi_rem).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hadj, K, hK, h0K, hlK⟩)
      · exact absurd h0K (hnotK K hK)
      · exact hH
    rw [hall, Finset.card_univ, Fintype.card_fin]
  have hIinK_part : ∑ i ∈ I_inK, (a[i] - (usedE i).card) ≤ 2 * (∑ K ∈ K_pack, K.card / 2) := by
    let I_K : Finset (Fin N) → Finset (Fin a.length) := fun K => I_inK.filter (fun i => c ⟨i, 0⟩ ∈ K)
    have hIinK_eq : I_inK = K_pack.biUnion I_K := by
      ext i; simp only [I_inK, I_K, Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨hi, K, hK, hc⟩; exact ⟨K, hK, ⟨hi, K, hK, hc⟩, hc⟩
      · rintro ⟨K, hK, hi, _⟩; exact hi
    have hIinK_disj : (K_pack : Set (Finset (Fin N))).PairwiseDisjoint I_K := fun K₁ hK₁ K₂ hK₂ hne => by
      dsimp only [Function.onFun, I_K]; rw [Finset.disjoint_left]; intro i hi1 hi2
      exact Finset.disjoint_left.mp (hdisj hK₁ hK₂ hne) (Finset.mem_filter.mp hi1).2 (Finset.mem_filter.mp hi2).2
    have hper_K : ∀ K ∈ K_pack, ∑ i ∈ I_K K, (a[i] - (usedE i).card) ≤ 2 * (K.card / 2) := fun K hK => by
      by_cases hne : (I_K K).Nonempty
      · let InV : Fin a.length → Finset (Fin N) := fun i =>
          insert (c ⟨i, 0⟩) (((Finset.univ : Finset (Fin a[i])).filter (fun l => c ⟨i, l.succ⟩ ∈ K)).image
            (fun l => c ⟨i, l.succ⟩))
        have hInV_sub : ∀ i ∈ I_K K, InV i ⊆ K := fun i hi w hw => by
          rcases Finset.mem_insert.mp hw with rfl | hw'
          · exact (Finset.mem_filter.mp hi).2
          · rcases Finset.mem_image.mp hw' with ⟨l, hl, rfl⟩; exact (Finset.mem_filter.mp hl).2
        have hInV_disj : ((I_K K) : Set (Fin a.length)).PairwiseDisjoint InV := fun i₁ _ i₂ _ hij => by
          dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro w hw₁ hw₂
          have hmem1 : w ∈ (Finset.univ.image (fun j => c ⟨i₁, j⟩)) := by
            rcases Finset.mem_insert.mp hw₁ with rfl | hw₁'
            · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
            · rcases Finset.mem_image.mp hw₁' with ⟨l, _, rfl⟩; exact Finset.mem_image.mpr ⟨l.succ, Finset.mem_univ _, rfl⟩
          have hmem2 : w ∈ (Finset.univ.image (fun j => c ⟨i₂, j⟩)) := by
            rcases Finset.mem_insert.mp hw₂ with rfl | hw₂'
            · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
            · rcases Finset.mem_image.mp hw₂' with ⟨l, _, rfl⟩; exact Finset.mem_image.mpr ⟨l.succ, Finset.mem_univ _, rfl⟩
          rcases Finset.mem_image.mp hmem1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp hmem2 with ⟨_, _, heq⟩
          exact hij (congrArg Sigma.fst (c.injective heq)).symm
        have hper_i : ∀ i ∈ I_K K, a[i] - (usedE i).card + 1 ≤ (InV i).card := fun i hi => by
          have hi_inK := (Finset.mem_filter.mp hi).1
          have hi_rem := (Finset.mem_filter.mp hi_inK).1
          have h0K : c ⟨i, 0⟩ ∈ K := (Finset.mem_filter.mp hi).2
          let Lin := (Finset.univ : Finset (Fin a[i])).filter (fun l => c ⟨i, l.succ⟩ ∈ K)
          let Lout := (Finset.univ : Finset (Fin a[i])).filter (fun l => c ⟨i, l.succ⟩ ∉ K)
          have hLsum : Lin.card + Lout.card = a[i] := by
            have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin a[i])))
              (p := fun l => c ⟨i, l.succ⟩ ∈ K)
            simp only [Finset.card_univ, Fintype.card_fin] at h1; exact h1
          have hLout_le : Lout.card ≤ (usedE i).card := by
            rw [hused_card i hi_rem]
            refine Finset.card_le_card fun l hl => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have hl_notK : c ⟨i, l.succ⟩ ∉ K := (Finset.mem_filter.mp hl).2
            have hadj := c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)
            rcases hR_cov _ _ hadj with ⟨K', hK', h0K', hlK'⟩ | ⟨K', hK', h0K', hlK'⟩ | hH
            · exfalso
              exact (Finset.mem_sdiff.mp hi_rem).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hadj, K', hK', h0K', hlK'⟩)
            · have hEq : K' = K := by
                by_contra hne'; exact Finset.disjoint_left.mp (hdisj hK' hK hne') h0K' h0K
              exact absurd (hEq ▸ hlK') hl_notK
            · exact hH
          have hIn_ge : Lin.card + 1 ≤ (InV i).card := by
            have hnot0 : c ⟨i, 0⟩ ∉ Lin.image (fun l => c ⟨i, l.succ⟩) := fun hm => by
              rcases Finset.mem_image.mp hm with ⟨l, _, heq⟩
              exact Fin.succ_ne_zero _ (eq_of_heq (Sigma.ext_iff.mp (c.injective heq)).2)
            have hinj : Set.InjOn (fun l : Fin a[i] => c ⟨i, l.succ⟩) Lin := fun l₁ _ l₂ _ heq =>
              Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective heq)).2)
            rw [show InV i = insert (c ⟨i, 0⟩) (Lin.image (fun l => c ⟨i, l.succ⟩)) from rfl,
                Finset.card_insert_of_notMem hnot0, Finset.card_image_of_injOn hinj]
          omega
        have hsum_inV : ∑ i ∈ I_K K, (a[i] - (usedE i).card + 1) ≤ K.card := by
          calc ∑ i ∈ I_K K, (a[i] - (usedE i).card + 1)
              ≤ ∑ i ∈ I_K K, (InV i).card := Finset.sum_le_sum hper_i
            _ = ((I_K K).biUnion InV).card := (Finset.card_biUnion hInV_disj).symm
            _ ≤ K.card := Finset.card_le_card (Finset.biUnion_subset.mpr hInV_sub)
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hsum_inV
        have hne_c : 1 ≤ (I_K K).card := Finset.card_pos.mpr hne
        rcases hodd K hK with ⟨wK, hwK⟩; omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
    rw [hIinK_eq, Finset.sum_biUnion hIinK_disj, Finset.mul_sum]
    exact Finset.sum_le_sum hper_K
  have hsum_Irem : ∑ i ∈ I_rem, a[i] ≤ 2 * (∑ K ∈ K_pack, K.card / 2) + (I_rem.biUnion usedE).card := by
    have hsplit : ∑ i ∈ I_rem, (a[i] - (usedE i).card) + ∑ i ∈ I_rem, (usedE i).card = ∑ i ∈ I_rem, a[i] := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i hi => Nat.sub_add_cancel (hused_le_a i hi)
    have hsub_inK : I_inK ⊆ I_rem := Finset.filter_subset ..
    have hsplit2 := Finset.sum_sdiff hsub_inK (f := fun i => a[i] - (usedE i).card)
    have hIO_0 : ∑ i ∈ I_O, (a[i] - (usedE i).card) = 0 := by
      rw [Finset.sum_eq_zero]; intro i hi; rw [hIO_all i hi, Nat.sub_self]
    rw [Finset.card_biUnion hused_disj]
    change ∑ i ∈ I_O, (a[i] - (usedE i).card) + ∑ i ∈ I_inK, (a[i] - (usedE i).card) =
        ∑ i ∈ I_rem, (a[i] - (usedE i).card) at hsplit2
    rw [hIO_0, zero_add] at hsplit2
    linarith only [hsplit, hsplit2, hIinK_part]
  exact ⟨hused_disj, hused_sub, hused_le_a, hsum_Irem⟩

private lemma red_Kpack_Vunc_sumA {D : ℕ} {a : List ℕ} (ha : IsValidSeq a)
    {W₁ : ℕ} (I_rem : Finset (Fin a.length)) (hIrem : (a.drop W₁).length ≤ I_rem.card)
    (hsort_idx_le : ∀ (j : Fin (a.drop W₁).length),
      ((I_rem.sort (· ≤ ·))[j.val]'(by rw [I_rem.length_sort]; exact lt_of_lt_of_le j.isLt hIrem)).val ≤ W₁ + j.val)
    {A_set C_hit : Finset ℕ}
    (hA_sub : A_set ⊆ Finset.Icc 2 D) (hC_sub : C_hit ⊆ Finset.Icc 3 (D - 1))
    (hAC_disj : Disjoint A_set C_hit) :
    (a.drop W₁).length + ∑ h ∈ A_set, countGe (a.drop W₁) h ≤
      ∑ i ∈ I_rem, (a[i] - (C_hit.filter (fun h => h ≤ a[i])).card) := by
  let a' := a.drop W₁
  let cHitLe : ℕ → ℕ := fun x => (C_hit.filter (fun h => h ≤ x)).card
  let aSetLe : ℕ → ℕ := fun x => (A_set.filter (fun h => h ≤ x)).card
  have h1_AC_le : ∀ x, 1 ≤ x → 1 + aSetLe x + cHitLe x ≤ x := fun x hx => by
    have hdisj_f : Disjoint (A_set.filter (fun h => h ≤ x)) (C_hit.filter (fun h => h ≤ x)) :=
      hAC_disj.mono (Finset.filter_subset ..) (Finset.filter_subset ..)
    have hsub : A_set.filter (fun h => h ≤ x) ∪ C_hit.filter (fun h => h ≤ x) ⊆ Finset.Icc 2 x := fun h hh => by
      rcases Finset.mem_union.mp hh with h1 | h2
      · have hf := Finset.mem_filter.mp h1
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hA_sub hf.1)).1, hf.2⟩
      · have hf := Finset.mem_filter.mp h2
        exact Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp (hC_sub hf.1)).1; omega, hf.2⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj_f, Nat.card_Icc] at hc
    dsimp only [aSetLe, cHitLe]; omega
  have hcHit_diff : ∀ x y, x ≤ y → cHitLe y - cHitLe x ≤ y - x := fun x y hxy => by
    have hsub1 : C_hit.filter (fun h => h ≤ x) ⊆ C_hit.filter (fun h => h ≤ y) := fun h hh =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hh).1, le_trans (Finset.mem_filter.mp hh).2 hxy⟩
    have hsub2 : C_hit.filter (fun h => h ≤ y) \ C_hit.filter (fun h => h ≤ x) ⊆ Finset.Ioc x y := fun h hh => by
      have hf := Finset.mem_sdiff.mp hh
      have hy1 := (Finset.mem_filter.mp hf.1).2
      have hnx : ¬ h ≤ x := fun hx1 => hf.2 (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hf.1).1, hx1⟩)
      exact Finset.mem_Ioc.mpr ⟨by omega, hy1⟩
    have hc1 := Finset.card_sdiff_add_card_eq_card hsub1
    have hc2 := Finset.card_le_card hsub2
    rw [Nat.card_Ioc] at hc2
    dsimp only [cHitLe] at *; omega
  set L := I_rem.sort (· ≤ ·); have hLlen : L.length = I_rem.card := I_rem.length_sort (· ≤ ·)
  have hnd := I_rem.sort_nodup (· ≤ ·)
  have ha'_L : a'.length ≤ L.length := by dsimp only [a']; omega
  let g : Fin a'.length → Fin a.length := fun j => L[j.val]'(lt_of_lt_of_le j.isLt ha'_L)
  have hginj : Function.Injective g := fun j₁ j₂ hEq => by
    have hfin : (⟨j₁.val, lt_of_lt_of_le j₁.isLt ha'_L⟩ : Fin L.length) =
        ⟨j₂.val, lt_of_lt_of_le j₂.isLt ha'_L⟩ :=
      List.nodup_iff_injective_getElem.mp hnd hEq
    exact Fin.ext (congrArg (Fin.val : Fin L.length → ℕ) hfin)
  have hgmem : ∀ j : Fin a'.length, g j ∈ I_rem := fun j => (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
  have hdrop_len : a'.length = a.length - W₁ := List.length_drop
  have hget_le : ∀ j : Fin a'.length, a'[j] ≤ a[g j] := fun j => by
    have hjW : W₁ + j.val < a.length := by have := j.isLt; omega
    have ha'j : a'[j.val]'(j.isLt) = a[W₁ + j.val]'hjW := List.getElem_drop
    change a'[j.val]'(j.isLt) ≤ a[g j]
    rw [ha'j]
    exact isValidSeq_antitone ha (show g j ≤ ⟨W₁ + j.val, hjW⟩ from Fin.mk_le_mk.mpr (hsort_idx_le j))
  have hswap : ∑ h ∈ A_set, countGe a' h = ∑ j : Fin a'.length, aSetLe a'[j] := by
    have h1 : ∀ h ∈ A_set, countGe a' h =
        ∑ j : Fin a'.length, if h ≤ a'[j] then 1 else 0 := fun h _ => by
      rw [countGe_eq_card_fin, Finset.card_filter]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => by simp only [aSetLe, Finset.card_filter]
  have hper_j : ∀ j : Fin a'.length, 1 + aSetLe a'[j] ≤ a[g j] - cHitLe a[g j] := fun j => by
    have hposj : 1 ≤ a'[j] := by
      have hjW : W₁ + j.val < a.length := by have := j.isLt; omega
      have ha'j : a'[j.val]'(j.isLt) = a[W₁ + j.val]'hjW := List.getElem_drop
      change 1 ≤ a'[j.val]'(j.isLt); rw [ha'j]; exact isValidSeq_pos ha ⟨W₁ + j.val, hjW⟩
    have h1 := h1_AC_le a'[j] hposj
    have h2 := hcHit_diff a'[j] a[g j] (hget_le j)
    have h3 := hget_le j
    omega
  calc a'.length + ∑ h ∈ A_set, countGe a' h
      = ∑ j : Fin a'.length, (1 + aSetLe a'[j]) := by
          rw [hswap, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    _ ≤ ∑ j : Fin a'.length, (a[g j] - cHitLe a[g j]) := Finset.sum_le_sum fun j _ => hper_j j
    _ = ∑ i ∈ Finset.univ.image g, (a[i] - cHitLe a[i]) :=
        (Finset.sum_image (f := fun i => a[i] - cHitLe a[i]) (fun x _ y _ h => hginj h)).symm
    _ ≤ ∑ i ∈ I_rem, (a[i] - cHitLe a[i]) := Finset.sum_le_sum_of_subset fun i hi => by
          rcases Finset.mem_image.mp hi with ⟨j, _, rfl⟩; exact hgmem j

private lemma red_Kpack_Vunc_sumV {N D : ℕ}
    {R H₂ : SimpleGraph (Fin N)}
    {a : List ℕ} (c : (starForestL a).Copy R)
    (I_rem : Finset (Fin a.length))
    {V : Finset (Fin N)} {k_deg : Fin N → ℕ} {Drop : Fin N → Finset (Sym2 (Fin N))}
    (hVk : ∀ u ∈ V, 3 ≤ k_deg u ∧ k_deg u ≤ D - 1)
    (hDsub : ∀ u ∈ V, Drop u ⊆ H₂.edgeFinset)
    (hDinc : ∀ u ∈ V, ∀ e ∈ Drop u, u ∈ e)
    (hDcard : ∀ u ∈ V, (Drop u).card = k_deg u)
    (hDdisj : (V : Set (Fin N)).PairwiseDisjoint Drop)
    {C_hit : Finset ℕ} (hC_sub : C_hit ⊆ Finset.Icc 3 (D - 1)) :
    let usedE : Fin a.length → Finset (Sym2 (Fin N)) := fun i =>
      ((Finset.univ : Finset (Fin a[i])).filter (fun l => H₂.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))).image
        (fun l => s(c ⟨i, 0⟩, c ⟨i, l.succ⟩))
    (∀ i ∈ I_rem, (usedE i).card ≤ a[i]) →
    I_rem.biUnion usedE ⊆ H₂.edgeFinset →
    ∑ h ∈ C_hit, (V.filter (fun u => h ≤ k_deg u)).card ≤
      H₂.edgeSet.ncard - (I_rem.biUnion usedE).card + ∑ i ∈ I_rem, (C_hit.filter (fun h => h ≤ a[i])).card := by
  intro usedE hused_le_a hused_sub
  let cHitLe : ℕ → ℕ := fun x => (C_hit.filter (fun h => h ≤ x)).card
  have hcHit_le_sub : ∀ x, 3 ≤ x → cHitLe x ≤ x - 2 := fun x hx => by
    have hsub : C_hit.filter (fun h => h ≤ x) ⊆ Finset.Icc 3 x := fun h hh => by
      have hf := Finset.mem_filter.mp hh
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hC_sub hf.1)).1, hf.2⟩
    have hc := Finset.card_le_card hsub; rw [Nat.card_Icc] at hc; dsimp only [cHitLe]; omega
  have hcHit_mono : ∀ x y, x ≤ y → cHitLe x ≤ cHitLe y := fun x y hxy =>
    Finset.card_le_card fun h hh => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hh).1, le_trans (Finset.mem_filter.mp hh).2 hxy⟩
  have hcHit_diff : ∀ x y, x ≤ y → cHitLe y - cHitLe x ≤ y - x := fun x y hxy => by
    have hsub1 : C_hit.filter (fun h => h ≤ x) ⊆ C_hit.filter (fun h => h ≤ y) := fun h hh =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hh).1, le_trans (Finset.mem_filter.mp hh).2 hxy⟩
    have hsub2 : C_hit.filter (fun h => h ≤ y) \ C_hit.filter (fun h => h ≤ x) ⊆ Finset.Ioc x y := fun h hh => by
      have hf := Finset.mem_sdiff.mp hh
      have hy1 := (Finset.mem_filter.mp hf.1).2
      have hnx : ¬ h ≤ x := fun hx1 => hf.2 (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hf.1).1, hx1⟩)
      exact Finset.mem_Ioc.mpr ⟨by omega, hy1⟩
    have hc1 := Finset.card_sdiff_add_card_eq_card hsub1
    have hc2 := Finset.card_le_card hsub2
    rw [Nat.card_Ioc] at hc2
    dsimp only [cHitLe] at *; omega
  have hcHit_sum : ∑ h ∈ C_hit, (V.filter (fun u => h ≤ k_deg u)).card = ∑ u ∈ V, cHitLe (k_deg u) := by
    have h1 : ∀ h ∈ C_hit, (V.filter (fun u => h ≤ k_deg u)).card =
        ∑ u ∈ V, if h ≤ k_deg u then 1 else 0 := fun h _ => Finset.card_filter ..
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ => by simp only [cHitLe, Finset.card_filter]
  let remE : Fin N → Finset (Sym2 (Fin N)) := fun u => Drop u \ I_rem.biUnion usedE
  have hrem_disj : (V : Set (Fin N)).PairwiseDisjoint remE := fun u₁ hu₁ u₂ hu₂ hne =>
    (hDdisj hu₁ hu₂ hne).mono Finset.sdiff_subset Finset.sdiff_subset
  have hrem_sub : V.biUnion remE ⊆ H₂.edgeFinset \ I_rem.biUnion usedE :=
    Finset.biUnion_subset.mpr fun u hu => Finset.sdiff_subset_sdiff (hDsub u hu) Finset.Subset.rfl
  have hrem_card_sum : ∑ u ∈ V, (remE u).card ≤ H₂.edgeSet.ncard - (I_rem.biUnion usedE).card := by
    have h1 := Finset.card_le_card hrem_sub
    rw [Finset.card_biUnion hrem_disj, Finset.card_sdiff_of_subset hused_sub,
        ← Set.ncard_coe_finset, H₂.coe_edgeFinset] at h1
    exact h1
  let I_cent := I_rem.filter (fun i => c ⟨i, 0⟩ ∈ V)
  have hper_u : ∀ u ∈ V, cHitLe (k_deg u) ≤ (remE u).card +
      (∑ i ∈ I_cent.filter (fun i => c ⟨i, 0⟩ = u), cHitLe a[i]) := fun u hu => by
    by_cases hex : ∃ i ∈ I_rem, c ⟨i, 0⟩ = u
    · obtain ⟨i, hi_rem, hci⟩ := hex
      have huniq : I_cent.filter (fun j => c ⟨j, 0⟩ = u) = {i} := by
        ext j; simp only [I_cent, Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨_, _⟩, hcj⟩; exact congrArg Sigma.fst (c.injective (hcj.trans hci.symm))
        · rintro rfl; exact ⟨⟨hi_rem, hci ▸ hu⟩, hci⟩
      rw [huniq, Finset.sum_singleton]
      have hinter_sub : Drop u ∩ I_rem.biUnion usedE ⊆ usedE i := fun e he => by
        rcases Finset.mem_inter.mp he with ⟨heD, heU⟩
        rcases Finset.mem_biUnion.mp heU with ⟨j, hj_rem, hej⟩
        have hue := hDinc u hu e heD
        rcases Finset.mem_image.mp hej with ⟨l, hl, rfl⟩
        simp only [Sym2.mem_iff] at hue
        rcases hue with h0 | h1
        · have hj_eq : j = i := congrArg Sigma.fst (c.injective (h0.symm.trans hci.symm))
          subst hj_eq; exact hej
        · exfalso; have hsig := c.injective (h1.symm.trans hci.symm)
          have hji : j = i := congrArg Sigma.fst hsig
          subst hji
          exact Fin.succ_ne_zero l (eq_of_heq (Sigma.ext_iff.mp hsig).2)
      have hinter_le : (Drop u ∩ I_rem.biUnion usedE).card ≤ a[i] :=
        le_trans (Finset.card_le_card hinter_sub) (hused_le_a i hi_rem)
      have hdiff_c := Finset.card_sdiff_add_card_inter (Drop u) (I_rem.biUnion usedE)
      have hrem_ge : k_deg u - a[i] ≤ (remE u).card := by
        dsimp only [remE]; have hDu := hDcard u hu
        have h1 : k_deg u - a[i] ≤ k_deg u - (Drop u ∩ I_rem.biUnion usedE).card := Nat.sub_le_sub_left hinter_le _
        have h2 : (Drop u \ I_rem.biUnion usedE).card = k_deg u - (Drop u ∩ I_rem.biUnion usedE).card :=
          Nat.eq_sub_of_add_eq (hDu ▸ hdiff_c)
        exact h2 ▸ h1
      have h1 : cHitLe (k_deg u) ≤ (k_deg u - a[i]) + cHitLe a[i] := by
        by_cases hle : k_deg u ≤ a[i]
        · exact le_trans (hcHit_mono _ _ hle) (Nat.le_add_left _ _)
        · have hsub := hcHit_diff a[i] (k_deg u) (by omega)
          omega
      exact le_trans h1 (Nat.add_le_add_right hrem_ge _)
    · have hinter_le : (Drop u ∩ I_rem.biUnion usedE).card ≤ 1 := by
        rw [Finset.card_le_one]; intro e₁ he₁ e₂ he₂
        rcases Finset.mem_inter.mp he₁ with ⟨he₁D, he₁U⟩
        rcases Finset.mem_inter.mp he₂ with ⟨he₂D, he₂U⟩
        rcases Finset.mem_biUnion.mp he₁U with ⟨j₁, hj₁, he₁j⟩
        rcases Finset.mem_biUnion.mp he₂U with ⟨j₂, hj₂, he₂j⟩
        rcases Finset.mem_image.mp he₁j with ⟨l₁, _, rfl⟩
        rcases Finset.mem_image.mp he₂j with ⟨l₂, _, rfl⟩
        have hu₁ := hDinc u hu _ he₁D; have hu₂ := hDinc u hu _ he₂D
        simp only [Sym2.mem_iff] at hu₁ hu₂
        have hu₁' : u = c ⟨j₁, l₁.succ⟩ := hu₁.elim (fun h => absurd h.symm (fun h' => hex ⟨j₁, hj₁, h'⟩)) id
        have hu₂' : u = c ⟨j₂, l₂.succ⟩ := hu₂.elim (fun h => absurd h.symm (fun h' => hex ⟨j₂, hj₂, h'⟩)) id
        have hsig := c.injective (hu₁'.symm.trans hu₂')
        have hj : j₁ = j₂ := congrArg Sigma.fst hsig
        subst hj
        have hl : l₁ = l₂ := Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp hsig).2)
        subst hl; rfl
      have hdiff_c := Finset.card_sdiff_add_card_inter (Drop u) (I_rem.biUnion usedE)
      have h3k := (hVk u hu).1
      have hc_le := hcHit_le_sub (k_deg u) h3k
      have hDc := hDcard u hu
      have hrem_eq : (remE u).card + (Drop u ∩ I_rem.biUnion usedE).card = k_deg u := by
        dsimp only [remE]; exact hdiff_c.trans hDc
      have hk_2 : k_deg u - 2 + 2 = k_deg u := Nat.sub_add_cancel (le_trans (by decide) h3k)
      have hk_1 : k_deg u - 1 + 1 = k_deg u := Nat.sub_add_cancel (le_trans (by decide) h3k)
      have hc_le' : cHitLe (k_deg u) + 1 ≤ k_deg u - 1 := by linarith only [hc_le, hk_2, hk_1]
      have hrem_ge : k_deg u - 1 ≤ (remE u).card := by linarith only [hrem_eq, hinter_le, hk_1]
      exact le_trans (Nat.le_of_succ_le (le_trans hc_le' hrem_ge)) (Nat.le_add_right _ _)
  have hsum_cent : ∑ u ∈ V, ∑ i ∈ I_cent.filter (fun i => c ⟨i, 0⟩ = u), cHitLe a[i] ≤
      ∑ i ∈ I_rem, cHitLe a[i] := by
    have hfib := Finset.sum_fiberwise_of_maps_to (s := I_cent) (t := V)
      (g := fun i => c ⟨i, 0⟩) (f := fun i => cHitLe a[i]) (fun i hi => (Finset.mem_filter.mp hi).2)
    rw [hfib]
    exact Finset.sum_le_sum_of_subset (Finset.filter_subset ..)
  have h1 := Finset.sum_le_sum hper_u
  rw [Finset.sum_add_distrib] at h1
  dsimp only [cHitLe] at hcHit_sum h1 hsum_cent
  linarith only [hcHit_sum, h1, hrem_card_sum, hsum_cent]

private lemma red_Kpack_H2_Vunc_bound {N D : ℕ}
    {R H₂ : SimpleGraph (Fin N)}
    {Ks₁ K_pack : Finset (Finset (Fin N))}
    (hdisj : (K_pack : Set (Finset (Fin N))).PairwiseDisjoint id)
    (hodd : ∀ K ∈ K_pack, Odd K.card)
    (hR_cov : ∀ x y, R.Adj x y →
      (∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K) ∨ (∃ K ∈ K_pack, x ∈ K ∧ y ∈ K) ∨ H₂.Adj x y)
    {a : List ℕ} (ha : IsValidSeq a) (c : (starForestL a).Copy R)
    {V : Finset (Fin N)} {k_deg : Fin N → ℕ} {Drop : Fin N → Finset (Sym2 (Fin N))}
    (hVk : ∀ u ∈ V, 3 ≤ k_deg u ∧ k_deg u ≤ D - 1)
    (hDsub : ∀ u ∈ V, Drop u ⊆ H₂.edgeFinset)
    (hDinc : ∀ u ∈ V, ∀ e ∈ Drop u, u ∈ e)
    (hDcard : ∀ u ∈ V, (Drop u).card = k_deg u)
    (hDdisj : (V : Set (Fin N)).PairwiseDisjoint Drop)
    {A_set C_hit : Finset ℕ}
    (hA_sub : A_set ⊆ Finset.Icc 2 D) (hC_sub : C_hit ⊆ Finset.Icc 3 (D - 1))
    (hAC_disj : Disjoint A_set C_hit) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let a' := a.drop W₁
    a'.length + (∑ h ∈ A_set, countGe a' h) +
      (∑ h ∈ C_hit, (V.filter (fun u => h ≤ k_deg u)).card) ≤
      2 * (∑ K ∈ K_pack, K.card / 2) + H₂.edgeSet.ncard := by
  intro W₁ a'
  let RK₁ : SimpleGraph (Fin N) :=
    { Adj := fun x y => R.Adj x y ∧ ∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K
      symm := ⟨fun _ _ ⟨h1, K, hK, hx, hy⟩ => ⟨h1.symm, K, hK, hy, hx⟩⟩
      loopless := ⟨fun x h => R.loopless.irrefl x h.1⟩ }
  let I₁ := Finset.univ.filter (fun i : Fin a.length => ∃ l : Fin a[i], RK₁.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
  have hI₁_le : I₁.card ≤ W₁ := by
    dsimp only [I₁, W₁]; convert star_absorb_le_half_sum (R_K := RK₁) c (fun _ _ h => h.2)
  let I_rem := Finset.univ \ I₁
  have ha'_len : a'.length ≤ I_rem.card := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I₁)
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    change I_rem.card + I₁.card = a.length at h1
    rw [List.length_drop]; omega
  have hsort_idx_le : ∀ (j : Fin a'.length),
      ((I_rem.sort (· ≤ ·))[j.val]'(by rw [I_rem.length_sort]; omega)).val ≤ W₁ + j.val := by
    intro j; set L := I_rem.sort (· ≤ ·)
    have hLlen : L.length = I_rem.card := I_rem.length_sort (· ≤ ·)
    have hstrict : L.Pairwise (· < ·) := by
      have hP := I_rem.pairwise_sort (· ≤ ·); have hnd := I_rem.sort_nodup (· ≤ ·)
      rw [List.pairwise_iff_getElem] at hP ⊢
      intro p q hp hq hpq
      have hne : L[p] ≠ L[q] := fun hEq => by
        have hfin : (⟨p, hp⟩ : Fin L.length) = ⟨q, hq⟩ := List.nodup_iff_injective_getElem.mp hnd hEq
        exact Nat.ne_of_lt hpq (congrArg Fin.val hfin)
      exact lt_of_le_of_ne (hP p q hp hq hpq) hne
    have haux : ∀ (M : List (Fin a.length)), M.Pairwise (· < ·) →
        ∀ k (hk : k < M.length), (M[k]'hk).val + (M.length - 1 - k) ≤ a.length - 1 := by
      intro M; induction M with
      | nil => intro _ _ hk; simp at hk
      | cons x xs ih =>
        intro hP k hk; rw [List.pairwise_cons] at hP
        cases k with
        | zero =>
          cases xs with
          | nil => simp only [List.length_singleton, List.getElem_cons_zero]; have := x.isLt; omega
          | cons y ys =>
            have h1 := ih hP.2 0 (by simp); have hxy : x.val < y.val := hP.1 y (List.mem_cons_self ..)
            simp only [List.length_cons, List.getElem_cons_zero] at h1 ⊢; omega
        | succ k' =>
          have hk' : k' < xs.length := by simp at hk; omega
          have h1 := ih hP.2 k' hk'
          simp only [List.length_cons, List.getElem_cons_succ]; omega
    have hbd := haux L hstrict j.val (by omega)
    have ha'_eq : a'.length = a.length - W₁ := List.length_drop
    have hjlt := j.isLt
    dsimp only [L] at hbd hLlen; omega
  have hsum_A_a' := red_Kpack_Vunc_sumA ha I_rem ha'_len hsort_idx_le hA_sub hC_sub hAC_disj
  obtain ⟨_, hused_sub, hused_le_a, hsum_Irem⟩ :=
    red_Kpack_Irem_bound hdisj hodd hR_cov c
  have hsum_V := red_Kpack_Vunc_sumV c I_rem hVk hDsub hDinc hDcard hDdisj hC_sub hused_le_a hused_sub
  let usedE : Fin a.length → Finset (Sym2 (Fin N)) := fun i =>
    ((Finset.univ : Finset (Fin a[i])).filter (fun l => H₂.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))).image
      (fun l => s(c ⟨i, 0⟩, c ⟨i, l.succ⟩))
  have hsplit_a : ∑ i ∈ I_rem, (a[i] - (C_hit.filter (fun h => h ≤ a[i])).card) +
      ∑ i ∈ I_rem, (C_hit.filter (fun h => h ≤ a[i])).card = ∑ i ∈ I_rem, a[i] := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (by
      by_cases h3 : 3 ≤ a[i]
      · have hsub : C_hit.filter (fun h => h ≤ a[i]) ⊆ Finset.Icc 3 a[i] := fun h hh =>
          Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hC_sub (Finset.mem_filter.mp hh).1)).1,
            (Finset.mem_filter.mp hh).2⟩
        have hc := Finset.card_le_card hsub; rw [Nat.card_Icc] at hc; omega
      · have h0 : (C_hit.filter (fun h => h ≤ a[i])).card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro h hh; have := (Finset.mem_Icc.mp (hC_sub (Finset.mem_filter.mp hh).1)).1
          have := (Finset.mem_filter.mp hh).2; omega
        omega)
  have hused_le_H2 : (I_rem.biUnion usedE).card ≤ H₂.edgeSet.ncard := by
    have h1 := Finset.card_le_card hused_sub
    rw [← Set.ncard_coe_finset H₂.edgeFinset, H₂.coe_edgeFinset] at h1
    exact h1
  change (I_rem.biUnion usedE).card ≤ H₂.edgeSet.ncard at hused_le_H2
  change ∑ i ∈ I_rem, a[i] ≤ 2 * ∑ K ∈ K_pack, K.card / 2 + (I_rem.biUnion usedE).card at hsum_Irem
  change ∑ h ∈ C_hit, (V.filter (fun u => h ≤ k_deg u)).card ≤
      H₂.edgeSet.ncard - (I_rem.biUnion usedE).card + ∑ i ∈ I_rem, (C_hit.filter (fun h => h ≤ a[i])).card at hsum_V
  have hsub_e : H₂.edgeSet.ncard - (I_rem.biUnion usedE).card + (I_rem.biUnion usedE).card = H₂.edgeSet.ncard :=
    Nat.sub_add_cancel hused_le_H2
  dsimp only [a'] at *
  linarith only [hsum_A_a', hsum_Irem, hsum_V, hsplit_a, hsub_e]

private lemma chit_brA_Cbig_nonempty
    {N D : ℕ} (hD : 5 ≤ D) {G : SimpleGraph (Fin N)} (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S 0)) (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    {a_top b_top : List ℕ} (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    (ha_v : IsValidSeq a_top) (hb_v : IsValidSeq b_top)
    (hArr_ab : Arrows G (starForestL a_top) (starForestL b_top))
    (ha_le_D : ∀ i : Fin a_top.length, a_top[i] ≤ D)
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint) (hK2 : 2 ≤ Ks.length)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (he_del : G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard)
    {X : Finset (Fin N)}
    (hHdeg : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks) X).degree v ≤ D - 1)
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    {K_max K₂ : Finset (Fin N)} (hKm : K_max ∈ Ks) (hKmax : ∀ K ∈ Ks, K.card / 2 ≤ K_max.card / 2)
    (hK₂_mem : K₂ ∈ Ks.erase K_max)
    (hWD_le_Kmax : layerW (shiftFam n m d S 0) D ≤
      ((Ks.erase K_max).map (fun K' => (K'.card - 1) / 2)).sum + K₂.card / 2 - 1)
    (ht_le_WD : b_top.length ≤ layerW (shiftFam n m d S 0) D)
    (hWD_bd : layerW (shiftFam n m d S 0) D + X.card + 1 ≤
      (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card)
    {K_star : Finset (Fin N)} (hK_mem : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁_sub : Ks₁ ⊆ Ks.toFinset.erase K_star)
    (hca2_le : countGe a_top 2 ≤ (∑ K ∈ Ks₁, K.card / 2) + K_star.card / 2)
    (hs_gt : (∑ K ∈ Ks₁, K.card / 2) + K_star.card / 2 < a_top.length)
    (hW2r_lt : (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card < b_top.length)
    {W : ℕ} (hW2 : 2 ≤ W)
    (hWtop_2e : D * W ≤ 2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    (hLF_sum : targetLFam (shiftFam n m d S 0) =
      (∑ h ∈ Finset.Icc 1 D, layerW (shiftFam n m d S 0) h) + W)
    (hW1_eq : layerW (shiftFam n m d S 0) 1 = a_top.length + b_top.length - 1)
    (hW2_val : layerW (shiftFam n m d S 0) 2 = countGe a_top 2 + b_top.length - 1)
    (h2_trap : ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
      layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
        (finsetAdd S (achievableSet Ks X)) 0) 2 <
      layerW (shiftFam n m d S 0) 2)
    (hcaD_pos : 1 ≤ countGe a_top D)
    (hWtop_ge : countGe a_top D + countGe b_top 2 - 1 ≤ W)
    {B C C_big : Finset ℕ} (hB_sub : B ⊆ Finset.Icc 3 D) (hC_sub : C ⊆ Finset.Icc 3 D)
    (hBC_disj : Disjoint B C)
    (hWh_A : ∀ h ∈ Finset.Icc 2 D \ (B ∪ C),
      layerW (shiftFam n m d S 0) h ≤ countGe a_top h + b_top.length - 1)
    (hWh_B : ∀ h ∈ B, layerW (shiftFam n m d S 0) h ≤ countGe a_top (h - 1) + countGe b_top 2 - 1)
    (hCbig_eq : C_big = C.filter (fun h =>
      (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card < layerW (shiftFam n m d S 0) h))
    (hCbig_ne : C_big.Nonempty)
    (hChit_cond : ∀ h ∈ C,
      max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1) + countGe b_top 2 - 1) <
        layerW (shiftFam n m d S 0) h)
    (hC_le_s : ∀ h ∈ C, layerW (shiftFam n m d S 0) h ≤ a_top.length - 1)
    (ht_lt_s : b_top.length + 1 ≤ a_top.length) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  by_cases hclose_er : (∑ h ∈ (Finset.Icc 1 D).filter
        (fun h => layerW (shiftFam n m d S 0) h <
          (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card),
      (layerW (shiftFam n m d S 0) h -
        (((Ks.erase K_max).map (fun K => (K.card - 1) / 2)).sum + X.card +
          layerW (shiftFam n m
            (d + (((Ks.erase K_max).map (fun K => (K.card - 1) / 2)).sum + X.card))
            (finsetAdd S (achievableSet (Ks.erase K_max) X)) 0) h))) + W ≤
    ((Ks.erase K_max).map (fun K => (D - bdryDef G D K) / 2)).sum
  · exact brA_ks_er_close hD hn hm hS ⟨_, hmem⟩ hG hell hIH hnd hdisj hcomp he_X
      hKm hKmax hK₂_mem hLF_sum hclose_er
  · set F := shiftFam n m d S 0
    set w_tot := (Ks.map (fun K => (K.card - 1) / 2)).sum
    set e_const := (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum
    set Δ := w_tot + X.card
    set H := deleteVertsEdges (delIntEdgesList G Ks) X
    set s := a_top.length
    set t := b_top.length
    have hw_eq : (Ks.map (fun K => K.card / 2)).sum = w_tot := by
      congr 1; exact List.map_congr_left fun K hK => by have := oddDegDComp_card_eq (hcomp K hK); omega
    have hsum_Ks : ∑ K ∈ Ks.toFinset, K.card / 2 = w_tot := by rw [List.sum_toFinset _ hnd, hw_eq]
    have hca2_Δ : countGe a_top 2 ≤ Δ := by
      have herase := Finset.add_sum_erase Ks.toFinset (fun K => K.card / 2) (List.mem_toFinset.mpr hK_mem)
      have hpart := Finset.sum_sdiff hKs₁_sub (f := fun K : Finset (Fin N) => K.card / 2)
      omega
    have hΔ_pos : 1 ≤ Δ := by
      omega
    have hG_lb0 : D * Δ + e_const + H.edgeSet.ncard ≤ G.edgeSet.ncard := by
      have h1 : D * Δ = D * w_tot + D * X.card := Nat.mul_add ..
      dsimp only [Δ, w_tot, e_const, H] at he_del he_X h1 ⊢; omega
    have ht_lt_Δ' : t < Δ := by
      have := le_trans (Nat.add_le_add_right ht_le_WD (X.card + 1)) hWD_bd
      dsimp only [t, Δ, w_tot] at this ⊢; omega
    have hCbig_sub : C_big ⊆ Finset.Icc 3 (D - 1) := fun h hh => by
      have hf := Finset.mem_filter.mp (hCbig_eq ▸ hh)
      have hhI := Finset.mem_Icc.mp (hC_sub hf.1)
      have hneD : h ≠ D := fun heq => by subst heq; dsimp only [F, Δ, w_tot] at hf hWD_bd; omega
      exact Finset.mem_Icc.mpr ⟨hhI.1, by omega⟩
    obtain ⟨h_c0, hh_c0⟩ := hCbig_ne
    have hCne : C.Nonempty := ⟨h_c0, (Finset.mem_filter.mp (hCbig_eq ▸ hh_c0)).1⟩
    have hwt_gap_lt : Δ - t < w_tot := by
      omega
    obtain ⟨K_red, hKred_sub, hKred_ne, hWout_lt, hKred_prop⟩ :=
      chit_brA_B0_min_Kred hsum_Ks rfl hwt_gap_lt
    set K_out := Ks.toFinset \ K_red
    set W_red := ∑ K ∈ K_red, K.card / 2
    set W_out := ∑ K ∈ K_out, K.card / 2
    have hW_split : W_out + W_red = w_tot := by rw [← hsum_Ks]; exact Finset.sum_sdiff hKred_sub
    have hWout_lt' : W_out + X.card < t := by
      have h1 : W_out = w_tot - W_red := by omega
      rw [h1]; exact hWout_lt
    set t_need := t - (W_out + X.card)
    have htneed_pos : 1 ≤ t_need := by omega
    have htneed_lt_Wred : t_need ≤ W_red - 1 := by dsimp only [t_need]; omega
    have hWt_eq : (t - 1) + (W_red - (t_need - 1)) = Δ := by dsimp only [t_need, Δ]; omega
    have hdisj_Kred : (K_red : Set (Finset (Fin N))).PairwiseDisjoint id := fun K₁ h1 K₂ h2 hne =>
      hdisj.forall (List.mem_toFinset.mp (hKred_sub h1)) (List.mem_toFinset.mp (hKred_sub h2)) hne
    have hodd_Kred : ∀ K ∈ K_red, Odd K.card := fun K hK =>
      (hcomp K (List.mem_toFinset.mp (hKred_sub hK))).hodd
    have hKred_card_le : K_red.card ≤ Δ - t := by
      rcases hKred_prop with hmin | ⟨h1, _⟩
      · by_cases hm1 : K_red.card = 1
        · omega
        · have hm2 : 2 ≤ K_red.card := by have := hKred_ne.card_pos; omega
          have hsum : ∑ _K ∈ K_red, W_red ≤ ∑ K ∈ K_red, ((Δ - t) + K.card / 2) :=
            Finset.sum_le_sum fun K hK => by have := hmin K hK; omega
          rw [Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
              ← show W_red = ∑ K ∈ K_red, K.card / 2 from rfl] at hsum
          have hmW : (K_red.card - 1) * W_red ≤ K_red.card * (Δ - t) := by
            have hs : K_red.card * W_red = (K_red.card - 1) * W_red + W_red := by
              conv_lhs => rw [show K_red.card = (K_red.card - 1) + 1 by omega, Nat.add_mul, one_mul]
            linarith only [hsum, hs]
          have hW_le_2g : W_red ≤ 2 * (Δ - t) := by
            have h2m : K_red.card * (Δ - t) ≤ (K_red.card - 1) * (2 * (Δ - t)) := by
              have : K_red.card ≤ (K_red.card - 1) * 2 := by omega
              calc K_red.card * (Δ - t) ≤ ((K_red.card - 1) * 2) * (Δ - t) := Nat.mul_le_mul_right _ this
                _ = (K_red.card - 1) * (2 * (Δ - t)) := by ring
            exact Nat.le_of_mul_le_mul_left (le_trans hmW h2m) (by omega)
          have h3m : 3 * K_red.card ≤ W_red := by
            calc 3 * K_red.card = ∑ _K ∈ K_red, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
              _ ≤ ∑ K ∈ K_red, K.card / 2 := Finset.sum_le_sum fun K hK => by
                  have := oddDegDComp_two_mul_w_ge_D (hcomp K (List.mem_toFinset.mp (hKred_sub hK)))
                  omega
          omega
      · omega
    have hred_of : ∀ (U : Finset (Fin N)), U.card ≤ t_need - 1 →
        ∃ (R : SimpleGraph (Fin N)),
          (∀ x y, R.Adj x y → (∃ K ∈ K_red, x ∈ K ∧ y ∈ K) ∨ (deleteVertsEdges H U).Adj x y) ∧
          Nonempty ((starForestL a_top).Copy R) := by
      intro U hUc
      let H_R := deleteVertsEdges H U
      let R : SimpleGraph (Fin N) :=
        { Adj := fun x y => G.Adj x y ∧ ((∃ K ∈ K_red, x ∈ K ∧ y ∈ K) ∨ H_R.Adj x y)
          symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.elim (fun ⟨K, hKm', hx, hy⟩ => Or.inl ⟨K, hKm', hy, hx⟩)
            (fun hH => Or.inr hH.symm)⟩⟩
          loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
      rcases hArr_ab R (fun _ _ h => h.1) with hred | hblue
      · exact ⟨R, fun _ _ h => h.2, hred⟩
      · obtain ⟨cB⟩ := hblue; exfalso
        have hB_cov : ∀ x y, (G \ R).Adj x y →
            (∃ K ∈ K_out, x ∈ K ∧ y ∈ K) ∨ x ∈ X ∨ y ∈ X ∨ x ∈ U ∨ y ∈ U ∨ (⊥ : SimpleGraph (Fin N)).Adj x y := by
          intro x y ⟨hGxy, hnotR⟩
          by_cases hexK : ∃ K ∈ Ks, x ∈ K ∧ y ∈ K
          · obtain ⟨K, hKm', hxK, hyK⟩ := hexK
            by_cases hKr : K ∈ K_red
            · exact absurd ⟨hGxy, Or.inl ⟨K, hKr, hxK, hyK⟩⟩ hnotR
            · exact Or.inl ⟨K, Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hKm', hKr⟩, hxK, hyK⟩
          · have hGrem : (delIntEdgesList G Ks).Adj x y :=
              (delIntEdgesList_adj_iff_l3 G Ks x y).mpr ⟨hGxy, fun K hKm' hxy => hexK ⟨K, hKm', hxy⟩⟩
            by_cases hxX : x ∈ X; · exact Or.inr (Or.inl hxX)
            by_cases hyX : y ∈ X; · exact Or.inr (Or.inr (Or.inl hyX))
            by_cases hxU : x ∈ U; · exact Or.inr (Or.inr (Or.inr (Or.inl hxU)))
            by_cases hyU : y ∈ U; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hyU))))
            exact absurd ⟨hGxy, Or.inr ⟨⟨hGrem, hxX, hyX⟩, hxU, hyU⟩⟩ hnotR
        have hle := blue_starForest_le_starCover (Ks₂ := K_out) (X := X) (U₂ := U) (H₂ := ⊥) hb_v hB_cov cB
        simp only [SimpleGraph.edgeSet_bot, Set.ncard_empty, add_zero] at hle
        dsimp only [t_need, W_out, t] at hle hUc htneed_pos; omega
    obtain ⟨Us_unc, _, _, hUdeg_unc, _, _⟩ :=
      uncapped_peel_bounds (by omega) hn hm hS hG hell hIH hnd hdisj hcomp hHdeg hΔ_pos
    obtain ⟨Us_c, hUc_top_raw, hUc_leM, hUc_mono, hUc_deg_raw, hUc_e⟩ :=
      capped_greedy_peel_downwards H (h_min := 2) (d_hi := D - 1) le_rfl (by omega) hHdeg (t_need - 1)
    have hUc_top : Us_c D = ∅ := by rwa [show D - 1 + 1 = D by omega] at hUc_top_raw
    have hUc_deg : ∀ h ∈ Finset.Icc 2 D,
        (Us_c h).card = t_need - 1 ∨
        ∀ v : Fin N, (deleteVertsEdges H (Us_c h)).degree v ≤ h - 1 := fun h hh =>
      hUc_deg_raw h (by rwa [show D - 1 + 1 = D by omega])
    have hUc_sub2 : ∀ v ∈ Finset.Icc 2 D, Us_c v ⊆ Us_c 2 := fun v hv => by
      have hvI := Finset.mem_Icc.mp hv
      have hle2 : ∀ k, 2 + k ≤ D → Us_c (2 + k) ⊆ Us_c 2 := by
        intro k; induction k with
        | zero => intro _; exact Finset.Subset.rfl
        | succ k ih =>
          intro hk
          exact (hUc_mono (2 + k) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).trans (ih (by omega))
      have := hle2 (v - 2) (by omega)
      rwa [show 2 + (v - 2) = v by omega] at this
    have hUc_leM_all : ∀ v ∈ Finset.Icc 2 D, (Us_c v).card ≤ t_need - 1 := fun v hv =>
      le_trans (Finset.card_le_card (hUc_sub2 v hv)) hUc_leM
    set S_Us := ∑ v ∈ Finset.Icc 3 (D - 1), (Us_c v).card
    have hUB_e' : 2 * (Us_c 2).card + S_Us + (deleteVertsEdges H (Us_c 2)).edgeSet.ncard ≤ H.edgeSet.ncard := by
      have hI : Finset.Icc 2 (D - 1) = insert 2 (Finset.Icc 3 (D - 1)) := by
        ext v; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hI, Finset.sum_insert (by simp)] at hUc_e
      dsimp only [S_Us]; omega
    by_cases hU2_eq : (Us_c 2).card = t_need - 1
    · set H₂ := deleteVertsEdges H (Us_c 2)
      have hH2_deg : ∀ v : Fin N, H₂.degree v ≤ D - 1 := fun v =>
        le_trans (degree_le_of_le (deleteVertsEdges_le H (Us_c 2))) (hHdeg v)
      obtain ⟨V, k_deg, Drop, hVk, hDsub, hDinc, hDcard, hDdisj, hVdeg⟩ :=
        peel_H2_down_to_3 H₂ hH2_deg
      let V_unc : ℕ → Finset (Fin N) := fun v => V.filter (fun u => v ≤ k_deg u)
      have hVunc_anti : ∀ u v, 3 ≤ u → u ≤ v → v ≤ D - 1 → V_unc v ⊆ V_unc u :=
        fun u v _ huv _ x hx => Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hx).1, le_trans huv (Finset.mem_filter.mp hx).2⟩
      have hVunc_deg : ∀ v ∈ Finset.Icc 3 D, ∀ w : Fin N,
          (deleteVertsEdges H ((Us_c 2) ∪ V_unc v)).degree w ≤ v - 1 := fun v hv w => by
        have hgraph_eq2 : deleteVertsEdges H ((Us_c 2) ∪ V_unc v) = deleteVertsEdges H₂ (V_unc v) :=
          (deleteVertsEdges_union H (Us_c 2) (V_unc v)).symm
        exact hgraph_eq2 ▸ hVdeg v hv w
      obtain ⟨R, hRsub, ⟨cA⟩⟩ := hred_of (Us_c 2) (le_of_eq hU2_eq)
      have hVunc_bd : ∀ C_sat ⊆ Finset.Icc 3 (D - 1),
          a_top.length + (∑ h ∈ Finset.Icc 2 D \ C_sat, countGe a_top h) +
            (∑ h ∈ C_sat, (V_unc h).card) ≤ 2 * W_red + H₂.edgeSet.ncard := fun C_sat hCsat_I => by
        have hbd := red_Kpack_H2_Vunc_bound (R := R) (H₂ := H₂) (Ks₁ := ∅) (K_pack := K_red)
          hdisj_Kred hodd_Kred (fun _ _ h => Or.inr (hRsub _ _ h))
          ha_v cA hVk hDsub hDinc hDcard hDdisj
          (A_set := Finset.Icc 2 D \ C_sat) Finset.sdiff_subset hCsat_I
          (Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h1).2 h2)
        have hW1_zero : ∑ K ∈ (∅ : Finset (Finset (Fin N))), K.card / 2 = 0 := Finset.sum_empty
        change (a_top.drop (∑ K ∈ (∅ : Finset (Finset (Fin N))), K.card / 2)).length +
            ∑ h ∈ Finset.Icc 2 D \ C_sat, countGe (a_top.drop (∑ K ∈ (∅ : Finset (Finset (Fin N))), K.card / 2)) h +
            ∑ h ∈ C_sat, (V_unc h).card ≤ 2 * (∑ K ∈ K_red, K.card / 2) + H₂.edgeSet.ncard at hbd
        rwa [hW1_zero, List.drop_zero] at hbd
      have hUB_e'' : 2 * (t_need - 1) + S_Us + H₂.edgeSet.ncard ≤ H.edgeSet.ncard := by
        rw [← hU2_eq]; exact hUB_e'
      exact brA_driver_eq_cap_close hD hW2 hdeg hn hm hS hG hmem haD hb2 ha_v hb_v
        hnd hdisj hK2 hcomp hHdeg hKm hKmax hK₂_mem hWD_le_Kmax ht_le_WD ht_lt_Δ'
        hK_mem hKs₁_sub hs_gt hW2r_lt hWtop_2e hLF_sum hG_lb0 hW1_eq hW2_val h2_trap
        hca2_Δ hcaD_pos hWtop_ge hB_sub hC_sub hBC_disj hWh_A hWh_B hCbig_eq hCbig_sub
        hChit_cond hclose_er htneed_pos hWt_eq hUdeg_unc hUc_top hUc_mono hUc_leM_all
        hUc_deg hU2_eq hUB_e'' hVunc_anti hVunc_deg hVunc_bd
    · have hU2_lt : (Us_c 2).card < t_need - 1 :=
        lt_of_le_of_ne (hUc_leM_all 2 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)) hU2_eq
      have hk1_le : (t_need - 1) - (Us_c 2).card ≤ (deleteVertsEdges H (Us_c 2)).edgeSet.ncard := by
        by_contra hlt; push Not at hlt
        refine brA_lt_k1_Cbig_false (U_B := Us_c 2) ha_v hb_v hArr_ab hnd hcomp hKred_sub
          hCbig_eq ⟨h_c0, hh_c0⟩ hC_le_s ?_
        change W_out + X.card + (Us_c 2).card + (deleteVertsEdges H (Us_c 2)).edgeSet.ncard < t
        have h1 : (Us_c 2).card + (deleteVertsEdges H (Us_c 2)).edgeSet.ncard < t_need - 1 := by
          linarith only [hlt, Nat.sub_add_cancel (le_of_lt hU2_lt)]
        have h2 : (W_out + X.card) + (t_need - 1) < t := by
          dsimp only [t_need]; omega
        linarith only [h1, h2]
      by_cases hBne : B.Nonempty
      · exact brA_driver_lt_cap_Bne_close hD hW2 hdeg hn hm hS hG hmem haD hb2 ha_v hb_v ha_le_D
          hnd hdisj hK2 hcomp hHdeg hKm hKmax hK₂_mem hWD_le_Kmax ht_le_WD ht_lt_Δ'
          hK_mem hKs₁_sub hs_gt hW2r_lt hWtop_2e hLF_sum hG_lb0 hW1_eq hW2_val h2_trap
          hca2_Δ hcaD_pos hWtop_ge hB_sub hC_sub hBC_disj hBne hWh_A hWh_B hCbig_eq hCbig_sub
          hChit_cond hclose_er hdisj_Kred hodd_Kred rfl (Nat.sub_le _ _) hKred_card_le hWt_eq
          hred_of hUdeg_unc hUc_top hUc_mono hUc_deg hU2_lt hUB_e' hk1_le
      · rw [Finset.not_nonempty_iff_eq_empty] at hBne
        have hWh_A0 : ∀ h ∈ Finset.Icc 2 D \ C, layerW F h ≤ countGe a_top h + t - 1 := fun h hh =>
          hWh_A h (by rw [hBne, Finset.empty_union]; exact hh)
        have hdeg1 : ∀ v, (deleteVertsEdges H (Us_c 2)).degree v ≤ 1 := by
          rcases hUc_deg 2 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) with hEq | hdegv
          · omega
          · exact hdegv
        have hUc_sub : ∀ u v, 2 ≤ u → u ≤ v → v ≤ D → Us_c v ⊆ Us_c u := fun u v hu huv hv => by
          have hstep : ∀ k, u + k ≤ D → Us_c (u + k) ⊆ Us_c u := by
            intro k; induction k with
            | zero => intro _; exact Finset.Subset.rfl
            | succ k ih =>
              intro hk
              exact (hUc_mono (u + k) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).trans (ih (by omega))
          have := hstep (v - u) (by omega)
          rwa [show u + (v - u) = v by omega] at this
        have hUc_deg_all : ∀ h ∈ Finset.Icc 2 D, ∀ v,
            (deleteVertsEdges H (Us_c h)).degree v ≤ h - 1 := fun h hh v => by
          have hhI := Finset.mem_Icc.mp hh
          by_cases hhD : h = D
          · subst h; rw [hUc_top, deleteVertsEdges_empty]; exact hHdeg v
          · have hltM : (Us_c h).card < t_need - 1 :=
              lt_of_le_of_lt (Finset.card_le_card (hUc_sub 2 h le_rfl hhI.1 hhI.2)) hU2_lt
            rcases hUc_deg h hh with hEq | hdegv
            · omega
            · exact hdegv v
        let Us_eff : ℕ → Finset (Fin N) := fun v => if v ≤ 2 then Us_unc 2 else Us_c v
        have hUdeg_eff : ∀ v ∈ Finset.Icc 2 D, ∀ w : Fin N,
            (deleteVertsEdges H (Us_eff v)).degree w ≤ v - 1 := fun v hv w => by
          have hvI := Finset.mem_Icc.mp hv
          by_cases hv2 : v = 2
          · subst v
            have hUv : Us_eff 2 = Us_unc 2 := by dsimp only [Us_eff]; exact if_pos le_rfl
            exact hUv ▸ hUdeg_unc 2 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) w
          · have hUv : Us_eff v = Us_c v := by dsimp only [Us_eff]; exact if_neg (by omega)
            exact hUv ▸ hUc_deg_all v hv w
        have hUanti_eff : ∀ u v, 3 ≤ u → u ≤ v → v ≤ D - 1 → Us_eff v ⊆ Us_eff u :=
          fun u v hu huv hv => by
            dsimp only [Us_eff]; rw [if_neg (by omega), if_neg (by omega)]
            exact hUc_sub u v (by omega) huv (by omega)
        have hsum_eff_eq : ∑ h ∈ C_big, (Us_eff h).card = ∑ h ∈ C_big, (Us_c h).card :=
          Finset.sum_congr rfl fun h hh => by
            have := (Finset.mem_Icc.mp (hCbig_sub hh)).1
            dsimp only [Us_eff]; exact congrArg Finset.card (if_neg (show ¬ h ≤ 2 by omega))
        rcases brA_B0_not_close_er_C_cases hD hW2 hdeg hn hm hS hG hmem haD hb2 hnd hdisj hK2 hcomp
            hUdeg_eff hUanti_eff hKm hKmax hK₂_mem hWD_le_Kmax ht_le_WD hK_mem hKs₁_sub hs_gt hW2r_lt
            hWtop_2e hW1_eq hW2_val h2_trap hca2_Δ hcaD_pos hWtop_ge hC_sub hWh_A0 hCbig_eq hCbig_sub
            hChit_cond hclose_er with
          ⟨E_err, hec, hC_sum⟩ | ⟨v_st, hv_sdiff, E_err, hec, hC_sum⟩ |
          ⟨ht_le_er, hr3, E_err, hdef_ec, hC_sum⟩
        · have hC_sum_c : ∑ h ∈ C, layerW F h ≤ C.card * Δ + ((∑ h ∈ C_big, (Us_c h).card) + E_err) := by
            have hc0 : ∑ h ∈ C, layerW F h ≤ C.card * Δ + (∑ h ∈ C_big, (Us_eff h).card) + E_err := hC_sum
            rw [hsum_eff_eq] at hc0; linarith only [hc0]
          have hSC_le : ∑ h ∈ C_big, (Us_c h).card ≤ S_Us := Finset.sum_le_sum_of_subset hCbig_sub
          have hC_tot : ∑ h ∈ C, layerW F h ≤ C.card * Δ + (S_Us + E_err) := by linarith only [hC_sum_c, hSC_le]
          exact chit_brA_Cbig_empty_B0_ge_k1 (by omega) hn hm hmem haD ha_v hb_v hArr_ab
            ha_le_D hnd hdisj hcomp hW2 hec
            hLF_sum hG_lb0 rfl hW1_eq ht_lt_Δ' hC_sub hCne hWh_A0 ht_lt_s hcaD_pos hC_tot
            hKred_sub hKred_ne hdisj_Kred hodd_Kred rfl hW_split rfl htneed_pos htneed_lt_Wred
            hKred_prop hred_of hUc_leM hUB_e' hdeg1 hk1_le hsum_Ks.symm
            (Or.inr ⟨Us_c, ∑ h ∈ C_big, (Us_c h).card, hUc_deg_all, hC_sum_c, hSC_le, by
              have hdisj_AC : Disjoint (Finset.Icc 2 D \ C) C_big :=
                Finset.disjoint_left.mpr fun h h1 h2 =>
                  (Finset.mem_sdiff.mp h1).2 (Finset.mem_filter.mp (hCbig_eq ▸ h2)).1
              have hsub_2D : (Finset.Icc 2 D \ C) ∪ C_big ⊆ Finset.Icc 2 D :=
                Finset.union_subset Finset.sdiff_subset (fun h hh => by
                  have hhI := Finset.mem_Icc.mp (hCbig_sub hh)
                  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
              have hsum_2D : ∑ h ∈ Finset.Icc 2 D, (Us_c h).card = (Us_c 2).card + S_Us := by
                have hI1 : Finset.Icc 2 D = insert D (Finset.Icc 2 (D - 1)) := by
                  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                have hI2 : Finset.Icc 2 (D - 1) = insert 2 (Finset.Icc 3 (D - 1)) := by
                  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                rw [hI1, Finset.sum_insert (by simp; omega), hUc_top, Finset.card_empty, zero_add,
                    hI2, Finset.sum_insert (by simp)]
              have h1 := le_trans (Finset.sum_le_sum_of_subset hsub_2D) (le_of_eq hsum_2D)
              rw [Finset.sum_union hdisj_AC] at h1
              have h0 : 0 ≤ (Us_c 2).card := Nat.zero_le _
              linarith only [h1, hSC_le, h0]⟩)
        · have hv_eq : (Us_eff v_st).card = (Us_c v_st).card := by
            have := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hv_sdiff).1).1
            dsimp only [Us_eff]; exact congrArg Finset.card (if_neg (show ¬ v_st ≤ 2 by omega))
          have hC_sum_c : ∑ h ∈ C, layerW F h ≤
              C.card * Δ + (((∑ h ∈ C_big, (Us_c h).card) + (Us_c v_st).card) + E_err) := by
            have hc0 : ∑ h ∈ C, layerW F h ≤
                C.card * Δ + ((∑ h ∈ C_big, (Us_eff h).card) + (Us_eff v_st).card) + E_err := hC_sum
            rw [hsum_eff_eq, hv_eq] at hc0; linarith only [hc0]
          obtain ⟨hSC_le, h2SA_SC⟩ := brA_vst_Us_sum_bound hD hUc_top hUc_mono
            (hCbig_eq ▸ Finset.filter_subset _ _) hCbig_sub hv_sdiff
          have hSC_le' : (∑ h ∈ C_big, (Us_c h).card) + (Us_c v_st).card ≤ S_Us := hSC_le
          have hC_tot : ∑ h ∈ C, layerW F h ≤ C.card * Δ + (S_Us + E_err) := by linarith only [hC_sum_c, hSC_le']
          exact chit_brA_Cbig_empty_B0_ge_k1 (by omega) hn hm hmem haD ha_v hb_v hArr_ab
            ha_le_D hnd hdisj hcomp hW2 hec
            hLF_sum hG_lb0 rfl hW1_eq ht_lt_Δ' hC_sub hCne hWh_A0 ht_lt_s hcaD_pos hC_tot
            hKred_sub hKred_ne hdisj_Kred hodd_Kred rfl hW_split rfl htneed_pos htneed_lt_Wred
            hKred_prop hred_of hUc_leM hUB_e' hdeg1 hk1_le hsum_Ks.symm
            (Or.inr ⟨Us_c, (∑ h ∈ C_big, (Us_c h).card) + (Us_c v_st).card,
              hUc_deg_all, hC_sum_c, hSC_le, h2SA_SC⟩)
        · have hC_tot : ∑ h ∈ C, layerW F h ≤ C.card * Δ + S_Us + E_err := by
            have hc0 : ∑ h ∈ C, layerW F h ≤ C.card * Δ + (∑ h ∈ C_big, (Us_eff h).card) + E_err := hC_sum
            have hSC_le : ∑ h ∈ C_big, (Us_c h).card ≤ S_Us := Finset.sum_le_sum_of_subset hCbig_sub
            rw [hsum_eff_eq] at hc0; linarith only [hc0, hSC_le]
          have hw_max_le_g : K_max.card / 2 ≤ Δ - t := by
            have hperm := ((List.perm_cons_erase hKm).map (fun K => (K.card - 1) / 2)).sum_eq
            rw [List.map_cons, List.sum_cons] at hperm
            have hodd := oddDegDComp_card_eq (hcomp K_max hKm)
            dsimp only [Δ, w_tot, t] at ht_le_er hperm ⊢; omega
          exact brA_driver_lt_cap_B0_deficit_close hD hW2 ha_v hb_v ha_le_D hcaD_pos hcomp
            hC_sub hr3 hWh_A0 hW1_eq hLF_sum hG_lb0 ht_lt_Δ' hKmax hw_max_le_g hdef_ec hC_tot
            hKred_sub hKred_ne hdisj_Kred hodd_Kred rfl hKred_prop hWt_eq hred_of hU2_lt hUB_e' hdeg1 hk1_le

/-- **Gap 3 Leaf 3 `C_hit ≠ ∅`, `2 ∈ T(Ks)` Branch A Closure (`gap3_leaf3_chit_brA_close`)**:
Closes `targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard` when `2 ∈ T(Ks)` and
`a_top.length + countGe b_top 2 - 1 ≤ countGe a_top 2 + b_top.length - 1`. -/
theorem gap3_leaf3_chit_brA_close
    {N D : ℕ} (hD : 5 ≤ D) {G : SimpleGraph (Fin N)} (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S 0)) (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    (a_top b_top : List ℕ) (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    (hW2 : 2 ≤ layerW (shiftFam n m d S 0) (D + 1))
    (hChit : ∃ h ∈ Finset.Icc 3 D,
      max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1) + countGe b_top 2 - 1) <
      layerW (shiftFam n m d S 0) h)
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint) (hK2 : 2 ≤ Ks.length)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (he_del : G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard)
    (hWtop_2e : D * layerW (shiftFam n m d S 0) (D + 1) ≤
      2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    (X : Finset (Fin N))
    (hHdeg : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks) X).degree v ≤ D - 1)
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (h1_hit : ∃ y ∈ achievableSet Ks X, y < a_top.length ∧
      ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) - y < b_top.length)
    (hWD_bd : layerW (shiftFam n m d S 0) D + X.card + 1 ≤
      (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card)
    (hEr : ∀ K ∈ Ks, layerW (shiftFam n m d S 0) (D + 1) ≤
        ((Ks.erase K).map (fun K' => (D - bdryDef G D K') / 2)).sum →
      ∃ h' ∈ Finset.Icc 1 D,
        (((Ks.erase K).map (fun K' => (K'.card - 1) / 2)).sum + X.card) +
          layerW (shiftFam n m (d + (((Ks.erase K).map (fun K' => (K'.card - 1) / 2)).sum + X.card))
            (finsetAdd S (achievableSet (Ks.erase K) X)) 0) h' <
          layerW (shiftFam n m d S 0) h')
    (h2_trap : ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
        layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
          (finsetAdd S (achievableSet Ks X)) 0) 2 <
        layerW (shiftFam n m d S 0) 2)
    (hbrA : a_top.length + countGe b_top 2 - 1 ≤ countGe a_top 2 + b_top.length - 1) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  set F := shiftFam n m d S 0
  set w_tot := (Ks.map (fun K => (K.card - 1) / 2)).sum
  set e_const := (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum
  set Δ := w_tot + X.card
  set F' := shiftFam n m (d + Δ) (finsetAdd S (achievableSet Ks X)) 0
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  set W := layerW F (D + 1)
  have hF_val := isValidFam_shiftFam hn hm d S 0
  have ha_v : IsValidSeq a_top := (hF_val _ hmem).1
  have hb_v : IsValidSeq b_top := (hF_val _ hmem).2
  have hArr_ab := hG (a_top, b_top) hmem
  have ha_le_D : ∀ i : Fin a_top.length, a_top[i] ≤ D := fun i => by
    have h1 : a_top[i] ≤ a_top[0]'(isValidSeq_length_pos ha_v) :=
      isValidSeq_antitone ha_v (show (⟨0, isValidSeq_length_pos ha_v⟩ : Fin a_top.length) ≤ i from Fin.mk_le_mk.mpr (Nat.zero_le _))
    omega
  have hw_eq : (Ks.map (fun K => K.card / 2)).sum = w_tot := by
    congr 1; refine List.map_congr_left (fun K hK => by have := oddDegDComp_card_eq (hcomp K hK); omega)
  obtain ⟨hW1_eq, hW2_eq, _, hWtop_ge⟩ := shiftFam_layerW_upper_k0 (by omega) hn hm hS hmem haD hb2
  change layerW F 1 = a_top.length + b_top.length - 1 at hW1_eq
  change layerW F 2 = max (countGe a_top 2 + b_top.length - 1) (a_top.length + countGe b_top 2 - 1) at hW2_eq
  change countGe a_top D + countGe b_top 2 - 1 ≤ W at hWtop_ge
  have hW2_val : layerW F 2 = countGe a_top 2 + b_top.length - 1 := by rw [hW2_eq]; exact max_eq_left hbrA
  have hcaD_pos : 1 ≤ countGe a_top D :=
    Nat.succ_le_of_lt ((getElem_ge_iff_lt_countGe ha_v.2.2 (isValidSeq_length_pos ha_v) D).mp (by omega))
  have hca2_pos : 1 ≤ countGe a_top 2 :=
    Nat.succ_le_of_lt ((getElem_ge_iff_lt_countGe ha_v.2.2 (isValidSeq_length_pos ha_v) 2).mp (by omega))
  have h2W_ec : 2 * W ≤ e_const := by
    have : 4 * W ≤ D * W := Nat.mul_le_mul_right _ (by omega)
    dsimp only [W, e_const] at *; omega
  have hLF_sum : targetLFam F = (∑ h ∈ Finset.Icc 1 D, layerW F h) + W := by
    rw [targetLFam_eq_sum_layerW_D hF_val hell,
        show Finset.Icc 1 (D + 1) = insert (D + 1) (Finset.Icc 1 D) by ext x; simp; omega,
        Finset.sum_insert (by simp), add_comm]
  have htrapA : ∀ y ∈ achievableSet Ks X, y < countGe a_top 2 →
      ((Ks.map (fun K => K.card / 2)).sum + X.card) - y < b_top.length → False := by
    intro y hy hya hyb
    have hdrop := layerW_drop_of_achievable_k0 hn hm hS hmem hnd (fun K hK => (hcomp K hK).hodd)
      hy (h := 2) (u := 2) (v := 1) (by omega) (by omega) hya
      (by rw [ns_countGe_one_eq_length hb_v]; omega)
    rw [ns_countGe_one_eq_length hb_v] at hdrop
    change countGe a_top 2 + b_top.length - 1 ≤ Δ + layerW F' 2 at hdrop; omega
  obtain ⟨K_star, hK_mem, Ks₁, hKs₁_sub, _, hW1r_lt, hca2_le, hs_gt, hW2r_lt, ht_le⟩ :=
    exists_gap_partition_tight_upper hnd hca2_pos (isValidSeq_length_pos hb_v)
      (by dsimp only [Δ, w_tot] at h2_trap; omega) htrapA (by
        obtain ⟨y, hy, hya, hyb⟩ := h1_hit; exact ⟨y, hy, hya, by omega⟩)
  set Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
  set W₁ := ∑ K ∈ Ks₁, K.card / 2
  set W₂ := ∑ K ∈ Ks₂, K.card / 2
  set w_star := K_star.card / 2
  set Δ' := W₁ + W₂ + X.card
  set s := a_top.length
  set t := b_top.length
  set s' := s - W₁
  set t' := t - (W₂ + X.card)
  set a' := a_top.drop W₁
  set b' := b_top.drop (W₂ + X.card)
  have hΔ_split : Δ = Δ' + w_star := by
    have hsum_all : ∑ K ∈ Ks.toFinset, K.card / 2 = w_tot := by rw [List.sum_toFinset _ hnd, hw_eq]
    have herase : w_star + ∑ K ∈ Ks.toFinset.erase K_star, K.card / 2 = w_tot := by
      rw [← hsum_all]; exact Finset.add_sum_erase Ks.toFinset (fun K => K.card / 2) (List.mem_toFinset.mpr hK_mem)
    have hpart : W₂ + W₁ = ∑ K ∈ Ks.toFinset.erase K_star, K.card / 2 := Finset.sum_sdiff hKs₁_sub
    omega
  have hG_lb : D * Δ' + D * w_star + e_const + H.edgeSet.ncard ≤ G.edgeSet.ncard := by
    have h1 : D * Δ = D * w_tot + D * X.card := Nat.mul_add ..
    have h2 : D * Δ = D * Δ' + D * w_star := by rw [hΔ_split, Nat.mul_add]
    dsimp only [Δ, w_tot, e_const, H] at he_del he_X h1 h2 ⊢; omega
  obtain ⟨K_max, hKm_mem, hKmax, K₂, hK₂_mem, ht_le_WD, hWD_le_Kmax⟩ :=
    hEr_WD_ub_Kmax (by omega) hn hm hS hmem haD hb2 hnd hK2 hcomp hWtop_2e hEr
  set C_hit := (Finset.Icc 3 D).filter (fun h =>
    max (countGe a_top h + t - 1) (countGe a_top (h - 1) + countGe b_top 2 - 1) < layerW F h)
  set C_big := C_hit.filter (fun h => Δ < layerW F h)
  have hC_sub : C_hit ⊆ Finset.Icc 3 D := Finset.filter_subset ..
  have hCne : C_hit.Nonempty := by
    obtain ⟨h₀, hh₀, hlt⟩ := hChit
    exact ⟨h₀, Finset.mem_filter.mpr ⟨hh₀, hlt⟩⟩
  set B := (Finset.Icc 3 D \ C_hit).filter (fun h =>
    countGe a_top h + t - 1 < countGe a_top (h - 1) + countGe b_top 2 - 1)
  have hB_sub : B ⊆ Finset.Icc 3 D := Finset.Subset.trans (Finset.filter_subset ..) Finset.sdiff_subset
  have hBC_disj : Disjoint B C_hit := Finset.disjoint_left.mpr fun h hB hC =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hB).1).2 hC
  have hWh_A : ∀ h ∈ Finset.Icc 2 D \ (B ∪ C_hit), layerW F h ≤ countGe a_top h + t - 1 := by
    intro h hh
    rcases Finset.mem_sdiff.mp hh with ⟨hI, hnotBC⟩
    rw [Finset.mem_union, not_or] at hnotBC
    by_cases h2 : h = 2
    · subst h2; exact le_of_eq hW2_val
    · have hI3 : h ∈ Finset.Icc 3 D := Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hI).1; omega,
        (Finset.mem_Icc.mp hI).2⟩
      have hnotC : ¬ max (countGe a_top h + t - 1)
          (countGe a_top (h - 1) + countGe b_top 2 - 1) < layerW F h :=
        fun hlt => hnotBC.2 (Finset.mem_filter.mpr ⟨hI3, hlt⟩)
      have hnotB : ¬ countGe a_top h + t - 1 < countGe a_top (h - 1) + countGe b_top 2 - 1 :=
        fun hlt => hnotBC.1 (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hI3, hnotBC.2⟩, hlt⟩)
      have hnc := not_lt.mp hnotC
      exact le_trans hnc (max_le le_rfl (not_lt.mp hnotB))
  have hWh_B : ∀ h ∈ B, layerW F h ≤ countGe a_top (h - 1) + countGe b_top 2 - 1 := fun h hB => by
    have hf := Finset.mem_filter.mp hB
    have hI3 := (Finset.mem_sdiff.mp hf.1).1
    have hnotC := (Finset.mem_sdiff.mp hf.1).2
    have hnc : layerW F h ≤ max (countGe a_top h + t - 1)
        (countGe a_top (h - 1) + countGe b_top 2 - 1) := by
      by_contra hgt; push Not at hgt
      exact hnotC (Finset.mem_filter.mpr ⟨hI3, hgt⟩)
    exact le_trans hnc (max_le (le_of_lt hf.2) le_rfl)
  have hC_le_s : ∀ h ∈ C_hit, layerW F h ≤ s - 1 := fun h hh => by
    have hf := Finset.mem_filter.mp hh
    obtain ⟨_, _, _, _, _, _, u, _, _, _, _, _, _, _, _, _, _, _, _, hWh_ca, _, _⟩ :=
      chit_achiever_props (by omega) hn hm hS hmem haD hb2 hf.1 hf.2
    have hcu_le : countGe a_top u ≤ s := by dsimp only [s]; exact List.length_filter_le ..
    change layerW F h ≤ countGe a_top u - 1 at hWh_ca
    omega
  have ht_lt_s : t + 1 ≤ s := by
    obtain ⟨h₀, hh₀⟩ := hCne
    have hf := Finset.mem_filter.mp hh₀
    have hle := hC_le_s h₀ hh₀
    have hlt : t - 1 < layerW F h₀ := by
      have h1 : t - 1 ≤ countGe a_top h₀ + t - 1 := by omega
      exact lt_of_le_of_lt (le_trans h1 (le_max_left _ _)) hf.2
    have ht_pos : 1 ≤ t := isValidSeq_length_pos hb_v
    omega
  by_cases hCbig : C_big.Nonempty
  · exact chit_brA_Cbig_nonempty hD hdeg hn hm hS hG hell hIH hmem haD hb2 ha_v hb_v
      hArr_ab ha_le_D hnd hdisj hK2 hcomp he_del hHdeg he_X hKm_mem hKmax hK₂_mem
      hWD_le_Kmax ht_le_WD hWD_bd hK_mem hKs₁_sub hca2_le hs_gt hW2r_lt hW2
      hWtop_2e hLF_sum hW1_eq hW2_val h2_trap hcaD_pos hWtop_ge hB_sub hC_sub hBC_disj hWh_A hWh_B
      rfl hCbig (fun h hh => (Finset.mem_filter.mp hh).2) hC_le_s ht_lt_s
  · rw [Finset.not_nonempty_iff_eq_empty] at hCbig
    have hC_le_Δ : ∀ h ∈ C_hit, layerW F h ≤ Δ := fun h hh => by
      by_contra hgt; push Not at hgt
      have hmem_cb : h ∈ C_big := Finset.mem_filter.mpr ⟨hh, hgt⟩
      rw [hCbig] at hmem_cb; simp at hmem_cb
    by_cases hBne : B.Nonempty
    · exact chit_brA_Cbig_empty_Bne (by omega) ha_v hb_v hArr_ab ha_le_D hcomp hK_mem hKs₁_sub
        h2W_ec hLF_sum hG_lb hca2_le hs_gt hW2r_lt ht_le rfl hW1_eq hcaD_pos hWtop_ge
        hB_sub hC_sub hBC_disj hBne hWh_A hWh_B (fun h hh => by rw [← hΔ_split]; exact hC_le_Δ h hh)
    · rw [Finset.not_nonempty_iff_eq_empty] at hBne
      have hWh_A0 : ∀ h ∈ Finset.Icc 2 D \ C_hit, layerW F h ≤ countGe a_top h + t - 1 := fun h hh =>
        hWh_A h (by rw [hBne, Finset.empty_union]; exact hh)
      exact chit_brA_Cbig_empty_B0 (by omega) hn hm hS hmem haD ha_v hb_v hArr_ab ha_le_D hnd hdisj hcomp he_del he_X hKm_mem hKmax hK₂_mem hWD_le_Kmax ht_le_WD hWD_bd
        hK_mem hKs₁_sub hW2r_lt hW2 h2W_ec hLF_sum hW1_eq hC_sub hCne hWh_A0 hC_le_Δ hC_le_s ht_lt_s

end Erdos561
