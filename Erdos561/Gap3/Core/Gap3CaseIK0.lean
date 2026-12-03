module

public import Erdos561.Gap3.Core.Gap3CaseIK0LowDeg

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-- If `c : (starForestL a).Copy R` and every edge of `R` has both endpoints in `V_keep`, then
`excessSum a + 2 * a.length ≤ V_keep.card`. -/
private lemma starForestL_verts_le_of_edges_in {N : ℕ} {R : SimpleGraph (Fin N)}
    {V_keep : Finset (Fin N)} (hR : ∀ x y, R.Adj x y → x ∈ V_keep ∧ y ∈ V_keep)
    {a : List ℕ} (ha : IsValidSeq a) (c : (starForestL a).Copy R) :
    excessSum a + 2 * a.length ≤ V_keep.card := by
  have himg_sub : (Finset.univ : Finset (Σ i : Fin a.length, Fin (a[i] + 1))).image c ⊆ V_keep := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨⟨i, l⟩, _, rfl⟩
    rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨l', rfl⟩
    · let l0 : Fin a[i] := ⟨0, isValidSeq_pos ha i⟩
      exact (hR _ _ (c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l0))).1
    · exact (hR _ _ (c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l'))).2
  have hcard := Finset.card_le_card himg_sub
  rw [Finset.card_image_of_injective _ (show Function.Injective c from c.injective), Finset.card_univ, Fintype.card_sigma] at hcard
  have hsum : (∑ i : Fin a.length, Fintype.card (Fin (a[i] + 1))) = excessSum a + 2 * a.length := by
    simp only [Fintype.card_fin]
    have h1 : (∑ i : Fin a.length, (a[i] + 1)) = (∑ i : Fin a.length, (a[i] - 1)) + ∑ _i : Fin a.length, 2 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => by have := isValidSeq_pos ha i; omega)
    rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
    unfold excessSum
    rw [← List.sum_ofFn (f := fun i : Fin a.length => a[i] - 1)]
  omega

/-- Global vertex-isolation bounds on `V_R := (Ks₁.biUnion id) ∪ K_star` (no `H`-edges in Red):
1. Whenever `τ_H := U₂.card + e(H₂) < t'`, `excessSum a + 2 * a.length + t' ≤ V_R.card + 1 + τ_H`.
2. Whenever `Δ(H₂) ≤ 1` and `U₂.card < countGe b' 2`, `excessSum a + 2 * a.length + countGe b' 2 ≤ V_R.card + 1 + U₂.card`. -/
private lemma global_vertex_isolation_VR {N : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} (hdisj : Ks.Pairwise Disjoint)
    {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X U₂ : Finset (Fin N)} :
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    let H₂ := deleteVertsEdges H U₂
    let Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
    let W₂ := ∑ K ∈ Ks₂, K.card / 2
    let t' := b.length - (W₂ + X.card)
    let V_R := (Ks₁.biUnion id) ∪ K_star
    (U₂.card + H₂.edgeSet.ncard < t' → t' - 1 - (U₂.card + H₂.edgeSet.ncard) ≤ K_star.card →
      excessSum a + 2 * a.length + t' ≤ V_R.card + 1 + (U₂.card + H₂.edgeSet.ncard)) ∧
    ((∀ v : Fin N, H₂.degree v ≤ 1) → U₂.card < countGe (b.drop (W₂ + X.card)) 2 →
      countGe (b.drop (W₂ + X.card)) 2 - 1 - U₂.card ≤ K_star.card →
      excessSum a + 2 * a.length + countGe (b.drop (W₂ + X.card)) 2 ≤ V_R.card + 1 + U₂.card) := by
  intro H H₂ Ks₂ W₂ t' V_R
  have hdisjK : Disjoint (Ks₁.biUnion id) K_star := Finset.disjoint_left.mpr (fun v hv1 hvK => by
    rcases Finset.mem_biUnion.mp hv1 with ⟨K, hK1, hvK'⟩
    have hm := Finset.mem_erase.mp (hKs₁ hK1)
    rcases List.getElem_of_mem (List.mem_toFinset.mp hm.2) with ⟨i, hi, rfl⟩
    rcases List.getElem_of_mem hK with ⟨j, hj, rfl⟩
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact Finset.disjoint_left.mp (List.pairwise_iff_getElem.mp hdisj i j hi hj hlt) hvK' hvK
    · exact hm.1 rfl
    · exact Finset.disjoint_left.mp (List.pairwise_iff_getElem.mp hdisj j i hj hi hgt).symm hvK' hvK)
  have hGrem_of : ∀ x y, G.Adj x y → (∀ K ∈ Ks, ¬ (x ∈ K ∧ y ∈ K)) → (delIntEdgesList G Ks).Adj x y := by
    intro x y hGxy hnot
    by_contra hn
    obtain ⟨K, hK, hx, hy⟩ := (adj_sdiff_delIntEdgesList (G := G) (Ks := Ks) ⟨hGxy, hn⟩).2
    exact hnot K hK ⟨hx, hy⟩
  have hrun : ∀ (U : Finset (Fin N)), U ⊆ K_star →
      (∀ c : (starForestL b).Copy (G \
        { Adj := fun x y => G.Adj x y ∧ ((∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K) ∨ (x ∈ K_star \ U ∧ y ∈ K_star \ U))
          symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.elim (fun ⟨K, hKm, hx, hy⟩ => Or.inl ⟨K, hKm, hy, hx⟩)
            (fun ⟨hx, hy⟩ => Or.inr ⟨hy, hx⟩)⟩⟩
          loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }), False) →
      excessSum a + 2 * a.length ≤ V_R.card - U.card := fun U hUsub hnoB => by
    let R : SimpleGraph (Fin N) :=
      { Adj := fun x y => G.Adj x y ∧ ((∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K) ∨ (x ∈ K_star \ U ∧ y ∈ K_star \ U))
        symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.elim (fun ⟨K, hKm, hx, hy⟩ => Or.inl ⟨K, hKm, hy, hx⟩)
          (fun ⟨hx, hy⟩ => Or.inr ⟨hy, hx⟩)⟩⟩
        loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
    rcases hArr R (fun _ _ h => h.1) with hred | hblue
    · obtain ⟨cA⟩ := hred
      have hR_in : ∀ x y, R.Adj x y → x ∈ V_R \ U ∧ y ∈ V_R \ U := fun x y hxy => by
        rcases hxy.2 with ⟨K, hK1, hxK, hyK⟩ | ⟨hxK, hyK⟩
        · have hx1 : x ∈ Ks₁.biUnion id := Finset.mem_biUnion.mpr ⟨K, hK1, hxK⟩
          have hy1 : y ∈ Ks₁.biUnion id := Finset.mem_biUnion.mpr ⟨K, hK1, hyK⟩
          exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hx1, fun hU => Finset.disjoint_left.mp hdisjK hx1 (hUsub hU)⟩,
                 Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hy1, fun hU => Finset.disjoint_left.mp hdisjK hy1 (hUsub hU)⟩⟩
        · exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (Finset.mem_sdiff.mp hxK).1, (Finset.mem_sdiff.mp hxK).2⟩,
                 Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (Finset.mem_sdiff.mp hyK).1, (Finset.mem_sdiff.mp hyK).2⟩⟩
      have hle := starForestL_verts_le_of_edges_in hR_in ha cA
      have hU_VR : U ⊆ V_R := Subset.trans hUsub Finset.subset_union_right
      have hsd := Finset.card_sdiff_add_card_eq_card hU_VR; omega
    · obtain ⟨cB⟩ := hblue; exact False.elim (hnoB cB)
  have hBcov_of : ∀ (U : Finset (Fin N)) (x y : Fin N),
      (G \ { Adj := fun x y => G.Adj x y ∧ ((∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K) ∨ (x ∈ K_star \ U ∧ y ∈ K_star \ U))
             symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.elim (fun ⟨K, hKm, hx, hy⟩ => Or.inl ⟨K, hKm, hy, hx⟩)
               (fun ⟨hx, hy⟩ => Or.inr ⟨hy, hx⟩)⟩⟩
             loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }).Adj x y →
      (∃ K ∈ Ks₂, x ∈ K ∧ y ∈ K) ∨ x ∈ X ∨ y ∈ X ∨ x ∈ U₂ ∪ U ∨ y ∈ U₂ ∪ U ∨ H₂.Adj x y := by
    intro U x y ⟨hGxy, hnotR⟩
    by_cases hexK : ∃ K ∈ Ks, x ∈ K ∧ y ∈ K
    · obtain ⟨K, hKm, hxK, hyK⟩ := hexK
      by_cases hEq : K = K_star
      · subst hEq
        by_cases hxU : x ∈ U
        · exact Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_union_right _ hxU))))
        · by_cases hyU : y ∈ U
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_union_right _ hyU)))))
          · exact absurd ⟨hGxy, Or.inr ⟨Finset.mem_sdiff.mpr ⟨hxK, hxU⟩, Finset.mem_sdiff.mpr ⟨hyK, hyU⟩⟩⟩ hnotR
      · by_cases h1 : K ∈ Ks₁
        · exact absurd ⟨hGxy, Or.inl ⟨K, h1, hxK, hyK⟩⟩ hnotR
        · exact Or.inl ⟨K, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hEq, List.mem_toFinset.mpr hKm⟩, h1⟩, hxK, hyK⟩
    · have hGrem := hGrem_of x y hGxy (fun K hKm hxy => hexK ⟨K, hKm, hxy⟩)
      by_cases hxX : x ∈ X; · exact Or.inr (Or.inl hxX)
      by_cases hyX : y ∈ X; · exact Or.inr (Or.inr (Or.inl hyX))
      by_cases hxU2 : x ∈ U₂; · exact Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_union_left _ hxU2))))
      by_cases hyU2 : y ∈ U₂; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_union_left _ hyU2)))))
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨hGrem, hxX, hyX⟩, hxU2, hyU2⟩))))
  constructor
  · intro htau_lt hUle
    obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq hUle
    have hle := hrun U hUsub (fun cB => by
      have hcov := blue_starForest_le_starCover (Ks₂ := Ks₂) (X := X) (U₂ := U₂ ∪ U) (H₂ := H₂) hb (hBcov_of U) cB
      have hun := Finset.card_union_le U₂ U
      dsimp only [Ks₂, W₂, t'] at hcov htau_lt hUcard hun; omega)
    have hU_VR : U.card ≤ V_R.card := Finset.card_le_card (Subset.trans hUsub Finset.subset_union_right)
    omega
  · intro hdeg2 hlt hUle
    obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq hUle
    have hle := hrun U hUsub (fun cB => by
      have hcov := blue_countGe2_le_starCover (Ks₂ := Ks₂) (X := X) (U₂ := U₂ ∪ U) (H₂ := H₂) hdeg2 (hBcov_of U) cB
      have hun := Finset.card_union_le U₂ U
      have hcb_eq : countGe (b.drop (W₂ + X.card)) 2 = countGe b 2 - (W₂ + X.card) :=
        ns_countGe_drop_antitone hb.2.2 (W₂ + X.card) 2
      dsimp only [Ks₂, W₂] at hcov hlt hUcard hun hcb_eq; omega)
    have hU_VR : U.card ≤ V_R.card := Finset.card_le_card (Subset.trans hUsub Finset.subset_union_right)
    omega

private theorem caseI_k0_partA {N D : ℕ} (hD : 3 ≤ D) {G : SimpleGraph (Fin N)}
    (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ}
    {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    (a_top b_top : List ℕ) (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    (hW_tau : layerW (shiftFam n m d S 0) (D + 1) ≤ tauAB G 1 (D - 1))
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (he_del : G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard)
    (he_tau : D * tauAB G 1 (D - 1) ≤ 2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    (X : Finset (Fin N))
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (K_star : Finset (Fin N)) (hK_mem : K_star ∈ Ks)
    (Ks₁ : Finset (Finset (Fin N))) (hKs₁_sub : Ks₁ ⊆ Ks.toFinset.erase K_star)
    (ht'_pos : 1 ≤ b_top.length - ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card))
    (ht'_le : b_top.length - ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card) ≤ K_star.card / 2)
    (hW1_lt_s : ∑ K ∈ Ks₁, K.card / 2 < a_top.length)
    (hW2r_lt_t : (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card < b_top.length)
    (hWh_A : ∀ h ∈ Finset.Icc 2 D, layerW (shiftFam n m d S 0) h ≤ countGe a_top h + b_top.length - 1) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  set F := shiftFam n m d S 0
  set w_tot := (Ks.map (fun K => (K.card - 1) / 2)).sum
  set e_const := (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  set w_star := K_star.card / 2
  set W₁ := ∑ K ∈ Ks₁, K.card / 2
  set Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
  set W₂ := ∑ K ∈ Ks₂, K.card / 2
  set Δ' := W₁ + W₂ + X.card
  set s := a_top.length
  set t := b_top.length
  set t' := t - (W₂ + X.card)
  set a' := a_top.drop W₁
  have hF_val := isValidFam_shiftFam hn hm d S 0
  have ha_v : IsValidSeq a_top := (hF_val _ hmem).1
  have hb_v : IsValidSeq b_top := (hF_val _ hmem).2
  have hArr_ab := hG (a_top, b_top) hmem
  have ha_le_D : ∀ i : Fin a_top.length, a_top[i] ≤ D := fun i => by
    have h1 : a_top[i] ≤ a_top[0]'(isValidSeq_length_pos ha_v) :=
      isValidSeq_antitone ha_v (show (⟨0, isValidSeq_length_pos ha_v⟩ : Fin a_top.length) ≤ i from Fin.mk_le_mk.mpr (Nat.zero_le _))
    omega
  obtain ⟨hW1_eq, _, _, hWtop_ge⟩ := shiftFam_layerW_upper_k0 hD hn hm hS hmem haD hb2
  change layerW F 1 = s + t - 1 at hW1_eq
  change countGe a_top D + countGe b_top 2 - 1 ≤ layerW F (D + 1) at hWtop_ge
  have hcaD_pos : 1 ≤ countGe a_top D :=
    Nat.succ_le_of_lt ((getElem_ge_iff_lt_countGe ha_v.2.2 (isValidSeq_length_pos ha_v) D).mp (le_of_eq haD.symm))
  have hcb2_pos : 1 ≤ countGe b_top 2 :=
    Nat.succ_le_of_lt ((getElem_ge_iff_lt_countGe hb_v.2.2 (isValidSeq_length_pos hb_v) 2).mp (le_of_eq hb2.symm))
  have hWtop_pos : 1 ≤ layerW F (D + 1) := by omega
  have hLF_sum : targetLFam F = (∑ h ∈ Finset.Icc 1 D, layerW F h) + layerW F (D + 1) := by
    rw [targetLFam_eq_sum_layerW_D hF_val hell,
        show Finset.Icc 1 (D + 1) = insert (D + 1) (Finset.Icc 1 D) by ext x; simp; omega,
        Finset.sum_insert (by simp), add_comm]
  have hglob := (sum_layerW_k0_global hD ha_v hb_v ha_le_D hW1_eq (Finset.empty_subset _) (Finset.empty_subset _)
    (Finset.disjoint_empty_right _) (by intro h hh; rw [Finset.union_empty, Finset.sdiff_empty] at hh; exact hWh_A h hh) (by simp) (by simp)).1 rfl
  simp only [Finset.card_empty, zero_mul, add_zero, Nat.sub_zero] at hglob
  change ∑ h ∈ Finset.Icc 1 D, layerW F h ≤ (excessSum a_top + s) + D * (t - 1) at hglob
  -- Subcase A-1: `layerW F (D + 1) = 1` → `partA_Wtop_one_close`!
  by_cases hW1_top : layerW F (D + 1) = 1
  · have htau1 : 1 ≤ tauAB G 1 (D - 1) := by omega
    have hcl := partA_Wtop_one_close (by omega) hdeg htau1 ha_v hb_v haD hArr_ab
    change D * (t - 1) + excessSum a_top + s + 1 ≤ G.edgeSet.ncard at hcl; omega
  -- Subcase A-2: `2 ≤ layerW F (D + 1) ∧ Δ' < t` → selective drop `Ks' := Ks.erase K*`!
  have hWtop_ge2 : 2 ≤ layerW F (D + 1) := by omega
  have hW_econst : D * layerW F (D + 1) ≤ 2 * e_const := le_trans (Nat.mul_le_mul_left D hW_tau) he_tau
  by_cases hΔ'_lt : Δ' < t
  · let Ks' := Ks.erase K_star
    have hnd' : Ks'.Nodup := hnd.erase K_star
    have hdisj' : Ks'.Pairwise Disjoint := hdisj.sublist List.erase_sublist
    have hsub' : ∀ K ∈ Ks', K ∈ Ks := fun K hK => List.mem_of_mem_erase hK
    have hec' : layerW F (D + 1) ≤ (Ks'.map (fun K => (D - bdryDef G D K) / 2)).sum :=
      selective_drop_Kstar hD hnd hcomp hWtop_ge2 hW_econst hK_mem
    have hw'_eq : (Ks'.map (fun K => (K.card - 1) / 2)).sum = W₁ + W₂ := by
      have h1 : (Ks'.map (fun K => (K.card - 1) / 2)).sum = (Ks'.map (fun K => K.card / 2)).sum := by
        congr 1; refine List.map_congr_left (fun K hK => by have := oddDegDComp_card_eq (hcomp K (hsub' K hK)); omega)
      have htf : Ks'.toFinset = Ks.toFinset.erase K_star := by ext K; simp [Ks', hnd.mem_erase_iff]
      rw [h1, ← List.sum_toFinset _ hnd', htf]
      have hsd := Finset.sum_sdiff hKs₁_sub (f := fun K : Finset (Fin N) => K.card / 2)
      change W₂ + W₁ = ∑ K ∈ Ks.toFinset.erase K_star, K.card / 2 at hsd; omega
    have hDelta'_pos : 1 ≤ (Ks'.map (fun K => (K.card - 1) / 2)).sum + X.card := by
      have hne' : Ks' ≠ [] := fun hemp => by rw [hemp] at hec'; simp at hec'; omega
      cases hK' : Ks' with
      | nil => exact absurd hK' hne'
      | cons K0 L0 => simp only [List.map_cons, List.sum_cons]; have := (hcomp K0 (hsub' K0 (by rw [hK']; simp))).hge; omega
    refine selective_drop_IH_close hD hn hm hS hG hell hIH hnd' hdisj' hsub' hcomp he_X hec' ?_
      (targetLFam_sub_lt_k0 hn hm hS ⟨(a_top, b_top), hmem⟩ hnd' (fun K hK => (hcomp K (hsub' K hK)).hodd) hDelta'_pos)
    intro h hh
    have hy0 : 0 ∈ achievableSet Ks' X := mem_achievableSet_iff.mpr ⟨∅, Finset.empty_subset _, 0, Nat.zero_le _, by simp⟩
    have hdrop := layerW_drop_of_achievable_k0 hn hm hS hmem hnd' (fun K hK => (hcomp K (hsub' K hK)).hodd)
      hy0 (h := h) (u := h) (v := 1) (Finset.mem_Icc.mp hh).1 (by omega)
      (by have := (getElem_ge_iff_lt_countGe ha_v.2.2 (isValidSeq_length_pos ha_v) h).mp (by have := (Finset.mem_Icc.mp hh).2; omega); omega)
      (by rw [ns_countGe_one_eq_length hb_v]; omega)
    rw [ns_countGe_one_eq_length hb_v] at hdrop
    by_cases h1 : h = 1
    · subst h1; rw [ns_countGe_one_eq_length ha_v] at hdrop; dsimp only [F, s, t] at hW1_eq ⊢; omega
    · have hA_h := hWh_A h (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩)
      dsimp only [F, s, t] at hA_h ⊢; omega
  -- Subcase A-3: `2 ≤ layerW F (D + 1) ∧ t ≤ Δ'` (i.e. `t' ≤ W₁`)!
  have hW1_ge_t' : t' ≤ W₁ := by omega
  have hG_lb : D * Δ' + D * w_star + e_const + H.edgeSet.ncard ≤ G.edgeSet.ncard := by
    have hw_eq : (Ks.map (fun K => K.card / 2)).sum = w_tot := by
      congr 1; refine List.map_congr_left (fun K hK => by have := oddDegDComp_card_eq (hcomp K hK); omega)
    have hsum_all : ∑ K ∈ Ks.toFinset, K.card / 2 = w_tot := by rw [List.sum_toFinset _ hnd, hw_eq]
    have herase : w_star + ∑ K ∈ Ks.toFinset.erase K_star, K.card / 2 = w_tot := by
      rw [← hsum_all]; exact Finset.add_sum_erase Ks.toFinset (fun K => K.card / 2) (List.mem_toFinset.mpr hK_mem)
    have hpart : W₂ + W₁ = ∑ K ∈ Ks.toFinset.erase K_star, K.card / 2 := Finset.sum_sdiff hKs₁_sub
    have h1 : D * (w_tot + X.card) = D * w_tot + D * X.card := Nat.mul_add ..
    have h2 : D * (w_tot + X.card) = D * Δ' + D * w_star := by
      have : w_tot + X.card = Δ' + w_star := by omega
      rw [this, Nat.mul_add]
    omega
  have hpull := pull_top_out_of_drop ha_v (by omega) ha_le_D W₁
  have huf := uncond_forest_bound ha_v hb_v hArr_ab hK_mem (hcomp K_star hK_mem).hodd hKs₁_sub (X := X)
    (by omega) ht'_pos ht'_le
  change excessSum a' + a'.length + t' ≤ 2 * w_star + 1 + H.edgeSet.ncard at huf
  have hmul_D : D * Δ' = D * W₁ + D * (W₂ + X.card) := by
    have : Δ' = W₁ + (W₂ + X.card) := by omega
    rw [this, Nat.mul_add]
  have hmul_W1 : D * W₁ = W₁ + (D - 1) * W₁ := by
    have : D = 1 + (D - 1) := by omega
    conv_lhs => rw [this, Nat.add_mul, one_mul]
  have hmul_t : D * (t - 1) = D * (W₂ + X.card) + D * (t' - 1) := by
    have : t - 1 = (W₂ + X.card) + (t' - 1) := by omega
    rw [this, Nat.mul_add]
  have hmul_t' : D * (t' - 1) + D = D * t' := by
    calc D * (t' - 1) + D = D * ((t' - 1) + 1) := by rw [Nat.mul_add, mul_one]
      _ = D * t' := by rw [Nat.sub_add_cancel ht'_pos]
  have hmul_t'2 : D * t' = t' + t' + (D - 2) * t' := by
    have : D = 1 + 1 + (D - 2) := by omega
    conv_lhs => rw [this, Nat.add_mul, Nat.add_mul, one_mul]
  have hcaD_le : countGe a_top D ≤ layerW F (D + 1) := by omega
  by_cases hD4 : 4 ≤ D
  · have h2W : 2 * layerW F (D + 1) ≤ e_const := by
      have : 4 * layerW F (D + 1) ≤ D * layerW F (D + 1) := Nat.mul_le_mul_right _ hD4; omega
    have hrest : (D - 2) * t' ≤ (D - 2) * w_star := Nat.mul_le_mul_left _ ht'_le
    have hwD : 2 * w_star + (D - 2) * w_star = D * w_star := by
      have : 2 + (D - 2) = D := by omega
      calc 2 * w_star + (D - 2) * w_star = (2 + (D - 2)) * w_star := by ring
        _ = D * w_star := by rw [this]
    linarith only [hLF_sum, hglob, hpull, huf, hmul_D, hmul_W1, hmul_t, hmul_t', hmul_t'2, hW1_ge_t', hcaD_le, h2W, hrest, hwD, hG_lb, hD4]
  · have hD3 : D = 3 := by omega
    subst hD3
    have hdic := d3_sdrop_dichotomy hnd hdisj hcomp hWtop_ge2 hW_econst hK_mem hKs₁_sub (cb2 := 0)
      hW1_lt_s hW2r_lt_t false (by simp)
    rcases hdic with ⟨Ks_sub, hnd_s, hdisj_s, hsub_s, hec_s, hDpos_s, hDlt_t, _⟩ | hW1_2p
    · refine selective_drop_IH_close (by omega) hn hm hS hG hell hIH hnd_s hdisj_s hsub_s hcomp he_X hec_s ?_
        (targetLFam_sub_lt_k0 hn hm hS ⟨(a_top, b_top), hmem⟩ hnd_s (fun K hK => (hcomp K (hsub_s K hK)).hodd) hDpos_s)
      intro h hh
      have hy0 : 0 ∈ achievableSet Ks_sub X := mem_achievableSet_iff.mpr ⟨∅, Finset.empty_subset _, 0, Nat.zero_le _, by simp⟩
      have hdrop := layerW_drop_of_achievable_k0 hn hm hS hmem hnd_s (fun K hK => (hcomp K (hsub_s K hK)).hodd)
        hy0 (h := h) (u := h) (v := 1) (Finset.mem_Icc.mp hh).1 (by omega)
        (by have := (getElem_ge_iff_lt_countGe ha_v.2.2 (isValidSeq_length_pos ha_v) h).mp (by have := (Finset.mem_Icc.mp hh).2; omega); omega)
        (by rw [ns_countGe_one_eq_length hb_v]; omega)
      rw [ns_countGe_one_eq_length hb_v] at hdrop
      by_cases h1 : h = 1
      · subst h1; rw [ns_countGe_one_eq_length ha_v] at hdrop; dsimp only [F, s, t] at hW1_eq ⊢; omega
      · have hA_h := hWh_A h (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩)
        dsimp only [F, s, t] at hA_h ⊢; omega
    · have hec_eq : e_const = Ks.length := by
        dsimp only [e_const]
        rw [show Ks.map (fun K => (3 - bdryDef G 3 K) / 2) = Ks.map (fun _ => 1) from
              List.map_congr_left (fun K hK => by have := (hcomp K hK).hb_le; have := (hcomp K hK).hb_par; omega)]
        simp
      have hW1_ge' : t' + 2 * (e_const - 1 - layerW F (3 + 1)) ≤ W₁ := by
        change t' + 2 * (Ks.length - 1 - layerW F (3 + 1)) ≤ W₁ at hW1_2p; rw [← hec_eq] at hW1_2p; exact hW1_2p
      have hsub_ec : (e_const - 1 - layerW F (3 + 1)) + 1 + layerW F (3 + 1) = e_const := by omega
      simp only [Nat.reduceSub, one_mul] at hpull hmul_W1 hmul_t'2
      linarith only [hLF_sum, hglob, hpull, huf, hmul_D, hmul_W1, hmul_t, hmul_t', hmul_t'2, hW1_ge', hsub_ec, hcaD_le, hW_econst, ht'_le, hG_lb]

private lemma tau_lt_B0_arith {D m s' t' Wtop w_star e_const eH tau Sa' : ℕ}
    (hD : 3 ≤ D) (hm : 1 ≤ m) (hmd : m ≤ D - 2)
    (hs' : s' ≤ w_star) (hs'_pos : 1 ≤ s') (ht' : t' ≤ w_star) (ht'_pos : 1 ≤ t')
    (hW_ec : Wtop ≤ e_const) (htau_eH : tau ≤ eH)
    (hiso : Sa' + s' + t' ≤ 2 * w_star + 2 + tau) :
    Sa' + m * (s' - 1) + (D - m) * (t' - 1) + Wtop ≤ D * w_star + e_const + eH := by
  have hm1 : m * (s' - 1) = (s' - 1) + (m - 1) * (s' - 1) := by
    have heq : m = 1 + (m - 1) := by omega
    conv_lhs => rw [heq, Nat.add_mul, one_mul]
  have hd1 : (D - m) * (t' - 1) = (t' - 1) + (D - m - 1) * (t' - 1) := by
    have heq : D - m = 1 + (D - m - 1) := by omega
    conv_lhs => rw [heq, Nat.add_mul, one_mul]
  have h1 : (m - 1) * (s' - 1) + (m - 1) ≤ (m - 1) * w_star := by
    calc (m - 1) * (s' - 1) + (m - 1) = (m - 1) * ((s' - 1) + 1) := by rw [Nat.mul_add, mul_one]
      _ = (m - 1) * s' := by rw [Nat.sub_add_cancel hs'_pos]
      _ ≤ (m - 1) * w_star := Nat.mul_le_mul_left _ hs'
  have h2 : (D - m - 1) * (t' - 1) + (D - m - 1) ≤ (D - m - 1) * w_star := by
    calc (D - m - 1) * (t' - 1) + (D - m - 1) = (D - m - 1) * ((t' - 1) + 1) := by rw [Nat.mul_add, mul_one]
      _ = (D - m - 1) * t' := by rw [Nat.sub_add_cancel ht'_pos]
      _ ≤ (D - m - 1) * w_star := Nat.mul_le_mul_left _ ht'
  have hwD : 2 * w_star + (m - 1) * w_star + (D - m - 1) * w_star = D * w_star := by
    have heq : 2 + (m - 1) + (D - m - 1) = D := by omega
    calc 2 * w_star + (m - 1) * w_star + (D - m - 1) * w_star
        = (2 + (m - 1) + (D - m - 1)) * w_star := by ring
      _ = D * w_star := by rw [heq]
  have hs_sub : (s' - 1) + 1 = s' := Nat.sub_add_cancel hs'_pos
  have ht_sub : (t' - 1) + 1 = t' := Nat.sub_add_cancel ht'_pos
  linarith only [hm1, hd1, h1, h2, hwD, hs_sub, ht_sub, hiso, hW_ec, htau_eH]

private lemma tau_lt_Bne_D4_arith {D k m s' t' cb2 Wtop w_star e_const eH tau Sa' : ℕ}
    (hD : 4 ≤ D) (hk : 1 ≤ k) (hkm : k + m ≤ D - 1)
    (hs' : s' ≤ w_star) (hs'_pos : 1 ≤ s') (ht' : t' ≤ w_star) (ht'_pos : 1 ≤ t')
    (hcb2_t' : cb2 ≤ t') (hcb2_W : cb2 ≤ Wtop)
    (hW_ec : D * Wtop ≤ 2 * e_const) (htau_eH : tau ≤ eH)
    (hiso : Sa' + s' + t' ≤ 2 * w_star + 2 + tau) :
    Sa' + s' + m * (s' - 1) + (D - k - m) * (t' - 1) + k * (cb2 - 1) + Wtop ≤
      D * w_star + e_const + eH := by
  have h2W : 2 * Wtop ≤ e_const := by
    have : 4 * Wtop ≤ D * Wtop := Nat.mul_le_mul_right _ hD; omega
  have hd1 : (D - k - m) * (t' - 1) = (t' - 1) + (D - k - m - 1) * (t' - 1) := by
    have heq : D - k - m = 1 + (D - k - m - 1) := by omega
    conv_lhs => rw [heq, Nat.add_mul, one_mul]
  have hk1 : k * (cb2 - 1) = (cb2 - 1) + (k - 1) * (cb2 - 1) := by
    have heq : k = 1 + (k - 1) := by omega
    conv_lhs => rw [heq, Nat.add_mul, one_mul]
  have h1 : m * (s' - 1) + m ≤ m * w_star := by
    calc m * (s' - 1) + m = m * ((s' - 1) + 1) := by rw [Nat.mul_add, mul_one]
      _ = m * s' := by rw [Nat.sub_add_cancel hs'_pos]
      _ ≤ m * w_star := Nat.mul_le_mul_left _ hs'
  have h2 : (D - k - m - 1) * (t' - 1) + (D - k - m - 1) ≤ (D - k - m - 1) * w_star := by
    calc (D - k - m - 1) * (t' - 1) + (D - k - m - 1) = (D - k - m - 1) * ((t' - 1) + 1) := by rw [Nat.mul_add, mul_one]
      _ = (D - k - m - 1) * t' := by rw [Nat.sub_add_cancel ht'_pos]
      _ ≤ (D - k - m - 1) * w_star := Nat.mul_le_mul_left _ ht'
  have h3 : (k - 1) * (cb2 - 1) ≤ (k - 1) * w_star := Nat.mul_le_mul_left _ (by omega)
  have hwD : 2 * w_star + m * w_star + (D - k - m - 1) * w_star + (k - 1) * w_star = D * w_star := by
    have heq : 2 + m + (D - k - m - 1) + (k - 1) = D := by omega
    calc 2 * w_star + m * w_star + (D - k - m - 1) * w_star + (k - 1) * w_star
        = (2 + m + (D - k - m - 1) + (k - 1)) * w_star := by ring
      _ = D * w_star := by rw [heq]
  have ht_sub : (t' - 1) + 1 = t' := Nat.sub_add_cancel ht'_pos
  by_cases hcb : 1 ≤ cb2
  · have hcb_sub : (cb2 - 1) + 1 = cb2 := Nat.sub_add_cancel hcb
    linarith only [hd1, hk1, h1, h2, h3, hwD, ht_sub, hcb_sub, hcb2_W, h2W, hiso, htau_eH]
  · have hcb0 : cb2 - 1 = 0 := by omega
    rw [hcb0] at hk1 h3 ⊢
    have hD2 : 1 ≤ m + (D - k - m - 1) ∨ 2 ≤ k := by omega
    rcases hD2 with hge1 | hk2
    · linarith only [hd1, hk1, h1, h2, h3, hwD, ht_sub, h2W, hiso, htau_eH, hge1]
    · have h3' : (k - 1) * 0 + 1 ≤ (k - 1) * w_star := by
        simp only [mul_zero, zero_add]; exact le_trans (by omega) (Nat.mul_le_mul_left (k - 1) (by omega : 1 ≤ w_star))
      linarith only [hd1, hk1, h1, h2, h3', hwD, ht_sub, h2W, hiso, htau_eH]

/-- Part B-1 (`τ_H < t'`): closes ALL `D ≥ 3, B.Nonempty ∨ C.Nonempty`! -/
private theorem caseI_k0_tau_lt {N D : ℕ} (hD : 3 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ}
    {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (a_top b_top : List ℕ) (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (X : Finset (Fin N))
    (K_star : Finset (Fin N)) (hK_mem : K_star ∈ Ks)
    (Ks₁ : Finset (Finset (Fin N))) (hKs₁_sub : Ks₁ ⊆ Ks.toFinset.erase K_star)
    (B C : Finset ℕ) (hB_sub : B ⊆ Finset.Icc 2 D) (hC_sub : C ⊆ Finset.Icc 3 D)
    (hBC_disj : Disjoint B C) (hBC_ne : B.Nonempty ∨ C.Nonempty)
    (hWh_A : ∀ h ∈ (Finset.Icc 2 D) \ (B ∪ C), layerW (shiftFam n m d S 0) h ≤ countGe a_top h + b_top.length - 1)
    (hWh_B : ∀ h ∈ B, layerW (shiftFam n m d S 0) h ≤ countGe a_top (h - 1) + countGe b_top 2 - 1)
    (hWh_C : ∀ h ∈ C, layerW (shiftFam n m d S 0) h ≤ a_top.length - 1)
    (hW_econst : D * layerW (shiftFam n m d S 0) (D + 1) ≤ 2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    (hG_lb : D * ((∑ K ∈ Ks₁, K.card / 2) + (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card) +
      D * (K_star.card / 2) + (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum +
      (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤ G.edgeSet.ncard)
    (hW1_lt_s : ∑ K ∈ Ks₁, K.card / 2 < a_top.length)
    (hW2r_lt_t : (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card < b_top.length)
    (hs'_le : a_top.length - ∑ K ∈ Ks₁, K.card / 2 ≤ K_star.card / 2)
    (ht'_le : b_top.length - ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card) ≤ K_star.card / 2)
    (U₂ : Finset (Fin N))
    (hU₂_deg : ∀ v : Fin N, (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) U₂).degree v ≤ 1)
    (hU₂_e : 2 * U₂.card + (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) U₂).edgeSet.ncard ≤
      (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard)
    (htau_lt : U₂.card + (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) U₂).edgeSet.ncard <
      b_top.length - ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  set F := shiftFam n m d S 0
  set e_const := (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  set H₂ := deleteVertsEdges H U₂
  set w_star := K_star.card / 2
  set W₁ := ∑ K ∈ Ks₁, K.card / 2
  set Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
  set W₂ := ∑ K ∈ Ks₂, K.card / 2
  set Δ' := W₁ + W₂ + X.card
  set s := a_top.length
  set t := b_top.length
  set s' := s - W₁
  set t' := t - (W₂ + X.card)
  set a' := a_top.drop W₁
  set b' := b_top.drop (W₂ + X.card)
  have hF_val := isValidFam_shiftFam hn hm d S 0
  have ha_v : IsValidSeq a_top := (hF_val _ hmem).1
  have hb_v : IsValidSeq b_top := (hF_val _ hmem).2
  have hArr_ab := hG (a_top, b_top) hmem
  have ha'_len : a'.length = s' := List.length_drop
  have hb'_len : b'.length = t' := List.length_drop
  have hs'_pos : 1 ≤ s' := by omega
  have ht'_pos : 1 ≤ t' := by omega
  have hK_card : K_star.card = 2 * w_star + 1 := by rcases (hcomp K_star hK_mem).hodd with ⟨w, hw⟩; omega
  have ha_le_D : ∀ i : Fin a_top.length, a_top[i] ≤ D := fun i => by
    have h1 : a_top[i] ≤ a_top[0]'(isValidSeq_length_pos ha_v) :=
      isValidSeq_antitone ha_v (show (⟨0, isValidSeq_length_pos ha_v⟩ : Fin a_top.length) ≤ i from Fin.mk_le_mk.mpr (Nat.zero_le _))
    omega
  have hLF_sum : targetLFam F = (∑ h ∈ Finset.Icc 1 D, layerW F h) + layerW F (D + 1) := by
    rw [targetLFam_eq_sum_layerW_D hF_val hell,
        show Finset.Icc 1 (D + 1) = insert (D + 1) (Finset.Icc 1 D) by ext x; simp; omega,
        Finset.sum_insert (by simp), add_comm]
  have hW_le_ec : layerW F (D + 1) ≤ e_const := by
    have : 3 * layerW F (D + 1) ≤ D * layerW F (D + 1) := Nat.mul_le_mul_right _ hD; omega
  obtain ⟨hW1_eq, _, _, hWtop_ge⟩ := shiftFam_layerW_upper_k0 hD hn hm hS hmem haD hb2
  change layerW F 1 = s + t - 1 at hW1_eq
  change countGe a_top D + countGe b_top 2 - 1 ≤ layerW F (D + 1) at hWtop_ge
  have hcaD_pos : 1 ≤ countGe a_top D :=
    Nat.succ_le_of_lt ((getElem_ge_iff_lt_countGe ha_v.2.2 (isValidSeq_length_pos ha_v) D).mp (le_of_eq haD.symm))
  have hcb2_pos : 1 ≤ countGe b_top 2 :=
    Nat.succ_le_of_lt ((getElem_ge_iff_lt_countGe hb_v.2.2 (isValidSeq_length_pos hb_v) 2).mp (le_of_eq hb2.symm))
  have hcb2_le_Wtop : countGe b_top 2 ≤ layerW F (D + 1) := by omega
  have hcb'2_eq : countGe b' 2 = countGe b_top 2 - (W₂ + X.card) := ns_countGe_drop_antitone hb_v.2.2 (W₂ + X.card) 2
  have hcb'2_le_t' : countGe b' 2 ≤ t' := by rw [← hb'_len]; exact List.length_filter_le ..
  have hcb'2_le_Wtop : countGe b' 2 ≤ layerW F (D + 1) := by omega
  have hC_le : C.card ≤ D - 2 := by have := Finset.card_le_card hC_sub; rw [Nat.card_Icc] at this; omega
  have hBC_le : B.card + C.card ≤ D - 1 := by
    have h1 := Finset.card_le_card (Finset.union_subset hB_sub (fun h hh => by
      have := Finset.mem_Icc.mp (hC_sub hh); exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩))
    rw [Finset.card_union_of_disjoint hBC_disj, Nat.card_Icc] at h1; omega
  have hU₂_e' : 2 * U₂.card + H₂.edgeSet.ncard ≤ H.edgeSet.ncard := hU₂_e
  have htau_le_eH : U₂.card + H₂.edgeSet.ncard ≤ H.edgeSet.ncard := by omega
  obtain ⟨hdrop_C0, hdrop_B1⟩ := sum_layerW_k0_drop hD ha_v hb_v ha_le_D hW1_lt_s hW2r_lt_t hW1_eq hB_sub hC_sub hBC_disj hWh_A hWh_B hWh_C
  have hiso := vertex_isolation_bound_with_U ha_v hb_v hArr_ab hK_mem hKs₁_sub (X := X) (U₂ := U₂) htau_lt
    (by change t' - 1 - (U₂.card + H₂.edgeSet.ncard) ≤ K_star.card; omega)
  change excessSum a' + 2 * a'.length + t' ≤ K_star.card + 1 + (U₂.card + H₂.edgeSet.ncard) at hiso
  have hiso' : (excessSum a' + s') + s' + t' ≤ 2 * w_star + 2 + (U₂.card + H₂.edgeSet.ncard) := by
    rw [ha'_len, hK_card] at hiso; omega
  by_cases hB0 : B = ∅
  · have hCne : C.Nonempty := hBC_ne.elim (fun h => absurd h (by rw [hB0]; simp)) id
    have hsum := hdrop_C0 hB0
    change ∑ h ∈ Finset.Icc 1 D, layerW F h ≤
      D * Δ' + (excessSum a' + a'.length) + C.card * (a'.length - 1) + (D - C.card) * (b'.length - 1) at hsum
    rw [ha'_len, hb'_len] at hsum
    have har := tau_lt_B0_arith (Sa' := excessSum a' + s') hD (Finset.card_pos.mpr hCne) hC_le
      hs'_le hs'_pos ht'_le ht'_pos hW_le_ec htau_le_eH hiso'
    linarith only [hLF_sum, hsum, har, hG_lb]
  · have hBne : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr hB0
    have hca'2_le : countGe a' 2 ≤ s' := by rw [← ha'_len]; exact List.length_filter_le ..
    have hif_le : (if 2 ∈ B then s' else countGe a' 2) ≤ s' := by split_ifs <;> omega
    by_cases hD4 : 4 ≤ D
    · have hsum := hdrop_B1 hBne
      change ∑ h ∈ Finset.Icc 1 D, layerW F h + countGe a' D ≤
        D * Δ' + (excessSum a' + a'.length) + (if 2 ∈ B then a'.length else countGe a' 2) +
        C.card * (a'.length - 1) + (D - B.card - C.card) * (b'.length - 1) +
        B.card * (countGe b' 2 - 1) at hsum
      rw [ha'_len, hb'_len] at hsum
      have har := tau_lt_Bne_D4_arith (Sa' := excessSum a' + s') hD4 (Finset.card_pos.mpr hBne) hBC_le
        hs'_le hs'_pos ht'_le ht'_pos hcb'2_le_t' hcb'2_le_Wtop hW_econst htau_le_eH hiso'
      linarith only [hLF_sum, hsum, hif_le, har, hG_lb]
    · -- `D = 3`, `B.Nonempty`!
      have hD3 : D = 3 := by omega
      subst hD3
      by_cases hcb_le_k2 : countGe b' 2 ≤ U₂.card
      · -- `τ_H + countGe b' 2 ≤ 2 * U₂.card + e(H₂) ≤ e(H)`.
        have hsum := hdrop_B1 hBne
        change ∑ h ∈ Finset.Icc 1 3, layerW F h + countGe a' 3 ≤
          3 * Δ' + (excessSum a' + a'.length) + (if 2 ∈ B then a'.length else countGe a' 2) +
          C.card * (a'.length - 1) + (3 - B.card - C.card) * (b'.length - 1) +
          B.card * (countGe b' 2 - 1) at hsum
        rw [ha'_len, hb'_len] at hsum
        have hd1 : (3 - B.card - C.card) * (t' - 1) = (t' - 1) + (3 - B.card - C.card - 1) * (t' - 1) := by
          have heq : 3 - B.card - C.card = 1 + (3 - B.card - C.card - 1) := by omega
          conv_lhs => rw [heq, Nat.add_mul, one_mul]
        have hk1 : B.card * (countGe b' 2 - 1) = (countGe b' 2 - 1) + (B.card - 1) * (countGe b' 2 - 1) := by
          have heq : B.card = 1 + (B.card - 1) := by have := Finset.card_pos.mpr hBne; omega
          conv_lhs => rw [heq, Nat.add_mul, one_mul]
        have hrem_le : C.card * (s' - 1) + (3 - B.card - C.card - 1) * (t' - 1) + (B.card - 1) * (countGe b' 2 - 1) ≤ w_star - 1 := by
          have h1 : C.card + (3 - B.card - C.card - 1) + (B.card - 1) = 1 := by
            have := Finset.card_pos.mpr hBne; omega
          have h2 : C.card * (s' - 1) ≤ C.card * (w_star - 1) := Nat.mul_le_mul_left _ (by omega)
          have h3 : (3 - B.card - C.card - 1) * (t' - 1) ≤ (3 - B.card - C.card - 1) * (w_star - 1) := Nat.mul_le_mul_left _ (by omega)
          have h4 : (B.card - 1) * (countGe b' 2 - 1) ≤ (B.card - 1) * (w_star - 1) := Nat.mul_le_mul_left _ (by omega)
          have h5 : C.card * (w_star - 1) + (3 - B.card - C.card - 1) * (w_star - 1) + (B.card - 1) * (w_star - 1) = w_star - 1 := by
            calc _ = (C.card + (3 - B.card - C.card - 1) + (B.card - 1)) * (w_star - 1) := by ring
              _ = w_star - 1 := by rw [h1, one_mul]
          omega
        have ht_sub : (t' - 1) + 1 = t' := Nat.sub_add_cancel ht'_pos
        have hw_sub : (w_star - 1) + 1 = w_star := Nat.sub_add_cancel (by omega)
        have hcb_tau : U₂.card + H₂.edgeSet.ncard + (countGe b' 2 - 1) ≤ H.edgeSet.ncard := by
          have h1 : countGe b' 2 - 1 ≤ U₂.card := le_trans (Nat.sub_le _ 1) hcb_le_k2
          linarith only [hU₂_e', h1]
        linarith only [hLF_sum, hsum, hif_le, hd1, hk1, hrem_le, ht_sub, hw_sub, hcb_tau, hiso', hW_le_ec, hG_lb]
      · -- `U₂.card < countGe b' 2`: split `C.Nonempty` (`B = {2}, C = {3}`) vs `C = ∅`!
        have hk2_lt : U₂.card < countGe b' 2 := by omega
        by_cases hCne : C.Nonempty
        · -- `B = {2}, C = {3}`: twice the isolation bound plus its degree-two variant.
          have hiso2 := vertex_isolation_bound_with_U_deg2 ha_v hb_v hArr_ab hK_mem hKs₁_sub (X := X) (U₂ := U₂)
            hU₂_deg hk2_lt (by change countGe b' 2 - 1 - U₂.card ≤ K_star.card; omega)
          change excessSum a' + 2 * a'.length + countGe b' 2 ≤ K_star.card + 1 + U₂.card at hiso2
          have hB1 : B.card = 1 := by have := Finset.card_pos.mpr hBne; have := Finset.card_pos.mpr hCne; omega
          have hC1 : C.card = 1 := by have := Finset.card_pos.mpr hCne; omega
          have hsum := hdrop_B1 hBne
          change ∑ h ∈ Finset.Icc 1 3, layerW F h + countGe a' 3 ≤
            3 * Δ' + (excessSum a' + a'.length) + (if 2 ∈ B then a'.length else countGe a' 2) +
            C.card * (a'.length - 1) + (3 - B.card - C.card) * (b'.length - 1) +
            B.card * (countGe b' 2 - 1) at hsum
          rw [ha'_len, hb'_len, hB1, hC1] at hsum
          simp only [Nat.reduceSub, one_mul] at hsum
          have hs_sub : (s' - 1) + 1 = s' := Nat.sub_add_cancel hs'_pos
          have ht_sub : (t' - 1) + 1 = t' := Nat.sub_add_cancel ht'_pos
          have hcb_sub : (countGe b' 2 - 1) + 1 = countGe b' 2 := Nat.sub_add_cancel (by omega)
          have hiso2' : excessSum a' + 2 * s' + countGe b' 2 ≤ 2 * w_star + 2 + U₂.card := by
            rw [ha'_len, hK_card] at hiso2; omega
          linarith only [hLF_sum, hsum, hif_le, hs_sub, ht_sub, hcb_sub, hiso', hiso2', hU₂_e', hcb'2_le_Wtop, hW_econst, hG_lb]
        · -- `C = ∅`, `D = 3`, `B ⊆ {2, 3}`: use vertex isolation on `V_R \ U`.
          have hC0 : C = ∅ := Finset.not_nonempty_iff_eq_empty.mp hCne
          obtain ⟨hgiso, hgiso2⟩ := global_vertex_isolation_VR ha_v hb_v hArr_ab hdisj hK_mem hKs₁_sub (X := X) (U₂ := U₂)
          set V_R := (Ks₁.biUnion id) ∪ K_star
          have hVR_card : V_R.card = 2 * W₁ + 2 * w_star + Ks₁.card + 1 := by
            have hKs_disj_tf : ∀ K₁ ∈ Ks.toFinset, ∀ K₂ ∈ Ks.toFinset, K₁ ≠ K₂ → Disjoint K₁ K₂ := by
              intro K₁ h1 K₂ h2 hne
              rcases List.getElem_of_mem (List.mem_toFinset.mp h1) with ⟨i, hi, rfl⟩
              rcases List.getElem_of_mem (List.mem_toFinset.mp h2) with ⟨j, hj, rfl⟩
              rcases lt_trichotomy i j with hlt | rfl | hgt
              · exact List.pairwise_iff_getElem.mp hdisj i j hi hj hlt
              · exact absurd rfl hne
              · exact (List.pairwise_iff_getElem.mp hdisj j i hj hi hgt).symm
            have hdisj1 : (Ks₁ : Set (Finset (Fin N))).PairwiseDisjoint id := fun K1 h1 K2 h2 hne =>
              hKs_disj_tf K1 (Finset.mem_of_mem_erase (hKs₁_sub h1)) K2 (Finset.mem_of_mem_erase (hKs₁_sub h2)) hne
            have hdisjK : Disjoint (Ks₁.biUnion id) K_star := Finset.disjoint_left.mpr (fun v hv1 hvK => by
              rcases Finset.mem_biUnion.mp hv1 with ⟨K, hK, hvK'⟩
              exact Finset.disjoint_left.mp (hKs_disj_tf K (Finset.mem_of_mem_erase (hKs₁_sub hK)) K_star
                (List.mem_toFinset.mpr hK_mem) (Finset.ne_of_mem_erase (hKs₁_sub hK))) hvK' hvK)
            rw [Finset.card_union_of_disjoint hdisjK, Finset.card_biUnion hdisj1]; simp only [id_eq]
            have hsum1 : ∑ K ∈ Ks₁, K.card = 2 * W₁ + Ks₁.card := by
              have h1 : ∑ K ∈ Ks₁, K.card = ∑ K ∈ Ks₁, (2 * (K.card / 2) + 1) :=
                Finset.sum_congr rfl (fun K hK => by
                  rcases (hcomp K (List.mem_toFinset.mp (Finset.mem_of_mem_erase (hKs₁_sub hK)))).hodd with ⟨w, hw⟩; omega)
              rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul, mul_one]
            omega
          have hg1 : excessSum a_top + 2 * s + t' ≤ 2 * W₁ + 2 * w_star + Ks₁.card + 2 + (U₂.card + H₂.edgeSet.ncard) := by
            have h1 := hgiso htau_lt (by change t' - 1 - (U₂.card + H₂.edgeSet.ncard) ≤ K_star.card; omega)
            change excessSum a_top + 2 * s + t' ≤ V_R.card + 1 + (U₂.card + H₂.edgeSet.ncard) at h1; omega
          have hg2 : excessSum a_top + 2 * s + countGe b' 2 ≤ 2 * W₁ + 2 * w_star + Ks₁.card + 2 + U₂.card := by
            have h1 := hgiso2 hU₂_deg hk2_lt (by change countGe b' 2 - 1 - U₂.card ≤ K_star.card; omega)
            change excessSum a_top + 2 * s + countGe b' 2 ≤ V_R.card + 1 + U₂.card at h1; omega
          have hec_eq : e_const = Ks₁.card + Ks₂.card + 1 := by
            have h1 : e_const = Ks.length := by
              dsimp only [e_const]
              rw [show Ks.map (fun K => (3 - bdryDef G 3 K) / 2) = Ks.map (fun _ => 1) from
                    List.map_congr_left (fun K hK => by have := (hcomp K hK).hb_le; have := (hcomp K hK).hb_par; omega)]
              simp
            have h2 := Finset.card_sdiff_add_card_eq_card hKs₁_sub
            have h3 := Finset.card_erase_of_mem (List.mem_toFinset.mpr hK_mem)
            rw [List.toFinset_card_of_nodup hnd] at h3
            have h4 : 1 ≤ Ks.length := List.length_pos_of_mem hK_mem
            dsimp only [Ks₂]; omega
          have h2Ks1 : 2 * Ks₁.card ≤ W₁ := by
            calc 2 * Ks₁.card = ∑ _K ∈ Ks₁, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
              _ ≤ ∑ K ∈ Ks₁, K.card / 2 := Finset.sum_le_sum (fun K hK => by
                  have hKm := List.mem_toFinset.mp (Finset.mem_of_mem_erase (hKs₁_sub hK))
                  have := (hcomp K hKm).hge; rcases (hcomp K hKm).hodd with ⟨w, hw⟩; omega)
          have h2Ks2 : 2 * Ks₂.card ≤ W₂ := by
            calc 2 * Ks₂.card = ∑ _K ∈ Ks₂, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
              _ ≤ ∑ K ∈ Ks₂, K.card / 2 := Finset.sum_le_sum (fun K hK => by
                  have hKm := List.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.sdiff_subset hK))
                  have := (hcomp K hKm).hge; rcases (hcomp K hKm).hodd with ⟨w, hw⟩; omega)
          have hglob_B1 := (sum_layerW_k0_global (by omega) ha_v hb_v ha_le_D hW1_eq hB_sub hC_sub hBC_disj hWh_A hWh_B hWh_C).2 hBne
          rw [hC0] at hglob_B1
          simp only [Finset.card_empty, zero_mul, add_zero, Nat.sub_zero] at hglob_B1
          change ∑ h ∈ Finset.Icc 1 3, layerW F h + countGe a_top 3 ≤
            (excessSum a_top + s) + (if 2 ∈ B then s else countGe a_top 2) +
            (3 - B.card) * (t - 1) + B.card * (countGe b_top 2 - 1) at hglob_B1
          have hca2_le : countGe a_top 2 ≤ s := List.length_filter_le ..
          have hif_le_g : (if 2 ∈ B then s else countGe a_top 2) ≤ s := by split_ifs <;> omega
          have hcb2_sub : countGe b' 2 + W₂ + X.card = countGe b_top 2 := by omega
          have ht_eq : t = W₂ + X.card + t' := by omega
          have hB_le2 : B.card ≤ 2 := by omega
          have hB_ge1 : 1 ≤ B.card := Finset.card_pos.mpr hBne
          rcases Nat.le_succ_iff.mp (show B.card ≤ 1 + 1 by omega) with hB1 | hB2
          · have hB1' : B.card = 1 := by omega
            rw [hB1'] at hglob_B1; simp only [Nat.reduceSub, one_mul] at hglob_B1
            have ht1 : (t - 1) + 1 = t := Nat.sub_add_cancel (isValidSeq_length_pos hb_v)
            have hcb1 : (countGe b_top 2 - 1) + 1 = countGe b_top 2 := Nat.sub_add_cancel hcb2_pos
            have hΔ'_eq : Δ' = W₁ + W₂ + X.card := rfl
            linarith only [hLF_sum, hglob_B1, hif_le_g, hcaD_pos, ht1, hcb1, ht_eq, hcb2_sub, hcb2_le_Wtop,
              hg1, hU₂_e', ht'_le, hec_eq, h2Ks1, h2Ks2, hW_econst, hΔ'_eq, hG_lb]
          · rw [hB2, show 3 - 2 = 1 by decide, one_mul] at hglob_B1
            have ht1 : (t - 1) + 1 = t := Nat.sub_add_cancel (isValidSeq_length_pos hb_v)
            have hcb1 : (countGe b_top 2 - 1) + 1 = countGe b_top 2 := Nat.sub_add_cancel hcb2_pos
            have hΔ'_eq : Δ' = W₁ + W₂ + X.card := rfl
            linarith only [hLF_sum, hglob_B1, hif_le_g, hcaD_pos, ht1, hcb1, ht_eq, hcb2_sub, hcb2_le_Wtop,
              hg2, hU₂_e', ht'_le, hec_eq, h2Ks1, h2Ks2, hW_econst, hΔ'_eq, hG_lb]

private lemma highdeg_Bne_D4_arith {D k m s' t' cb2 Wtop w_star e_const eH eHR Sa' : ℕ}
    (hD : 4 ≤ D) (hk : 1 ≤ k) (hkm : k + m ≤ D - 1)
    (hnot_full : ¬ (k = 1 ∧ m = D - 2))
    (hs' : s' ≤ w_star) (ht' : t' ≤ w_star) (ht'_pos : 1 ≤ t')
    (hcb2_t' : cb2 ≤ t') (hcb2_W : cb2 ≤ Wtop)
    (hW_ec : D * Wtop ≤ 2 * e_const)
    (hSa' : Sa' ≤ 2 * w_star + eHR) (heH : 2 * (t' - 1) + eHR ≤ eH) :
    Sa' + s' + m * (s' - 1) + (D - k - m) * (t' - 1) + k * (cb2 - 1) + Wtop ≤
      D * w_star + e_const + eH := by
  have h2W : 2 * Wtop ≤ e_const := by
    have : 4 * Wtop ≤ D * Wtop := Nat.mul_le_mul_right _ hD; omega
  have h1 : m * (s' - 1) ≤ m * w_star := Nat.mul_le_mul_left _ (by omega)
  by_cases hd2 : 2 ≤ D - k - m
  · have hd_sp : (D - k - m) * (t' - 1) = 2 * (t' - 1) + (D - k - m - 2) * (t' - 1) := by
      have heq : D - k - m = 2 + (D - k - m - 2) := by omega
      conv_lhs => rw [heq, Nat.add_mul]
    have hk_sp : k * (cb2 - 1) = (cb2 - 1) + (k - 1) * (cb2 - 1) := by
      have heq : k = 1 + (k - 1) := by omega
      conv_lhs => rw [heq, Nat.add_mul, one_mul]
    have h2 : (D - k - m - 2) * (t' - 1) ≤ (D - k - m - 2) * w_star := Nat.mul_le_mul_left _ (by omega)
    have h3 : (k - 1) * (cb2 - 1) ≤ (k - 1) * w_star := Nat.mul_le_mul_left _ (by omega)
    have hwD : 2 * w_star + w_star + m * w_star + (D - k - m - 2) * w_star + (k - 1) * w_star = D * w_star := by
      have heq : 2 + 1 + m + (D - k - m - 2) + (k - 1) = D := by omega
      calc _ = (2 + 1 + m + (D - k - m - 2) + (k - 1)) * w_star := by ring
        _ = D * w_star := by rw [heq]
    have hcb_le : cb2 - 1 ≤ Wtop := by omega
    linarith only [hd_sp, hk_sp, h1, h2, h3, hwD, hSa', hs', heH, hcb_le, h2W]
  · have hk2 : 2 ≤ k := by omega
    have hd1 : D - k - m = 1 := by omega
    rw [hd1, one_mul]
    have hk_sp : k * (cb2 - 1) = (cb2 - 1) + (cb2 - 1) + (k - 2) * (cb2 - 1) := by
      have heq : k = 1 + 1 + (k - 2) := by omega
      conv_lhs => rw [heq, Nat.add_mul, Nat.add_mul, one_mul]
    have h3 : (k - 2) * (cb2 - 1) ≤ (k - 2) * w_star := Nat.mul_le_mul_left _ (by omega)
    have hwD : 2 * w_star + w_star + m * w_star + (k - 2) * w_star = D * w_star := by
      have heq : 2 + 1 + m + (k - 2) = D := by omega
      calc _ = (2 + 1 + m + (k - 2)) * w_star := by ring
        _ = D * w_star := by rw [heq]
    have hcb_le_t : cb2 - 1 ≤ t' - 1 := by omega
    have hcb_le_W : cb2 - 1 ≤ Wtop := by omega
    linarith only [hk_sp, h1, h3, hwD, hSa', hs', heH, hcb_le_t, hcb_le_W, h2W]

/-- Part B-2a (`d_B^* ≥ 2`, `U_B.card = t' - 1`): closes ALL `D ≥ 3, B.Nonempty ∨ C.Nonempty`! -/
private theorem caseI_k0_highdeg {N D : ℕ} (hD : 3 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ}
    {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (a_top b_top : List ℕ) (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    (Ks : List (Finset (Fin N))) (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (X : Finset (Fin N))
    (K_star : Finset (Fin N)) (hK_mem : K_star ∈ Ks)
    (Ks₁ : Finset (Finset (Fin N)))
    (B C : Finset ℕ) (hB_sub : B ⊆ Finset.Icc 2 D) (hC_sub : C ⊆ Finset.Icc 3 D)
    (hBC_disj : Disjoint B C)
    (hWh_A : ∀ h ∈ (Finset.Icc 2 D) \ (B ∪ C), layerW (shiftFam n m d S 0) h ≤ countGe a_top h + b_top.length - 1)
    (hWh_B : ∀ h ∈ B, layerW (shiftFam n m d S 0) h ≤ countGe a_top (h - 1) + countGe b_top 2 - 1)
    (hWh_C : ∀ h ∈ C, layerW (shiftFam n m d S 0) h ≤ a_top.length - 1)
    (hW_econst : D * layerW (shiftFam n m d S 0) (D + 1) ≤ 2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    (hG_lb : D * ((∑ K ∈ Ks₁, K.card / 2) + (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card) +
      D * (K_star.card / 2) + (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum +
      (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤ G.edgeSet.ncard)
    (hW1_lt_s : ∑ K ∈ Ks₁, K.card / 2 < a_top.length)
    (hW2r_lt_t : (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card < b_top.length)
    (hs'_le : a_top.length - ∑ K ∈ Ks₁, K.card / 2 ≤ K_star.card / 2)
    (ht'_le : b_top.length - ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card) ≤ K_star.card / 2)
    (U_B : Finset (Fin N))
    (hUB_card : U_B.card = b_top.length - ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card) - 1)
    (hUB_e : 2 * U_B.card + (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) U_B).edgeSet.ncard ≤
      (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  set F := shiftFam n m d S 0
  set e_const := (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  set H_R := deleteVertsEdges H U_B
  set w_star := K_star.card / 2
  set W₁ := ∑ K ∈ Ks₁, K.card / 2
  set Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
  set W₂ := ∑ K ∈ Ks₂, K.card / 2
  set Δ' := W₁ + W₂ + X.card
  set s := a_top.length
  set t := b_top.length
  set s' := s - W₁
  set t' := t - (W₂ + X.card)
  set a' := a_top.drop W₁
  set b' := b_top.drop (W₂ + X.card)
  have hF_val := isValidFam_shiftFam hn hm d S 0
  have ha_v : IsValidSeq a_top := (hF_val _ hmem).1
  have hb_v : IsValidSeq b_top := (hF_val _ hmem).2
  have hArr_ab := hG (a_top, b_top) hmem
  have ha'_len : a'.length = s' := List.length_drop
  have hb'_len : b'.length = t' := List.length_drop
  have ht'_pos : 1 ≤ t' := by omega
  have hK_card : K_star.card = 2 * w_star + 1 := by rcases (hcomp K_star hK_mem).hodd with ⟨w, hw⟩; omega
  have ha_le_D : ∀ i : Fin a_top.length, a_top[i] ≤ D := fun i => by
    have h1 : a_top[i] ≤ a_top[0]'(isValidSeq_length_pos ha_v) :=
      isValidSeq_antitone ha_v (show (⟨0, isValidSeq_length_pos ha_v⟩ : Fin a_top.length) ≤ i from Fin.mk_le_mk.mpr (Nat.zero_le _))
    omega
  have hLF_sum : targetLFam F = (∑ h ∈ Finset.Icc 1 D, layerW F h) + layerW F (D + 1) := by
    rw [targetLFam_eq_sum_layerW_D hF_val hell,
        show Finset.Icc 1 (D + 1) = insert (D + 1) (Finset.Icc 1 D) by ext x; simp; omega,
        Finset.sum_insert (by simp), add_comm]
  have hW_le_ec : layerW F (D + 1) ≤ e_const := by
    have : 3 * layerW F (D + 1) ≤ D * layerW F (D + 1) := Nat.mul_le_mul_right _ hD; omega
  obtain ⟨hW1_eq, _, _, hWtop_ge⟩ := shiftFam_layerW_upper_k0 hD hn hm hS hmem haD hb2
  change layerW F 1 = s + t - 1 at hW1_eq
  change countGe a_top D + countGe b_top 2 - 1 ≤ layerW F (D + 1) at hWtop_ge
  have hcaD_pos : 1 ≤ countGe a_top D :=
    Nat.succ_le_of_lt ((getElem_ge_iff_lt_countGe ha_v.2.2 (isValidSeq_length_pos ha_v) D).mp (le_of_eq haD.symm))
  have hcb2_pos : 1 ≤ countGe b_top 2 :=
    Nat.succ_le_of_lt ((getElem_ge_iff_lt_countGe hb_v.2.2 (isValidSeq_length_pos hb_v) 2).mp (le_of_eq hb2.symm))
  have hcb2_le_Wtop : countGe b_top 2 ≤ layerW F (D + 1) := by omega
  have hcb'2_eq : countGe b' 2 = countGe b_top 2 - (W₂ + X.card) := ns_countGe_drop_antitone hb_v.2.2 (W₂ + X.card) 2
  have hcb'2_le_t' : countGe b' 2 ≤ t' := by rw [← hb'_len]; exact List.length_filter_le ..
  have hcb'2_le_Wtop : countGe b' 2 ≤ layerW F (D + 1) := by omega
  have hC_le : C.card ≤ D - 2 := by have := Finset.card_le_card hC_sub; rw [Nat.card_Icc] at this; omega
  have hBC_le : B.card + C.card ≤ D - 1 := by
    have h1 := Finset.card_le_card (Finset.union_subset hB_sub (fun h hh => by
      have := Finset.mem_Icc.mp (hC_sub hh); exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩))
    rw [Finset.card_union_of_disjoint hBC_disj, Nat.card_Icc] at h1; omega
  have heH_HR : 2 * (t' - 1) + H_R.edgeSet.ncard ≤ H.edgeSet.ncard := by omega
  -- Color `E(Ks₂) ∪ Inc(X ∪ U_B)` Blue (`≤ t - 1` stars → NO Blue `b_top`), forcing `cA : (starForestL a_top).Copy R`!
  let R : SimpleGraph (Fin N) :=
    { Adj := fun x y => G.Adj x y ∧
        ((∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K) ∨ (x ∈ K_star ∧ y ∈ K_star) ∨ H_R.Adj x y)
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.elim (fun ⟨K, hKm, hx, hy⟩ => Or.inl ⟨K, hKm, hy, hx⟩)
        (fun h => h.elim (fun ⟨hx, hy⟩ => Or.inr (Or.inl ⟨hy, hx⟩)) (fun hH => Or.inr (Or.inr hH.symm)))⟩⟩
      loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
  have hcA_ex : starForestL a_top ⊑ R := by
    rcases hArr_ab R (fun _ _ h => h.1) with hred | hblue
    · exact hred
    · exfalso; obtain ⟨cB⟩ := hblue
      have hB_cov : ∀ x y, (G \ R).Adj x y →
          (∃ K ∈ Ks₂, x ∈ K ∧ y ∈ K) ∨ x ∈ X ∨ y ∈ X ∨ x ∈ U_B ∨ y ∈ U_B ∨ (⊥ : SimpleGraph (Fin N)).Adj x y := by
        intro x y ⟨hGxy, hnotR⟩
        by_cases hexK : ∃ K ∈ Ks, x ∈ K ∧ y ∈ K
        · obtain ⟨K, hKm, hxK, hyK⟩ := hexK
          by_cases hEq : K = K_star
          · exact absurd ⟨hGxy, Or.inr (Or.inl ⟨hEq ▸ hxK, hEq ▸ hyK⟩)⟩ hnotR
          · by_cases h1 : K ∈ Ks₁
            · exact absurd ⟨hGxy, Or.inl ⟨K, h1, hxK, hyK⟩⟩ hnotR
            · exact Or.inl ⟨K, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hEq, List.mem_toFinset.mpr hKm⟩, h1⟩, hxK, hyK⟩
        · have hGrem : (delIntEdgesList G Ks).Adj x y := by
            by_contra hn
            exact hexK (adj_sdiff_delIntEdgesList (G := G) (Ks := Ks) ⟨hGxy, hn⟩).2
          by_cases hxX : x ∈ X; · exact Or.inr (Or.inl hxX)
          by_cases hyX : y ∈ X; · exact Or.inr (Or.inr (Or.inl hyX))
          by_cases hxU : x ∈ U_B; · exact Or.inr (Or.inr (Or.inr (Or.inl hxU)))
          by_cases hyU : y ∈ U_B; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hyU))))
          exact absurd ⟨hGxy, Or.inr (Or.inr ⟨⟨hGrem, hxX, hyX⟩, hxU, hyU⟩)⟩ hnotR
      have hle := blue_starForest_le_starCover (Ks₂ := Ks₂) (X := X) (U₂ := U_B) (H₂ := ⊥) hb_v hB_cov cB
      simp only [SimpleGraph.edgeSet_bot, Set.ncard_empty, add_zero] at hle; omega
  obtain ⟨cA⟩ := hcA_ex
  have hRed_Sa' : excessSum a' + s' ≤ 2 * w_star + H_R.edgeSet.ncard := by
    have h1 := (red_Kstar_HR_edge_bounds (R := R) (H_R := H_R) (Ks₁ := Ks₁) (K_star := K_star) (fun _ _ h => h.2) ha_v cA).1
    change excessSum a' + a'.length ≤ 2 * w_star + H_R.edgeSet.ncard at h1; rw [ha'_len] at h1; exact h1
  have hRed_p2 : excessSum a' + 2 * s' ≤ 2 * w_star + 1 + 2 * H_R.edgeSet.ncard := by
    have h1 := (red_Kstar_HR_extra_bounds (R := R) (H_R := H_R) (Ks₁ := Ks₁) (K_star := K_star) (fun _ _ h => h.2) ha_v cA).1
    change excessSum a' + 2 * a'.length ≤ K_star.card + 2 * H_R.edgeSet.ncard at h1; rw [ha'_len, hK_card] at h1; exact h1
  obtain ⟨hdrop_C0, hdrop_B1⟩ := sum_layerW_k0_drop hD ha_v hb_v ha_le_D hW1_lt_s hW2r_lt_t hW1_eq hB_sub hC_sub hBC_disj hWh_A hWh_B hWh_C
  -- Case 1: `B = ∅` (`C ≠ ∅`).
  by_cases hB0 : B = ∅
  · have hsum := hdrop_C0 hB0
    change ∑ h ∈ Finset.Icc 1 D, layerW F h ≤
      D * Δ' + (excessSum a' + a'.length) + C.card * (a'.length - 1) + (D - C.card) * (b'.length - 1) at hsum
    rw [ha'_len, hb'_len] at hsum
    have hd_sp : (D - C.card) * (t' - 1) = 2 * (t' - 1) + (D - C.card - 2) * (t' - 1) := by
      have heq : D - C.card = 2 + (D - C.card - 2) := by omega
      conv_lhs => rw [heq, Nat.add_mul]
    have h1 : C.card * (s' - 1) ≤ C.card * w_star := Nat.mul_le_mul_left _ (by omega)
    have h2 : (D - C.card - 2) * (t' - 1) ≤ (D - C.card - 2) * w_star := Nat.mul_le_mul_left _ (by omega)
    have hwD : 2 * w_star + C.card * w_star + (D - C.card - 2) * w_star = D * w_star := by
      have heq : 2 + C.card + (D - C.card - 2) = D := by omega
      calc _ = (2 + C.card + (D - C.card - 2)) * w_star := by ring
        _ = D * w_star := by rw [heq]
    linarith only [hLF_sum, hsum, hd_sp, h1, h2, hwD, hRed_Sa', heH_HR, hW_le_ec, hG_lb]
  have hBne : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr hB0
  -- Case 2: `B.card = 1 ∧ C.card = D - 2` (`B = {2}, C = {3..D}`).
  by_cases hfull_BC : B.card = 1 ∧ C.card = D - 2
  · rcases hfull_BC with ⟨hB1, hCm⟩
    have hCeq : C = Finset.Icc 3 D := Finset.eq_of_subset_of_card_le hC_sub (by rw [Nat.card_Icc]; omega)
    have h2B : 2 ∈ B := by
      obtain ⟨b0, hb0⟩ := hBne
      have hnotC : b0 ∉ C := Finset.disjoint_left.mp hBC_disj hb0
      have hb0_I := Finset.mem_Icc.mp (hB_sub hb0)
      have heq : b0 = 2 := by by_contra hne; exact hnotC (by rw [hCeq]; exact Finset.mem_Icc.mpr ⟨by omega, hb0_I.2⟩)
      exact heq ▸ hb0
    have hsp : Finset.Icc 1 D = insert 1 (insert 2 (Finset.Icc 3 D)) := by ext x; simp; omega
    have hsum_full : ∑ h ∈ Finset.Icc 1 D, layerW F h + D ≤ D * s + t + countGe b_top 2 := by
      rw [hsp, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      have hW2_b := hWh_B 2 h2B; simp only [Nat.reduceSub] at hW2_b; rw [ns_countGe_one_eq_length ha_v] at hW2_b
      have hsumC : ∑ h ∈ Finset.Icc 3 D, layerW F h ≤ (D - 2) * (s - 1) := by
        calc ∑ h ∈ Finset.Icc 3 D, layerW F h ≤ ∑ _h ∈ Finset.Icc 3 D, (s - 1) :=
              Finset.sum_le_sum (fun h hh => hWh_C h (hCeq ▸ hh))
          _ = (D - 2) * (s - 1) := by rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]; simp
      have hmul_s : D * s = s + s + (D - 2) * s := by
        have heq : D = 1 + 1 + (D - 2) := by omega
        conv_lhs => rw [heq, Nat.add_mul, Nat.add_mul, one_mul]
      have hsub_s : (D - 2) * (s - 1) + (D - 2) = (D - 2) * s := by
        calc (D - 2) * (s - 1) + (D - 2) = (D - 2) * ((s - 1) + 1) := by rw [Nat.mul_add, mul_one]
          _ = (D - 2) * s := by rw [Nat.sub_add_cancel (by omega)]
      change layerW F 2 ≤ s + countGe b_top 2 - 1 at hW2_b
      have hW1_sub : layerW F 1 + 1 = s + t := by omega
      have hW2_sub : layerW F 2 + 1 ≤ s + countGe b_top 2 := by omega
      have hD2 : (D - 2) + 2 = D := by omega
      linarith only [hW1_sub, hW2_sub, hsumC, hmul_s, hsub_s, hD2]
    have hcb2_dr := countGe_le_add_drop hb_v.2.2 (W₂ + X.card) 2
    change countGe b_top 2 ≤ W₂ + X.card + countGe b' 2 at hcb2_dr
    have hmul_D : D * s ≤ D * W₁ + D * w_star := by
      calc D * s = D * (W₁ + s') := by congr 1; omega
        _ = D * W₁ + D * s' := Nat.mul_add ..
        _ ≤ D * W₁ + D * w_star := Nat.add_le_add_left (Nat.mul_le_mul_left D hs'_le) _
    have hmul_W2r : 2 * (W₂ + X.card) ≤ D * (W₂ + X.card) := Nat.mul_le_mul_right _ (by omega)
    have hDΔ : D * Δ' = D * W₁ + D * (W₂ + X.card) := by
      have heq : Δ' = W₁ + (W₂ + X.card) := by omega
      rw [heq, Nat.mul_add]
    have hsub_t' : (t' - 1) + 1 = t' := Nat.sub_add_cancel ht'_pos
    have ht_eq : t = W₂ + X.card + t' := by omega
    linarith only [hLF_sum, hsum_full, hcb2_dr, hcb'2_le_t', hmul_D, hmul_W2r, hDΔ, hsub_t', ht_eq, hW_le_ec, heH_HR, hG_lb, hD]
  -- Case 3: `D ≥ 4` (not `k = 1, m = D - 2`)!
  have hca'2_le : countGe a' 2 ≤ s' := by rw [← ha'_len]; exact List.length_filter_le ..
  have hif_le : (if 2 ∈ B then s' else countGe a' 2) ≤ s' := by split_ifs <;> omega
  by_cases hD4 : 4 ≤ D
  · have hsum := hdrop_B1 hBne
    change ∑ h ∈ Finset.Icc 1 D, layerW F h + countGe a' D ≤
      D * Δ' + (excessSum a' + a'.length) + (if 2 ∈ B then a'.length else countGe a' 2) +
      C.card * (a'.length - 1) + (D - B.card - C.card) * (b'.length - 1) +
      B.card * (countGe b' 2 - 1) at hsum
    rw [ha'_len, hb'_len] at hsum
    have har := highdeg_Bne_D4_arith (Sa' := excessSum a' + s') hD4 (Finset.card_pos.mpr hBne) hBC_le hfull_BC
      hs'_le ht'_le ht'_pos hcb'2_le_t' hcb'2_le_Wtop hW_econst hRed_Sa' heH_HR
    linarith only [hLF_sum, hsum, hif_le, har, hG_lb]
  -- Case 4: `D = 3`, `B ≠ ∅`, `C = ∅`: average the `3 w*` bound and `hRed_p2`.
  have hD3 : D = 3 := by omega
  subst hD3
  have hC0 : C = ∅ := by
    by_contra hne; have hC1 : C.card = 1 := by have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne); omega
    have hB1 : B.card = 1 := by have := Finset.card_pos.mpr hBne; omega
    exact hfull_BC ⟨hB1, hC1⟩
  have hsum := hdrop_B1 hBne
  change ∑ h ∈ Finset.Icc 1 3, layerW F h + countGe a' 3 ≤
    3 * Δ' + (excessSum a' + a'.length) + (if 2 ∈ B then a'.length else countGe a' 2) +
    C.card * (a'.length - 1) + (3 - B.card - C.card) * (b'.length - 1) +
    B.card * (countGe b' 2 - 1) at hsum
  rw [ha'_len, hb'_len, hC0] at hsum
  simp only [Finset.card_empty, zero_mul, add_zero, Nat.sub_zero] at hsum
  -- Observe `(excessSum a' - countGe a' 3) + 2 s' ≤ 3 w*` AND `≤ excessSum a' + 2 s' ≤ 2 w* + 1 + 2 e(H_R)`!
  have ha'_v : IsValidSeq a' := isValidSeq_drop ha_v W₁ hW1_lt_s
  have ha'_le3 : ∀ i : Fin a'.length, a'[i] ≤ 3 := fun i => by
    have hi' : W₁ + i.val < a_top.length := by have hlt := i.isLt; simp only [ha'_len] at hlt; omega
    have hget : a'[i.val]'(i.isLt) = a_top[W₁ + i.val]'hi' := List.getElem_drop
    change a'[i.val]'(i.isLt) ≤ 3; rw [hget]; exact ha_le_D ⟨W₁ + i.val, hi'⟩
  have hSa'_eq : excessSum a' = countGe a' 2 + countGe a' 3 := by
    have h1 := sum_countGe_eq_excessSum_add_len ha'_v ha'_le3
    have hcg1' : countGe a' 1 = s' := by rw [← ha'_len]; exact ns_countGe_one_eq_length ha'_v
    rw [show Finset.Icc 1 3 = {1, 2, 3} by decide] at h1
    simp [Finset.sum_insert, Finset.sum_singleton, hcg1'] at h1; omega
  have hB12 : B.card = 1 ∨ B.card = 2 := by have := Finset.card_pos.mpr hBne; omega
  have htb_le : (3 - B.card) * (t' - 1) + B.card * (countGe b' 2 - 1) ≤ 2 * (t' - 1) + (countGe b' 2 - 1) := by
    rcases hB12 with h1 | h2
    · rw [h1]; simp only [Nat.reduceSub, one_mul]; exact le_rfl
    · rw [h2]; simp only [Nat.reduceSub, one_mul]; omega
  have h2a_le : 2 * (countGe a' 2 + 2 * s') ≤ 5 * w_star + 1 + 2 * H_R.edgeSet.ncard := by
    linarith only [hca'2_le, hs'_le, hSa'_eq, hRed_p2]
  have hcb_w : countGe b' 2 ≤ w_star := le_trans hcb'2_le_t' ht'_le
  by_cases hcb : 1 ≤ countGe b' 2
  · have hcb_sub : (countGe b' 2 - 1) + 1 = countGe b' 2 := Nat.sub_add_cancel hcb
    linarith only [hLF_sum, hsum, hif_le, hSa'_eq, htb_le, h2a_le, hcb_sub, hcb_w, hcb'2_le_Wtop, hW_econst, heH_HR, hG_lb]
  · have hcb0 : countGe b' 2 - 1 = 0 := by omega
    rw [hcb0] at htb_le hsum
    have hw_ge1 : 1 ≤ w_star := by omega
    linarith only [hLF_sum, hsum, hif_le, hSa'_eq, htb_le, h2a_le, hW_le_ec, heH_HR, hG_lb, hw_ge1]

/-- **Gap 3 Case I (`k = 0`) Unconditional Closure**:
For any `D ≥ 3` and `F = shiftFam n m d S 0` with `ellFam F 2 = D + 1`, if `(G, F)` is in
Gap 3 Case I (i.e., `s - 1 ∉ achievableSet Ks X` when `Δ < W_1(F)`), then `targetLFam F ≤ e(G)`! -/
theorem gap3_caseI_k0 {N D : ℕ} (hD : 3 ≤ D) {G : SimpleGraph (Fin N)}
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
    (hW_tau : layerW (shiftFam n m d S 0) (D + 1) ≤ tauAB G 1 (D - 1))
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (hnuK : ∀ K ∈ Ks, matchingNum (inducedOn G K) = (K.card - 1) / 2)
    (he_del : G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard)
    (he_tau : D * tauAB G 1 (D - 1) ≤ 2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    (X : Finset (Fin N))
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (hno_hit : ∀ y ∈ achievableSet Ks X, y < a_top.length →
      ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) - y < b_top.length → False) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  set F := shiftFam n m d S 0
  set w_tot := (Ks.map (fun K => (K.card - 1) / 2)).sum
  set e_const := (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum
  set Δ := w_tot + X.card
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  have hF_val := isValidFam_shiftFam hn hm d S 0
  have ha_v : IsValidSeq a_top := (hF_val _ hmem).1
  have hb_v : IsValidSeq b_top := (hF_val _ hmem).2
  have hW_econst : D * layerW F (D + 1) ≤ 2 * e_const := le_trans (Nat.mul_le_mul_left D hW_tau) he_tau
  have hW_le_ec : layerW F (D + 1) ≤ e_const := by
    have : 3 * layerW F (D + 1) ≤ D * layerW F (D + 1) := Nat.mul_le_mul_right _ hD; omega
  have hLF_sum : targetLFam F = (∑ h ∈ Finset.Icc 1 D, layerW F h) + layerW F (D + 1) := by
    rw [targetLFam_eq_sum_layerW_D hF_val hell,
        show Finset.Icc 1 (D + 1) = insert (D + 1) (Finset.Icc 1 D) by ext x; simp; omega,
        Finset.sum_insert (by simp), add_comm]
  have hG_lb0 : D * Δ + e_const + H.edgeSet.ncard ≤ G.edgeSet.ncard := by
    have : D * Δ = D * w_tot + D * X.card := Nat.mul_add ..; omega
  by_cases htriv : layerW F 1 ≤ Δ
  · have hsum_le : ∑ h ∈ Finset.Icc 1 D, layerW F h ≤ D * Δ := by
      calc ∑ h ∈ Finset.Icc 1 D, layerW F h ≤ ∑ _h ∈ Finset.Icc 1 D, Δ :=
            Finset.sum_le_sum (fun h hh => le_trans (layerW_antitone_h F (Finset.mem_Icc.mp hh).1) htriv)
        _ = D * Δ := by rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]; simp
    omega
  -- Now `Δ < layerW F 1 = s + t - 1`! Extract exact gap partition `(K_star, Ks₁)`!
  obtain ⟨hW1_eq, hW2_eq, hWh_ge3, _⟩ := shiftFam_layerW_upper_k0 hD hn hm hS hmem haD hb2
  change layerW F 1 = a_top.length + b_top.length - 1 at hW1_eq
  have hw_eq : (Ks.map (fun K => K.card / 2)).sum = w_tot := by
    congr 1; refine List.map_congr_left (fun K hK => by have := oddDegDComp_card_eq (hcomp K hK); omega)
  have hDelta_ach : Δ ∈ achievableSet Ks X := mem_achievableSet_iff.mpr
    ⟨Ks.toFinset, Finset.Subset.rfl, X.card, le_rfl, by rw [List.sum_toFinset _ hnd, hw_eq]⟩
  have hs_le_Delta : a_top.length ≤ Δ := by
    by_contra hlt; push Not at hlt
    exact hno_hit Δ hDelta_ach hlt (by have := isValidSeq_length_pos hb_v; omega)
  have hnot_ach : a_top.length - 1 ∉ achievableSet Ks X := fun hach =>
    hno_hit (a_top.length - 1) hach (by have := isValidSeq_length_pos ha_v; omega) (by omega)
  have hlt_s1 : a_top.length - 1 < w_tot + X.card := by
    have := isValidSeq_length_pos ha_v; omega
  obtain ⟨K_star, hK_mem, Ks₁, hKs₁_sub, hW1_lt, hW1K_ge⟩ :=
    exists_gap_partition_of_not_achievable Ks hnd X (t_val := a_top.length - 1) (by omega) hnot_ach
  set Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
  set W₁ := ∑ K ∈ Ks₁, K.card / 2
  set W₂ := ∑ K ∈ Ks₂, K.card / 2
  set w_star := K_star.card / 2
  set Δ' := W₁ + W₂ + X.card
  have hDelta_split : Δ = Δ' + w_star := by
    have hsum_all : ∑ K ∈ Ks.toFinset, K.card / 2 = w_tot := by rw [List.sum_toFinset _ hnd, hw_eq]
    have herase : w_star + ∑ K ∈ Ks.toFinset.erase K_star, K.card / 2 = w_tot := by
      rw [← hsum_all]; exact Finset.add_sum_erase Ks.toFinset (fun K => K.card / 2) (List.mem_toFinset.mpr hK_mem)
    have hpart : W₂ + W₁ = ∑ K ∈ Ks.toFinset.erase K_star, K.card / 2 := Finset.sum_sdiff hKs₁_sub
    omega
  have hG_lb : D * Δ' + D * w_star + e_const + H.edgeSet.ncard ≤ G.edgeSet.ncard := by
    have : D * Δ = D * Δ' + D * w_star := by rw [hDelta_split, Nat.mul_add]
    omega
  have hW1_lt_s : W₁ < a_top.length := by omega
  have hW1_ach : W₁ ∈ achievableSet Ks X := mem_achievableSet_iff.mpr
    ⟨Ks₁, Subset.trans hKs₁_sub (Finset.erase_subset _ _), 0, Nat.zero_le _, by simp [W₁]⟩
  have ht_le_rem : b_top.length ≤ Δ - W₁ := by
    by_contra hlt; push Not at hlt; exact hno_hit W₁ hW1_ach hW1_lt_s hlt
  have hs'_ge : X.card + 2 ≤ a_top.length - W₁ := by omega
  have hs'_le : a_top.length - W₁ ≤ w_star := by omega
  have hW2r_lt_t : W₂ + X.card < b_top.length := by omega
  have ht'_pos : 1 ≤ b_top.length - (W₂ + X.card) := by omega
  have ht'_le : b_top.length - (W₂ + X.card) ≤ w_star := by omega
  -- Define exact layer partition `(B, C, A_set)` on `Icc 2 D`!
  let isB : ℕ → Prop := fun h =>
    countGe a_top h + b_top.length - 1 < countGe a_top (h - 1) + countGe b_top 2 - 1 ∧
    (h = 2 ∨ a_top.length - 1 ≤ countGe a_top (h - 1) + countGe b_top 2 - 1)
  let isC : ℕ → Prop := fun h =>
    countGe a_top h + b_top.length - 1 < a_top.length - 1 ∧
    countGe a_top (h - 1) + countGe b_top 2 - 1 < a_top.length - 1
  set B := (Finset.Icc 2 D).filter isB
  set C := (Finset.Icc 3 D).filter isC
  have hB_sub : B ⊆ Finset.Icc 2 D := Finset.filter_subset ..
  have hC_sub : C ⊆ Finset.Icc 3 D := Finset.filter_subset ..
  have hBC_disj : Disjoint B C := Finset.disjoint_left.mpr (fun h hB hC => by
    have hb := (Finset.mem_filter.mp hB).2; have hc := (Finset.mem_filter.mp hC).2
    have h3 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hC).1).1
    rcases hb.2 with rfl | hle <;> omega)
  have hWh_A : ∀ h ∈ (Finset.Icc 2 D) \ (B ∪ C), layerW F h ≤ countGe a_top h + b_top.length - 1 := by
    intro h hh
    rcases Finset.mem_sdiff.mp hh with ⟨hI, hnotBC⟩
    have hnotB : ¬ isB h := fun hB => hnotBC (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hI, hB⟩))
    by_cases h2 : h = 2
    · subst h2; change layerW F 2 = _ at hW2_eq; rw [hW2_eq]
      simp only [isB, Nat.reduceSub, true_or, and_true, not_lt, ns_countGe_one_eq_length ha_v] at hnotB
      exact max_le le_rfl hnotB
    · have hI3 : h ∈ Finset.Icc 3 D := Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hI).1; omega, (Finset.mem_Icc.mp hI).2⟩
      have hnotC : ¬ isC h := fun hC => hnotBC (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hI3, hC⟩))
      have hle := hWh_ge3 h hI3; change layerW F h ≤ _ at hle
      dsimp only [isB, isC] at hnotB hnotC
      have h1 : countGe a_top (h - 1) + countGe b_top 2 - 1 ≤ countGe a_top h + b_top.length - 1 := by
        by_contra hlt; push Not at hlt
        have hltC : countGe a_top (h - 1) + countGe b_top 2 - 1 < a_top.length - 1 := by
          by_contra hge; exact hnotB ⟨hlt, Or.inr (by omega)⟩
        exact hnotC ⟨by omega, hltC⟩
      have h2' : a_top.length - 1 ≤ countGe a_top h + b_top.length - 1 := by
        by_contra hlt; push Not at hlt; exact hnotC ⟨hlt, by omega⟩
      exact le_trans hle (max_le (max_le le_rfl h1) h2')
  have hWh_B : ∀ h ∈ B, layerW F h ≤ countGe a_top (h - 1) + countGe b_top 2 - 1 := by
    intro h hB; rcases Finset.mem_filter.mp hB with ⟨hI, h1, h2⟩
    by_cases heq2 : h = 2
    · subst heq2; change layerW F 2 = _ at hW2_eq; rw [hW2_eq]; simp only [Nat.reduceSub, ns_countGe_one_eq_length ha_v] at h1 ⊢
      exact max_le (le_of_lt h1) le_rfl
    · have hI3 : h ∈ Finset.Icc 3 D := Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hI).1; omega, (Finset.mem_Icc.mp hI).2⟩
      have hle := hWh_ge3 h hI3; change layerW F h ≤ _ at hle
      have h2' : a_top.length - 1 ≤ countGe a_top (h - 1) + countGe b_top 2 - 1 := h2.elim (fun h => absurd h heq2) id
      exact le_trans hle (max_le (max_le (le_of_lt h1) le_rfl) h2')
  have hWh_B_strict : ∀ h ∈ B, countGe a_top h + b_top.length - 1 < countGe a_top (h - 1) + countGe b_top 2 - 1 :=
    fun h hB => (Finset.mem_filter.mp hB).2.1
  have hWh_C : ∀ h ∈ C, layerW F h ≤ a_top.length - 1 := by
    intro h hC; rcases Finset.mem_filter.mp hC with ⟨hI3, h1, h2⟩
    have hle := hWh_ge3 h hI3; change layerW F h ≤ _ at hle
    exact le_trans hle (max_le (max_le (le_of_lt h1) (le_of_lt h2)) le_rfl)
  have hWh_C_strict : ∀ h ∈ C, countGe a_top h + b_top.length - 1 < a_top.length - 1 :=
    fun h hC => (Finset.mem_filter.mp hC).2.1
  -- Dispatch Part A (`B = ∅ ∧ C = ∅`) vs Part B (`B.Nonempty ∨ C.Nonempty`)!
  by_cases hBC_ne : B.Nonempty ∨ C.Nonempty
  · -- Part B: greedy peel `H` at `d_min = 2` up to `t' - 1` steps!
    set t' := b_top.length - (W₂ + X.card)
    obtain ⟨U_B, hUB_le, _, hUB_e, hUB_end⟩ := greedy_peel_deg_ge H (d_min := 2) (by omega) (t' - 1)
    rcases hUB_end with hUB_eq | hUB_deg1
    · -- Part B-2a: `d_B^* ≥ 2` (`U_B.card = t' - 1`)!
      exact caseI_k0_highdeg hD hn hm hS hG hell a_top b_top hmem haD hb2 Ks hcomp X K_star hK_mem Ks₁
        B C hB_sub hC_sub hBC_disj hWh_A hWh_B hWh_C hW_econst hG_lb hW1_lt_s hW2r_lt_t hs'_le ht'_le
        U_B hUB_eq hUB_e
    · -- `Δ(H - U_B) ≤ 1`: split `τ_H < t'` (Part B-1) vs `t' ≤ τ_H` (Part B-2b → `gap3_caseI_k0_lowdeg`)!
      by_cases htau_lt : U_B.card + (deleteVertsEdges H U_B).edgeSet.ncard < t'
      · exact caseI_k0_tau_lt hD hn hm hS hG hell a_top b_top hmem haD hb2 Ks hnd hdisj hcomp X K_star hK_mem Ks₁ hKs₁_sub
          B C hB_sub hC_sub hBC_disj hBC_ne hWh_A hWh_B hWh_C hW_econst hG_lb hW1_lt_s hW2r_lt_t hs'_le ht'_le
          U_B (fun v => by have := hUB_deg1 v; omega) hUB_e htau_lt
      · by_cases hUB_eq : U_B.card = t' - 1
        · exact caseI_k0_highdeg hD hn hm hS hG hell a_top b_top hmem haD hb2 Ks hcomp X K_star hK_mem Ks₁
            B C hB_sub hC_sub hBC_disj hWh_A hWh_B hWh_C hW_econst hG_lb hW1_lt_s hW2r_lt_t hs'_le ht'_le
            U_B hUB_eq hUB_e
        · exact gap3_caseI_k0_lowdeg hD hn hm hS hG hell hnu hIH a_top b_top hmem haD hb2 hW_cg hW_tau
            Ks hnd hdisj hcomp hnuK he_del he_tau X he_X K_star hK_mem Ks₁ hKs₁_sub
            hs'_le hs'_ge ht'_pos ht'_le hW1_lt_s hW2r_lt_t B C hB_sub hC_sub hBC_disj hBC_ne
            hWh_A hWh_B hWh_B_strict hWh_C hWh_C_strict U_B (fun v => by have := hUB_deg1 v; omega) hUB_e
            (by change U_B.card < t' - 1; omega)
            (by change t' ≤ U_B.card + (deleteVertsEdges H U_B).edgeSet.ncard; omega)
  · -- Part A: `B = ∅ ∧ C = ∅`!
    push Not at hBC_ne
    exact caseI_k0_partA hD hdeg hn hm hS hG hell hIH a_top b_top hmem haD hb2 hW_tau
      Ks hnd hdisj hcomp he_del he_tau X he_X K_star hK_mem Ks₁ hKs₁_sub
      ht'_pos ht'_le hW1_lt_s hW2r_lt_t (fun h hh => hWh_A h (by rw [hBC_ne.1, hBC_ne.2]; simp [hh]))

end Erdos561
