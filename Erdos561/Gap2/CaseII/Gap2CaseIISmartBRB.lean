module

public import Erdos561.Gap2.CaseII.Gap2CaseIINoTrig

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

def subGraphK_brb {N : ℕ} (R : SimpleGraph (Fin N)) (Ks₁ : Finset (Finset (Fin N))) :
    SimpleGraph (Fin N) where
  Adj x y := R.Adj x y ∧ ∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K
  symm := ⟨fun _ _ ⟨h1, K, hK, hx, hy⟩ => ⟨h1.symm, K, hK, hy, hx⟩⟩
  loopless := ⟨fun x h => R.loopless.irrefl x h.1⟩

private lemma copy_leaf_inj_brb {N : ℕ} {G : SimpleGraph (Fin N)} {a : List ℕ}
    (c : (starForestL a).Copy G) (i : Fin a.length) :
    Function.Injective (fun l : Fin a[i] => c ⟨i, l.succ⟩) := fun _ _ heq =>
  Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective heq)).2)

private lemma degree_add_sdiff_le_super {N : ℕ} {G₁ G₂ : SimpleGraph (Fin N)} (hle : G₁ ≤ G₂)
    (v : Fin N) :
    G₁.degree v + (G₂ \ G₁).degree v ≤ G₂.degree v := by
  rw [← G₁.card_neighborFinset_eq_degree, ← (G₂ \ G₁).card_neighborFinset_eq_degree,
      ← G₂.card_neighborFinset_eq_degree]
  have hd : Disjoint (G₁.neighborFinset v) ((G₂ \ G₁).neighborFinset v) := by
    rw [Finset.disjoint_left]; intro w h1 h2
    exact ((mem_neighborFinset ..).mp h2).2 ((mem_neighborFinset ..).mp h1)
  rw [← Finset.card_union_of_disjoint hd]
  refine Finset.card_le_card (fun w hw => ?_)
  rcases Finset.mem_union.mp hw with h1 | h2
  · exact (mem_neighborFinset ..).mpr (hle ((mem_neighborFinset ..).mp h1))
  · exact (mem_neighborFinset ..).mpr ((mem_neighborFinset ..).mp h2).1

set_option maxHeartbeats 400000 in
/-- Core Red-side smart-`U_K` obstruction parameterized by a fixed `(U, R₀)` coloring of `H`. -/
private lemma lemma43_bRB_red_core {N u v t : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X U : Finset (Fin N)} {R₀ : SimpleGraph (Fin N)}
    (_hR₀le : R₀ ≤ deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) U)
    (hR₀deg : ∀ x, R₀.degree x ≤ u - 1)
    (hB₀deg : ∀ x, (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) U \ R₀).degree x ≤ v - 1)
    (hu : 2 ≤ u) (hv : 1 ≤ v) (ht_le : t ≤ K_star.card)
    (hgt_a : starPackCapGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) u
        (K_star.card - t + ((∑ x ∈ K_star, R₀.degree x) - t)) <
      countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) u)
    (hgt_b : t < countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) v) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let a' := a.drop W₁
    let b' := b.drop (W₂ + X.card)
    countGe a' u + countGe b' v ≤
      starPackCapGe a' u (K_star.card - t + ((∑ x ∈ K_star, R₀.degree x) - t)) + t + 1 + U.card := by
  intro W₁ W₂ a' b'
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  set Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
  set B_rem := (∑ x ∈ K_star, R₀.degree x) - t
  let mR := starPackCapGe a' u (K_star.card - t + B_rem)
  by_contra hbig; push Not at hbig
  set B₀ := deleteVertsEdges H U \ R₀
  obtain ⟨U_K, hUK_sub, hUK_card, hKred_deg⟩ :=
    exists_subset_rem_sum_le K_star (fun x => R₀.degree x) ht_le
  set K_red := K_star \ U_K
  have hKred_card : K_red.card = K_star.card - t := by
    rw [Finset.card_sdiff_of_subset hUK_sub, hUK_card]
  obtain ⟨U_R, hUR_sub, hUR_card⟩ :=
    Finset.exists_subset_card_eq (Nat.min_le_left U.card (countGe a' u - 1 - mR))
  set U_B := U \ U_R
  have hUB_card : U_B.card ≤ countGe b' v - 1 - t := by
    rw [Finset.card_sdiff_of_subset hUR_sub, hUR_card]; dsimp only [mR] at hbig ⊢; omega
  let R : SimpleGraph (Fin N) :=
    { Adj := fun x y => G.Adj x y ∧
        ((∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K) ∨ (x ∈ K_red ∧ y ∈ K_red) ∨
         (H.Adj x y ∧ (x ∈ U_R ∨ y ∈ U_R)) ∨ R₀.Adj x y)
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by
        rcases h2 with ⟨C, hC, hx, hy⟩ | ⟨hx, hy⟩ | ⟨hH, hU⟩ | hR
        · exact Or.inl ⟨C, hC, hy, hx⟩
        · exact Or.inr (Or.inl ⟨hy, hx⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨hH.symm, hU.symm⟩))
        · exact Or.inr (Or.inr (Or.inr hR.symm))⟩⟩
      loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
  have hRle : R ≤ G := fun _ _ h => h.1
  rcases hArr R hRle with hred | hblue
  · obtain ⟨c⟩ := hred
    let RK₁ := subGraphK_brb R Ks₁
    let I_K₁ := Finset.univ.filter (fun i : Fin a.length => ∃ l : Fin a[i], RK₁.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
    let I_UR := Finset.univ.filter (fun i : Fin a.length => ∃ l : Fin (a[i] + 1), c ⟨i, l⟩ ∈ U_R)
    have hIK₁_le : I_K₁.card ≤ W₁ := by
      convert star_absorb_le_half_sum (R_K := RK₁) c (fun _ _ h => h.2)
    have hIUR_le : I_UR.card ≤ U_R.card := stars_touching_le_card c U_R
    let Big := Finset.univ.filter (fun i : Fin a.length => u ≤ a[i])
    let J := Big \ (I_K₁ ∪ I_UR)
    have hJ_ctr : ∀ i ∈ J, c ⟨i, 0⟩ ∈ K_red := by
      intro i hi
      have hBig := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2
      have hnotK₁ : i ∉ I_K₁ := fun h1 => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_left _ h1)
      have hnotUR : i ∉ I_UR := fun h1 => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_right _ h1)
      by_contra hnotK
      have hsub : (Finset.univ : Finset (Fin a[i])).image (fun l => c ⟨i, l.succ⟩) ⊆
          R₀.neighborFinset (c ⟨i, 0⟩) := by
        intro w hw; rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
        rw [mem_neighborFinset]
        have hRadj : R.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
          c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)
        rcases hRadj.2 with hK1 | hKr | ⟨_, hUR⟩ | hR0
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hRadj, hK1⟩) hnotK₁
        · exact absurd hKr.1 hnotK
        · rcases hUR with hx | hy
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, hx⟩) hnotUR
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, hy⟩) hnotUR
        · exact hR0
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ (copy_leaf_inj_brb c i),
          Finset.card_univ, Fintype.card_fin, R₀.card_neighborFinset_eq_degree] at hc
      have := hR₀deg (c ⟨i, 0⟩); omega
    let V_in : Fin a.length → Finset (Fin N) := fun i =>
      insert (c ⟨i, 0⟩) (((Finset.univ : Finset (Fin a[i])).filter (fun l => c ⟨i, l.succ⟩ ∈ K_red)).image (fun l => c ⟨i, l.succ⟩))
    let E_out : Fin a.length → Finset (Fin N) := fun i =>
      ((Finset.univ : Finset (Fin a[i])).filter (fun l => c ⟨i, l.succ⟩ ∉ K_red)).image (fun l => c ⟨i, l.succ⟩)
    have hVin_sub : J.biUnion V_in ⊆ K_red := by
      intro x hx; rcases Finset.mem_biUnion.mp hx with ⟨i, hiJ, hxi⟩
      rcases Finset.mem_insert.mp hxi with rfl | h2
      · exact hJ_ctr i hiJ
      · rcases Finset.mem_image.mp h2 with ⟨l, hl, rfl⟩; exact (Finset.mem_filter.mp hl).2
    have hVin_disj : (J : Set (Fin a.length)).PairwiseDisjoint V_in := by
      intro i₁ _ i₂ _ hne; change Disjoint (V_in i₁) (V_in i₂)
      rw [Finset.disjoint_left]; intro x h1 h2
      have hg : ∀ i, x ∈ V_in i → ∃ l : Fin (a[i] + 1), c ⟨i, l⟩ = x := fun i hx => by
        rcases Finset.mem_insert.mp hx with rfl | h'
        · exact ⟨0, rfl⟩
        · rcases Finset.mem_image.mp h' with ⟨l, _, rfl⟩; exact ⟨l.succ, rfl⟩
      obtain ⟨l₁, hl₁⟩ := hg i₁ h1; obtain ⟨l₂, hl₂⟩ := hg i₂ h2
      exact hne (congrArg Sigma.fst (c.injective (hl₁.trans hl₂.symm)))
    have hEout_le : ∀ i ∈ J, (E_out i).card ≤ R₀.degree (c ⟨i, 0⟩) := by
      intro i hiJ
      have hnotK₁ : i ∉ I_K₁ := fun h1 => (Finset.mem_sdiff.mp hiJ).2 (Finset.mem_union_left _ h1)
      have hnotUR : i ∉ I_UR := fun h1 => (Finset.mem_sdiff.mp hiJ).2 (Finset.mem_union_right _ h1)
      rw [← R₀.card_neighborFinset_eq_degree]
      refine Finset.card_le_card (fun w hw => ?_)
      rcases Finset.mem_image.mp hw with ⟨l, hl, rfl⟩
      rw [mem_neighborFinset]
      have hRadj : R.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
        c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)
      rcases hRadj.2 with hK1 | hKr | ⟨_, hUR⟩ | hR0
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hRadj, hK1⟩) hnotK₁
      · exact absurd hKr.2 (Finset.mem_filter.mp hl).2
      · rcases hUR with hx | hy
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, hx⟩) hnotUR
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, hy⟩) hnotUR
      · exact hR0
    have hsum_in : ∑ i ∈ J, (V_in i).card ≤ K_star.card - t := by
      rw [← hKred_card, ← Finset.card_biUnion hVin_disj]; exact Finset.card_le_card hVin_sub
    have hsum_out : ∑ i ∈ J, (E_out i).card ≤ B_rem := by
      calc ∑ i ∈ J, (E_out i).card
          ≤ ∑ i ∈ J, R₀.degree (c ⟨i, 0⟩) := Finset.sum_le_sum hEout_le
        _ = ∑ x ∈ J.image (fun i => c ⟨i, 0⟩), R₀.degree x := by
            rw [Finset.sum_image (f := fun x => R₀.degree x)
              (g := fun i : Fin a.length => c ⟨i, 0⟩) (fun _ _ _ _ h => congrArg Sigma.fst (c.injective h))]
        _ ≤ ∑ x ∈ K_red, R₀.degree x :=
            Finset.sum_le_sum_of_subset (fun x hx => by
              rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩; exact hJ_ctr i hi)
        _ ≤ B_rem := hKred_deg
    have hper_star : ∀ i ∈ J, a[i] + 1 ≤ (V_in i).card + (E_out i).card := by
      intro i _
      have hnot0 : c ⟨i, 0⟩ ∉ ((Finset.univ : Finset (Fin a[i])).filter (fun l => c ⟨i, l.succ⟩ ∈ K_red)).image
          (fun l => c ⟨i, l.succ⟩) := by
        intro hm; rcases Finset.mem_image.mp hm with ⟨l, _, heq⟩
        have h2 := eq_of_heq (Sigma.ext_iff.mp (c.injective heq)).2; simp [Fin.ext_iff] at h2
      dsimp only [V_in, E_out]
      rw [Finset.card_insert_of_notMem hnot0,
          Finset.card_image_of_injective _ (copy_leaf_inj_brb c i),
          Finset.card_image_of_injective _ (copy_leaf_inj_brb c i)]
      have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin a[i])))
        (p := fun l : Fin a[i] => c ⟨i, l.succ⟩ ∈ K_red)
      rw [Finset.card_univ, Fintype.card_fin] at hpart; omega
    have hsum_J : ∑ i ∈ J, (a[i] + 1) ≤ K_star.card - t + B_rem := by
      calc ∑ i ∈ J, (a[i] + 1)
          ≤ ∑ i ∈ J, ((V_in i).card + (E_out i).card) := Finset.sum_le_sum hper_star
        _ = (∑ i ∈ J, (V_in i).card) + ∑ i ∈ J, (E_out i).card := Finset.sum_add_distrib
        _ ≤ K_star.card - t + B_rem := Nat.add_le_add hsum_in hsum_out
    have hBig_card : Big.card = countGe a u := (countGe_eq_card_fin a u).symm
    have hcg_a' : countGe a' u = countGe a u - W₁ := ns_countGe_drop_antitone ha.2.2 W₁ u
    have hJ_ge : countGe a' u - U_R.card ≤ J.card := by
      have h1 : Big.card ≤ J.card + (I_K₁ ∪ I_UR).card := by
        have hsub : Big ⊆ J ∪ (I_K₁ ∪ I_UR) := fun x hx => by
          by_cases h : x ∈ I_K₁ ∪ I_UR
          · exact Finset.mem_union_right _ h
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, h⟩)
        exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le ..)
      have h2 : (I_K₁ ∪ I_UR).card ≤ I_K₁.card + I_UR.card := Finset.card_union_le ..
      omega
    have hJ_pack_a : J.card ≤ starPackCapGe a u (K_star.card - t + B_rem) :=
      card_le_starPackCapGe_of_sum_le ha.2.2
        (fun i hi => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2) hsum_J
    have hUR_le : U_R.card ≤ countGe a' u - 1 - mR := by rw [hUR_card]; exact Nat.min_le_right ..
    have hgt_a' : mR < countGe a' u := hgt_a
    have hpack_le : starPackCapGe a u (K_star.card - t + B_rem) ≤ mR :=
      starPackCapGe_le_of_drop ha.2.2 hgt_a'
    omega
  · obtain ⟨c⟩ := hblue
    let BK₂ := subGraphK_brb (G \ R) Ks₂
    let I_K₂ := Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin b[i], BK₂.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
    let I_X := Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin (b[i] + 1), c ⟨i, l⟩ ∈ X)
    let I_UK := Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin (b[i] + 1), c ⟨i, l⟩ ∈ U_K)
    let I_UB := Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin (b[i] + 1), c ⟨i, l⟩ ∈ U_B)
    have hIK₂_le : I_K₂.card ≤ W₂ := by
      convert star_absorb_le_half_sum (R_K := BK₂) c (fun _ _ h => h.2)
    have hIX_le : I_X.card ≤ X.card := stars_touching_le_card c X
    have hIUK_le : I_UK.card ≤ U_K.card := stars_touching_le_card c U_K
    have hIUB_le : I_UB.card ≤ U_B.card := stars_touching_le_card c U_B
    let BigB := Finset.univ.filter (fun i : Fin b.length => v ≤ b[i])
    have hBigB_sub : BigB ⊆ I_K₂ ∪ I_X ∪ I_UK ∪ I_UB := by
      intro i hi; by_contra hnot
      have hnotK₂ : i ∉ I_K₂ := fun h => hnot (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
      have hnotX : i ∉ I_X := fun h => hnot (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
      have hnotUK : i ∉ I_UK := fun h => hnot (Finset.mem_union_left _ (Finset.mem_union_right _ h))
      have hnotUB : i ∉ I_UB := fun h => hnot (Finset.mem_union_right _ h)
      have hBig := (Finset.mem_filter.mp hi).2
      have hsub : (Finset.univ : Finset (Fin b[i])).image (fun l => c ⟨i, l.succ⟩) ⊆
          B₀.neighborFinset (c ⟨i, 0⟩) := by
        intro w hw; rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
        rw [mem_neighborFinset]
        have hBadj : (G \ R).Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
          c.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) i l)
        have hGadj := hBadj.1; have hnotR := hBadj.2
        have hnotK : ∀ K ∈ Ks, ¬ (c ⟨i, 0⟩ ∈ K ∧ c ⟨i, l.succ⟩ ∈ K) := by
          intro K hKmem ⟨h0K, hlK⟩
          by_cases hKeq : K = K_star
          · subst hKeq
            have h0notUK : c ⟨i, 0⟩ ∉ U_K := fun h => hnotUK (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, h⟩)
            have hlnotUK : c ⟨i, l.succ⟩ ∉ U_K := fun h => hnotUK (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, h⟩)
            exact hnotR ⟨hGadj, Or.inr (Or.inl ⟨Finset.mem_sdiff.mpr ⟨h0K, h0notUK⟩, Finset.mem_sdiff.mpr ⟨hlK, hlnotUK⟩⟩)⟩
          · have hKer : K ∈ Ks.toFinset.erase K_star := Finset.mem_erase.mpr ⟨hKeq, List.mem_toFinset.mpr hKmem⟩
            by_cases hK1 : K ∈ Ks₁
            · exact hnotR ⟨hGadj, Or.inl ⟨K, hK1, h0K, hlK⟩⟩
            · exact hnotK₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hBadj, K, Finset.mem_sdiff.mpr ⟨hKer, hK1⟩, h0K, hlK⟩)
        have hHadj : H.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) := by
          simp only [H, deleteVertsEdges, delIntEdgesList_adj_iff]
          exact ⟨⟨hGadj, hnotK⟩, fun h => hnotX (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, h⟩),
            fun h => hnotX (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, h⟩)⟩
        have h0notU : c ⟨i, 0⟩ ∉ U := by
          intro h0U
          by_cases h0R : c ⟨i, 0⟩ ∈ U_R
          · exact hnotR ⟨hGadj, Or.inr (Or.inr (Or.inl ⟨hHadj, Or.inl h0R⟩))⟩
          · exact hnotUB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, Finset.mem_sdiff.mpr ⟨h0U, h0R⟩⟩)
        have hlnotU : c ⟨i, l.succ⟩ ∉ U := by
          intro hlU
          by_cases hlR : c ⟨i, l.succ⟩ ∈ U_R
          · exact hnotR ⟨hGadj, Or.inr (Or.inr (Or.inl ⟨hHadj, Or.inr hlR⟩))⟩
          · exact hnotUB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, Finset.mem_sdiff.mpr ⟨hlU, hlR⟩⟩)
        exact ⟨⟨hHadj, h0notU, hlnotU⟩, fun hR0 => hnotR ⟨hGadj, Or.inr (Or.inr (Or.inr hR0))⟩⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ (copy_leaf_inj_brb c i),
          Finset.card_univ, Fintype.card_fin, B₀.card_neighborFinset_eq_degree] at hc
      have hdegB : B₀.degree (c ⟨i, 0⟩) ≤ v - 1 := by convert hB₀deg (c ⟨i, 0⟩)
      omega
    have hc := Finset.card_le_card hBigB_sub
    have hBigB_eq : BigB.card = countGe b v := (countGe_eq_card_fin b v).symm
    have hcg_b' : countGe b' v = countGe b v - (W₂ + X.card) := ns_countGe_drop_antitone hb.2.2 (W₂ + X.card) v
    have h1 := Finset.card_union_le (I_K₂ ∪ I_X ∪ I_UK) I_UB
    have h2 := Finset.card_union_le (I_K₂ ∪ I_X) I_UK
    have h3 := Finset.card_union_le I_K₂ I_X
    have hgt_b' : t < countGe b' v := hgt_b
    omega

/-- **Joint `(b_R, b_B)` Smart-`U_K` Obstruction (`lemma43_smart_bRB`)**:
For a single minimum `(u - 1, v - 1)`-coloring `(U, R₀, B₀)` of `H`, `b_R + b_B ≤ b_star`
and the smart-`U_K` packing obstruction holds simultaneously on Red (budget `b_R`) and on
Blue (budget `b_B`), with NO `u = v` restriction! -/
theorem lemma43_smart_bRB {N u v : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)} {b_star : ℕ}
    (hbstar : ∑ x ∈ K_star, (delIntEdgesList G Ks).degree x ≤ b_star)
    (hu1 : 1 ≤ u) (hv1 : 1 ≤ v) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let a' := a.drop W₁
    let b' := b.drop (W₂ + X.card)
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    ∃ b_R b_B : ℕ, b_R + b_B ≤ b_star ∧
      (∀ t : ℕ, 2 ≤ u → t ≤ K_star.card →
        starPackCapGe a' u (K_star.card - t + (b_R - t)) < countGe a' u →
        t < countGe b' v →
        countGe a' u + countGe b' v ≤
          starPackCapGe a' u (K_star.card - t + (b_R - t)) + t + 1 + tauAB H (u - 1) (v - 1)) ∧
      (∀ t : ℕ, 2 ≤ v → t ≤ K_star.card →
        starPackCapGe b' v (K_star.card - t + (b_B - t)) < countGe b' v →
        t < countGe a' u →
        countGe a' u + countGe b' v ≤
          starPackCapGe b' v (K_star.card - t + (b_B - t)) + t + 1 + tauAB H (u - 1) (v - 1)) := by
  intro W₁ W₂ a' b' H
  obtain ⟨U, hUcol, hUcard⟩ := exists_min_tauAB H (u - 1) (v - 1)
  rcases hUcol with ⟨R₀, hR₀le, hR₀deg, hB₀deg⟩
  set B₀ := deleteVertsEdges H U \ R₀
  set b_R := ∑ x ∈ K_star, R₀.degree x
  set b_B := ∑ x ∈ K_star, B₀.degree x
  have hbRB : b_R + b_B ≤ b_star := by
    refine le_trans ?_ hbstar
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun x _ => ?_)
    have h1 := degree_add_sdiff_le_super hR₀le x
    have h2 : (deleteVertsEdges H U).degree x ≤ (delIntEdgesList G Ks).degree x := by
      rw [← (deleteVertsEdges H U).card_neighborFinset_eq_degree,
          ← (delIntEdgesList G Ks).card_neighborFinset_eq_degree]
      exact Finset.card_le_card (fun w hw => (mem_neighborFinset ..).mpr
        ((mem_neighborFinset ..).mp hw).1.1)
    have hB_eq : B₀.degree x = (deleteVertsEdges H U \ R₀).degree x := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
    omega
  refine ⟨b_R, b_B, hbRB, ?_, ?_⟩
  · intro t hu2 ht_le hgt_a hgt_b
    rw [← hUcard]
    exact lemma43_bRB_red_core ha hb hArr hK hKs₁ hR₀le hR₀deg hB₀deg hu2 hv1 ht_le hgt_a hgt_b
  · intro t hv2 ht_le hgt_b hgt_a
    have hXb : X.card < b.length := by
      have hpos : 0 < countGe b' v := lt_of_le_of_lt (Nat.zero_le _) hgt_b
      have hle : countGe b' v ≤ b'.length := by unfold countGe; exact List.length_filter_le ..
      dsimp only [b'] at hle hpos; rw [List.length_drop] at hle; omega
    set G₁ := deleteVertsEdges G X
    set b₁ := b.drop X.card
    have hb₁_val : IsValidSeq b₁ := isValidSeq_drop hb X.card hXb
    have hArr1 : Arrows G₁ (starForestL b₁) (starForestL a) :=
      arrows_symm (arrows_deleteVertsEdges_right ha hb hArr X hXb)
    set Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
    have hKs₂_sub : Ks₂ ⊆ Ks.toFinset.erase K_star := Finset.sdiff_subset
    have hKs₂_compl : (Ks.toFinset.erase K_star) \ Ks₂ = Ks₁ := Finset.sdiff_sdiff_eq_self hKs₁
    have hb₁_drop : b₁.drop (∑ K ∈ Ks₂, K.card / 2) = b' := by
      dsimp only [b₁, b', W₂, Ks₂]; rw [List.drop_drop, add_comm]
    have hH_eq : deleteVertsEdges (delIntEdgesList G₁ Ks) ∅ = H := by
      ext x y; simp only [H, G₁, deleteVertsEdges, delIntEdgesList_adj_iff, Finset.notMem_empty,
        not_false_eq_true, and_true]; tauto
    have hB₀le : B₀ ≤ deleteVertsEdges (deleteVertsEdges (delIntEdgesList G₁ Ks) ∅) U := by
      rw [hH_eq]; exact fun _ _ h => h.1
    have hdiff_eq : deleteVertsEdges (deleteVertsEdges (delIntEdgesList G₁ Ks) ∅) U \ B₀ = R₀ := by
      rw [hH_eq]; ext x y; simp only [B₀, sdiff_adj]
      exact ⟨fun ⟨h1, h2⟩ => by by_contra h'; exact h2 ⟨h1, h'⟩, fun h => ⟨hR₀le h, fun h' => h'.2 h⟩⟩
    have hB₀deg' : ∀ x : Fin N, B₀.degree x ≤ v - 1 := fun x => by convert hB₀deg x
    have hR₀deg' : ∀ x : Fin N, (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G₁ Ks) ∅) U \ B₀).degree x ≤ u - 1 := fun x => by
      have : (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G₁ Ks) ∅) U \ B₀).degree x = R₀.degree x := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
        congr 1; ext w; simp only [mem_neighborFinset, hdiff_eq]
      rw [this]; exact hR₀deg x
    have hcore := lemma43_bRB_red_core hb₁_val ha hArr1 hK hKs₂_sub hB₀le
      (fun x => by convert hB₀deg' x) (fun x => by convert hR₀deg' x)
      hv2 hu1 ht_le (by rw [hb₁_drop]; convert hgt_b)
      (by simp only [hKs₂_compl, Finset.card_empty, add_zero]; exact hgt_a)
    dsimp only at hcore
    simp only [hKs₂_compl, Finset.card_empty, add_zero, hb₁_drop] at hcore
    have hcore' : countGe b' v + countGe a' u ≤
        starPackCapGe b' v (K_star.card - t + (b_B - t)) + t + 1 + U.card := by
      convert hcore
    rw [← hUcard]; omega

end Erdos561
