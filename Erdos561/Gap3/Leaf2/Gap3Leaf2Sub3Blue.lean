module

public import Erdos561.Gap3.Leaf2.Gap3Leaf2
public import Erdos561.Gap3.Leaf2.Gap3Leaf2Sub3Helpers

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

private lemma deg_le_of_le_aux {N : ℕ} {G₁ G₂ : SimpleGraph (Fin N)} (hle : G₁ ≤ G₂) (w : Fin N) :
    G₁.degree w ≤ G₂.degree w := by
  rw [← G₁.card_neighborFinset_eq_degree, ← G₂.card_neighborFinset_eq_degree]
  exact Finset.card_le_card (fun z hz => (mem_neighborFinset ..).mpr (hle ((mem_neighborFinset ..).mp hz)))

private lemma bdryEdgeCount_mono_aux {N : ℕ} {G₁ G₂ : SimpleGraph (Fin N)}
    (hle : G₁ ≤ G₂) (K : Finset (Fin N)) :
    bdryEdgeCount G₁ K ≤ bdryEdgeCount G₂ K := by
  unfold bdryEdgeCount
  refine Finset.card_le_card (fun e he => ?_)
  rcases Finset.mem_filter.mp he with ⟨he1, he2⟩
  exact Finset.mem_filter.mpr ⟨G₂.mem_edgeFinset.mpr (SimpleGraph.edgeSet_mono hle (G₁.mem_edgeFinset.mp he1)), he2⟩

/-- Helper: matching number of `(edges touching S_tot) ⊔ R_H` is at most `|S_tot| + ν(R_H)`. -/
lemma matchingNum_starCover_sup_le {N : ℕ} (G R_H : SimpleGraph (Fin N)) (S_tot : Finset (Fin N)) :
    let R_S : SimpleGraph (Fin N) :=
      { Adj := fun x y => G.Adj x y ∧ (x ∈ S_tot ∨ y ∈ S_tot)
        symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
        loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
    matchingNum (R_S ⊔ R_H) ≤ S_tot.card + matchingNum R_H := by
  intro R_S
  obtain ⟨M, hMle, hMdeg, hMc⟩ := hasMatchingOfSize_matchingNum (R_S ⊔ R_H)
  let M_S := M ⊓ R_S; let M_H := M ⊓ R_H
  have hMH_le : M_H.edgeSet.ncard ≤ matchingNum R_H :=
    le_matchingNum_of_hasMatchingOfSize ⟨M_H, inf_le_right,
      fun w => by convert le_trans (degree_le_of_le (v := w) inf_le_left) (hMdeg w), rfl⟩
  have hMS_le : M_S.edgeSet.ncard ≤ S_tot.card := by
    have hex : ∀ e ∈ M_S.edgeFinset, ∃ u ∈ S_tot, u ∈ e := fun e he => by
      revert he; induction e using Sym2.ind with | _ a b =>
      intro he
      rcases (mem_edgeFinset.mp he).2.2 with ha' | hb'
      · exact ⟨a, ha', Sym2.mem_mk_left a b⟩
      · exact ⟨b, hb', Sym2.mem_mk_right a b⟩
    choose f hfS hfe using hex
    by_cases hne : M_S.edgeFinset.Nonempty
    · obtain ⟨e0, he0⟩ := hne
      have hinj : Set.InjOn (fun e => if h : e ∈ M_S.edgeFinset then f e h else f e0 he0)
          (M_S.edgeFinset : Set (Sym2 (Fin N))) := by
        intro e1 he1 e2 he2 hEq
        have he1' := Finset.mem_coe.mp he1; have he2' := Finset.mem_coe.mp he2
        dsimp only at hEq; rw [dif_pos he1', dif_pos he2'] at hEq
        set u := f e1 he1'
        have hu1 : u ∈ e1 := hfe e1 he1'; have hu2 : u ∈ e2 := hEq ▸ hfe e2 he2'
        have hnb : ∀ e ∈ M_S.edgeFinset, u ∈ e → ∃ z, M.Adj u z ∧ e = s(u, z) := by
          intro e heM hue; revert heM hue; induction e using Sym2.ind with | _ a' b' =>
          intro heM hue; have h' : M.Adj a' b' := (mem_edgeFinset.mp heM).1
          rcases Sym2.mem_iff.mp hue with rfl | rfl
          · exact ⟨b', h', rfl⟩
          · exact ⟨a', h'.symm, Sym2.eq_swap⟩
        rcases hnb e1 he1' hu1 with ⟨w1, hw1, heq1⟩
        rcases hnb e2 he2' hu2 with ⟨w2, hw2, heq2⟩
        have hcard1 : (M.neighborFinset u).card ≤ 1 := by rw [M.card_neighborFinset_eq_degree]; exact hMdeg u
        have hw12 : w1 = w2 := Finset.card_le_one.mp hcard1 w1 ((mem_neighborFinset ..).mpr hw1)
          w2 ((mem_neighborFinset ..).mpr hw2)
        rw [heq1, heq2, hw12]
      have hc := Finset.card_le_card_of_injOn _ (fun e he => by
        have he' := Finset.mem_coe.mp he; rw [dif_pos he']
        exact Finset.mem_coe.mpr (hfS e he')) hinj
      have hEqM : M_S.edgeFinset.card = M_S.edgeSet.ncard := by rw [← M_S.coe_edgeFinset, Set.ncard_coe_finset]
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hEqM : M_S.edgeFinset.card = M_S.edgeSet.ncard := by rw [← M_S.coe_edgeFinset, Set.ncard_coe_finset]
      rw [hne] at hEqM; simp at hEqM; omega
  have hcov : M.edgeFinset ⊆ M_S.edgeFinset ∪ M_H.edgeFinset := fun e he => by
    revert he; induction e using Sym2.ind with | _ a b =>
    intro he; have hab := mem_edgeFinset.mp he
    rcases hMle hab with h1 | h2
    · exact Finset.mem_union_left _ (mem_edgeFinset.mpr ⟨hab, h1⟩)
    · exact Finset.mem_union_right _ (mem_edgeFinset.mpr ⟨hab, h2⟩)
  have hc := le_trans (Finset.card_le_card hcov) (Finset.card_union_le ..)
  have h1 : M.edgeFinset.card = M.edgeSet.ncard := by rw [← M.coe_edgeFinset, Set.ncard_coe_finset]
  have h2 : M_S.edgeFinset.card = M_S.edgeSet.ncard := by rw [← M_S.coe_edgeFinset, Set.ncard_coe_finset]
  have h3 : M_H.edgeFinset.card = M_H.edgeSet.ncard := by rw [← M_H.coe_edgeFinset, Set.ncard_coe_finset]
  omega

/-- Universal `H_out + b_2` blue `b_x` bound for any `S_X ⊆ X`, `S_U ⊆ U`, `R_H ≤ H_2`. -/
theorem leaf2_bx_Hout_blue_of_S_RH {N D : ℕ} (hD : 4 ≤ D)
    {G : SimpleGraph (Fin N)} {K_star X : Finset (Fin N)}
    {Us : ℕ → Finset (Fin N)}
    (hUs_deg : ∀ h ∈ Finset.Icc 3 D, ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X)
        (if h ≤ D - 1 then Us h else ∅)).degree w ≤ h - 1)
    {a_x b_x : List ℕ} (ha : IsValidSeq a_x) (hb : IsValidSeq b_x)
    (hG_ax : Arrows G (starForestL a_x) (starForestL b_x))
    {S_X S_U : Finset (Fin N)} (hSX : S_X ⊆ X) (hSU : S_U ⊆ Us 3)
    {R_H : SimpleGraph (Fin N)}
    (hRH_le : R_H ≤ deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us 3))
    (hcap : S_X.card + S_U.card + matchingNum R_H ≤ a_x.length - 1) :
    let H_2 := deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us 3)
    2 * (b_x.length - (X.card - S_X.card) - ((Us 3).card - S_U.card)) +
      (countGe b_x 3 - (X.card - S_X.card) - ((Us 3).card - S_U.card)) +
      (∑ h ∈ Finset.Icc 3 D,
        (countGe b_x h - (X.card - S_X.card) - (if h ≤ D - 1 then (Us h \ S_U).card else 0))) ≤
      K_star.card + bdryEdgeCount (H_2 \ R_H) K_star +
        2 * matchingNum (deleteVertsEdges (H_2 \ R_H) K_star) := by
  intro H_2
  set S_tot := S_X ∪ S_U
  let R_S : SimpleGraph (Fin N) :=
    { Adj := fun x y => G.Adj x y ∧ (x ∈ S_tot ∨ y ∈ S_tot)
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
      loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
  let R := R_S ⊔ R_H
  have hR_le_G : R ≤ G := sup_le (fun _ _ h => h.1) (fun _ _ h => (hRH_le h).1.1.1)
  have hR_nu : matchingNum R < a_x.length := by
    have h1 : matchingNum R ≤ S_tot.card + matchingNum R_H := matchingNum_starCover_sup_le G R_H S_tot
    have h2 : S_tot.card ≤ S_X.card + S_U.card := Finset.card_union_le S_X S_U
    have hax_pos := isValidSeq_length_pos ha; omega
  obtain ⟨cB⟩ : Nonempty ((starForestL b_x).Copy (G \ R)) := by
    rcases hG_ax R hR_le_G with hred | hblue
    · exact absurd hred (not_copy_starForest_of_matchingNum_lt ha hR_nu)
    · exact hblue
  set G' := G \ R_S; set X' := X \ S_X
  let Us' : ℕ → Finset (Fin N) := fun h => Us h \ S_U
  have hG'_notS : ∀ x y, G'.Adj x y → x ∉ S_tot ∧ y ∉ S_tot := fun x y ⟨hGxy, hnotRS⟩ =>
    ⟨fun hx => hnotRS ⟨hGxy, Or.inl hx⟩, fun hy => hnotRS ⟨hGxy, Or.inr hy⟩⟩
  have hEq_GR : G \ R = G' \ R_H := by ext x y; simp only [sdiff_adj, R, sup_adj, G']; tauto
  have hcB' : (starForestL b_x).Copy (G' \ R_H) := by rwa [← hEq_GR]
  have hUs'_deg : ∀ h ∈ Finset.Icc 3 D, ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G' K_star) X')
        (if h ≤ D - 1 then Us' h else ∅)).degree w ≤ h - 1 := by
    intro h hh w
    have hle : deleteVertsEdges (deleteVertsEdges (delIntEdges G' K_star) X')
        (if h ≤ D - 1 then Us' h else ∅) ≤
        deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X)
        (if h ≤ D - 1 then Us h else ∅) := by
      intro x y hxy
      have hG'xy : G'.Adj x y := hxy.1.1.1
      have hnotS := hG'_notS x y hG'xy
      have hxX : x ∉ X := fun hx => by
        by_cases hxS : x ∈ S_X; exact hnotS.1 (Finset.mem_union_left _ hxS)
        exact hxy.1.2.1 (Finset.mem_sdiff.mpr ⟨hx, hxS⟩)
      have hyX : y ∉ X := fun hy => by
        by_cases hyS : y ∈ S_X; exact hnotS.2 (Finset.mem_union_left _ hyS)
        exact hxy.1.2.2 (Finset.mem_sdiff.mpr ⟨hy, hyS⟩)
      refine ⟨⟨⟨hG'xy.1, fun hint => hxy.1.1.2 ⟨hint.1, hint.2.1, hG'xy⟩⟩, hxX, hyX⟩, ?_, ?_⟩
      · by_cases hD1 : h ≤ D - 1
        · rw [if_pos hD1] at hxy ⊢; intro hxU
          by_cases hxS : x ∈ S_U; exact hnotS.1 (Finset.mem_union_right _ hxS)
          exact hxy.2.1 (Finset.mem_sdiff.mpr ⟨hxU, hxS⟩)
        · rw [if_neg hD1]; simp
      · by_cases hD1 : h ≤ D - 1
        · rw [if_pos hD1] at hxy ⊢; intro hyU
          by_cases hyS : y ∈ S_U; exact hnotS.2 (Finset.mem_union_right _ hyS)
          exact hxy.2.2 (Finset.mem_sdiff.mpr ⟨hyU, hyS⟩)
        · rw [if_neg hD1]; simp
    exact le_trans (deg_le_of_le_aux hle w) (hUs_deg h hh w)
  have hbb := blue_bx_Hout_bound hD hUs'_deg hb hcB'
  have hH2'_le : deleteVertsEdges (deleteVertsEdges (delIntEdges G' K_star) X') (Us' 3) \ R_H ≤ H_2 \ R_H := by
    intro x y ⟨hxy, hnotRH⟩
    have hG'xy : G'.Adj x y := hxy.1.1.1
    have hnotS := hG'_notS x y hG'xy
    have hxX : x ∉ X := fun hx => by
      by_cases hxS : x ∈ S_X; exact hnotS.1 (Finset.mem_union_left _ hxS)
      exact hxy.1.2.1 (Finset.mem_sdiff.mpr ⟨hx, hxS⟩)
    have hyX : y ∉ X := fun hy => by
      by_cases hyS : y ∈ S_X; exact hnotS.2 (Finset.mem_union_left _ hyS)
      exact hxy.1.2.2 (Finset.mem_sdiff.mpr ⟨hy, hyS⟩)
    have hxU : x ∉ Us 3 := fun hx => by
      by_cases hxS : x ∈ S_U; exact hnotS.1 (Finset.mem_union_right _ hxS)
      exact hxy.2.1 (Finset.mem_sdiff.mpr ⟨hx, hxS⟩)
    have hyU : y ∉ Us 3 := fun hy => by
      by_cases hyS : y ∈ S_U; exact hnotS.2 (Finset.mem_union_right _ hyS)
      exact hxy.2.2 (Finset.mem_sdiff.mpr ⟨hy, hyS⟩)
    exact ⟨⟨⟨⟨hG'xy.1, fun hint => hxy.1.1.2 ⟨hint.1, hint.2.1, hG'xy⟩⟩, hxX, hyX⟩, hxU, hyU⟩, hnotRH⟩
  have hbdry_le : bdryEdgeCount (deleteVertsEdges (deleteVertsEdges (delIntEdges G' K_star) X') (Us' 3) \ R_H) K_star ≤
      bdryEdgeCount (H_2 \ R_H) K_star := bdryEdgeCount_mono_aux hH2'_le K_star
  have hnu_le : matchingNum (deleteVertsEdges (deleteVertsEdges (deleteVertsEdges (delIntEdges G' K_star) X') (Us' 3) \ R_H) K_star) ≤
      matchingNum (deleteVertsEdges (H_2 \ R_H) K_star) :=
    matchingNum_mono (fun _ _ ⟨h1, h2, h3⟩ => ⟨hH2'_le h1, h2, h3⟩)
  have hX'_card : X'.card = X.card - S_X.card := Finset.card_sdiff_of_subset hSX
  have hU'_card : (Us' 3).card = (Us 3).card - S_U.card := Finset.card_sdiff_of_subset hSU
  rw [hX'_card, hU'_card] at hbb
  exact le_trans hbb (by omega)

/-- Per-layer upper bound `countGe b_x h - r - Us' h ≤ 2 * (w_star - a_x.length + 1)`. -/
theorem leaf2_bx_eh_ub {N D : ℕ}
    {G : SimpleGraph (Fin N)} {K_star X : Finset (Fin N)}
    {Us : ℕ → Finset (Fin N)}
    (hK : OddDegDComp G D K_star)
    (hUs_deg : ∀ h ∈ Finset.Icc 3 D, ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X)
        (if h ≤ D - 1 then Us h else ∅)).degree w ≤ h - 1)
    {a_x b_x : List ℕ} (ha : IsValidSeq a_x)
    (hG_ax : Arrows G (starForestL a_x) (starForestL b_x))
    (hax_le : a_x.length ≤ K_star.card / 2)
    (h : ℕ) (hh : h ∈ Finset.Icc 3 D) :
    countGe b_x h - X.card - (if h ≤ D - 1 then (Us h).card else 0) ≤
      2 * (K_star.card / 2 - a_x.length + 1) := by
  have hKcard : K_star.card = 2 * (K_star.card / 2) + 1 := by rcases hK.hodd with ⟨k, hk⟩; omega
  have hax_pos : 1 ≤ a_x.length := isValidSeq_length_pos ha
  obtain ⟨Q, hQsub, hQcard⟩ := Finset.exists_subset_card_eq (show 2 * (a_x.length - 1) + 1 ≤ K_star.card by omega)
  have hnuQ : matchingNum (inducedOn G Q) < a_x.length := by
    obtain ⟨M, hMle, hMdeg, hMc⟩ := hasMatchingOfSize_matchingNum (inducedOn G Q)
    have hsum := M.sum_degrees_eq_twice_card_edges
    have hdeg_out : ∀ v ∉ Q, M.degree v = 0 := fun v hv => by
      rw [← M.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro w hw; exact hv (hMle ((mem_neighborFinset ..).mp hw)).1
    have hsumQ : ∑ v ∈ Q, M.degree v = 2 * M.edgeFinset.card := by
      rw [← hsum]; exact Finset.sum_subset (Finset.subset_univ Q) (fun v _ hv => hdeg_out v hv)
    have hle : ∑ v ∈ Q, M.degree v ≤ Q.card := by
      calc ∑ v ∈ Q, M.degree v ≤ ∑ _v ∈ Q, 1 := Finset.sum_le_sum (fun v _ => hMdeg v)
        _ = Q.card := by simp
    have hMeq : M.edgeFinset.card = M.edgeSet.ncard := by rw [← M.coe_edgeFinset, Set.ncard_coe_finset]
    omega
  obtain ⟨cBQ⟩ : Nonempty ((starForestL b_x).Copy (G \ inducedOn G Q)) := by
    rcases hG_ax (inducedOn G Q) (fun _ _ h => h.2.2) with hred | hblue
    · exact absurd hred (not_copy_starForest_of_matchingNum_lt ha hnuQ)
    · exact hblue
  have hcb := clique_red_blue_vstar_bound_exact hQsub le_rfl (by have := (Finset.mem_Icc.mp hh).1; omega)
    (hUs_deg h hh) cBQ
  by_cases hD1 : h ≤ D - 1
  · rw [if_pos hD1] at hcb ⊢; omega
  · rw [if_neg hD1] at hcb ⊢; simp at hcb; omega

/-- Helper: extract the `2 * EC` lower bound from `blue_bx_Hout_bound`'s LHS. -/
private lemma bx_lhs_EC_ge {N D : ℕ} (hD : 4 ≤ D)
    {K_star X : Finset (Fin N)} {Us : ℕ → Finset (Fin N)}
    {b_x : List ℕ} {a_x_len : ℕ} {C_T : Finset ℕ}
    (hCT_sub : C_T ⊆ Finset.Icc 3 D) (hCT_ne : C_T.Nonempty)
    {S_X S_U : Finset (Fin N)} (hSX : S_X ⊆ X) (hSU : S_U ⊆ Us 3)
    (hCT_gt : ∀ h ∈ C_T, K_star.card / 2 + X.card + (if h ≤ D - 1 then (Us h).card else 0) <
      a_x_len + countGe b_x h - 1)
    (hax_le : a_x_len ≤ K_star.card / 2)
    (heh_ub : ∀ h ∈ Finset.Icc 3 D, countGe b_x h - X.card - (if h ≤ D - 1 then (Us h).card else 0) ≤
      2 * (K_star.card / 2 - a_x_len + 1)) :
    (3 ∈ C_T → 2 * (∑ h ∈ C_T, (a_x_len + countGe b_x h - 1 - (K_star.card / 2 + X.card) -
          (if h ≤ D - 1 then (Us h).card else 0))) +
        2 * (K_star.card / 2 - a_x_len + 1) + 2 * (S_X.card + S_U.card) ≤
        (countGe b_x 3 - (X.card - S_X.card) - ((Us 3).card - S_U.card)) +
        (∑ h ∈ Finset.Icc 3 D,
          (countGe b_x h - (X.card - S_X.card) - (if h ≤ D - 1 then (Us h \ S_U).card else 0)))) ∧
    (3 ∉ C_T → 2 * (∑ h ∈ C_T, (a_x_len + countGe b_x h - 1 - (K_star.card / 2 + X.card) -
          (if h ≤ D - 1 then (Us h).card else 0))) +
        2 * (countGe b_x 3 - (X.card - S_X.card) - ((Us 3).card - S_U.card)) + S_X.card ≤
        (countGe b_x 3 - (X.card - S_X.card) - ((Us 3).card - S_U.card)) +
        (∑ h ∈ Finset.Icc 3 D,
          (countGe b_x h - (X.card - S_X.card) - (if h ≤ D - 1 then (Us h \ S_U).card else 0)))) := by
  have hSX_le : S_X.card ≤ X.card := Finset.card_le_card hSX
  have hSU_le : S_U.card ≤ (Us 3).card := Finset.card_le_card hSU
  have hpt_CT : ∀ h ∈ C_T,
      2 * (a_x_len + countGe b_x h - 1 - (K_star.card / 2 + X.card) - (if h ≤ D - 1 then (Us h).card else 0)) + S_X.card ≤
        countGe b_x h - (X.card - S_X.card) - (if h ≤ D - 1 then (Us h \ S_U).card else 0) := by
    intro h hh; have hgt := hCT_gt h hh; have hub := heh_ub h (hCT_sub hh)
    have hUle : (if h ≤ D - 1 then (Us h \ S_U).card else 0) ≤ (if h ≤ D - 1 then (Us h).card else 0) := by
      split_ifs; exact Finset.card_le_card Finset.sdiff_subset; exact le_rfl
    omega
  constructor
  · intro h3
    have hsum_er : ∑ h ∈ C_T.erase 3,
        2 * (a_x_len + countGe b_x h - 1 - (K_star.card / 2 + X.card) - (if h ≤ D - 1 then (Us h).card else 0)) ≤
        ∑ h ∈ C_T.erase 3,
          (countGe b_x h - (X.card - S_X.card) - (if h ≤ D - 1 then (Us h \ S_U).card else 0)) :=
      Finset.sum_le_sum (fun h hh => le_trans (Nat.le_add_right ..) (hpt_CT h (Finset.mem_of_mem_erase hh)))
    have h3_gt := hCT_gt 3 h3; rw [if_pos (by omega : 3 ≤ D - 1)] at h3_gt
    have hsum_ge := Finset.sum_le_sum_of_subset (f := fun h =>
      countGe b_x h - (X.card - S_X.card) - (if h ≤ D - 1 then (Us h \ S_U).card else 0)) hCT_sub
    have hadd1 := Finset.add_sum_erase C_T
      (fun h => countGe b_x h - (X.card - S_X.card) - (if h ≤ D - 1 then (Us h \ S_U).card else 0)) h3
    have hadd2 := Finset.add_sum_erase C_T
      (fun h => a_x_len + countGe b_x h - 1 - (K_star.card / 2 + X.card) - (if h ≤ D - 1 then (Us h).card else 0)) h3
    rw [← Finset.mul_sum] at hsum_er
    rw [if_pos (by omega : 3 ≤ D - 1), Finset.card_sdiff_of_subset hSU] at hadd1
    rw [if_pos (by omega : 3 ≤ D - 1)] at hadd2
    omega
  · intro h3not
    obtain ⟨h0, hh0⟩ := hCT_ne
    have h1 := Finset.add_sum_erase C_T
      (fun h => a_x_len + countGe b_x h - 1 - (K_star.card / 2 + X.card) - (if h ≤ D - 1 then (Us h).card else 0)) hh0
    have h2 := Finset.add_sum_erase C_T
      (fun h => countGe b_x h - (X.card - S_X.card) - (if h ≤ D - 1 then (Us h \ S_U).card else 0)) hh0
    have hpt0 := hpt_CT h0 hh0
    have hrest : ∑ h ∈ C_T.erase h0,
        2 * (a_x_len + countGe b_x h - 1 - (K_star.card / 2 + X.card) - (if h ≤ D - 1 then (Us h).card else 0)) ≤
        ∑ h ∈ C_T.erase h0,
          (countGe b_x h - (X.card - S_X.card) - (if h ≤ D - 1 then (Us h \ S_U).card else 0)) :=
      Finset.sum_le_sum (fun h hh => le_trans (Nat.le_add_right ..) (hpt_CT h (Finset.mem_of_mem_erase hh)))
    rw [← Finset.mul_sum] at hrest
    have hsub : insert 3 C_T ⊆ Finset.Icc 3 D :=
      Finset.insert_subset_iff.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, hCT_sub⟩
    have hsum_ge := Finset.sum_le_sum_of_subset (f := fun h =>
      countGe b_x h - (X.card - S_X.card) - (if h ≤ D - 1 then (Us h \ S_U).card else 0)) hsub
    rw [Finset.sum_insert h3not, if_pos (by omega : 3 ≤ D - 1), Finset.card_sdiff_of_subset hSU] at hsum_ge
    omega

/-- Helper: construct `R_H ≤ H_2` removing all of `H_out` plus `q_b` boundary edges (`R1_over`). -/
private lemma exists_RH_remove_Hout_and_bdry {N : ℕ} {G : SimpleGraph (Fin N)}
    {K_star X U : Finset (Fin N)} {q_b : ℕ}
    (hqb : q_b ≤ bdryEdgeCount (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) U) K_star) :
    let H_2 := deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) U
    let H_out := deleteVertsEdges H_2 K_star
    ∃ R_H : SimpleGraph (Fin N), R_H ≤ H_2 ∧ matchingNum R_H ≤ matchingNum H_out + q_b ∧
      matchingNum (deleteVertsEdges (H_2 \ R_H) K_star) = 0 ∧
      bdryEdgeCount (H_2 \ R_H) K_star ≤ bdryEdgeCount H_2 K_star - q_b := by
  intro H_2 H_out
  set E_b := H_2.edgeFinset.filter (fun e => ∃ v ∈ K_star, v ∈ e)
  obtain ⟨E_sub, hEsub, hEcard⟩ := Finset.exists_subset_card_eq (show q_b ≤ E_b.card from hqb)
  let R_b : SimpleGraph (Fin N) := SimpleGraph.fromEdgeSet (E_sub : Set (Sym2 (Fin N)))
  have hRb_le : R_b ≤ H_2 := fun x y ⟨hmem, _⟩ => mem_edgeFinset.mp (Finset.mem_filter.mp (hEsub hmem)).1
  let R_H : SimpleGraph (Fin N) := H_out ⊔ R_b
  refine ⟨R_H, sup_le (deleteVertsEdges_le H_2 K_star) hRb_le, ?_, ?_, ?_⟩
  · obtain ⟨M, hMle, hMdeg, hMc⟩ := hasMatchingOfSize_matchingNum R_H
    let M₁ := M ⊓ H_out; let M₂ := M ⊓ R_b
    have h1 : M₁.edgeSet.ncard ≤ matchingNum H_out :=
      le_matchingNum_of_hasMatchingOfSize ⟨M₁, inf_le_right,
        fun v => by convert le_trans (degree_le_of_le (v := v) inf_le_left) (hMdeg v), rfl⟩
    have h2 : M₂.edgeFinset ⊆ E_sub := fun e he => by
      revert he; induction e using Sym2.ind with | _ a b => intro he; exact (mem_edgeFinset.mp he).2.1
    have h2c := Finset.card_le_card h2
    have hcov : M.edgeFinset ⊆ M₁.edgeFinset ∪ M₂.edgeFinset := fun e he => by
      revert he; induction e using Sym2.ind with | _ a b =>
      intro he; have hab := mem_edgeFinset.mp he
      rcases hMle hab with ha' | hb'
      · exact Finset.mem_union_left _ (mem_edgeFinset.mpr ⟨hab, ha'⟩)
      · exact Finset.mem_union_right _ (mem_edgeFinset.mpr ⟨hab, hb'⟩)
    have hc := le_trans (Finset.card_le_card hcov) (Finset.card_union_le ..)
    have hMeq : M.edgeFinset.card = M.edgeSet.ncard := by rw [← M.coe_edgeFinset, Set.ncard_coe_finset]
    have hM1eq : M₁.edgeFinset.card = M₁.edgeSet.ncard := by rw [← M₁.coe_edgeFinset, Set.ncard_coe_finset]
    have hM2eq : M₂.edgeFinset.card = M₂.edgeSet.ncard := by rw [← M₂.coe_edgeFinset, Set.ncard_coe_finset]
    omega
  · have hbot : deleteVertsEdges (H_2 \ R_H) K_star = ⊥ := by
      ext x y; simp only [deleteVertsEdges, sdiff_adj, bot_adj, R_H, sup_adj, H_out]; tauto
    rw [hbot]
    obtain ⟨M, hMle, _, hMc⟩ := hasMatchingOfSize_matchingNum (⊥ : SimpleGraph (Fin N))
    have := Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hMle) (Set.toFinite _); simp at this; omega
  · unfold bdryEdgeCount
    have hsub : (H_2 \ R_H).edgeFinset.filter (fun e => ∃ v ∈ K_star, v ∈ e) ⊆ E_b \ E_sub := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨heH, hex⟩
      have hmem : e ∈ (H_2 \ R_H).edgeSet := (H_2 \ R_H).mem_edgeFinset.mp heH
      revert hmem hex; induction e using Sym2.ind with | _ a b =>
      intro hex hmem
      have hab : (H_2 \ R_H).Adj a b := hmem
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨H_2.mem_edgeFinset.mpr hab.1, hex⟩, fun hsub' => ?_⟩
      exact hab.2 (Or.inr ⟨hsub', H_2.ne_of_adj hab.1⟩)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset hEsub, hEcard] at hc
    convert hc

/-- Helper: `HCLOSE` and `HCLOSE_nu` bounds for Case 1+A. -/
theorem leaf2_case1A_HCLOSE {N D : ℕ} (hD : 4 ≤ D)
    {G : SimpleGraph (Fin N)} {K_star X : Finset (Fin N)}
    {Us : ℕ → Finset (Fin N)}
    (hK : OddDegDComp G D K_star)
    (hUs_deg : ∀ h ∈ Finset.Icc 3 D, ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X)
        (if h ≤ D - 1 then Us h else ∅)).degree w ≤ h - 1)
    {a_top b_top a_x b_x : List ℕ}
    (ha_x : IsValidSeq a_x) (hb_x : IsValidSeq b_x)
    (hbx_leD : ∀ i : Fin b_x.length, b_x[i] ≤ D)
    (hG_ax : Arrows G (starForestL a_x) (starForestL b_x))
    (hax_le : a_x.length ≤ K_star.card / 2)
    (hbx_len : a_x.length + b_x.length = a_top.length + b_top.length)
    (hs_gt : K_star.card / 2 + X.card < a_top.length)
    (hcase1A : a_x.length - 1 ≤ X.card + (Us 3).card +
      matchingNum (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us 3)))
    {C_T : Finset ℕ} (hCT_sub : C_T ⊆ Finset.Icc 3 D) (hCT_ne : C_T.Nonempty)
    (hCT_gt : ∀ h ∈ C_T, K_star.card / 2 + X.card + (if h ≤ D - 1 then (Us h).card else 0) <
      a_x.length + countGe b_x h - 1) :
    let H_2 := deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us 3)
    let w := K_star.card / 2; let r := X.card; let U := (Us 3).card
    let sp := a_top.length - (w + r); let t := b_top.length; let g := w - a_x.length
    let EC := ∑ h ∈ C_T, (a_x.length + countGe b_x h - 1 - (w + r) - (if h ≤ D - 1 then (Us h).card else 0))
    (sp + t + tauK H_2 1 + EC + (if 3 ∈ C_T then g + 1 else 0) ≤ U + H_2.edgeSet.ncard + 1) ∧
    (sp + t + EC + (if 3 ∈ C_T then g + 1 else 0) ≤ U + matchingNum H_2 + 2) := by
  intro H_2 w r U sp t g EC
  have hKcard : K_star.card = 2 * w + 1 := by rcases hK.hodd with ⟨k, hk⟩; omega
  have hax_pos : 1 ≤ a_x.length := isValidSeq_length_pos ha_x
  have hbx_eq : b_x.length = sp + t + r + g := by dsimp only [w, r, sp, t, g]; omega
  have hH2_deg2 : ∀ v : Fin N, H_2.degree v ≤ 2 := fun v => by
    have h := hUs_deg 3 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) v
    rw [if_pos (by omega : 3 ≤ D - 1)] at h; exact h
  have heh_ub := fun h hh => leaf2_bx_eh_ub hK hUs_deg ha_x hG_ax hax_le h hh
  have hblue_zero : ∀ (R_H : SimpleGraph (Fin N)), R_H ≤ H_2 → matchingNum R_H ≤ a_x.length - 1 →
      sp + t + EC + (if 3 ∈ C_T then g + 1 else 0) ≤ U + (w - g) + matchingNum (H_2 \ R_H) := by
    intro R_H hRH_le hRH_nu
    obtain ⟨cB⟩ : Nonempty ((starForestL b_x).Copy (G \ R_H)) := by
      rcases hG_ax R_H (fun _ _ h => (hRH_le h).1.1.1) with hred | hblue
      · exact absurd hred (not_copy_starForest_of_matchingNum_lt ha_x (by omega))
      · exact hblue
    have hbb := blue_bx_zero_b_matching_bound hD hUs_deg hb_x hbx_leD cB
    have hec := bx_lhs_EC_ge hD hCT_sub hCT_ne (Finset.empty_subset X) (Finset.empty_subset (Us 3))
      hCT_gt hax_le heh_ub
    simp only [Finset.card_empty, Nat.sub_zero, Finset.sdiff_empty] at hec
    rw [hKcard] at hbb
    change 2 * (b_x.length - r - U) + (countGe b_x 3 - r - U) + _ ≤ 2 * w + 1 + 2 * matchingNum (H_2 \ R_H) at hbb
    by_cases h3 : 3 ∈ C_T
    · rw [if_pos h3]; have h := hec.1 h3; change 2 * EC + 2 * (g + 1) + 0 ≤ _ at h; omega
    · rw [if_neg h3]; have h := hec.2 h3; change 2 * EC + 2 * (countGe b_x 3 - r - U) + 0 ≤ _ at h; omega
  by_cases hax_nu : a_x.length - 1 ≤ matchingNum H_2
  · constructor
    · obtain ⟨R_H, hRH_le, hRH_nu, hRH_bd⟩ := deg_le_two_subgraph_remove H_2 hH2_deg2 (a_x.length - 1)
      rw [Nat.min_eq_left hax_nu] at hRH_bd
      have h1 := hblue_zero R_H hRH_le hRH_nu; dsimp only [w, g] at *; omega
    · obtain ⟨R_H, hRH_le, hRH_nu, hRH_bd⟩ := deg_le_two_nu_split_succ H_2 hH2_deg2 (a_x.length - 1)
      rw [Nat.min_eq_left hax_nu] at hRH_bd
      have h1 := hblue_zero R_H hRH_le hRH_nu; dsimp only [w, g] at *; omega
  · push Not at hax_nu
    have hcase1A' : a_x.length - 1 ≤ r + U + matchingNum H_2 := hcase1A
    set k_S := (a_x.length - 1) - matchingNum H_2
    obtain ⟨S_X, hSX_sub, hSX_c⟩ := Finset.exists_subset_card_eq (Nat.min_le_right k_S r)
    obtain ⟨S_U, hSU_sub, hSU_c⟩ := Finset.exists_subset_card_eq (show k_S - min k_S r ≤ U by omega)
    have hbb := leaf2_bx_Hout_blue_of_S_RH hD hUs_deg ha_x hb_x hG_ax hSX_sub hSU_sub le_rfl
      (by change S_X.card + S_U.card + matchingNum H_2 ≤ _; omega)
    have hec := bx_lhs_EC_ge hD hCT_sub hCT_ne hSX_sub hSU_sub hCT_gt hax_le heh_ub
    have hsdiff : H_2 \ H_2 = ⊥ := sdiff_self
    have hbd0 : bdryEdgeCount (⊥ : SimpleGraph (Fin N)) K_star = 0 := by unfold bdryEdgeCount; simp
    have hnu0 : matchingNum (deleteVertsEdges (⊥ : SimpleGraph (Fin N)) K_star) = 0 := by
      have hEq : deleteVertsEdges (⊥ : SimpleGraph (Fin N)) K_star = ⊥ := by ext x y; simp [deleteVertsEdges]
      rw [hEq]; obtain ⟨M, hMle, _, hMc⟩ := hasMatchingOfSize_matchingNum (⊥ : SimpleGraph (Fin N))
      have := Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hMle) (Set.toFinite _); simp at this; omega
    rw [hKcard] at hbb
    change 2 * (b_x.length - (r - S_X.card) - (U - S_U.card)) + _ + _ ≤
      2 * w + 1 + bdryEdgeCount (H_2 \ H_2) K_star + 2 * matchingNum (deleteVertsEdges (H_2 \ H_2) K_star) at hbb
    rw [hsdiff, hbd0, hnu0] at hbb
    have hnt : matchingNum H_2 + tauK H_2 1 ≤ H_2.edgeSet.ncard := matchingNum_add_tauK_one_le_edges H_2
    by_cases h3 : 3 ∈ C_T
    · have h := hec.1 h3; change 2 * EC + 2 * (g + 1) + 2 * (S_X.card + S_U.card) ≤ _ at h
      rw [if_pos h3]; dsimp only [w, r, U, g] at *; constructor <;> omega
    · have h := hec.2 h3; change 2 * EC + 2 * (countGe b_x 3 - (r - S_X.card) - (U - S_U.card)) + S_X.card ≤ _ at h
      rw [if_neg h3]; dsimp only [w, r, U, g] at *; constructor <;> omega

/-- **Complete Case 1+A `H_out + b_2` 4-Regime + `HCLOSE` Theorem** (shared by Subgoal 3a and 3b). -/
theorem leaf2_case1A_Hout_bounds {N D : ℕ} (hD : 4 ≤ D)
    {G : SimpleGraph (Fin N)} {K_star X : Finset (Fin N)}
    {Us : ℕ → Finset (Fin N)}
    (hK : OddDegDComp G D K_star)
    (hUs_deg : ∀ h ∈ Finset.Icc 3 D, ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X)
        (if h ≤ D - 1 then Us h else ∅)).degree w ≤ h - 1)
    {a_top b_top a_x b_x : List ℕ}
    (ha_x : IsValidSeq a_x) (hb_x : IsValidSeq b_x)
    (hbx_leD : ∀ i : Fin b_x.length, b_x[i] ≤ D)
    (hG_ax : Arrows G (starForestL a_x) (starForestL b_x))
    (hax_le : a_x.length ≤ K_star.card / 2)
    (hbx_len : a_x.length + b_x.length = a_top.length + b_top.length)
    (hs_gt : K_star.card / 2 + X.card < a_top.length)
    (hcase1A : a_x.length - 1 ≤ X.card + (Us 3).card +
      matchingNum (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us 3)))
    {C_T : Finset ℕ} (hCT_sub : C_T ⊆ Finset.Icc 3 D) (hCT_ne : C_T.Nonempty)
    (hCT_gt : ∀ h ∈ C_T, K_star.card / 2 + X.card + (if h ≤ D - 1 then (Us h).card else 0) <
      a_x.length + countGe b_x h - 1) :
    let H_2 := deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us 3)
    let H_out := deleteVertsEdges H_2 K_star
    let w := K_star.card / 2
    let r := X.card
    let U := (Us 3).card
    let sp := a_top.length - (w + r)
    let t := b_top.length
    let g := w - a_x.length
    let cb3 := countGe b_x 3
    let eb3 := cb3 - r - U
    let EC := ∑ h ∈ C_T, (a_x.length + countGe b_x h - 1 - (w + r) - (if h ≤ D - 1 then (Us h).card else 0))
    let nu := matchingNum H_2
    let nu_out := matchingNum H_out
    let b2 := bdryEdgeCount H_2 K_star
    let e := H_2.edgeSet.ncard
    let tau1 := tauK H_2 1
    (sp + t + tau1 + EC + (if 3 ∈ C_T then g + 1 else 0) ≤ U + e + 1) ∧
    (sp + t + EC + (if 3 ∈ C_T then g + 1 else 0) ≤ U + nu + 2) ∧
    ( (r + U ≤ w - g - 1 ∧ w - g - 1 ≤ r + U + nu_out ∧
        (3 ∈ C_T → 2 * sp + 2 * t + 2 * EC + 2 * g + 2 * r ≤ 3 + b2 + 2 * nu_out) ∧
        (3 ∉ C_T → 2 * sp + 2 * t + 2 * cb3 + 2 * EC + r ≤ 5 + 2 * U + b2 + 2 * nu_out)) ∨
      (r + U + nu_out < w - g - 1 ∧
        (3 ∈ C_T → 2 * sp + 2 * t + 3 * r + 3 * g + 2 * EC + U ≤ w + nu_out + b2) ∧
        (3 ∉ C_T → 2 * sp + 2 * t + 2 * r + g + 2 * cb3 + 2 * EC ≤ w + U + nu_out + b2 + 2)) ∨
      (r ≤ w - g - 1 ∧ w - g - 1 < r + U ∧
        (3 ∈ C_T → 2 * sp + 2 * t + 2 * EC + 2 * w ≤ 3 + 2 * U + b2 + 2 * nu_out) ∧
        (3 ∉ C_T → 2 * sp + 2 * t + 2 * eb3 + 2 * EC + r ≤ 3 + 2 * U + b2 + 2 * nu_out ∧
          2 * sp + 2 * t + 2 * cb3 + 2 * w + 2 * EC ≤ 5 + 2 * g + r + 4 * U + b2 + 2 * nu_out)) ∨
      (w - g - 1 < r ∧
        (3 ∈ C_T → 2 * sp + 2 * t + 2 * EC + 2 * w ≤ 3 + 2 * U + b2 + 2 * nu_out) ∧
        (3 ∉ C_T → 2 * sp + 2 * t + 2 * eb3 + 2 * EC + (w - g - 1) ≤ 3 + 2 * U + b2 + 2 * nu_out)) ) := by
  intro H_2 H_out w r U sp t g cb3 eb3 EC nu nu_out b2 e tau1
  have hHCLOSE_both := leaf2_case1A_HCLOSE hD hK hUs_deg ha_x hb_x hbx_leD hG_ax
    hax_le hbx_len hs_gt hcase1A hCT_sub hCT_ne hCT_gt
  refine ⟨hHCLOSE_both.1, hHCLOSE_both.2, ?_⟩
  have hKcard : K_star.card = 2 * w + 1 := by rcases hK.hodd with ⟨k, hk⟩; omega
  have hax_pos : 1 ≤ a_x.length := isValidSeq_length_pos ha_x
  have hbx_eq : b_x.length = sp + t + r + g := by dsimp only [w, r, sp, t, g]; omega
  have hH2_deg2 : ∀ v : Fin N, H_2.degree v ≤ 2 := fun v => by
    have h := hUs_deg 3 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) v
    rw [if_pos (by omega : 3 ≤ D - 1)] at h; exact h
  have hHout_deg2 : ∀ v : Fin N, H_out.degree v ≤ 2 := fun v =>
    deg_le_of_le_aux (deleteVertsEdges_le H_2 K_star) v |>.trans (hH2_deg2 v)
  have heh_ub := fun h hh => leaf2_bx_eh_ub hK hUs_deg ha_x hG_ax hax_le h hh
  have hnu_bot_zero : matchingNum (⊥ : SimpleGraph (Fin N)) = 0 := by
    obtain ⟨M, hMle, _, hMc⟩ := hasMatchingOfSize_matchingNum (⊥ : SimpleGraph (Fin N))
    have := Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hMle) (Set.toFinite _); simp at this; omega
  have hblue_pkg : ∀ (S_X S_U : Finset (Fin N)), S_X ⊆ X → S_U ⊆ Us 3 →
      ∀ (R_H : SimpleGraph (Fin N)), R_H ≤ H_2 → S_X.card + S_U.card + matchingNum R_H ≤ a_x.length - 1 →
      (3 ∈ C_T → 2 * (b_x.length - (r - S_X.card) - (U - S_U.card)) + 2 * EC + 2 * (g + 1) + 2 * (S_X.card + S_U.card) ≤
        2 * w + 1 + bdryEdgeCount (H_2 \ R_H) K_star + 2 * matchingNum (deleteVertsEdges (H_2 \ R_H) K_star)) ∧
      (3 ∉ C_T → 2 * (b_x.length - (r - S_X.card) - (U - S_U.card)) + 2 * EC +
          2 * (cb3 - (r - S_X.card) - (U - S_U.card)) + S_X.card ≤
        2 * w + 1 + bdryEdgeCount (H_2 \ R_H) K_star + 2 * matchingNum (deleteVertsEdges (H_2 \ R_H) K_star)) := by
    intro S_X S_U hSX hSU R_H hRH_le hcap
    have hbb := leaf2_bx_Hout_blue_of_S_RH hD hUs_deg ha_x hb_x hG_ax hSX hSU hRH_le hcap
    have hec := bx_lhs_EC_ge hD hCT_sub hCT_ne hSX hSU hCT_gt hax_le heh_ub
    rw [hKcard] at hbb
    change 2 * (b_x.length - (r - S_X.card) - (U - S_U.card)) + _ + _ ≤
      2 * w + 1 + bdryEdgeCount (H_2 \ R_H) K_star + 2 * matchingNum (deleteVertsEdges (H_2 \ R_H) K_star) at hbb
    exact ⟨fun h3 => by have h := hec.1 h3; change 2 * EC + 2 * (g + 1) + 2 * (S_X.card + S_U.card) ≤ _ at h; omega,
           fun h3 => by have h := hec.2 h3; change 2 * EC + 2 * (cb3 - (r - S_X.card) - (U - S_U.card)) + S_X.card ≤ _ at h; omega⟩
  by_cases hR1 : r + U ≤ w - g - 1
  · by_cases hR1in : w - g - 1 ≤ r + U + nu_out
    · left; refine ⟨hR1, hR1in, ?_⟩
      set q_H := (w - g - 1) - r - U
      obtain ⟨R_H, hRH_le_out, hRH_nu, hRH_bd⟩ := deg_le_two_nu_split_succ H_out hHout_deg2 q_H
      rw [Nat.min_eq_left (show q_H ≤ nu_out by omega)] at hRH_bd
      have hRH_le_H2 : R_H ≤ H_2 := le_trans hRH_le_out (deleteVertsEdges_le H_2 K_star)
      have hpkg := hblue_pkg X (Us 3) Subset.rfl Subset.rfl R_H hRH_le_H2 (by dsimp only [w, r, U, g] at *; omega)
      have hbd_le : bdryEdgeCount (H_2 \ R_H) K_star ≤ b2 :=
        bdryEdgeCount_mono_aux (G₁ := H_2 \ R_H) (G₂ := H_2) (fun _ _ h => h.1) K_star
      have hHout_eq : deleteVertsEdges (H_2 \ R_H) K_star = H_out \ R_H := by
        ext x y; simp only [deleteVertsEdges, sdiff_adj, H_out]; tauto
      rw [hHout_eq] at hpkg
      exact ⟨fun h3 => by have h := hpkg.1 h3; change _ ≤ _ + _ + 2 * matchingNum (H_out \ R_H) at h; change matchingNum (H_out \ R_H) + q_H ≤ nu_out + 1 at hRH_bd; dsimp only [w, r, U, g] at *; omega,
             fun h3 => by have h := hpkg.2 h3; change _ ≤ _ + _ + 2 * matchingNum (H_out \ R_H) at h; change matchingNum (H_out \ R_H) + q_H ≤ nu_out + 1 at hRH_bd; dsimp only [w, r, U, g] at *; omega⟩
    · right; left; push Not at hR1in; refine ⟨hR1in, ?_⟩
      set q_b := (w - g - 1) - r - U - nu_out
      have hnu_bdry : nu ≤ nu_out + b2 := matchingNum_H2_le_Hout_add_bdry (G := G) (K_star := K_star) (X := X) (U := Us 3)
      have hcase1A' : a_x.length - 1 ≤ r + U + nu := hcase1A
      have hqb_le : q_b ≤ b2 := by dsimp only [w, g] at *; omega
      obtain ⟨R_H, hRH_le, hRH_nu, hnu0, hbd_rem⟩ := exists_RH_remove_Hout_and_bdry hqb_le
      change matchingNum R_H ≤ nu_out + q_b at hRH_nu
      have hpkg := hblue_pkg X (Us 3) Subset.rfl Subset.rfl R_H hRH_le (by dsimp only [w, r, U, g] at *; omega)
      rw [hnu0] at hpkg
      change bdryEdgeCount (H_2 \ R_H) K_star ≤ b2 - q_b at hbd_rem
      exact ⟨fun h3 => by have h := hpkg.1 h3; dsimp only [w, r, U, g] at *; omega,
             fun h3 => by have h := hpkg.2 h3; dsimp only [w, r, U, g] at *; omega⟩
  · push Not at hR1
    by_cases hR2 : r ≤ w - g - 1
    · right; right; left; refine ⟨hR2, hR1, ?_⟩
      obtain ⟨S_U, hSU_sub, hSU_c⟩ := Finset.exists_subset_card_eq (show (w - g - 1) - r ≤ U by omega)
      have hpkg := hblue_pkg X S_U Subset.rfl hSU_sub ⊥ bot_le (by rw [hnu_bot_zero]; dsimp only [w, r, U, g] at *; omega)
      have hsdiff : H_2 \ ⊥ = H_2 := by ext x y; simp
      rw [hsdiff] at hpkg
      exact ⟨fun h3 => by have h := hpkg.1 h3; change _ ≤ 2 * w + 1 + b2 + 2 * nu_out at h; dsimp only [w, r, U, g] at *; omega,
             fun h3 => by have h := hpkg.2 h3; change _ ≤ 2 * w + 1 + b2 + 2 * nu_out at h; dsimp only [w, r, U, g, eb3] at *; exact ⟨by omega, by omega⟩⟩
    · right; right; right; push Not at hR2; refine ⟨hR2, ?_⟩
      obtain ⟨S_X, hSX_sub, hSX_c⟩ := Finset.exists_subset_card_eq (show w - g - 1 ≤ r by omega)
      have hpkg := hblue_pkg S_X ∅ hSX_sub (Finset.empty_subset _) ⊥ bot_le (by simp [hnu_bot_zero]; dsimp only [w, r, g] at *; omega)
      have hsdiff : H_2 \ ⊥ = H_2 := by ext x y; simp
      rw [hsdiff] at hpkg
      simp only [Finset.card_empty, Nat.sub_zero] at hpkg
      exact ⟨fun h3 => by have h := hpkg.1 h3; change _ ≤ 2 * w + 1 + b2 + 2 * nu_out at h; dsimp only [w, r, U, g] at *; omega,
             fun h3 => by have h := hpkg.2 h3; change _ ≤ 2 * w + 1 + b2 + 2 * nu_out at h; dsimp only [w, r, U, g, eb3] at *; omega⟩

/-- **Case B `hstar_exp` Blue Bound** (shared by Subgoal 3a and 3b). -/
theorem leaf2_caseB_star_exp_bound {N D : ℕ} (hD : 4 ≤ D)
    {G : SimpleGraph (Fin N)} {K_star X : Finset (Fin N)}
    {Us : ℕ → Finset (Fin N)}
    (hK : OddDegDComp G D K_star)
    (hUs_deg : ∀ h ∈ Finset.Icc 3 D, ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X)
        (if h ≤ D - 1 then Us h else ∅)).degree w ≤ h - 1)
    {a_top b_top a_x b_x : List ℕ}
    (ha_x : IsValidSeq a_x) (hb_x : IsValidSeq b_x)
    (hbx_leD : ∀ i : Fin b_x.length, b_x[i] ≤ D)
    (hG_ax : Arrows G (starForestL a_x) (starForestL b_x))
    (hax_le : a_x.length ≤ K_star.card / 2)
    (hbx_len : a_x.length + b_x.length = a_top.length + b_top.length)
    (hcbx2 : countGe b_x 2 = (a_top.length - a_x.length) + 1)
    (hs_gt : K_star.card / 2 + X.card < a_top.length)
    (hcaseB : X.card + (Us 3).card +
      matchingNum (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us 3)) < a_x.length - 1)
    {C_T : Finset ℕ} (hCT_sub : C_T ⊆ Finset.Icc 3 D) (hCT_ne : C_T.Nonempty)
    (hCT_gt : ∀ h ∈ C_T, K_star.card / 2 + X.card + (if h ≤ D - 1 then (Us h).card else 0) <
      a_x.length + countGe b_x h - 1) :
    let H_2 := deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us 3)
    let w := K_star.card / 2
    let r := X.card
    let U := (Us 3).card
    let sp := a_top.length - (w + r)
    let t := b_top.length
    let g := w - a_x.length
    let cb3 := countGe b_x 3
    let EC := ∑ h ∈ C_T, (a_x.length + countGe b_x h - 1 - (w + r) - (if h ≤ D - 1 then (Us h).card else 0))
    let nu := matchingNum H_2
    (3 ∈ C_T → 2 * g + 3 * sp + 3 * r + 2 * t + 2 * EC ≤ w + 1 + nu) ∧
    (3 ∉ C_T → 2 * g + 3 * sp + 3 * r + 2 * t + cb3 + 2 * EC ≤ w + 1 + U + nu) := by
  intro H_2 w r U sp t g cb3 EC nu
  have hKcard : K_star.card = 2 * w + 1 := by rcases hK.hodd with ⟨k, hk⟩; omega
  have hax_pos : 1 ≤ a_x.length := isValidSeq_length_pos ha_x
  set q_K := (a_x.length - 1) - (r + U + nu)
  obtain ⟨S_Q, hSQ_sub, hSQ_card⟩ := Finset.exists_subset_card_eq (show q_K ≤ K_star.card by dsimp only [w, r, U, nu] at *; omega)
  set S_tot := X ∪ Us 3 ∪ S_Q
  let R_S : SimpleGraph (Fin N) :=
    { Adj := fun x y => G.Adj x y ∧ (x ∈ S_tot ∨ y ∈ S_tot)
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
      loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
  let R := R_S ⊔ H_2
  have hR_le_G : R ≤ G := sup_le (fun _ _ h => h.1) (fun _ _ h => h.1.1.1)
  have hR_nu : matchingNum R < a_x.length := by
    have h1 : matchingNum R ≤ S_tot.card + nu := matchingNum_starCover_sup_le G H_2 S_tot
    have h2 : S_tot.card ≤ r + U + q_K :=
      le_trans (Finset.card_union_le ..) (by have := Finset.card_union_le X (Us 3); dsimp only [r, U]; omega)
    have hcaseB' : r + U + nu < a_x.length - 1 := hcaseB
    omega
  obtain ⟨cB⟩ : Nonempty ((starForestL b_x).Copy (G \ R)) := by
    rcases hG_ax R hR_le_G with hred | hblue
    · exact absurd hred (not_copy_starForest_of_matchingNum_lt ha_x hR_nu)
    · exact hblue
  have hGR_in : ∀ x y, (G \ R).Adj x y → x ∈ K_star \ S_Q ∧ y ∈ K_star \ S_Q := by
    intro x y ⟨hGxy, hnotR⟩
    have hxS : x ∉ S_tot := fun hx => hnotR (Or.inl ⟨hGxy, Or.inl hx⟩)
    have hyS : y ∉ S_tot := fun hy => hnotR (Or.inl ⟨hGxy, Or.inr hy⟩)
    have hKxy : x ∈ K_star ∧ y ∈ K_star := by
      by_contra hnot
      exact hnotR (Or.inr ⟨⟨⟨hGxy, fun hint => hnot ⟨hint.1, hint.2.1⟩⟩,
        fun hx => hxS (Finset.mem_union_left _ (Finset.mem_union_left _ hx)),
        fun hy => hyS (Finset.mem_union_left _ (Finset.mem_union_left _ hy))⟩,
        fun hx => hxS (Finset.mem_union_left _ (Finset.mem_union_right _ hx)),
        fun hy => hyS (Finset.mem_union_left _ (Finset.mem_union_right _ hy))⟩)
    exact ⟨Finset.mem_sdiff.mpr ⟨hKxy.1, fun hx => hxS (Finset.mem_union_right _ hx)⟩,
           Finset.mem_sdiff.mpr ⟨hKxy.2, fun hy => hyS (Finset.mem_union_right _ hy)⟩⟩
  let starV : Fin b_x.length → Finset (Fin N) := fun i =>
    (Finset.univ : Finset (Fin (b_x[i] + 1))).image (fun l => cB ⟨i, l⟩)
  have hSV_disj : ∀ i j : Fin b_x.length, i ≠ j → Disjoint (starV i) (starV j) := by
    intro i j hij; rw [Finset.disjoint_left]; intro z hzi hzj
    rcases Finset.mem_image.mp hzi with ⟨li, _, rfl⟩
    rcases Finset.mem_image.mp hzj with ⟨lj, _, hEq⟩
    exact hij (Sigma.ext_iff.mp (cB.injective hEq.symm)).1
  have hSV_sub : ∀ i : Fin b_x.length, starV i ⊆ K_star \ S_Q := fun i z hz => by
    rcases Finset.mem_image.mp hz with ⟨k, _, rfl⟩
    have hpos : 1 ≤ b_x[i] := isValidSeq_pos hb_x i
    refine Fin.cases ?_ (fun l => ?_) k
    · exact (hGR_in _ _ (cB.toHom.map_rel (starForest_adj_center_leaf (s := b_x.length) (n := fun j => b_x[j]) i ⟨0, hpos⟩))).1
    · exact (hGR_in _ _ (cB.toHom.map_rel (starForest_adj_center_leaf (s := b_x.length) (n := fun j => b_x[j]) i l))).2
  have hSV_card : ∀ i : Fin b_x.length, (starV i).card = b_x[i] + 1 := fun i => by
    have hinj : Function.Injective (fun l : Fin (b_x[i] + 1) => cB ⟨i, l⟩) := fun l₁ l₂ h =>
      eq_of_heq (Sigma.ext_iff.mp (cB.injective h)).2
    dsimp only [starV]; rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hsum_le : ∑ i : Fin b_x.length, (b_x[i] + 1) ≤ (K_star \ S_Q).card := by
    calc ∑ i : Fin b_x.length, (b_x[i] + 1)
        = ∑ i : Fin b_x.length, (starV i).card := Finset.sum_congr rfl (fun i _ => (hSV_card i).symm)
      _ = (Finset.univ.biUnion starV).card := (Finset.card_biUnion (fun i _ j _ hij => hSV_disj i j hij)).symm
      _ ≤ (K_star \ S_Q).card := Finset.card_le_card (Finset.biUnion_subset.mpr fun i _ => hSV_sub i)
  have hsum_eq : ∑ i : Fin b_x.length, (b_x[i] + 1) =
      2 * b_x.length + countGe b_x 2 + ∑ h ∈ Finset.Icc 3 D, countGe b_x h := by
    have hpt : ∀ i : Fin b_x.length,
        b_x[i] + 1 = 2 + (if 2 ≤ b_x[i] then 1 else 0) + ∑ h ∈ Finset.Icc 3 D, (if h ≤ b_x[i] then 1 else 0) := by
      intro i; have hpos := isValidSeq_pos hb_x i; have hleD := hbx_leD i
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      have hfilt : (Finset.Icc 3 D).filter (fun h => h ≤ b_x[i]) = Finset.Icc 3 b_x[i] := by
        ext h; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [hfilt, Nat.card_Icc]; split_ifs <;> omega
    calc ∑ i : Fin b_x.length, (b_x[i] + 1)
        = ∑ i : Fin b_x.length, (2 + (if 2 ≤ b_x[i] then 1 else 0) + ∑ h ∈ Finset.Icc 3 D, (if h ≤ b_x[i] then 1 else 0)) :=
          Finset.sum_congr rfl (fun i _ => hpt i)
      _ = (∑ _ : Fin b_x.length, 2) + (∑ i : Fin b_x.length, if 2 ≤ b_x[i] then 1 else 0) +
          (∑ i : Fin b_x.length, ∑ h ∈ Finset.Icc 3 D, if h ≤ b_x[i] then 1 else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ = 2 * b_x.length + countGe b_x 2 + ∑ h ∈ Finset.Icc 3 D, countGe b_x h := by
          congr 1
          · congr 1
            · simp [mul_comm]
            · rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]; exact (countGe_eq_card_fin b_x 2).symm
          · rw [Finset.sum_comm]
            exact Finset.sum_congr rfl (fun h _ => by
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]; exact (countGe_eq_card_fin b_x h).symm)
  have hKQ : (K_star \ S_Q).card = K_star.card - q_K := by rw [Finset.card_sdiff_of_subset hSQ_sub, hSQ_card]
  have hstar_exp : 2 * g + 3 * sp + 2 * r + 2 * t + ∑ h ∈ Finset.Icc 3 D, countGe b_x h ≤ w + 1 + U + nu := by
    dsimp only [w, r, U, sp, t, g, nu] at *; omega
  have heh_ub := fun h hh => leaf2_bx_eh_ub hK hUs_deg ha_x hG_ax hax_le h hh
  have hpt_CT : ∀ h ∈ C_T,
      2 * (a_x.length + countGe b_x h - 1 - (w + r) - (if h ≤ D - 1 then (Us h).card else 0)) +
        r + (if h ≤ D - 1 then (Us h).card else 0) ≤ countGe b_x h := by
    intro h hh; have hgt := hCT_gt h hh; have hub := heh_ub h (hCT_sub hh); dsimp only [w, r] at *; omega
  constructor
  · intro h3
    have h1 := Finset.add_sum_erase C_T (fun h => countGe b_x h) h3
    have h2 := Finset.add_sum_erase C_T
      (fun h => a_x.length + countGe b_x h - 1 - (w + r) - (if h ≤ D - 1 then (Us h).card else 0)) h3
    have hpt3 := hpt_CT 3 h3; rw [if_pos (by omega : 3 ≤ D - 1)] at hpt3 h2
    have hrest : ∑ h ∈ C_T.erase 3,
        2 * (a_x.length + countGe b_x h - 1 - (w + r) - (if h ≤ D - 1 then (Us h).card else 0)) ≤
        ∑ h ∈ C_T.erase 3, countGe b_x h :=
      Finset.sum_le_sum (fun h hh => le_trans (Nat.le_add_right ..) (le_trans (Nat.le_add_right ..) (hpt_CT h (Finset.mem_of_mem_erase hh))))
    rw [← Finset.mul_sum] at hrest
    have hsub := Finset.sum_le_sum_of_subset (f := fun h => countGe b_x h) hCT_sub
    change _ + _ = EC at h2; omega
  · intro h3not
    obtain ⟨h0, hh0⟩ := hCT_ne
    have h1 := Finset.add_sum_erase C_T (fun h => countGe b_x h) hh0
    have h2 := Finset.add_sum_erase C_T
      (fun h => a_x.length + countGe b_x h - 1 - (w + r) - (if h ≤ D - 1 then (Us h).card else 0)) hh0
    have hpt0 := hpt_CT h0 hh0
    have hrest : ∑ h ∈ C_T.erase h0,
        2 * (a_x.length + countGe b_x h - 1 - (w + r) - (if h ≤ D - 1 then (Us h).card else 0)) ≤
        ∑ h ∈ C_T.erase h0, countGe b_x h :=
      Finset.sum_le_sum (fun h hh => le_trans (Nat.le_add_right ..) (le_trans (Nat.le_add_right ..) (hpt_CT h (Finset.mem_of_mem_erase hh))))
    rw [← Finset.mul_sum] at hrest
    have hsub : insert 3 C_T ⊆ Finset.Icc 3 D :=
      Finset.insert_subset_iff.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, hCT_sub⟩
    have hsum_ge := Finset.sum_le_sum_of_subset (f := fun h => countGe b_x h) hsub
    rw [Finset.sum_insert h3not] at hsum_ge
    change _ + _ = EC at h2; change cb3 + _ ≤ _ at hsum_ge; omega

end Erdos561
