module

public import Erdos561.Gap3.Leaf2.Gap3Leaf2
public import Erdos561.Gap3.Leaf2.Gap3Leaf2RegimeI

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-- Existence of a minimum vertex set `W` of size `tauK H 1` whose deletion leaves `Δ ≤ 1`. -/
lemma exists_tauK1_witness {N : ℕ} (H : SimpleGraph (Fin N)) :
    ∃ W : Finset (Fin N), W.card = tauK H 1 ∧ ∀ v : Fin N, (deleteVertsEdges H W).degree v ≤ 1 := by
  obtain ⟨W, coloring, card⟩ := exists_min_tauAB H 1 0
  exact ⟨W, card, (hasABColoring_zero_iff _ 1).mp coloring⟩

/-- Upper bound `tauK H 1 ≤ W.card` from any witness `W` with `Δ(deleteVertsEdges H W) ≤ 1`. -/
lemma tauK1_le_of_witness {N : ℕ} {H : SimpleGraph (Fin N)} {W : Finset (Fin N)}
    (hdeg : ∀ v : Fin N, (deleteVertsEdges H W).degree v ≤ 1) :
    tauK H 1 ≤ W.card :=
  Nat.sInf_le ⟨W, rfl, (hasABColoring_zero_iff (deleteVertsEdges H W) 1).mpr hdeg⟩

/-- **Degree-`≤ 2` `countGe a 3` Edge Bound**:
Using `deg_le_two_matching_split_3W1_2eHR H_2`:
`2 * a.length + 2 * countGe a 3 ≤ K_star.card + 4 * X.card + 4 * U.card + H_2.edgeSet.ncard`! -/
theorem a_top_deg2_c3_edges_bound {N : ℕ}
    {G : SimpleGraph (Fin N)} {K_star X U : Finset (Fin N)}
    (hH2_deg2 : ∀ v : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) U).degree v ≤ 2)
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hb2 : 2 ≤ b[0]'(isValidSeq_length_pos hb))
    (hArr : Arrows G (starForestL a) (starForestL b)) :
    2 * a.length + 2 * countGe a 3 ≤
      K_star.card + 4 * X.card + 4 * U.card +
        (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) U).edgeSet.ncard := by
  set H := deleteVertsEdges (delIntEdges G K_star) X
  set H_2 := deleteVertsEdges H U
  obtain ⟨M, hM_le, hM_deg, W₁, hHR_deg1, hsplit_e⟩ := deg_le_two_matching_split_3W1_2eHR H_2 hH2_deg2
  set H_R := deleteVertsEdges (H_2 \ M) W₁
  obtain ⟨cA⟩ := copy_left_sdiff_matching hM_deg hb hb2 hArr
  set XU := X ∪ U
  let starV : Fin a.length → Finset (Fin N) := fun i =>
    (Finset.univ : Finset (Fin (a[i] + 1))).image (fun l => cA ⟨i, l⟩)
  have hSV_disj : ∀ i j : Fin a.length, i ≠ j → Disjoint (starV i) (starV j) := fun i j hij =>
    Finset.disjoint_left.mpr (fun w hw1 hw2 => by
      rcases Finset.mem_image.mp hw1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hw2 with ⟨_, _, hEq⟩
      exact hij (congrArg Sigma.fst (cA.injective hEq)).symm)
  let k_i : Fin a.length → ℕ := fun i => (starV i ∩ K_star).card
  let xu_i : Fin a.length → ℕ := fun i => (starV i ∩ XU).card
  let w_i : Fin a.length → ℕ := fun i => (starV i ∩ W₁).card
  let e_i : Fin a.length → ℕ := fun i =>
    if xu_i i = 0 ∧ w_i i = 0 then ((Finset.univ : Finset (Fin a[i])).filter
      (fun l => H_R.Adj (cA ⟨i, 0⟩) (cA ⟨i, l.succ⟩))).card else 0
  have hsum_K : ∑ i : Fin a.length, k_i i ≤ K_star.card := by
    rw [← Finset.card_biUnion (fun i _ j _ hij =>
      Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (hSV_disj i j hij))]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_right))
  have hsum_XU : ∑ i : Fin a.length, xu_i i ≤ XU.card := by
    rw [← Finset.card_biUnion (fun i _ j _ hij =>
      Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (hSV_disj i j hij))]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_right))
  have hsum_W : ∑ i : Fin a.length, w_i i ≤ W₁.card := by
    rw [← Finset.card_biUnion (fun i _ j _ hij =>
      Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (hSV_disj i j hij))]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_right))
  have hsum_e : ∑ i : Fin a.length, e_i i ≤ H_R.edgeSet.ncard := by
    let edgeSet_i : Fin a.length → Finset (Sym2 (Fin N)) := fun i =>
      if xu_i i = 0 ∧ w_i i = 0 then
        ((Finset.univ : Finset (Fin a[i])).filter (fun l => H_R.Adj (cA ⟨i, 0⟩) (cA ⟨i, l.succ⟩))).image
          (fun l => s(cA ⟨i, 0⟩, cA ⟨i, l.succ⟩))
      else ∅
    have hcard_ei : ∀ i : Fin a.length, e_i i = (edgeSet_i i).card := fun i => by
      dsimp only [e_i, edgeSet_i]; split_ifs
      · rw [Finset.card_image_of_injective _ (f := fun l : Fin a[i] => s(cA ⟨i, 0⟩, cA ⟨i, l.succ⟩))
          (fun l₁ l₂ hEq => by
            rcases Sym2.eq_iff.mp hEq with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cA.injective h2)).2)
            · exact absurd (eq_of_heq (Sigma.ext_iff.mp (cA.injective h1)).2).symm (Fin.succ_ne_zero l₂))]
      · simp
    have hdisj_e : ((Finset.univ : Finset (Fin a.length)) : Set (Fin a.length)).PairwiseDisjoint edgeSet_i := by
      intro i _ j _ hij; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro e he1 he2
      dsimp only [edgeSet_i] at he1 he2; split_ifs at he1 with h1
      · split_ifs at he2 with h2
        · rcases Finset.mem_image.mp he1 with ⟨l₁, _, rfl⟩
          rcases Finset.mem_image.mp he2 with ⟨l₂, _, hEq⟩
          rcases Sym2.eq_iff.mp hEq with ⟨h0, _⟩ | ⟨h0, _⟩
          · exact hij (congrArg Sigma.fst (cA.injective h0)).symm
          · exact hij (congrArg Sigma.fst (cA.injective h0)).symm
        · exact Finset.notMem_empty _ he2
      · exact Finset.notMem_empty _ he1
    have hsub_e : Finset.univ.biUnion edgeSet_i ⊆ H_R.edgeFinset := by
      intro e he; rcases Finset.mem_biUnion.mp he with ⟨i, _, hi⟩
      dsimp only [edgeSet_i] at hi; split_ifs at hi with h0
      · rcases Finset.mem_image.mp hi with ⟨l, hl, rfl⟩
        exact mem_edgeFinset.mpr (Finset.mem_filter.mp hl).2
      · exact absurd hi (Finset.notMem_empty _)
    have hc := Finset.card_le_card hsub_e
    rw [Finset.card_biUnion hdisj_e] at hc
    have hHR_c : H_R.edgeFinset.card = H_R.edgeSet.ncard := by rw [← H_R.coe_edgeFinset, Set.ncard_coe_finset]
    calc ∑ i : Fin a.length, e_i i = ∑ i : Fin a.length, (edgeSet_i i).card := Finset.sum_congr rfl (fun i _ => hcard_ei i)
      _ ≤ H_R.edgeSet.ncard := by omega
  have hpt : ∀ i : Fin a.length,
      2 + (if 3 ≤ a[i] then 2 else 0) ≤ k_i i + 4 * xu_i i + 3 * w_i i + 2 * e_i i := fun i => by
    by_cases hxu : xu_i i = 0
    · have hnotXU : ∀ k : Fin (a[i] + 1), cA ⟨i, k⟩ ∉ XU := fun k hk => by
        have hpos : 1 ≤ xu_i i := Finset.card_pos.mpr ⟨cA ⟨i, k⟩,
          Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩, hk⟩⟩
        omega
      by_cases hw : w_i i = 0
      · have hnotW : ∀ k : Fin (a[i] + 1), cA ⟨i, k⟩ ∉ W₁ := fun k hk => by
          have hpos : 1 ≤ w_i i := Finset.card_pos.mpr ⟨cA ⟨i, k⟩,
            Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩, hk⟩⟩
          omega
        -- Every edge of star `i` is EITHER inside `K_star` OR in `H_R` (`Δ(H_R) ≤ 1`, so `e_i i ≤ 1`)!
        have hei_le1 : e_i i ≤ 1 := by
          dsimp only [e_i]; rw [if_pos ⟨hxu, hw⟩]
          have hsub : ((Finset.univ : Finset (Fin a[i])).filter (fun l => H_R.Adj (cA ⟨i, 0⟩) (cA ⟨i, l.succ⟩))).image
              (fun l => cA ⟨i, l.succ⟩) ⊆ H_R.neighborFinset (cA ⟨i, 0⟩) := fun z hz => by
            rcases Finset.mem_image.mp hz with ⟨l, hl, rfl⟩
            exact (mem_neighborFinset ..).mpr (Finset.mem_filter.mp hl).2
          have hinj : Function.Injective (fun l : Fin a[i] => cA ⟨i, l.succ⟩) := fun l₁ l₂ h =>
            Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cA.injective h)).2)
          have hc := Finset.card_le_card hsub
          rw [Finset.card_image_of_injective _ hinj, H_R.card_neighborFinset_eq_degree] at hc
          exact le_trans hc (hHR_deg1 _)
        have hleaf_cov : ∀ l : Fin a[i], (cA ⟨i, 0⟩ ∈ K_star ∧ cA ⟨i, l.succ⟩ ∈ K_star) ∨
            H_R.Adj (cA ⟨i, 0⟩) (cA ⟨i, l.succ⟩) := fun l => by
          by_cases hK2 : cA ⟨i, 0⟩ ∈ K_star ∧ cA ⟨i, l.succ⟩ ∈ K_star
          · exact Or.inl hK2
          · right
            have hadj := cA.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)
            have h0 := hnotXU 0; have hl := hnotXU l.succ
            simp only [XU, Finset.mem_union, not_or] at h0 hl
            exact ⟨⟨⟨⟨(delIntEdges_adj ..).mpr ⟨hadj.1, hK2⟩, h0.1, hl.1⟩, h0.2, hl.2⟩, hadj.2⟩,
              hnotW 0, hnotW l.succ⟩
        by_cases h3 : 3 ≤ a[i]
        · rw [if_pos h3]
          -- Since `a[i] ≥ 3` and `e_i i ≤ 1`, center MUST be in `K_star` and at least `a[i] - e_i i` leaves in `K_star`!
          have he_cnt : ((Finset.univ : Finset (Fin a[i])).filter
              (fun l => H_R.Adj (cA ⟨i, 0⟩) (cA ⟨i, l.succ⟩))).card = e_i i := by
            dsimp only [e_i]; rw [if_pos ⟨hxu, hw⟩]
          have hex_K : ∃ l : Fin a[i], ¬ H_R.Adj (cA ⟨i, 0⟩) (cA ⟨i, l.succ⟩) := by
            by_contra hall; push Not at hall
            have heq : (Finset.univ : Finset (Fin a[i])).filter (fun l => H_R.Adj (cA ⟨i, 0⟩) (cA ⟨i, l.succ⟩)) = Finset.univ := by
              ext l; simp [hall l]
            rw [heq, Finset.card_univ, Fintype.card_fin] at he_cnt; omega
          obtain ⟨l_in, hl_in⟩ := hex_K
          have hc0K : cA ⟨i, 0⟩ ∈ K_star := ((hleaf_cov l_in).elim id (fun h => absurd h hl_in)).1
          let L_in := (Finset.univ : Finset (Fin a[i])).filter (fun l => ¬ H_R.Adj (cA ⟨i, 0⟩) (cA ⟨i, l.succ⟩))
          have hsubK : insert (cA ⟨i, 0⟩) (L_in.image (fun l => cA ⟨i, l.succ⟩)) ⊆ starV i ∩ K_star := fun z hz => by
            rcases Finset.mem_insert.mp hz with rfl | h2
            · exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, hc0K⟩
            · rcases Finset.mem_image.mp h2 with ⟨l, hl, rfl⟩
              have hlK := ((hleaf_cov l).elim id (fun h => absurd h (Finset.mem_filter.mp hl).2)).2
              exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l.succ, Finset.mem_univ _, rfl⟩, hlK⟩
          have hnot0 : cA ⟨i, 0⟩ ∉ L_in.image (fun l => cA ⟨i, l.succ⟩) := fun hm => by
            rcases Finset.mem_image.mp hm with ⟨l, _, hEq⟩
            exact Fin.succ_ne_zero l (eq_of_heq (Sigma.ext_iff.mp (cA.injective hEq)).2)
          have hinj : Function.Injective (fun l : Fin a[i] => cA ⟨i, l.succ⟩) := fun l₁ l₂ h =>
            Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cA.injective h)).2)
          have hc := Finset.card_le_card hsubK
          rw [Finset.card_insert_of_notMem hnot0, Finset.card_image_of_injective _ hinj] at hc
          have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin a[i])))
            (p := fun l => H_R.Adj (cA ⟨i, 0⟩) (cA ⟨i, l.succ⟩))
          rw [Finset.card_univ, Fintype.card_fin, he_cnt] at hpart
          change e_i i + L_in.card = a[i] at hpart
          change L_in.card + 1 ≤ k_i i at hc; omega
        · rw [if_neg h3, add_zero]
          by_cases he0 : e_i i = 0
          · let l0 : Fin a[i] := ⟨0, isValidSeq_pos ha i⟩
            have hnotHR : ¬ H_R.Adj (cA ⟨i, 0⟩) (cA ⟨i, l0.succ⟩) := fun h => by
              have hpos : 1 ≤ e_i i := by
                dsimp only [e_i]; rw [if_pos ⟨hxu, hw⟩]
                exact Finset.card_pos.mpr ⟨l0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
              omega
            have hK2 := (hleaf_cov l0).elim id (fun h => absurd h hnotHR)
            have hne : cA ⟨i, 0⟩ ≠ cA ⟨i, l0.succ⟩ := fun h =>
              Fin.succ_ne_zero l0 (eq_of_heq (Sigma.ext_iff.mp (cA.injective h.symm)).2)
            have hsub : ({cA ⟨i, 0⟩, cA ⟨i, l0.succ⟩} : Finset (Fin N)) ⊆ starV i ∩ K_star := fun z hz => by
              rcases Finset.mem_insert.mp hz with rfl | h2
              · exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, hK2.1⟩
              · rw [Finset.mem_singleton.mp h2]
                exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l0.succ, Finset.mem_univ _, rfl⟩, hK2.2⟩
            have hc := Finset.card_le_card hsub; rw [Finset.card_pair hne] at hc; change _ ≤ k_i i at hc; omega
          · omega
      · -- `xu_i i = 0` and `w_i i ≥ 1`! If `a[i] ≥ 3`, center MUST be in `K_star` (since `Δ(H_2) ≤ 2`), so `k_i i ≥ 1`!
        by_cases h3 : 3 ≤ a[i]
        · rw [if_pos h3]
          have hc0K : cA ⟨i, 0⟩ ∈ K_star := by
            by_contra hnotK
            have hsub : (Finset.univ : Finset (Fin a[i])).image (fun l => cA ⟨i, l.succ⟩) ⊆
                H_2.neighborFinset (cA ⟨i, 0⟩) := fun z hz => by
              rcases Finset.mem_image.mp hz with ⟨l, _, rfl⟩
              have hadj := (cA.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)).1
              have h0 := hnotXU 0; have hl := hnotXU l.succ
              simp only [XU, Finset.mem_union, not_or] at h0 hl
              exact (mem_neighborFinset ..).mpr ⟨⟨(delIntEdges_adj ..).mpr ⟨hadj, fun h => hnotK h.1⟩, h0.1, hl.1⟩, h0.2, hl.2⟩
            have hinj : Function.Injective (fun l : Fin a[i] => cA ⟨i, l.succ⟩) := fun l₁ l₂ h =>
              Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cA.injective h)).2)
            have hc := Finset.card_le_card hsub
            rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
                H_2.card_neighborFinset_eq_degree] at hc
            have h2 := hH2_deg2 (cA ⟨i, 0⟩); omega
          have hki1 : 1 ≤ k_i i := Finset.card_pos.mpr ⟨cA ⟨i, 0⟩,
            Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, hc0K⟩⟩
          omega
        · rw [if_neg h3]; omega
    · split_ifs <;> omega
  have hsum_pt := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin a.length))) (fun i _ => hpt i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_pt
  have h2s : ∑ _i : Fin a.length, (2 : ℕ) = 2 * a.length := by simp [mul_comm]
  have h2c3 : ∑ i : Fin a.length, (if 3 ≤ a[i] then (2 : ℕ) else 0) = 2 * countGe a 3 := by
    rw [countGe_eq_card_fin, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [h2s, h2c3] at hsum_pt
  have hXU_le : XU.card ≤ X.card + U.card := Finset.card_union_le X U
  linarith only [hsum_pt, hsum_K, hsum_XU, hsum_W, hsum_e, hXU_le, hsplit_e]


/-- For any graph `H` on `Fin N` with maximum degree `≤ 2`, `tauK H 1 ≤ matchingNum H`. -/
theorem deg_le_two_tauK1_le_matchingNum {N : ℕ} {H : SimpleGraph (Fin N)}
    (hdeg : ∀ v : Fin N, H.degree v ≤ 2) :
    tauK H 1 ≤ matchingNum H := by
  obtain ⟨M, sub, matching, W, _, paid⟩ := deg_le_two_matching_split_3W1_2eHR H hdeg
  let H' := deleteVertsEdges H W
  let M' := deleteVertsEdges M W
  have sub' : M' ≤ H' := fun _ _ h => ⟨sub h.1, h.2⟩
  have rem : H' \ M' = deleteVertsEdges (H \ M) W := by
    ext x y
    simp only [H', M', deleteVertsEdges, SimpleGraph.sdiff_adj]
    tauto
  have eM' : M'.edgeSet.ncard ≤ matchingNum H' :=
    le_matchingNum_of_hasMatchingOfSize ⟨M', sub', fun v =>
      (degree_le_of_le (deleteVertsEdges_le M W)).trans (matching v), rfl⟩
  have eM : M.edgeSet.ncard ≤ matchingNum H :=
    le_matchingNum_of_hasMatchingOfSize ⟨M, sub, fun v => by convert matching v, rfl⟩
  have split := edge_count_sdiff_add sub'
  rw [rem] at split
  have after := matchingNum_add_tauK_one_le_edges H'
  have before := tauK_le_card_add_deleteVertsEdges H W 1
  have losses := edge_count_le_deg_mul_card_add_delete (H \ M)
    (fun v => by convert (degree_le_of_le (G := H \ M) (H := H) sdiff_le).trans (hdeg v); rfl) W
  have all := edge_count_sdiff_add sub
  change tauK H 1 ≤ W.card + tauK H' 1 at before
  omega

/-- Shared Case B setup: proves `(★)` (`2 * b_x.length + countGe b_x 2 + ∑_{3..D} countGe b_x h + delta ≤ 2 * w_star + 1`)
and `he_ub` (`∀ h ∈ Icc 3 D, countGe b_x h ≤ X.card + |Us' h| + 2 * (g + 1)`). -/
theorem u1_caseB_bx_star_and_he_ub {N D : ℕ} (hD : 4 ≤ D)
    {G : SimpleGraph (Fin N)} {K_star X : Finset (Fin N)} (hK : OddDegDComp G D K_star)
    {Us : ℕ → Finset (Fin N)}
    (hUs_deg : ∀ h ∈ Finset.Icc 3 D, ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (if h ≤ D - 1 then Us h else ∅)).degree w ≤ h - 1)
    {a_x b_x : List ℕ} (ha_x : IsValidSeq a_x) (hb_x : IsValidSeq b_x)
    (hb_x_leD : ∀ i : Fin b_x.length, b_x[i] ≤ D)
    (hArr_x : Arrows G (starForestL a_x) (starForestL b_x))
    (hax_le : a_x.length ≤ K_star.card / 2)
    (hcaseB : X.card + (Us 3).card +
      matchingNum (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us 3)) <
      a_x.length - 1) :
    (2 * b_x.length + countGe b_x 2 + (∑ h ∈ Finset.Icc 3 D, countGe b_x h) +
      (a_x.length - 1 - (X.card + (Us 3).card +
        matchingNum (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us 3)))) ≤
      2 * (K_star.card / 2) + 1) ∧
    (∀ h ∈ Finset.Icc 3 D,
      countGe b_x h ≤ X.card + (if h ≤ D - 1 then (Us h).card else 0) + 2 * (K_star.card / 2 - a_x.length + 1)) := by
  set w_star := K_star.card / 2
  set r := X.card
  set H := deleteVertsEdges (delIntEdges G K_star) X
  set U := Us 3
  set H_2 := deleteVertsEdges H U
  set ax := a_x.length
  set delta := ax - 1 - (r + U.card + matchingNum H_2)
  have hK_card : K_star.card = 2 * w_star + 1 := by have := oddDegDComp_card_eq hK; omega
  constructor
  · have hSK_le : delta ≤ K_star.card := by omega
    obtain ⟨S_K, hSK_sub, hSK_card⟩ := Finset.exists_subset_card_eq hSK_le
    set V_cov := X ∪ U ∪ S_K
    let R_all : SimpleGraph (Fin N) :=
      { Adj := fun x y => G.Adj x y ∧ (x ∈ V_cov ∨ y ∈ V_cov ∨ H_2.Adj x y)
        symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by rcases h2 with h | h | h; exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr h.symm)⟩⟩
        loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
    have hRall_le : R_all ≤ G := fun _ _ h => h.1
    have hRall_nu : matchingNum R_all < ax := by
      obtain ⟨M, hMle, hMdeg, hMc⟩ := hasMatchingOfSize_matchingNum R_all
      let M_H2 : SimpleGraph (Fin N) :=
        { Adj := fun x y => M.Adj x y ∧ x ∉ V_cov ∧ y ∉ V_cov
          symm := ⟨fun _ _ ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩⟩
          loopless := ⟨fun x h => M.loopless.irrefl x h.1⟩ }
      have hMH2_le : M_H2 ≤ H_2 := fun x y ⟨hMxy, hx, hy⟩ =>
        (hMle hMxy).2.elim (fun h => absurd h hx) (fun h => h.elim (fun h' => absurd h' hy) id)
      have hMH2_deg : ∀ v : Fin N, M_H2.degree v ≤ 1 := fun v =>
        le_trans (degree_le_of_le (fun _ _ h => h.1)) (hMdeg v)
      have hMH2_nu := le_matchingNum_of_hasMatchingOfSize ⟨M_H2, hMH2_le, fun v => by convert hMH2_deg v, rfl⟩
      have hsub : M.edgeFinset ⊆ M_H2.edgeFinset ∪ V_cov.biUnion (fun v => (M.neighborFinset v).image (fun w => s(v, w))) := by
        intro e he; induction e using Sym2.ind with | _ x y =>
        have hMxy := mem_edgeFinset.mp he
        by_cases hx : x ∈ V_cov
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image.mpr ⟨y, (mem_neighborFinset ..).mpr hMxy, rfl⟩⟩)
        · by_cases hy : y ∈ V_cov
          · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_image.mpr ⟨x, (mem_neighborFinset ..).mpr hMxy.symm, Sym2.eq_swap⟩⟩)
          · exact Finset.mem_union_left _ (mem_edgeFinset.mpr ⟨hMxy, hx, hy⟩)
      have hcov_card : (V_cov.biUnion (fun v => (M.neighborFinset v).image (fun w => s(v, w)))).card ≤ V_cov.card :=
        Finset.card_biUnion_le.trans (by
          calc ∑ v ∈ V_cov, ((M.neighborFinset v).image (fun w => s(v, w))).card
              ≤ ∑ v ∈ V_cov, (M.neighborFinset v).card := Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
            _ ≤ ∑ _v ∈ V_cov, 1 := Finset.sum_le_sum (fun v _ => by rw [M.card_neighborFinset_eq_degree]; exact hMdeg v)
            _ = V_cov.card := by simp)
      have hc := le_trans (Finset.card_le_card hsub) (Finset.card_union_le ..)
      have hMe : M.edgeFinset.card = M.edgeSet.ncard := by rw [← M.coe_edgeFinset, Set.ncard_coe_finset]
      have hM2e : M_H2.edgeFinset.card = M_H2.edgeSet.ncard := by rw [← M_H2.coe_edgeFinset, Set.ncard_coe_finset]
      have hV_le : V_cov.card ≤ r + U.card + delta :=
        le_trans (Finset.card_union_le ..) (Nat.add_le_add (Finset.card_union_le ..) (le_of_eq hSK_card))
      omega
    have hcB_ex : starForestL b_x ⊑ G \ R_all := by
      rcases hArr_x R_all hRall_le with hred | hblue
      · exact absurd hred (not_copy_starForest_of_matchingNum_lt ha_x hRall_nu)
      · exact hblue
    obtain ⟨cB⟩ := hcB_ex
    have hsub_K : G \ R_all ≤ inducedOn G (K_star \ S_K) := fun x y ⟨hGxy, hnotR⟩ => by
      have hx_notV : x ∉ V_cov := fun hx => hnotR ⟨hGxy, Or.inl hx⟩
      have hy_notV : y ∉ V_cov := fun hy => hnotR ⟨hGxy, Or.inr (Or.inl hy)⟩
      have hnotH2 : ¬ H_2.Adj x y := fun h => hnotR ⟨hGxy, Or.inr (Or.inr h)⟩
      simp only [V_cov, Finset.mem_union, not_or] at hx_notV hy_notV
      have hK2 : x ∈ K_star ∧ y ∈ K_star := by
        by_contra hnotK
        exact hnotH2 ⟨⟨(delIntEdges_adj ..).mpr ⟨hGxy, hnotK⟩, hx_notV.1.1, hy_notV.1.1⟩, hx_notV.1.2, hy_notV.1.2⟩
      exact ⟨Finset.mem_sdiff.mpr ⟨hK2.1, hx_notV.2⟩, Finset.mem_sdiff.mpr ⟨hK2.2, hy_notV.2⟩, hGxy⟩
    let cBK : (starForestL b_x).Copy (inducedOn G (K_star \ S_K)) :=
      { toHom := { toFun := cB.toHom.toFun, map_rel' := fun h => hsub_K (cB.toHom.map_rel h) }, injective' := cB.injective }
    have hlb := starForest_copy_inducedOn_card_lb hb_x cBK
    have htot := sum_countGe_eq_excessSum_add_len hb_x hb_x_leD
    have hc1 := ns_countGe_one_eq_length hb_x
    have hsplit : ∑ h ∈ Finset.Icc 1 D, countGe b_x h = countGe b_x 1 + countGe b_x 2 + ∑ h ∈ Finset.Icc 3 D, countGe b_x h := by
      rw [show Finset.Icc 1 D = insert 1 (insert 2 (Finset.Icc 3 D)) by ext x; simp; omega,
          Finset.sum_insert (by simp), Finset.sum_insert (by simp)]; omega
    have hsdiff_K : (K_star \ S_K).card + delta = 2 * w_star + 1 := by
      have h1 := Finset.card_sdiff_add_card_eq_card hSK_sub; omega
    omega
  · intro h hh
    have hq_le : 2 * ax - 1 ≤ K_star.card := by omega
    obtain ⟨Q, hQsub, hQcard⟩ := Finset.exists_subset_card_eq hq_le
    have hnuQ : matchingNum (inducedOn G Q) < ax := by
      obtain ⟨M, hMle, hMdeg, hMc⟩ := hasMatchingOfSize_matchingNum (inducedOn G Q)
      have hsum_deg : ∑ v : Fin N, M.degree v ≤ Q.card := by
        have hout : ∀ v ∉ Q, M.degree v = 0 := fun v hv => by
          rw [← M.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro w hw; exact hv (hMle ((mem_neighborFinset ..).mp hw)).1
        rw [← Finset.sum_subset (Finset.subset_univ Q) (fun v _ hv => hout v hv)]
        calc ∑ v ∈ Q, M.degree v ≤ ∑ _v ∈ Q, 1 := Finset.sum_le_sum (fun v _ => hMdeg v)
          _ = Q.card := by simp
      have hhs := M.sum_degrees_eq_twice_card_edges
      have hMe : M.edgeFinset.card = M.edgeSet.ncard := by rw [← M.coe_edgeFinset, Set.ncard_coe_finset]
      omega
    have hcB_ex : starForestL b_x ⊑ G \ inducedOn G Q := by
      rcases hArr_x (inducedOn G Q) (fun _ _ h => h.2.2) with hred | hblue
      · exact absurd hred (not_copy_starForest_of_matchingNum_lt ha_x hnuQ)
      · exact hblue
    obtain ⟨cBQ⟩ := hcB_ex
    have hcb := clique_red_blue_vstar_bound_exact hQsub le_rfl (by have := (Finset.mem_Icc.mp hh).1; omega)
      (hUs_deg h hh) cBQ
    by_cases hD1 : h ≤ D - 1
    · rw [if_pos hD1] at hcb ⊢; omega
    · rw [if_neg hD1] at hcb ⊢; simp only [Finset.card_empty] at hcb; omega

end Erdos561
