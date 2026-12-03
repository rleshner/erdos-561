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
  have hne : {k : ℕ | ∃ W : Finset (Fin N), W.card = k ∧ HasABColoring (deleteVertsEdges H W) 1 0}.Nonempty := by
    refine ⟨N, Finset.univ, by simp, (hasABColoring_zero_iff _ 1).mpr (fun v => ?_)⟩
    have h0 : (deleteVertsEdges H Finset.univ).degree v = 0 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro w hw; rw [SimpleGraph.mem_neighborFinset] at hw; exact hw.2.1 (Finset.mem_univ v)
    omega
  obtain ⟨W, hW_card, hW_col⟩ := Nat.sInf_mem hne
  exact ⟨W, hW_card, (hasABColoring_zero_iff (deleteVertsEdges H W) 1).mp hW_col⟩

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
  suffices hmain : ∀ n : ℕ, ∀ (G : SimpleGraph (Fin N)),
      (∀ v : Fin N, G.degree v ≤ 2) → G.edgeSet.ncard = n → tauK G 1 ≤ matchingNum G from
    hmain H.edgeSet.ncard H hdeg rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G hGdeg hGn
    by_cases hdeg1 : ∃ u : Fin N, G.degree u = 1
    · obtain ⟨u, hu1⟩ := hdeg1
      have hcard1 : (G.neighborFinset u).card = 1 := by rwa [G.card_neighborFinset_eq_degree]
      obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp hcard1
      have huv : G.Adj u v := (mem_neighborFinset ..).mp (by rw [hv_eq]; exact Finset.mem_singleton_self v)
      have hu_uniq : ∀ w, G.Adj u w → w = v := fun w hw =>
        Finset.mem_singleton.mp (hv_eq ▸ (mem_neighborFinset ..).mpr hw)
      set G' := deleteVertsEdges G ({v} : Finset (Fin N))
      have hG'_le : G' ≤ G := deleteVertsEdges_le G {v}
      have hG'_deg : ∀ w : Fin N, G'.degree w ≤ 2 := fun w => le_trans (degree_le_of_le hG'_le) (hGdeg w)
      have hG'_lt : G'.edgeSet.ncard < n := by
        have hsub : G'.edgeFinset ⊂ G.edgeFinset := by
          rw [Finset.ssubset_iff_of_subset (fun e he => by
            induction e using Sym2.ind with | _ x y => exact mem_edgeFinset.mpr (hG'_le (mem_edgeFinset.mp he)))]
          exact ⟨s(u, v), mem_edgeFinset.mpr huv, fun h => (mem_edgeFinset.mp h).2.2 (Finset.mem_singleton_self v)⟩
        have hc := Finset.card_lt_card hsub
        have h1 : G'.edgeFinset.card = G'.edgeSet.ncard := by rw [← G'.coe_edgeFinset, Set.ncard_coe_finset]
        have h2 : G.edgeFinset.card = G.edgeSet.ncard := by rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
        omega
      have hih := ih G'.edgeSet.ncard hG'_lt G' hG'_deg rfl
      -- `tauK G 1 ≤ tauK G' 1 + 1`
      have htau_le : tauK G 1 ≤ tauK G' 1 + 1 := by
        obtain ⟨W', hW'_card, hW'_deg⟩ := exists_tauK1_witness G'
        set W := insert v W'
        have hW_deg : ∀ x : Fin N, (deleteVertsEdges G W).degree x ≤ 1 := fun x => by
          have hle : deleteVertsEdges G W ≤ deleteVertsEdges G' W' := fun a b ⟨hab, haW, hbW⟩ => by
            have ha := not_or.mp (mt Finset.mem_insert.mpr haW)
            have hb := not_or.mp (mt Finset.mem_insert.mpr hbW)
            exact ⟨⟨hab, Finset.notMem_singleton.mpr ha.1, Finset.notMem_singleton.mpr hb.1⟩, ha.2, hb.2⟩
          exact le_trans (degree_le_of_le hle) (hW'_deg x)
        have hle_W : tauK G 1 ≤ W.card := tauK1_le_of_witness (W := W) hW_deg
        have hWc : W.card ≤ W'.card + 1 := Finset.card_insert_le v W'
        omega
      -- `matchingNum G' + 1 ≤ matchingNum G`
      have hnu_ge : matchingNum G' + 1 ≤ matchingNum G := by
        obtain ⟨M', hM'_le, hM'_deg, hM'_c⟩ := hasMatchingOfSize_matchingNum G'
        let Euv : SimpleGraph (Fin N) := SimpleGraph.fromEdgeSet {s(u, v)}
        let M : SimpleGraph (Fin N) := M' ⊔ Euv
        have huv_ne : u ≠ v := G.ne_of_adj huv
        have hM'_no_u : ∀ z, ¬ M'.Adj u z := fun z hz => by
          have hGz := hG'_le (hM'_le hz)
          have hz_eq := hu_uniq z hGz
          exact (hM'_le hz).2.2 (hz_eq ▸ Finset.mem_singleton_self v)
        have hM'_no_v : ∀ z, ¬ M'.Adj v z := fun z hz =>
          (hM'_le hz).2.1 (Finset.mem_singleton_self v)
        have hM_le : M ≤ G := sup_le (le_trans hM'_le hG'_le) (fun x y hxy => by
          rcases hxy with ⟨hmem, _⟩
          rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp hmem) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact huv
          · exact huv.symm)
        have hM_deg : ∀ w : Fin N, M.degree w ≤ 1 := fun w => by
          by_cases hwu : w = u
          · subst hwu
            have hsub : M.neighborFinset w ⊆ {v} := fun z hz => by
              rcases (mem_neighborFinset ..).mp hz with h1 | ⟨hmem, _⟩
              · exact absurd h1 (hM'_no_u z)
              · rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp hmem) with ⟨_, rfl⟩ | ⟨h2, _⟩
                · exact Finset.mem_singleton_self _
                · exact absurd h2.symm huv_ne.symm
            rw [← M.card_neighborFinset_eq_degree]
            exact le_trans (Finset.card_le_card hsub) (by simp)
          · by_cases hwv : w = v
            · subst hwv
              have hsub : M.neighborFinset w ⊆ {u} := fun z hz => by
                rcases (mem_neighborFinset ..).mp hz with h1 | ⟨hmem, _⟩
                · exact absurd h1 (hM'_no_v z)
                · rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp hmem) with ⟨h2, _⟩ | ⟨_, rfl⟩
                  · exact absurd h2 huv_ne.symm
                  · exact Finset.mem_singleton_self _
              rw [← M.card_neighborFinset_eq_degree]
              exact le_trans (Finset.card_le_card hsub) (by simp)
            · have heq : M.neighborFinset w = M'.neighborFinset w := by
                ext z; simp only [mem_neighborFinset]
                exact ⟨fun h => h.elim id (fun ⟨hmem, _⟩ => by
                  rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp hmem) with ⟨h1, _⟩ | ⟨h1, _⟩
                  · exact absurd h1 hwu
                  · exact absurd h1 hwv), Or.inl⟩
              rw [← M.card_neighborFinset_eq_degree, heq, M'.card_neighborFinset_eq_degree]; exact hM'_deg w
        have hnot_in : s(u, v) ∉ M'.edgeFinset := fun h => hM'_no_u v (mem_edgeFinset.mp h)
        have hsub_e : insert s(u, v) M'.edgeFinset ⊆ M.edgeFinset := fun e he => by
          rcases Finset.mem_insert.mp he with rfl | h2
          · exact mem_edgeFinset.mpr (Or.inr ⟨Set.mem_singleton _, huv_ne⟩)
          · induction e using Sym2.ind with | _ x y => exact mem_edgeFinset.mpr (Or.inl (mem_edgeFinset.mp h2))
        have hc := Finset.card_le_card hsub_e
        rw [Finset.card_insert_of_notMem hnot_in] at hc
        have h1 : M'.edgeFinset.card = M'.edgeSet.ncard := by rw [← M'.coe_edgeFinset, Set.ncard_coe_finset]
        have h2 : M.edgeFinset.card = M.edgeSet.ncard := by rw [← M.coe_edgeFinset, Set.ncard_coe_finset]
        have hnuM := le_matchingNum_of_hasMatchingOfSize ⟨M, hM_le, fun w => by convert hM_deg w, rfl⟩
        omega
      omega
    · push Not at hdeg1
      by_cases hdeg2 : ∃ v₀ : Fin N, G.degree v₀ = 2
      · obtain ⟨v₀, hv₀2⟩ := hdeg2
        -- Maximal simple path of degree-2 vertices forms an isolated cycle `C` of length `k ≥ 3`!
        let P : ℕ → Prop := fun m => ∃ p : List (Fin N), p.length = m ∧ p.Nodup ∧
          (∀ i (hi : i + 1 < p.length), G.Adj p[i] p[i + 1]) ∧ ∀ x ∈ p, G.degree x = 2
        have hP1 : P 1 := ⟨[v₀], rfl, List.nodup_singleton v₀, fun i hi => by simp at hi,
          fun x hx => by rw [List.mem_singleton.mp hx]; exact hv₀2⟩
        have hP_leN : ∀ m, P m → m ≤ N := fun m ⟨p, hlen, hnd, _, _⟩ => by
          have h1 : p.toFinset.card = p.length := List.toFinset_card_of_nodup hnd
          have h2 : p.toFinset.card ≤ Fintype.card (Fin N) := Finset.card_le_univ _
          rw [Fintype.card_fin] at h2; omega
        set k := Nat.findGreatest P N
        have hPk : P k := Nat.findGreatest_spec (m := 1) (by have := hP_leN 1 hP1; omega) hP1
        have hk_ge1 : 1 ≤ k := Nat.le_findGreatest (hP_leN 1 hP1) hP1
        have hk_max : ∀ m, k < m → ¬ P m := fun m hm hPm =>
          Nat.findGreatest_is_greatest hm (hP_leN m hPm) hPm
        obtain ⟨p, hplen, hnd, hpadj, hpdeg⟩ := hPk
        have hdeg_nb2 : ∀ x y, G.Adj x y → G.degree y = 2 := fun x y hxy => by
          have hpos : 1 ≤ G.degree y := by
            rw [← G.card_neighborFinset_eq_degree]
            exact Finset.card_pos.mpr ⟨x, (mem_neighborFinset ..).mpr hxy.symm⟩
          have hle := hGdeg y; have hne := hdeg1 y; omega
        -- `3 ≤ k`:
        have hk_ge3 : 3 ≤ k := by
          by_contra hlt
          have hlast_deg : G.degree (p[k - 1]'(by omega)) = 2 := hpdeg _ (List.getElem_mem _)
          have hcard2 : (G.neighborFinset (p[k - 1]'(by omega))).card = 2 := by
            rwa [G.card_neighborFinset_eq_degree]
          by_cases hk1 : k = 1
          · obtain ⟨w, hw⟩ := Finset.card_pos.mp (hcard2.symm ▸ Nat.zero_lt_two)
            have hadj : G.Adj (p[0]'(by omega)) w := by
              have h := (mem_neighborFinset ..).mp hw
              convert h using 2; omega
            have hne : w ≠ p[0]'(by omega) := (G.ne_of_adj hadj).symm
            have hP2 : P 2 := ⟨[p[0]'(by omega), w], rfl, by simp [hne.symm], fun i hi => by
              have hi0 : i = 0 := by simp at hi; omega
              subst hi0; exact hadj,
              fun x hx => by
                rcases List.mem_cons.mp hx with rfl | h2
                · exact hpdeg _ (List.getElem_mem _)
                · rw [List.mem_singleton.mp h2]; exact hdeg_nb2 _ _ hadj⟩
            exact hk_max 2 (by omega) hP2
          · have hk2 : k = 2 := by omega
            have hne_s : (G.neighborFinset (p[1]'(by omega)) \ {p[0]'(by omega)}).Nonempty := by
              rw [← Finset.card_pos]
              have h1 : (G.neighborFinset (p[1]'(by omega))).card = 2 := by
                rw [G.card_neighborFinset_eq_degree]; exact hpdeg _ (List.getElem_mem _)
              have h2 := Finset.card_sdiff_add_card_inter (G.neighborFinset (p[1]'(by omega))) {p[0]'(by omega)}
              have h3 : (G.neighborFinset (p[1]'(by omega)) ∩ {p[0]'(by omega)}).card ≤ 1 :=
                le_trans (Finset.card_le_card Finset.inter_subset_right) (by simp)
              omega
            obtain ⟨w, hw⟩ := hne_s
            have hadj : G.Adj (p[1]'(by omega)) w := (mem_neighborFinset ..).mp (Finset.mem_sdiff.mp hw).1
            have hw_ne0 : w ≠ p[0]'(by omega) := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hw).2
            have hw_ne1 : w ≠ p[1]'(by omega) := (G.ne_of_adj hadj).symm
            have h01 : p[0]'(by omega) ≠ p[1]'(by omega) := G.ne_of_adj (hpadj 0 (by omega))
            have hP3 : P 3 := ⟨[p[0]'(by omega), p[1]'(by omega), w], rfl,
              by simp [h01, hw_ne0.symm, hw_ne1.symm],
              fun i hi => by
                have hi_lt : i < 2 := by simp at hi; omega
                interval_cases i
                · exact hpadj 0 (by omega)
                · exact hadj,
              fun x hx => by
                rcases List.mem_cons.mp hx with rfl | h2
                · exact hpdeg _ (List.getElem_mem _)
                · rcases List.mem_cons.mp h2 with rfl | h3
                  · exact hpdeg _ (List.getElem_mem _)
                  · rw [List.mem_singleton.mp h3]; exact hdeg_nb2 _ _ hadj⟩
            exact hk_max 3 (by omega) hP3
        -- Cycle closure: `G.Adj p[k - 1] p[0]`!
        have hcyc : G.Adj (p[k - 1]'(by omega)) (p[0]'(by omega)) := by
          have hlast_deg : G.degree (p[k - 1]'(by omega)) = 2 := hpdeg _ (List.getElem_mem _)
          have hne_s : (G.neighborFinset (p[k - 1]'(by omega)) \ {p[k - 2]'(by omega)}).Nonempty := by
            rw [← Finset.card_pos]
            have h1 : (G.neighborFinset (p[k - 1]'(by omega))).card = 2 := by
              rwa [G.card_neighborFinset_eq_degree]
            have h2 := Finset.card_sdiff_add_card_inter (G.neighborFinset (p[k - 1]'(by omega))) {p[k - 2]'(by omega)}
            have h3 : (G.neighborFinset (p[k - 1]'(by omega)) ∩ {p[k - 2]'(by omega)}).card ≤ 1 :=
              le_trans (Finset.card_le_card Finset.inter_subset_right) (by simp)
            omega
          obtain ⟨w, hw⟩ := hne_s
          have hadj : G.Adj (p[k - 1]'(by omega)) w := (mem_neighborFinset ..).mp (Finset.mem_sdiff.mp hw).1
          have hw_ne_prev : w ≠ p[k - 2]'(by omega) := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hw).2
          have hw_in_p : w ∈ p := by
            by_contra hnot
            have hPk1 : P (k + 1) := ⟨p ++ [w], by simp [hplen],
              List.nodup_append.mpr ⟨hnd, List.nodup_singleton w, fun x hx y hy => by
                rw [List.mem_singleton.mp hy]; exact fun hEq => hnot (hEq ▸ hx)⟩,
              fun i hi => by
                rw [List.length_append, List.length_singleton] at hi
                by_cases hi_lt : i + 1 < p.length
                · rw [List.getElem_append_left (by omega), List.getElem_append_left hi_lt]
                  exact hpadj i hi_lt
                · have hi_eq : i = p.length - 1 := by omega
                  rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
                  have h0 : i + 1 - p.length = 0 := by omega
                  simp only [h0, List.getElem_cons_zero]
                  convert hadj using 2; omega,
              fun x hx => by
                rcases List.mem_append.mp hx with h1 | h2
                · exact hpdeg x h1
                · rw [List.mem_singleton.mp h2]; exact hdeg_nb2 _ _ hadj⟩
            exact hk_max (k + 1) (by omega) hPk1
          obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hw_in_p
          have hj_ne_last : j ≠ k - 1 := fun h =>
            G.ne_of_adj hadj (by rw [← hj_eq]; congr 1; omega)
          have hj_ne_prev : j ≠ k - 2 := fun h =>
            hw_ne_prev (by rw [← hj_eq]; congr 1)
          by_cases hj0 : j = 0
          · have h0 : p[0]'(by omega) = w := by rw [← hj_eq]; congr 1; exact hj0.symm
            exact h0 ▸ hadj
          · -- `0 < j < k - 2` gives 3 distinct neighbors of `p[j]`, contradiction!
            have hsub3 : ({p[j - 1]'(by omega), p[j + 1]'(by omega), p[k - 1]'(by omega)} : Finset (Fin N)) ⊆
                G.neighborFinset (p[j]'hj_lt) := fun z hz => by
              rcases Finset.mem_insert.mp hz with rfl | h2
              · exact (mem_neighborFinset ..).mpr (by convert (hpadj (j - 1) (by omega)).symm using 2; omega)
              · rcases Finset.mem_insert.mp h2 with rfl | h3
                · exact (mem_neighborFinset ..).mpr (hpadj j (by omega))
                · rw [Finset.mem_singleton.mp h3]
                  exact (mem_neighborFinset ..).mpr (hj_eq ▸ hadj.symm)
            have h12 : p[j - 1]'(by omega) ≠ p[j + 1]'(by omega) := fun h => by
              have := (List.Nodup.getElem_inj_iff hnd).mp h; omega
            have h13 : p[j - 1]'(by omega) ≠ p[k - 1]'(by omega) := fun h => by
              have := (List.Nodup.getElem_inj_iff hnd).mp h; omega
            have h23 : p[j + 1]'(by omega) ≠ p[k - 1]'(by omega) := fun h => by
              have := (List.Nodup.getElem_inj_iff hnd).mp h; omega
            have hc := Finset.card_le_card hsub3
            rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
                Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton,
                G.card_neighborFinset_eq_degree] at hc
            have hle := hGdeg (p[j]'hj_lt); omega
        -- Every `p[j]` has exact neighbor set `{p[(j+1)%k], p[(j+k-1)%k]}` inside `C := p.toFinset`!
        set C := p.toFinset
        have hnb_C : ∀ (j : ℕ) (hj : j < k),
            G.neighborFinset (p[j]'(by omega)) =
              {p[(j + 1) % k]'(by rw [hplen]; exact Nat.mod_lt _ (by omega)),
               p[(j + k - 1) % k]'(by rw [hplen]; exact Nat.mod_lt _ (by omega))} := fun j hj => by
          have hmod1 : (j + 1) % k < p.length := by rw [hplen]; exact Nat.mod_lt _ (by omega)
          have hmod2 : (j + k - 1) % k < p.length := by rw [hplen]; exact Nat.mod_lt _ (by omega)
          have hadj1 : G.Adj (p[j]'(by omega)) (p[(j + 1) % k]'hmod1) := by
            by_cases hlast : j + 1 < k
            · have hm : (j + 1) % k = j + 1 := Nat.mod_eq_of_lt hlast
              convert hpadj j (by omega) using 2
            · have hj_eq : j = k - 1 := by omega
              have hm : (j + 1) % k = 0 := by rw [hj_eq, Nat.sub_add_cancel (by omega), Nat.mod_self]
              convert hcyc using 2
          have hadj2 : G.Adj (p[j]'(by omega)) (p[(j + k - 1) % k]'hmod2) := by
            by_cases hj0 : j = 0
            · have hm : (j + k - 1) % k = k - 1 := by
                rw [hj0, zero_add]; exact Nat.mod_eq_of_lt (show k - 1 < k by omega)
              convert hcyc.symm using 2
            · have hm : (j + k - 1) % k = j - 1 := by
                have h1 : j + k - 1 = (j - 1) + k := by omega
                rw [h1, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
              convert (hpadj (j - 1) (by omega)).symm using 2; omega
          have hne : p[(j + 1) % k]'hmod1 ≠ p[(j + k - 1) % k]'hmod2 := fun hEq => by
            have hidx := (List.Nodup.getElem_inj_iff hnd).mp hEq
            by_cases hj0 : j = 0
            · rw [hj0] at hidx
              have h1 : (0 + 1) % k = 1 := Nat.mod_eq_of_lt (show 0 + 1 < k by omega)
              have h2 : (0 + k - 1) % k = k - 1 := by rw [zero_add]; exact Nat.mod_eq_of_lt (show k - 1 < k by omega)
              omega
            · by_cases hlast : j + 1 < k
              · have h1 : (j + 1) % k = j + 1 := Nat.mod_eq_of_lt hlast
                have h2 : (j + k - 1) % k = j - 1 := by
                  have : j + k - 1 = (j - 1) + k := by omega
                  rw [this, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
                omega
              · have hj_eq : j = k - 1 := by omega
                have h1 : (j + 1) % k = 0 := by rw [hj_eq, Nat.sub_add_cancel (by omega), Nat.mod_self]
                have h2 : (j + k - 1) % k = k - 2 := by
                  have : j + k - 1 = (k - 2) + k := by omega
                  rw [this, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
                omega
          have hsub : ({p[(j + 1) % k]'hmod1, p[(j + k - 1) % k]'hmod2} : Finset (Fin N)) ⊆
              G.neighborFinset (p[j]'(by omega)) := fun z hz => by
            rcases Finset.mem_insert.mp hz with rfl | h2
            · exact (mem_neighborFinset ..).mpr hadj1
            · rw [Finset.mem_singleton.mp h2]; exact (mem_neighborFinset ..).mpr hadj2
          have hcard_eq : ({p[(j + 1) % k]'hmod1, p[(j + k - 1) % k]'hmod2} : Finset (Fin N)).card =
              (G.neighborFinset (p[j]'(by omega))).card := by
            rw [Finset.card_pair hne, G.card_neighborFinset_eq_degree, hpdeg _ (List.getElem_mem _)]
          exact (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)).symm
        have hC_closed : ∀ x ∈ C, ∀ y, G.Adj x y → y ∈ C := fun x hx y hxy => by
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hx)
          have hmem : y ∈ G.neighborFinset (p[j]'hj) := (mem_neighborFinset ..).mpr hxy
          rw [hnb_C j (by omega)] at hmem
          rcases Finset.mem_insert.mp hmem with rfl | h2
          · exact List.mem_toFinset.mpr (List.getElem_mem _)
          · rw [Finset.mem_singleton.mp h2]; exact List.mem_toFinset.mpr (List.getElem_mem _)
        set G' := deleteVertsEdges G C
        have hG'_le : G' ≤ G := deleteVertsEdges_le G C
        have hG'_deg : ∀ w : Fin N, G'.degree w ≤ 2 := fun w => le_trans (degree_le_of_le hG'_le) (hGdeg w)
        have hG'_lt : G'.edgeSet.ncard < n := by
          have hsub : G'.edgeFinset ⊂ G.edgeFinset := by
            rw [Finset.ssubset_iff_of_subset (fun e he => by
              induction e using Sym2.ind with | _ x y => exact mem_edgeFinset.mpr (hG'_le (mem_edgeFinset.mp he)))]
            exact ⟨s(p[0]'(by omega), p[1]'(by omega)), mem_edgeFinset.mpr (hpadj 0 (by omega)),
              fun h => (mem_edgeFinset.mp h).2.1 (List.mem_toFinset.mpr (List.getElem_mem _))⟩
          have hc := Finset.card_lt_card hsub
          have h1 : G'.edgeFinset.card = G'.edgeSet.ncard := by rw [← G'.coe_edgeFinset, Set.ncard_coe_finset]
          have h2 : G.edgeFinset.card = G.edgeSet.ncard := by rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
          omega
        have hih := ih G'.edgeSet.ncard hG'_lt G' hG'_deg rfl
        -- `tauK G 1 ≤ tauK G' 1 + k / 2`:
        have htau_le : tauK G 1 ≤ tauK G' 1 + k / 2 := by
          obtain ⟨W', hW'_card, hW'_deg⟩ := exists_tauK1_witness G'
          let W_C : Finset (Fin N) := (Finset.univ : Finset (Fin (k / 2))).image
            (fun i => p[2 * i.val]'(by omega))
          have hWC_card : W_C.card ≤ k / 2 := le_trans Finset.card_image_le (by simp)
          set W := W' ∪ W_C
          have hW_deg : ∀ v : Fin N, (deleteVertsEdges G W).degree v ≤ 1 := fun v => by
            by_cases hvW : v ∈ W
            · have hemp : (deleteVertsEdges G W).neighborFinset v = ∅ := by
                rw [Finset.eq_empty_iff_forall_notMem]; intro z hz
                exact ((mem_neighborFinset ..).mp hz).2.1 hvW
              rw [← (deleteVertsEdges G W).card_neighborFinset_eq_degree, hemp, Finset.card_empty]; omega
            · by_cases hvC : v ∈ C
              · obtain ⟨j, hj_lt, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hvC)
                have hjk : j < k := by omega
                have hnb_sub : (deleteVertsEdges G W).neighborFinset (p[j]'hj_lt) ⊆
                    (G.neighborFinset (p[j]'hj_lt)) \ W_C := fun z hz => by
                  have h1 := (mem_neighborFinset ..).mp hz
                  exact Finset.mem_sdiff.mpr ⟨(mem_neighborFinset ..).mpr h1.1, fun hzWC => h1.2.2 (Finset.mem_union_right _ hzWC)⟩
                have hmod1 : (j + 1) % k < p.length := by rw [hplen]; exact Nat.mod_lt _ (by omega)
                have hmod2 : (j + k - 1) % k < p.length := by rw [hplen]; exact Nat.mod_lt _ (by omega)
                have hex_in_WC : p[(j + 1) % k]'hmod1 ∈ W_C ∨ p[(j + k - 1) % k]'hmod2 ∈ W_C := by
                  by_cases hjeven : j % 2 = 0
                  · -- `j` even and `p[j] ∉ W_C`, so `j = k - 1` (odd `k`), hence `(j + 1) % k = 0 = 2 * 0 ∈ W_C`!
                    have hj_ge : 2 * (k / 2) ≤ j := by
                      by_contra hlt
                      have hmem : p[j]'hj_lt ∈ W_C := Finset.mem_image.mpr
                        ⟨⟨j / 2, by omega⟩, Finset.mem_univ _, by congr 1; dsimp only; omega⟩
                      exact hvW (Finset.mem_union_right _ hmem)
                    have hm : (j + 1) % k = 0 := by
                      have hj_eq : j = k - 1 := by omega
                      rw [hj_eq, Nat.sub_add_cancel (by omega), Nat.mod_self]
                    left
                    exact Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, by congr 1; dsimp only; omega⟩
                  · -- `j` odd: `(j + k - 1) % k = j - 1 = 2 * (j / 2) ∈ W_C`!
                    right
                    have hm : (j + k - 1) % k = 2 * (j / 2) := by
                      have h1 : j + k - 1 = (j - 1) + k := by omega
                      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
                    exact Finset.mem_image.mpr ⟨⟨j / 2, by omega⟩, Finset.mem_univ _, by congr 1; dsimp only; omega⟩
                rw [← (deleteVertsEdges G W).card_neighborFinset_eq_degree]
                have hc1 := Finset.card_le_card hnb_sub
                rw [hnb_C j hjk] at hc1
                rcases hex_in_WC with h1 | h2
                · have hsub1 : ({p[(j + 1) % k]'hmod1, p[(j + k - 1) % k]'hmod2} \ W_C) ⊆
                      {p[(j + k - 1) % k]'hmod2} := fun z hz => by
                    rcases Finset.mem_sdiff.mp hz with ⟨hzp, hznot⟩
                    rcases Finset.mem_insert.mp hzp with rfl | hz2
                    · exact absurd h1 hznot
                    · exact hz2
                  exact le_trans hc1 (le_trans (Finset.card_le_card hsub1) (by simp))
                · have hsub1 : ({p[(j + 1) % k]'hmod1, p[(j + k - 1) % k]'hmod2} \ W_C) ⊆
                      {p[(j + 1) % k]'hmod1} := fun z hz => by
                    rcases Finset.mem_sdiff.mp hz with ⟨hzp, hznot⟩
                    rcases Finset.mem_insert.mp hzp with rfl | hz2
                    · exact Finset.mem_singleton_self _
                    · rw [Finset.mem_singleton.mp hz2] at hznot; exact absurd h2 hznot
                  exact le_trans hc1 (le_trans (Finset.card_le_card hsub1) (by simp))
              · have hsub : (deleteVertsEdges G W).neighborFinset v ⊆ (deleteVertsEdges G' W').neighborFinset v := fun z hz => by
                  have h1 := (mem_neighborFinset ..).mp hz
                  have hz_notC : z ∉ C := fun hzC => hvC (hC_closed z hzC v h1.1.symm)
                  exact (mem_neighborFinset ..).mpr ⟨⟨h1.1, hvC, hz_notC⟩,
                    fun hv' => h1.2.1 (Finset.mem_union_left _ hv'), fun hz' => h1.2.2 (Finset.mem_union_left _ hz')⟩
                rw [← (deleteVertsEdges G W).card_neighborFinset_eq_degree]
                exact le_trans (Finset.card_le_card hsub) (by rw [(deleteVertsEdges G' W').card_neighborFinset_eq_degree]; exact hW'_deg v)
          have hle_W : tauK G 1 ≤ W.card := tauK1_le_of_witness (W := W) hW_deg
          have hWu : W.card ≤ W'.card + W_C.card := Finset.card_union_le W' W_C
          omega
        -- `matchingNum G' + k / 2 ≤ matchingNum G`:
        have hnu_ge : matchingNum G' + k / 2 ≤ matchingNum G := by
          obtain ⟨M', hM'_le, hM'_deg, hM'_c⟩ := hasMatchingOfSize_matchingNum G'
          let E_C : Finset (Sym2 (Fin N)) := (Finset.univ : Finset (Fin (k / 2))).image
            (fun i => s(p[2 * i.val]'(by omega), p[2 * i.val + 1]'(by omega)))
          have hEC_card : E_C.card = k / 2 := by
            rw [Finset.card_image_of_injective _ (fun i₁ i₂ hEq => by
              rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, _⟩
              · have := (List.Nodup.getElem_inj_iff hnd).mp h1; ext; omega
              · have := (List.Nodup.getElem_inj_iff hnd).mp h1; omega),
              Finset.card_univ, Fintype.card_fin]
          let M_C : SimpleGraph (Fin N) := SimpleGraph.fromEdgeSet (E_C : Set (Sym2 (Fin N)))
          have hMC_le : M_C ≤ G := fun x y ⟨hmem, _⟩ => by
            rcases Finset.mem_image.mp hmem with ⟨i, _, hEq⟩
            rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hpadj (2 * i.val) (by omega)
            · exact (hpadj (2 * i.val) (by omega)).symm
          have hMC_inC : ∀ x y, M_C.Adj x y → x ∈ C ∧ y ∈ C := fun x y ⟨hmem, _⟩ => by
            rcases Finset.mem_image.mp hmem with ⟨i, _, hEq⟩
            rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨List.mem_toFinset.mpr (List.getElem_mem _), List.mem_toFinset.mpr (List.getElem_mem _)⟩
            · exact ⟨List.mem_toFinset.mpr (List.getElem_mem _), List.mem_toFinset.mpr (List.getElem_mem _)⟩
          have hMC_deg : ∀ v : Fin N, M_C.degree v ≤ 1 := fun v => by
            rw [← M_C.card_neighborFinset_eq_degree, Finset.card_le_one]
            intro y₁ hy₁ y₂ hy₂
            rcases Finset.mem_image.mp ((mem_neighborFinset ..).mp hy₁).1 with ⟨i₁, _, hEq₁⟩
            rcases Finset.mem_image.mp ((mem_neighborFinset ..).mp hy₂).1 with ⟨i₂, _, hEq₂⟩
            rcases Sym2.eq_iff.mp hEq₁ with ⟨hv1, hy1⟩ | ⟨hy1, hv1⟩ <;>
            rcases Sym2.eq_iff.mp hEq₂ with ⟨hv2, hy2⟩ | ⟨hy2, hv2⟩
            · have hi := (List.Nodup.getElem_inj_iff hnd).mp (hv1.trans hv2.symm)
              rw [← hy1, ← hy2]; congr 1; omega
            · have hi := (List.Nodup.getElem_inj_iff hnd).mp (hv1.trans hv2.symm); omega
            · have hi := (List.Nodup.getElem_inj_iff hnd).mp (hv1.trans hv2.symm); omega
            · have hi := (List.Nodup.getElem_inj_iff hnd).mp (hv1.trans hv2.symm)
              rw [← hy1, ← hy2]; congr 1; omega
          have hMC_e : E_C ⊆ M_C.edgeFinset := fun e he => by
            rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
            exact mem_edgeFinset.mpr ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩,
              G.ne_of_adj (hpadj (2 * i.val) (by omega))⟩
          let M : SimpleGraph (Fin N) := M' ⊔ M_C
          have hM_le : M ≤ G := sup_le (le_trans hM'_le hG'_le) hMC_le
          have hM_deg : ∀ v : Fin N, M.degree v ≤ 1 := fun v => by
            by_cases hvC : v ∈ C
            · have heq : M.neighborFinset v = M_C.neighborFinset v := by
                ext z; simp only [mem_neighborFinset]
                exact ⟨fun h => h.elim (fun h1 => absurd hvC (hM'_le h1).2.1) id, Or.inr⟩
              rw [← M.card_neighborFinset_eq_degree, heq, M_C.card_neighborFinset_eq_degree]; exact hMC_deg v
            · have heq : M.neighborFinset v = M'.neighborFinset v := by
                ext z; simp only [mem_neighborFinset]
                exact ⟨fun h => h.elim id (fun h2 => absurd (hMC_inC _ _ h2).1 hvC), Or.inl⟩
              rw [← M.card_neighborFinset_eq_degree, heq, M'.card_neighborFinset_eq_degree]; exact hM'_deg v
          have hdisj : Disjoint M'.edgeFinset E_C := Finset.disjoint_left.mpr (fun e he1 he2 => by
            induction e using Sym2.ind with | _ x y =>
            exact (hM'_le (mem_edgeFinset.mp he1)).2.1 (hMC_inC x y (mem_edgeFinset.mp (hMC_e he2))).1)
          have hsub_M : M'.edgeFinset ∪ E_C ⊆ M.edgeFinset := fun e he => by
            rcases Finset.mem_union.mp he with h1 | h2
            · induction e using Sym2.ind with | _ x y => exact mem_edgeFinset.mpr (Or.inl (mem_edgeFinset.mp h1))
            · have h2' := hMC_e h2
              induction e using Sym2.ind with | _ x y => exact mem_edgeFinset.mpr (Or.inr (mem_edgeFinset.mp h2'))
          have hc := Finset.card_le_card hsub_M
          rw [Finset.card_union_of_disjoint hdisj, hEC_card] at hc
          have h1 : M'.edgeFinset.card = M'.edgeSet.ncard := by rw [← M'.coe_edgeFinset, Set.ncard_coe_finset]
          have h2 : M.edgeFinset.card = M.edgeSet.ncard := by rw [← M.coe_edgeFinset, Set.ncard_coe_finset]
          have hnuM := le_matchingNum_of_hasMatchingOfSize ⟨M, hM_le, fun w => by convert hM_deg w, rfl⟩
          omega
        omega
      · push Not at hdeg2
        have hG0 : ∀ v : Fin N, (deleteVertsEdges G ∅).degree v ≤ 1 := fun v => by
          have hle := hGdeg v; have h1 := hdeg1 v; have h2 := hdeg2 v
          have h0 : G.degree v = 0 := by omega
          exact le_trans (degree_le_of_le (deleteVertsEdges_le G ∅)) (by omega)
        have htau0 : tauK G 1 ≤ (∅ : Finset (Fin N)).card := tauK1_le_of_witness (W := ∅) hG0
        simp only [Finset.card_empty] at htau0; omega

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
