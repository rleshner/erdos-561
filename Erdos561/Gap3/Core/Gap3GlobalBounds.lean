module

public import Erdos561.Step3.NonShiftTools

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-- Deleting vertices of degree at most `d` removes at most `d` edges per vertex. -/
lemma edge_count_le_deg_mul_card_add_delete {N d : ℕ} (G : SimpleGraph (Fin N))
    (degrees : ∀ v, G.degree v ≤ d) (U : Finset (Fin N)) :
    G.edgeSet.ncard ≤ d * U.card + (deleteVertsEdges G U).edgeSet.ncard := by
  induction U using Finset.induction_on with
  | empty => simp [deleteVertsEdges_empty]
  | @insert v U fresh ih =>
    rw [Finset.card_insert_of_notMem fresh, deleteVertsEdges_insert, Nat.mul_succ]
    have step := edgeSet_ncard_eq_degree_add_deleteVertexEdges (deleteVertsEdges G U) v
    have degree : (deleteVertsEdges G U).degree v ≤ d := (degree_le_of_le (deleteVertsEdges_le G U)).trans (degrees v)
    omega

/-- Edge counts add over a subgraph and its complement in the host graph. -/
lemma edge_count_sdiff_add {N : ℕ} {H M : SimpleGraph (Fin N)} (sub : M ≤ H) :
    (H \ M).edgeSet.ncard + M.edgeSet.ncard = H.edgeSet.ncard := by
  simp only [← coe_edgeFinset, Set.ncard_coe_finset, edgeFinset_sdiff]
  exact Finset.card_sdiff_add_card_eq_card fun e he => mem_edgeFinset.mpr
    (SimpleGraph.edgeSet_mono sub (mem_edgeFinset.mp he))

/-- Removing a vertex set can lower the matching number by at most its cardinality. -/
lemma matchingNum_le_card_add_deleteVertsEdges {N : ℕ}
    (H_mid : SimpleGraph (Fin N)) (S : Finset (Fin N)) :
    matchingNum H_mid ≤ S.card + matchingNum (deleteVertsEdges H_mid S) := by
  induction S using Finset.induction_on with
  | empty => rw [deleteVertsEdges_empty]; simp
  | @insert a s has ihs =>
    rw [Finset.card_insert_of_notMem has, deleteVertsEdges_insert]
    have drop := matchingNum_le_deleteVertexEdges_succ (deleteVertsEdges H_mid s) a
    omega

lemma matchingNum_le_card_add_residual_edges {N : ℕ} (G : SimpleGraph (Fin N)) (U : Finset (Fin N)) :
    matchingNum G ≤ U.card + (deleteVertsEdges G U).edgeSet.ncard := by
  obtain ⟨M, hM, _, card⟩ := hasMatchingOfSize_matchingNum (deleteVertsEdges G U)
  have sub := Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hM) (Set.toFinite _)
  have bound := matchingNum_le_card_add_deleteVertsEdges G U
  omega

set_option maxHeartbeats 400000 in
/-- **Degree-2 & Unconditional Vertex Bounds on `K* + H_R`**:
For any `c : (starForestL a).Copy R` with `R ⊆ E(Ks₁) ∪ E(K*) ∪ E(H_R)`:
1. Unconditionally (NO `Δ(H_R) ≤ 1` needed!): `excessSum a' + 2 * a'.length ≤ K*.card + 2 * H_R.edgeSet.ncard`.
2. If `Δ(H_R) ≤ 1`: `countGe a' 2 + excessSum a' + a'.length ≤ K*.card + H_R.edgeSet.ncard`! -/
theorem red_Kstar_HR_extra_bounds {N : ℕ} {R H_R : SimpleGraph (Fin N)}
    {Ks₁ : Finset (Finset (Fin N))} {K_star : Finset (Fin N)}
    (hR_cov : ∀ x y, R.Adj x y →
      (∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K) ∨ (x ∈ K_star ∧ y ∈ K_star) ∨ H_R.Adj x y)
    {a : List ℕ} (ha : IsValidSeq a) (c : (starForestL a).Copy R) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let a' := a.drop W₁
    (excessSum a' + 2 * a'.length ≤ K_star.card + 2 * H_R.edgeSet.ncard) ∧
    ((∀ v : Fin N, H_R.degree v ≤ 1) →
      countGe a' 2 + excessSum a' + a'.length ≤ K_star.card + H_R.edgeSet.ncard) := by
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
  set L := I_rem.sort (· ≤ ·)
  have hLlen : L.length = I_rem.card := I_rem.length_sort (· ≤ ·)
  have hnd := I_rem.sort_nodup (· ≤ ·)
  have hsort_idx_le : ∀ (j : Fin a'.length), (L[j.val]'(by omega)).val ≤ W₁ + j.val := by
    intro j
    have hstrict : L.Pairwise (· < ·) := by
      have hP := I_rem.pairwise_sort (· ≤ ·)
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
    have hjlt := j.isLt; omega
  let g : Fin a'.length → Fin a.length := fun j => L[j.val]'(by omega)
  have hginj : Function.Injective g := fun j₁ j₂ hEq => by
    have hfin : (⟨j₁.val, by omega⟩ : Fin L.length) = ⟨j₂.val, by omega⟩ :=
      List.nodup_iff_injective_getElem.mp hnd hEq
    exact Fin.ext (congrArg (Fin.val : Fin L.length → ℕ) hfin)
  have hgmem : ∀ j : Fin a'.length, g j ∈ I_rem := fun j => (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
  have hget_le : ∀ j : Fin a'.length, a'[j] ≤ a[g j] := fun j => by
    have hdrop_len : a'.length = a.length - W₁ := List.length_drop
    have hjW : W₁ + j.val < a.length := by have := j.isLt; omega
    have ha'j : a'[j.val]'(j.isLt) = a[W₁ + j.val]'hjW := List.getElem_drop
    change a'[j.val]'(j.isLt) ≤ a[g j]; rw [ha'j]
    exact isValidSeq_antitone ha (show g j ≤ ⟨W₁ + j.val, hjW⟩ from Fin.mk_le_mk.mpr (hsort_idx_le j))
  let I_K := I_rem.filter (fun i => c ⟨i, 0⟩ ∈ K_star)
  let I_O := I_rem \ I_K
  let usedE : Fin a.length → Finset (Sym2 (Fin N)) := fun i =>
    ((Finset.univ : Finset (Fin a[i])).filter (fun l => H_R.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))).image
      (fun l => s(c ⟨i, 0⟩, c ⟨i, l.succ⟩))
  have hused_disj : (I_rem : Set (Fin a.length)).PairwiseDisjoint usedE := by
    intro i _ j _ hij; rw [Function.onFun, Finset.disjoint_left]; intro e he1 he2
    rcases Finset.mem_image.mp he1 with ⟨l1, _, rfl⟩
    rcases Finset.mem_image.mp he2 with ⟨l2, _, hEq⟩
    rcases Sym2.eq_iff.mp hEq with ⟨h0, _⟩ | ⟨h0, _⟩
    · exact hij (congrArg Sigma.fst (c.injective h0.symm))
    · exact hij (congrArg Sigma.fst (c.injective h0.symm))
  have hused_sub : I_rem.biUnion usedE ⊆ H_R.edgeFinset := by
    intro e he; rcases Finset.mem_biUnion.mp he with ⟨i, _, hei⟩
    rcases Finset.mem_image.mp hei with ⟨l, hl, rfl⟩
    exact mem_edgeFinset.mpr (Finset.mem_filter.mp hl).2
  have hused_card : ∀ i ∈ I_rem, (usedE i).card =
      ((Finset.univ : Finset (Fin a[i])).filter (fun l => H_R.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))).card := by
    intro i _; refine Finset.card_image_of_injOn (fun l1 _ l2 _ hEq => ?_)
    rcases Sym2.eq_iff.mp hEq with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h2)).2)
    · exfalso; exact Fin.succ_ne_zero _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h1)).2).symm
  have hIO_all : ∀ i ∈ I_O, (usedE i).card = a[i] := by
    intro i hi; have hi_rem := (Finset.mem_sdiff.mp hi).1
    have hnotK : c ⟨i, 0⟩ ∉ K_star := fun h => (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨hi_rem, h⟩)
    rw [hused_card i hi_rem]
    have hall : (Finset.univ : Finset (Fin a[i])).filter (fun l => H_R.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩)) = Finset.univ := by
      ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have hadj := c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)
      rcases hR_cov _ _ hadj with hK1 | ⟨hc0K, _⟩ | hHR
      · exfalso; exact (Finset.mem_sdiff.mp hi_rem).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hadj, hK1⟩)
      · exact absurd hc0K hnotK
      · exact hHR
    rw [hall, Finset.card_univ, Fintype.card_fin]
  let V_in : Fin a.length → Finset (Fin N) := fun i =>
    insert (c ⟨i, 0⟩) (((Finset.univ : Finset (Fin a[i])).filter (fun l => ¬ H_R.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))).image
      (fun l => c ⟨i, l.succ⟩))
  have hV_disj : (I_K : Set (Fin a.length)).PairwiseDisjoint V_in := by
    intro i _ j _ hij; rw [Function.onFun, Finset.disjoint_left]; intro v hv1 hv2
    have hfst : ∀ k, v ∈ V_in k → ∃ l : Fin (a[k] + 1), c ⟨k, l⟩ = v := fun k hvk => by
      rcases Finset.mem_insert.mp hvk with rfl | h2
      · exact ⟨0, rfl⟩
      · rcases Finset.mem_image.mp h2 with ⟨l, _, rfl⟩; exact ⟨l.succ, rfl⟩
    obtain ⟨l1, h1⟩ := hfst i hv1; obtain ⟨l2, h2⟩ := hfst j hv2
    exact hij (congrArg Sigma.fst (c.injective (h1.trans h2.symm)))
  have hV_sub : I_K.biUnion V_in ⊆ K_star := by
    intro v hv; rcases Finset.mem_biUnion.mp hv with ⟨i, hi, hvi⟩
    have hi_rem := (Finset.mem_filter.mp hi).1
    rcases Finset.mem_insert.mp hvi with rfl | h2
    · exact (Finset.mem_filter.mp hi).2
    · rcases Finset.mem_image.mp h2 with ⟨l, hl, rfl⟩
      have hadj := c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)
      rcases hR_cov _ _ hadj with hK1 | ⟨_, hclK⟩ | hHR
      · exfalso; exact (Finset.mem_sdiff.mp hi_rem).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hadj, hK1⟩)
      · exact hclK
      · exact absurd hHR (Finset.mem_filter.mp hl).2
  have hV_add : ∀ i ∈ I_K, (V_in i).card + (usedE i).card = 1 + a[i] := by
    intro i hi; have hi_rem := (Finset.mem_filter.mp hi).1
    have hnot : c ⟨i, 0⟩ ∉ ((Finset.univ : Finset (Fin a[i])).filter (fun l => ¬ H_R.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))).image
        (fun l => c ⟨i, l.succ⟩) := by
      intro hm; rcases Finset.mem_image.mp hm with ⟨l, _, hEq⟩
      exact Fin.succ_ne_zero l (eq_of_heq (Sigma.ext_iff.mp (c.injective hEq)).2)
    have him_card : (((Finset.univ : Finset (Fin a[i])).filter (fun l => ¬ H_R.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))).image
        (fun l => c ⟨i, l.succ⟩)).card =
        ((Finset.univ : Finset (Fin a[i])).filter (fun l => ¬ H_R.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))).card :=
      Finset.card_image_of_injOn (fun l1 _ l2 _ hEq => Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective hEq)).2))
    have hV_c : (V_in i).card = 1 + ((Finset.univ : Finset (Fin a[i])).filter (fun l => ¬ H_R.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))).card := by
      dsimp only [V_in]; rw [Finset.card_insert_of_notMem hnot, him_card]; omega
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin a[i])))
      (p := fun l => H_R.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
    rw [Finset.card_univ, Fintype.card_fin] at hpart
    rw [hV_c, hused_card i hi_rem]; omega
  have hsumV_le : ∑ i ∈ I_K, (V_in i).card ≤ K_star.card := by
    rw [← Finset.card_biUnion hV_disj]; exact Finset.card_le_card hV_sub
  have hsumE_le : ∑ i ∈ I_rem, (usedE i).card ≤ H_R.edgeSet.ncard := by
    rw [← Finset.card_biUnion hused_disj]
    have h1 := Finset.card_le_card hused_sub
    have h2 : H_R.edgeFinset.card = H_R.edgeSet.ncard := by rw [← Set.ncard_coe_finset, H_R.coe_edgeFinset]
    omega
  have hE_split : ∑ i ∈ I_O, (usedE i).card + ∑ i ∈ I_K, (usedE i).card = ∑ i ∈ I_rem, (usedE i).card :=
    Finset.sum_sdiff (Finset.filter_subset _ _)
  have hpos_a' : ∀ j : Fin a'.length, 1 ≤ a'[j] := fun j => by
    have hdrop_len : a'.length = a.length - W₁ := List.length_drop
    have hjW : W₁ + j.val < a.length := by have := j.isLt; omega
    have ha'j : a'[j.val]'(j.isLt) = a[W₁ + j.val]'hjW := List.getElem_drop
    change 1 ≤ a'[j.val]'(j.isLt); rw [ha'j]; exact isValidSeq_pos ha ⟨W₁ + j.val, hjW⟩
  have hsum_a' : ∑ j : Fin a'.length, a'[j] = excessSum a' + a'.length := by
    unfold excessSum
    calc ∑ j : Fin a'.length, a'[j] = ∑ j : Fin a'.length, ((a'[j] - 1) + 1) :=
          Finset.sum_congr rfl (fun j _ => by have := hpos_a' j; omega)
      _ = (∑ j : Fin a'.length, (a'[j] - 1)) + ∑ _j : Fin a'.length, 1 := Finset.sum_add_distrib
      _ = excessSum a' + a'.length := by simp [excessSum]
  constructor
  · have h1 : excessSum a' + 2 * a'.length ≤ ∑ i ∈ I_rem, (1 + a[i]) := by
      have hge : ∑ j : Fin a'.length, (1 + a'[j]) ≤ ∑ i ∈ I_rem, (1 + a[i]) := by
        calc ∑ j : Fin a'.length, (1 + a'[j]) ≤ ∑ j : Fin a'.length, (1 + a[g j]) :=
              Finset.sum_le_sum (fun j _ => Nat.add_le_add_left (hget_le j) 1)
          _ = ∑ i ∈ Finset.univ.image g, (1 + a[i]) :=
              (Finset.sum_image (f := fun i : Fin a.length => 1 + a[i]) (fun x _ y _ h => hginj h)).symm
          _ ≤ ∑ i ∈ I_rem, (1 + a[i]) := Finset.sum_le_sum_of_subset (fun i hi => by
              rcases Finset.mem_image.mp hi with ⟨j, _, rfl⟩; exact hgmem j)
      have heq : ∑ j : Fin a'.length, (1 + a'[j]) = a'.length + ∑ j : Fin a'.length, a'[j] := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      omega
    have hsplit : ∑ i ∈ I_O, (1 + a[i]) + ∑ i ∈ I_K, (1 + a[i]) = ∑ i ∈ I_rem, (1 + a[i]) :=
      Finset.sum_sdiff (Finset.filter_subset _ _)
    have hK_eq : ∑ i ∈ I_K, (1 + a[i]) = ∑ i ∈ I_K, (V_in i).card + ∑ i ∈ I_K, (usedE i).card := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun i hi => (hV_add i hi).symm)
    have hO_le : ∑ i ∈ I_O, (1 + a[i]) ≤ 2 * ∑ i ∈ I_O, (usedE i).card := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum (fun i hi => ?_)
      rw [hIO_all i hi]; have := isValidSeq_pos ha i; omega
    omega
  · intro hHR_deg
    have hIO_deg1 : ∀ i ∈ I_O, a[i] = 1 := fun i hi => by
      have hi_rem := (Finset.mem_sdiff.mp hi).1
      have hpos := isValidSeq_pos ha i
      by_contra hne
      have h2 : 2 ≤ a[i] := by omega
      have hcard := hIO_all i hi
      rw [hused_card i hi_rem] at hcard
      have hsub : ((Finset.univ : Finset (Fin a[i])).filter (fun l => H_R.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))).image
          (fun l => c ⟨i, l.succ⟩) ⊆ H_R.neighborFinset (c ⟨i, 0⟩) := by
        intro w hw; rcases Finset.mem_image.mp hw with ⟨l, hl, rfl⟩
        exact (mem_neighborFinset ..).mpr (Finset.mem_filter.mp hl).2
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injOn (f := fun l : Fin a[i] => c ⟨i, l.succ⟩) (fun l1 _ l2 _ hEq =>
            Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective hEq)).2)),
          hcard, H_R.card_neighborFinset_eq_degree] at hle
      have := hHR_deg (c ⟨i, 0⟩); omega
    let ind2 : ℕ → ℕ := fun x => if 2 ≤ x then 1 + x else x
    have hcg_sum : ∑ j : Fin a'.length, ind2 a'[j] = countGe a' 2 + excessSum a' + a'.length := by
      have h1 : ∑ j : Fin a'.length, ind2 a'[j] =
          (∑ j : Fin a'.length, (if 2 ≤ a'[j] then 1 else 0)) + ∑ j : Fin a'.length, a'[j] := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl (fun j _ => ?_)
        dsimp only [ind2]; split_ifs <;> omega
      have h2 : (∑ j : Fin a'.length, (if 2 ≤ a'[j] then 1 else 0)) = countGe a' 2 := by
        rw [← Finset.card_filter]; exact (countGe_eq_card_fin a' 2).symm
      rw [h1, h2, hsum_a']; omega
    have hmono : ∀ {x y : ℕ}, x ≤ y → ind2 x ≤ ind2 y := fun {x y} hxy => by
      dsimp only [ind2]; split_ifs <;> omega
    have hle_rem : countGe a' 2 + excessSum a' + a'.length ≤ ∑ i ∈ I_rem, ind2 a[i] := by
      rw [← hcg_sum]
      calc ∑ j : Fin a'.length, ind2 a'[j] ≤ ∑ j : Fin a'.length, ind2 a[g j] :=
            Finset.sum_le_sum (fun j _ => hmono (hget_le j))
        _ = ∑ i ∈ Finset.univ.image g, ind2 a[i] :=
            (Finset.sum_image (f := fun i : Fin a.length => ind2 a[i]) (fun x _ y _ h => hginj h)).symm
        _ ≤ ∑ i ∈ I_rem, ind2 a[i] := Finset.sum_le_sum_of_subset (fun i hi => by
            rcases Finset.mem_image.mp hi with ⟨j, _, rfl⟩; exact hgmem j)
    have hsplit : ∑ i ∈ I_O, ind2 a[i] + ∑ i ∈ I_K, ind2 a[i] = ∑ i ∈ I_rem, ind2 a[i] :=
      Finset.sum_sdiff (Finset.filter_subset _ _)
    have hO_eq : ∑ i ∈ I_O, ind2 a[i] = ∑ i ∈ I_O, (usedE i).card := by
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have h1 := hIO_deg1 i hi; rw [hIO_all i hi]; dsimp only [ind2]; rw [h1]; simp
    have hK_le : ∑ i ∈ I_K, ind2 a[i] ≤ ∑ i ∈ I_K, (V_in i).card + ∑ i ∈ I_K, (usedE i).card := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum (fun i hi => ?_)
      rw [hV_add i hi]; dsimp only [ind2]; split_ifs <;> omega
    omega

/-- **All-`Ks` Non-Boundary-First `U₁` Matching Bound**:
Given a matching graph `H₂ ≤ G` (`Δ(H₂) ≤ 1`), pairwise disjoint `Ks` with `ν(G[K]) = K.card / 2`,
and `k₁ ≤ e(H₂)`, picks non-`Ks`-touching edges FIRST into `U₁` (`|U₁| = k₁`) so `H_R := H₂ - U₁`
satisfies `e(H_R) + k₁ = e(H₂)` and EITHER:
- `w_tot + k₁ + e(H_R) - bdryEdgeCount H_R V_all ≤ matchingNum G`, OR
- `bdryEdgeCount H_R V_all = e(H_R)`! -/
theorem smart_u1_matching_bound_allKs {N : ℕ} {G H₂ : SimpleGraph (Fin N)}
    (hH₂_le : H₂ ≤ G) (hH₂_deg : ∀ v : Fin N, H₂.degree v ≤ 1)
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hnuK : ∀ K ∈ Ks, matchingNum (inducedOn G K) = K.card / 2)
    {k₁ : ℕ} (hk₁ : k₁ ≤ H₂.edgeSet.ncard) :
    let V_all := Ks.toFinset.biUnion id
    ∃ U₁ : Finset (Fin N),
      U₁.card = k₁ ∧
      (deleteVertsEdges H₂ U₁).edgeSet.ncard + k₁ = H₂.edgeSet.ncard ∧
      ((Ks.map (fun K => K.card / 2)).sum + k₁ + (deleteVertsEdges H₂ U₁).edgeSet.ncard -
          bdryEdgeCount (deleteVertsEdges H₂ U₁) V_all ≤ matchingNum G ∨
        bdryEdgeCount (deleteVertsEdges H₂ U₁) V_all = (deleteVertsEdges H₂ U₁).edgeSet.ncard) := by
  intro V_all
  have hnu_all : (Ks.map (fun K => K.card / 2)).sum ≤ matchingNum (inducedOn G V_all) := by
    have hex : ∀ K : {K // K ∈ Ks.toFinset}, ∃ M : SimpleGraph (Fin N),
        M ≤ inducedOn G K.1 ∧ (∀ v, M.degree v ≤ 1) ∧ M.edgeSet.ncard = K.1.card / 2 := fun K => by
      obtain ⟨M, hM1, hM2, hM3⟩ := hasMatchingOfSize_matchingNum (inducedOn G K.1)
      exact ⟨M, hM1, hM2, hM3.trans (hnuK K.1 (List.mem_toFinset.mp K.2))⟩
    choose fM hfM using hex
    have hKs_disj : ∀ K₁ ∈ Ks.toFinset, ∀ K₂ ∈ Ks.toFinset, K₁ ≠ K₂ → Disjoint K₁ K₂ := by
      intro K₁ h1 K₂ h2 hne
      have h1' := List.mem_toFinset.mp h1; have h2' := List.mem_toFinset.mp h2
      rcases List.getElem_of_mem h1' with ⟨i, hi, rfl⟩
      rcases List.getElem_of_mem h2' with ⟨j, hj, rfl⟩
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact List.pairwise_iff_getElem.mp hdisj i j hi hj hlt
      · exact absurd rfl hne
      · exact (List.pairwise_iff_getElem.mp hdisj j i hj hi hgt).symm
    let M_all : SimpleGraph (Fin N) :=
      { Adj := fun x y => ∃ K : {K // K ∈ Ks.toFinset}, (fM K).Adj x y
        symm := ⟨fun _ _ ⟨K, h⟩ => ⟨K, h.symm⟩⟩
        loopless := ⟨fun x ⟨K, h⟩ => (fM K).loopless.irrefl x h⟩ }
    have hM_le : M_all ≤ inducedOn G V_all := fun x y ⟨K, h⟩ => by
      have hK := (hfM K).1 h
      exact ⟨Finset.mem_biUnion.mpr ⟨K.1, K.2, hK.1⟩, Finset.mem_biUnion.mpr ⟨K.1, K.2, hK.2.1⟩, hK.2.2⟩
    have hM_deg : ∀ v : Fin N, M_all.degree v ≤ 1 := fun v => by
      by_cases hexv : ∃ K : {K // K ∈ Ks.toFinset}, v ∈ K.1
      · obtain ⟨K0, hvK0⟩ := hexv
        have heq : M_all.neighborFinset v = (fM K0).neighborFinset v := by
          ext w; rw [mem_neighborFinset, mem_neighborFinset]; dsimp only [M_all]
          refine ⟨fun ⟨K, hK⟩ => ?_, fun h => ⟨K0, h⟩⟩
          have hvK : v ∈ K.1 := ((hfM K).1 hK).1
          have hEq : K = K0 := by
            by_contra hne
            exact Finset.disjoint_left.mp (hKs_disj K.1 K.2 K0.1 K0.2 (fun h => hne (Subtype.ext h))) hvK hvK0
          exact hEq ▸ hK
        rw [← M_all.card_neighborFinset_eq_degree, heq, (fM K0).card_neighborFinset_eq_degree]
        exact (hfM K0).2.1 v
      · have hemp : M_all.neighborFinset v = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro w hw
          rcases (mem_neighborFinset ..).mp hw with ⟨K, hK⟩
          exact hexv ⟨K, ((hfM K).1 hK).1⟩
        rw [← M_all.card_neighborFinset_eq_degree, hemp]; simp
    have hM_edge : M_all.edgeFinset = (Finset.univ : Finset {K // K ∈ Ks.toFinset}).biUnion (fun K => (fM K).edgeFinset) := by
      ext e; induction e using Sym2.ind with | _ x y => simp [M_all]
    have hM_disj : ((Finset.univ : Finset {K // K ∈ Ks.toFinset}) : Set {K // K ∈ Ks.toFinset}).PairwiseDisjoint
        (fun K => (fM K).edgeFinset) := by
      intro K1 _ K2 _ hne; rw [Function.onFun, Finset.disjoint_left]; intro e h1 h2
      induction e using Sym2.ind with | _ x y =>
        rw [mem_edgeFinset] at h1 h2
        exact Finset.disjoint_left.mp (hKs_disj K1.1 K1.2 K2.1 K2.2 (fun h => hne (Subtype.ext h)))
          ((hfM K1).1 h1).1 ((hfM K2).1 h2).1
    have hM_card : M_all.edgeSet.ncard = (Ks.map (fun K => K.card / 2)).sum := by
      rw [← M_all.coe_edgeFinset, Set.ncard_coe_finset, hM_edge, Finset.card_biUnion hM_disj]
      have h1 : ∑ K : {K // K ∈ Ks.toFinset}, (fM K).edgeFinset.card = ∑ K ∈ Ks.toFinset, K.card / 2 := by
        rw [← Finset.sum_attach Ks.toFinset (fun K => K.card / 2)]
        refine Finset.sum_congr rfl (fun K _ => ?_)
        have heq : (fM K).edgeFinset.card = (fM K).edgeSet.ncard := by
          rw [← Set.ncard_coe_finset, (fM K).coe_edgeFinset]
        rw [heq, (hfM K).2.2]
      rw [h1, List.sum_toFinset _ hnd]
    exact le_matchingNum_of_hasMatchingOfSize ⟨M_all, hM_le, fun v => by convert hM_deg v, hM_card⟩
  let E_out := H₂.edgeFinset.filter (fun e => ¬ ∃ v ∈ V_all, v ∈ e)
  let E_bdry := H₂.edgeFinset.filter (fun e => ∃ v ∈ V_all, v ∈ e)
  have hE_part : E_bdry.card + E_out.card = H₂.edgeSet.ncard := by
    have h1 := Finset.card_filter_add_card_filter_not (s := H₂.edgeFinset) (p := fun e => ∃ v ∈ V_all, v ∈ e)
    have h2 : H₂.edgeFinset.card = H₂.edgeSet.ncard := by rw [← Set.ncard_coe_finset, H₂.coe_edgeFinset]
    change E_bdry.card + E_out.card = H₂.edgeFinset.card at h1; omega
  have hnu_ge : (Ks.map (fun K => K.card / 2)).sum + E_out.card ≤ matchingNum G := by
    obtain ⟨MK, hMKle, hMKdeg, hMKcard⟩ := hasMatchingOfSize_matchingNum (inducedOn G V_all)
    let M_out : SimpleGraph (Fin N) := SimpleGraph.fromEdgeSet (E_out : Set (Sym2 (Fin N)))
    have hMout_adj : ∀ u v, M_out.Adj u v ↔ s(u, v) ∈ E_out := fun u v => by
      simp only [M_out, fromEdgeSet_adj, Finset.mem_coe]
      exact ⟨fun h => h.1, fun h => ⟨h, H₂.ne_of_adj (mem_edgeFinset.mp (Finset.mem_filter.mp h).1)⟩⟩
    have hMout_le : M_out ≤ G := fun u v h => hH₂_le (mem_edgeFinset.mp (Finset.mem_filter.mp ((hMout_adj u v).mp h)).1)
    let M := MK ⊔ M_out
    have hMle : M ≤ G := sup_le (fun u v h => (hMKle h).2.2) hMout_le
    have hMdeg : ∀ v : Fin N, M.degree v ≤ 1 := fun v => by
      by_cases hvV : v ∈ V_all
      · have hno : ∀ w, ¬ M_out.Adj v w := fun w h =>
          (Finset.mem_filter.mp ((hMout_adj v w).mp h)).2 ⟨v, hvV, Sym2.mem_mk_left v w⟩
        have heq : M.neighborFinset v = MK.neighborFinset v := by
          ext w; rw [mem_neighborFinset, mem_neighborFinset]; simp only [M, SimpleGraph.sup_adj]
          exact ⟨fun h => h.elim id (fun h2 => absurd h2 (hno w)), Or.inl⟩
        rw [← M.card_neighborFinset_eq_degree, heq, MK.card_neighborFinset_eq_degree]; exact hMKdeg v
      · have hno : ∀ w, ¬ MK.Adj v w := fun w h => hvV (hMKle h).1
        have hsub : M.neighborFinset v ⊆ H₂.neighborFinset v := fun w hw => by
          rw [mem_neighborFinset] at hw ⊢
          rcases hw with h1 | h2
          · exact absurd h1 (hno w)
          · exact mem_edgeFinset.mp (Finset.mem_filter.mp ((hMout_adj v w).mp h2)).1
        rw [← M.card_neighborFinset_eq_degree]
        exact le_trans (Finset.card_le_card hsub) (by rw [H₂.card_neighborFinset_eq_degree]; exact hH₂_deg v)
    have hdisjE : Disjoint MK.edgeSet M_out.edgeSet := Set.disjoint_left.mpr (fun e h1 h2 => by
      induction e using Sym2.ind with | _ u v =>
        rw [mem_edgeSet] at h1 h2
        exact (Finset.mem_filter.mp ((hMout_adj u v).mp h2)).2 ⟨u, (hMKle h1).1, Sym2.mem_mk_left u v⟩)
    have hMout_e : M_out.edgeSet = (E_out : Set (Sym2 (Fin N))) := by
      ext e; induction e using Sym2.ind with | _ u v => rw [mem_edgeSet, Finset.mem_coe, hMout_adj]
    have hMe : M.edgeSet.ncard = MK.edgeSet.ncard + E_out.card := by
      rw [SimpleGraph.edgeSet_sup, Set.ncard_union_eq hdisjE (Set.toFinite _) (Set.toFinite _), hMout_e, Set.ncard_coe_finset]
    have hle := le_matchingNum_of_hasMatchingOfSize ⟨M, hMle, fun v => by convert hMdeg v, rfl⟩
    omega
  have hpick_del : ∀ (E₁ : Finset (Sym2 (Fin N))), E₁ ⊆ H₂.edgeFinset →
      ∃ U₁ : Finset (Fin N), U₁.card = E₁.card ∧ (deleteVertsEdges H₂ U₁).edgeFinset = H₂.edgeFinset \ E₁ := by
    intro E₁ hE₁
    have hex_end : ∀ e : {e // e ∈ E₁}, ∃ v : Fin N, v ∈ e.1 := fun e => by
      rcases e.1 with ⟨u, v⟩; exact ⟨u, Sym2.mem_mk_left u v⟩
    choose fv hfv using hex_end
    have hfv_inj : Function.Injective fv := fun e₁ e₂ hEq => by
      by_contra hne
      have hm1 : e₁.1 ∈ H₂.edgeSet := mem_edgeFinset.mp (hE₁ e₁.2)
      have hm2 : e₂.1 ∈ H₂.edgeSet := mem_edgeFinset.mp (hE₁ e₂.2)
      obtain ⟨w₁, hw₁⟩ := Sym2.mem_iff_exists.mp (hfv e₁)
      obtain ⟨w₂, hw₂⟩ := Sym2.mem_iff_exists.mp (hfv e₂)
      have hadj1 : H₂.Adj (fv e₁) w₁ := by rw [hw₁, mem_edgeSet] at hm1; exact hm1
      have hadj2 : H₂.Adj (fv e₁) w₂ := by rw [hw₂, ← hEq, mem_edgeSet] at hm2; exact hm2
      have hw12 : w₁ ≠ w₂ := fun h => hne (Subtype.ext (hw₁.trans (by rw [h, hEq, ← hw₂])))
      have h2le : 2 ≤ H₂.degree (fv e₁) := by
        rw [← H₂.card_neighborFinset_eq_degree]
        have hsub : ({w₁, w₂} : Finset (Fin N)) ⊆ H₂.neighborFinset (fv e₁) := by
          intro z hz; rw [mem_neighborFinset]
          rcases Finset.mem_insert.mp hz with rfl | hz2; exact hadj1; rw [Finset.mem_singleton.mp hz2]; exact hadj2
        have hle := Finset.card_le_card hsub; rw [Finset.card_pair hw12] at hle; exact hle
      have := hH₂_deg (fv e₁); omega
    let U₁ := (Finset.univ : Finset {e // e ∈ E₁}).image fv
    refine ⟨U₁, by rw [Finset.card_image_of_injective _ hfv_inj, Finset.card_univ, Fintype.card_coe], ?_⟩
    ext e; simp only [mem_edgeFinset, Finset.mem_sdiff]
    induction e using Sym2.ind with
    | _ x y =>
      simp only [mem_edgeSet, deleteVertsEdges]
      constructor
      · rintro ⟨hH, hxU, hyU⟩; refine ⟨hH, fun hE => ?_⟩
        have hmemU : fv ⟨s(x, y), hE⟩ ∈ U₁ := Finset.mem_image.mpr ⟨⟨s(x, y), hE⟩, Finset.mem_univ _, rfl⟩
        rcases Sym2.mem_iff.mp (hfv ⟨s(x, y), hE⟩) with h1 | h2
        · exact hxU (h1 ▸ hmemU)
        · exact hyU (h2 ▸ hmemU)
      · rintro ⟨hH, hnotE⟩
        have huniq : ∀ u w, H₂.Adj u w → u ∈ U₁ → s(u, w) ∈ E₁ := fun u w huw huU => by
          rcases Finset.mem_image.mp huU with ⟨e₁, _, huEq⟩
          obtain ⟨w₁, hw₁⟩ := Sym2.mem_iff_exists.mp (hfv e₁)
          have hm1 : e₁.1 ∈ H₂.edgeSet := mem_edgeFinset.mp (hE₁ e₁.2)
          have hadj1 : H₂.Adj u w₁ := by rw [hw₁, huEq, mem_edgeSet] at hm1; exact hm1
          have hww : w₁ = w := by
            by_contra hne
            have h2le : 2 ≤ H₂.degree u := by
              rw [← H₂.card_neighborFinset_eq_degree]
              have hsub : ({w₁, w} : Finset (Fin N)) ⊆ H₂.neighborFinset u := by
                intro z hz; rw [mem_neighborFinset]
                rcases Finset.mem_insert.mp hz with rfl | hz2; exact hadj1; rw [Finset.mem_singleton.mp hz2]; exact huw
              have hle := Finset.card_le_card hsub; rw [Finset.card_pair hne] at hle; exact hle
            have := hH₂_deg u; omega
          have heq : e₁.1 = s(u, w) := hw₁.trans (by rw [huEq, hww])
          exact heq ▸ e₁.2
        refine ⟨hH, fun hx => hnotE (huniq x y hH hx), fun hy => hnotE (by rw [Sym2.eq_swap]; exact huniq y x hH.symm hy)⟩
  by_cases hcase : k₁ ≤ E_out.card
  · obtain ⟨E₁, hE₁sub, hE₁card⟩ := Finset.exists_subset_card_eq hcase
    obtain ⟨U₁, hU₁card, hU₁ef⟩ := hpick_del E₁ (Subset.trans hE₁sub (Finset.filter_subset _ _))
    have hHR_nc : (deleteVertsEdges H₂ U₁).edgeSet.ncard = H₂.edgeSet.ncard - k₁ := by
      rw [← (deleteVertsEdges H₂ U₁).coe_edgeFinset, Set.ncard_coe_finset, hU₁ef,
          Finset.card_sdiff_of_subset (Subset.trans hE₁sub (Finset.filter_subset _ _)), hE₁card]
      have h2 : H₂.edgeFinset.card = H₂.edgeSet.ncard := by rw [← Set.ncard_coe_finset, H₂.coe_edgeFinset]
      omega
    have hbdry_eq : bdryEdgeCount (deleteVertsEdges H₂ U₁) V_all = E_bdry.card := by
      unfold bdryEdgeCount; rw [hU₁ef]; congr 1; ext e
      simp only [Finset.mem_filter, Finset.mem_sdiff, E_bdry]
      refine ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, fun he1 => (Finset.mem_filter.mp (hE₁sub he1)).2 h2⟩, h2⟩⟩
    exact ⟨U₁, hU₁card.trans hE₁card, by omega, Or.inl (by omega)⟩
  · have hrem : k₁ - E_out.card ≤ E_bdry.card := by omega
    obtain ⟨E₂, hE₂sub, hE₂card⟩ := Finset.exists_subset_card_eq hrem
    have hdisj12 : Disjoint E_out E₂ :=
      Finset.disjoint_left.mpr (fun e h1 h2 => (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp (hE₂sub h2)).2)
    let E₁ := E_out ∪ E₂
    have hE₁sub : E₁ ⊆ H₂.edgeFinset := Finset.union_subset (Finset.filter_subset _ _) (Subset.trans hE₂sub (Finset.filter_subset _ _))
    have hE₁card : E₁.card = k₁ := by rw [Finset.card_union_of_disjoint hdisj12, hE₂card]; omega
    obtain ⟨U₁, hU₁card, hU₁ef⟩ := hpick_del E₁ hE₁sub
    have hHR_nc : (deleteVertsEdges H₂ U₁).edgeSet.ncard = H₂.edgeSet.ncard - k₁ := by
      rw [← (deleteVertsEdges H₂ U₁).coe_edgeFinset, Set.ncard_coe_finset, hU₁ef,
          Finset.card_sdiff_of_subset hE₁sub, hE₁card]
      have h2 : H₂.edgeFinset.card = H₂.edgeSet.ncard := by rw [← Set.ncard_coe_finset, H₂.coe_edgeFinset]
      omega
    have hbdry_all : bdryEdgeCount (deleteVertsEdges H₂ U₁) V_all = (deleteVertsEdges H₂ U₁).edgeSet.ncard := by
      unfold bdryEdgeCount; rw [← (deleteVertsEdges H₂ U₁).coe_edgeFinset, Set.ncard_coe_finset]
      congr 1; rw [Finset.filter_eq_self]
      intro e he; rw [hU₁ef] at he; rcases Finset.mem_sdiff.mp he with ⟨heH, hnotE1⟩
      by_contra hno; exact hnotE1 (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heH, hno⟩))
    exact ⟨U₁, hU₁card.trans hE₁card, by omega, Or.inr hbdry_all⟩

end Erdos561
