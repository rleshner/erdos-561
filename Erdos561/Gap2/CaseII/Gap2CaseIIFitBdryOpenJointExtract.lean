module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenBudgetPack

public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-- Keep the distinguished component intact and use the original red and blue
shifts on all other components. -/
theorem fitBdry_joint_extract_subgraph {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀) :
    ∃ G : SimpleGraph (Fin ctx.N), G ≤ ctx.G ∧ Arrows G (starForestL w.a') (starForestL w.b') ∧
      delIntEdges G w.K_star = ctx.H := by
  let P := ctx.Ks.filter (fun K => decide (K ≠ w.K_star))
  have hP (K) : K ∈ P ↔ K ∈ ctx.Ks ∧ K ≠ w.K_star := by
    change K ∈ ctx.Ks.filter (fun K => decide (K ≠ w.K_star)) ↔ _
    rw [List.mem_filter,decide_eq_true_eq]
  have he : P.toFinset=ctx.Ks.toFinset.erase w.K_star := by
    ext K
    simp only [List.mem_toFinset,Finset.mem_erase,hP,and_comm]
  have hlen (l : List ℕ) (n : ℕ) (hp : 1 ≤ (l.drop n).length) : n < l.length := by
    by_contra hn
    rw [List.length_drop,Nat.sub_eq_zero_of_le (le_of_not_gt hn)] at hp
    exact (by decide : ¬ (1 ≤ (0 : ℕ))) hp
  have h₁ := hlen w.a w.W₁ (isValidSeq_length_pos w.ha')
  have h₂ := hlen w.b (w.W₂+ctx.X.card) (isValidSeq_length_pos w.hb')
  have hdisj : P.Pairwise Disjoint := ctx.hdisj.filter _
  have hrest : (∑ K ∈ P.toFinset \ w.Ks₁,K.card/2)=w.W₂ := by rw [he]; rfl
  have ha : (∑ K ∈ w.Ks₁,K.card/2)+(∅ : Finset (Fin ctx.N)).card=w.W₁ := Nat.add_zero _
  have hb : (∑ K ∈ P.toFinset \ w.Ks₁,K.card/2)+(ctx.X \ ∅).card = w.W₂+ctx.X.card := by
    rw [Finset.sdiff_empty,hrest]
  have arr := arrows_of_comp_bipartition w.ha w.hb w.hArr P hdisj ctx.X w.Ks₁
    (he ▸ w.hKs₁) ∅ (Finset.empty_subset _) (ha ▸ h₁) (hb ▸ h₂)
  rw [ha,hb] at arr
  refine ⟨_,(deleteVertsEdges_le _ _).trans (delIntEdgesList_le _ _),arr,?_⟩
  ext x y
  simp only [delIntEdges_adj,deleteVertsEdges,CaseIICtx.H,delIntEdgesList_adj_iff,hP]
  constructor
  · rintro ⟨⟨⟨hg,hp⟩,hx,hy⟩,hk⟩
    refine ⟨⟨hg,fun K hm => ?_⟩,hx,hy⟩
    by_cases heq : K=w.K_star
    · simpa only [heq] using hk
    · exact hp _ ⟨hm,heq⟩
  · rintro ⟨⟨hg,hh⟩,hx,hy⟩
    exact ⟨⟨⟨hg,fun K hK => hh K hK.1⟩,hx,hy⟩,hh _ w.hK⟩

theorem fitBdry_joint_extract {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀) :
    ∃ G : SimpleGraph (Fin ctx.N), Arrows G (starForestL w.a') (starForestL w.b') ∧
      delIntEdges G w.K_star = ctx.H := by
  obtain ⟨G,_,rest⟩ := fitBdry_joint_extract_subgraph w
  exact ⟨G,rest⟩

/-- The total full vertex cost of all stars centered in K is bounded by its
vertices plus the boundary incidence consumed by their exterior leaves. -/
theorem fitBdry_joint_center_volume {N : ℕ} {G JG : SimpleGraph (Fin N)} (hle : JG ≤ G)
    {b : List ℕ} (c : (starForestL b).Copy JG) (K : Finset (Fin N))
    (J : Finset (Fin b.length)) (hJ : ∀ i ∈ J, c ⟨i,0⟩ ∈ K) :
    ∑ i ∈ J, (b[i]+1) ≤ K.card+∑ x ∈ K,(delIntEdges G K).degree x := by
  let I (i : Fin b.length) := (Finset.univ : Finset (Fin (b[i]+1))).filter (fun j => c ⟨i,j⟩ ∈ K)
  let V (i : Fin b.length) := (I i).image (fun j => c ⟨i,j⟩)
  have hin (i : Fin b.length) : Function.Injective (fun j : Fin (b[i]+1) => c ⟨i,j⟩) := by
    intro j k he
    exact eq_of_heq (Sigma.ext_iff.mp (c.injective he)).2
  have hcover : J.biUnion V ⊆ K := by
    intro x hx
    obtain ⟨i,_,hxi⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hxi
    exact (Finset.mem_filter.mp hj).2
  have hdisj : (J : Set (Fin b.length)).PairwiseDisjoint V := by
    intro i _ k _ hne
    rw [Function.onFun,Finset.disjoint_left]
    intro x hx hy
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q,_,he⟩ := Finset.mem_image.mp hy
    exact hne (congrArg Sigma.fst (c.injective he.symm))
  have hinside : (∑ i ∈ J,(I i).card) ≤ K.card := by
    have him (i : Fin b.length) : (V i).card=(I i).card := Finset.card_image_of_injective _ (hin i)
    have hle' := Finset.card_le_card hcover
    rw [Finset.card_biUnion hdisj] at hle'
    simpa only [him] using hle'
  let H := delIntEdges G K
  have hper (i : Fin b.length) (hi : i ∈ J) : b[i]+1 ≤ (I i).card+H.degree (c ⟨i,0⟩) := by
    let O := (Finset.univ : Finset (Fin (b[i]+1))).filter (fun j => c ⟨i,j⟩ ∉ K)
    have hsub : O.image (fun j => c ⟨i,j⟩) ⊆ H.neighborFinset (c ⟨i,0⟩) := by
      intro x hx
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
      have hout := (Finset.mem_filter.mp hj).2
      obtain rfl | ⟨p,rfl⟩ := Fin.eq_zero_or_eq_succ j
      · exact (hout (hJ i hi)).elim
      · rw [mem_neighborFinset,delIntEdges_adj]
        exact ⟨hle (c.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun k => b[k]) i p)),
          fun h => hout h.2⟩
    have hcnt := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (hin i),H.card_neighborFinset_eq_degree] at hcnt
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (b[i]+1))))
      (p := fun j => c ⟨i,j⟩ ∈ K)
    change (I i).card+O.card=_ at hpart
    rw [Finset.card_univ,Fintype.card_fin] at hpart
    linarith only [hpart,hcnt]
  have hdeg : (∑ i ∈ J,H.degree (c ⟨i,0⟩)) ≤ ∑ x ∈ K,H.degree x := by
    calc
      (∑ i ∈ J,H.degree (c ⟨i,0⟩)) = ∑ x ∈ J.image (fun i => c ⟨i,0⟩),H.degree x := by
        rw [Finset.sum_image]
        exact fun _ _ _ _ he => congrArg Sigma.fst (c.injective he)
      _ ≤ _ := Finset.sum_le_sum_of_subset (fun x hx => by
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
        exact hJ i hi)
  have hsum := Finset.sum_le_sum hper
  simp only [Finset.sum_add_distrib] at hsum ⊢
  exact hsum.trans (Nat.add_le_add hinside hdeg)

end Erdos561
