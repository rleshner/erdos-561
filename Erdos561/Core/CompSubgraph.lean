module

public import Erdos561.Core.EdgeColoring

@[expose] public section

/-!
# Connected-Component Subgraph & Star-Forest Containment Bounds

Extracted from `LovaszObstruction` so downstream general `s × t` engines
do not depend on the 2,400-line `3 × 3` Lovász obstruction casework.
-/

namespace Erdos561

open SimpleGraph Finset
open scoped Classical

/-- Helper: set of edges of `G` inside a connected component `C`. -/
noncomputable def compEdgeFinset {N : ℕ} (G : SimpleGraph (Fin N)) (C : G.ConnectedComponent) :
    Finset (Sym2 (Fin N)) :=
  G.edgeFinset.filter (fun e => ∃ u ∈ C.supp, u ∈ e)

lemma compEdgeFinset_pairwiseDisjoint {N : ℕ} (G : SimpleGraph (Fin N)) (S : Finset G.ConnectedComponent) :
    (S : Set G.ConnectedComponent).PairwiseDisjoint (compEdgeFinset G) := by
  intro C₁ _ C₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
  intro e h1 h2
  induction e using Sym2.ind with
  | _ u v =>
    have hGuv : G.Adj u v := mem_edgeFinset.mp (Finset.mem_filter.mp h1).1
    obtain ⟨w₁, hw1C, hw1m⟩ := (Finset.mem_filter.mp h1).2
    obtain ⟨w₂, hw2C, hw2m⟩ := (Finset.mem_filter.mp h2).2
    have hreach : G.Reachable w₁ w₂ := by
      rw [Sym2.mem_iff] at hw1m hw2m
      rcases hw1m with rfl | rfl <;> rcases hw2m with rfl | rfl
      · exact Reachable.refl _
      · exact hGuv.reachable
      · exact hGuv.reachable.symm
      · exact Reachable.refl _
    rw [ConnectedComponent.mem_supp_iff] at hw1C hw2C
    exact hne (hw1C.symm.trans ((ConnectedComponent.eq.mpr hreach).trans hw2C))

lemma starForest_noniso_card_le {N s : ℕ} {R : SimpleGraph (Fin N)} [DecidableRel R.Adj]
    {n : Fin s → ℕ} (hn1 : ∀ i, 1 ≤ n i) (h : (starForest s n).IsContained R) :
    (∑ i : Fin s, (n i + 1)) ≤ (Finset.univ.filter (fun v : Fin N => 1 ≤ R.degree v)).card := by
  obtain ⟨c⟩ := h
  have hsub : (Finset.univ : Finset (Σ i : Fin s, Fin (n i + 1))).image c ⊆
      Finset.univ.filter (fun v : Fin N => 1 ≤ R.degree v) := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨⟨i, k⟩, _, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [← R.card_neighborFinset_eq_degree]
    by_cases hk0 : k.val = 0
    · have hk : k = 0 := Fin.ext hk0; subst hk
      exact Finset.card_pos.mpr ⟨c ⟨i, (⟨0, hn1 i⟩ : Fin (n i)).succ⟩,
        (mem_neighborFinset _ _ _).mpr (c.toHom.map_rel (starForest_adj_center_leaf i ⟨0, hn1 i⟩))⟩
    · have hadj := c.toHom.map_rel (starForest_adj_center_leaf i ⟨k.val - 1, by have := k.isLt; omega⟩)
      have hsucc : (⟨k.val - 1, by have := k.isLt; omega⟩ : Fin (n i)).succ = k := Fin.ext (by dsimp; omega)
      rw [hsucc] at hadj
      exact Finset.card_pos.mpr ⟨c ⟨i, 0⟩, (mem_neighborFinset _ _ _).mpr hadj.symm⟩
  have hcard := Finset.card_le_card hsub
  have hinj : Function.Injective (fun x : Σ i : Fin s, Fin (n i + 1) => c x) := fun x y hxy => c.injective hxy
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_sigma] at hcard
  simpa using hcard

lemma starForest_edgeSet_ncard_le {N s : ℕ} {R : SimpleGraph (Fin N)}
    {n : Fin s → ℕ} (h : (starForest s n).IsContained R) :
    (∑ i : Fin s, n i) ≤ R.edgeSet.ncard := by
  obtain ⟨c⟩ := h
  let E : Finset (Sym2 (Fin N)) :=
    (Finset.univ : Finset (Fin s)).biUnion (fun i =>
      (Finset.univ : Finset (Fin (n i))).image (fun l => s(c ⟨i, 0⟩, c ⟨i, l.succ⟩)))
  have hE_card : E.card = ∑ i : Fin s, n i := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.card_image_of_injective]
      · simp
      · intro l₁ l₂ hEq
        rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h2)).2)
        · exfalso; have := congrArg (fun x : Σ i : Fin s, Fin (n i + 1) => x.2.val) (c.injective h1); simp at this
    · intro i₁ _ i₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro e h1 h2
      rcases Finset.mem_image.mp h1 with ⟨l₁, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨l₂, _, hEq⟩
      rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨ha, _⟩ | ⟨ha, _⟩ <;> exact hne (congrArg Sigma.fst (c.injective ha)).symm
  have hsub : E ⊆ R.edgeFinset := by
    intro e he
    rcases Finset.mem_biUnion.mp he with ⟨i, _, hi⟩
    rcases Finset.mem_image.mp hi with ⟨l, _, rfl⟩
    exact mem_edgeFinset.mpr (c.toHom.map_rel (starForest_adj_center_leaf i l))
  have h1 := Finset.card_le_card hsub
  rw [← Set.ncard_coe_finset R.edgeFinset, R.coe_edgeFinset] at h1
  omega

/-- Subgraph of `G` supported on a set of components `S : Finset G.ConnectedComponent`. -/
def compSubgraph {N : ℕ} (G : SimpleGraph (Fin N)) (S : Finset G.ConnectedComponent) :
    SimpleGraph (Fin N) where
  Adj u v := G.Adj u v ∧ G.connectedComponentMk u ∈ S
  symm := ⟨fun _ _ ⟨h, hu⟩ => ⟨h.symm, by rwa [ConnectedComponent.eq.mpr h.reachable.symm]⟩⟩
  loopless := ⟨fun u ⟨h, _⟩ => G.loopless.irrefl u h⟩

lemma compSubgraph_le {N : ℕ} (G : SimpleGraph (Fin N)) (S : Finset G.ConnectedComponent) :
    compSubgraph G S ≤ G := fun _ _ h => h.1

lemma compSubgraph_sdiff {N : ℕ} (G : SimpleGraph (Fin N)) (S : Finset G.ConnectedComponent) :
    G \ compSubgraph G S = compSubgraph G (Finset.univ \ S) := by
  ext u v; simp only [sdiff_adj, compSubgraph, Finset.mem_sdiff, Finset.mem_univ, true_and]
  tauto

lemma compSubgraph_noniso_le {N : ℕ} (G : SimpleGraph (Fin N)) (S : Finset G.ConnectedComponent) :
    (Finset.univ.filter (fun v : Fin N => 1 ≤ (compSubgraph G S).degree v)).card ≤
      ∑ C ∈ S, C.supp.ncard := by
  have hsub : Finset.univ.filter (fun v : Fin N => 1 ≤ (compSubgraph G S).degree v) ⊆
      S.biUnion (fun C => C.supp.toFinset) := by
    intro v hv
    have hpos : 1 ≤ (compSubgraph G S).degree v := (Finset.mem_filter.mp hv).2
    rw [← (compSubgraph G S).card_neighborFinset_eq_degree] at hpos
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    have hadj := (mem_neighborFinset _ _ _).mp hw
    exact Finset.mem_biUnion.mpr ⟨G.connectedComponentMk v, hadj.2, Set.mem_toFinset.mpr (by rw [ConnectedComponent.mem_supp_iff])⟩
  have hdisj : (S : Set G.ConnectedComponent).PairwiseDisjoint (fun C => C.supp.toFinset) := by
    intro C₁ _ C₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro v h1 h2; rw [Set.mem_toFinset, ConnectedComponent.mem_supp_iff] at h1 h2
    exact hne (h1.symm.trans h2)
  calc (Finset.univ.filter (fun v : Fin N => 1 ≤ (compSubgraph G S).degree v)).card
      ≤ (S.biUnion (fun C => C.supp.toFinset)).card := Finset.card_le_card hsub
    _ = ∑ C ∈ S, C.supp.toFinset.card := Finset.card_biUnion hdisj
    _ = ∑ C ∈ S, C.supp.ncard := Finset.sum_congr rfl (fun C _ => (Set.ncard_eq_toFinset_card' _).symm)

lemma compSubgraph_edgeSet_ncard {N : ℕ} (G : SimpleGraph (Fin N)) (S : Finset G.ConnectedComponent) :
    (compSubgraph G S).edgeSet.ncard = ∑ C ∈ S, (compEdgeFinset G C).card := by
  rw [← (compSubgraph G S).coe_edgeFinset, Set.ncard_coe_finset,
    ← Finset.card_biUnion (compEdgeFinset_pairwiseDisjoint G S)]
  congr 1; ext e; induction e using Sym2.ind with
  | _ u v =>
    rw [mem_edgeFinset, mem_edgeSet, Finset.mem_biUnion]
    constructor
    · rintro ⟨hGuv, huS⟩
      refine ⟨G.connectedComponentMk u, huS, Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr hGuv, u, ?_, Sym2.mem_mk_left _ _⟩⟩
      rw [ConnectedComponent.mem_supp_iff]
    · rintro ⟨C, hCS, hmem⟩
      have hGuv : G.Adj u v := mem_edgeFinset.mp (Finset.mem_filter.mp hmem).1
      obtain ⟨w, hwC, hwmem⟩ := (Finset.mem_filter.mp hmem).2
      refine ⟨hGuv, ?_⟩
      rw [Sym2.mem_iff] at hwmem
      rw [ConnectedComponent.mem_supp_iff] at hwC
      rcases hwmem with rfl | rfl
      · rwa [hwC]
      · have : G.connectedComponentMk u = C := (ConnectedComponent.eq.mpr hGuv.reachable).trans hwC
        rwa [this]

lemma compSubgraph_edge_partition {N : ℕ} (G : SimpleGraph (Fin N)) (S : Finset G.ConnectedComponent) :
    (compSubgraph G S).edgeSet.ncard + (compSubgraph G (Finset.univ \ S)).edgeSet.ncard = G.edgeSet.ncard := by
  have hdisj : Disjoint (compSubgraph G S).edgeSet (compSubgraph G (Finset.univ \ S)).edgeSet := by
    rw [← compSubgraph_sdiff, Set.disjoint_left]; intro e h1 h2
    induction e using Sym2.ind with | _ u v => rw [mem_edgeSet] at h1; rw [mem_edgeSet, sdiff_adj] at h2; exact h2.2 h1
  have hunion : (compSubgraph G S).edgeSet ∪ (compSubgraph G (Finset.univ \ S)).edgeSet = G.edgeSet := by
    rw [← compSubgraph_sdiff]; ext e; induction e using Sym2.ind with
    | _ u v =>
      simp only [Set.mem_union, mem_edgeSet, sdiff_adj]
      exact ⟨fun h => h.elim (fun h' => compSubgraph_le G S h') And.left,
        fun hG => by by_cases h' : (compSubgraph G S).Adj u v; exact Or.inl h'; exact Or.inr ⟨hG, h'⟩⟩
  rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hunion]

end Erdos561
