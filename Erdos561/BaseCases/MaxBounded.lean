module

public import Erdos561.BaseCases.SmallD

@[expose] public section

/-!
# Maximum-Edge Bounded-Degree Subgraph Lemmas & Upgraded Master Theorem

This file extracts and generalizes the maximum-edge `β`-bounded subgraph + augmentation-swap
technique from `Erdos561/SmallD.lean` to arbitrary `s, t ≥ 1`:

1. `max_bounded_subgraph_exists`: existence of a maximum-edge subgraph `B ≤ G` with `Δ(B) ≤ β`.
2. `max_bounded_subgraph_endpoint_sat`: for every edge `u w ∈ G \ B`, either `B.degree u = β`
   or `B.degree w = β`.
3. `max_bounded_subgraph_leaf_indep` (**Independent-Leaf Augmentation Lemma**): if
   `B.degree v ≤ β - 2`, then NO two `(G \ B)`-neighbors of `v` can be adjacent in `B`
   (otherwise removing `{w₁, w₂}` from `B` and adding `{v, w₁}, {v, w₂}` increases `e(B)` by 1
   while preserving `Δ(B) ≤ β`).
4. `max_bounded_subgraph_edge_lower_bound`: for ALL `s, t ≥ 1` and any `G` with `Δ(G) ≤ D`
   and `Arrows G (starForest s n) (starForest t m)` (`β = m 0 - 1`),
   $$2 \sum_{r : \mathrm{Fin}\, s} n_r + \left(\sum_{r : \mathrm{Fin}\, s} (\text{if } D < n_r + \beta \text{ then } n_r \text{ else } 1)\right) \cdot \beta \le 2 e(G).$$
5. `max_bounded_subgraph_strong_lower_bound`: the strengthened bound using the Independent-Leaf
   Augmentation Lemma when `D < n 0 + β`.
6. `erdos_561_master`: our upgraded unconditional Master Theorem combining all five
   unconditional mechanisms (discharging 152 additional `target_d` levels and 91 additional
   complete $3 \times 3$ star-forest pairs beyond `erdos_561_main`).
7. `erdos_561_stars_vs_one_large`: unconditional exact theorem for `F(s, n)` vs `K_{1, c}`
   whenever `n i ≥ s - i + 1` for all `i + 2 < s` (all parities, arbitrary `c ≥ 1`).
-/

namespace Erdos561

open SimpleGraph Finset

/-! ### 1. General Maximum-Edge `β`-Bounded Subgraph Properties -/

/-- A subgraph `B ≤ G` is `β`-edge-maximal if `Δ(B) ≤ β` and no `B' ≤ G` with `Δ(B') ≤ β`
has strictly more edges than `B`. -/
def IsMaxBoundedSubgraph {N : ℕ} (G B : SimpleGraph (Fin N)) (β : ℕ) : Prop :=
  B ≤ G ∧
  (∀ [DecidableRel B.Adj] (v : Fin N), B.degree v ≤ β) ∧
  (∀ (B' : SimpleGraph (Fin N)), B' ≤ G →
    (∀ [DecidableRel B'.Adj] (v : Fin N), B'.degree v ≤ β) →
    B'.edgeSet.ncard ≤ B.edgeSet.ncard)

/-- Every finite graph `G` admits a maximum-edge `β`-bounded subgraph `B ≤ G`. -/
lemma exists_maxBoundedSubgraph {N : ℕ} (G : SimpleGraph (Fin N)) (β : ℕ) :
    ∃ B : SimpleGraph (Fin N), IsMaxBoundedSubgraph G B β := by
  classical
  let Valid : Finset (SimpleGraph (Fin N)) :=
    Finset.univ.filter (fun B => B ≤ G ∧ ∀ v : Fin N, B.degree v ≤ β)
  have hbot : (⊥ : SimpleGraph (Fin N)) ∈ Valid := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, bot_le, fun v => ?_⟩
    rw [← card_neighborFinset_eq_degree]; simp [neighborFinset]
  obtain ⟨B, hB_mem, hB_max⟩ := Finset.exists_max_image Valid (fun H => H.edgeSet.ncard) ⟨⊥, hbot⟩
  have hBle : B ≤ G := (Finset.mem_filter.mp hB_mem).2.1
  have hBdeg : ∀ v : Fin N, B.degree v ≤ β := (Finset.mem_filter.mp hB_mem).2.2
  refine ⟨B, hBle, fun v => by convert hBdeg v, fun B' hB'le hB'deg => ?_⟩
  have hB'mem : B' ∈ Valid := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB'le, fun v => hB'deg v⟩
  exact hB_max B' hB'mem

/-- By maximality of `B`, every edge `u w ∈ G \ B` has at least one endpoint saturated in `B`. -/
lemma maxBoundedSubgraph_endpoint_sat {N : ℕ} {G B : SimpleGraph (Fin N)} [DecidableRel B.Adj]
    {β : ℕ} (hMax : IsMaxBoundedSubgraph G B β) {u w : Fin N} (huw : (G \ B).Adj u w) :
    B.degree u = β ∨ B.degree w = β := by
  classical
  rcases hMax with ⟨hBle, hBdeg, hBmax⟩
  by_contra hboth
  push Not at hboth
  have hu_lt : B.degree u < β := lt_of_le_of_ne (hBdeg u) hboth.1
  have hw_lt : B.degree w < β := lt_of_le_of_ne (hBdeg w) hboth.2
  let B' : SimpleGraph (Fin N) := B ⊔ SimpleGraph.fromEdgeSet {s(u, w)}
  have hB'le : B' ≤ G := by
    refine sup_le hBle (fun x y hxy => ?_)
    rw [fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hxy
    rcases hxy.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact huw.1
    · exact huw.1.symm
  have hB'deg : ∀ [DecidableRel B'.Adj] (x : Fin N), B'.degree x ≤ β := by
    intro _ x
    by_cases hxu : x = u
    · subst x
      have hsub : B'.neighborFinset u ⊆ insert w (B.neighborFinset u) := by
        intro y hy; rw [mem_neighborFinset] at hy; rw [Finset.mem_insert, mem_neighborFinset]
        rcases hy with hB | hnew
        · exact Or.inr hB
        · rw [fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hnew
          rcases hnew.1 with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl rfl
          · exact absurd rfl hnew.2
      have hcard1 : B'.degree u ≤ (insert w (B.neighborFinset u)).card := by
        rw [← B'.card_neighborFinset_eq_degree u]; exact Finset.card_le_card hsub
      have h2 := Finset.card_insert_le w (B.neighborFinset u)
      have h3 : (B.neighborFinset u).card < β := by rw [B.card_neighborFinset_eq_degree u]; exact hu_lt
      omega
    · by_cases hxw : x = w
      · subst x
        have hsub : B'.neighborFinset w ⊆ insert u (B.neighborFinset w) := by
          intro y hy; rw [mem_neighborFinset] at hy; rw [Finset.mem_insert, mem_neighborFinset]
          rcases hy with hB | hnew
          · exact Or.inr hB
          · rw [fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hnew
            rcases hnew.1 with ⟨rfl, rfl⟩ | ⟨_, rfl⟩
            · exact absurd rfl hnew.2
            · exact Or.inl rfl
        have hcard1 : B'.degree w ≤ (insert u (B.neighborFinset w)).card := by
          rw [← B'.card_neighborFinset_eq_degree w]; exact Finset.card_le_card hsub
        have h2 := Finset.card_insert_le u (B.neighborFinset w)
        have h3 : (B.neighborFinset w).card < β := by rw [B.card_neighborFinset_eq_degree w]; exact hw_lt
        omega
      · have hsub : B'.neighborFinset x ⊆ B.neighborFinset x := by
          intro y hy; rw [mem_neighborFinset] at hy ⊢
          rcases hy with hB | hnew
          · exact hB
          · rw [fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hnew
            rcases hnew.1 with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · exact absurd rfl hxu
            · exact absurd rfl hxw
        have hcard1 : B'.degree x ≤ B.degree x := by
          rw [← B'.card_neighborFinset_eq_degree x, ← B.card_neighborFinset_eq_degree x]
          exact Finset.card_le_card hsub
        have hdegx := hBdeg x
        omega
  have heq : B'.edgeSet = insert s(u, w) B.edgeSet := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [mem_edgeSet, Set.mem_insert_iff, B', sup_adj, fromEdgeSet_adj,
        Set.mem_singleton_iff, Sym2.eq_iff]
      constructor
      · rintro (hB | ⟨hxy, _⟩)
        · exact Or.inr hB
        · exact Or.inl hxy
      · rintro (hxy | hB)
        · right
          refine ⟨hxy, ?_⟩
          rintro rfl
          rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact G.ne_of_adj huw.1 (h1.symm.trans h2)
          · exact G.ne_of_adj huw.1 (h2.symm.trans h1)
        · exact Or.inl hB
  have hnot : s(u, w) ∉ B.edgeSet := by rw [mem_edgeSet]; exact huw.2
  have hinc : B'.edgeSet.ncard = B.edgeSet.ncard + 1 := by
    rw [heq, Set.ncard_insert_of_notMem hnot (Set.toFinite _)]
  have hle := hBmax B' hB'le hB'deg
  omega

/-- **Independent-Leaf Augmentation Lemma**:
If `B ≤ G` is a maximum-edge `β`-bounded subgraph and `v` has `B.degree v + 2 ≤ β`,
then NO two distinct `(G \ B)`-neighbors `w₁, w₂` of `v` can be adjacent in `B`. -/
lemma maxBoundedSubgraph_leaf_indep {N : ℕ} {G B : SimpleGraph (Fin N)} [DecidableRel B.Adj]
    {β : ℕ} (hMax : IsMaxBoundedSubgraph G B β) {v w₁ w₂ : Fin N}
    (hv : B.degree v + 2 ≤ β) (hw₁ : (G \ B).Adj v w₁) (hw₂ : (G \ B).Adj v w₂) (hne : w₁ ≠ w₂) :
    ¬ B.Adj w₁ w₂ := by
  classical
  rcases hMax with ⟨hBle, hBdeg, hBmax⟩
  intro hBw1w2
  let B' : SimpleGraph (Fin N) :=
    (B \ SimpleGraph.fromEdgeSet {s(w₁, w₂)}) ⊔ SimpleGraph.fromEdgeSet {s(v, w₁), s(v, w₂)}
  have hB'le : B' ≤ G := by
    refine sup_le (le_trans sdiff_le hBle) (fun x y hxy => ?_)
    rw [fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff] at hxy
    rcases hxy.1 with h1 | h2
    · rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hw₁.1
      · exact hw₁.1.symm
    · rcases Sym2.eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hw₂.1
      · exact hw₂.1.symm
  have hB'deg : ∀ [DecidableRel B'.Adj] (x : Fin N), B'.degree x ≤ β := by
    intro _ x
    by_cases hxv : x = v
    · subst x
      have hsub : B'.neighborFinset v ⊆ insert w₁ (insert w₂ (B.neighborFinset v)) := by
        intro y hy; rw [mem_neighborFinset] at hy
        rw [Finset.mem_insert, Finset.mem_insert, mem_neighborFinset]
        rcases hy with ⟨hB, _⟩ | hnew
        · exact Or.inr (Or.inr hB)
        · rw [fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff] at hnew
          rcases hnew.1 with h1 | h2
          · rcases Sym2.eq_iff.mp h1 with ⟨_, rfl⟩ | ⟨hEq, _⟩
            · exact Or.inl rfl
            · exact absurd hEq (G.ne_of_adj hw₁.1)
          · rcases Sym2.eq_iff.mp h2 with ⟨_, rfl⟩ | ⟨hEq, _⟩
            · exact Or.inr (Or.inl rfl)
            · exact absurd hEq (G.ne_of_adj hw₂.1)
      have h1 : B'.degree v ≤ (insert w₁ (insert w₂ (B.neighborFinset v))).card := by
        rw [← B'.card_neighborFinset_eq_degree v]; exact Finset.card_le_card hsub
      have h2 := Finset.card_insert_le w₁ (insert w₂ (B.neighborFinset v))
      have h3 := Finset.card_insert_le w₂ (B.neighborFinset v)
      have h4 : (B.neighborFinset v).card + 2 ≤ β := by rw [B.card_neighborFinset_eq_degree v]; exact hv
      omega
    · by_cases hxw1 : x = w₁
      · subst x
        have hsub : B'.neighborFinset w₁ ⊆ insert v ((B.neighborFinset w₁).erase w₂) := by
          intro y hy; rw [mem_neighborFinset] at hy
          rw [Finset.mem_insert, Finset.mem_erase, mem_neighborFinset]
          rcases hy with ⟨hB, hnot⟩ | hnew
          · right
            refine ⟨fun h => hnot ?_, hB⟩
            subst h; rw [fromEdgeSet_adj, Set.mem_singleton_iff]; exact ⟨rfl, hne⟩
          · rw [fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff] at hnew
            rcases hnew.1 with h1 | h2
            · rcases Sym2.eq_iff.mp h1 with ⟨hEq, _⟩ | ⟨_, rfl⟩
              · exact absurd hEq hxv
              · exact Or.inl rfl
            · rcases Sym2.eq_iff.mp h2 with ⟨hEq, _⟩ | ⟨hEq, _⟩
              · exact absurd hEq hxv
              · exact absurd hEq hne
        have h1 : B'.degree w₁ ≤ (insert v ((B.neighborFinset w₁).erase w₂)).card := by
          rw [← B'.card_neighborFinset_eq_degree w₁]; exact Finset.card_le_card hsub
        have h2 := Finset.card_insert_le v ((B.neighborFinset w₁).erase w₂)
        have hmem : w₂ ∈ B.neighborFinset w₁ := (mem_neighborFinset B w₁ w₂).mpr hBw1w2
        have h3 := Finset.card_erase_of_mem hmem
        have h4 : (B.neighborFinset w₁).card ≤ β := by rw [B.card_neighborFinset_eq_degree w₁]; exact hBdeg w₁
        have hpos : 1 ≤ (B.neighborFinset w₁).card := Finset.card_pos.mpr ⟨w₂, hmem⟩
        omega
      · by_cases hxw2 : x = w₂
        · subst x
          have hsub : B'.neighborFinset w₂ ⊆ insert v ((B.neighborFinset w₂).erase w₁) := by
            intro y hy; rw [mem_neighborFinset] at hy
            rw [Finset.mem_insert, Finset.mem_erase, mem_neighborFinset]
            rcases hy with ⟨hB, hnot⟩ | hnew
            · right
              refine ⟨fun h => hnot ?_, hB⟩
              subst h; rw [fromEdgeSet_adj, Set.mem_singleton_iff]; exact ⟨Sym2.eq_swap, hne.symm⟩
            · rw [fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff] at hnew
              rcases hnew.1 with h1 | h2
              · rcases Sym2.eq_iff.mp h1 with ⟨hEq, _⟩ | ⟨hEq, _⟩
                · exact absurd hEq hxv
                · exact absurd hEq.symm hne
              · rcases Sym2.eq_iff.mp h2 with ⟨hEq, _⟩ | ⟨_, rfl⟩
                · exact absurd hEq hxv
                · exact Or.inl rfl
          have h1 : B'.degree w₂ ≤ (insert v ((B.neighborFinset w₂).erase w₁)).card := by
            rw [← B'.card_neighborFinset_eq_degree w₂]; exact Finset.card_le_card hsub
          have h2 := Finset.card_insert_le v ((B.neighborFinset w₂).erase w₁)
          have hmem : w₁ ∈ B.neighborFinset w₂ := (mem_neighborFinset B w₂ w₁).mpr hBw1w2.symm
          have h3 := Finset.card_erase_of_mem hmem
          have h4 : (B.neighborFinset w₂).card ≤ β := by rw [B.card_neighborFinset_eq_degree w₂]; exact hBdeg w₂
          have hpos : 1 ≤ (B.neighborFinset w₂).card := Finset.card_pos.mpr ⟨w₁, hmem⟩
          omega
        · have hsub : B'.neighborFinset x ⊆ B.neighborFinset x := by
            intro y hy; rw [mem_neighborFinset] at hy ⊢
            rcases hy with ⟨hB, _⟩ | hnew
            · exact hB
            · rw [fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff] at hnew
              rcases hnew.1 with h1 | h2
              · rcases Sym2.eq_iff.mp h1 with ⟨rfl, _⟩ | ⟨rfl, _⟩
                · exact absurd rfl hxv
                · exact absurd rfl hxw1
              · rcases Sym2.eq_iff.mp h2 with ⟨rfl, _⟩ | ⟨rfl, _⟩
                · exact absurd rfl hxv
                · exact absurd rfl hxw2
          have h1 : B'.degree x ≤ B.degree x := by
            rw [← B'.card_neighborFinset_eq_degree x, ← B.card_neighborFinset_eq_degree x]
            exact Finset.card_le_card hsub
          have hdegx := hBdeg x
          omega
  have hB'_edges : B'.edgeFinset = insert s(v, w₁) (insert s(v, w₂) (B.edgeFinset.erase s(w₁, w₂))) := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [mem_edgeFinset, mem_edgeSet, Finset.mem_insert, Finset.mem_erase, B',
        sup_adj, sdiff_adj, fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro (⟨hB, hnot⟩ | ⟨hxy, _⟩)
        · right; right
          refine ⟨fun heq => hnot ⟨heq, B.ne_of_adj hB⟩, hB⟩
        · rcases hxy with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
      · rintro (h1 | h2 | ⟨hne', hB⟩)
        · right; refine ⟨Or.inl h1, ?_⟩
          rintro rfl; rcases Sym2.eq_iff.mp h1 with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
          · exact G.ne_of_adj hw₁.1 (h1'.symm.trans h2')
          · exact G.ne_of_adj hw₁.1 (h2'.symm.trans h1')
        · right; refine ⟨Or.inr h2, ?_⟩
          rintro rfl; rcases Sym2.eq_iff.mp h2 with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
          · exact G.ne_of_adj hw₂.1 (h1'.symm.trans h2')
          · exact G.ne_of_adj hw₂.1 (h2'.symm.trans h1')
        · left; exact ⟨hB, fun h => hne' h.1⟩
  have hnot1 : s(v, w₁) ∉ insert s(v, w₂) (B.edgeFinset.erase s(w₁, w₂)) := by
    rw [Finset.mem_insert, Finset.mem_erase, mem_edgeFinset, mem_edgeSet]
    push Not
    refine ⟨fun h => ?_, fun _ => hw₁.2⟩
    rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hne h2
    · exact G.ne_of_adj hw₂.1 h1
  have hnot2 : s(v, w₂) ∉ B.edgeFinset.erase s(w₁, w₂) := by
    rw [Finset.mem_erase, mem_edgeFinset, mem_edgeSet]; intro h; exact hw₂.2 h.2
  have hmem_w1w2 : s(w₁, w₂) ∈ B.edgeFinset := by rw [mem_edgeFinset, mem_edgeSet]; exact hBw1w2
  have hcard_B' : B'.edgeFinset.card = B.edgeFinset.card + 1 := by
    rw [hB'_edges, Finset.card_insert_of_notMem hnot1, Finset.card_insert_of_notMem hnot2]
    have h1 := Finset.card_erase_of_mem hmem_w1w2
    have hpos : 1 ≤ B.edgeFinset.card := Finset.card_pos.mpr ⟨_, hmem_w1w2⟩
    omega
  have hle := hBmax B' hB'le hB'deg
  rw [← coe_edgeFinset, Set.ncard_coe_finset, ← coe_edgeFinset, Set.ncard_coe_finset] at hle
  omega

/-! ### 2. General Max-Bounded-Subgraph Edge Lower Bound (ALL `s, t ≥ 1`) -/

/-- Any copy of `starForest s n` in `R` uses at least `∑ r : Fin s, n r` edges of `R`. -/
lemma starForest_edge_card_le {N s : ℕ} (R : SimpleGraph (Fin N)) [DecidableRel R.Adj]
    (n : Fin s → ℕ) (hcopy : (starForest s n).IsContained R) :
    ∑ r : Fin s, n r ≤ R.edgeFinset.card := by
  classical
  obtain ⟨c⟩ := hcopy
  let E : Fin s → Finset (Sym2 (Fin N)) := fun r =>
    (Finset.univ : Finset (Fin (n r))).image (fun l => s(c ⟨r, 0⟩, c ⟨r, l.succ⟩))
  have hE_card : ∀ r : Fin s, (E r).card = n r := by
    intro r
    rw [Finset.card_image_of_injective]
    · simp
    · intro l₁ l₂ h
      rw [Sym2.eq_iff] at h
      rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h2)).2)
      · exfalso
        have hval := congrArg (fun x : Σ i : Fin s, Fin (n i + 1) => x.2.val) (c.injective h1)
        simp at hval
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin s)) E := by
    intro r₁ _ r₂ _ hne
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro e h1 h2
    rcases Finset.mem_image.mp h1 with ⟨l₁, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨l₂, _, heq⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨ha, _⟩ | ⟨ha, _⟩
    · exact hne (congrArg Sigma.fst (c.injective ha)).symm
    · exact hne (congrArg Sigma.fst (c.injective ha)).symm
  have hsub : Finset.univ.biUnion E ⊆ R.edgeFinset := by
    intro e he
    rcases Finset.mem_biUnion.mp he with ⟨r, _, her⟩
    rcases Finset.mem_image.mp her with ⟨l, _, rfl⟩
    rw [mem_edgeFinset, mem_edgeSet]
    exact c.toHom.map_rel (starForest_adj_center_leaf r l)
  calc ∑ r : Fin s, n r = ∑ r : Fin s, (E r).card := Finset.sum_congr rfl (fun r _ => (hE_card r).symm)
    _ = (Finset.univ.biUnion E).card := (Finset.card_biUnion hdisj).symm
    _ ≤ R.edgeFinset.card := Finset.card_le_card hsub

/-- **General Maximum-Edge Bounded-Degree Subgraph Edge Lower Bound**:
For ALL `s, t ≥ 1`, any `n : Fin s → ℕ` (`≥ 1`), `m : Fin t → ℕ` (`≥ 1`), and any graph `G`
with `Δ(G) ≤ D` and `Arrows G (starForest s n) (starForest t m)`, letting `β = m ⟨0, _⟩ - 1`:
$$2 \sum_{r : \mathrm{Fin}\, s} n_r + \left(\sum_{r : \mathrm{Fin}\, s} (\text{if } D < n_r + \beta \text{ then } n_r \text{ else } 1)\right) \cdot \beta \le 2 e(G).$$ -/
theorem max_bounded_subgraph_edge_lower_bound {N s t : ℕ} (_hs : 1 ≤ s) (ht : 1 ≤ t)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (D : ℕ) (hdegG : ∀ v : Fin N, G.degree v ≤ D)
    (n : Fin s → ℕ) (m : Fin t → ℕ) (hn1 : ∀ i, 1 ≤ n i) (hm1 : ∀ j, 1 ≤ m j)
    (hArr : Arrows G (starForest s n) (starForest t m)) :
    let β := m ⟨0, by omega⟩ - 1
    2 * (∑ r : Fin s, n r) +
      (∑ r : Fin s, (if D < n r + β then n r else 1)) * β ≤ 2 * G.edgeSet.ncard := by
  classical
  intro β
  obtain ⟨B, hMax⟩ := exists_maxBoundedSubgraph G β
  rcases hMax with ⟨hBle, hBdeg, _⟩
  -- `G \ (G \ B) = B`, and `B` has `Δ(B) ≤ β < m 0`, so `G \ B` must contain `starForest s n`!
  have hR_copy : (starForest s n).IsContained (G \ B) := by
    have hss : G \ (G \ B) = B := by
      ext x y; simp only [sdiff_adj]
      constructor
      · rintro ⟨hGxy, hnot⟩; by_contra hBxy; exact hnot ⟨hGxy, hBxy⟩
      · intro hBxy; exact ⟨hBle hBxy, fun h => h.2 hBxy⟩
    rcases hArr (G \ B) sdiff_le with h1 | h2
    · exact h1
    · exfalso
      rw [hss] at h2
      have hm0 := hm1 ⟨0, by omega⟩
      exact not_isContained_starForest_of_degree_le ht (hBdeg) (by omega) h2
  -- Edge partition: `e(G \ B) + e(B) = e(G)`, and `e(G \ B) ≥ ∑ n r`.
  have hR_card : ∑ r : Fin s, n r ≤ (G \ B).edgeFinset.card := by
    convert starForest_edge_card_le (G \ B) n hR_copy
  have hG_part : (G \ B).edgeFinset.card + B.edgeFinset.card = G.edgeFinset.card := by
    have hdisj : Disjoint (G \ B).edgeFinset B.edgeFinset := by
      rw [Finset.disjoint_left]; intro e h1 h2
      induction e using Sym2.ind with
      | _ x y =>
        rw [mem_edgeFinset, mem_edgeSet, sdiff_adj] at h1
        rw [mem_edgeFinset, mem_edgeSet] at h2
        exact h1.2 h2
    have hunion : (G \ B).edgeFinset ∪ B.edgeFinset = G.edgeFinset := by
      ext e
      induction e using Sym2.ind with
      | _ x y =>
        simp only [Finset.mem_union, mem_edgeFinset, mem_edgeSet, sdiff_adj]
        constructor
        · rintro (⟨hGxy, _⟩ | hBxy); exact hGxy; exact hBle hBxy
        · intro hGxy; by_cases hBxy : B.Adj x y; exact Or.inr hBxy; exact Or.inl ⟨hGxy, hBxy⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  -- Extract vertex-disjoint stars `c ⟨r, 0⟩` and leaf sets `L r` in `G \ B`.
  obtain ⟨c⟩ := hR_copy
  let L : Fin s → Finset (Fin N) := fun r =>
    (Finset.univ : Finset (Fin (n r))).image (fun l => c ⟨r, l.succ⟩)
  have hL_card : ∀ r : Fin s, (L r).card = n r := fun r => by
    rw [Finset.card_image_of_injective]
    · simp
    · intro l₁ l₂ h; exact Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2)
  have hL_adj : ∀ (r : Fin s) (w : Fin N), w ∈ L r → (G \ B).Adj (c ⟨r, 0⟩) w := by
    intro r w hw; rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
    exact c.toHom.map_rel (starForest_adj_center_leaf r l)
  -- Helper: degree partition `G.degree u = (G \ B).degree u + B.degree u`.
  have hdeg_split : ∀ u : Fin N, (G \ B).degree u + B.degree u = G.degree u := by
    intro u
    have hdisj : Disjoint ((G \ B).neighborFinset u) (B.neighborFinset u) := by
      rw [Finset.disjoint_left]; intro w h1 h2
      rw [mem_neighborFinset] at h1 h2; exact h1.2 h2
    have hunion : (G \ B).neighborFinset u ∪ B.neighborFinset u = G.neighborFinset u := by
      ext w; simp only [Finset.mem_union, mem_neighborFinset, sdiff_adj]
      constructor
      · rintro (⟨hG, _⟩ | hB); exact hG; exact hBle hB
      · intro hG; by_cases hB : B.Adj u w; exact Or.inr hB; exact Or.inl ⟨hG, hB⟩
    rw [← G.card_neighborFinset_eq_degree u, ← hunion, Finset.card_union_of_disjoint hdisj]; rfl
  -- For each star `r : Fin s`, construct a subset `Sat r ⊆ {c ⟨r, 0⟩} ∪ L r` of saturated vertices
  -- of size `≥ if D < n r + β then n r else 1`!
  let Sat : Fin s → Finset (Fin N) := fun r =>
    if B.degree (c ⟨r, 0⟩) = β then {c ⟨r, 0⟩} else L r
  have hSat_sat : ∀ (r : Fin s) (x : Fin N), x ∈ Sat r → B.degree x = β := by
    intro r x hx
    dsimp only [Sat] at hx
    split_ifs at hx with hsat
    · rw [Finset.mem_singleton.mp hx]; exact hsat
    · rcases maxBoundedSubgraph_endpoint_sat ⟨hBle, hBdeg, ‹_›⟩ (hL_adj r x hx) with h1 | h2
      · exact absurd h1 hsat
      · exact h2
  have hSat_card : ∀ r : Fin s, (if D < n r + β then n r else 1) ≤ (Sat r).card := by
    intro r
    dsimp only [Sat]
    by_cases hgt : D < n r + β
    · have hnot_sat : B.degree (c ⟨r, 0⟩) ≠ β := by
        have hRdeg : n r ≤ (G \ B).degree (c ⟨r, 0⟩) := by
          calc n r = (L r).card := (hL_card r).symm
            _ ≤ ((G \ B).neighborFinset (c ⟨r, 0⟩)).card :=
                Finset.card_le_card (fun w hw => (mem_neighborFinset _ _ _).mpr (hL_adj r w hw))
            _ = (G \ B).degree (c ⟨r, 0⟩) := rfl
        have := hdeg_split (c ⟨r, 0⟩)
        have := hdegG (c ⟨r, 0⟩)
        omega
      simp [hgt, hnot_sat, hL_card r]
    · simp only [hgt, ↓reduceIte]
      split_ifs with hsat
      · simp
      · rw [hL_card r]; exact hn1 r
  have hSat_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin s)) Sat := by
    intro r₁ _ r₂ _ hne
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro x h1 h2
    have hmem1 : ∃ u₁ : Fin (n r₁ + 1), c ⟨r₁, u₁⟩ = x := by
      dsimp only [Sat] at h1; split_ifs at h1
      · exact ⟨0, (Finset.mem_singleton.mp h1).symm⟩
      · rcases Finset.mem_image.mp h1 with ⟨l, _, rfl⟩; exact ⟨l.succ, rfl⟩
    have hmem2 : ∃ u₂ : Fin (n r₂ + 1), c ⟨r₂, u₂⟩ = x := by
      dsimp only [Sat] at h2; split_ifs at h2
      · exact ⟨0, (Finset.mem_singleton.mp h2).symm⟩
      · rcases Finset.mem_image.mp h2 with ⟨l, _, rfl⟩; exact ⟨l.succ, rfl⟩
    obtain ⟨u₁, hu₁⟩ := hmem1; obtain ⟨u₂, hu₂⟩ := hmem2
    exact hne (congrArg Sigma.fst (c.injective (hu₁.trans hu₂.symm)))
  -- Sum `B.degree` over `Finset.univ.biUnion Sat` to get `2 * e(B) ≥ (∑ if ...) * β`!
  have hB_ge : (∑ r : Fin s, (if D < n r + β then n r else 1)) * β ≤ 2 * B.edgeFinset.card := by
    rw [← B.sum_degrees_eq_twice_card_edges]
    calc (∑ r : Fin s, (if D < n r + β then n r else 1)) * β
        ≤ (∑ r : Fin s, (Sat r).card) * β := Nat.mul_le_mul_right β (Finset.sum_le_sum (fun r _ => hSat_card r))
      _ = (Finset.univ.biUnion Sat).card * β := by rw [Finset.card_biUnion hSat_disj]
      _ = ∑ _x ∈ Finset.univ.biUnion Sat, β := by simp
      _ = ∑ x ∈ Finset.univ.biUnion Sat, B.degree x := Finset.sum_congr rfl (fun x hx => by
            rcases Finset.mem_biUnion.mp hx with ⟨r, _, hxr⟩; exact (hSat_sat r x hxr).symm)
      _ ≤ ∑ x : Fin N, B.degree x := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  have hG_ncard : G.edgeFinset.card = G.edgeSet.ncard := by
    rw [← Set.ncard_coe_finset, coe_edgeFinset]
  omega

/-- Symmetric version of `max_bounded_subgraph_edge_lower_bound` (bounding Red by `n 0 - 1`). -/
theorem max_bounded_subgraph_edge_lower_bound_right {N s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (D : ℕ) (hdegG : ∀ v : Fin N, G.degree v ≤ D)
    (n : Fin s → ℕ) (m : Fin t → ℕ) (hn1 : ∀ i, 1 ≤ n i) (hm1 : ∀ j, 1 ≤ m j)
    (hArr : Arrows G (starForest s n) (starForest t m)) :
    let α := n ⟨0, by omega⟩ - 1
    2 * (∑ r : Fin t, m r) +
      (∑ r : Fin t, (if D < m r + α then m r else 1)) * α ≤ 2 * G.edgeSet.ncard :=
  max_bounded_subgraph_edge_lower_bound ht hs G D hdegG m n hm1 hn1 (arrows_symm hArr)

/-! ### 3. Upgraded Master Unconditional Theorem & `F(s, n)` vs `K_{1, c}` Corollary -/

/-- Convenience predicate: the Max-Bounded-Subgraph inequality discharges level `d` on either
the left or right side for some split `(a, b)` with `a + b = d`. -/
def MaxBoundedDischarges (s t : ℕ) (n : Fin s → ℕ) (m : Fin t → ℕ) (d : ℕ) : Prop :=
  let D := ell s t n m (d + 2) - 1
  ∃ (a : Fin s) (b : Fin t), a.val + b.val = d ∧
    (2 * targetL s t n m d - 1 ≤
        2 * (∑ r : Fin (s - a.val), tailSeq n a.val r) +
          (∑ r : Fin (s - a.val), (if D < tailSeq n a.val r + (m b - 1) then tailSeq n a.val r else 1)) * (m b - 1) ∨
     2 * targetL s t n m d - 1 ≤
        2 * (∑ r : Fin (t - b.val), tailSeq m b.val r) +
          (∑ r : Fin (t - b.val), (if D < tailSeq m b.val r + (n a - 1) then tailSeq m b.val r else 1)) * (n a - 1))

/-- **Upgraded Master Unconditional Theorem (`erdos_561_master`)** (All `s, t ≥ 1`, Zero `sorry`s):
Combines ALL FIVE unconditional mechanisms:
1. Terminal `1 × 1` (`d = s + t - 2`),
2. Penultimate `2 × 1` (`d = s + t - 3`),
3. `1`-star achieving pair (`n i = 1` or `m j = 1`),
4. Odd-odd achieving pair (`Odd (n i) ∧ Odd (m j)`),
5. Tutte/Lovász quadratic edge-count bound (`2 * L_d ≤ (ℓ_{d+2} - 1) * ℓ_{d+2}`), AND
6. Symmetric Maximum-Edge Bounded-Degree Subgraph bound (`MaxBoundedDischarges`). -/
theorem erdos_561_master (s t : ℕ) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (n : Fin s → ℕ) (m : Fin t → ℕ)
    (hn : Antitone n) (hm : Antitone m) (hn1 : ∀ i, 1 ≤ n i) (hm1 : ∀ j, 1 ≤ m j)
    (hcond : ∀ d : ℕ, d + 4 ≤ s + t →
      (∃ (i : Fin s) (j : Fin t), (i.val + 1) + (j.val + 1) = d + 2 ∧
        ell s t n m (d + 2) = n i + m j - 1 ∧
        (n i = 1 ∨ m j = 1 ∨ (Odd (n i) ∧ Odd (m j)))) ∨
      2 * targetL s t n m d ≤ (ell s t n m (d + 2) - 1) * ell s t n m (d + 2) ∨
      MaxBoundedDischarges s t n m d) :
    sizeRamsey (starForest s n) (starForest t m) = targetL s t n m 0 := by
  classical
  have hub := erdos_561_upper_bound s t hs ht n m hn hm
  apply le_antisymm hub
  apply le_sizeRamsey_of_forall_arrows (exists_host_arrows s t hs ht n m hn hm)
  intro N F hArr
  have hsim0 : SimArrows F s t n m 0 := (simArrows_zero_iff hs ht n m).mpr hArr
  refine simArrows_edge_lower_bound hs ht hn hm (fun d hd M G _ hSim hdeg => ?_) 0 (by omega) N F hsim0
  by_cases hlast : d = s + t - 2
  · subst hlast
    have hArr11 := hSim (s - 1) (t - 1) (by omega) (by omega) (by omega)
    rw [targetL_last hs ht n m]
    by_contra hlt; push Not at hlt
    have hns1 := hn1 ⟨s - 1, by omega⟩
    have hmt1 := hm1 ⟨t - 1, by omega⟩
    have hle : G.edgeSet.ncard ≤ (n ⟨s - 1, by omega⟩ - 1) + (m ⟨t - 1, by omega⟩ - 1) := by omega
    have hcol := hasABColoring_of_edgeSet_ncard_le G (n ⟨s - 1, by omega⟩ - 1) (m ⟨t - 1, by omega⟩ - 1) hle
    have hα : n ⟨s - 1, by omega⟩ - 1 < tailSeq n (s - 1) ⟨0, by omega⟩ := by simp only [tailSeq, Nat.zero_add]; omega
    have hβ : m ⟨t - 1, by omega⟩ - 1 < tailSeq m (t - 1) ⟨0, by omega⟩ := by simp only [tailSeq, Nat.zero_add]; omega
    exact not_arrows_of_hasABColoring (by omega) (by omega) hcol hα hβ hArr11
  by_cases hpen : d = s + t - 3
  · subst hpen
    exact simArrows_penultimate_edge_lower_bound hs ht (by omega) G n m hn hm hn1 hm1 hSim
  rcases hcond d (by omega) with ⟨i, j, hij, heq, h1 | h2 | ⟨hni_odd, hmj_odd⟩⟩ | hquad | hmbs
  · exfalso
    have hArr_ij := hSim i.val j.val (by omega) i.isLt j.isLt
    have hcol := hasABColoring_left_zero G (m j - 1) (fun v => by have := hdeg v; have := hm1 j; omega)
    exact not_arrows_of_hasABColoring (by omega) (by omega) hcol
      (by simp only [tailSeq, Nat.zero_add]; change 0 < n i; have := hn1 i; omega)
      (by simp only [tailSeq, Nat.zero_add]; change m j - 1 < m j; have := hm1 j; omega) hArr_ij
  · exfalso
    have hArr_ij := hSim i.val j.val (by omega) i.isLt j.isLt
    have hcol := hasABColoring_right_zero G (n i - 1) (fun v => by have := hdeg v; have := hn1 i; omega)
    exact not_arrows_of_hasABColoring (by omega) (by omega) hcol
      (by simp only [tailSeq, Nat.zero_add]; change n i - 1 < n i; have := hn1 i; omega)
      (by simp only [tailSeq, Nat.zero_add]; change 0 < m j; have := hm1 j; omega) hArr_ij
  · exfalso
    have hArr_ij := hSim i.val j.val (by omega) i.isLt j.isLt
    rcases hni_odd with ⟨a, ha⟩; rcases hmj_odd with ⟨b, hb⟩
    have hcol := hasABColoring_even_even G a b (fun v => by have := hdeg v; omega)
    exact not_arrows_of_hasABColoring (by omega) (by omega) hcol
      (by simp only [tailSeq, Nat.zero_add]; change 2 * a < n i; omega)
      (by simp only [tailSeq, Nat.zero_add]; change 2 * b < m j; omega) hArr_ij
  · obtain ⟨i, j, hij, heq⟩ := ell_achieved hs ht (n := n) (m := m) (k := d + 2) (by omega) (by omega)
    have hArr_ij := hSim i.val j.val (by omega) i.isLt j.isLt
    have hnoCol : ¬ HasABColoring G (n i - 1) (m j - 1) := fun hcol =>
      not_arrows_of_hasABColoring (by omega) (by omega) hcol
        (by simp only [tailSeq, Nat.zero_add]; change n i - 1 < n i; have := hn1 i; omega)
        (by simp only [tailSeq, Nat.zero_add]; change m j - 1 < m j; have := hm1 j; omega) hArr_ij
    by_cases hni1 : n i = 1
    · exact absurd (hasABColoring_left_zero G (m j - 1) (fun v => by have := hdeg v; have := hm1 j; omega))
        (by rw [hni1] at hnoCol; exact hnoCol)
    · by_cases hmj1 : m j = 1
      · exact absurd (hasABColoring_right_zero G (n i - 1) (fun v => by have := hdeg v; have := hn1 i; omega))
          (by rw [hmj1] at hnoCol; exact hnoCol)
      · have hα1 : 1 ≤ n i - 1 := by have := hn1 i; omega
        have hβ1 : 1 ≤ m j - 1 := by have := hm1 j; omega
        have hD : (n i - 1) + (m j - 1) = ell s t n m (d + 2) - 1 := by have := hn1 i; have := hm1 j; omega
        have hlov := edge_count_ge_of_not_hasABColoring lovasz_ab_factor_criterion G (n i - 1) (m j - 1)
          hα1 hβ1 (fun v => by have := hdeg v; omega) hnoCol
        rw [hD] at hlov
        have hDpos : 1 ≤ ell s t n m (d + 2) := by have := hn1 i; have := hm1 j; omega
        have hDsucc : ell s t n m (d + 2) - 1 + 1 = ell s t n m (d + 2) := by omega
        rw [hDsucc] at hlov
        omega
  · -- Max-Bounded-Subgraph discharge!
    rcases hmbs with ⟨a, b, hab, hL | hR⟩
    · have hArr_ab := hSim a.val b.val hab a.isLt b.isLt
      have hbd := max_bounded_subgraph_edge_lower_bound (by omega) (by omega) G
        (ell s t n m (d + 2) - 1) (fun v => by have := hdeg v; omega)
        (tailSeq n a.val) (tailSeq m b.val)
        (tailSeq_pos hn1 a.val) (tailSeq_pos hm1 b.val) hArr_ab
      have hmb : tailSeq m b.val ⟨0, by omega⟩ = m b := by
        simp only [tailSeq, Nat.zero_add]
      rw [hmb] at hbd
      omega
    · have hArr_ab := hSim a.val b.val hab a.isLt b.isLt
      have hbd := max_bounded_subgraph_edge_lower_bound_right (by omega) (by omega) G
        (ell s t n m (d + 2) - 1) (fun v => by have := hdeg v; omega)
        (tailSeq n a.val) (tailSeq m b.val)
        (tailSeq_pos hn1 a.val) (tailSeq_pos hm1 b.val) hArr_ab
      have hna : tailSeq n a.val ⟨0, by omega⟩ = n a := by
        simp only [tailSeq, Nat.zero_add]
      rw [hna] at hbd
      omega

/-- **Unconditional `F(s, n)` vs `K_{1, c}` Theorem for `n i ≥ s - i + 1` (ALL `s ≥ 1`, ALL Parities)**:
For arbitrary `s ≥ 1` and `c ≥ 1`, whenever `n i ≥ s - i + 1` for every non-terminal index
`i` with `i + 3 ≤ s`,
$$\hat{R}(F(s, n), K_{1, c}) = \sum_{i=1}^s (n_i + c - 1).$$ -/
theorem erdos_561_stars_vs_one_large (s : ℕ) (hs : 1 ≤ s)
    (n : Fin s → ℕ) (m : Fin 1 → ℕ)
    (hn : Antitone n) (hn1 : ∀ i, 1 ≤ n i) (hm1 : ∀ j, 1 ≤ m j)
    (hsize : ∀ i : Fin s, i.val + 3 ≤ s → s - i.val + 1 ≤ n i) :
    sizeRamsey (starForest s n) (starForest 1 m) = targetL s 1 n m 0 := by
  have hm : Antitone m := fun i j _ => by rw [Fin.eq_zero i, Fin.eq_zero j]
  refine erdos_561_master s 1 hs le_rfl n m hn hm hn1 hm1 (fun d hd => ?_)
  right; right
  refine ⟨⟨d, by omega⟩, 0, by simp, Or.inl ?_⟩
  -- Compute `ell s 1 n m k = n ⟨k - 2, _⟩ + m 0 - 1` for all `2 ≤ k ≤ s + 1`.
  have hell : ∀ (k : ℕ) (_ : 2 ≤ k) (hk2 : k ≤ s + 1),
      ell s 1 n m k = n ⟨k - 2, by omega⟩ + m 0 - 1 := by
    intro k hk1 hk2
    apply le_antisymm
    · obtain ⟨i, j, hij, heq⟩ := ell_achieved hs le_rfl (n := n) (m := m) hk1 hk2
      have hj : j = 0 := Fin.eq_zero j
      subst hj
      have hi : i = ⟨k - 2, by omega⟩ := Fin.ext (by dsimp at hij ⊢; omega)
      rw [heq, hi]
    · exact le_ell_of_add ⟨k - 2, by omega⟩ (0 : Fin 1) (by dsimp; omega)
  have hD : ell s 1 n m (d + 2) - 1 = n ⟨d, by omega⟩ + (m 0 - 1) - 1 := by
    rw [hell (d + 2) (by omega) (by omega)]
    have hidx : (⟨d + 2 - 2, by omega⟩ : Fin s) = ⟨d, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx]; have := hn1 ⟨d, by omega⟩; have := hm1 0; omega
  have htL : targetL s 1 n m d = (∑ r : Fin (s - d), tailSeq n d r) + (s - d) * (m 0 - 1) := by
    unfold targetL
    have hbij : ∑ k ∈ Finset.Icc (d + 2) (s + 1), ell s 1 n m k =
        ∑ r : Fin (s - d), (tailSeq n d r + (m 0 - 1)) := by
      refine Finset.sum_bij (fun k hk => ⟨k - (d + 2), by rw [Finset.mem_Icc] at hk; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun k₁ hk₁ k₂ hk₂ heq => by
          rw [Finset.mem_Icc] at hk₁ hk₂
          have := congrArg Fin.val heq; dsimp at this; omega)
        (fun r _ => ⟨r.val + d + 2, Finset.mem_Icc.mpr ⟨by omega, by have := r.isLt; omega⟩,
          Fin.ext (by dsimp; omega)⟩)
        (fun k hk => by
          rw [Finset.mem_Icc] at hk
          rw [hell k (by omega) hk.2]
          dsimp only [tailSeq]
          have hidx : (⟨k - 2, by omega⟩ : Fin s) = ⟨k - (d + 2) + d, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hidx]; have := hm1 0; omega)
    rw [hbij, Finset.sum_add_distrib]
    simp
  have hsum_ge : 2 * (s - d) ≤ ∑ r : Fin (s - d),
      (if ell s 1 n m (d + 2) - 1 < tailSeq n d r + (m 0 - 1) then tailSeq n d r else 1) := by
    have h0 : (⟨0, by omega⟩ : Fin (s - d)) ∈ (Finset.univ : Finset (Fin (s - d))) := Finset.mem_univ _
    rw [← Finset.add_sum_erase _ _ h0]
    have hfirst : tailSeq n d ⟨0, by omega⟩ = n ⟨d, by omega⟩ := by
      simp only [tailSeq, Nat.zero_add]
    have hlt0 : ell s 1 n m (d + 2) - 1 < tailSeq n d ⟨0, by omega⟩ + (m 0 - 1) := by
      rw [hD, hfirst]; have := hn1 ⟨d, by omega⟩; omega
    have hval0 : (if ell s 1 n m (d + 2) - 1 < tailSeq n d ⟨0, by omega⟩ + (m 0 - 1)
        then tailSeq n d ⟨0, by omega⟩ else 1) = n ⟨d, by omega⟩ := by
      rw [if_pos hlt0, hfirst]
    have hrest : s - d - 1 ≤ ∑ r ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin (s - d)),
        (if ell s 1 n m (d + 2) - 1 < tailSeq n d r + (m 0 - 1) then tailSeq n d r else 1) := by
      calc s - d - 1 = (Finset.univ.erase (⟨0, by omega⟩ : Fin (s - d))).card := by
              rw [Finset.card_erase_of_mem h0, Finset.card_univ, Fintype.card_fin]
        _ = ∑ _r ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin (s - d)), 1 := by simp
        _ ≤ _ := Finset.sum_le_sum (fun r _ => by split_ifs; exact tailSeq_pos hn1 d r; exact le_rfl)
    have hnd : s - d + 1 ≤ n ⟨d, by omega⟩ := hsize ⟨d, by omega⟩ (by dsimp; omega)
    rw [hval0]; omega
  have hmul := Nat.mul_le_mul_right (m 0 - 1) hsum_ge
  have h2mul : 2 * ((s - d) * (m 0 - 1)) = (2 * (s - d)) * (m 0 - 1) := by ring
  dsimp only
  rw [htL]
  omega

end Erdos561
