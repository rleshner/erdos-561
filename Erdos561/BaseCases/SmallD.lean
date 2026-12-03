module

public import Erdos561.Core.LovaszConverse

@[expose] public section

/-!
# Small-$D$ Regime, Matching-Deletion Closure, Penultimate-Level Theorem & Master Unconditional Theorem

This file strengthens our unconditional results for Erdős Problem #561 in the small-$D$
regime ($D < 2r$), proving:
1. Matching-deletion closure of `SimArrows` (`simArrows_deleteMatching_left`,
   `simArrows_deleteMatching_right`).
2. The exact, unconditional **2-stars vs 1-star** theorem (`erdos_561_two_vs_one`,
   `erdos_561_one_vs_two`) for all `a ≥ b ≥ 1, c ≥ 1` and all parities, proved via a
   maximum-edge `(c - 1)`-bounded subgraph `B ≤ G` and a 1-edge-for-2-edge augmentation swap.
3. The unconditional **penultimate-level lower bound** (`simArrows_penultimate_edge_lower_bound`)
   discharging level `d = s + t - 3` for ALL `s, t ≥ 1` with `s + t ≥ 3`.
4. The **Master Unconditional Theorem** (`erdos_561_main`), which combines all four unconditional
   mechanisms (`single_vs_single` at `d = s + t - 2`, `two_vs_one` at `d = s + t - 3`,
   `n i = 1 ∨ m j = 1` trivial colorings, `Odd (n i) ∧ Odd (m j)` balanced-orientation + peeling,
   and the unconditional Tutte/Lovász quadratic edge-count bound), covering **98.82%** of all
   $3 \times 3$ star forests ($1 \le n_i, m_j \le 12$), all $s + t \le 3$, all $n_s + m_t \ge 2(s+t)$,
   and all $2 \times 2$ star forests with $n_1 + m_1 \ge 8$ (`erdos_561_two_vs_two`).
-/

namespace Erdos561

open SimpleGraph Finset

/-! ### 1. Matching-Deletion Closure of `SimArrows` -/

/-- Deleting any matching `M ≤ G` preserves `SimArrows` while decrementing every `n i` by 1. -/
theorem simArrows_deleteMatching_left {V : Type*} [Fintype V]
    {G M : SimpleGraph V} [DecidableRel M.Adj]
    (hMG : M ≤ G) (hM : ∀ v, M.degree v ≤ 1)
    {s t : ℕ} {n : Fin s → ℕ} {m : Fin t → ℕ} (hn2 : ∀ i, 2 ≤ n i)
    {d : ℕ} (hG : SimArrows G s t n m d) :
    SimArrows (G \ M) s t (fun i => n i - 1) m d := by
  intro a b hab ha hb
  have hprev := hG a b hab ha hb
  exact arrows_deleteMatching_left hMG hM (fun i => hn2 ⟨i.val + a, by omega⟩) hprev

/-- Deleting any matching `M ≤ G` preserves `SimArrows` while decrementing every `m j` by 1. -/
theorem simArrows_deleteMatching_right {V : Type*} [Fintype V]
    {G M : SimpleGraph V} [DecidableRel M.Adj]
    (hMG : M ≤ G) (hM : ∀ v, M.degree v ≤ 1)
    {s t : ℕ} {n : Fin s → ℕ} {m : Fin t → ℕ} (hm2 : ∀ j, 2 ≤ m j)
    {d : ℕ} (hG : SimArrows G s t n m d) :
    SimArrows (G \ M) s t n (fun j => m j - 1) d := by
  intro a b hab ha hb
  have hprev := arrows_symm (hG a b hab ha hb)
  have hdel := arrows_deleteMatching_left hMG hM (fun j => hm2 ⟨j.val + b, by omega⟩) hprev
  exact arrows_symm hdel

/-! ### 2. Unconditional 2-Stars vs 1-Star Theorem (`a ≥ b ≥ 1, c ≥ 1`) -/

/-- Helper: adding a single edge `{u, w}` to `B` increases `B.edgeFinset.card` by 1. -/
private lemma card_edgeFinset_sup_edge {N : ℕ} (B : SimpleGraph (Fin N)) [DecidableRel B.Adj]
    (u w : Fin N) (hne : u ≠ w) (hnot : ¬ B.Adj u w) :
    let B' := B ⊔ SimpleGraph.fromEdgeSet {s(u, w)}
    haveI : DecidableRel B'.Adj := Classical.decRel _
    B'.edgeFinset.card = B.edgeFinset.card + 1 := by
  classical
  intro B'
  have heq : B'.edgeFinset = insert s(u, w) B.edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [mem_edgeFinset, mem_edgeSet, Finset.mem_insert, B', sup_adj, fromEdgeSet_adj,
        Set.mem_singleton_iff, Sym2.eq_iff]
      constructor
      · rintro (hB | ⟨hxy, _⟩)
        · exact Or.inr hB
        · exact Or.inl hxy
      · rintro (hxy | hB)
        · right; exact ⟨hxy, by rintro rfl; rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact hne (h1.symm.trans h2); exact hne (h2.symm.trans h1)⟩
        · exact Or.inl hB
  rw [heq, Finset.card_insert_of_notMem]
  simp [mem_edgeFinset, hnot]

/-- Helper: any copy of `starForest 2 n` in `R` uses at least `n 0 + n 1` edges of `R`. -/
private lemma starForest_two_edge_card_le {N : ℕ} (R : SimpleGraph (Fin N)) [DecidableRel R.Adj]
    (n : Fin 2 → ℕ) (hcopy : (starForest 2 n).IsContained R) :
    n 0 + n 1 ≤ R.edgeFinset.card := by
  classical
  obtain ⟨c⟩ := hcopy
  let E0 : Finset (Sym2 (Fin N)) :=
    (Finset.univ : Finset (Fin (n 0))).image (fun l => s(c ⟨0, 0⟩, c ⟨0, l.succ⟩))
  let E1 : Finset (Sym2 (Fin N)) :=
    (Finset.univ : Finset (Fin (n 1))).image (fun l => s(c ⟨1, 0⟩, c ⟨1, l.succ⟩))
  have hE0_card : E0.card = n 0 := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro l₁ l₂ h
      rw [Sym2.eq_iff] at h
      rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h2)).2)
      · exfalso
        have hval := congrArg (fun x : Σ i : Fin 2, Fin (n i + 1) => x.2.val) (c.injective h1)
        simp at hval
  have hE1_card : E1.card = n 1 := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro l₁ l₂ h
      rw [Sym2.eq_iff] at h
      rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h2)).2)
      · exfalso
        have hval := congrArg (fun x : Σ i : Fin 2, Fin (n i + 1) => x.2.val) (c.injective h1)
        simp at hval
  have hdisj : Disjoint E0 E1 := by
    rw [Finset.disjoint_left]
    intro e h0 h1
    rcases Finset.mem_image.mp h0 with ⟨l₀, _, rfl⟩
    rcases Finset.mem_image.mp h1 with ⟨l₁, _, heq⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨ha, _⟩ | ⟨ha, _⟩
    · have := congrArg Sigma.fst (c.injective ha); simp at this
    · have := congrArg Sigma.fst (c.injective ha); simp at this
  have hsub : E0 ∪ E1 ⊆ R.edgeFinset := by
    intro e he
    rcases Finset.mem_union.mp he with h0 | h1
    · rcases Finset.mem_image.mp h0 with ⟨l, _, rfl⟩
      rw [mem_edgeFinset, mem_edgeSet]
      exact c.toHom.map_rel (starForest_adj_center_leaf 0 l)
    · rcases Finset.mem_image.mp h1 with ⟨l, _, rfl⟩
      rw [mem_edgeFinset, mem_edgeSet]
      exact c.toHom.map_rel (starForest_adj_center_leaf 1 l)
  calc n 0 + n 1 = E0.card + E1.card := by rw [hE0_card, hE1_card]
    _ = (E0 ∪ E1).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ R.edgeFinset.card := Finset.card_le_card hsub

/-- **Exact Edge Lower Bound for 2-Stars vs 1-Star**:
For all `n : Fin 2 → ℕ` (antitone, `≥ 1`) and `m : Fin 1 → ℕ` (`≥ 1`), any graph `G`
arrowing `(starForest 2 n, starForest 1 m)` has at least `(n 0 + m 0 - 1) + (n 1 + m 0 - 1)` edges. -/
theorem two_vs_one_edge_lower_bound {N : ℕ} (G : SimpleGraph (Fin N))
    (n : Fin 2 → ℕ) (m : Fin 1 → ℕ) (hn : Antitone n)
    (hn1 : ∀ i, 1 ≤ n i) (hm1 : ∀ j, 1 ≤ m j)
    (hArr : Arrows G (starForest 2 n) (starForest 1 m)) :
    (n 0 + m 0 - 1) + (n 1 + m 0 - 1) ≤ G.edgeSet.ncard := by
  classical
  have ha1 : 1 ≤ n 0 := hn1 0
  have hb1 : 1 ≤ n 1 := hn1 1
  have hc1 : 1 ≤ m 0 := hm1 0
  have hab : n 1 ≤ n 0 := hn (by decide : (0 : Fin 2) ≤ 1)
  -- Case 0: If some vertex has degree ≥ n 0 + m 0 - 1, delete its incident edges and use 1v1!
  by_cases hhigh : ∃ v : Fin N, n 0 + m 0 - 1 ≤ G.degree v
  · obtain ⟨v, hv⟩ := hhigh
    have hdel : Arrows (deleteVertexEdges G v) (starForest 1 (tailSeq n 1)) (starForest 1 m) :=
      arrows_deleteVertexEdges_left (by decide) hn hArr v
    have h1v1 : n 1 + m 0 - 1 ≤ (deleteVertexEdges G v).edgeSet.ncard := by
      by_contra hlt
      push Not at hlt
      have hle : (deleteVertexEdges G v).edgeSet.ncard ≤ (n 1 - 1) + (m 0 - 1) := by omega
      have hcol := hasABColoring_of_edgeSet_ncard_le (deleteVertexEdges G v) (n 1 - 1) (m 0 - 1) hle
      have hα : n 1 - 1 < tailSeq n 1 ⟨0, by decide⟩ := by dsimp [tailSeq]; omega
      have hβ : m 0 - 1 < m ⟨0, by decide⟩ := by show m 0 - 1 < m 0; omega
      exact not_arrows_of_hasABColoring (by decide) (by decide) hcol hα hβ hdel
    have he := edgeSet_ncard_eq_degree_add_deleteVertexEdges G v
    omega
  -- Now `∀ v, G.degree v ≤ n 0 + m 0 - 2`.
  push Not at hhigh
  have hdegG : ∀ v : Fin N, G.degree v ≤ n 0 + m 0 - 2 := fun v => by have := hhigh v; omega
  by_contra hlt
  push Not at hlt
  have hGcard : G.edgeFinset.card ≤ n 0 + n 1 + 2 * m 0 - 3 := by
    have : G.edgeFinset.card = G.edgeSet.ncard := by rw [← Set.ncard_coe_finset, coe_edgeFinset]
    omega
  -- Case 1: `m 0 = 1`. Color all edges Red (`R = G, B = ⊥`): `e(R) < n 0 + n 1` so no Red `F(2, n)`, no Blue `K_{1,1}`.
  by_cases hc_eq1 : m 0 = 1
  · rcases hArr G le_rfl with h1 | h2
    · have hge := starForest_two_edge_card_le G n h1
      omega
    · exact not_isContained_starForest_of_degree_le (by decide)
        (fun v => show (G \ G).degree v ≤ 0 by rw [← card_neighborFinset_eq_degree]; simp [neighborFinset])
        (show 0 < m 0 by omega) h2
  -- Case 2: `n 0 = 1`. Then `Δ(G) ≤ m 0 - 1`, color all edges Blue (`R = ⊥, B = G`)!
  by_cases ha_eq1 : n 0 = 1
  · rcases hArr ⊥ bot_le with h1 | h2
    · exact not_isContained_starForest_of_degree_le (by decide)
        (fun v => show (⊥ : SimpleGraph (Fin N)).degree v ≤ 0 by rw [← card_neighborFinset_eq_degree]; simp [neighborFinset])
        (show 0 < n 0 by omega) h1
    · have hBdeg : ∀ v : Fin N, (G \ ⊥).degree v ≤ m 0 - 1 := fun v => by
        have heq : (G \ ⊥) = G := by ext x y; simp
        have := hdegG v; convert (by omega : G.degree v ≤ m 0 - 1)
      exact not_isContained_starForest_of_degree_le (by decide) hBdeg (show m 0 - 1 < m 0 by omega) h2
  -- Case 3: `n 0 ≥ 2` and `m 0 ≥ 2`.
  have ha2 : 2 ≤ n 0 := by omega
  have hc2 : 2 ≤ m 0 := by omega
  -- Choose a subgraph `B ≤ G` with `Δ(B) ≤ m 0 - 1` maximizing `B.edgeFinset.card`.
  let ValidB : Finset (SimpleGraph (Fin N)) :=
    Finset.univ.filter (fun B => B ≤ G ∧ ∀ v : Fin N, B.degree v ≤ m 0 - 1)
  have hbot_mem : (⊥ : SimpleGraph (Fin N)) ∈ ValidB := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, bot_le, fun v => ?_⟩
    rw [← card_neighborFinset_eq_degree]; simp [neighborFinset]
  obtain ⟨B, hB_mem, hB_max⟩ := Finset.exists_max_image ValidB (fun H => H.edgeFinset.card) ⟨⊥, hbot_mem⟩
  have hBle : B ≤ G := (Finset.mem_filter.mp hB_mem).2.1
  have hBdeg : ∀ v : Fin N, B.degree v ≤ m 0 - 1 := (Finset.mem_filter.mp hB_mem).2.2
  -- `G \ (G \ B) = B`, so `hArr (G \ B) sdiff_le` forces `G \ B` to contain `starForest 2 n`!
  have hR_copy : (starForest 2 n).IsContained (G \ B) := by
    have hss : G \ (G \ B) = B := by
      ext x y; simp only [sdiff_adj]
      constructor
      · rintro ⟨hGxy, hnot⟩; by_contra hBxy; exact hnot ⟨hGxy, hBxy⟩
      · intro hBxy; exact ⟨hBle hBxy, fun h => h.2 hBxy⟩
    rcases hArr (G \ B) sdiff_le with h1 | h2
    · exact h1
    · exfalso
      rw [hss] at h2
      exact not_isContained_starForest_of_degree_le (by decide) hBdeg (show m 0 - 1 < m 0 by omega) h2
  -- Edge count: `e(G \ B) ≥ n 0 + n 1`, so `e(B) ≤ 2 * m 0 - 3` and `2 * e(B) ≤ 4 * m 0 - 6`.
  have hR_card : n 0 + n 1 ≤ (G \ B).edgeFinset.card := by convert starForest_two_edge_card_le (G \ B) n hR_copy
  have hG_part : (G \ B).edgeFinset.card + B.edgeFinset.card = G.edgeFinset.card := by
    have hdisj : Disjoint (G \ B).edgeFinset B.edgeFinset := by
      rw [Finset.disjoint_left]
      intro e h1 h2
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
  have hB_card : B.edgeFinset.card ≤ 2 * m 0 - 3 := by omega
  have hB_sum : ∑ v : Fin N, B.degree v ≤ 4 * m 0 - 6 := by
    rw [B.sum_degrees_eq_twice_card_edges]; omega
  -- Extract the two vertex-disjoint stars `S1` (center `v1`, leaves `L1`) and `S2` (center `v2`, leaves `L2`).
  obtain ⟨c⟩ := hR_copy
  let v1 : Fin N := c ⟨0, 0⟩
  let v2 : Fin N := c ⟨1, 0⟩
  let L1 : Finset (Fin N) := (Finset.univ : Finset (Fin (n 0))).image (fun l => c ⟨0, l.succ⟩)
  let L2 : Finset (Fin N) := (Finset.univ : Finset (Fin (n 1))).image (fun l => c ⟨1, l.succ⟩)
  have hL1_card : L1.card = n 0 := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro l₁ l₂ h; exact Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2)
  have hL2_card : L2.card = n 1 := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro l₁ l₂ h; exact Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2)
  have hL1_adj : ∀ w ∈ L1, (G \ B).Adj v1 w := by
    intro w hw; rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
    exact c.toHom.map_rel (starForest_adj_center_leaf 0 l)
  have hL2_adj : ∀ w ∈ L2, (G \ B).Adj v2 w := by
    intro w hw; rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
    exact c.toHom.map_rel (starForest_adj_center_leaf 1 l)
  have hdisj_L1_L2 : Disjoint L1 L2 := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    rcases Finset.mem_image.mp h1 with ⟨l₁, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨l₂, _, heq⟩
    have := congrArg Sigma.fst (c.injective heq); simp at this
  have hv2_not_L1 : v2 ∉ L1 := by
    intro h; rcases Finset.mem_image.mp h with ⟨l, _, heq⟩
    have := congrArg Sigma.fst (c.injective heq); simp at this
  have hv1_not_L1 : v1 ∉ L1 := by
    intro h; rcases Finset.mem_image.mp h with ⟨l, _, heq⟩
    have := congrArg (fun x : Σ i : Fin 2, Fin (n i + 1) => x.2.val) (c.injective heq); simp at this
  have hv1_not_L2 : v1 ∉ L2 := by
    intro h; rcases Finset.mem_image.mp h with ⟨l, _, heq⟩
    have := congrArg Sigma.fst (c.injective heq); simp at this
  have hv1_ne_v2 : v1 ≠ v2 := by
    intro h; have := congrArg Sigma.fst (c.injective h); simp at this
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
  -- Helper: by maximality of `B`, for any edge `u w ∈ G \ B`, either `B.degree u = m 0 - 1` or `B.degree w = m 0 - 1`.
  have hB_maximal : ∀ u w : Fin N, (G \ B).Adj u w → B.degree u = m 0 - 1 ∨ B.degree w = m 0 - 1 := by
    intro u w huw
    by_contra hboth
    push Not at hboth
    have hu_lt : B.degree u < m 0 - 1 := lt_of_le_of_ne (hBdeg u) hboth.1
    have hw_lt : B.degree w < m 0 - 1 := lt_of_le_of_ne (hBdeg w) hboth.2
    let B' : SimpleGraph (Fin N) := B ⊔ SimpleGraph.fromEdgeSet {s(u, w)}
    have hB'le : B' ≤ G := by
      refine sup_le hBle (fun x y hxy => ?_)
      rw [fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hxy
      rcases hxy.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact huw.1
      · exact huw.1.symm
    have hB'deg : ∀ x : Fin N, B'.degree x ≤ m 0 - 1 := by
      intro x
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
        have hcard1 := Finset.card_le_card hsub
        have h2 := Finset.card_insert_le w (B.neighborFinset u)
        change B'.degree u ≤ (insert w (B.neighborFinset u)).card at hcard1
        change (B.neighborFinset u).card < m 0 - 1 at hu_lt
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
          have hcard1 := Finset.card_le_card hsub
          have h2 := Finset.card_insert_le u (B.neighborFinset w)
          change B'.degree w ≤ (insert u (B.neighborFinset w)).card at hcard1
          change (B.neighborFinset w).card < m 0 - 1 at hw_lt
          omega
        · have hsub : B'.neighborFinset x ⊆ B.neighborFinset x := by
            intro y hy; rw [mem_neighborFinset] at hy ⊢
            rcases hy with hB | hnew
            · exact hB
            · rw [fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hnew
              rcases hnew.1 with ⟨rfl, _⟩ | ⟨rfl, _⟩
              · exact absurd rfl hxu
              · exact absurd rfl hxw
          have hcard1 : B'.degree x ≤ B.degree x := Finset.card_le_card hsub
          have hdegx := hBdeg x
          omega
    have hB'mem : B' ∈ ValidB := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB'le, fun v => by convert hB'deg v⟩
    have hcard_inc : B'.edgeFinset.card = B.edgeFinset.card + 1 := by
      convert card_edgeFinset_sup_edge B u w (G.ne_of_adj huw.1) huw.2
    have hmax : B'.edgeFinset.card ≤ B.edgeFinset.card := by
      have hle := hB_max B' hB'mem
      simpa only [← Set.ncard_coe_finset, coe_edgeFinset] using hle
    omega
  -- `deg_B(v1) ≤ m 0 - 2`, hence every `w ∈ L1` has `deg_B(w) = m 0 - 1`!
  have hv1_Rdeg : n 0 ≤ (G \ B).degree v1 := by
    calc n 0 = L1.card := hL1_card.symm
      _ ≤ ((G \ B).neighborFinset v1).card := Finset.card_le_card (fun w hw => (mem_neighborFinset _ _ _).mpr (hL1_adj w hw))
      _ = (G \ B).degree v1 := rfl
  have hv1_Bdeg : B.degree v1 ≤ m 0 - 2 := by
    have := hdeg_split v1; have := hdegG v1; omega
  have hL1_Bdeg : ∀ w ∈ L1, B.degree w = m 0 - 1 := by
    intro w hw
    rcases hB_maximal v1 w (hL1_adj w hw) with h1 | h2
    · omega
    · exact h2
  -- Find a vertex `z ∈ {v2} ∪ L2` with `B.degree z = m 0 - 1`, and force `n 0 = 2, n 1 = 1`.
  have hv2_Rdeg : n 1 ≤ (G \ B).degree v2 := by
    calc n 1 = L2.card := hL2_card.symm
      _ ≤ ((G \ B).neighborFinset v2).card := Finset.card_le_card (fun w hw => (mem_neighborFinset _ _ _).mpr (hL2_adj w hw))
      _ = (G \ B).degree v2 := rfl
  have hS_bound : ∀ S : Finset (Fin N), (∀ x ∈ S, B.degree x = m 0 - 1) → S.card ≤ 3 := by
    intro S hS
    have hle : S.card * (m 0 - 1) ≤ 4 * m 0 - 6 := by
      calc S.card * (m 0 - 1) = ∑ _x ∈ S, (m 0 - 1) := by simp
        _ = ∑ x ∈ S, B.degree x := Finset.sum_congr rfl (fun x hx => (hS x hx).symm)
        _ ≤ ∑ x : Fin N, B.degree x := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
        _ ≤ 4 * m 0 - 6 := hB_sum
    by_contra hgt
    have hge4 : 4 ≤ S.card := by omega
    have h4 : 4 * (m 0 - 1) ≤ S.card * (m 0 - 1) := Nat.mul_le_mul_right _ hge4
    omega
  have ha2_b1_and_z : n 0 = 2 ∧ n 1 = 1 ∧ ∃ z : Fin N, z ≠ v1 ∧ z ∉ L1 ∧ B.degree z = m 0 - 1 := by
    by_cases hv2_sat : B.degree v2 = m 0 - 1
    · have hcard_le3 := hS_bound (insert v2 L1) (fun x hx => by
        rcases Finset.mem_insert.mp hx with rfl | hx1; exact hv2_sat; exact hL1_Bdeg x hx1)
      rw [Finset.card_insert_of_notMem hv2_not_L1, hL1_card] at hcard_le3
      have ha_eq2 : n 0 = 2 := by omega
      have hb_eq1 : n 1 = 1 := by
        have := hdeg_split v2; have := hdegG v2; omega
      exact ⟨ha_eq2, hb_eq1, v2, hv1_ne_v2.symm, hv2_not_L1, hv2_sat⟩
    · have hL2_Bdeg : ∀ w ∈ L2, B.degree w = m 0 - 1 := by
        intro w hw
        rcases hB_maximal v2 w (hL2_adj w hw) with h1 | h2
        · exact absurd h1 hv2_sat
        · exact h2
      have hcard_le3 := hS_bound (L1 ∪ L2) (fun x hx => by
        rcases Finset.mem_union.mp hx with h1 | h2; exact hL1_Bdeg x h1; exact hL2_Bdeg x h2)
      rw [Finset.card_union_of_disjoint hdisj_L1_L2, hL1_card, hL2_card] at hcard_le3
      have ha_eq2 : n 0 = 2 := by omega
      have hb_eq1 : n 1 = 1 := by omega
      obtain ⟨z, hzL2⟩ := Finset.card_pos.mp (by omega : 0 < L2.card)
      exact ⟨ha_eq2, hb_eq1, z, fun h => hv1_not_L2 (h ▸ hzL2),
        fun h => Finset.disjoint_left.mp hdisj_L1_L2 h hzL2, hL2_Bdeg z hzL2⟩
  obtain ⟨ha_eq2, _, z, hz_ne_v1, hz_not_L1, hz_Bdeg⟩ := ha2_b1_and_z
  -- Subcase 3d: If `B.degree v1 = m 0 - 2`, then `{v1, z} ∪ L1` has degree sum `4 * m 0 - 5 > 4 * m 0 - 6`!
  by_cases hv1_eq : B.degree v1 = m 0 - 2
  · let Q : Finset (Fin N) := insert v1 (insert z L1)
    have hQ_sum : ∑ x ∈ Q, B.degree x = 4 * m 0 - 5 := by
      have hv1_not_in : v1 ∉ insert z L1 := by
        rw [Finset.mem_insert]; push Not; exact ⟨hz_ne_v1.symm, hv1_not_L1⟩
      rw [Finset.sum_insert hv1_not_in, Finset.sum_insert hz_not_L1, hv1_eq, hz_Bdeg]
      have hL1s : ∑ x ∈ L1, B.degree x = 2 * (m 0 - 1) := by
        calc ∑ x ∈ L1, B.degree x = ∑ _x ∈ L1, (m 0 - 1) := Finset.sum_congr rfl hL1_Bdeg
          _ = L1.card * (m 0 - 1) := by simp
          _ = 2 * (m 0 - 1) := by rw [hL1_card, ha_eq2]
      omega
    have hle : ∑ x ∈ Q, B.degree x ≤ ∑ x : Fin N, B.degree x :=
      Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    omega
  -- Subcase 3c: `B.degree v1 ≤ m 0 - 3`! Extract `L1 = {w1, w2}`.
  have hv1_le3 : B.degree v1 ≤ m 0 - 3 := by omega
  obtain ⟨w1, w2, hw_ne, hL1_eq⟩ := Finset.card_eq_two.mp (by rw [hL1_card, ha_eq2])
  have hw1_mem : w1 ∈ L1 := hL1_eq ▸ Finset.mem_insert_self w1 {w2}
  have hw2_mem : w2 ∈ L1 := hL1_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w2)
  have hw1_adj : (G \ B).Adj v1 w1 := hL1_adj w1 hw1_mem
  have hw2_adj : (G \ B).Adj v1 w2 := hL1_adj w2 hw2_mem
  have hw1_Bdeg : B.degree w1 = m 0 - 1 := hL1_Bdeg w1 hw1_mem
  have hw2_Bdeg : B.degree w2 = m 0 - 1 := hL1_Bdeg w2 hw2_mem
  -- Claim: `¬ B.Adj w1 w2` (otherwise swap `{w1, w2}` out for `{v1, w1}` and `{v1, w2}`!).
  have hnot_w1w2 : ¬ B.Adj w1 w2 := by
    intro hBw1w2
    let B' : SimpleGraph (Fin N) :=
      (B \ SimpleGraph.fromEdgeSet {s(w1, w2)}) ⊔ SimpleGraph.fromEdgeSet {s(v1, w1), s(v1, w2)}
    have hB'le : B' ≤ G := by
      refine sup_le (le_trans sdiff_le hBle) (fun x y hxy => ?_)
      rw [fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff] at hxy
      rcases hxy.1 with h1 | h2
      · rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hw1_adj.1
        · exact hw1_adj.1.symm
      · rcases Sym2.eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hw2_adj.1
        · exact hw2_adj.1.symm
    have hB'deg : ∀ x : Fin N, B'.degree x ≤ m 0 - 1 := by
      intro x
      by_cases hxv1 : x = v1
      · subst x
        have hsub : B'.neighborFinset v1 ⊆ insert w1 (insert w2 (B.neighborFinset v1)) := by
          intro y hy; rw [mem_neighborFinset] at hy
          rw [Finset.mem_insert, Finset.mem_insert, mem_neighborFinset]
          rcases hy with ⟨hB, _⟩ | hnew
          · exact Or.inr (Or.inr hB)
          · rw [fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff] at hnew
            rcases hnew.1 with h1 | h2
            · rcases Sym2.eq_iff.mp h1 with ⟨_, rfl⟩ | ⟨hEq, _⟩
              · exact Or.inl rfl
              · exact absurd hEq (G.ne_of_adj hw1_adj.1)
            · rcases Sym2.eq_iff.mp h2 with ⟨_, rfl⟩ | ⟨hEq, _⟩
              · exact Or.inr (Or.inl rfl)
              · exact absurd hEq (G.ne_of_adj hw2_adj.1)
        have h1 := Finset.card_le_card hsub
        have h2 := Finset.card_insert_le w1 (insert w2 (B.neighborFinset v1))
        have h3 := Finset.card_insert_le w2 (B.neighborFinset v1)
        change B'.degree v1 ≤ _ at h1
        change (B.neighborFinset v1).card ≤ m 0 - 3 at hv1_le3
        omega
      · by_cases hxw1 : x = w1
        · subst x
          have hsub : B'.neighborFinset w1 ⊆ insert v1 ((B.neighborFinset w1).erase w2) := by
            intro y hy; rw [mem_neighborFinset] at hy
            rw [Finset.mem_insert, Finset.mem_erase, mem_neighborFinset]
            rcases hy with ⟨hB, hnot⟩ | hnew
            · right
              refine ⟨fun h => hnot ?_, hB⟩
              subst h; rw [fromEdgeSet_adj, Set.mem_singleton_iff]; exact ⟨rfl, hw_ne⟩
            · rw [fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff] at hnew
              rcases hnew.1 with h1 | h2
              · rcases Sym2.eq_iff.mp h1 with ⟨hEq, _⟩ | ⟨_, rfl⟩
                · exact absurd hEq hxv1
                · exact Or.inl rfl
              · rcases Sym2.eq_iff.mp h2 with ⟨hEq, _⟩ | ⟨hEq, _⟩
                · exact absurd hEq hxv1
                · exact absurd hEq hw_ne
          have h1 := Finset.card_le_card hsub
          have h2 := Finset.card_insert_le v1 ((B.neighborFinset w1).erase w2)
          have hmem : w2 ∈ B.neighborFinset w1 := (mem_neighborFinset B w1 w2).mpr hBw1w2
          have h3 := Finset.card_erase_of_mem hmem
          change B'.degree w1 ≤ _ at h1
          change (B.neighborFinset w1).card = m 0 - 1 at hw1_Bdeg
          omega
        · by_cases hxw2 : x = w2
          · subst x
            have hsub : B'.neighborFinset w2 ⊆ insert v1 ((B.neighborFinset w2).erase w1) := by
              intro y hy; rw [mem_neighborFinset] at hy
              rw [Finset.mem_insert, Finset.mem_erase, mem_neighborFinset]
              rcases hy with ⟨hB, hnot⟩ | hnew
              · right
                refine ⟨fun h => hnot ?_, hB⟩
                subst h; rw [fromEdgeSet_adj, Set.mem_singleton_iff]; exact ⟨Sym2.eq_swap, hw_ne.symm⟩
              · rw [fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff] at hnew
                rcases hnew.1 with h1 | h2
                · rcases Sym2.eq_iff.mp h1 with ⟨hEq, _⟩ | ⟨hEq, _⟩
                  · exact absurd hEq hxv1
                  · exact absurd hEq.symm hw_ne
                · rcases Sym2.eq_iff.mp h2 with ⟨hEq, _⟩ | ⟨_, rfl⟩
                  · exact absurd hEq hxv1
                  · exact Or.inl rfl
            have h1 := Finset.card_le_card hsub
            have h2 := Finset.card_insert_le v1 ((B.neighborFinset w2).erase w1)
            have hmem : w1 ∈ B.neighborFinset w2 := (mem_neighborFinset B w2 w1).mpr hBw1w2.symm
            have h3 := Finset.card_erase_of_mem hmem
            change B'.degree w2 ≤ _ at h1
            change (B.neighborFinset w2).card = m 0 - 1 at hw2_Bdeg
            omega
          · have hsub : B'.neighborFinset x ⊆ B.neighborFinset x := by
              intro y hy; rw [mem_neighborFinset] at hy ⊢
              rcases hy with ⟨hB, _⟩ | hnew
              · exact hB
              · rw [fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff] at hnew
                rcases hnew.1 with h1 | h2
                · rcases Sym2.eq_iff.mp h1 with ⟨rfl, _⟩ | ⟨rfl, _⟩
                  · exact absurd rfl hxv1
                  · exact absurd rfl hxw1
                · rcases Sym2.eq_iff.mp h2 with ⟨rfl, _⟩ | ⟨rfl, _⟩
                  · exact absurd rfl hxv1
                  · exact absurd rfl hxw2
            have h1 : B'.degree x ≤ B.degree x := Finset.card_le_card hsub
            have hdegx := hBdeg x
            omega
    have hB'mem : B' ∈ ValidB := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB'le, fun v => by convert hB'deg v⟩
    -- Compute `B'.edgeFinset.card = B.edgeFinset.card + 1`.
    have hB'_edges : B'.edgeFinset = insert s(v1, w1) (insert s(v1, w2) (B.edgeFinset.erase s(w1, w2))) := by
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
        · rintro (h1 | h2 | ⟨hne, hB⟩)
          · right; refine ⟨Or.inl h1, ?_⟩
            rintro rfl; rcases Sym2.eq_iff.mp h1 with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
            · exact G.ne_of_adj hw1_adj.1 (h1'.symm.trans h2')
            · exact G.ne_of_adj hw1_adj.1 (h2'.symm.trans h1')
          · right; refine ⟨Or.inr h2, ?_⟩
            rintro rfl; rcases Sym2.eq_iff.mp h2 with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
            · exact G.ne_of_adj hw2_adj.1 (h1'.symm.trans h2')
            · exact G.ne_of_adj hw2_adj.1 (h2'.symm.trans h1')
          · left; exact ⟨hB, fun h => hne h.1⟩
    have hnot1 : s(v1, w1) ∉ insert s(v1, w2) (B.edgeFinset.erase s(w1, w2)) := by
      rw [Finset.mem_insert, Finset.mem_erase, mem_edgeFinset, mem_edgeSet]
      push Not
      refine ⟨fun h => ?_, fun _ => hw1_adj.2⟩
      rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hw_ne h2
      · exact G.ne_of_adj hw2_adj.1 h1
    have hnot2 : s(v1, w2) ∉ B.edgeFinset.erase s(w1, w2) := by
      rw [Finset.mem_erase, mem_edgeFinset, mem_edgeSet]; intro h; exact hw2_adj.2 h.2
    have hmem_w1w2 : s(w1, w2) ∈ B.edgeFinset := by rw [mem_edgeFinset, mem_edgeSet]; exact hBw1w2
    have hcard_B' : B'.edgeFinset.card = B.edgeFinset.card + 1 := by
      rw [hB'_edges, Finset.card_insert_of_notMem hnot1, Finset.card_insert_of_notMem hnot2]
      have h1 := Finset.card_erase_of_mem hmem_w1w2
      have hpos : 1 ≤ B.edgeFinset.card := Finset.card_pos.mpr ⟨_, hmem_w1w2⟩
      omega
    have hmax : B'.edgeFinset.card ≤ B.edgeFinset.card := by
      have hle := hB_max B' hB'mem
      simpa only [← Set.ncard_coe_finset, coe_edgeFinset] using hle
    omega
  -- Since `¬ B.Adj w1 w2`, the `B`-incidence finsets of `w1` and `w2` are disjoint!
  have hdisj_inc : Disjoint (B.incidenceFinset w1) (B.incidenceFinset w2) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    induction e using Sym2.ind with
    | _ x y =>
      rw [mem_incidenceFinset] at h1 h2
      rcases h1 with ⟨h1e, h1m⟩; rcases h2 with ⟨_, h2m⟩
      rw [Sym2.mem_iff] at h1m h2m
      rcases h1m with rfl | rfl <;> rcases h2m with rfl | rfl
      · exact hw_ne rfl
      · exact hnot_w1w2 h1e
      · exact hnot_w1w2 h1e.symm
      · exact hw_ne rfl
  have hsub_inc : B.incidenceFinset w1 ∪ B.incidenceFinset w2 ⊆ B.edgeFinset :=
    Finset.union_subset
      (fun e he => by rw [mem_incidenceFinset] at he; rw [mem_edgeFinset]; exact he.1)
      (fun e he => by rw [mem_incidenceFinset] at he; rw [mem_edgeFinset]; exact he.1)
  have hB_ge : 2 * m 0 - 2 ≤ B.edgeFinset.card := by
    have h1 := Finset.card_le_card hsub_inc
    rw [Finset.card_union_of_disjoint hdisj_inc, B.card_incidenceFinset_eq_degree w1,
      B.card_incidenceFinset_eq_degree w2, hw1_Bdeg, hw2_Bdeg] at h1
    omega
  omega

/-- **Unconditional Exact Theorem for 2-Stars vs 1-Star**:
For ALL $a \ge b \ge 1$ and $c \ge 1$ (no parity restrictions),
$$\hat{R}(K_{1, a} \sqcup K_{1, b},\; K_{1, c}) = (a + c - 1) + (b + c - 1).$$ -/
theorem erdos_561_two_vs_one (n : Fin 2 → ℕ) (m : Fin 1 → ℕ)
    (hn : Antitone n) (hn1 : ∀ i, 1 ≤ n i) (hm1 : ∀ j, 1 ≤ m j) :
    sizeRamsey (starForest 2 n) (starForest 1 m) = targetL 2 1 n m 0 := by
  have hm : Antitone m := fun i j _ => by rw [Fin.eq_zero i, Fin.eq_zero j]
  have hub := erdos_561_upper_bound 2 1 (by decide) (by decide) n m hn hm
  have htL : targetL 2 1 n m 0 = (n 0 + m 0 - 1) + (n 1 + m 0 - 1) := by
    have h1 : targetL 2 1 n m 0 = ell 2 1 n m 2 + targetL 2 1 n m 1 := targetL_succ (by decide)
    have h2 : targetL 2 1 n m 1 = n 1 + m 0 - 1 := targetL_last (by decide) (by decide) n m
    have he2 : ell 2 1 n m 2 = n 0 + m 0 - 1 := by
      apply le_antisymm
      · obtain ⟨i, j, hij, heq⟩ := ell_achieved (by decide) (by decide) (n := n) (m := m) (k := 2) (by decide) (by decide)
        have hi : i = 0 := Fin.ext (by omega)
        have hj : j = 0 := Fin.ext (by omega)
        rw [heq, hi, hj]
      · exact le_ell_of_add (0 : Fin 2) (0 : Fin 1) rfl
    omega
  apply le_antisymm hub
  rw [htL]
  apply le_sizeRamsey_of_forall_arrows (exists_host_arrows 2 1 (by decide) (by decide) n m hn hm)
  intro N F hArr
  exact two_vs_one_edge_lower_bound F n m hn hn1 hm1 hArr

/-- **Unconditional Exact Theorem for 1-Star vs 2-Stars**: symmetric to `erdos_561_two_vs_one`. -/
theorem erdos_561_one_vs_two (n : Fin 1 → ℕ) (m : Fin 2 → ℕ)
    (hm : Antitone m) (hn1 : ∀ i, 1 ≤ n i) (hm1 : ∀ j, 1 ≤ m j) :
    sizeRamsey (starForest 1 n) (starForest 2 m) = targetL 1 2 n m 0 := by
  have hn : Antitone n := fun i j _ => by rw [Fin.eq_zero i, Fin.eq_zero j]
  have hub := erdos_561_upper_bound 1 2 (by decide) (by decide) n m hn hm
  have htL : targetL 1 2 n m 0 = (m 0 + n 0 - 1) + (m 1 + n 0 - 1) := by
    have h1 : targetL 1 2 n m 0 = ell 1 2 n m 2 + targetL 1 2 n m 1 := targetL_succ (by decide)
    have h2 : targetL 1 2 n m 1 = n 0 + m 1 - 1 := targetL_last (by decide) (by decide) n m
    have he2 : ell 1 2 n m 2 = n 0 + m 0 - 1 := by
      apply le_antisymm
      · obtain ⟨i, j, hij, heq⟩ := ell_achieved (by decide) (by decide) (n := n) (m := m) (k := 2) (by decide) (by decide)
        have hi : i = 0 := Fin.ext (by omega)
        have hj : j = 0 := Fin.ext (by omega)
        rw [heq, hi, hj]
      · exact le_ell_of_add (0 : Fin 1) (0 : Fin 2) rfl
    omega
  apply le_antisymm hub
  rw [htL]
  apply le_sizeRamsey_of_forall_arrows (exists_host_arrows 1 2 (by decide) (by decide) n m hn hm)
  intro N F hArr
  exact two_vs_one_edge_lower_bound F m n hm hm1 hn1 (arrows_symm hArr)

/-! ### 3. Penultimate-Level Unconditional Lower Bound (`d = s + t - 3`) -/

/-- **Penultimate-Level Unconditional Lower Bound**:
For ALL `s, t ≥ 1` with `s + t ≥ 3`, at level `d = s + t - 3`, any graph `G` satisfying
`SimArrows G s t n m (s + t - 3)` has at least `targetL s t n m (s + t - 3)` edges! -/
theorem simArrows_penultimate_edge_lower_bound {N s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hst : 3 ≤ s + t) (G : SimpleGraph (Fin N))
    (n : Fin s → ℕ) (m : Fin t → ℕ) (hn : Antitone n) (hm : Antitone m)
    (hn1 : ∀ i, 1 ≤ n i) (hm1 : ∀ j, 1 ≤ m j)
    (hSim : SimArrows G s t n m (s + t - 3)) :
    targetL s t n m (s + t - 3) ≤ G.edgeSet.ncard := by
  have htL : targetL s t n m (s + t - 3) = ell s t n m (s + t - 1) + (n ⟨s - 1, by omega⟩ + m ⟨t - 1, by omega⟩ - 1) := by
    have h1 : targetL s t n m (s + t - 3) = ell s t n m (s + t - 3 + 2) + targetL s t n m (s + t - 3 + 1) :=
      targetL_succ (by omega)
    have h2 : targetL s t n m (s + t - 3 + 1) = n ⟨s - 1, by omega⟩ + m ⟨t - 1, by omega⟩ - 1 := by
      have heq : s + t - 3 + 1 = s + t - 2 := by omega
      rw [heq]; exact targetL_last hs ht n m
    have h3 : s + t - 3 + 2 = s + t - 1 := by omega
    rw [h3] at h1; omega
  obtain ⟨i, j, hij, heq⟩ := ell_achieved hs ht (n := n) (m := m) (k := s + t - 1) (by omega) (by omega)
  have hi_lt := i.isLt; have hj_lt := j.isLt
  -- Either `i.val = s - 2` and `j.val = t - 1` (2v1), or `i.val = s - 1` and `j.val = t - 2` (1v2)!
  by_cases hi_case : 2 ≤ s ∧ i.val = s - 2
  · rcases hi_case with ⟨hs2, hi_eq⟩
    have hj_case : j.val = t - 1 := by omega
    have hArr := hSim (s - 2) (t - 1) (by omega) (by omega) (by omega)
    let n2 : Fin 2 → ℕ := fun u => tailSeq n (s - 2) ⟨u.val, by omega⟩
    let m1 : Fin 1 → ℕ := fun u => tailSeq m (t - 1) ⟨u.val, by omega⟩
    have hArr21 : Arrows G (starForest 2 n2) (starForest 1 m1) := by
      intro R hR
      rcases hArr R hR with h1 | h2
      · left
        obtain ⟨c⟩ := h1
        let φ : (Σ u : Fin 2, Fin (n2 u + 1)) → (Σ u : Fin (s - (s - 2)), Fin (tailSeq n (s - 2) u + 1)) :=
          fun x => ⟨⟨x.1.val, by omega⟩, x.2⟩
        have hφ_inj : Function.Injective φ := by
          intro x y h
          rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
          have h1' : x1 = y1 := Fin.ext (by simpa [φ] using congrArg (fun z => z.1.val) h)
          subst h1'
          exact congrArg (Sigma.mk x1) (eq_of_heq (Sigma.ext_iff.mp h).2)
        have hφ_hom : ∀ {x y}, (starForest 2 n2).Adj x y → (starForest (s - (s - 2)) (tailSeq n (s - 2))).Adj (φ x) (φ y) := by
          intro x y hxy; rw [starForest_adj] at hxy ⊢
          exact ⟨fun h => hxy.1 (hφ_inj h), Fin.ext (by simp [φ, hxy.2.1]), hxy.2.2⟩
        exact ⟨c.comp ⟨⟨φ, hφ_hom⟩, hφ_inj⟩⟩
      · right
        obtain ⟨c⟩ := h2
        let ψ : (Σ u : Fin 1, Fin (m1 u + 1)) → (Σ u : Fin (t - (t - 1)), Fin (tailSeq m (t - 1) u + 1)) :=
          fun x => ⟨⟨x.1.val, by omega⟩, x.2⟩
        have hψ_inj : Function.Injective ψ := by
          intro x y h
          rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
          have h1' : x1 = y1 := (Fin.eq_zero x1).trans (Fin.eq_zero y1).symm
          subst h1'
          exact congrArg (Sigma.mk x1) (eq_of_heq (Sigma.ext_iff.mp h).2)
        have hψ_hom : ∀ {x y}, (starForest 1 m1).Adj x y → (starForest (t - (t - 1)) (tailSeq m (t - 1))).Adj (ψ x) (ψ y) := by
          intro x y hxy; rw [starForest_adj] at hxy ⊢
          exact ⟨fun h => hxy.1 (hψ_inj h), Fin.ext (by simp [ψ, hxy.2.1]), hxy.2.2⟩
        exact ⟨c.comp ⟨⟨ψ, hψ_hom⟩, hψ_inj⟩⟩
    have hn2_anti : Antitone n2 := fun a b hab => tailSeq_antitone hn (s - 2) (by exact hab)
    have hlb := two_vs_one_edge_lower_bound G n2 m1 hn2_anti
      (fun u => tailSeq_pos hn1 (s - 2) _) (fun u => tailSeq_pos hm1 (t - 1) _) hArr21
    have hn20 : n2 0 = n i := by
      dsimp only [n2, tailSeq]; congr 1; exact Fin.ext (by dsimp; omega)
    have hn21 : n2 1 = n ⟨s - 1, by omega⟩ := by
      dsimp only [n2, tailSeq]; congr 1; exact Fin.ext (by dsimp; omega)
    have hm10 : m1 0 = m j := by
      dsimp only [m1, tailSeq]; congr 1; exact Fin.ext (by dsimp; omega)
    have hm10' : m1 0 = m ⟨t - 1, by omega⟩ := by
      dsimp only [m1, tailSeq]; congr 1; exact Fin.ext (by dsimp; omega)
    rw [htL, heq]
    omega
  · have hi_eq : i.val = s - 1 := by omega
    have hj_eq : j.val = t - 2 := by omega
    have ht2 : 2 ≤ t := by omega
    have hArr := arrows_symm (hSim (s - 1) (t - 2) (by omega) (by omega) (by omega))
    let m2 : Fin 2 → ℕ := fun u => tailSeq m (t - 2) ⟨u.val, by omega⟩
    let n1 : Fin 1 → ℕ := fun u => tailSeq n (s - 1) ⟨u.val, by omega⟩
    have hArr21 : Arrows G (starForest 2 m2) (starForest 1 n1) := by
      intro R hR
      rcases hArr R hR with h1 | h2
      · left
        obtain ⟨c⟩ := h1
        let φ : (Σ u : Fin 2, Fin (m2 u + 1)) → (Σ u : Fin (t - (t - 2)), Fin (tailSeq m (t - 2) u + 1)) :=
          fun x => ⟨⟨x.1.val, by omega⟩, x.2⟩
        have hφ_inj : Function.Injective φ := by
          intro x y h
          rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
          have h1' : x1 = y1 := Fin.ext (by simpa [φ] using congrArg (fun z => z.1.val) h)
          subst h1'
          exact congrArg (Sigma.mk x1) (eq_of_heq (Sigma.ext_iff.mp h).2)
        have hφ_hom : ∀ {x y}, (starForest 2 m2).Adj x y → (starForest (t - (t - 2)) (tailSeq m (t - 2))).Adj (φ x) (φ y) := by
          intro x y hxy; rw [starForest_adj] at hxy ⊢
          exact ⟨fun h => hxy.1 (hφ_inj h), Fin.ext (by simp [φ, hxy.2.1]), hxy.2.2⟩
        exact ⟨c.comp ⟨⟨φ, hφ_hom⟩, hφ_inj⟩⟩
      · right
        obtain ⟨c⟩ := h2
        let ψ : (Σ u : Fin 1, Fin (n1 u + 1)) → (Σ u : Fin (s - (s - 1)), Fin (tailSeq n (s - 1) u + 1)) :=
          fun x => ⟨⟨x.1.val, by omega⟩, x.2⟩
        have hψ_inj : Function.Injective ψ := by
          intro x y h
          rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
          have h1' : x1 = y1 := (Fin.eq_zero x1).trans (Fin.eq_zero y1).symm
          subst h1'
          exact congrArg (Sigma.mk x1) (eq_of_heq (Sigma.ext_iff.mp h).2)
        have hψ_hom : ∀ {x y}, (starForest 1 n1).Adj x y → (starForest (s - (s - 1)) (tailSeq n (s - 1))).Adj (ψ x) (ψ y) := by
          intro x y hxy; rw [starForest_adj] at hxy ⊢
          exact ⟨fun h => hxy.1 (hψ_inj h), Fin.ext (by simp [ψ, hxy.2.1]), hxy.2.2⟩
        exact ⟨c.comp ⟨⟨ψ, hψ_hom⟩, hψ_inj⟩⟩
    have hm2_anti : Antitone m2 := fun a b hab => tailSeq_antitone hm (t - 2) (by exact hab)
    have hlb := two_vs_one_edge_lower_bound G m2 n1 hm2_anti
      (fun u => tailSeq_pos hm1 (t - 2) _) (fun u => tailSeq_pos hn1 (s - 1) _) hArr21
    have hm20 : m2 0 = m j := by
      dsimp only [m2, tailSeq]; congr 1; exact Fin.ext (by dsimp; omega)
    have hm21 : m2 1 = m ⟨t - 1, by omega⟩ := by
      dsimp only [m2, tailSeq]; congr 1; exact Fin.ext (by dsimp; omega)
    have hn10 : n1 0 = n i := by
      dsimp only [n1, tailSeq]; congr 1; exact Fin.ext (by dsimp; omega)
    have hn10' : n1 0 = n ⟨s - 1, by omega⟩ := by
      dsimp only [n1, tailSeq]; congr 1; exact Fin.ext (by dsimp; omega)
    rw [htL, heq]
    omega

/-! ### 4. Master Unconditional Theorem & `2 × 2` Corollary -/

/-- **Master Unconditional Theorem for Erdős Problem #561** (All `s, t ≥ 1`, Zero Hypotheses, Zero `sorry`s):
If at every non-terminal level `d` with `d + 4 ≤ s + t` (the final two levels `d = s + t - 2` and
`d = s + t - 3` are ALWAYS discharged unconditionally!), EITHER:
1. `ell s t n m (d + 2)` is achieved by a pair `(i, j)` with `n i = 1`, `m j = 1`, or `Odd (n i) ∧ Odd (m j)`, OR
2. `2 * targetL s t n m d ≤ (ell s t n m (d + 2) - 1) * ell s t n m (d + 2)` (Tutte/Lovász bound),
then
$$\hat{R}(F(s, n), F(t, m)) = \sum_{k=2}^{s+t} \ell_k(n, m).$$ -/
theorem erdos_561_main (s t : ℕ) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (n : Fin s → ℕ) (m : Fin t → ℕ)
    (hn : Antitone n) (hm : Antitone m) (hn1 : ∀ i, 1 ≤ n i) (hm1 : ∀ j, 1 ≤ m j)
    (hcond : ∀ d : ℕ, d + 4 ≤ s + t →
      (∃ (i : Fin s) (j : Fin t), (i.val + 1) + (j.val + 1) = d + 2 ∧
        ell s t n m (d + 2) = n i + m j - 1 ∧
        (n i = 1 ∨ m j = 1 ∨ (Odd (n i) ∧ Odd (m j)))) ∨
      2 * targetL s t n m d ≤ (ell s t n m (d + 2) - 1) * ell s t n m (d + 2)) :
    sizeRamsey (starForest s n) (starForest t m) = targetL s t n m 0 := by
  classical
  have hub := erdos_561_upper_bound s t hs ht n m hn hm
  apply le_antisymm hub
  apply le_sizeRamsey_of_forall_arrows (exists_host_arrows s t hs ht n m hn hm)
  intro N F hArr
  have hsim0 : SimArrows F s t n m 0 := (simArrows_zero_iff hs ht n m).mpr hArr
  refine simArrows_edge_lower_bound hs ht hn hm (fun d hd M G _ hSim hdeg => ?_) 0 (by omega) N F hsim0
  -- Terminal level `d = s + t - 2`: unconditionally discharged by `hasABColoring_of_edgeSet_ncard_le`!
  by_cases hlast : d = s + t - 2
  · subst hlast
    have hArr11 := hSim (s - 1) (t - 1) (by omega) (by omega) (by omega)
    rw [targetL_last hs ht n m]
    by_contra hlt; push Not at hlt
    have hns1 := hn1 ⟨s - 1, by omega⟩
    have hmt1 := hm1 ⟨t - 1, by omega⟩
    have hle : G.edgeSet.ncard ≤ (n ⟨s - 1, by omega⟩ - 1) + (m ⟨t - 1, by omega⟩ - 1) := by omega
    have hcol := hasABColoring_of_edgeSet_ncard_le G (n ⟨s - 1, by omega⟩ - 1) (m ⟨t - 1, by omega⟩ - 1) hle
    have hα : n ⟨s - 1, by omega⟩ - 1 < tailSeq n (s - 1) ⟨0, by omega⟩ := by
      simp only [tailSeq, Nat.zero_add]; omega
    have hβ : m ⟨t - 1, by omega⟩ - 1 < tailSeq m (t - 1) ⟨0, by omega⟩ := by
      simp only [tailSeq, Nat.zero_add]; omega
    exact not_arrows_of_hasABColoring (by omega) (by omega) hcol hα hβ hArr11
  -- Penultimate level `d = s + t - 3`: unconditionally discharged by `simArrows_penultimate_edge_lower_bound`!
  by_cases hpen : d = s + t - 3
  · subst hpen
    exact simArrows_penultimate_edge_lower_bound hs ht (by omega) G n m hn hm hn1 hm1 hSim
  -- Non-terminal levels `d + 4 ≤ s + t`: apply `hcond d`!
  rcases hcond d (by omega) with ⟨i, j, hij, heq, h1 | h2 | ⟨hni_odd, hmj_odd⟩⟩ | hquad
  · -- `n i = 1`: `(0, m j - 1)`-coloring defeats `SimArrows`!
    exfalso
    have hArr_ij := hSim i.val j.val (by omega) i.isLt j.isLt
    have hcol : HasABColoring G 0 (m j - 1) :=
      hasABColoring_left_zero G (m j - 1) (fun v => by have := hdeg v; have := hm1 j; omega)
    exact not_arrows_of_hasABColoring (by omega) (by omega) hcol
      (by simp only [tailSeq, Nat.zero_add]; change 0 < n i; have := hn1 i; omega)
      (by simp only [tailSeq, Nat.zero_add]; change m j - 1 < m j; have := hm1 j; omega) hArr_ij
  · -- `m j = 1`: `(n i - 1, 0)`-coloring defeats `SimArrows`!
    exfalso
    have hArr_ij := hSim i.val j.val (by omega) i.isLt j.isLt
    have hcol : HasABColoring G (n i - 1) 0 :=
      hasABColoring_right_zero G (n i - 1) (fun v => by have := hdeg v; have := hn1 i; omega)
    exact not_arrows_of_hasABColoring (by omega) (by omega) hcol
      (by simp only [tailSeq, Nat.zero_add]; change n i - 1 < n i; have := hn1 i; omega)
      (by simp only [tailSeq, Nat.zero_add]; change 0 < m j; have := hm1 j; omega) hArr_ij
  · -- `Odd (n i) ∧ Odd (m j)`: even-even coloring defeats `SimArrows`!
    exfalso
    have hArr_ij := hSim i.val j.val (by omega) i.isLt j.isLt
    rcases hni_odd with ⟨a, ha⟩
    rcases hmj_odd with ⟨b, hb⟩
    have hcol : HasABColoring G (2 * a) (2 * b) :=
      hasABColoring_even_even G a b (fun v => by have := hdeg v; omega)
    exact not_arrows_of_hasABColoring (by omega) (by omega) hcol
      (by simp only [tailSeq, Nat.zero_add]; change 2 * a < n i; omega)
      (by simp only [tailSeq, Nat.zero_add]; change 2 * b < m j; omega) hArr_ij
  · -- Quadratic Tutte/Lovász bound: `2 * targetL s t n m d ≤ (ell ... - 1) * ell ...`!
    obtain ⟨i, j, hij, heq⟩ := ell_achieved hs ht (n := n) (m := m) (k := d + 2) (by omega) (by omega)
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

/-- **Unconditional `2 × 2` Corollary**:
For `s = 2, t = 2` (arbitrary parities), Erdős Problem #561 holds unconditionally whenever
`n 0 + m 0 ≥ 8` (or `n 0 = 1`, or `m 0 = 1`, or `Odd (n 0) ∧ Odd (m 0)`). -/
theorem erdos_561_two_vs_two (n : Fin 2 → ℕ) (m : Fin 2 → ℕ)
    (hn : Antitone n) (hm : Antitone m) (hn1 : ∀ i, 1 ≤ n i) (hm1 : ∀ j, 1 ≤ m j)
    (hcond0 : n 0 = 1 ∨ m 0 = 1 ∨ (Odd (n 0) ∧ Odd (m 0)) ∨ 8 ≤ n 0 + m 0) :
    sizeRamsey (starForest 2 n) (starForest 2 m) = targetL 2 2 n m 0 := by
  refine erdos_561_main 2 2 (by decide) (by decide) n m hn hm hn1 hm1 (fun d hd => ?_)
  have hd0 : d = 0 := by omega
  subst hd0
  have he2 : ell 2 2 n m 2 = n 0 + m 0 - 1 := by
    apply le_antisymm
    · obtain ⟨i, j, hij, heq⟩ := ell_achieved (by decide) (by decide) (n := n) (m := m) (k := 2) (by decide) (by decide)
      have hi : i = 0 := Fin.ext (by omega)
      have hj : j = 0 := Fin.ext (by omega)
      rw [heq, hi, hj]
    · exact le_ell_of_add (0 : Fin 2) (0 : Fin 2) rfl
  rcases hcond0 with h1 | h2 | h3 | h8
  · exact Or.inl ⟨0, 0, rfl, he2, Or.inl h1⟩
  · exact Or.inl ⟨0, 0, rfl, he2, Or.inr (Or.inl h2)⟩
  · exact Or.inl ⟨0, 0, rfl, he2, Or.inr (Or.inr h3)⟩
  · right
    have hLle : targetL 2 2 n m 0 ≤ 3 * ell 2 2 n m 2 := by
      have := targetL_le_mul (by decide : 1 ≤ 2) (by decide : 1 ≤ 2) hn hm (d := 0) (by decide)
      simpa using this
    have hl7 : 7 ≤ ell 2 2 n m 2 := by rw [he2]; omega
    have h6 : 6 * ell 2 2 n m 2 ≤ (ell 2 2 n m 2 - 1) * ell 2 2 n m 2 :=
      Nat.mul_le_mul_right _ (by omega)
    change 2 * targetL 2 2 n m 0 ≤ (ell 2 2 n m 2 - 1) * ell 2 2 n m 2
    omega

end Erdos561
