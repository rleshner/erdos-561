module

public import Erdos561.Core.MatchingCore

@[expose] public section

/-!
# Tutte–Berge Formula & Gallai–Edmonds Decomposition Engine

This file builds the general matching-theory machinery needed to attack $\nu(G) \le 4$ in
$3 \times 3$ (and general $s, t \ge 3$) unconditionally from Mathlib's `SimpleGraph.tutte`:

1. **`matchingNum G`**: The exact maximum matching size $\nu(G)$ of any finite graph
   `G : SimpleGraph (Fin N)`, with monotonicity and 1-vertex deletion bounds
   (`matchingNum_deleteVertexEdges_le`, `matchingNum_le_deleteVertexEdges_succ`).
2. **`exists_tutte_berge_barrier` (Full Tutte–Berge Formula)**:
   For ANY `G : SimpleGraph (Fin N)`, there exists a barrier `A : Finset (Fin N)` such that
   $$2 \cdot \nu(G) + o(G - A) = N + |A|.$$
3. **Gallai–Edmonds Partition (`gallaiD`, `gallaiA`, `gallaiC`) & Structural Theorems**:
   - `tutte_berge_barrier_disjoint_gallaiD`: Every Tutte–Berge barrier `A` is disjoint from
     `gallaiD G = {v | ν(G - v) = ν(G)}`, so every `u ∈ A` strictly drops the matching number
     (`ν(G - u) = ν(G) - 1`).
   - `tutte_berge_component_sum`: For any Tutte–Berge barrier `A`,
     $$\sum_{C \in \mathrm{Comp}(G - A)} \lfloor |C| / 2 \rfloor + |A| = \nu(G).$$
   - `tutte_berge_odd_component_count`: `oddCompCount G A = N + |A| - 2 * ν(G)`.
-/

namespace Erdos561

open SimpleGraph Finset

/-! ### 1. Matching Number `matchingNum G` and Basic Properties -/

/-- Exact matching number `ν(G)` of a finite graph `G : SimpleGraph (Fin N)`. -/
noncomputable def matchingNum {N : ℕ} (G : SimpleGraph (Fin N)) : ℕ := by
  classical
  exact ((Finset.range (N + 1)).filter (fun q => HasMatchingOfSize G q)).sup id

lemma hasMatchingOfSize_zero {N : ℕ} (G : SimpleGraph (Fin N)) : HasMatchingOfSize G 0 :=
  ⟨⊥, bot_le, fun v => by simp, by simp⟩

lemma hasMatchingOfSize_le_N {N q : ℕ} {G : SimpleGraph (Fin N)} (h : HasMatchingOfSize G q) :
    q ≤ N := by
  classical
  obtain ⟨M, _, hMdeg, hMcard⟩ := h
  have := matching_twice_card_le M hMdeg
  omega

lemma le_matchingNum_of_hasMatchingOfSize {N q : ℕ} {G : SimpleGraph (Fin N)}
    (h : HasMatchingOfSize G q) : q ≤ matchingNum G := by
  classical
  unfold matchingNum
  have hmem : q ∈ (Finset.range (N + 1)).filter (fun k => HasMatchingOfSize G k) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hasMatchingOfSize_le_N h)), h⟩
  exact Finset.le_sup (f := id) hmem

lemma hasMatchingOfSize_matchingNum {N : ℕ} (G : SimpleGraph (Fin N)) :
    HasMatchingOfSize G (matchingNum G) := by
  classical
  let S := (Finset.range (N + 1)).filter (fun k => HasMatchingOfSize G k)
  have hne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ N),
    hasMatchingOfSize_zero G⟩⟩
  obtain ⟨q, hqS, hqmax⟩ := Finset.exists_mem_eq_sup S hne id
  have hEq : matchingNum G = q := by
    unfold matchingNum
    simpa [S] using hqmax
  rw [hEq]
  exact (Finset.mem_filter.mp hqS).2

lemma not_hasMatchingOfSize_succ_matchingNum {N : ℕ} (G : SimpleGraph (Fin N)) :
    ¬ HasMatchingOfSize G (matchingNum G + 1) := by
  intro h
  have := le_matchingNum_of_hasMatchingOfSize h
  omega

lemma hasMatchingOfSize_of_le {N q₁ q₂ : ℕ} {G : SimpleGraph (Fin N)}
    (hle : q₁ ≤ q₂) (h : HasMatchingOfSize G q₂) : HasMatchingOfSize G q₁ := by
  classical
  obtain ⟨M, hMG, hMdeg, hMcard⟩ := h
  have hcard : q₁ ≤ M.edgeFinset.card := by
    rw [← Set.ncard_coe_finset, M.coe_edgeFinset, hMcard]; exact hle
  obtain ⟨E', hE'sub, hE'card⟩ := Finset.exists_subset_card_eq hcard
  let M' : SimpleGraph (Fin N) := SimpleGraph.fromEdgeSet (E' : Set (Sym2 (Fin N)))
  have hM'_adj : ∀ u v : Fin N, M'.Adj u v ↔ s(u, v) ∈ E' := by
    intro u v; simp only [M', fromEdgeSet_adj, Finset.mem_coe]
    exact ⟨fun h => h.1, fun h => ⟨h, M.ne_of_adj (mem_edgeFinset.mp (hE'sub h))⟩⟩
  have hM'le : M' ≤ M := fun u v h => mem_edgeFinset.mp (hE'sub ((hM'_adj u v).mp h))
  refine ⟨M', le_trans hM'le hMG, fun v => ?_, ?_⟩
  · exact le_trans (Finset.card_le_card (fun w hw => by
      rw [mem_neighborFinset] at hw ⊢; exact hM'le hw)) (hMdeg v)
  · have heq : M'.edgeSet = (E' : Set (Sym2 (Fin N))) := by
      ext e; induction e using Sym2.ind with | _ u v => rw [mem_edgeSet, Finset.mem_coe, hM'_adj]
    rw [heq, Set.ncard_coe_finset, hE'card]

lemma matchingNum_mono {N : ℕ} {H G : SimpleGraph (Fin N)} (hHG : H ≤ G) :
    matchingNum H ≤ matchingNum G := by
  obtain ⟨M, hMH, hMdeg, hMcard⟩ := hasMatchingOfSize_matchingNum H
  exact le_matchingNum_of_hasMatchingOfSize ⟨M, le_trans hMH hHG, hMdeg, hMcard⟩

lemma matchingNum_deleteVertexEdges_le {N : ℕ} (G : SimpleGraph (Fin N)) (v : Fin N) :
    matchingNum (deleteVertexEdges G v) ≤ matchingNum G :=
  matchingNum_mono (deleteVertexEdges_le G v)

/-- Deleting a single vertex drops the matching number by at most 1. -/
lemma matchingNum_le_deleteVertexEdges_succ {N : ℕ} (G : SimpleGraph (Fin N)) (v : Fin N) :
    matchingNum G ≤ matchingNum (deleteVertexEdges G v) + 1 := by
  classical
  obtain ⟨M, hMG, hMdeg, hMcard⟩ := hasMatchingOfSize_matchingNum G
  let M' := deleteVertexEdges M v
  have hM'le : M' ≤ deleteVertexEdges G v := fun a b ⟨hab, ha, hb⟩ => ⟨hMG hab, ha, hb⟩
  have hM'deg : ∀ [DecidableRel M'.Adj] (w : Fin N), M'.degree w ≤ 1 := by
    intro _ w
    exact le_trans (Finset.card_le_card (fun z hz => by
      rw [mem_neighborFinset] at hz ⊢; exact hz.1)) (hMdeg w)
  have hpart : M.edgeSet.ncard = M.degree v + M'.edgeSet.ncard := edgeSet_ncard_eq_degree_add_deleteVertexEdges M v
  have hv_le := hMdeg v
  have hM'_ge : matchingNum G - 1 ≤ M'.edgeSet.ncard := by omega
  have hhas : HasMatchingOfSize (deleteVertexEdges G v) (matchingNum G - 1) :=
    hasMatchingOfSize_of_le hM'_ge ⟨M', hM'le, hM'deg, rfl⟩
  have hle := le_matchingNum_of_hasMatchingOfSize hhas
  omega

/-! ### 2. Full Tutte–Berge Formula (`exists_tutte_berge_barrier`) -/

/-- Easy direction of Tutte–Berge for `matchingNum G`. -/
theorem tutte_berge_upper_bound {N : ℕ} (G : SimpleGraph (Fin N)) (U : Finset (Fin N)) :
    2 * matchingNum G + oddCompCount G U ≤ N + U.card := by
  classical
  obtain ⟨M, hMG, hMdeg, hMcard⟩ := hasMatchingOfSize_matchingNum G
  have h := matching_card_add_oddCompCount_le G M hMG hMdeg U
  omega

set_option maxHeartbeats 600000 in
/-- **Full Tutte–Berge Formula (from `SimpleGraph.tutte`)**:
For EVERY finite graph `G : SimpleGraph (Fin N)`, there exists a barrier `A : Finset (Fin N)`
achieving equality in the Tutte–Berge bound:
$$2 \cdot \nu(G) + o(G - A) = N + |A|.$$ -/
theorem exists_tutte_berge_barrier {N : ℕ} (G : SimpleGraph (Fin N)) :
    ∃ A : Finset (Fin N), 2 * matchingNum G + oddCompCount G A = N + A.card := by
  classical
  set q := matchingNum G
  have hhas : HasMatchingOfSize G q := hasMatchingOfSize_matchingNum G
  have hno : ¬ HasMatchingOfSize G (q + 1) := not_hasMatchingOfSize_succ_matchingNum G
  obtain ⟨M₀, hM₀le, hM₀deg, hM₀card⟩ := hhas
  have h2q_le : 2 * q ≤ N := by rw [← hM₀card]; exact matching_twice_card_le M₀ hM₀deg
  set k := N - 2 * q
  by_cases hk0 : k = 0
  · refine ⟨∅, ?_⟩
    have hle := tutte_berge_upper_bound G ∅
    simp only [Finset.card_empty, add_zero] at hle ⊢
    omega
  by_cases hk1 : k = 1
  · refine ⟨∅, ?_⟩
    have hle := tutte_berge_upper_bound G ∅
    have hpar := oddCompCount_parity G ∅
    rw [Finset.card_empty, add_zero] at hle hpar
    rw [Fintype.card_fin] at hpar
    simp only [Finset.card_empty, add_zero]
    omega
  -- Main case: `k = N - 2 * q ≥ 2`. Add `k - 2` universal vertices and apply `SimpleGraph.tutte`!
  have hk2 : 2 ≤ k := by omega
  let V' := Fin N ⊕ Fin (k - 2)
  let G' : SimpleGraph V' :=
    { Adj := fun x y => match x, y with
        | .inl u, .inl v => G.Adj u v
        | .inl _, .inr _ => True
        | .inr _, .inl _ => True
        | .inr i, .inr j => i ≠ j
      symm := ⟨by
        rintro (u | i) (v | j) h
        · exact h.symm
        · trivial
        · trivial
        · exact h.symm⟩
      loopless := ⟨by
        rintro (u | i) h
        · exact G.loopless.irrefl u h
        · exact h rfl⟩ }
  have hnoPM : ∀ M : G'.Subgraph, ¬ M.IsPerfectMatching := by
    intro M hM
    let M_G : SimpleGraph (Fin N) :=
      { Adj := fun u v => M.Adj (.inl u) (.inl v)
        symm := ⟨fun _ _ h => h.symm⟩
        loopless := ⟨fun u h => M.loopless.irrefl _ h⟩ }
    have hMG_le : M_G ≤ G := fun u v h => by
      have := M.adj_sub h; simpa [G'] using this
    have hMG_deg : ∀ v : Fin N, M_G.degree v ≤ 1 := by
      intro v
      rw [← M_G.card_neighborFinset_eq_degree v]
      by_contra hgt; push Not at hgt
      obtain ⟨w₁, hw₁, w₂, hw₂, hne⟩ := Finset.one_lt_card.mp hgt
      rw [mem_neighborFinset] at hw₁ hw₂
      obtain ⟨y, _, hyuniq⟩ := hM.1 (hM.2 (.inl v))
      have h1 : Sum.inl w₁ = y := hyuniq _ hw₁
      have h2 : Sum.inl w₂ = y := hyuniq _ hw₂
      exact hne (Sum.inl.inj (h1.trans h2.symm))
    let Cross : Finset (Fin N) := Finset.univ.filter (fun u => ∃ i : Fin (k - 2), M.Adj (.inl u) (.inr i))
    have hCross_le : Cross.card ≤ k - 2 := by
      have hch : ∀ u : {u : Fin N // u ∈ Cross}, ∃ i : Fin (k - 2), M.Adj (.inl u.1) (.inr i) :=
        fun u => (Finset.mem_filter.mp u.2).2
      choose f hf using hch
      have hf_inj : Function.Injective f := by
        intro u₁ u₂ heq
        obtain ⟨y, _, hyuniq⟩ := hM.1 (hM.2 (.inr (f u₁)))
        have h1 : Sum.inl u₁.1 = y := hyuniq _ (hf u₁).symm
        have h2 : Sum.inl u₂.1 = y := hyuniq _ (heq ▸ (hf u₂).symm)
        exact Subtype.ext (Sum.inl.inj (h1.trans h2.symm))
      calc Cross.card = Fintype.card {u : Fin N // u ∈ Cross} := (Fintype.card_coe _).symm
        _ = (Finset.univ.image f).card := by rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ]
        _ ≤ (Finset.univ : Finset (Fin (k - 2))).card := Finset.card_le_card (Finset.subset_univ _)
        _ = k - 2 := by simp
    have hdeg_in : ∀ u : Fin N, u ∉ Cross → M_G.degree u = 1 := by
      intro u hu
      obtain ⟨y, hy, _⟩ := hM.1 (hM.2 (.inl u))
      cases y with
      | inr i => exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hy⟩) hu
      | inl w =>
        have h1 : 1 ≤ M_G.degree u := by
          rw [← M_G.card_neighborFinset_eq_degree u]
          exact Finset.card_pos.mpr ⟨w, (mem_neighborFinset _ _ _).mpr hy⟩
        have h2 := hMG_deg u
        omega
    have hMG_card_ge : q + 1 ≤ M_G.edgeSet.ncard := by
      have hhand : 2 * M_G.edgeSet.ncard = ∑ u : Fin N, M_G.degree u := by
        rw [M_G.sum_degrees_eq_twice_card_edges, ← Set.ncard_coe_finset, M_G.coe_edgeFinset]
      have hsum : (Finset.univ \ Cross).card ≤ ∑ u : Fin N, M_G.degree u := by
        calc (Finset.univ \ Cross).card = ∑ _u ∈ Finset.univ \ Cross, 1 := by simp
          _ = ∑ u ∈ Finset.univ \ Cross, M_G.degree u :=
              Finset.sum_congr rfl (fun u hu => (hdeg_in u (Finset.mem_sdiff.mp hu).2).symm)
          _ ≤ ∑ u : Fin N, M_G.degree u := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      have hcard_diff : (Finset.univ \ Cross).card + Cross.card = N := by
        rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    exact hno (hasMatchingOfSize_of_le hMG_card_ge ⟨M_G, hMG_le, fun v => by convert hMG_deg v, rfl⟩)
  have hexViol : ∃ W : Set V', G'.IsTutteViolator W := by
    by_contra hall; push Not at hall
    obtain ⟨M, hM⟩ := SimpleGraph.tutte.mpr hall
    exact hnoPM M hM
  obtain ⟨W, hW⟩ := hexViol
  let Wf : Finset V' := W.toFinset
  have hWf_viol : Wf.card < oddCompCount G' Wf := by
    unfold SimpleGraph.IsTutteViolator at hW
    unfold oddCompCount
    have hWf_coe : (Wf : Set V') = W := Set.coe_toFinset W
    rw [hWf_coe]
    rwa [Set.ncard_eq_toFinset_card'] at hW
  have hall_inr : ∀ i : Fin (k - 2), Sum.inr i ∈ Wf := by
    intro i
    by_contra hnot
    let Γ := ((⊤ : G'.Subgraph).deleteVerts (Wf : Set V')).coe
    let x₀ : ((⊤ : G'.Subgraph).deleteVerts (Wf : Set V')).verts := ⟨.inr i, by simp [hnot]⟩
    have hconn : ∀ y : ((⊤ : G'.Subgraph).deleteVerts (Wf : Set V')).verts,
        Γ.connectedComponentMk y = Γ.connectedComponentMk x₀ := by
      intro y
      by_cases heq : y = x₀
      · rw [heq]
      · rw [ConnectedComponent.eq]
        apply Adj.reachable
        have hadj : G'.Adj y.1 (.inr i) := by
          cases hy1 : y.1 with
          | inl u => trivial
          | inr j => intro hEq; apply heq; apply Subtype.ext; rw [hy1, hEq]
        exact ⟨y.2, x₀.2, hadj⟩
    have hodd_le1 : oddCompCount G' Wf ≤ 1 := by
      unfold oddCompCount
      have hsub : Γ.oddComponents ⊆ {Γ.connectedComponentMk x₀} := by
        intro C _; obtain ⟨y, rfl⟩ := C.exists_rep; exact Set.mem_singleton_iff.mpr (hconn y)
      exact le_trans (Set.ncard_le_ncard hsub (Set.finite_singleton _)) (by simp)
    have hWf_empty : Wf = ∅ := Finset.card_eq_zero.mp (by omega)
    have hpar := oddCompCount_parity G' Wf
    rw [hWf_empty] at hpar hWf_viol hodd_le1
    rw [Finset.card_empty, add_zero] at hpar
    rw [Finset.card_empty] at hWf_viol
    have hcardV' : Fintype.card V' = N + (k - 2) := by simp [V']
    rw [hcardV'] at hpar
    omega
  let A : Finset (Fin N) := Finset.univ.filter (fun u => Sum.inl u ∈ Wf)
  have hWf_card : Wf.card = A.card + (k - 2) := by
    have heq : Wf = A.image Sum.inl ∪ (Finset.univ : Finset (Fin (k - 2))).image Sum.inr := by
      ext x; cases x with
      | inl u =>
        simp only [A, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and, reduceCtorEq]
        exact ⟨fun h => Or.inl ⟨u, h, rfl⟩,
          fun h => h.elim (fun ⟨_, ha, he⟩ => Sum.inl.inj he ▸ ha) (fun ⟨_, he⟩ => False.elim he)⟩
      | inr i => simp [hall_inr i]
    have hdisj : Disjoint (A.image Sum.inl) ((Finset.univ : Finset (Fin (k - 2))).image Sum.inr) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; cases h
    rw [heq, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
  have hodd_iso : oddCompCount G' Wf = oddCompCount G A := by
    unfold oddCompCount
    let Γ₁ := ((⊤ : G'.Subgraph).deleteVerts (Wf : Set V')).coe
    let Γ₂ := ((⊤ : G.Subgraph).deleteVerts (A : Set (Fin N))).coe
    let eV : ((⊤ : G'.Subgraph).deleteVerts (Wf : Set V')).verts ≃
        ((⊤ : G.Subgraph).deleteVerts (A : Set (Fin N))).verts :=
      { toFun := fun x =>
          match hx : x.1 with
          | .inl u => ⟨u, by
              have := x.2; simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top,
                Set.mem_sdiff, Set.mem_univ, Finset.mem_coe, true_and, hx] at this ⊢
              simpa [A] using this⟩
          | .inr i => absurd (hall_inr i) (by
              have := x.2; simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top,
                Set.mem_sdiff, Set.mem_univ, Finset.mem_coe, true_and, hx] at this; exact this)
        invFun := fun u => ⟨.inl u.1, by
          have := u.2; simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top,
            Set.mem_sdiff, Set.mem_univ, Finset.mem_coe, true_and] at this ⊢
          simpa [A] using this⟩
        left_inv := fun ⟨x, hx⟩ => by
          cases x with
          | inl u => rfl
          | inr i =>
            exfalso; simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top,
              Set.mem_sdiff, Set.mem_univ, Finset.mem_coe, true_and] at hx
            exact hx (hall_inr i)
        right_inv := fun ⟨_, _⟩ => rfl }
    let iso : Γ₁ ≃g Γ₂ :=
      { toEquiv := eV
        map_rel_iff' := by
          rintro ⟨xa, hxa⟩ ⟨xb, hxb⟩
          cases xa with
          | inr i =>
            exfalso; simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top,
              Set.mem_sdiff, Set.mem_univ, Finset.mem_coe, true_and] at hxa
            exact hxa (hall_inr i)
          | inl u =>
            cases xb with
            | inr j =>
              exfalso; simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top,
                Set.mem_sdiff, Set.mem_univ, Finset.mem_coe, true_and] at hxb
              exact hxb (hall_inr j)
            | inl v =>
              simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff,
                Set.mem_univ, Finset.mem_coe, true_and] at hxa hxb
              simp [Γ₁, Γ₂, eV, hxa, hxb, A, G'] }
    exact oddComponents_ncard_eq_of_iso iso
  have hA_ge : A.card + k ≤ oddCompCount G A := by
    have hpar := oddCompCount_parity G A
    rw [Fintype.card_fin] at hpar
    omega
  have hA_le := tutte_berge_upper_bound G A
  exact ⟨A, by omega⟩

/-! ### 3. Gallai–Edmonds Partition (`gallaiD`, `gallaiA`, `gallaiC`) & Barrier Structure -/

/-- `gallaiD G`: vertices whose deletion does not decrease the matching number (`ν(G - v) = ν(G)`). -/
noncomputable def gallaiD {N : ℕ} (G : SimpleGraph (Fin N)) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter (fun v => matchingNum (deleteVertexEdges G v) = matchingNum G)

/-- `gallaiA G`: neighbors of `gallaiD G` outside `gallaiD G`. -/
noncomputable def gallaiA {N : ℕ} (G : SimpleGraph (Fin N)) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter (fun v => v ∉ gallaiD G ∧ ∃ u ∈ gallaiD G, G.Adj u v)

/-- `gallaiC G`: remaining vertices `V \ (D(G) ∪ A(G))`. -/
noncomputable def gallaiC {N : ℕ} (G : SimpleGraph (Fin N)) : Finset (Fin N) := by
  classical
  exact Finset.univ \ (gallaiD G ∪ gallaiA G)

/-- Helper: isolating a vertex `u ∈ A` increases `oddCompCount` by at least 1 when `u` is removed from `A`. -/
lemma oddCompCount_deleteVertexEdges_erase_ge {N : ℕ} (G : SimpleGraph (Fin N))
    (A : Finset (Fin N)) (u : Fin N) (hu : u ∈ A) :
    oddCompCount G A + 1 ≤ oddCompCount (deleteVertexEdges G u) (A.erase u) := by
  classical
  let H := ((⊤ : G.Subgraph).deleteVerts (A : Set (Fin N))).coe
  let H' := ((⊤ : (deleteVertexEdges G u).Subgraph).deleteVerts ((A.erase u : Finset _) : Set _)).coe
  let incl : H →g H' :=
    { toFun a := ⟨a.val, by
        have ha : a.val ∉ A := a.property.2
        simp [ha]⟩
      map_rel' := by
        intro a b adj
        exact ⟨⟨trivial, fun h => a.2.2 (Finset.mem_erase.mp h).2⟩,
          ⟨trivial, fun h => b.2.2 (Finset.mem_erase.mp h).2⟩, adj.2.2,
          fun eq => a.property.2 (eq ▸ hu), fun eq => b.property.2 (eq ▸ hu)⟩ }
  have inj : Function.Injective incl := fun _ _ eq => Subtype.ext (congrArg (fun z : ((⊤ : (deleteVertexEdges G u).Subgraph).deleteVerts ((A.erase u : Finset _) : Set _)).verts => z.val) eq)
  have bound := oddComponents_ncard_le_add_exceptions incl inj ∅ (by
    intro C _ a b ha adj
    have outside : b.val ∉ A := fun hb => b.property.2
      (Finset.mem_erase.mpr ⟨adj.2.2.2.2, hb⟩)
    let z : ((⊤ : G.Subgraph).deleteVerts (A : Set _)).verts := ⟨b.val, by simp [outside]⟩
    exact ⟨z, C.mem_supp_of_adj_mem_supp ha ⟨a.property, z.property, adj.2.2.1⟩, Subtype.ext rfl⟩)
  change oddCompCount G A ≤ oddCompCount (deleteVertexEdges G u) (A.erase u) + 0 at bound
  have before := oddCompCount_parity G A
  have after := oddCompCount_parity (deleteVertexEdges G u) (A.erase u)
  have erased := Finset.card_erase_of_mem hu
  have positive := Finset.card_pos.mpr ⟨u, hu⟩
  omega

/-- **Gallai–Edmonds Barrier Theorem**:
Every Tutte–Berge barrier `A` is disjoint from `gallaiD G`. Equivalently, every vertex `u ∈ A`
strictly decreases the matching number: `matchingNum (deleteVertexEdges G u) = matchingNum G - 1`. -/
theorem tutte_berge_barrier_disjoint_gallaiD {N : ℕ} (G : SimpleGraph (Fin N))
    (A : Finset (Fin N)) (hA : 2 * matchingNum G + oddCompCount G A = N + A.card) :
    Disjoint A (gallaiD G) := by
  classical
  rw [Finset.disjoint_left]
  intro u huA huD
  have hEq : matchingNum (deleteVertexEdges G u) = matchingNum G := by
    unfold gallaiD at huD; exact (Finset.mem_filter.mp huD).2
  have hle := tutte_berge_upper_bound (deleteVertexEdges G u) (A.erase u)
  have hodd := oddCompCount_deleteVertexEdges_erase_ge G A u huA
  have hcard : (A.erase u).card + 1 = A.card := by
    have := Finset.card_erase_of_mem huA
    have hpos : 1 ≤ A.card := Finset.card_pos.mpr ⟨u, huA⟩
    omega
  omega

/-- Every vertex `u` in a Tutte–Berge barrier `A` satisfies `ν(G - u) + 1 = ν(G)`. -/
theorem matchingNum_deleteVertexEdges_of_mem_barrier {N : ℕ} (G : SimpleGraph (Fin N))
    (A : Finset (Fin N)) (hA : 2 * matchingNum G + oddCompCount G A = N + A.card)
    (u : Fin N) (hu : u ∈ A) :
    matchingNum (deleteVertexEdges G u) + 1 = matchingNum G := by
  classical
  have hnotD : u ∉ gallaiD G := Finset.disjoint_left.mp (tutte_berge_barrier_disjoint_gallaiD G A hA) hu
  have hne : matchingNum (deleteVertexEdges G u) ≠ matchingNum G := by
    intro hEq; apply hnotD; unfold gallaiD; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq⟩
  have hle1 := matchingNum_deleteVertexEdges_le G u
  have hle2 := matchingNum_le_deleteVertexEdges_succ G u
  omega

open Classical in
/-- **Tutte–Berge Component Matching Sum**:
For any Tutte–Berge barrier `A`, letting `G_A = (⊤.deleteVerts A).coe`,
$$\sum_{C \in \mathrm{Comp}(G_A)} \lfloor |C| / 2 \rfloor + |A| = \nu(G).$$ -/
theorem tutte_berge_component_sum {N : ℕ} (G : SimpleGraph (Fin N))
    (A : Finset (Fin N)) (hA : 2 * matchingNum G + oddCompCount G A = N + A.card) :
    (∑ C : ((⊤ : G.Subgraph).deleteVerts (A : Set (Fin N))).coe.ConnectedComponent,
      C.supp.ncard / 2) + A.card = matchingNum G := by
  have paired := twice_component_half_sum_add_odd G A
  have size : A.card ≤ N := by simpa using Finset.card_le_univ A
  omega

end Erdos561
