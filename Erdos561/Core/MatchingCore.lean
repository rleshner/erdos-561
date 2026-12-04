module

public import Erdos561.Core.LovaszConverse

@[expose] public section

/-!
# Core Matching, Sub-Critical Coloring, and Tutte–Berge Upper Bound Helpers

Extracted from `TwoVsAnyHelpers` to decouple `GallaiEdmonds` and the general
`s × t` engine from standalone exact-case modules.
-/

namespace Erdos561

open SimpleGraph Finset

/-! ### 1. Sub-Critical Degree `(α, β)`-Coloring (No Vizing Needed!) -/

/-- Any graph `G` with `Δ(G) < α + β` (`α, β ≥ 1`) admits an `(α, β)`-edge-coloring.
Proved directly from `lovasz_ab_factor_criterion` and `lovaszA_ineq`. -/
theorem hasABColoring_of_deg_lt {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (α β : ℕ) (hα : 1 ≤ α) (hβ : 1 ≤ β)
    (hdeg : ∀ v : Fin N, G.degree v < α + β) :
    HasABColoring G α β := by
  by_contra hno
  obtain ⟨S, T, Cs, hST, _, hCs_ne, _, _, hCs_deg, hviol⟩ :=
    lovasz_ab_factor_criterion N G α β hα hβ (fun v => le_of_lt (hdeg v)) hno
  have hCs_empty : Cs = ∅ := by
    by_contra hne
    obtain ⟨C, hC⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    obtain ⟨v, hv⟩ := hCs_ne C hC
    have h1 := hCs_deg C hC v hv
    have h2 := hdeg v
    omega
  have hA := lovaszA_ineq G α β (fun v => le_of_lt (hdeg v)) S T hST
  have h0 : (0 : ℤ) ≤ ((α + β : ℕ) : ℤ) * lovaszA G α β S T := by
    have hα0 : (0 : ℤ) ≤ (α : ℤ) * (crossEdges G S (Finset.univ \ (S ∪ T))).card := by positivity
    have hβ0 : (0 : ℤ) ≤ (β : ℤ) * (crossEdges G T (Finset.univ \ (S ∪ T))).card := by positivity
    linarith
  have hDpos : (0 : ℤ) < ((α + β : ℕ) : ℤ) := by omega
  have hAnonneg : (0 : ℤ) ≤ lovaszA G α β S T := by nlinarith
  rw [hCs_empty, Finset.card_empty] at hviol
  omega

open scoped Classical in
/-- A strict bound by the sum of the two degree caps gives a coloring, including zero caps. -/
theorem hasABColoring_of_deg_lt_add {N : ℕ} {H : SimpleGraph (Fin N)} {α β : ℕ}
    (hdeg : ∀ v : Fin N, H.degree v < α + β) : HasABColoring H α β := by
  by_cases hα : α = 0
  · subst α
    exact hasABColoring_left_zero H β (fun v => by have := hdeg v; omega)
  by_cases hβ : β = 0
  · subst β
    exact hasABColoring_right_zero H α (fun v => by have := hdeg v; omega)
  exact hasABColoring_of_deg_lt H α β (by omega) (by omega) hdeg

/-! ### 2. Matching Number & Gallai Factor-Criticality via `SimpleGraph.tutte` -/

/-- `HasMatchingOfSize G q` means `G` contains a matching `M ≤ G` of exact cardinality `q`. -/
def HasMatchingOfSize {N : ℕ} (G : SimpleGraph (Fin N)) (q : ℕ) : Prop :=
  ∃ M : SimpleGraph (Fin N), M ≤ G ∧
    (∀ [DecidableRel M.Adj] (v : Fin N), M.degree v ≤ 1) ∧
    M.edgeSet.ncard = q

/-- Any matching `M` on `Fin N` has `2 * e(M) ≤ N`. -/
lemma matching_twice_card_le {N : ℕ} (M : SimpleGraph (Fin N)) [DecidableRel M.Adj]
    (hM : ∀ v : Fin N, M.degree v ≤ 1) :
    2 * M.edgeSet.ncard ≤ N := by
  have hhand : ∑ v : Fin N, M.degree v = 2 * M.edgeSet.ncard := by
    rw [M.sum_degrees_eq_twice_card_edges, ← Set.ncard_coe_finset, M.coe_edgeFinset]
  have hle : ∑ v : Fin N, M.degree v ≤ ∑ _v : Fin N, 1 := Finset.sum_le_sum (fun v _ => hM v)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hle
  omega

/-- Matching edges that meet a cover cost at most one per cover vertex.
Each remaining component supplies at most half its vertices in matching edges. -/
lemma matching_card_le_cover_add_components {N : ℕ} (G M : SimpleGraph (Fin N)) [DecidableRel M.Adj]
    (hMG : M ≤ G) (hM : ∀ v, M.degree v ≤ 1) (A U : Finset (Fin N))
    (S : Finset ((⊤ : G.Subgraph).deleteVerts (A : Set _)).coe.ConnectedComponent)
    (covered : ∀ u v, M.Adj u v → u ∈ U ∨ v ∈ U ∨
      ∃ (hu : u ∉ A) (_hv : v ∉ A),
        ((⊤ : G.Subgraph).deleteVerts (A : Set _)).coe.connectedComponentMk ⟨u, ⟨trivial, hu⟩⟩ ∈ S) :
    M.edgeSet.ncard ≤ U.card + ∑ C ∈ S, C.supp.ncard / 2 := by
  classical
  let H := ((⊤ : G.Subgraph).deleteVerts (A : Set _)).coe
  let project (C : H.ConnectedComponent) : C.supp ↪ Fin N :=
    (Function.Embedding.subtype (· ∈ C.supp)).trans (Function.Embedding.subtype _)
  let inside (C : H.ConnectedComponent) := M.comap (project C)
  let edges (C : H.ConnectedComponent) := (inside C).edgeFinset.map (project C).sym2Map
  have cover : M.edgeFinset ⊆ U.biUnion (fun u => M.incidenceFinset u) ∪ S.biUnion edges := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have adj := mem_edgeFinset.mp he
      rcases covered u v adj with hu | hv | ⟨hu, hv, hC⟩
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨u, hu,
          (M.mem_incidenceFinset ..).mpr ⟨adj, Sym2.mem_mk_left ..⟩⟩)
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨v, hv,
          (M.mem_incidenceFinset ..).mpr ⟨adj, Sym2.mem_mk_right ..⟩⟩)
      · let x : ((⊤ : G.Subgraph).deleteVerts (A : Set _)).verts := ⟨u, ⟨trivial, hu⟩⟩
        let y : ((⊤ : G.Subgraph).deleteVerts (A : Set _)).verts := ⟨v, ⟨trivial, hv⟩⟩
        let C := H.connectedComponentMk x
        have hy : y ∈ C.supp := C.mem_supp_of_adj_mem_supp (u := x) rfl ⟨x.2, y.2, hMG adj⟩
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨C, hC, Finset.mem_map.mpr
          ⟨s(⟨x, rfl⟩, ⟨y, hy⟩), mem_edgeFinset.mpr adj, rfl⟩⟩)
  have cover_count : (U.biUnion (fun u => M.incidenceFinset u)).card ≤ U.card := calc
    _ ≤ ∑ u ∈ U, (M.incidenceFinset u).card := Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ U, 1 := Finset.sum_le_sum (fun u _ => (M.card_incidenceFinset_eq_degree u) ▸ hM u)
    _ = U.card := by simp
  have inside_count (C : H.ConnectedComponent) : (edges C).card ≤ C.supp.ncard / 2 := by
    have deg (x : C.supp) : (inside C).degree x ≤ 1 := by
      rw [← card_neighborFinset_eq_degree, Finset.card_le_one]
      intro a ha b hb
      apply (project C).injective
      apply Finset.card_le_one.mp ((M.card_neighborFinset_eq_degree (project C x)) ▸ hM _)
      · exact (mem_neighborFinset ..).mpr ((mem_neighborFinset (inside C) x a).mp ha)
      · exact (mem_neighborFinset ..).mpr ((mem_neighborFinset (inside C) x b).mp hb)
    have hand := (inside C).sum_degrees_eq_twice_card_edges
    have bound : ∑ x : C.supp, (inside C).degree x ≤ C.supp.ncard := calc
      _ ≤ ∑ _x : C.supp, 1 := Finset.sum_le_sum (fun x _ => deg x)
      _ = _ := by rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]; simp
    simp only [edges, Finset.card_map]
    omega
  rw [← M.coe_edgeFinset, Set.ncard_coe_finset]
  exact (Finset.card_le_card cover).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add cover_count (Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun C _ => inside_count C)))))

open Classical in
/-- Pairing vertices within each component leaves one vertex for each odd component. -/
lemma twice_component_half_sum_add_odd {N : ℕ} (G : SimpleGraph (Fin N)) (U : Finset (Fin N)) :
    2 * (∑ C : ((⊤ : G.Subgraph).deleteVerts (U : Set _)).coe.ConnectedComponent, C.supp.ncard / 2)
      + oddCompCount G U = N - U.card := by
  classical
  let H := ((⊤ : G.Subgraph).deleteVerts (U : Set _)).coe
  have total : ∑ C : H.ConnectedComponent, C.supp.ncard = N - U.card := by
    have partition : (Finset.univ : Finset H.ConnectedComponent).biUnion (fun C => C.supp.toFinset) =
        Finset.univ := by ext v; simp [ConnectedComponent.mem_supp_iff]
    have count := congrArg Finset.card partition
    rw [Finset.card_biUnion (fun A _ B _ ne => Set.disjoint_toFinset.mpr
      (pairwise_disjoint_supp_connectedComponent H ne)), Finset.card_univ] at count
    simp only [← Set.ncard_eq_toFinset_card'] at count
    rw [count, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    change (Set.univ \ (U : Set (Fin N))).ncard = _
    rw [Set.ncard_sdiff (Set.subset_univ _) (Set.toFinite _), Set.ncard_univ, Nat.card_fin,
      Set.ncard_coe_finset]
  have odd_count : ∑ C : H.ConnectedComponent, (if Odd C.supp.ncard then 1 else 0) = oddCompCount G U := by
    unfold oddCompCount
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one, Set.ncard_eq_toFinset_card']
    congr 1; ext C; simp [SimpleGraph.oddComponents]
  rw [← odd_count, Finset.mul_sum, ← Finset.sum_add_distrib, ← total]
  exact Finset.sum_congr rfl (fun C _ => by split_ifs <;> simp_all only [Nat.odd_iff] <;> omega)

/-- **Tutte–Berge Upper Bound (Easy Direction)**:
For any subset `U : Finset (Fin N)` and any matching `M ≤ G`,
`2 * e(M) + oddCompCount G U ≤ N + U.card`. -/
lemma matching_card_add_oddCompCount_le {N : ℕ} (G M : SimpleGraph (Fin N)) [DecidableRel M.Adj]
    (hMG : M ≤ G) (hM : ∀ v : Fin N, M.degree v ≤ 1) (U : Finset (Fin N)) :
    2 * M.edgeSet.ncard + oddCompCount G U ≤ N + U.card := by
  classical
  have cover := matching_card_le_cover_add_components G M hMG hM U U Finset.univ (by
    intro u v _
    by_cases hu : u ∈ U
    · exact Or.inl hu
    by_cases hv : v ∈ U
    · exact Or.inr (Or.inl hv)
    exact Or.inr (Or.inr ⟨hu, hv, Finset.mem_univ _⟩))
  have paired := twice_component_half_sum_add_odd G U
  have size : U.card ≤ N := by simpa using Finset.card_le_univ U
  omega

/-- Helper: isomorphic finite graphs have the same number of odd connected components. -/
lemma oddComponents_ncard_eq_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (iso : G₁ ≃g G₂) :
    G₁.oddComponents.ncard = G₂.oddComponents.ncard := by
  classical
  have card (C : G₁.ConnectedComponent) : C.supp.ncard =
      (iso.connectedComponentEquiv C).supp.ncard := by
    simpa only [← Nat.card_coe_set_eq] using Nat.card_congr (ConnectedComponent.isoEquivSupp iso C)
  exact Set.ncard_congr (fun C _ => iso.connectedComponentEquiv C)
    (fun C h => (card C ▸ h : Odd (iso.connectedComponentEquiv C).supp.ncard))
    (fun _ _ _ _ h => iso.connectedComponentEquiv.injective h) (by
      intro C hC
      obtain ⟨B, rfl⟩ := iso.connectedComponentEquiv.surjective C
      refine ⟨B, ?_, rfl⟩
      change Odd B.supp.ncard
      rw [card B]
      exact hC)

end Erdos561
