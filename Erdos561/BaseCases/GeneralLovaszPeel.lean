module

public import Erdos561.BaseCases.GeneralLovaszParity

@[expose] public section

/-!
# General $s \times t$ Lovász Peeling & Star-Enhanced Obstruction Theorems

This module proves three independent, universal $s \times t$ theorems building on
`Erdos561.GeneralLovaszParity`:

1. **Monotonicity of Odd $D$-Regular Components & $(p + q - 2)$-Step Even-$D$ Case A0/A1 Bounds**
   (`oddDRegComp_mono_subgraph`, `multi_lovasz_even_D_caseA0`, `even_D_caseA1_bound`):
   If `G' ≤ G` and `Δ(G) ≤ D`, any `D`-regular odd-order component of `G'` is already a
   `D`-regular odd-order component of `G`. Hence when `G` has no `IsOddDRegComp G D` component,
   deleting `p + q - 2` degree-`D` vertices preserves both non-colorability and absence of odd
   `D`-regular components, giving
   $$2(p + q - 2) D + k(D(D + 1) + 2) \le 2 e(G).$$

2. **General $k$-Vertex-Peel Capacity = $k$**
   (`compSubgraph_deleteVerts_no_oddDRegComp`, `compSubgraph_deleteVerts_edges_le`,
    `exists_peel_coloring_of_oddDRegComp`, `even_D_peel_strategy1_contradiction`):
   Deleting any nonempty `k`-vertex subset `U` from an odd `D`-regular connected component `C`
   destroys all `D`-regular components and leaves `2 e(C - U) ≤ D |C| - 2 k D + k min(k - 1, D)`.
   Whenever this falls below the Case A threshold (or for all `|C|` when `α = β`), `C - U` is
   `(α, β)`-colorable; coloring `U`'s incident edges monochromatically gives **0** top stars on
   one side and at most **`k`** vertex-disjoint top stars on the other.

3. **Star-Enhanced Strategy 2** (`even_D_star_strategy2_contradiction`):
   When `IsoC \ I` cannot hold `q` top Blue stars and `I` alone cannot hold Red `F(s, n)`,
   either `Δ(H) ≤ m 0 - 1` (so coloring all of `H` Blue closes immediately) or `H` contains a
   vertex of degree `≥ m 0`, whose star saves `m 0 - 1` vertices over the naive `2 * eHR` bound
   when moving `eHR ≥ m 0` edges of `H` to Red.
-/

namespace Erdos561

open SimpleGraph Finset

section GeneralLovaszPeel
open Classical

/-! ### Part 1: Monotonicity of `IsOddDRegComp` & Case A0/A1 Bounds -/

/-- **Monotonicity of `IsOddDRegComp` under Subgraphing**:
If `G' ≤ G`, `∀ v, G.degree v ≤ D`, and `K` is a `D`-regular odd-order connected component of `G'`,
then `G` itself has a `D`-regular odd-order connected component (with the exact same vertex set). -/
theorem oddDRegComp_mono_subgraph {N : ℕ} (G' G : SimpleGraph (Fin N))
    [DecidableRel G'.Adj] [DecidableRel G.Adj] (D : ℕ)
    (hle : G' ≤ G) (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    (K : G'.ConnectedComponent) (hK : IsOddDRegComp G' D K) :
    ∃ C : G.ConnectedComponent, C.supp = K.supp ∧ IsOddDRegComp G D C := by
  obtain ⟨v, hv⟩ := K.exists_rep
  have hvK : v ∈ K.supp := by rw [ConnectedComponent.mem_supp_iff]; exact hv
  have hnb_eq : ∀ a ∈ K.supp, G'.neighborFinset a = G.neighborFinset a := by
    intro a ha
    have h1 := hK.2 a ha; have h2 := hdeg a
    exact Finset.eq_of_subset_of_card_le
      (fun y hy => by rw [mem_neighborFinset] at hy ⊢; exact hle hy)
      (by rw [G'.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree]; omega)
  have hK_eq : (G.connectedComponentMk v).supp = K.supp := by
    ext z; simp only [ConnectedComponent.mem_supp_iff]
    constructor
    · intro hz
      obtain ⟨p⟩ := ConnectedComponent.eq.mp hz
      have hwalk : ∀ {a b : Fin N} (q : G.Walk a b), a ∈ K.supp → b ∈ K.supp := by
        intro a b q; induction q with
        | nil => exact id
        | @cons a b c hab _ ihq =>
          intro ha
          have hab' : G'.Adj a b := (mem_neighborFinset _ _ _).mp ((hnb_eq a ha).symm ▸ (mem_neighborFinset _ _ _).mpr hab)
          exact ihq (by rw [ConnectedComponent.mem_supp_iff] at ha ⊢; exact (ConnectedComponent.eq.mpr hab'.reachable.symm).trans ha)
      have hz' := hwalk p.reverse hvK
      rw [ConnectedComponent.mem_supp_iff] at hz'; exact hz'
    · intro hz
      exact ConnectedComponent.eq.mpr ((ConnectedComponent.eq.mp (hz.trans hv.symm)).mono hle)
  refine ⟨G.connectedComponentMk v, hK_eq, hK_eq.symm ▸ hK.1, fun z hz => ?_⟩
  rw [hK_eq] at hz
  rw [← G.card_neighborFinset_eq_degree, ← hnb_eq z hz, G'.card_neighborFinset_eq_degree]
  exact hK.2 z hz

/-- **Monotone $(p + q - 2)$-Step Even-$D$ Case A0 Bound (ALL `s, t ≥ 1`)**:
If `α = n 0 - 1` and `β = m 0 - 1` are both odd (`D = α + β` even), `Δ(G) ≤ D`,
`Arrows G (starForest s n) (starForest t m)`, and `G` has NO `D`-regular odd-order component,
then `α ≠ β` and `∃ k, D ≤ (max α β - min α β) * k ∧ 2 * (p + q - 2) * D + k * (D * (D + 1) + 2) ≤ 2 * e(G)`. -/
theorem multi_lovasz_even_D_caseA0 {N s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (n : Fin s → ℕ) (m : Fin t → ℕ)
    (hn0 : 2 ≤ n ⟨0, hs⟩) (hm0 : 2 ≤ m ⟨0, ht⟩)
    (hn0_odd : Odd (n ⟨0, hs⟩ - 1)) (hm0_odd : Odd (m ⟨0, ht⟩ - 1))
    (hdeg : ∀ v : Fin N, G.degree v ≤ n ⟨0, hs⟩ + m ⟨0, ht⟩ - 2)
    (hArr : Arrows G (starForest s n) (starForest t m))
    (hnoIso : ∀ C : G.ConnectedComponent, ¬ IsOddDRegComp G (n ⟨0, hs⟩ + m ⟨0, ht⟩ - 2) C) :
    let α := n ⟨0, hs⟩ - 1
    let β := m ⟨0, ht⟩ - 1
    let D := α + β
    let p := (Finset.univ.filter (fun i : Fin s => n i = n ⟨0, hs⟩)).card
    let q := (Finset.univ.filter (fun j : Fin t => m j = m ⟨0, ht⟩)).card
    α ≠ β ∧ ∃ k : ℕ, D ≤ (max α β - min α β) * k ∧
      2 * (p + q - 2) * D + k * (D * (D + 1) + 2) ≤ 2 * G.edgeSet.ncard := by
  intro α β D p q
  have hD_eq : D = n ⟨0, hs⟩ + m ⟨0, ht⟩ - 2 := by dsimp only [D, α, β]; omega
  obtain ⟨U, hUcard, hUedges⟩ := exists_deleteVerts_step_edges G α β (p + q - 2)
    (by dsimp only [α]; omega) (by dsimp only [β]; omega)
    (fun v => by have := hdeg v; omega)
    (fun U hU => multi_lovasz_no_coloring_of_deleteVerts hs ht G n m hn0 hm0 hArr U hU)
  have hnoCol := multi_lovasz_no_coloring_of_deleteVerts hs ht G n m hn0 hm0 hArr U (le_of_eq hUcard)
  have hGU_deg : ∀ v : Fin N, (deleteVertsEdges G U).degree v ≤ D :=
    fun v => le_trans (deleteVertsEdges_degree_le G U v) (by have := hdeg v; omega)
  rcases lovasz_even_D_dichotomy_symm (deleteVertsEdges G U) α β
      (by dsimp only [α]; omega) (by dsimp only [β]; omega) hn0_odd hm0_odd hGU_deg hnoCol with ⟨K, hK⟩ | ⟨hne, k, hk1, hk2⟩
  · exfalso
    obtain ⟨C, _, hC⟩ := oddDRegComp_mono_subgraph (deleteVertsEdges G U) G D
      (deleteVertsEdges_le G U) (fun v => by have := hdeg v; omega) K hK
    exact hnoIso C (hD_eq ▸ hC)
  · refine ⟨hne, k, hk1, ?_⟩
    have h2mul : 2 * (p + q - 2) * D = 2 * ((p + q - 2) * D) := by ring
    dsimp only [D] at h2mul ⊢
    omega

/-- **Even-$D$ Case A1 Bound**:
If `IsoC` (the set of `D`-regular odd-order components of `G`) is nonempty and
`H = compSubgraph G (univ \ IsoC)` is NOT `(α, β)`-colorable, then `α ≠ β` and
`∃ k, D ≤ (max α β - min α β) * k ∧ D * (D + 1) + k * (D * (D + 1) + 2) ≤ 2 * e(G)`. -/
theorem even_D_caseA1_bound {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (α β : ℕ) (hα1 : 1 ≤ α) (hβ1 : 1 ≤ β) (hα_odd : Odd α) (hβ_odd : Odd β)
    (hdeg : ∀ v : Fin N, G.degree v ≤ α + β)
    (hIso_ne : (Finset.univ.filter (fun C : G.ConnectedComponent => IsOddDRegComp G (α + β) C)).Nonempty)
    (hH_noCol : ¬ HasABColoring (compSubgraph G (Finset.univ \
      Finset.univ.filter (fun C : G.ConnectedComponent => IsOddDRegComp G (α + β) C))) α β) :
    let D := α + β
    α ≠ β ∧ ∃ k : ℕ, D ≤ (max α β - min α β) * k ∧
      D * (D + 1) + k * (D * (D + 1) + 2) ≤ 2 * G.edgeSet.ncard := by
  intro D
  let IsoC := Finset.univ.filter (fun C : G.ConnectedComponent => IsOddDRegComp G (α + β) C)
  rcases even_D_peel_decomposition G α β hα1 hβ1 hα_odd hβ_odd hdeg with hHcol | ⟨hne, k, hk1, hk2⟩
  · exact absurd hHcol hH_noCol
  · obtain ⟨C₀, hC₀⟩ := hIso_ne
    have hC₀_prop : IsOddDRegComp G (α + β) C₀ := (Finset.mem_filter.mp hC₀).2
    have hC₀_card : (α + β) + 1 ≤ C₀.supp.ncard := oddDRegComp_card_ge G (α + β) C₀ hC₀_prop
    have hC₀_edges : 2 * (compEdgeFinset G C₀).card = (α + β) * C₀.supp.ncard :=
      compEdgeFinset_twice_card_of_oddDRegComp G (α + β) C₀ hC₀_prop
    have hIso_ge : (compEdgeFinset G C₀).card ≤ (compSubgraph G IsoC).edgeSet.ncard := by
      rw [compSubgraph_edgeSet_ncard]
      exact Finset.single_le_sum (f := fun C => (compEdgeFinset G C).card) (fun _ _ => Nat.zero_le _) hC₀
    have hpart := compSubgraph_edge_partition G IsoC
    have hpart' : (compSubgraph G IsoC).edgeSet.ncard +
        (compSubgraph G (Finset.univ \ Finset.univ.filter (fun C : G.ConnectedComponent => IsOddDRegComp G (α + β) C))).edgeSet.ncard = G.edgeSet.ncard := by
      rw [← hpart]; congr 1; congr 1; congr 1; ext u v; simp [compSubgraph, IsoC]
    have hDmul : (α + β) * ((α + β) + 1) ≤ (α + β) * C₀.supp.ncard := Nat.mul_le_mul_left (α + β) hC₀_card
    refine ⟨hne, k, hk1, ?_⟩
    dsimp only [D]
    omega

/-! ### Part 2: General $k$-Vertex-Peel Capacity = $k$ -/

/-- Deleting any nonempty subset `U` of a `D`-regular connected component `C` (`1 ≤ D`)
leaves a subgraph of `compSubgraph G {C}` with NO `D`-regular odd-order component. -/
theorem compSubgraph_deleteVerts_no_oddDRegComp {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (D : ℕ) (hD : 1 ≤ D) (C : G.ConnectedComponent) (hC : IsOddDRegComp G D C)
    (U : Finset (Fin N)) (hU_ne : U.Nonempty) (hU_sub : ∀ u ∈ U, u ∈ C.supp) :
    ∀ K : (deleteVertsEdges (compSubgraph G {C}) U).ConnectedComponent,
      ¬ IsOddDRegComp (deleteVertsEdges (compSubgraph G {C}) U) D K := by
  intro K hK
  let GC := compSubgraph G {C}
  let G' := deleteVertsEdges GC U
  have hGC_deg : ∀ v ∈ C.supp, GC.degree v = D := by
    intro v hv
    have hnb : GC.neighborFinset v = G.neighborFinset v := by
      ext w; rw [mem_neighborFinset, mem_neighborFinset]
      simp only [GC, compSubgraph, Finset.mem_singleton]
      exact ⟨And.left, fun h => ⟨h, (ConnectedComponent.mem_supp_iff _ _).mp hv⟩⟩
    rw [← GC.card_neighborFinset_eq_degree, hnb, G.card_neighborFinset_eq_degree]
    exact hC.2 v hv
  obtain ⟨v, hv⟩ := K.exists_rep
  have hvK : v ∈ K.supp := by rw [ConnectedComponent.mem_supp_iff]; exact hv
  have hdegv : G'.degree v = D := hK.2 v hvK
  have hv_pos : 0 < (G'.neighborFinset v).card := by rw [G'.card_neighborFinset_eq_degree]; omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hv_pos
  have hvC : v ∈ C.supp := by
    have hadj := (mem_neighborFinset _ _ _).mp hw
    exact (ConnectedComponent.mem_supp_iff _ _).mpr (Finset.mem_singleton.mp hadj.1.2)
  obtain ⟨u, huU⟩ := hU_ne
  have huC : u ∈ C.supp := hU_sub u huU
  have hreach : G.Reachable v u :=
    ConnectedComponent.eq.mp (((ConnectedComponent.mem_supp_iff _ _).mp hvC).trans ((ConnectedComponent.mem_supp_iff _ _).mp huC).symm)
  obtain ⟨p⟩ := hreach
  have hwalk : ∀ {a b : Fin N} (q : G.Walk a b), a ∈ K.supp → a ∈ C.supp → b ∈ K.supp ∧ b ∈ C.supp := by
    intro a b q; induction q with
    | nil => exact fun h1 h2 => ⟨h1, h2⟩
    | @cons a b c hab _ ihq =>
      intro haK haC
      have ha_deg : G'.degree a = D := hK.2 a haK
      have ha_GC : GC.degree a = D := hGC_deg a haC
      have hnb : G'.neighborFinset a = GC.neighborFinset a :=
        Finset.eq_of_subset_of_card_le
          (fun y hy => by rw [mem_neighborFinset] at hy ⊢; exact (deleteVertsEdges_le GC U) hy)
          (by rw [G'.card_neighborFinset_eq_degree, GC.card_neighborFinset_eq_degree]; omega)
      have hab_GC : GC.Adj a b := ⟨hab, Finset.mem_singleton.mpr ((ConnectedComponent.mem_supp_iff _ _).mp haC)⟩
      have hab' : G'.Adj a b := (mem_neighborFinset _ _ _).mp (hnb.symm ▸ (mem_neighborFinset _ _ _).mpr hab_GC)
      have hbK : b ∈ K.supp := by
        rw [ConnectedComponent.mem_supp_iff] at haK ⊢
        exact (ConnectedComponent.eq.mpr hab'.reachable.symm).trans haK
      have hbC : b ∈ C.supp := by
        rw [ConnectedComponent.mem_supp_iff] at haC ⊢
        exact (ConnectedComponent.eq.mpr hab.reachable.symm).trans haC
      exact ihq hbK hbC
  have huK : u ∈ K.supp := (hwalk p hvK hvC).1
  have hdegu : G'.degree u = D := hK.2 u huK
  have hdegu0 : G'.degree u = 0 := by
    rw [← G'.card_neighborFinset_eq_degree, Finset.card_eq_zero]
    ext y; simp only [mem_neighborFinset, Finset.notMem_empty, iff_false]
    exact fun h => h.2.1 huU
  omega

/-- Edge-count identity/bound for deleting `U ⊆ C` from a `D`-regular component `C`:
`2 * e(C - U) + 2 * |U| * D ≤ D * |C| + |U| * min (|U| - 1) D`. -/
theorem compSubgraph_deleteVerts_edges_le {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (D : ℕ) (C : G.ConnectedComponent) (hC_deg : ∀ v ∈ C.supp, G.degree v = D)
    (U : Finset (Fin N)) (hU_sub : U ⊆ C.supp.toFinset) :
    2 * (deleteVertsEdges (compSubgraph G {C}) U).edgeSet.ncard + 2 * U.card * D ≤
      D * C.supp.ncard + U.card * min (U.card - 1) D := by
  let GC := compSubgraph G {C}
  let G' := deleteVertsEdges GC U
  let V : Finset (Fin N) := C.supp.toFinset
  have hGC_deg : ∀ v ∈ V, GC.degree v = D := by
    intro v hv
    have hvC : v ∈ C.supp := Set.mem_toFinset.mp hv
    have hnb : GC.neighborFinset v = G.neighborFinset v := by
      ext w; rw [mem_neighborFinset, mem_neighborFinset]
      simp only [GC, compSubgraph, Finset.mem_singleton]
      exact ⟨And.left, fun h => ⟨h, (ConnectedComponent.mem_supp_iff _ _).mp hvC⟩⟩
    rw [← GC.card_neighborFinset_eq_degree, hnb, G.card_neighborFinset_eq_degree]
    exact hC_deg v hvC
  have hGC_adj_in : ∀ u v : Fin N, GC.Adj u v → u ∈ V ∧ v ∈ V := by
    intro u v h
    have hu : u ∈ C.supp := (ConnectedComponent.mem_supp_iff _ _).mpr (Finset.mem_singleton.mp h.2)
    have hv : v ∈ C.supp := by
      rw [ConnectedComponent.mem_supp_iff] at hu ⊢
      exact (ConnectedComponent.eq.mpr h.1.reachable.symm).trans hu
    exact ⟨Set.mem_toFinset.mpr hu, Set.mem_toFinset.mpr hv⟩
  have hhand : 2 * G'.edgeSet.ncard = ∑ v ∈ V \ U, G'.degree v := by
    have h1 := G'.sum_degrees_eq_twice_card_edges
    rw [← Set.ncard_coe_finset G'.edgeFinset, G'.coe_edgeFinset] at h1
    rw [← h1]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) (fun v _ hv_not => ?_)
    rw [← G'.card_neighborFinset_eq_degree, Finset.card_eq_zero]
    ext w; simp only [mem_neighborFinset, Finset.notMem_empty, iff_false]
    intro hadj
    exact hv_not (Finset.mem_sdiff.mpr ⟨(hGC_adj_in v w hadj.1).1, hadj.2.1⟩)
  -- For each `v ∈ V \ U`, `G'.degree v + |(GC.neighborFinset v) ∩ U| = D`
  have hdeg_split : ∀ v ∈ V \ U, G'.degree v + (U.filter (fun u => GC.Adj v u)).card = D := by
    intro v hv
    have hvV : v ∈ V := (Finset.mem_sdiff.mp hv).1
    have hvU : v ∉ U := (Finset.mem_sdiff.mp hv).2
    rw [← G'.card_neighborFinset_eq_degree, ← hGC_deg v hvV, ← GC.card_neighborFinset_eq_degree]
    have hdisj : Disjoint (G'.neighborFinset v) (U.filter (fun u => GC.Adj v u)) := by
      rw [Finset.disjoint_left]; intro w h1 h2
      exact ((mem_neighborFinset _ _ _).mp h1).2.2 (Finset.mem_filter.mp h2).1
    have hunion : G'.neighborFinset v ∪ U.filter (fun u => GC.Adj v u) = GC.neighborFinset v := by
      ext w; simp only [Finset.mem_union, mem_neighborFinset, Finset.mem_filter]
      simp only [G', deleteVertsEdges]
      constructor
      · exact fun h => h.elim And.left And.right
      · intro h; by_cases hw : w ∈ U; exact Or.inr ⟨hw, h⟩; exact Or.inl ⟨h, hvU, hw⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hsum_V : ∑ v ∈ V \ U, G'.degree v + ∑ v ∈ V \ U, (U.filter (fun u => GC.Adj v u)).card = (V \ U).card * D := by
    rw [← Finset.sum_add_distrib]
    calc ∑ v ∈ V \ U, (G'.degree v + (U.filter (fun u => GC.Adj v u)).card)
        = ∑ _v ∈ V \ U, D := Finset.sum_congr rfl hdeg_split
      _ = (V \ U).card * D := by simp
  -- Double count edges between `V \ U` and `U`:
  have hdouble : ∑ v ∈ V \ U, (U.filter (fun u => GC.Adj v u)).card =
      ∑ u ∈ U, ((V \ U).filter (fun v => GC.Adj u v)).card := by
    have h1 := card_crossEdges_eq_sum GC (V \ U) U
    have h2 := card_crossEdges_eq_sum GC U (V \ U)
    have h3 := crossEdges_symm GC (V \ U) U
    omega
  -- For each `u ∈ U`, `|N_GC(u) ∩ (V \ U)| + |N_GC(u) ∩ U| = D`
  have hu_split : ∀ u ∈ U, ((V \ U).filter (fun v => GC.Adj u v)).card + (U.filter (fun v => GC.Adj u v)).card = D := by
    intro u hu
    rw [← hGC_deg u (hU_sub hu), ← GC.card_neighborFinset_eq_degree]
    have hdisj : Disjoint ((V \ U).filter (fun v => GC.Adj u v)) (U.filter (fun v => GC.Adj u v)) := by
      rw [Finset.disjoint_left]; intro w h1 h2
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mp h2).1
    have hunion : (V \ U).filter (fun v => GC.Adj u v) ∪ U.filter (fun v => GC.Adj u v) = GC.neighborFinset u := by
      ext w; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, mem_neighborFinset]
      constructor
      · exact fun h => h.elim And.right And.right
      · intro h; by_cases hw : w ∈ U; exact Or.inr ⟨hw, h⟩; exact Or.inl ⟨⟨(hGC_adj_in u w h).2, hw⟩, h⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hsum_U : ∑ u ∈ U, ((V \ U).filter (fun v => GC.Adj u v)).card + ∑ u ∈ U, (U.filter (fun v => GC.Adj u v)).card = U.card * D := by
    rw [← Finset.sum_add_distrib]
    calc ∑ u ∈ U, (((V \ U).filter (fun v => GC.Adj u v)).card + (U.filter (fun v => GC.Adj u v)).card)
        = ∑ _u ∈ U, D := Finset.sum_congr rfl hu_split
      _ = U.card * D := by simp
  have hU_internal : ∑ u ∈ U, (U.filter (fun v => GC.Adj u v)).card ≤ U.card * min (U.card - 1) D := by
    calc ∑ u ∈ U, (U.filter (fun v => GC.Adj u v)).card
        ≤ ∑ _u ∈ U, min (U.card - 1) D := Finset.sum_le_sum (fun u hu => by
          apply le_min
          · have hsub : U.filter (fun v => GC.Adj u v) ⊆ U.erase u := fun v hv =>
              Finset.mem_erase.mpr ⟨(GC.ne_of_adj (Finset.mem_filter.mp hv).2).symm, (Finset.mem_filter.mp hv).1⟩
            have h1 := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem hu] at h1; exact h1
          · have hsub : U.filter (fun v => GC.Adj u v) ⊆ GC.neighborFinset u := fun v hv =>
              (mem_neighborFinset _ _ _).mpr (Finset.mem_filter.mp hv).2
            have h1 := Finset.card_le_card hsub
            rw [GC.card_neighborFinset_eq_degree, hGC_deg u (hU_sub hu)] at h1; exact h1)
      _ = U.card * min (U.card - 1) D := by simp
  have hcard_sdiff : (V \ U).card + U.card = V.card := Finset.card_sdiff_add_card_eq_card hU_sub
  have hV_card : V.card = C.supp.ncard := (Set.ncard_eq_toFinset_card' C.supp).symm
  have hmul_sdiff : (V \ U).card * D + U.card * D = D * C.supp.ncard := by
    rw [← add_mul, hcard_sdiff, hV_card, mul_comm]
  have h2UD : 2 * U.card * D = U.card * D + U.card * D := by ring
  rw [← hhand] at hsum_V
  have hG'_eq : G'.edgeSet.ncard = (deleteVertsEdges (compSubgraph G {C}) U).edgeSet.ncard := rfl
  omega

/-- **Existence of a $k$-Vertex-Peel $(\alpha, \beta)$-Coloring on an Odd $D$-Regular Component**:
If `C` is `IsOddDRegComp G (α + β) C` (odd `α, β ≥ 1`), `1 ≤ k ≤ |C|`, and either `α = β` or
`D * |C| + k * min (k - 1) D < 2 * k * D + m * (D * (D + 1) + 2)` for every `m` with
`D ≤ (max α β - min α β) * m`, then there exists `U ⊆ C` of size `k` such that `C - U` is
`(α, β)`-colorable! -/
theorem exists_peel_coloring_of_oddDRegComp {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (α β k : ℕ) (hα1 : 1 ≤ α) (hβ1 : 1 ≤ β) (hα_odd : Odd α) (hβ_odd : Odd β)
    (C : G.ConnectedComponent) (hC : IsOddDRegComp G (α + β) C)
    (hk1 : 1 ≤ k) (hk_le : k ≤ C.supp.ncard)
    (hcrit : α = β ∨ ∀ m : ℕ, α + β ≤ (max α β - min α β) * m →
      (α + β) * C.supp.ncard + k * min (k - 1) (α + β) <
        2 * k * (α + β) + m * ((α + β) * (α + β + 1) + 2)) :
    ∃ U : Finset (Fin N), U ⊆ C.supp.toFinset ∧ U.card = k ∧
      HasABColoring (deleteVertsEdges (compSubgraph G {C}) U) α β := by
  have hk' : k ≤ C.supp.toFinset.card := by rwa [← Set.ncard_eq_toFinset_card']
  obtain ⟨U, hU_sub, hU_card⟩ := Finset.exists_subset_card_eq hk'
  refine ⟨U, hU_sub, hU_card, ?_⟩
  by_contra hnoCol
  have hG'_deg : ∀ v : Fin N, (deleteVertsEdges (compSubgraph G {C}) U).degree v ≤ α + β := by
    intro v
    have h1 := deleteVertsEdges_degree_le (compSubgraph G {C}) U v
    by_cases hvC : v ∈ C.supp
    · have hnb : (compSubgraph G {C}).neighborFinset v = G.neighborFinset v := by
        ext w; rw [mem_neighborFinset, mem_neighborFinset]
        simp only [compSubgraph, Finset.mem_singleton]
        exact ⟨And.left, fun h => ⟨h, (ConnectedComponent.mem_supp_iff _ _).mp hvC⟩⟩
      rw [← (compSubgraph G {C}).card_neighborFinset_eq_degree, hnb, G.card_neighborFinset_eq_degree] at h1
      have := hC.2 v hvC; omega
    · have h0 : (compSubgraph G {C}).degree v = 0 := by
        rw [← (compSubgraph G {C}).card_neighborFinset_eq_degree, Finset.card_eq_zero]
        ext w; simp only [mem_neighborFinset, Finset.notMem_empty, iff_false]
        exact fun h => hvC ((ConnectedComponent.mem_supp_iff _ _).mpr (Finset.mem_singleton.mp h.2))
      omega
  rcases lovasz_even_D_dichotomy_symm (deleteVertsEdges (compSubgraph G {C}) U) α β
      hα1 hβ1 hα_odd hβ_odd hG'_deg hnoCol with ⟨K, hK⟩ | ⟨hne, m, hm1, hm2⟩
  · exact compSubgraph_deleteVerts_no_oddDRegComp G (α + β) (by omega) C hC U
      (Finset.card_pos.mp (by omega)) (fun u hu => Set.mem_toFinset.mp (hU_sub hu)) K hK
  · rcases hcrit with heq | hlt
    · exact hne heq
    · have hbound := compSubgraph_deleteVerts_edges_le G (α + β) C hC.2 U hU_sub
      rw [hU_card] at hbound
      have hlt' := hlt m hm1
      omega

/-- **Peel-Enhanced Strategy 1 Contradiction (ALL `s, t ≥ 1`)**:
Each component `C ∈ I` (Red-assigned) has capacity `capR C` — either monochromatic
`|C| / (n 0 + 1)` OR `k`-vertex-peeled (`|U| = capR C` with `(n 0 - 1, m 0 - 1)`-colorable `C - U`) —
and symmetrically `capB C` on `IsoC \ I`. If `∑ C ∈ I, capR C < p` and `∑ C ∈ IsoC \ I, capB C < q`,
then `¬ Arrows G (starForest s n) (starForest t m)`. -/
theorem even_D_peel_strategy1_contradiction {N s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (G : SimpleGraph (Fin N)) (n : Fin s → ℕ) (m : Fin t → ℕ)
    (hn0 : 2 ≤ n ⟨0, hs⟩) (hm0 : 2 ≤ m ⟨0, ht⟩)
    (IsoC I : Finset G.ConnectedComponent) (hI_sub : I ⊆ IsoC)
    (hHcol : HasABColoring (compSubgraph G (Finset.univ \ IsoC)) (n ⟨0, hs⟩ - 1) (m ⟨0, ht⟩ - 1))
    (capR capB : G.ConnectedComponent → ℕ)
    (hR_spec : ∀ C ∈ I,
      capR C = C.supp.ncard / (n ⟨0, hs⟩ + 1) ∨
      ∃ U : Finset (Fin N), U ⊆ C.supp.toFinset ∧ U.card = capR C ∧
        HasABColoring (deleteVertsEdges (compSubgraph G {C}) U) (n ⟨0, hs⟩ - 1) (m ⟨0, ht⟩ - 1))
    (hB_spec : ∀ C ∈ IsoC \ I,
      capB C = C.supp.ncard / (m ⟨0, ht⟩ + 1) ∨
      ∃ U : Finset (Fin N), U ⊆ C.supp.toFinset ∧ U.card = capB C ∧
        HasABColoring (deleteVertsEdges (compSubgraph G {C}) U) (n ⟨0, hs⟩ - 1) (m ⟨0, ht⟩ - 1))
    (hcapR : ∑ C ∈ I, capR C < (Finset.univ.filter (fun i : Fin s => n i = n ⟨0, hs⟩)).card)
    (hcapB : ∑ C ∈ IsoC \ I, capB C < (Finset.univ.filter (fun j : Fin t => m j = m ⟨0, ht⟩)).card) :
    ¬ Arrows G (starForest s n) (starForest t m) := by
  obtain ⟨R_H, hRH_le, hRH_deg, hBH_deg⟩ := hHcol
  -- For each component `C`, pick a coloring `(R_C, B_C)` of `compSubgraph G {C}`:
  -- - On `C ∈ I`: if peeled by `U`, color `C - U` by `(R', B')` and put all edges touching `U` in Red;
  --   otherwise put all of `C` in Red (`B_C = ⊥`).
  -- - On `C ∈ IsoC \ I`: symmetrically put all edges touching `U` (or all of `C`) in Blue.
  -- - On `C ∉ IsoC`: use `R_H` restricted to `C`.
  have hcomp_R : ∀ C : G.ConnectedComponent,
      ∃ (RC : SimpleGraph (Fin N)),
        RC ≤ compSubgraph G {C} ∧
        (C ∈ I → (∀ v : Fin N, (compSubgraph G {C} \ RC).degree v ≤ m ⟨0, ht⟩ - 1) ∧
          (capR C = C.supp.ncard / (n ⟨0, hs⟩ + 1) ∨
           ∃ U : Finset (Fin N), U ⊆ C.supp.toFinset ∧ U.card = capR C ∧
             ∀ v : Fin N, (deleteVertsEdges RC U).degree v ≤ n ⟨0, hs⟩ - 1)) ∧
        (C ∈ IsoC \ I → (∀ v : Fin N, RC.degree v ≤ n ⟨0, hs⟩ - 1) ∧
          (capB C = C.supp.ncard / (m ⟨0, ht⟩ + 1) ∨
           ∃ U : Finset (Fin N), U ⊆ C.supp.toFinset ∧ U.card = capB C ∧
             ∀ v : Fin N, (deleteVertsEdges (compSubgraph G {C} \ RC) U).degree v ≤ m ⟨0, ht⟩ - 1)) ∧
        (C ∉ IsoC → RC = compSubgraph G {C} ⊓ R_H) := by
    intro C
    by_cases hCI : C ∈ I
    · rcases hR_spec C hCI with hmono | ⟨U, hU_sub, hU_card, R', hR'_le, hR'_deg, hB'_deg⟩
      · refine ⟨compSubgraph G {C}, le_rfl, fun _ => ⟨fun v => ?_, Or.inl hmono⟩,
          fun h => absurd hCI (Finset.mem_sdiff.mp h).2, fun h => absurd (hI_sub hCI) h⟩
        have h0 : (compSubgraph G {C} \ compSubgraph G {C}).degree v = 0 := by
          rw [← (compSubgraph G {C} \ compSubgraph G {C}).card_neighborFinset_eq_degree, Finset.card_eq_zero]
          ext w; simp
        omega
      · let IncU : SimpleGraph (Fin N) :=
          { Adj := fun x y => (compSubgraph G {C}).Adj x y ∧ (x ∈ U ∨ y ∈ U)
            symm := ⟨fun _ _ ⟨h, hu⟩ => ⟨h.symm, hu.symm⟩⟩
            loopless := ⟨fun x ⟨h, _⟩ => (compSubgraph G {C}).loopless.irrefl x h⟩ }
        refine ⟨R' ⊔ IncU, sup_le (le_trans hR'_le (deleteVertsEdges_le _ _)) (fun _ _ h => h.1),
          fun _ => ⟨fun v => ?_, Or.inr ⟨U, hU_sub, hU_card, fun v => ?_⟩⟩,
          fun h => absurd hCI (Finset.mem_sdiff.mp h).2, fun h => absurd (hI_sub hCI) h⟩
        · refine le_trans ?_ (hB'_deg v)
          rw [← (compSubgraph G {C} \ (R' ⊔ IncU)).card_neighborFinset_eq_degree,
              ← (deleteVertsEdges (compSubgraph G {C}) U \ R').card_neighborFinset_eq_degree]
          refine Finset.card_le_card (fun w hw => ?_)
          rw [mem_neighborFinset] at hw ⊢
          exact ⟨⟨hw.1, fun hvU => hw.2 (Or.inr ⟨hw.1, Or.inl hvU⟩),
            fun hwU => hw.2 (Or.inr ⟨hw.1, Or.inr hwU⟩)⟩, fun hR' => hw.2 (Or.inl hR')⟩
        · have hsub : (deleteVertsEdges (R' ⊔ IncU) U).neighborFinset v ⊆ R'.neighborFinset v := by
            intro w hw; rw [mem_neighborFinset] at hw ⊢
            rcases hw.1 with hR' | hInc
            · exact hR'
            · rcases hInc.2 with hvU | hwU
              · exact absurd hvU hw.2.1
              · exact absurd hwU hw.2.2
          have hcard := Finset.card_le_card hsub
          rw [(deleteVertsEdges (R' ⊔ IncU) U).card_neighborFinset_eq_degree, R'.card_neighborFinset_eq_degree] at hcard
          exact le_trans hcard (hR'_deg v)
    · by_cases hCIso : C ∈ IsoC
      · have hCJ : C ∈ IsoC \ I := Finset.mem_sdiff.mpr ⟨hCIso, hCI⟩
        rcases hB_spec C hCJ with hmono | ⟨U, hU_sub, hU_card, R', hR'_le, hR'_deg, hB'_deg⟩
        · refine ⟨⊥, bot_le, fun h => absurd h hCI, fun _ => ⟨fun v => by simp, Or.inl hmono⟩,
            fun h => absurd hCIso h⟩
        · refine ⟨R', le_trans hR'_le (deleteVertsEdges_le _ _), fun h => absurd h hCI,
            fun _ => ⟨hR'_deg, Or.inr ⟨U, hU_sub, hU_card, fun v => ?_⟩⟩, fun h => absurd hCIso h⟩
          have hsub : (deleteVertsEdges (compSubgraph G {C} \ R') U).neighborFinset v ⊆
              (deleteVertsEdges (compSubgraph G {C}) U \ R').neighborFinset v := by
            intro w hw; rw [mem_neighborFinset] at hw ⊢
            exact ⟨⟨hw.1.1, hw.2.1, hw.2.2⟩, hw.1.2⟩
          have hcard := Finset.card_le_card hsub
          rw [(deleteVertsEdges (compSubgraph G {C} \ R') U).card_neighborFinset_eq_degree,
              (deleteVertsEdges (compSubgraph G {C}) U \ R').card_neighborFinset_eq_degree] at hcard
          exact le_trans hcard (hB'_deg v)
      · exact ⟨compSubgraph G {C} ⊓ R_H, inf_le_left, fun h => absurd (hI_sub h) hCIso,
          fun h => absurd (Finset.mem_sdiff.mp h).1 hCIso, fun _ => rfl⟩
  choose RC hRC_le hRC_I hRC_J hRC_H using hcomp_R
  let R : SimpleGraph (Fin N) :=
    { Adj := fun x y => (RC (G.connectedComponentMk x)).Adj x y
      symm := ⟨fun x y h => by
        have hG : G.Adj x y := (hRC_le _ h).1
        have hcomp : G.connectedComponentMk y = G.connectedComponentMk x := ConnectedComponent.eq.mpr hG.reachable.symm
        rw [hcomp]; exact (RC _).adj_symm h⟩
      loopless := ⟨fun x h => (RC _).loopless.irrefl x h⟩ }
  have hRle : R ≤ G := fun x y h => (hRC_le _ h).1
  -- Component-wise capacity bound helper:
  have hcount_stars : ∀ {r d : ℕ} (seq : Fin r → ℕ) (hd : 1 ≤ d)
      (F : SimpleGraph (Fin N)) (hFle : F ≤ G)
      (S : Finset G.ConnectedComponent) (cap : G.ConnectedComponent → ℕ)
      (hF_out : ∀ C ∉ S, ∀ v ∈ C.supp, F.degree v ≤ d - 1)
      (hF_in : ∀ C ∈ S, cap C = C.supp.ncard / (d + 1) ∨
        ∃ U : Finset (Fin N), U ⊆ C.supp.toFinset ∧ U.card = cap C ∧
          ∀ v ∈ C.supp, (deleteVertsEdges F U).degree v ≤ d - 1),
      (starForest r seq).IsContained F →
      (Finset.univ.filter (fun i : Fin r => seq i = d)).card ≤ ∑ C ∈ S, cap C := by
    intro r d seq hd F hFle S cap hF_out hF_in ⟨c⟩
    let Top := Finset.univ.filter (fun i : Fin r => seq i = d)
    let compOf : Fin r → G.ConnectedComponent := fun i => G.connectedComponentMk (c ⟨i, 0⟩)
    have hTop_in_S : ∀ i ∈ Top, compOf i ∈ S := by
      intro i hi
      have hdi : seq i = d := (Finset.mem_filter.mp hi).2
      by_contra hnotS
      have hsub : (Finset.univ : Finset (Fin (seq i))).image (fun l => c ⟨i, l.succ⟩) ⊆ F.neighborFinset (c ⟨i, 0⟩) := by
        intro w hw; rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
        exact (mem_neighborFinset _ _ _).mpr (c.toHom.map_rel (starForest_adj_center_leaf i l))
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective] at hcard
      · simp only [Finset.card_univ, Fintype.card_fin, F.card_neighborFinset_eq_degree] at hcard
        have := hF_out (compOf i) hnotS (c ⟨i, 0⟩) ((ConnectedComponent.mem_supp_iff _ _).mpr rfl)
        omega
      · intro l₁ l₂ h; exact Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2)
    have hcapC : ∀ C ∈ S, (Top.filter (fun i => compOf i = C)).card ≤ cap C := by
      intro C hC
      let S_C := Top.filter (fun i => compOf i = C)
      rcases hF_in C hC with hmono | ⟨U, _, hU_card, hFU_deg⟩
      · rw [hmono]
        let Dom : Finset (Σ i : Fin r, Fin (seq i + 1)) := S_C.sigma (fun _ => Finset.univ)
        have hsub : Dom.image c ⊆ C.supp.toFinset := by
          intro v hv; rcases Finset.mem_image.mp hv with ⟨⟨i, k⟩, hx, rfl⟩
          have hiC : compOf i = C := (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).1).2
          rw [Set.mem_toFinset, ConnectedComponent.mem_supp_iff, ← hiC]
          by_cases hk0 : k.val = 0
          · have hk : k = 0 := Fin.ext hk0; subst hk; rfl
          · have hadj := c.toHom.map_rel (starForest_adj_center_leaf i ⟨k.val - 1, by have := k.isLt; omega⟩)
            have hsucc : (⟨k.val - 1, by have := k.isLt; omega⟩ : Fin (seq i)).succ = k := Fin.ext (by dsimp; omega)
            rw [hsucc] at hadj
            exact ConnectedComponent.eq.mpr (hFle hadj).reachable.symm
        have h1 := Finset.card_le_card hsub
        have hinj : Function.Injective (fun x : Σ i : Fin r, Fin (seq i + 1) => c x) := fun x y h => c.injective h
        rw [Finset.card_image_of_injective _ hinj, Finset.card_sigma, ← Set.ncard_eq_toFinset_card'] at h1
        have hsum : ∑ i ∈ S_C, (Finset.univ : Finset (Fin (seq i + 1))).card = S_C.card * (d + 1) := by
          calc ∑ i ∈ S_C, (Finset.univ : Finset (Fin (seq i + 1))).card
              = ∑ i ∈ S_C, (seq i + 1) := by simp
            _ = ∑ _i ∈ S_C, (d + 1) := Finset.sum_congr rfl (fun i hi => by
                have := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2; omega)
            _ = S_C.card * (d + 1) := by simp
        rw [hsum] at h1
        exact (Nat.le_div_iff_mul_le (by omega)).mpr h1
      · -- Every star `i ∈ S_C` must hit `U`!
        have hhit : ∀ i ∈ S_C, ∃ k : Fin (seq i + 1), c ⟨i, k⟩ ∈ U := by
          intro i hi
          have hiTop : i ∈ Top := (Finset.mem_filter.mp hi).1
          have hdi : seq i = d := (Finset.mem_filter.mp hiTop).2
          have hiC : compOf i = C := (Finset.mem_filter.mp hi).2
          by_contra hno; push Not at hno
          have hsub : (Finset.univ : Finset (Fin (seq i))).image (fun l => c ⟨i, l.succ⟩) ⊆
              (deleteVertsEdges F U).neighborFinset (c ⟨i, 0⟩) := by
            intro w hw; rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
            exact (mem_neighborFinset _ _ _).mpr ⟨c.toHom.map_rel (starForest_adj_center_leaf i l), hno 0, hno l.succ⟩
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_image_of_injective] at hcard
          · simp only [Finset.card_univ, Fintype.card_fin, (deleteVertsEdges F U).card_neighborFinset_eq_degree] at hcard
            have := hFU_deg (c ⟨i, 0⟩) ((ConnectedComponent.mem_supp_iff _ _).mpr hiC)
            omega
          · intro l₁ l₂ h; exact Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2)
        choose kOf hkOf using hhit
        have hinj : Set.InjOn (fun i => if h : i ∈ S_C then c ⟨i, kOf i h⟩ else c ⟨i, 0⟩) S_C := by
          intro i₁ h1 i₂ h2 heq
          have h1' : i₁ ∈ S_C := h1; have h2' : i₂ ∈ S_C := h2
          simp only [dif_pos h1', dif_pos h2'] at heq
          exact congrArg Sigma.fst (c.injective heq)
        have him : S_C.image (fun i => if h : i ∈ S_C then c ⟨i, kOf i h⟩ else c ⟨i, 0⟩) ⊆ U := by
          intro v hv; rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
          simp only [dif_pos hi]; exact hkOf i hi
        have h1 := Finset.card_le_card him
        rw [Finset.card_image_of_injOn hinj, hU_card] at h1; exact h1
    have hpart : Top.card = ∑ C ∈ S, (Top.filter (fun i => compOf i = C)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext i; simp only [Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨fun hi => ⟨compOf i, hTop_in_S i hi, hi, rfl⟩, fun ⟨_, _, hi, _⟩ => hi⟩
      · intro C₁ _ C₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro i h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hpart]; exact Finset.sum_le_sum hcapC
  -- Check vertex-degree agreement between `R` (resp. `G \ R`) and `RC C` (resp. `compSubgraph G {C} \ RC C`)
  have hR_nb : ∀ C (v : Fin N), v ∈ C.supp → R.neighborFinset v = (RC C).neighborFinset v := by
    intro C v hv; ext w; simp only [mem_neighborFinset, R]
    rw [(ConnectedComponent.mem_supp_iff _ _).mp hv]
  have hB_nb : ∀ C (v : Fin N), v ∈ C.supp → (G \ R).neighborFinset v = (compSubgraph G {C} \ RC C).neighborFinset v := by
    intro C v hv; ext w; rw [mem_neighborFinset, mem_neighborFinset]
    simp only [sdiff_adj, R, compSubgraph, Finset.mem_singleton]
    have hvC : G.connectedComponentMk v = C := (ConnectedComponent.mem_supp_iff _ _).mp hv
    rw [hvC]; exact ⟨fun ⟨hG, hnot⟩ => ⟨⟨hG, rfl⟩, hnot⟩, fun ⟨⟨hG, _⟩, hnot⟩ => ⟨hG, hnot⟩⟩
  intro hArr
  rcases hArr R hRle with hred | hblue
  · have h1 := hcount_stars (d := n ⟨0, hs⟩) n (by omega) R hRle I capR
      (fun C hnotI v hv => by
        rw [← R.card_neighborFinset_eq_degree, hR_nb C v hv, (RC C).card_neighborFinset_eq_degree]
        by_cases hCIso : C ∈ IsoC
        · exact (hRC_J C (Finset.mem_sdiff.mpr ⟨hCIso, hnotI⟩)).1 v
        · refine le_trans ?_ (hRH_deg v)
          rw [← (RC C).card_neighborFinset_eq_degree, ← R_H.card_neighborFinset_eq_degree]
          exact Finset.card_le_card (fun w hw => by
            rw [mem_neighborFinset] at hw ⊢; rw [hRC_H C hCIso] at hw; exact hw.2))
      (fun C hCI => by
        rcases (hRC_I C hCI).2 with hmono | ⟨U, hU_sub, hU_card, hdegU⟩
        · exact Or.inl hmono
        · refine Or.inr ⟨U, hU_sub, hU_card, fun v hv => ?_⟩
          have hnb : (deleteVertsEdges R U).neighborFinset v = (deleteVertsEdges (RC C) U).neighborFinset v := by
            ext w; rw [mem_neighborFinset, mem_neighborFinset]
            simp only [deleteVertsEdges, R, (ConnectedComponent.mem_supp_iff _ _).mp hv]
          rw [← (deleteVertsEdges R U).card_neighborFinset_eq_degree, hnb, (deleteVertsEdges (RC C) U).card_neighborFinset_eq_degree]
          exact hdegU v)
      hred
    omega
  · have h1 := hcount_stars (d := m ⟨0, ht⟩) m (by omega) (G \ R) sdiff_le (IsoC \ I) capB
      (fun C hnotJ v hv => by
        by_cases hCI : C ∈ I
        · refine le_trans ?_ ((hRC_I C hCI).1 v)
          rw [← (G \ R).card_neighborFinset_eq_degree, ← (compSubgraph G {C} \ RC C).card_neighborFinset_eq_degree]
          exact Finset.card_le_card (fun w hw => by
            rw [mem_neighborFinset] at hw ⊢
            have hvC : G.connectedComponentMk v = C := (ConnectedComponent.mem_supp_iff _ _).mp hv
            exact ⟨⟨hw.1, Finset.mem_singleton.mpr hvC⟩, by simpa [R, hvC] using hw.2⟩)
        · have hnotIso : C ∉ IsoC := fun h => hnotJ (Finset.mem_sdiff.mpr ⟨h, hCI⟩)
          refine le_trans ?_ (hBH_deg v)
          rw [← (G \ R).card_neighborFinset_eq_degree, ← (compSubgraph G (Finset.univ \ IsoC) \ R_H).card_neighborFinset_eq_degree]
          exact Finset.card_le_card (fun w hw => by
            rw [mem_neighborFinset] at hw ⊢
            have hvC : G.connectedComponentMk v = C := (ConnectedComponent.mem_supp_iff _ _).mp hv
            refine ⟨⟨hw.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvC ▸ hnotIso⟩⟩, fun hRH => hw.2 ?_⟩
            show (RC (G.connectedComponentMk v)).Adj v w
            rw [hvC, hRC_H C hnotIso]
            exact ⟨⟨hw.1, Finset.mem_singleton.mpr hvC⟩, hRH⟩))
      (fun C hCJ => by
        rcases (hRC_J C hCJ).2 with hmono | ⟨U, hU_sub, hU_card, hdegU⟩
        · exact Or.inl hmono
        · refine Or.inr ⟨U, hU_sub, hU_card, fun v hv => ?_⟩
          have hnb : (deleteVertsEdges (G \ R) U).neighborFinset v =
              (deleteVertsEdges (compSubgraph G {C} \ RC C) U).neighborFinset v := by
            ext w; rw [mem_neighborFinset, mem_neighborFinset]
            simp only [deleteVertsEdges, sdiff_adj, R, compSubgraph, Finset.mem_singleton]
            rw [(ConnectedComponent.mem_supp_iff _ _).mp hv]
            exact ⟨fun ⟨⟨hG, hnot⟩, h1, h2⟩ => ⟨⟨⟨hG, rfl⟩, hnot⟩, h1, h2⟩,
              fun ⟨⟨⟨hG, _⟩, hnot⟩, h1, h2⟩ => ⟨⟨hG, hnot⟩, h1, h2⟩⟩
          rw [← (deleteVertsEdges (G \ R) U).card_neighborFinset_eq_degree, hnb,
              (deleteVertsEdges (compSubgraph G {C} \ RC C) U).card_neighborFinset_eq_degree]
          exact hdegU v)
      hblue
    omega

/-! ### Part 3: Star-Enhanced Strategy 2 (ALL `s, t ≥ 1`) -/

/-- **Star-Enhanced Strategy 2 Contradiction (ALL `s, t ≥ 1`)**:
When `IsoC \ I` cannot hold `q` top Blue stars and `I` alone cannot hold Red `F(s, n)`:
- If `Δ(H) ≤ m 0 - 1`, coloring `I` Red and `(IsoC \ I) ⊔ H` Blue yields a contradiction immediately.
- If `Δ(H) ≥ m 0`, picking a vertex `u ∈ H` with `d_H(u) ≥ m 0` and moving its `m 0`-star plus
  `eHR - m 0` extra edges of `H` to Red adds at most `2 * eHR - (m 0 - 1)` non-isolated vertices
  to Red (saving `m 0 - 1` vertices over `2 * eHR`), while leaving `e(H) - eHR` edges in Blue! -/
theorem even_D_star_strategy2_contradiction {N s t : ℕ} (_hs : 1 ≤ s) (ht : 1 ≤ t)
    (G : SimpleGraph (Fin N)) (n : Fin s → ℕ) (m : Fin t → ℕ)
    (hn1 : ∀ i, 1 ≤ n i) (hm1 : ∀ j, 1 ≤ m j) (hm0 : 2 ≤ m ⟨0, ht⟩)
    (IsoC I : Finset G.ConnectedComponent) (_hI_sub : I ⊆ IsoC)
    (hcapB : ∑ C ∈ IsoC \ I, C.supp.ncard / (m ⟨0, ht⟩ + 1) <
      (Finset.univ.filter (fun j : Fin t => m j = m ⟨0, ht⟩)).card)
    (hRed_only : (∑ C ∈ I, C.supp.ncard) < ∑ i : Fin s, (n i + 1) ∨
      (compSubgraph G I).edgeSet.ncard < ∑ i : Fin s, n i)
    (hHigh : (compSubgraph G (Finset.univ \ IsoC)).edgeSet.ncard < m ⟨0, ht⟩ ∨
      ∃ eHR : ℕ, m ⟨0, ht⟩ ≤ eHR ∧ eHR ≤ (compSubgraph G (Finset.univ \ IsoC)).edgeSet.ncard ∧
        ((∑ C ∈ I, C.supp.ncard) + (2 * eHR - (m ⟨0, ht⟩ - 1)) < ∑ i : Fin s, (n i + 1) ∨
          (compSubgraph G I).edgeSet.ncard + eHR < ∑ i : Fin s, n i) ∧
        ((∑ C ∈ IsoC \ I, C.supp.ncard) + 2 * ((compSubgraph G (Finset.univ \ IsoC)).edgeSet.ncard - eHR) < ∑ j : Fin t, (m j + 1) ∨
          (compSubgraph G (IsoC \ I)).edgeSet.ncard + ((compSubgraph G (Finset.univ \ IsoC)).edgeSet.ncard - eHR) < ∑ j : Fin t, m j)) :
    ¬ Arrows G (starForest s n) (starForest t m) := by
  let H := compSubgraph G (Finset.univ \ IsoC)
  intro hArr
  by_cases hlow : ∀ v : Fin N, H.degree v ≤ m ⟨0, ht⟩ - 1
  · -- Low-degree case: color `I` Red, `(IsoC \ I) ⊔ H` Blue!
    rcases hArr (compSubgraph G I) (compSubgraph_le G I) with hred | hblue
    · rcases hRed_only with hV | hE
      · have h1 := starForest_noniso_card_le hn1 hred
        have h2 := compSubgraph_noniso_le G I
        omega
      · have h1 := starForest_edgeSet_ncard_le hred; omega
    · have hB_le : (G \ compSubgraph G I) ≤ compSubgraph G (IsoC \ I) ⊔ H := by
        intro x y ⟨hG, hnotI⟩
        by_cases hxIso : G.connectedComponentMk x ∈ IsoC
        · left; exact ⟨hG, Finset.mem_sdiff.mpr ⟨hxIso, fun hI => hnotI ⟨hG, hI⟩⟩⟩
        · right; exact ⟨hG, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxIso⟩⟩
      have hblue' : (starForest t m).IsContained (compSubgraph G (IsoC \ I) ⊔ H) := by
        obtain ⟨c⟩ := hblue; exact ⟨⟨⟨c, fun h => hB_le (c.toHom.map_rel h)⟩, c.injective⟩⟩
      have hH_le' : H ≤ compSubgraph G (Finset.univ \ (IsoC \ I)) := fun x y hxy =>
        ⟨hxy.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hJ => (Finset.mem_sdiff.mp hxy.2).2 (Finset.mem_sdiff.mp hJ).1⟩⟩
      have h1 := top_stars_le_comp_capacity G H (IsoC \ I) m (by omega) hH_le' hlow hblue'
      omega
  · -- High-degree case: `∃ u, m 0 ≤ H.degree u`!
    push Not at hlow
    obtain ⟨u, hu⟩ := hlow
    have hmu : m ⟨0, ht⟩ ≤ H.degree u := by omega
    have hH_ge_m0 : m ⟨0, ht⟩ ≤ H.edgeSet.ncard := by
      have hsub : (H.neighborFinset u).image (fun w => s(u, w)) ⊆ H.edgeFinset := by
        intro e he; rcases Finset.mem_image.mp he with ⟨w, hw, rfl⟩
        exact mem_edgeFinset.mpr ((mem_neighborFinset _ _ _).mp hw)
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective] at h1
      · rw [H.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, H.coe_edgeFinset] at h1; omega
      · intro w₁ w₂ heq; simp only [Sym2.eq_iff] at heq
        rcases heq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    rcases hHigh with hlt | ⟨eHR, hm0_le, heHR_le, hRed, hBlue⟩
    · dsimp only [H] at hH_ge_m0; omega
    -- Pick `m 0` neighbors of `u` in `H` to form a star `EStar` of `m 0` edges (only `m 0 + 1` vertices!)
    have hnb_card : m ⟨0, ht⟩ ≤ (H.neighborFinset u).card := by rw [H.card_neighborFinset_eq_degree]; exact hmu
    obtain ⟨L, hL_sub, hL_card⟩ := Finset.exists_subset_card_eq hnb_card
    let EStar : Finset (Sym2 (Fin N)) := L.image (fun w => s(u, w))
    have hEStar_sub : EStar ⊆ H.edgeFinset := by
      intro e he; rcases Finset.mem_image.mp he with ⟨w, hw, rfl⟩
      exact mem_edgeFinset.mpr ((mem_neighborFinset _ _ _).mp (hL_sub hw))
    have hEStar_card : EStar.card = m ⟨0, ht⟩ := by
      rw [Finset.card_image_of_injective]
      · exact hL_card
      · intro w₁ w₂ heq; simp only [Sym2.eq_iff] at heq
        rcases heq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    have hrem_card : eHR - m ⟨0, ht⟩ ≤ (H.edgeFinset \ EStar).card := by
      have h1 := Finset.card_sdiff_add_card_eq_card hEStar_sub
      have hHe : H.edgeFinset.card = (compSubgraph G (Finset.univ \ IsoC)).edgeSet.ncard := by
        rw [← Set.ncard_coe_finset, H.coe_edgeFinset]
      omega
    obtain ⟨EExtra, hEExtra_sub, hEExtra_card⟩ := Finset.exists_subset_card_eq hrem_card
    let ER : Finset (Sym2 (Fin N)) := EStar ∪ EExtra
    have hER_disj : Disjoint EStar EExtra := Finset.disjoint_left.mpr (fun e h1 h2 => (Finset.mem_sdiff.mp (hEExtra_sub h2)).2 h1)
    have hER_sub : ER ⊆ H.edgeFinset := Finset.union_subset hEStar_sub (Finset.Subset.trans hEExtra_sub Finset.sdiff_subset)
    have hER_card : ER.card = eHR := by rw [Finset.card_union_of_disjoint hER_disj, hEStar_card, hEExtra_card]; omega
    let HStar : SimpleGraph (Fin N) := SimpleGraph.fromEdgeSet (EStar : Set (Sym2 (Fin N)))
    let HExtra : SimpleGraph (Fin N) := SimpleGraph.fromEdgeSet (EExtra : Set (Sym2 (Fin N)))
    let HR : SimpleGraph (Fin N) := SimpleGraph.fromEdgeSet (ER : Set (Sym2 (Fin N)))
    have hHR_adj : ∀ x y : Fin N, HR.Adj x y ↔ s(x, y) ∈ ER := by
      intro x y; simp only [HR, fromEdgeSet_adj, Finset.mem_coe]
      exact ⟨fun h => h.1, fun h => ⟨h, H.ne_of_adj (mem_edgeFinset.mp (hER_sub h))⟩⟩
    have hHR_le : HR ≤ H := fun x y h => mem_edgeFinset.mp (hER_sub ((hHR_adj x y).mp h))
    have hHR_edges : HR.edgeSet.ncard = eHR := by
      have hEq : HR.edgeSet = (ER : Set (Sym2 (Fin N))) := by
        ext e; induction e using Sym2.ind with | _ x y => rw [mem_edgeSet, Finset.mem_coe, hHR_adj]
      rw [hEq, Set.ncard_coe_finset, hER_card]
    have hHExtra_edges : HExtra.edgeSet.ncard = eHR - m ⟨0, ht⟩ := by
      have hEq : HExtra.edgeSet = (EExtra : Set (Sym2 (Fin N))) := by
        ext e; induction e using Sym2.ind with | _ x y =>
          simp only [HExtra, mem_edgeSet, fromEdgeSet_adj, Finset.mem_coe]
          exact ⟨fun h => h.1, fun h => ⟨h, H.ne_of_adj (mem_edgeFinset.mp (Finset.sdiff_subset (hEExtra_sub h)))⟩⟩
      rw [hEq, Set.ncard_coe_finset, hEExtra_card]
    -- Non-isolated vertices of `HR` are contained in `(insert u L) ∪ noniso(HExtra)`!
    have hnoniso_le_twice : ∀ (F : SimpleGraph (Fin N)),
        (Finset.univ.filter (fun v : Fin N => 1 ≤ F.degree v)).card ≤ 2 * F.edgeSet.ncard := by
      intro F
      have hhand := F.sum_degrees_eq_twice_card_edges
      have h1 : (Finset.univ.filter (fun v : Fin N => 1 ≤ F.degree v)).card ≤ ∑ v : Fin N, F.degree v := by
        calc (Finset.univ.filter (fun v : Fin N => 1 ≤ F.degree v)).card
            = ∑ _v ∈ Finset.univ.filter (fun v : Fin N => 1 ≤ F.degree v), 1 := by simp
          _ ≤ ∑ v ∈ Finset.univ.filter (fun v : Fin N => 1 ≤ F.degree v), F.degree v :=
              Finset.sum_le_sum (fun v hv => (Finset.mem_filter.mp hv).2)
          _ ≤ ∑ v : Fin N, F.degree v := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      rw [← Set.ncard_coe_finset F.edgeFinset, F.coe_edgeFinset] at hhand; omega
    have hHR_noniso : (Finset.univ.filter (fun v : Fin N => 1 ≤ HR.degree v)).card ≤ 2 * eHR - (m ⟨0, ht⟩ - 1) := by
      have hsub : Finset.univ.filter (fun v : Fin N => 1 ≤ HR.degree v) ⊆
          insert u L ∪ Finset.univ.filter (fun v : Fin N => 1 ≤ HExtra.degree v) := by
        intro v hv; have hpos := (Finset.mem_filter.mp hv).2
        rw [← HR.card_neighborFinset_eq_degree] at hpos
        obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
        have hmem := (hHR_adj v w).mp ((mem_neighborFinset _ _ _).mp hw)
        rcases Finset.mem_union.mp hmem with hst | hex
        · apply Finset.mem_union_left; rcases Finset.mem_image.mp hst with ⟨z, hzL, heq⟩
          simp only [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem hzL
        · apply Finset.mem_union_right; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [← HExtra.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨w, (mem_neighborFinset _ _ _).mpr ⟨hex, H.ne_of_adj (mem_edgeFinset.mp (Finset.sdiff_subset (hEExtra_sub hex)))⟩⟩
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_union_le (insert u L) (Finset.univ.filter (fun v : Fin N => 1 ≤ HExtra.degree v))
      have h3 : (insert u L).card ≤ L.card + 1 := Finset.card_insert_le u L
      have h4 : (Finset.univ.filter (fun v : Fin N => 1 ≤ HExtra.degree v)).card ≤ 2 * HExtra.edgeSet.ncard := by
        convert hnoniso_le_twice HExtra
      omega
    let R : SimpleGraph (Fin N) := compSubgraph G I ⊔ HR
    have hRle : R ≤ G := sup_le (compSubgraph_le G I) (le_trans hHR_le (compSubgraph_le G _))
    rcases hArr R hRle with hred | hblue
    · rcases hRed with hV | hE
      · have h1 := starForest_noniso_card_le hn1 hred
        have hsub : Finset.univ.filter (fun v : Fin N => 1 ≤ R.degree v) ⊆
            Finset.univ.filter (fun v : Fin N => 1 ≤ (compSubgraph G I).degree v) ∪
            Finset.univ.filter (fun v : Fin N => 1 ≤ HR.degree v) := by
          intro v hv; have hpos := (Finset.mem_filter.mp hv).2
          rw [← R.card_neighborFinset_eq_degree] at hpos
          obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
          rcases (mem_neighborFinset _ _ _).mp hw with hI | hHR'
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              rw [← (compSubgraph G I).card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨w, (mem_neighborFinset _ _ _).mpr hI⟩⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              rw [← HR.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨w, (mem_neighborFinset _ _ _).mpr hHR'⟩⟩)
        have h2 := Finset.card_le_card hsub
        have h3 := Finset.card_union_le (Finset.univ.filter (fun v : Fin N => 1 ≤ (compSubgraph G I).degree v))
          (Finset.univ.filter (fun v : Fin N => 1 ≤ HR.degree v))
        have h4 := compSubgraph_noniso_le G I
        omega
      · have h1 := starForest_edgeSet_ncard_le hred
        have hunion : R.edgeSet ⊆ (compSubgraph G I).edgeSet ∪ HR.edgeSet := by
          intro e he; induction e using Sym2.ind with | _ x y =>
            rw [mem_edgeSet] at he; exact he.elim (fun h => Or.inl h) (fun h => Or.inr h)
        have h2 := le_trans (Set.ncard_le_ncard hunion (Set.toFinite _)) (Set.ncard_union_le _ _)
        omega
    · let HB : SimpleGraph (Fin N) := H \ HR
      have hHB_edges : HB.edgeSet.ncard = H.edgeSet.ncard - eHR := by
        have hdisj : Disjoint HB.edgeSet HR.edgeSet := by
          rw [Set.disjoint_left]; intro e h1 h2; induction e using Sym2.ind with | _ x y => exact h1.2 h2
        have hunion : HB.edgeSet ∪ HR.edgeSet = H.edgeSet := by
          ext e; induction e using Sym2.ind with | _ x y =>
            simp only [Set.mem_union, mem_edgeSet, HB, sdiff_adj]
            exact ⟨fun h => h.elim And.left (fun hr => hHR_le hr), fun hh => by by_cases hr : HR.Adj x y; exact Or.inr hr; exact Or.inl ⟨hh, hr⟩⟩
        have hsum := Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)
        rw [hunion, hHR_edges] at hsum; omega
      dsimp only [H] at hHB_edges
      have hB_le : (G \ R) ≤ compSubgraph G (IsoC \ I) ⊔ HB := by
        intro x y ⟨hG, hnotR⟩
        by_cases hxIso : G.connectedComponentMk x ∈ IsoC
        · left; exact ⟨hG, Finset.mem_sdiff.mpr ⟨hxIso, fun hI => hnotR (Or.inl ⟨hG, hI⟩)⟩⟩
        · right; exact ⟨⟨hG, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxIso⟩⟩, fun hHR' => hnotR (Or.inr hHR')⟩
      have hblue' : (starForest t m).IsContained (compSubgraph G (IsoC \ I) ⊔ HB) := by
        obtain ⟨c⟩ := hblue; exact ⟨⟨⟨c, fun h => hB_le (c.toHom.map_rel h)⟩, c.injective⟩⟩
      rcases hBlue with hV | hE
      · have h1 := starForest_noniso_card_le hm1 hblue'
        have hsub : Finset.univ.filter (fun v : Fin N => 1 ≤ (compSubgraph G (IsoC \ I) ⊔ HB).degree v) ⊆
            Finset.univ.filter (fun v : Fin N => 1 ≤ (compSubgraph G (IsoC \ I)).degree v) ∪
            Finset.univ.filter (fun v : Fin N => 1 ≤ HB.degree v) := by
          intro v hv; have hpos := (Finset.mem_filter.mp hv).2
          rw [← (compSubgraph G (IsoC \ I) ⊔ HB).card_neighborFinset_eq_degree] at hpos
          obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
          rcases (mem_neighborFinset _ _ _).mp hw with hJ | hHB'
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              rw [← (compSubgraph G (IsoC \ I)).card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨w, (mem_neighborFinset _ _ _).mpr hJ⟩⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              rw [← HB.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨w, (mem_neighborFinset _ _ _).mpr hHB'⟩⟩)
        have h2 := Finset.card_le_card hsub
        have h3 := Finset.card_union_le (Finset.univ.filter (fun v : Fin N => 1 ≤ (compSubgraph G (IsoC \ I)).degree v))
          (Finset.univ.filter (fun v : Fin N => 1 ≤ HB.degree v))
        have h4 := compSubgraph_noniso_le G (IsoC \ I)
        have h5 : (Finset.univ.filter (fun v : Fin N => 1 ≤ HB.degree v)).card ≤ 2 * HB.edgeSet.ncard := by
          convert hnoniso_le_twice HB
        have h1' : ∑ j : Fin t, (m j + 1) ≤ (Finset.univ.filter (fun v : Fin N => 1 ≤ (compSubgraph G (IsoC \ I) ⊔ HB).degree v)).card := by
          convert h1
        omega
      · have h1 := starForest_edgeSet_ncard_le hblue'
        have hunion : (compSubgraph G (IsoC \ I) ⊔ HB).edgeSet ⊆ (compSubgraph G (IsoC \ I)).edgeSet ∪ HB.edgeSet := by
          intro e he; induction e using Sym2.ind with | _ x y =>
            rw [mem_edgeSet] at he; exact he.elim (fun h => Or.inl h) (fun h => Or.inr h)
        have h2 := le_trans (Set.ncard_le_ncard hunion (Set.toFinite _)) (Set.ncard_union_le _ _)
        omega

end GeneralLovaszPeel

end Erdos561
