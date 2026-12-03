module

public import Erdos561.Engine.IteratedLovasz

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-! ### 1. Lightweight Odd Degree-D Component Structure (`OddDegDComp`) -/

/-- Certified properties of an odd connected `V_D`-component `K` with small boundary deficit. -/
structure OddDegDComp {N : ℕ} (G : SimpleGraph (Fin N)) (D : ℕ) (K : Finset (Fin N)) : Prop where
  hconn : IsConnOn G K
  hodd : Odd K.card
  hge : D + 1 ≤ K.card
  hge_odd : Odd D → D + 2 ≤ K.card
  hdeg_G : ∀ v ∈ K, G.degree v = D
  hb_le : bdryDef G D K ≤ D - 2
  hb_par : (D - bdryDef G D K) % 2 = 0

lemma oddDegDComp_card_eq {N D : ℕ} {G : SimpleGraph (Fin N)} {K : Finset (Fin N)}
    (hK : OddDegDComp G D K) : K.card = 2 * ((K.card - 1) / 2) + 1 := by
  rcases hK.hodd with ⟨w, hw⟩; omega

lemma oddDegDComp_edges {N D : ℕ} {G : SimpleGraph (Fin N)} {K : Finset (Fin N)}
    (hK : OddDegDComp G D K) :
    (inducedOn G K).edgeSet.ncard = D * ((K.card - 1) / 2) + (D - bdryDef G D K) / 2 := by
  have h2 := inducedOn_twice_edges G K
  have hdeg_le : ∀ v ∈ K, degIn G K v ≤ D := fun v hv => by
    have hle : degIn G K v ≤ G.degree v := by
      rw [← G.card_neighborFinset_eq_degree]; unfold degIn
      exact Finset.card_le_card (fun w hw => by rw [mem_neighborFinset]; exact (Finset.mem_filter.mp hw).2)
    rw [hK.hdeg_G v hv] at hle; exact hle
  have hsum : ∑ v ∈ K, degIn G K v + bdryDef G D K = D * K.card := by
    unfold bdryDef
    rw [← Finset.sum_add_distrib]
    calc ∑ v ∈ K, (degIn G K v + (D - degIn G K v)) = ∑ _v ∈ K, D :=
          Finset.sum_congr rfl (fun v hv => by have := hdeg_le v hv; omega)
      _ = D * K.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hcard := oddDegDComp_card_eq hK
  rw [hcard] at hsum
  have hpar := hK.hb_par
  have hble := hK.hb_le
  have hmul : D * (2 * ((K.card - 1) / 2) + 1) = 2 * (D * ((K.card - 1) / 2)) + D := by ring
  omega

lemma inducedOn_delIntEdges_of_disjoint {N : ℕ} (G : SimpleGraph (Fin N))
    {K₁ K₂ : Finset (Fin N)} (hd : Disjoint K₁ K₂) :
    inducedOn (delIntEdges G K₁) K₂ = inducedOn G K₂ := by
  ext u v
  simp only [inducedOn_adj, delIntEdges_adj]
  refine ⟨fun ⟨hu, hv, hG, _⟩ => ⟨hu, hv, hG⟩, fun ⟨hu, hv, hG⟩ => ⟨hu, hv, hG, ?_⟩⟩
  rintro ⟨hu1, _⟩
  exact Finset.disjoint_left.mp hd hu1 hu

lemma delIntEdgesList_edges_sum {N : ℕ} (G : SimpleGraph (Fin N))
    (Ks : List (Finset (Fin N))) (hdisj : Ks.Pairwise Disjoint) :
    G.edgeSet.ncard = (Ks.map (fun K => (inducedOn G K).edgeSet.ncard)).sum +
      (delIntEdgesList G Ks).edgeSet.ncard := by
  induction Ks generalizing G with
  | nil => simp [delIntEdgesList]
  | cons K L ih =>
    rw [List.pairwise_cons] at hdisj
    have hstep := delIntEdges_edges G K
    have hih := ih (delIntEdges G K) hdisj.2
    have hmap : L.map (fun C => (inducedOn (delIntEdges G K) C).edgeSet.ncard) =
        L.map (fun C => (inducedOn G C).edgeSet.ncard) :=
      List.map_congr_left (fun C hC => by rw [inducedOn_delIntEdges_of_disjoint G (hdisj.1 C hC)])
    rw [hmap] at hih
    simp only [delIntEdgesList, List.map_cons, List.sum_cons]
    omega

lemma delIntEdgesList_le_delIntEdges_mem {N : ℕ} (G : SimpleGraph (Fin N))
    (Ks : List (Finset (Fin N))) {K : Finset (Fin N)} (hK : K ∈ Ks) :
    delIntEdgesList G Ks ≤ delIntEdges G K := by
  induction Ks generalizing G with
  | nil => cases hK
  | cons K' L ih =>
    simp only [delIntEdgesList]
    rcases List.mem_cons.mp hK with rfl | hmem
    · exact delIntEdgesList_le (delIntEdges G K) L
    · exact le_trans (ih (delIntEdges G K') hmem) (fun u v h => by
        rw [delIntEdges_adj] at h ⊢; exact ⟨(delIntEdges_le G K') h.1, h.2⟩)

lemma delIntEdgesList_deg_le_bdry {N D : ℕ} {G : SimpleGraph (Fin N)}
    (Ks : List (Finset (Fin N))) {K : Finset (Fin N)} (hK : K ∈ Ks)
    (hdegG : ∀ v ∈ K, G.degree v = D) {v : Fin N} (hv : v ∈ K) :
    (delIntEdgesList G Ks).degree v ≤ bdryDef G D K := by
  have hle1 : (delIntEdgesList G Ks).degree v ≤ (delIntEdges G K).degree v := by
    rw [← (delIntEdgesList G Ks).card_neighborFinset_eq_degree, ← (delIntEdges G K).card_neighborFinset_eq_degree]
    exact Finset.card_le_card (fun w hw => by
      rw [mem_neighborFinset] at hw ⊢; exact delIntEdgesList_le_delIntEdges_mem G Ks hK hw)
  have hdeg_in := delIntEdges_degree_inside G K v hv
  have hvG := hdegG v hv
  have hle2 : D - degIn G K v ≤ bdryDef G D K :=
    Finset.single_le_sum (f := fun u => D - degIn G K u) (fun _ _ => Nat.zero_le _) hv
  omega

/-! ### 2. Matching Covering `V_D` Gives a `(1, D - 1)`-Coloring (`tauAB_le_vd_uncovered`) -/

/-- Deleting the `V_D`-vertices left uncovered by any matching `M ≤ G` leaves a `(1, D - 1)`-colorable
graph, so `tauAB G 1 (D - 1) ≤ |{v ∈ V_D | M.degree v = 0}|`. -/
lemma tauAB_le_vd_uncovered {N D : ℕ} (hD : 1 ≤ D) {G M : SimpleGraph (Fin N)}
    (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    (hMG : M ≤ G) (hMdeg : ∀ v : Fin N, M.degree v ≤ 1) :
    tauAB G 1 (D - 1) ≤ (Finset.univ.filter (fun v : Fin N => G.degree v = D ∧ M.degree v = 0)).card := by
  let U : Finset (Fin N) := Finset.univ.filter (fun v : Fin N => G.degree v = D ∧ M.degree v = 0)
  have hMle : M ≤ deleteVertsEdges G U := by
    intro u v huv
    have hu0 : M.degree u ≠ 0 := by
      rw [← M.card_neighborFinset_eq_degree]
      exact Finset.card_ne_zero.mpr ⟨v, (mem_neighborFinset _ _ _).mpr huv⟩
    have hv0 : M.degree v ≠ 0 := by
      rw [← M.card_neighborFinset_eq_degree]
      exact Finset.card_ne_zero.mpr ⟨u, (mem_neighborFinset _ _ _).mpr huv.symm⟩
    refine ⟨hMG huv, ?_, ?_⟩
    · intro hu; exact hu0 (Finset.mem_filter.mp hu).2.2
    · intro hv; exact hv0 (Finset.mem_filter.mp hv).2.2
  have hcol : HasABColoring (deleteVertsEdges G U) 1 (D - 1) := by
    refine ⟨M, hMle, fun v => by convert hMdeg v, fun v => ?_⟩
    have hsplit : (deleteVertsEdges G U \ M).degree v + M.degree v = (deleteVertsEdges G U).degree v := by
      rw [← (deleteVertsEdges G U \ M).card_neighborFinset_eq_degree,
          ← M.card_neighborFinset_eq_degree,
          ← (deleteVertsEdges G U).card_neighborFinset_eq_degree]
      have hdisj : Disjoint ((deleteVertsEdges G U \ M).neighborFinset v) (M.neighborFinset v) := by
        rw [Finset.disjoint_left]; intro w h1 h2
        rw [mem_neighborFinset, sdiff_adj] at h1; rw [mem_neighborFinset] at h2
        exact h1.2 h2
      have hunion : (deleteVertsEdges G U \ M).neighborFinset v ∪ M.neighborFinset v =
          (deleteVertsEdges G U).neighborFinset v := by
        ext w; simp only [Finset.mem_union, mem_neighborFinset, sdiff_adj]
        exact ⟨fun h => h.elim (fun h1 => h1.1) (fun h2 => hMle h2),
          fun h => by by_cases hm : M.Adj v w; exact Or.inr hm; exact Or.inl ⟨h, hm⟩⟩
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hGU_le : (deleteVertsEdges G U).degree v ≤ G.degree v := by
      rw [← (deleteVertsEdges G U).card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
      exact Finset.card_le_card (fun w hw => by rw [mem_neighborFinset] at hw ⊢; exact hw.1)
    have hGv := hdeg v
    by_cases hvD : G.degree v = D
    · by_cases hvM : M.degree v = 0
      · have hvU : v ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvD, hvM⟩
        have hGU0 : (deleteVertsEdges G U).degree v = 0 := by
          rw [← (deleteVertsEdges G U).card_neighborFinset_eq_degree, Finset.card_eq_zero,
              Finset.eq_empty_iff_forall_notMem]
          intro w hw; rw [mem_neighborFinset] at hw; exact hw.2.1 hvU
        omega
      · omega
    · omega
  exact tauAB_le_of_coloring hcol

/-! ### 3. Double-Copy + `4 * N`-Clique Gadget & `V_D`-Tutte–Berge Barrier -/

/-- Vertex type for the double-copy + `4 * N`-clique gadget: `(Bool × Fin N) ⊕ Fin (4 * N)`. -/
abbrev VDGadgetVert (N : ℕ) := (Bool × Fin N) ⊕ Fin (4 * N)

/-- Double-copy + `4 * N`-clique gadget: two disjoint copies of `G` (`false`, `true`) plus a
`4 * N`-clique `Z` joined to every `V_low` vertex (`G.degree v < D`) in both copies. -/
def vdGadget {N : ℕ} (G : SimpleGraph (Fin N)) (D : ℕ) : SimpleGraph (VDGadgetVert N) where
  Adj x y := match x, y with
    | .inl (b₁, u), .inl (b₂, v) => b₁ = b₂ ∧ G.Adj u v
    | .inl (_, u), .inr _ => G.degree u < D
    | .inr _, .inl (_, v) => G.degree v < D
    | .inr z₁, .inr z₂ => z₁ ≠ z₂
  symm := ⟨by
    rintro (⟨b₁, u⟩ | z₁) (⟨b₂, v⟩ | z₂) h
    · exact ⟨h.1.symm, h.2.symm⟩
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by
    rintro (⟨b, u⟩ | z) h
    · exact G.loopless.irrefl u h.2
    · exact h rfl⟩

/-- The `Finset` of odd connected components of `G - S` whose vertices all have `G`-degree `D`. -/
noncomputable def vdOddComps {N : ℕ} (G : SimpleGraph (Fin N)) (D : ℕ) (S : Finset (Fin N)) :
    Finset (Finset (Fin N)) :=
  let Γ := ((⊤ : G.Subgraph).deleteVerts (S : Set (Fin N))).coe
  (Γ.oddComponents.toFinset.image (fun c => c.supp.toFinset.image Subtype.val)).filter
    (fun K => ∀ v ∈ K, G.degree v = D)

private lemma oddCompCount_add_card_le {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (A : Finset W) :
    oddCompCount H A + A.card ≤ Fintype.card W := by
  let Γ := ((⊤ : H.Subgraph).deleteVerts (A : Set W)).coe
  let OddC : Finset Γ.ConnectedComponent := Γ.oddComponents.toFinset
  have hcard : oddCompCount H A = OddC.card := by
    unfold oddCompCount; rw [Set.ncard_eq_toFinset_card']
  choose f hf using fun c : {c // c ∈ OddC} => c.1.exists_rep
  have hinj : Function.Injective (fun c => (f c).1) := fun c₁ c₂ hEq => by
    apply Subtype.ext
    rw [← hf c₁, ← hf c₂]
    exact congrArg Γ.connectedComponentMk (Subtype.ext hEq)
  have hsub : Finset.univ.image (fun c => (f c).1) ⊆ Finset.univ \ A := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨c, _, rfl⟩
    have hxV := (f c).2
    simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff, Set.mem_univ,
      Finset.mem_coe, true_and] at hxV
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxV⟩
  have hle : OddC.card ≤ (Finset.univ \ A).card := by
    calc OddC.card = Fintype.card {c // c ∈ OddC} := (Fintype.card_coe _).symm
      _ = (Finset.univ.image (fun c => (f c).1)).card := by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
      _ ≤ (Finset.univ \ A).card := Finset.card_le_card hsub
  have hsdiff : (Finset.univ \ A).card + A.card = Fintype.card W := by
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ]
  omega

/-- Transport `exists_tutte_berge_barrier` along `e : W ≃ Fin M` to obtain a Tutte–Berge barrier
`A : Finset W` and a matching `M_W ≤ H` on `W` with `2 * |E(M_W)| + oddCompCount H A = |W| + |A|`. -/
private lemma exists_tutte_berge_fintype {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) :
    ∃ (A : Finset W) (M : SimpleGraph W),
      M ≤ H ∧ (∀ x : W, M.degree x ≤ 1) ∧
      2 * M.edgeSet.ncard + oddCompCount H A = Fintype.card W + A.card := by
  let e : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let H' : SimpleGraph (Fin (Fintype.card W)) := H.comap e.symm
  obtain ⟨A', hA'⟩ := exists_tutte_berge_barrier H'
  obtain ⟨M', hM'le, hM'deg, hM'card⟩ := hasMatchingOfSize_matchingNum H'
  let A : Finset W := A'.image e.symm
  let M : SimpleGraph W := M'.comap e
  have hA_card : A.card = A'.card := Finset.card_image_of_injective _ e.symm.injective
  have hM_le : M ≤ H := fun u v h => by
    have h1 := hM'le h
    simpa [H'] using h1
  have hM_deg : ∀ x : W, M.degree x ≤ 1 := fun x => by
    rw [← M.card_neighborFinset_eq_degree]
    have hle : (M.neighborFinset x).card ≤ (M'.neighborFinset (e x)).card := by
      rw [← Finset.card_image_of_injective (M.neighborFinset x) e.injective]
      exact Finset.card_le_card (fun y hy => by
        rcases Finset.mem_image.mp hy with ⟨w, hw, rfl⟩
        exact (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset M x w).mp hw))
    rw [M'.card_neighborFinset_eq_degree] at hle
    exact le_trans hle (hM'deg (e x))
  have hM_card : M.edgeSet.ncard = M'.edgeSet.ncard := by
    let iso : M ≃g M' := { toEquiv := e, map_rel_iff' := fun {_ _} => Iff.rfl }
    rw [← M.coe_edgeFinset, Set.ncard_coe_finset, ← M'.coe_edgeFinset, Set.ncard_coe_finset]
    refine Finset.card_bij (fun s _ => s.map e) ?_ ?_ ?_
    · intro s hs
      induction s using Sym2.ind with | _ u v =>
      rw [mem_edgeFinset, mem_edgeSet] at hs
      rw [mem_edgeFinset, Sym2.map_mk, mem_edgeSet]; exact hs
    · intro s₁ _ s₂ _ hEq
      exact (Sym2.map.injective e.injective) hEq
    · intro s' hs'
      induction s' using Sym2.ind with | _ a b =>
      rw [mem_edgeFinset, mem_edgeSet] at hs'
      refine ⟨s(e.symm a, e.symm b), ?_, by simp⟩
      rw [mem_edgeFinset, mem_edgeSet]; simpa [M] using hs'
  have hodd_eq : oddCompCount H A = oddCompCount H' A' := by
    unfold oddCompCount
    let Γ := ((⊤ : H.Subgraph).deleteVerts (A : Set W)).coe
    let Γ' := ((⊤ : H'.Subgraph).deleteVerts (A' : Set (Fin (Fintype.card W)))).coe
    have hmemA : ∀ x : W, x ∈ A ↔ e x ∈ A' := fun x => by
      simp only [A, Finset.mem_image]
      exact ⟨fun ⟨y, hy, hEq⟩ => by rw [← hEq, e.apply_symm_apply]; exact hy,
             fun h => ⟨e x, h, e.symm_apply_apply x⟩⟩
    let iso : Γ ≃g Γ' :=
      { toFun := fun x => ⟨e x.1, by
          have hx := x.2; simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff,
            Set.mem_univ, Finset.mem_coe, true_and] at hx ⊢; rwa [← hmemA]⟩
        invFun := fun y => ⟨e.symm y.1, by
          have hy := y.2; simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff,
            Set.mem_univ, Finset.mem_coe, true_and] at hy ⊢; rw [hmemA, e.apply_symm_apply]; exact hy⟩
        left_inv := fun ⟨x, _⟩ => Subtype.ext (e.symm_apply_apply x)
        right_inv := fun ⟨y, _⟩ => Subtype.ext (e.apply_symm_apply y)
        map_rel_iff' := by
          rintro ⟨x, hx⟩ ⟨y, hy⟩
          simp only [Γ, Γ', Subgraph.coe_adj, Subgraph.deleteVerts_adj, Subgraph.top_adj,
            Finset.mem_coe, H', comap_adj]
          have hx' : x ∉ A := by simpa using hx
          have hy' : y ∉ A := by simpa using hy
          have hxe : e x ∉ A' := by rwa [← hmemA]
          have hye : e y ∉ A' := by rwa [← hmemA]
          simp [hx', hy', hxe, hye] }
    exact oddComponents_ncard_eq_of_iso iso
  exact ⟨A, M, hM_le, hM_deg, by omega⟩

/-- One-copy injection: odd components of `Gp - Ap` lying in copy `b : Bool` inject into
`vdOddComps G D A_b`! -/
private lemma oddRestCopy_card_le {N D : ℕ} {G : SimpleGraph (Fin N)}
    (Ap : Finset (VDGadgetVert N)) (b : Bool)
    (S_c : Finset ((⊤ : (vdGadget G D).Subgraph).deleteVerts (Ap : Set (VDGadgetVert N))).coe.ConnectedComponent)
    (hodd : ∀ c ∈ S_c, c ∈ ((⊤ : (vdGadget G D).Subgraph).deleteVerts (Ap : Set (VDGadgetVert N))).coe.oddComponents)
    (hcopy : ∀ c ∈ S_c, ∀ x, x ∈ c.supp → ∃ v : Fin N, x.1 = Sum.inl (b, v) ∧ G.degree v = D) :
    S_c.card ≤ (vdOddComps G D (Finset.univ.filter (fun v : Fin N => Sum.inl (b, v) ∈ Ap))).card := by
  let Gp := vdGadget G D
  let Γp := ((⊤ : Gp.Subgraph).deleteVerts (Ap : Set (VDGadgetVert N))).coe
  let Ab : Finset (Fin N) := Finset.univ.filter (fun v : Fin N => Sum.inl (b, v) ∈ Ap)
  let Γb := ((⊤ : G.Subgraph).deleteVerts (Ab : Set (Fin N))).coe
  let toSet : Γp.ConnectedComponent → Finset (Fin N) := fun c =>
    (c.supp.toFinset.image Subtype.val).biUnion (fun x => match x with
      | .inl (b', v) => if b' = b then {v} else ∅
      | .inr _ => ∅)
  have hmem_toSet : ∀ c ∈ S_c, ∀ v : Fin N,
      v ∈ toSet c ↔ ∃ x : ((⊤ : Gp.Subgraph).deleteVerts (Ap : Set (VDGadgetVert N))).verts,
        x ∈ c.supp ∧ x.1 = Sum.inl (b, v) := by
    intro c _ v
    simp only [toSet, Finset.mem_biUnion, Finset.mem_image, Set.mem_toFinset]
    constructor
    · rintro ⟨x, ⟨xv, hxv, rfl⟩, hv⟩
      rcases hx : xv.1 with ⟨b', u⟩ | z
      · simp only [hx] at hv
        split_ifs at hv with hb
        · subst hb; rw [Finset.mem_singleton] at hv; subst hv; exact ⟨xv, hxv, hx⟩
        · simp at hv
      · simp [hx] at hv
    · rintro ⟨xv, hxv, hEq⟩
      exact ⟨xv.1, ⟨xv, hxv, rfl⟩, by simp [hEq]⟩
  have himg_sub : S_c.image toSet ⊆ vdOddComps G D Ab := by
    intro K hK
    rcases Finset.mem_image.mp hK with ⟨c, hc, rfl⟩
    obtain ⟨x₀, hx₀⟩ := c.exists_rep
    have hx₀s : x₀ ∈ c.supp := by rw [ConnectedComponent.mem_supp_iff]; exact hx₀
    obtain ⟨v₀, hv₀Eq, _⟩ := hcopy c hc x₀ hx₀s
    have hv₀_notAb : v₀ ∉ Ab := fun h => by
      have hAp' := (Finset.mem_filter.mp h).2; rw [← hv₀Eq] at hAp'
      have hxV := x₀.2; simp at hxV; exact hxV hAp'
    let v₀g : ((⊤ : G.Subgraph).deleteVerts (Ab : Set (Fin N))).verts := ⟨v₀, by simp [hv₀_notAb]⟩
    let cb : Γb.ConnectedComponent := Γb.connectedComponentMk v₀g
    have hsupp_eq : toSet c = cb.supp.toFinset.image Subtype.val := by
      ext v
      rw [hmem_toSet c hc v, Finset.mem_image]
      constructor
      · rintro ⟨xv, hxv, hEq⟩
        have hv_notAb : v ∉ Ab := fun h => by
          have hAp' := (Finset.mem_filter.mp h).2; rw [← hEq] at hAp'
          have hxV := xv.2; simp at hxV; exact hxV hAp'
        let vg : ((⊤ : G.Subgraph).deleteVerts (Ab : Set (Fin N))).verts := ⟨v, by simp [hv_notAb]⟩
        refine ⟨vg, Set.mem_toFinset.mpr ?_, rfl⟩
        rw [ConnectedComponent.mem_supp_iff]
        have hreach : Γp.Reachable x₀ xv := ConnectedComponent.eq.mp
          (hx₀.trans ((ConnectedComponent.mem_supp_iff c xv).mp hxv).symm)
        rcases hreach with ⟨w⟩
        have hwalk : ∀ {a d : ((⊤ : Gp.Subgraph).deleteVerts (Ap : Set (VDGadgetVert N))).verts},
            Γp.Walk a d → a ∈ c.supp →
            ∀ (ag dg : ((⊤ : G.Subgraph).deleteVerts (Ab : Set (Fin N))).verts),
              a.1 = Sum.inl (b, ag.1) → d.1 = Sum.inl (b, dg.1) → Γb.Reachable ag dg := by
          intro a d w'
          induction w' with
          | nil =>
            intro _ ag dg ha hd
            have hEq' : ag.1 = dg.1 := by
              have h1 := Sum.inl.inj (ha.symm.trans hd); exact congrArg Prod.snd h1
            rw [Subtype.ext hEq']
          | @cons u y _ huy _ ih =>
            intro hu ag dg ha hd
            have hy : y ∈ c.supp := by
              rw [ConnectedComponent.mem_supp_iff] at hu ⊢
              exact (ConnectedComponent.eq.mpr huy.reachable.symm).trans hu
            obtain ⟨yv, hyvEq, _⟩ := hcopy c hc y hy
            have hyv_notAb : yv ∉ Ab := fun h => by
              have hAp' := (Finset.mem_filter.mp h).2; rw [← hyvEq] at hAp'
              have hyV := y.2; simp at hyV; exact hyV hAp'
            let yg : ((⊤ : G.Subgraph).deleteVerts (Ab : Set (Fin N))).verts := ⟨yv, by simp [hyv_notAb]⟩
            have hadj : Γb.Adj ag yg := by
              refine ⟨ag.2, yg.2, ?_⟩
              have hGp : Gp.Adj (Sum.inl (b, ag.1)) (Sum.inl (b, yg.1)) := by
                rw [← ha, ← hyvEq]; exact huy.2.2
              exact hGp.2
            exact hadj.reachable.trans (ih hy yg dg hyvEq hd)
        exact (ConnectedComponent.eq.mpr (hwalk w hx₀s v₀g vg hv₀Eq hEq)).symm
      · rintro ⟨vg, hvg, rfl⟩
        have hvg_supp : vg ∈ cb.supp := Set.mem_toFinset.mp hvg
        have hreach : Γb.Reachable v₀g vg := ConnectedComponent.eq.mp
          ((ConnectedComponent.mem_supp_iff cb vg).mp hvg_supp).symm
        rcases hreach with ⟨w⟩
        have hwalkp : ∀ {ag dg : ((⊤ : G.Subgraph).deleteVerts (Ab : Set (Fin N))).verts},
            Γb.Walk ag dg →
            ∃ (dv : ((⊤ : Gp.Subgraph).deleteVerts (Ap : Set (VDGadgetVert N))).verts),
              dv.1 = Sum.inl (b, dg.1) ∧
              ∀ (av : ((⊤ : Gp.Subgraph).deleteVerts (Ap : Set (VDGadgetVert N))).verts),
                av.1 = Sum.inl (b, ag.1) → Γp.Reachable av dv := by
          intro ag dg w'
          induction w' with
          | @nil ug =>
            have hnotAp : Sum.inl (b, ug.1) ∉ Ap := fun h => by
              have hA := ug.2; simp [Ab] at hA; exact hA h
            refine ⟨⟨Sum.inl (b, ug.1), by simp [hnotAp]⟩, rfl, fun av hav => ?_⟩
            have hEq : av = ⟨Sum.inl (b, ug.1), by simp [hnotAp]⟩ := Subtype.ext hav
            rw [hEq]
          | @cons ug yg _ huy _ ih =>
            obtain ⟨dv, hdv, hih⟩ := ih
            have hy_notAp : Sum.inl (b, yg.1) ∉ Ap := fun h => by
              have hY := yg.2; simp [Ab] at hY; exact hY h
            let yv : ((⊤ : Gp.Subgraph).deleteVerts (Ap : Set (VDGadgetVert N))).verts :=
              ⟨Sum.inl (b, yg.1), by simp [hy_notAp]⟩
            refine ⟨dv, hdv, fun av hav => ?_⟩
            have hadjp : Γp.Adj av yv := by
              refine ⟨av.2, yv.2, ?_⟩
              rw [hav]; exact ⟨rfl, huy.2.2⟩
            exact hadjp.reachable.trans (hih yv rfl)
        obtain ⟨dv, hdv, hreachp⟩ := hwalkp w
        have hdv_supp : dv ∈ c.supp := by
          rw [ConnectedComponent.mem_supp_iff]
          exact (ConnectedComponent.eq.mpr (hreachp x₀ hv₀Eq)).symm.trans hx₀
        exact ⟨dv, hdv_supp, hdv⟩
    have hcard_eq : (toSet c).card = c.supp.ncard := by
      rw [Set.ncard_eq_toFinset_card']
      refine Finset.card_bij (fun v hv => Classical.choose ((hmem_toSet c hc v).mp hv)) ?_ ?_ ?_
      · intro v hv; exact Set.mem_toFinset.mpr (Classical.choose_spec ((hmem_toSet c hc v).mp hv)).1
      · intro v₁ hv₁ v₂ hv₂ hEq
        have h1 := (Classical.choose_spec ((hmem_toSet c hc v₁).mp hv₁)).2
        have h2 := (Classical.choose_spec ((hmem_toSet c hc v₂).mp hv₂)).2
        exact congrArg Prod.snd (Sum.inl.inj (h1.symm.trans ((congrArg Subtype.val hEq).trans h2)))
      · intro xv hxv
        have hxs : xv ∈ c.supp := Set.mem_toFinset.mp hxv
        obtain ⟨v, hvEq, _⟩ := hcopy c hc xv hxs
        have hv : v ∈ toSet c := (hmem_toSet c hc v).mpr ⟨xv, hxs, hvEq⟩
        refine ⟨v, hv, Subtype.ext ?_⟩
        exact (Classical.choose_spec ((hmem_toSet c hc v).mp hv)).2.trans hvEq.symm
    have hcb_odd : cb ∈ Γb.oddComponents := by
      have hc_odd : Odd c.supp.ncard := hodd c hc
      have hcb_card : cb.supp.ncard = (toSet c).card := by
        rw [hsupp_eq, Finset.card_image_of_injective _ Subtype.val_injective, ← Set.ncard_eq_toFinset_card']
      change Odd cb.supp.ncard; rw [hcb_card, hcard_eq]; exact hc_odd
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨cb, Set.mem_toFinset.mpr hcb_odd, hsupp_eq.symm⟩, ?_⟩
    intro v hv
    obtain ⟨xv, hxv, hEq⟩ := (hmem_toSet c hc v).mp hv
    obtain ⟨v', hv'Eq, hdeg'⟩ := hcopy c hc xv hxv
    have hvEq : v' = v := congrArg Prod.snd (Sum.inl.inj (hv'Eq.symm.trans hEq))
    rwa [← hvEq]
  have hinj : Set.InjOn toSet (S_c : Set Γp.ConnectedComponent) := by
    intro c₁ hc₁ c₂ hc₂ hEq
    obtain ⟨x₁, hx₁⟩ := c₁.exists_rep
    have hx₁s : x₁ ∈ c₁.supp := by rw [ConnectedComponent.mem_supp_iff]; exact hx₁
    obtain ⟨v₁, hv₁Eq, _⟩ := hcopy c₁ hc₁ x₁ hx₁s
    have hv₁ : v₁ ∈ toSet c₁ := (hmem_toSet c₁ hc₁ v₁).mpr ⟨x₁, hx₁s, hv₁Eq⟩
    rw [hEq] at hv₁
    obtain ⟨x₂, hx₂s, hx₂Eq⟩ := (hmem_toSet c₂ hc₂ v₁).mp hv₁
    have hx12 : x₁ = x₂ := Subtype.ext (hv₁Eq.trans hx₂Eq.symm)
    have hmk1 : Γp.connectedComponentMk x₁ = c₁ := hx₁
    have hmk2 : Γp.connectedComponentMk x₂ = c₂ := (ConnectedComponent.mem_supp_iff c₂ x₂).mp hx₂s
    exact hmk1.symm.trans ((congrArg Γp.connectedComponentMk hx12).trans hmk2)
  calc S_c.card = (S_c.image toSet).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (vdOddComps G D Ab).card := Finset.card_le_card himg_sub

/-- **Exact `V_D`-Tutte–Berge Barrier Theorem**:
For any graph `G : SimpleGraph (Fin N)` with `Δ(G) ≤ D` (`1 ≤ D`) and `1 ≤ tauAB G 1 (D - 1)`,
there exists `S : Finset (Fin N)` with `tauAB G 1 (D - 1) + S.card ≤ (vdOddComps G D S).card`. -/
theorem exists_vd_tutte_berge_barrier {N D : ℕ} (hD : 1 ≤ D) {G : SimpleGraph (Fin N)}
    (hdeg : ∀ v : Fin N, G.degree v ≤ D) (htau_pos : 1 ≤ tauAB G 1 (D - 1)) :
    ∃ S : Finset (Fin N), tauAB G 1 (D - 1) + S.card ≤ (vdOddComps G D S).card := by
  have hN_pos : 1 ≤ N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    subst hN0
    have hle := tauAB_le_of_coloring (hasABColoring_deleteVertsEdges_univ G 1 (D - 1))
    have h0' : (Finset.univ : Finset (Fin 0)).card = 0 := rfl
    omega
  let Gp := vdGadget G D
  obtain ⟨Ap, M, hMG, hMdeg, hTB⟩ := exists_tutte_berge_fintype Gp
  have hcardW : Fintype.card (VDGadgetVert N) = 6 * N := by simp [VDGadgetVert]; ring
  rw [hcardW] at hTB
  -- Bound `2 * |E(M)| + 2 * tauAB G 1 (D - 1) ≤ 6 * N` by restricting `M` to copies `false` & `true`!
  let M_copy : Bool → SimpleGraph (Fin N) := fun b =>
    { Adj := fun u v => M.Adj (.inl (b, u)) (.inl (b, v))
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun u h => M.loopless.irrefl _ h⟩ }
  have hU_bound : ∀ b : Bool,
      let Ub := Finset.univ.filter (fun v : Fin N => G.degree v = D ∧ (M_copy b).degree v = 0)
      tauAB G 1 (D - 1) ≤ Ub.card ∧ ∀ v ∈ Ub, M.degree (.inl (b, v)) = 0 := by
    intro b Ub
    have hMb_le : M_copy b ≤ G := fun u v h => (hMG h).2
    have hMb_deg : ∀ v : Fin N, (M_copy b).degree v ≤ 1 := fun v => by
      rw [← (M_copy b).card_neighborFinset_eq_degree]
      let f : Fin N → VDGadgetVert N := fun w => .inl (b, w)
      have hf : Function.Injective f := fun _ _ h => congrArg Prod.snd (Sum.inl.inj h)
      have hle : ((M_copy b).neighborFinset v).card ≤ (M.neighborFinset (f v)).card := by
        rw [← Finset.card_image_of_injective _ hf]
        exact Finset.card_le_card (fun x hx => by
          rcases Finset.mem_image.mp hx with ⟨w, hw, rfl⟩
          exact (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset (M_copy b) v w).mp hw))
      rw [M.card_neighborFinset_eq_degree] at hle
      exact le_trans hle (hMdeg (f v))
    refine ⟨tauAB_le_vd_uncovered hD hdeg hMb_le hMb_deg, fun v hv => ?_⟩
    rcases (Finset.mem_filter.mp hv).2 with ⟨hvD, hvMb⟩
    rw [← M.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro y hy; rw [mem_neighborFinset] at hy
    have hgy := hMG hy
    rcases y with ⟨b', w⟩ | z
    · rcases hgy with ⟨rfl, _⟩
      have hpos : 0 < (M_copy b).degree v := by
        rw [← (M_copy b).card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨w, (mem_neighborFinset _ _ _).mpr hy⟩
      omega
    · dsimp only [Gp, vdGadget] at hgy; omega
  let U0 := Finset.univ.filter (fun v : Fin N => G.degree v = D ∧ (M_copy false).degree v = 0)
  let U1 := Finset.univ.filter (fun v : Fin N => G.degree v = D ∧ (M_copy true).degree v = 0)
  let Z0 : Finset (VDGadgetVert N) :=
    U0.image (fun v => (Sum.inl (false, v) : VDGadgetVert N)) ∪
    U1.image (fun v => (Sum.inl (true, v) : VDGadgetVert N))
  have hZ0_card : Z0.card = U0.card + U1.card := by
    have hdisj : Disjoint (U0.image (fun v => (Sum.inl (false, v) : VDGadgetVert N)))
        (U1.image (fun v => (Sum.inl (true, v) : VDGadgetVert N))) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, hEq⟩; simp at hEq
    rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd (Sum.inl.inj h)),
        Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd (Sum.inl.inj h))]
  have hM_bound : 2 * M.edgeSet.ncard + 2 * tauAB G 1 (D - 1) ≤ 6 * N := by
    have hhand : 2 * M.edgeSet.ncard = ∑ x : VDGadgetVert N, M.degree x := by
      rw [M.sum_degrees_eq_twice_card_edges, ← Set.ncard_coe_finset, M.coe_edgeFinset]
    have hZ0_zero : ∑ x ∈ Z0, M.degree x = 0 := Finset.sum_eq_zero (fun x hx => by
      rcases Finset.mem_union.mp hx with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨v, hv, rfl⟩; exact (hU_bound false).2 v hv
      · rcases Finset.mem_image.mp h2 with ⟨v, hv, rfl⟩; exact (hU_bound true).2 v hv)
    have hsplit : ∑ x : VDGadgetVert N, M.degree x =
        ∑ x ∈ Finset.univ \ Z0, M.degree x + ∑ x ∈ Z0, M.degree x := by
      rw [← Finset.sum_union disjoint_sdiff_self_left, Finset.sdiff_union_of_subset (Finset.subset_univ _)]
    have hsum_le : ∑ x ∈ Finset.univ \ Z0, M.degree x ≤ (Finset.univ \ Z0).card := by
      calc ∑ x ∈ Finset.univ \ Z0, M.degree x ≤ ∑ _x ∈ Finset.univ \ Z0, 1 := Finset.sum_le_sum (fun x _ => hMdeg x)
        _ = (Finset.univ \ Z0).card := by simp
    have hsdiff : (Finset.univ \ Z0).card + Z0.card = 6 * N := by
      rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ, hcardW]
    have ht0 : tauAB G 1 (D - 1) ≤ U0.card := (hU_bound false).1
    have ht1 : tauAB G 1 (D - 1) ≤ U1.card := (hU_bound true).1
    omega
  -- Find `z₀ ∈ Z \ Ap` and form the single component `c₀`
  have hodd_le := oddCompCount_add_card_le Gp Ap
  rw [hcardW] at hodd_le
  let Z : Finset (VDGadgetVert N) := (Finset.univ : Finset (Fin (4 * N))).image Sum.inr
  have hZ_card : Z.card = 4 * N := by
    rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
  have hZ_not_sub : ¬ (Z ⊆ Ap) := fun hsub => by
    have hle : Z.card ≤ Ap.card := Finset.card_le_card hsub
    omega
  obtain ⟨z₀_raw, hz₀Z, hz₀_notAp⟩ := Finset.not_subset.mp hZ_not_sub
  rcases Finset.mem_image.mp hz₀Z with ⟨z₀, _, rfl⟩
  let Γp := ((⊤ : Gp.Subgraph).deleteVerts (Ap : Set (VDGadgetVert N))).coe
  let z₀v : ((⊤ : Gp.Subgraph).deleteVerts (Ap : Set (VDGadgetVert N))).verts :=
    ⟨.inr z₀, by simp [hz₀_notAp]⟩
  let c₀ : Γp.ConnectedComponent := Γp.connectedComponentMk z₀v
  have hreach_c0 : ∀ x : ((⊤ : Gp.Subgraph).deleteVerts (Ap : Set (VDGadgetVert N))).verts,
      (match x.1 with | .inr _ => True | .inl (_, v) => G.degree v < D) →
      Γp.connectedComponentMk x = c₀ := by
    intro x hx
    by_cases hEq : x = z₀v
    · rw [hEq]
    · rw [ConnectedComponent.eq]; apply Adj.reachable; refine ⟨x.2, z₀v.2, ?_⟩
      rcases h1 : x.1 with ⟨b, v⟩ | z
      · simp only [h1] at hx; exact hx
      · exact fun h => hEq (Subtype.ext (by rw [h1, h]))
  -- Every odd component `c ≠ c₀` lies wholly in copy `false` (`V_D`) or wholly in copy `true` (`V_D`)
  let OddRest : Finset Γp.ConnectedComponent := Γp.oddComponents.toFinset.erase c₀
  have hOddRest_card : oddCompCount Gp Ap ≤ OddRest.card + 1 := by
    have h1 : oddCompCount Gp Ap = Γp.oddComponents.toFinset.card := by
      unfold oddCompCount; rw [Set.ncard_eq_toFinset_card']
    by_cases hc : c₀ ∈ Γp.oddComponents.toFinset
    · have := Finset.card_erase_add_one hc; dsimp only [OddRest] at *; omega
    · dsimp only [OddRest]; rw [Finset.erase_eq_of_notMem hc]; omega
  have hc_vd : ∀ c ∈ OddRest, ∀ x, x ∈ c.supp → ∃ b v, x.1 = Sum.inl (b, v) ∧ G.degree v = D := by
    intro c hc x hx
    have hc_ne : c ≠ c₀ := (Finset.mem_erase.mp hc).1
    have hmk : Γp.connectedComponentMk x = c := (ConnectedComponent.mem_supp_iff c x).mp hx
    rcases h1 : x.1 with ⟨b, v⟩ | z
    · refine ⟨b, v, rfl, ?_⟩
      have hle := hdeg v; by_contra hne
      exact hc_ne (hmk.symm.trans (hreach_c0 x (by simp [h1]; omega)))
    · exact absurd (hmk.symm.trans (hreach_c0 x (by simp [h1]))) hc_ne
  have hc_copy : ∀ c ∈ OddRest, ∃ b : Bool, ∀ x, x ∈ c.supp → ∃ v, x.1 = Sum.inl (b, v) ∧ G.degree v = D := by
    intro c hc
    obtain ⟨x₀, hx₀⟩ := c.exists_rep
    have hx₀s : x₀ ∈ c.supp := (ConnectedComponent.mem_supp_iff c x₀).mpr hx₀
    obtain ⟨b₀, v₀, hv₀, _⟩ := hc_vd c hc x₀ hx₀s
    refine ⟨b₀, fun x hx => ?_⟩
    obtain ⟨bx, vx, hvx, hdegx⟩ := hc_vd c hc x hx
    have hreach : Γp.Reachable x₀ x := ConnectedComponent.eq.mp
      (hx₀.trans ((ConnectedComponent.mem_supp_iff c x).mp hx).symm)
    rcases hreach with ⟨w⟩
    have hsame : ∀ {a d : ((⊤ : Gp.Subgraph).deleteVerts (Ap : Set (VDGadgetVert N))).verts},
        Γp.Walk a d → a ∈ c.supp → ∀ ba va bd vd,
        a.1 = Sum.inl (ba, va) → d.1 = Sum.inl (bd, vd) → ba = bd := by
      intro a d w'
      induction w' with
      | nil => intro _ ba va bd vd ha hd; exact congrArg Prod.fst (Sum.inl.inj (ha.symm.trans hd))
      | @cons u y _ huy _ ih =>
        intro hu ba va bd vd ha hd
        have hy : y ∈ c.supp := by
          rw [ConnectedComponent.mem_supp_iff] at hu ⊢
          exact (ConnectedComponent.eq.mpr huy.reachable.symm).trans hu
        obtain ⟨by_, vy, hvy, _⟩ := hc_vd c hc y hy
        have hadj : Gp.Adj (Sum.inl (ba, va)) (Sum.inl (by_, vy)) := by
          rw [← ha, ← hvy]; exact huy.2.2
        exact hadj.1.trans (ih hy by_ vy bd vd hvy hd)
    have hbeq := hsame w hx₀s b₀ v₀ bx vx hv₀ hvx
    exact ⟨vx, by rw [hvx, ← hbeq], hdegx⟩
  let OR_f := OddRest.filter (fun c => ∀ x, x ∈ c.supp → ∃ v, x.1 = Sum.inl (false, v) ∧ G.degree v = D)
  let OR_t := OddRest.filter (fun c => ∀ x, x ∈ c.supp → ∃ v, x.1 = Sum.inl (true, v) ∧ G.degree v = D)
  have hOR_le : OddRest.card ≤ OR_f.card + OR_t.card := by
    have hsub : OddRest ⊆ OR_f ∪ OR_t := fun c hc => by
      obtain ⟨b, hb⟩ := hc_copy c hc
      cases b
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hc, hb⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hc, hb⟩)
    exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  let Af : Finset (Fin N) := Finset.univ.filter (fun v => Sum.inl (false, v) ∈ Ap)
  let At : Finset (Fin N) := Finset.univ.filter (fun v => Sum.inl (true, v) ∈ Ap)
  have hAft_le : Af.card + At.card ≤ Ap.card := by
    let ff : Fin N → VDGadgetVert N := fun v => Sum.inl (false, v)
    let ft : Fin N → VDGadgetVert N := fun v => Sum.inl (true, v)
    have hdisj : Disjoint (Af.image ff) (At.image ft) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, hEq⟩; simp [ff, ft] at hEq
    have hsub : Af.image ff ∪ At.image ft ⊆ Ap :=
      Finset.union_subset
        (fun x hx => by rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩; exact (Finset.mem_filter.mp hv).2)
        (fun x hx => by rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩; exact (Finset.mem_filter.mp hv).2)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd (Sum.inl.inj h)),
        Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd (Sum.inl.inj h))] at hle
    exact hle
  have hf_le : OR_f.card ≤ (vdOddComps G D Af).card :=
    oddRestCopy_card_le Ap false OR_f
      (fun c hc => Set.mem_toFinset.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hc).1).2)
      (fun c hc => (Finset.mem_filter.mp hc).2)
  have ht_le : OR_t.card ≤ (vdOddComps G D At).card :=
    oddRestCopy_card_le Ap true OR_t
      (fun c hc => Set.mem_toFinset.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hc).1).2)
      (fun c hc => (Finset.mem_filter.mp hc).2)
  by_cases h1 : tauAB G 1 (D - 1) + Af.card ≤ (vdOddComps G D Af).card
  · exact ⟨Af, h1⟩
  · exact ⟨At, by omega⟩

end Erdos561
