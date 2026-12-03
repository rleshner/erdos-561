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

/-- **Tutte–Berge Upper Bound (Easy Direction)**:
For any subset `U : Finset (Fin N)` and any matching `M ≤ G`,
`2 * e(M) + oddCompCount G U ≤ N + U.card`. -/
lemma matching_card_add_oddCompCount_le {N : ℕ} (G M : SimpleGraph (Fin N)) [DecidableRel M.Adj]
    (hMG : M ≤ G) (hM : ∀ v : Fin N, M.degree v ≤ 1) (U : Finset (Fin N)) :
    2 * M.edgeSet.ncard + oddCompCount G U ≤ N + U.card := by
  classical
  let G₁ := ((⊤ : G.Subgraph).deleteVerts (U : Set (Fin N))).coe
  let OddC : Finset G₁.ConnectedComponent := G₁.oddComponents.toFinset
  have hOddC_card : oddCompCount G U = OddC.card := by
    unfold oddCompCount; rw [Set.ncard_eq_toFinset_card']
  have hK_dich : ∀ K ∈ OddC,
      (∃ x : ((⊤ : G.Subgraph).deleteVerts (U : Set (Fin N))).verts,
        x ∈ K.supp ∧ ∃ u ∈ U, M.Adj x.1 u) ∨
      (∃ x : ((⊤ : G.Subgraph).deleteVerts (U : Set (Fin N))).verts,
        x ∈ K.supp ∧ M.degree x.1 = 0) := by
    intro K hK
    by_contra hneither
    push Not at hneither
    rcases hneither with ⟨hnoU, hno0⟩
    let S_K : Finset (Fin N) := K.supp.toFinset.image Subtype.val
    have hSK_card : S_K.card = K.supp.ncard := by
      rw [Finset.card_image_of_injective _ Subtype.val_injective, ← Set.ncard_eq_toFinset_card']
    have hSK_odd : Odd S_K.card := by
      rw [hSK_card]
      have hm : K ∈ G₁.oddComponents := Set.mem_toFinset.mp hK
      simpa [SimpleGraph.oddComponents] using hm
    have hM_closed : ∀ v ∈ S_K, ∀ w : Fin N, M.Adj v w → w ∈ S_K := by
      intro v hv w hvw
      rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
      have hxK : x ∈ K.supp := Set.mem_toFinset.mp hx
      have hw_notU : w ∉ U := fun hwU => hnoU x hxK w hwU hvw
      let y : ((⊤ : G.Subgraph).deleteVerts (U : Set (Fin N))).verts :=
        ⟨w, by simp [hw_notU]⟩
      have hxy : G₁.Adj x y := ⟨x.2, y.2, hMG hvw⟩
      have hyK : y ∈ K.supp := by
        rw [ConnectedComponent.mem_supp_iff] at hxK ⊢
        exact (ConnectedComponent.eq.mpr hxy.reachable.symm).trans hxK
      exact Finset.mem_image.mpr ⟨y, Set.mem_toFinset.mpr hyK, rfl⟩
    have hM_deg1 : ∀ v ∈ S_K, M.degree v = 1 := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
      have h1 := hM x.1
      have h2 := hno0 x (Set.mem_toFinset.mp hx)
      omega
    let M_K : SimpleGraph S_K := M.induce (S_K : Set (Fin N))
    have hdeg_eq : ∀ v : S_K, M_K.degree v = 1 := by
      intro v
      rw [← M_K.card_neighborFinset_eq_degree v]
      have hbij : (M_K.neighborFinset v).card = (M.neighborFinset v.1).card := by
        refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
        · intro w hw; rw [mem_neighborFinset] at hw ⊢; exact hw
        · intro w₁ _ w₂ _ h; exact Subtype.ext h
        · intro w hw
          rw [mem_neighborFinset] at hw
          exact ⟨⟨w, hM_closed v.1 v.2 w hw⟩, (mem_neighborFinset _ _ _).mpr hw, rfl⟩
      rw [hbij, M.card_neighborFinset_eq_degree v.1, hM_deg1 v.1 v.2]
    have heven : Even S_K.card := by
      have hhand := M_K.sum_degrees_eq_twice_card_edges
      have hsum : ∑ v : S_K, M_K.degree v = S_K.card := by
        calc ∑ v : S_K, M_K.degree v = ∑ _v : S_K, 1 := Finset.sum_congr rfl (fun v _ => hdeg_eq v)
          _ = S_K.card := by simp
      rw [hsum] at hhand
      exact ⟨M_K.edgeFinset.card, by omega⟩
    rcases hSK_odd with ⟨a, ha⟩
    rcases heven with ⟨b, hb⟩
    omega
  let OddHitU : Finset G₁.ConnectedComponent :=
    OddC.filter (fun K => ∃ x : ((⊤ : G.Subgraph).deleteVerts (U : Set (Fin N))).verts,
      x ∈ K.supp ∧ ∃ u ∈ U, M.Adj x.1 u)
  let OddZero : Finset G₁.ConnectedComponent := OddC \ OddHitU
  have hHitU_le : OddHitU.card ≤ U.card := by
    have hch : ∀ K : {c : G₁.ConnectedComponent // c ∈ OddHitU},
        ∃ u ∈ U, ∃ x : ((⊤ : G.Subgraph).deleteVerts (U : Set (Fin N))).verts, x ∈ K.1.supp ∧ M.Adj x.1 u := by
      rintro ⟨K, hK⟩
      obtain ⟨x, hx, u, hu, hadj⟩ := (Finset.mem_filter.mp hK).2
      exact ⟨u, hu, x, hx, hadj⟩
    choose fU hfU_mem fX hfX_supp hfX_adj using hch
    have hfU_inj : Function.Injective fU := by
      intro K₁ K₂ heq
      have h1 : M.Adj (fU K₁) (fX K₁).1 := (hfX_adj K₁).symm
      have h2 : M.Adj (fU K₁) (fX K₂).1 := heq ▸ (hfX_adj K₂).symm
      have hfx_eq : (fX K₁).1 = (fX K₂).1 := by
        by_contra hne
        have hsub : {(fX K₁).1, (fX K₂).1} ⊆ M.neighborFinset (fU K₁) := by
          intro z hz; rw [Finset.mem_insert, Finset.mem_singleton] at hz
          rw [mem_neighborFinset]; rcases hz with rfl | rfl; exact h1; exact h2
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_pair hne, M.card_neighborFinset_eq_degree] at hcard
        have := hM (fU K₁); omega
      have hsub_eq : fX K₁ = fX K₂ := Subtype.ext hfx_eq
      have hK1 : G₁.connectedComponentMk (fX K₁) = K₁.1 := by
        have := hfX_supp K₁; rwa [ConnectedComponent.mem_supp_iff] at this
      have hK2 : G₁.connectedComponentMk (fX K₂) = K₂.1 := by
        have := hfX_supp K₂; rwa [ConnectedComponent.mem_supp_iff] at this
      exact Subtype.ext (hK1.symm.trans (hsub_eq ▸ hK2))
    calc OddHitU.card = Fintype.card {c : G₁.ConnectedComponent // c ∈ OddHitU} := (Fintype.card_coe _).symm
      _ = (Finset.univ.image fU).card := by rw [Finset.card_image_of_injective _ hfU_inj, Finset.card_univ]
      _ ≤ U.card := Finset.card_le_card (fun u hu => by rcases Finset.mem_image.mp hu with ⟨K, _, rfl⟩; exact hfU_mem K)
  let Z : Finset (Fin N) := Finset.univ.filter (fun v => M.degree v = 0)
  have hZero_le : OddZero.card ≤ Z.card := by
    have hch : ∀ K : {c : G₁.ConnectedComponent // c ∈ OddZero},
        ∃ x : ((⊤ : G.Subgraph).deleteVerts (U : Set (Fin N))).verts, x ∈ K.1.supp ∧ M.degree x.1 = 0 := by
      rintro ⟨K, hK⟩
      have h1 := Finset.mem_sdiff.mp hK
      rcases hK_dich K h1.1 with hhit | hzero
      · exact absurd (Finset.mem_filter.mpr ⟨h1.1, hhit⟩) h1.2
      · exact hzero
    choose fZ hfZ_supp hfZ_deg using hch
    have hfZ_inj : Function.Injective (fun K => (fZ K).1) := by
      intro K₁ K₂ heq
      have hsub_eq : fZ K₁ = fZ K₂ := Subtype.ext heq
      have hK1 : G₁.connectedComponentMk (fZ K₁) = K₁.1 := by
        have := hfZ_supp K₁; rwa [ConnectedComponent.mem_supp_iff] at this
      have hK2 : G₁.connectedComponentMk (fZ K₂) = K₂.1 := by
        have := hfZ_supp K₂; rwa [ConnectedComponent.mem_supp_iff] at this
      exact Subtype.ext (hK1.symm.trans (hsub_eq ▸ hK2))
    calc OddZero.card = Fintype.card {c : G₁.ConnectedComponent // c ∈ OddZero} := (Fintype.card_coe _).symm
      _ = (Finset.univ.image (fun K => (fZ K).1)).card := by
            rw [Finset.card_image_of_injective _ hfZ_inj, Finset.card_univ]
      _ ≤ Z.card := Finset.card_le_card (fun v hv => by
            rcases Finset.mem_image.mp hv with ⟨K, _, rfl⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfZ_deg K⟩)
  have hZ_bound : 2 * M.edgeSet.ncard + Z.card ≤ N := by
    have hhand : ∑ v : Fin N, M.degree v = 2 * M.edgeSet.ncard := by
      rw [M.sum_degrees_eq_twice_card_edges, ← Set.ncard_coe_finset, M.coe_edgeFinset]
    have hsum_le : ∑ v : Fin N, (M.degree v + if v ∈ Z then 1 else 0) ≤ N := by
      calc ∑ v : Fin N, (M.degree v + if v ∈ Z then 1 else 0)
          ≤ ∑ _v : Fin N, 1 := by
            apply Finset.sum_le_sum; intro v _
            split_ifs with hv
            · have := (Finset.mem_filter.mp hv).2; omega
            · have := hM v; omega
        _ = N := by simp
    rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter] at hsum_le
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsum_le
    omega
  have hOdd_split : OddC.card = OddHitU.card + OddZero.card := by
    have hsub : OddHitU ⊆ OddC := Finset.filter_subset _ _
    have := Finset.card_sdiff_add_card_eq_card hsub
    dsimp only [OddZero]; omega
  omega

/-- Helper: isomorphic finite graphs have the same number of odd connected components. -/
lemma oddComponents_ncard_eq_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (iso : G₁ ≃g G₂) :
    G₁.oddComponents.ncard = G₂.oddComponents.ncard := by
  classical
  let f : G₁.ConnectedComponent → G₂.ConnectedComponent := ConnectedComponent.map iso.toHom
  let g : G₂.ConnectedComponent → G₁.ConnectedComponent := ConnectedComponent.map iso.symm.toHom
  have hfg : ∀ C : G₂.ConnectedComponent, f (g C) = C := by
    intro C; obtain ⟨w, rfl⟩ := C.exists_rep
    change ConnectedComponent.map iso.toHom (ConnectedComponent.map iso.symm.toHom (G₂.connectedComponentMk w)) = _
    rw [ConnectedComponent.map_mk, ConnectedComponent.map_mk]
    exact congrArg G₂.connectedComponentMk (iso.apply_symm_apply w)
  have hgf : ∀ C : G₁.ConnectedComponent, g (f C) = C := by
    intro C; obtain ⟨v, rfl⟩ := C.exists_rep
    change ConnectedComponent.map iso.symm.toHom (ConnectedComponent.map iso.toHom (G₁.connectedComponentMk v)) = _
    rw [ConnectedComponent.map_mk, ConnectedComponent.map_mk]
    exact congrArg G₁.connectedComponentMk (iso.symm_apply_apply v)
  have hf_inj : Function.Injective f := Function.LeftInverse.injective hgf
  have hg_inj : Function.Injective g := Function.LeftInverse.injective hfg
  have hsupp_f : ∀ C : G₁.ConnectedComponent, (f C).supp = iso '' C.supp := by
    intro C; ext w
    simp only [ConnectedComponent.mem_supp_iff, Set.mem_image]
    constructor
    · intro hw
      refine ⟨iso.symm w, ?_, iso.apply_symm_apply w⟩
      have h1 : f (G₁.connectedComponentMk (iso.symm w)) = f C := by
        change ConnectedComponent.map iso.toHom (G₁.connectedComponentMk (iso.symm w)) = f C
        rw [ConnectedComponent.map_mk]; simpa using hw
      exact hf_inj h1
    · rintro ⟨v, hv, rfl⟩
      rw [← hv]; exact ConnectedComponent.map_mk iso.toHom v
  have hsupp_g : ∀ C : G₂.ConnectedComponent, (g C).supp = iso.symm '' C.supp := by
    intro C; ext v
    simp only [ConnectedComponent.mem_supp_iff, Set.mem_image]
    constructor
    · intro hv
      refine ⟨iso v, ?_, iso.symm_apply_apply v⟩
      have h1 : g (G₂.connectedComponentMk (iso v)) = g C := by
        change ConnectedComponent.map iso.symm.toHom (G₂.connectedComponentMk (iso v)) = g C
        rw [ConnectedComponent.map_mk]; simpa using hv
      exact hg_inj h1
    · rintro ⟨w, hw, rfl⟩
      rw [← hw]; exact ConnectedComponent.map_mk iso.symm.toHom w
  refine Set.ncard_congr (fun C _ => f C) ?_ (fun C₁ _ C₂ _ h => hf_inj h) ?_
  · intro C hC
    change Odd (f C).supp.ncard
    rw [hsupp_f C, Set.ncard_image_of_injective _ iso.injective]
    exact hC
  · intro C hC
    refine ⟨g C, ?_, hfg C⟩
    change Odd (g C).supp.ncard
    rw [hsupp_g C, Set.ncard_image_of_injective _ iso.symm.injective]
    exact hC

end Erdos561
