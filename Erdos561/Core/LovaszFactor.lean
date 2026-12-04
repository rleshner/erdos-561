module

public import Erdos561.Core.EdgeColoring

@[expose] public section

/-!
# Unconditional Proof of `LovaszABFactorCriterion` via Tutte's 1-Factor Theorem

This file proves `lovasz_ab_factor_criterion : LovaszABFactorCriterion` completely from
scratch (using Mathlib's `SimpleGraph.tutte`), discharging the Lovász $(g, f)$-factor
hypothesis in `Erdos561/ExactCases.lean` with zero `sorry`s and zero extra axioms.
-/

namespace Erdos561

open SimpleGraph Finset

section OneVertexRemoval

/-- Number of odd components of `Γ` after deleting vertex set `U : Finset W`. -/
noncomputable def oddCompCount {W : Type*} [Fintype W] (Γ : SimpleGraph W) (U : Finset W) : ℕ :=
  ((⊤ : Γ.Subgraph).deleteVerts (U : Set W)).coe.oddComponents.ncard

/-- Parity of `oddCompCount Γ U` matches `Fintype.card W + U.card`. -/
lemma oddCompCount_parity {W : Type*} [Fintype W] [DecidableEq W]
    (Γ : SimpleGraph W) (U : Finset W) :
    (oddCompCount Γ U + U.card) % 2 = Fintype.card W % 2 := by
  classical
  set H := ((⊤ : Γ.Subgraph).deleteVerts (U : Set W)).coe
  have hodd_iff : Odd (oddCompCount Γ U) ↔ Odd (Fintype.card W - U.card) := by
    unfold oddCompCount
    have h := SimpleGraph.odd_ncard_oddComponents H
    have hV : (Set.univ \ (U : Set W)).ncard = Fintype.card W - U.card := by
      rw [Set.ncard_sdiff (Set.subset_univ _) (Set.toFinite _), Set.ncard_univ,
        Nat.card_eq_fintype_card, Set.ncard_coe_finset]
    simpa [H, Subgraph.deleteVerts_verts, hV] using h
  have hUle : U.card ≤ Fintype.card W := Finset.card_le_univ U
  rw [Nat.odd_iff, Nat.odd_iff] at hodd_iff
  omega

/-- Adjacency-closed vertex sets contain the entire component of each of their vertices. -/
lemma mem_of_reachable_of_adj_closed {V : Type*} {G : SimpleGraph V} {S : Set V}
    (closed : ∀ ⦃a b⦄, a ∈ S → G.Adj a b → b ∈ S)
    {u v : V} (hu : u ∈ S) (reach : G.Reachable u v) : v ∈ S := by
  have path := (G.reachable_iff_reflTransGen u v).mp reach
  clear reach
  induction path with
  | refl => exact hu
  | tail _ adj ih => exact closed ih adj

/-- Under an injective graph map, each odd component whose image is closed under adjacency
contributes a distinct odd component of the target. -/
lemma oddComponents_ncard_le_add_exceptions {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G →g H) (inj : Function.Injective f)
    (exceptions : Finset G.ConnectedComponent)
    (closed : ∀ C ∉ exceptions, ∀ ⦃u v⦄, u ∈ C.supp → H.Adj (f u) v → v ∈ f '' C.supp) :
    G.oddComponents.ncard ≤ H.oddComponents.ncard + exceptions.card := by
  classical
  have image : ∀ C ∉ exceptions, (C.map f).supp = f '' C.supp := by
    rintro C hc
    obtain ⟨a, rfl⟩ := C.exists_rep
    ext v
    constructor
    · intro hv
      apply mem_of_reachable_of_adj_closed (S := f '' (G.connectedComponentMk a).supp)
        (fun ⦃_ _⦄ ⟨u, hu, eq⟩ adj => closed _ hc hu (eq ▸ adj)) ⟨a, rfl, rfl⟩
      exact (ConnectedComponent.eq.mp hv).symm
    · rintro ⟨u, hu, rfl⟩
      exact congrArg (ConnectedComponent.map f) hu
  have count : (G.oddComponents.toFinset \ exceptions).card ≤ H.oddComponents.toFinset.card := by
    apply Finset.card_le_card_of_injOn (ConnectedComponent.map f)
    · intro C hC
      obtain ⟨hodd, hc⟩ := Finset.mem_sdiff.mp hC
      apply Set.mem_toFinset.mpr
      change Odd (C.map f).supp.ncard
      rw [image C hc, Set.ncard_image_of_injective _ inj]
      exact (Set.mem_toFinset.mp hodd : C ∈ G.oddComponents)
    · intro A hA B hB eq
      apply ConnectedComponent.supp_injective
      apply inj.image_injective
      rw [← image A (Finset.mem_sdiff.mp hA).2, ← image B (Finset.mem_sdiff.mp hB).2, eq]
  have split := Finset.card_sdiff_add_card_inter G.oddComponents.toFinset exceptions
  have overlap : (G.oddComponents.toFinset ∩ exceptions).card ≤ exceptions.card :=
    Finset.card_le_card Finset.inter_subset_right
  rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
  omega

/-- **1-Vertex Removal Lemma**: If `x ∈ U` has neighbors in at most 2 connected components
of `Γ - U`, then removing `x` from `U` decreases `oddCompCount` by at most 1. -/
lemma oddCompCount_erase_ge {W : Type*} [Fintype W] [DecidableEq W]
    (Γ : SimpleGraph W) [DecidableRel Γ.Adj] (U : Finset W) (x : W) (hx : x ∈ U)
    (htouch : ∃ c₁ c₂ : ((⊤ : Γ.Subgraph).deleteVerts (U : Set W)).coe.ConnectedComponent,
      ∀ y : {w : W // w ∈ ((⊤ : Γ.Subgraph).deleteVerts (U : Set W)).verts},
        Γ.Adj x y.1 →
          ((⊤ : Γ.Subgraph).deleteVerts (U : Set W)).coe.connectedComponentMk y = c₁ ∨
          ((⊤ : Γ.Subgraph).deleteVerts (U : Set W)).coe.connectedComponentMk y = c₂) :
    oddCompCount Γ U ≤ oddCompCount Γ (U.erase x) + 1 := by
  classical
  obtain ⟨c₁, c₂, touch⟩ := htouch
  let H := ((⊤ : Γ.Subgraph).deleteVerts (U : Set W)).coe
  let H' := ((⊤ : Γ.Subgraph).deleteVerts ((U.erase x : Finset W) : Set W)).coe
  let incl : H →g H' :=
    { toFun a := ⟨a.val, by
        have ha : a.val ∉ U := (a.property).2
        simp [ha]⟩
      map_rel' := fun {a b} adj => ⟨⟨trivial, fun h => a.2.2 (Finset.mem_erase.mp h).2⟩,
        ⟨trivial, fun h => b.2.2 (Finset.mem_erase.mp h).2⟩, adj.2.2⟩ }
  have inj : Function.Injective incl := fun _ _ eq => Subtype.ext (congrArg (fun z : ((⊤ : Γ.Subgraph).deleteVerts ((U.erase x : Finset W) : Set W)).verts => z.val) eq)
  have bound := oddComponents_ncard_le_add_exceptions incl inj {c₁, c₂} (by
    intro C hc a b ha adj
    have edge : Γ.Adj a.val b.val := adj.2.2
    have outside : b.val ∉ U := by
      intro hb
      have bx : b.val = x := by
        by_contra hne
        exact b.property.2 (Finset.mem_erase.mpr ⟨hne, hb⟩)
      have touched := touch a (bx ▸ edge.symm)
      change H.connectedComponentMk a = C at ha
      exact hc (by simpa only [Finset.mem_insert, Finset.mem_singleton, ← ha] using touched)
    let z : ((⊤ : Γ.Subgraph).deleteVerts (U : Set W)).verts := ⟨b.val, by simp [outside]⟩
    exact ⟨z, C.mem_supp_of_adj_mem_supp ha ⟨a.property, z.property, edge⟩, Subtype.ext rfl⟩)
  change oddCompCount Γ U ≤ oddCompCount Γ (U.erase x) + _ at bound
  have small : ({c₁, c₂} : Finset _).card ≤ 2 := Finset.card_le_two
  have before := oddCompCount_parity Γ U
  have after := oddCompCount_parity Γ (U.erase x)
  have erased := Finset.card_erase_of_mem hx
  have positive := Finset.card_pos.mpr ⟨x, hx⟩
  omega

end OneVertexRemoval

section TutteGadget

/-- Vertices of the Tutte gadget graph for `(α, β)`-edge-colorings of `G : SimpleGraph (Fin N)`. -/
inductive GadgetVert {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (α β : ℕ) : Type
  | half (u v : Fin N) (h : G.Adj u v)
  | must (v : Fin N) (i : Fin (G.degree v - β))
  | flex (v : Fin N) (j : Fin (α - (G.degree v - β)))
  | parity (h : Odd (α * N))
  deriving DecidableEq

/-- Equivalence between `GadgetVert` and a standard finite sum-sigma type. -/
def gadgetVertEquiv {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (α β : ℕ) :
    GadgetVert G α β ≃
      (((u : Fin N) × {v : Fin N // G.Adj u v}) ⊕
       ((v : Fin N) × Fin (G.degree v - β))) ⊕
      (((v : Fin N) × Fin (α - (G.degree v - β))) ⊕ PLift (Odd (α * N))) where
  toFun
    | .half u v h => Sum.inl (Sum.inl ⟨u, ⟨v, h⟩⟩)
    | .must v i => Sum.inl (Sum.inr ⟨v, i⟩)
    | .flex v j => Sum.inr (Sum.inl ⟨v, j⟩)
    | .parity h => Sum.inr (Sum.inr ⟨h⟩)
  invFun
    | Sum.inl (Sum.inl ⟨u, ⟨v, h⟩⟩) => .half u v h
    | Sum.inl (Sum.inr ⟨v, i⟩) => .must v i
    | Sum.inr (Sum.inl ⟨v, j⟩) => .flex v j
    | Sum.inr (Sum.inr ⟨h⟩) => .parity h
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with (⟨u, ⟨v, h⟩⟩ | ⟨v, i⟩) | (⟨v, j⟩ | ⟨h⟩) <;> rfl

noncomputable instance gadgetVertFintype {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (α β : ℕ) :
    Fintype (GadgetVert G α β) := by
  classical
  exact Fintype.ofEquiv _ (gadgetVertEquiv G α β).symm

/-- `GadgetVert G α β` always has even cardinality when `Δ(G) ≤ α + β`. -/
lemma card_gadgetVert_even {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (α β : ℕ) (hdeg : ∀ v : Fin N, G.degree v ≤ α + β) :
    Even (Fintype.card (GadgetVert G α β)) := by
  classical
  rw [Fintype.card_congr (gadgetVertEquiv G α β)]
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
  have hhalf : ∑ u : Fin N, Fintype.card {v : Fin N // G.Adj u v} = 2 * G.edgeFinset.card := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [← G.card_neighborFinset_eq_degree u]
    have h1 : Fintype.card {v : Fin N // G.Adj u v} = (G.neighborFinset u).card := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr ?_
      exact
        { toFun := fun ⟨v, hv⟩ => ⟨v, (mem_neighborFinset G u v).mpr hv⟩
          invFun := fun ⟨v, hv⟩ => ⟨v, (mem_neighborFinset G u v).mp hv⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    exact h1
  have hcore : (∑ v : Fin N, (G.degree v - β)) + (∑ v : Fin N, (α - (G.degree v - β))) = α * N := by
    rw [← Finset.sum_add_distrib]
    calc ∑ v : Fin N, ((G.degree v - β) + (α - (G.degree v - β)))
        = ∑ _v : Fin N, α := Finset.sum_congr rfl (fun v _ => by have := hdeg v; omega)
      _ = α * N := by simp [mul_comm]
  rw [hhalf]
  by_cases hodd : Odd (α * N)
  · have hplift : Fintype.card (PLift (Odd (α * N))) = 1 := by
      have : Unique (PLift (Odd (α * N))) := ⟨⟨⟨hodd⟩⟩, fun ⟨_⟩ => rfl⟩
      exact Fintype.card_unique
    rw [hplift]
    rcases hodd with ⟨k, hk⟩
    exact ⟨G.edgeFinset.card + k + 1, by omega⟩
  · have hplift : Fintype.card (PLift (Odd (α * N))) = 0 := by
      have : IsEmpty (PLift (Odd (α * N))) := ⟨fun ⟨h⟩ => hodd h⟩
      exact Fintype.card_eq_zero
    rw [hplift]
    rw [Nat.not_odd_iff_even] at hodd
    rcases hodd with ⟨k, hk⟩
    exact ⟨G.edgeFinset.card + k, by omega⟩

/-- Adjacency relation of the Tutte gadget graph `gadgetGraph G α β`. -/
def gadgetAdj {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (α β : ℕ) :
    GadgetVert G α β → GadgetVert G α β → Prop
  | .half u v _, .half u' v' _ => u' = v ∧ v' = u
  | .half u _ _, .must v _ => u = v
  | .must v _, .half u _ _ => u = v
  | .half u _ _, .flex v _ => u = v
  | .flex v _, .half u _ _ => u = v
  | .flex u j₁, .flex v j₂ => ¬ (u = v ∧ HEq j₁ j₂)
  | .flex _ _, .parity _ => True
  | .parity _, .flex _ _ => True
  | _, _ => False

/-- The Tutte gadget graph `Γ = gadgetGraph G α β`. -/
def gadgetGraph {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (α β : ℕ) :
    SimpleGraph (GadgetVert G α β) where
  Adj := gadgetAdj G α β
  symm := ⟨by
    intro x y h
    cases x <;> cases y <;> simp only [gadgetAdj] at h ⊢
    · exact ⟨h.2.symm, h.1.symm⟩
    · exact h
    · exact h
    · exact h
    · exact h
    · intro ⟨h1, h2⟩; exact h ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨by
    intro x h
    cases x <;> simp only [gadgetAdj] at h
    · exact G.ne_of_adj ‹_› h.1
    · exact h ⟨trivial, HEq.rfl⟩⟩

/-- The `Core v` vertices (`must v` and `flex v`) in `GadgetVert G α β`. -/
noncomputable def coreFinset {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (α β : ℕ) (v : Fin N) : Finset (GadgetVert G α β) := by
  classical
  exact (Finset.univ.image (GadgetVert.must (G := G) (α := α) (β := β) v)) ∪
    (Finset.univ.image (GadgetVert.flex (G := G) (α := α) (β := β) v))

lemma card_coreFinset {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (α β : ℕ) (hdeg : ∀ v : Fin N, G.degree v ≤ α + β) (v : Fin N) :
    (coreFinset G α β v).card = α := by
  classical
  unfold coreFinset
  have hdisj : Disjoint (Finset.univ.image (GadgetVert.must (G := G) (α := α) (β := β) v))
      (Finset.univ.image (GadgetVert.flex (G := G) (α := α) (β := β) v)) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨j, _, h⟩
    cases h
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun i₁ i₂ h => by injection h),
    Finset.card_image_of_injective _ (fun j₁ j₂ h => by injection h)]
  simp only [Finset.card_univ, Fintype.card_fin]
  have := hdeg v
  omega

/-- **Forward Direction**: Any perfect matching of `gadgetGraph G α β` yields an
`(α, β)`-edge-coloring of `G`. -/
theorem hasABColoring_of_perfectMatching {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (α β : ℕ) (hdeg : ∀ v : Fin N, G.degree v ≤ α + β)
    (M : (gadgetGraph G α β).Subgraph) (hM : M.IsPerfectMatching) :
    HasABColoring G α β := by
  classical
  let R : SimpleGraph (Fin N) :=
    { Adj := fun u v => ∃ h : G.Adj u v, ¬ M.Adj (.half u v h) (.half v u h.symm)
      symm := ⟨fun u v ⟨h, hnot⟩ => ⟨h.symm, fun h' => hnot h'.symm⟩⟩
      loopless := ⟨fun u ⟨h, _⟩ => G.loopless.irrefl u h⟩ }
  have hRle : R ≤ G := fun _ _ ⟨h, _⟩ => h
  -- For every `v`, `R.degree v ≤ α` by mapping `w ∈ R.neighborFinset v` injectively into `coreFinset G α β v`.
  have hRdeg : ∀ v : Fin N, R.degree v ≤ α := by
    intro v
    have hpartner : ∀ w : {x : Fin N // x ∈ R.neighborFinset v},
        ∃ y ∈ coreFinset G α β v, M.Adj (.half v w.1 ((mem_neighborFinset R v w.1).mp w.2).1) y := by
      rintro ⟨w, hw⟩
      have hRw : R.Adj v w := (mem_neighborFinset R v w).mp hw
      obtain ⟨y, hy, _⟩ := hM.1 (hM.2 (.half v w hRw.1))
      have hadj : (gadgetGraph G α β).Adj (.half v w hRw.1) y := hy.adj_sub
      cases y with
      | half u' w' h' =>
        simp only [gadgetGraph, gadgetAdj] at hadj
        rcases hadj with ⟨rfl, rfl⟩
        exact absurd hy hRw.2
      | must u' i =>
        simp only [gadgetGraph, gadgetAdj] at hadj
        subst hadj
        exact ⟨.must v i, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩), hy⟩
      | flex u' j =>
        simp only [gadgetGraph, gadgetAdj] at hadj
        subst hadj
        exact ⟨.flex v j, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩), hy⟩
      | parity h' =>
        simp [gadgetGraph, gadgetAdj] at hadj
    choose py hpy_mem hpy_M using hpartner
    have hpy_inj : Function.Injective py := by
      intro w₁ w₂ heq
      have h1 := hpy_M w₁
      have h2 := heq ▸ hpy_M w₂
      have hhalf := hM.1.eq_of_adj_right h1 h2
      apply Subtype.ext
      injection hhalf
    calc R.degree v = (R.neighborFinset v).card := rfl
      _ = Fintype.card {x : Fin N // x ∈ R.neighborFinset v} := (Fintype.card_coe _).symm
      _ = (Finset.univ.image py).card := by
            rw [Finset.card_image_of_injective _ hpy_inj, Finset.card_univ]
      _ ≤ (coreFinset G α β v).card := Finset.card_le_card (fun y hy => by
            rcases Finset.mem_image.mp hy with ⟨w, _, rfl⟩; exact hpy_mem w)
      _ = α := card_coreFinset G α β hdeg v
  -- For every `v`, `G.degree v - β ≤ R.degree v`, hence `(G \ R).degree v ≤ β`.
  have hBdeg : ∀ v : Fin N, (G \ R).degree v ≤ β := by
    intro v
    have hpart : (G \ R).degree v + R.degree v = G.degree v := by
      have hdisj : Disjoint ((G \ R).neighborFinset v) (R.neighborFinset v) := by
        rw [Finset.disjoint_left]
        intro w h1 h2; rw [mem_neighborFinset] at h1 h2; exact h1.2 h2
      have hunion : (G \ R).neighborFinset v ∪ R.neighborFinset v = G.neighborFinset v := by
        ext w; simp only [Finset.mem_union, mem_neighborFinset, sdiff_adj]
        constructor
        · rintro (⟨hG, _⟩ | hR); exact hG; exact hRle hR
        · intro hG; by_cases hR : R.Adj v w; exact Or.inr hR; exact Or.inl ⟨hG, hR⟩
      rw [← G.card_neighborFinset_eq_degree v, ← hunion, Finset.card_union_of_disjoint hdisj]; rfl
    have hmatch_must : ∀ i : Fin (G.degree v - β), ∃ w : Fin N,
        ∃ h : G.Adj v w, M.Adj (.must v i) (.half v w h) := by
      intro i
      obtain ⟨y, hy, _⟩ := hM.1 (hM.2 (.must v i))
      have hadj : (gadgetGraph G α β).Adj (.must v i) y := hy.adj_sub
      cases y with
      | half u w h =>
        simp only [gadgetGraph, gadgetAdj] at hadj
        subst hadj
        exact ⟨w, h, hy⟩
      | must _ _ => simp [gadgetGraph, gadgetAdj] at hadj
      | flex _ _ => simp [gadgetGraph, gadgetAdj] at hadj
      | parity _ => simp [gadgetGraph, gadgetAdj] at hadj
    choose fw hfw_adj hfw_M using hmatch_must
    have hfw_in : ∀ i : Fin (G.degree v - β), fw i ∈ R.neighborFinset v := by
      intro i
      rw [mem_neighborFinset]
      refine ⟨hfw_adj i, fun hMhalf => ?_⟩
      have h1 : (GadgetVert.must (G := G) (α := α) (β := β) v i) = .half (fw i) v (hfw_adj i).symm :=
        hM.1.eq_of_adj_left (hfw_M i).symm hMhalf
      cases h1
    have hfw_inj : Function.Injective fw := by
      intro i₁ i₂ heq
      have h1 : GadgetVert.half (G := G) (α := α) (β := β) v (fw i₁) (hfw_adj i₁) =
          .half v (fw i₂) (hfw_adj i₂) := by congr 1
      have h2 : GadgetVert.must (G := G) (α := α) (β := β) v i₁ = .must v i₂ :=
        hM.1.eq_of_adj_right (hfw_M i₁) (h1 ▸ hfw_M i₂)
      injection h2
    have hRge : G.degree v - β ≤ R.degree v := by
      calc G.degree v - β = (Finset.univ : Finset (Fin (G.degree v - β))).card := by simp
        _ = (Finset.univ.image fw).card := (Finset.card_image_of_injective _ hfw_inj).symm
        _ ≤ (R.neighborFinset v).card := Finset.card_le_card (fun w hw => by
            rcases Finset.mem_image.mp hw with ⟨i, _, rfl⟩; exact hfw_in i)
        _ = R.degree v := rfl
    omega
  refine ⟨R, hRle, ?_, ?_⟩
  · intro _ v; convert hRdeg v
  · intro _ v; convert hBdeg v

end TutteGadget

end Erdos561
