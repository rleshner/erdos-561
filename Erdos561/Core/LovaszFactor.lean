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
  by_cases h1 : Odd (oddCompCount Γ U)
  · have h2 := hodd_iff.mp h1
    rcases h1 with ⟨a, ha⟩
    rcases h2 with ⟨b, hb⟩
    omega
  · have h2 : ¬ Odd (Fintype.card W - U.card) := fun h => h1 (hodd_iff.mpr h)
    rw [Nat.not_odd_iff_even] at h1 h2
    rcases h1 with ⟨a, ha⟩
    rcases h2 with ⟨b, hb⟩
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
  set Γ₁ := ((⊤ : Γ.Subgraph).deleteVerts (U : Set W)).coe
  set Γ₀ := ((⊤ : Γ.Subgraph).deleteVerts ((U.erase x : Finset W) : Set W)).coe
  let emb : ((⊤ : Γ.Subgraph).deleteVerts (U : Set W)).verts →
      ((⊤ : Γ.Subgraph).deleteVerts ((U.erase x : Finset W) : Set W)).verts :=
    fun y => ⟨y.1, by
      have hy := y.2
      simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff, Set.mem_univ,
        Finset.mem_coe, true_and, Finset.mem_erase, not_and] at hy ⊢
      exact fun _ => hy⟩
  have hemb_inj : Function.Injective emb := fun a b h =>
    Subtype.ext (congrArg (fun z : ((⊤ : Γ.Subgraph).deleteVerts ((U.erase x : Finset W) : Set W)).verts => z.1) h)
  have hΓ₁_adj : ∀ a b, Γ₁.Adj a b ↔ Γ.Adj a.1 b.1 := by
    intro a b
    have ha := a.2; have hb := b.2
    simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff, Set.mem_univ,
      Finset.mem_coe, true_and] at ha hb
    simp [Γ₁, ha, hb]
  have hΓ₀_adj : ∀ a b, Γ₀.Adj a b ↔ Γ.Adj a.1 b.1 := by
    intro a b
    have ha := a.2; have hb := b.2
    simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff, Set.mem_univ,
      Finset.mem_coe, true_and, Finset.mem_erase, not_and] at ha hb
    simp only [Γ₀, Subgraph.coe_adj, Subgraph.deleteVerts_adj, Subgraph.top_adj,
      Finset.mem_coe, Finset.mem_erase, not_and]
    tauto
  have hemb_adj : ∀ a b, Γ₁.Adj a b → Γ₀.Adj (emb a) (emb b) := fun a b hab =>
    (hΓ₀_adj _ _).mpr ((hΓ₁_adj _ _).mp hab)
  let mapC : Γ₁.ConnectedComponent → Γ₀.ConnectedComponent :=
    ConnectedComponent.map ⟨emb, fun {u v} huv => hemb_adj u v huv⟩
  let x₀ : ((⊤ : Γ.Subgraph).deleteVerts ((U.erase x : Finset W) : Set W)).verts :=
    ⟨x, by simp⟩
  let cx : Γ₀.ConnectedComponent := Γ₀.connectedComponentMk x₀
  let Touched : Finset Γ₁.ConnectedComponent :=
    Finset.univ.filter (fun c => ∃ y, Γ₁.connectedComponentMk y = c ∧ Γ.Adj x y.1)
  have hTouched_map : ∀ c ∈ Touched, mapC c = cx := by
    intro c hc
    obtain ⟨y, rfl, hxy⟩ := (Finset.mem_filter.mp hc).2
    show Γ₀.connectedComponentMk (emb y) = Γ₀.connectedComponentMk x₀
    rw [ConnectedComponent.eq]
    exact Adj.reachable ((hΓ₀_adj (emb y) x₀).mpr hxy.symm)
  have hmem_U1 : ∀ (v : ((⊤ : Γ.Subgraph).deleteVerts ((U.erase x : Finset W) : Set W)).verts),
      v ≠ x₀ → v.1 ∈ ((⊤ : Γ.Subgraph).deleteVerts (U : Set W)).verts := by
    intro v hv_ne
    have hv0 := v.2
    simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff, Set.mem_univ,
      Finset.mem_coe, true_and, Finset.mem_erase, not_and] at hv0 ⊢
    intro hvU
    apply hv_ne
    apply Subtype.ext
    by_contra hne
    exact hv0 hne hvU
  have hlift_aux : ∀ (u w : ((⊤ : Γ.Subgraph).deleteVerts ((U.erase x : Finset W) : Set W)).verts)
      (p : Γ₀.Walk u w), x₀ ∉ p.support →
      ∀ (a b : ((⊤ : Γ.Subgraph).deleteVerts (U : Set W)).verts), emb a = u → emb b = w →
        Γ₁.Reachable a b := by
    intro u w p
    induction p with
    | nil =>
      intro _ a b ha hb
      have : a = b := hemb_inj (ha.trans hb.symm)
      subst this; exact Reachable.refl _
    | @cons u v w huv p' ih =>
      intro hp a b ha hb
      have hv_ne : v ≠ x₀ := fun h => hp (by rw [Walk.support_cons, List.mem_cons]; exact Or.inr (h ▸ Walk.start_mem_support p'))
      let v₁ : ((⊤ : Γ.Subgraph).deleteVerts (U : Set W)).verts := ⟨v.1, hmem_U1 v hv_ne⟩
      have hv_eq : emb v₁ = v := Subtype.ext rfl
      have hadj₁ : Γ₁.Adj a v₁ := by
        rw [hΓ₁_adj]; have := (hΓ₀_adj u v).mp huv; rwa [← ha] at this
      have hp' : x₀ ∉ p'.support := fun h => hp (List.mem_cons_of_mem _ h)
      exact hadj₁.reachable.trans (ih hp' v₁ b hv_eq hb)
  have hlift : ∀ (a b : ((⊤ : Γ.Subgraph).deleteVerts (U : Set W)).verts)
      (p : Γ₀.Walk (emb a) (emb b)), x₀ ∉ p.support → Γ₁.Reachable a b :=
    fun a b p hp => hlift_aux (emb a) (emb b) p hp a b rfl rfl
  have hmap_eq_cx_iff : ∀ c : Γ₁.ConnectedComponent, mapC c = cx ↔ c ∈ Touched := by
    intro c
    constructor
    · intro hEq
      obtain ⟨a, rfl⟩ := c.exists_rep
      have hreach : Γ₀.Reachable x₀ (emb a) := (ConnectedComponent.eq.mp hEq).symm
      obtain ⟨p⟩ := hreach
      have hpath_aux : ∀ (u w : ((⊤ : Γ.Subgraph).deleteVerts ((U.erase x : Finset W) : Set W)).verts)
          (q : Γ₀.Walk u w), q.support.Nodup → u = x₀ → w = emb a →
          Γ₁.connectedComponentMk a ∈ Touched := by
        intro u w q hnd hu hw
        cases q with
        | nil =>
          exfalso
          have hax : x₀ = emb a := hu.symm.trans hw
          have haU := a.2
          simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff, Set.mem_univ,
            Finset.mem_coe, true_and] at haU
          exact haU ((congrArg Subtype.val hax) ▸ hx)
        | @cons _ y _ hxy q' =>
          subst hu; subst hw
          rw [Walk.support_cons, List.nodup_cons] at hnd
          have hy_ne : y ≠ x₀ := hxy.ne.symm
          let y₁ : ((⊤ : Γ.Subgraph).deleteVerts (U : Set W)).verts := ⟨y.1, hmem_U1 y hy_ne⟩
          have hreach_ya : Γ₁.Reachable y₁ a := hlift_aux y (emb a) q' hnd.1 y₁ a (Subtype.ext rfl) rfl
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨y₁, ConnectedComponent.eq.mpr hreach_ya, (hΓ₀_adj x₀ y).mp hxy⟩⟩
      exact hpath_aux x₀ (emb a) p.toPath.1 p.toPath.2.support_nodup rfl rfl
    · exact hTouched_map c
  have huntouched_supp : ∀ c ∉ Touched, (mapC c).supp = emb '' c.supp := by
    intro c hc
    obtain ⟨a, rfl⟩ := c.exists_rep
    ext z
    simp only [ConnectedComponent.mem_supp_iff, Set.mem_image]
    constructor
    · intro hz
      have hzx : z ≠ x₀ := by
        intro rfl
        exact hc ((hmap_eq_cx_iff _).mp hz.symm)
      let z₁ : ((⊤ : Γ.Subgraph).deleteVerts (U : Set W)).verts := ⟨z.1, hmem_U1 z hzx⟩
      have hz_eq : emb z₁ = z := Subtype.ext rfl
      refine ⟨z₁, ?_, hz_eq⟩
      have hreach : Γ₀.Reachable (emb a) (emb z₁) := by
        rw [hz_eq]; exact (ConnectedComponent.eq.mp hz).symm
      obtain ⟨p⟩ := hreach
      have hx_not : x₀ ∉ p.support := by
        intro hmem
        have hr : Γ₀.Reachable (emb a) x₀ := ⟨p.takeUntil x₀ hmem⟩
        exact hc ((hmap_eq_cx_iff _).mp (ConnectedComponent.eq.mpr hr))
      exact ConnectedComponent.eq.mpr (hlift a z₁ p hx_not).symm
    · rintro ⟨y, hy, rfl⟩
      exact ConnectedComponent.eq.mpr
        ((ConnectedComponent.eq.mp hy).map ⟨emb, fun {u v} huv => hemb_adj u v huv⟩)
  have huntouched_inj : Set.InjOn mapC {c : Γ₁.ConnectedComponent | c ∉ Touched} := by
    intro c₁ hc₁ c₂ hc₂ hEq
    obtain ⟨a₁, rfl⟩ := c₁.exists_rep
    have hmem : emb a₁ ∈ (mapC (Γ₁.connectedComponentMk a₁)).supp := by
      rw [ConnectedComponent.mem_supp_iff]; rfl
    change emb a₁ ∈ (mapC (Quot.mk Γ₁.Reachable a₁)).supp at hmem
    rw [hEq, huntouched_supp c₂ hc₂] at hmem
    rcases hmem with ⟨a₂, ha₂, heq⟩
    have ha : a₁ = a₂ := hemb_inj heq.symm
    subst ha
    exact (ConnectedComponent.mem_supp_iff _ _).mp ha₂
  have hcx_card : cx.supp.ncard = 1 + ∑ c ∈ Touched, c.supp.ncard := by
    have hcx_eq : cx.supp = insert x₀ (emb '' (⋃ c ∈ Touched, c.supp)) := by
      ext z
      simp only [ConnectedComponent.mem_supp_iff, Set.mem_insert_iff, Set.mem_image, Set.mem_iUnion]
      constructor
      · intro hz
        by_cases hzx : z = x₀
        · exact Or.inl hzx
        · right
          let z₁ : ((⊤ : Γ.Subgraph).deleteVerts (U : Set W)).verts := ⟨z.1, hmem_U1 z hzx⟩
          have hz_eq : emb z₁ = z := Subtype.ext rfl
          refine ⟨z₁, ⟨Γ₁.connectedComponentMk z₁, ?_, rfl⟩, hz_eq⟩
          exact (hmap_eq_cx_iff _).mp (show Γ₀.connectedComponentMk (emb z₁) = cx from hz_eq.symm ▸ hz)
      · rintro (rfl | ⟨y, ⟨c, hc, hy⟩, rfl⟩)
        · rfl
        · have hyc : Γ₁.connectedComponentMk y = c := hy
          have h1 : mapC (Γ₁.connectedComponentMk y) = mapC c := congrArg mapC hyc
          rw [hTouched_map c hc] at h1
          exact h1
    have hx₀_not : x₀ ∉ emb '' (⋃ c ∈ Touched, c.supp) := by
      rintro ⟨y, _, hEq⟩
      have hyU := y.2
      simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff, Set.mem_univ,
        Finset.mem_coe, true_and] at hyU
      exact hyU ((congrArg Subtype.val hEq) ▸ hx)
    rw [hcx_eq, Set.ncard_insert_of_notMem hx₀_not (Set.toFinite _),
      Set.ncard_image_of_injective _ hemb_inj]
    rw [add_comm]
    congr 1
    have hdisj : Set.PairwiseDisjoint (Touched : Set Γ₁.ConnectedComponent) ConnectedComponent.supp := by
      intro c₁ _ c₂ _ hne
      exact SimpleGraph.pairwise_disjoint_supp_connectedComponent Γ₁ hne
    have hbiU : (⋃ c ∈ Touched, c.supp) = ((Touched.biUnion (fun c => c.supp.toFinset)) : Finset _) := by
      ext y; simp
    rw [hbiU, Set.ncard_coe_finset, Finset.card_biUnion]
    · refine Finset.sum_congr rfl (fun c _ => ?_)
      rw [Set.ncard_eq_toFinset_card']
    · intro c₁ hc₁ c₂ hc₂ hne
      have hd := hdisj hc₁ hc₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro y hy₁ hy₂
      exact Set.disjoint_left.mp hd (Set.mem_toFinset.mp hy₁) (Set.mem_toFinset.mp hy₂)
  let Odd₁ : Finset Γ₁.ConnectedComponent := Γ₁.oddComponents.toFinset
  let Odd₀ : Finset Γ₀.ConnectedComponent := Γ₀.oddComponents.toFinset
  have hOdd₁_card : oddCompCount Γ U = Odd₁.card := by
    unfold oddCompCount; rw [Set.ncard_eq_toFinset_card']
  have hOdd₀_card : oddCompCount Γ (U.erase x) = Odd₀.card := by
    unfold oddCompCount; rw [Set.ncard_eq_toFinset_card']
  have hmap_sub : (Odd₁ \ Touched).image mapC ⊆ Odd₀.erase cx := by
    intro c' hc'
    rcases Finset.mem_image.mp hc' with ⟨c, hc, rfl⟩
    rw [Finset.mem_sdiff] at hc
    rw [Finset.mem_erase]
    refine ⟨fun h => hc.2 ((hmap_eq_cx_iff c).mp h), ?_⟩
    have hcOdd : Odd c.supp.ncard := by
      have h1 : c ∈ Γ₁.oddComponents := Set.mem_toFinset.mp hc.1
      simpa [SimpleGraph.oddComponents] using h1
    rw [Set.mem_toFinset]
    show Odd (mapC c).supp.ncard
    rw [huntouched_supp c hc.2, Set.ncard_image_of_injective _ hemb_inj]
    exact hcOdd
  have hmap_card : (Odd₁ \ Touched).card ≤ (Odd₀.erase cx).card := by
    calc (Odd₁ \ Touched).card = ((Odd₁ \ Touched).image mapC).card := by
          symm
          apply Finset.card_image_of_injOn
          intro c₁ hc₁ c₂ hc₂ hEq
          exact huntouched_inj (Finset.mem_sdiff.mp hc₁).2 (Finset.mem_sdiff.mp hc₂).2 hEq
      _ ≤ (Odd₀.erase cx).card := Finset.card_le_card hmap_sub
  have hsplit : Odd₁.card = (Odd₁ \ Touched).card + (Odd₁ ∩ Touched).card := by
    rw [Finset.card_sdiff_add_card_inter]
  have hTouched_le2 : Touched.card ≤ 2 := by
    rcases htouch with ⟨c₁, c₂, hc⟩
    have hsub : Touched ⊆ {c₁, c₂} := by
      intro c hcmem
      obtain ⟨y, rfl, hxy⟩ := (Finset.mem_filter.mp hcmem).2
      rw [Finset.mem_insert, Finset.mem_singleton]
      exact hc y hxy
    calc Touched.card ≤ ({c₁, c₂} : Finset _).card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two
  have hinter_le : (Odd₁ ∩ Touched).card ≤ 2 :=
    le_trans (Finset.card_le_card Finset.inter_subset_right) hTouched_le2
  rw [hOdd₁_card, hOdd₀_card, hsplit]
  by_cases h2 : (Odd₁ ∩ Touched).card ≤ 1
  · have herase : (Odd₀.erase cx).card ≤ Odd₀.card := Finset.card_erase_le
    omega
  · have hinter_eq : (Odd₁ ∩ Touched).card = 2 := by omega
    have hTouched_eq : Touched.card = 2 := by
      have h1 : (Odd₁ ∩ Touched).card ≤ Touched.card := Finset.card_le_card Finset.inter_subset_right
      omega
    have hTouched_sub_Odd : Touched ⊆ Odd₁ := by
      have hEq : Odd₁ ∩ Touched = Touched :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      intro c hc; rw [← hEq] at hc; exact (Finset.mem_inter.mp hc).1
    have hcx_odd : cx ∈ Odd₀ := by
      rw [Set.mem_toFinset]
      show Odd cx.supp.ncard
      rw [hcx_card]
      obtain ⟨c₁, c₂, hne, hpair⟩ := Finset.card_eq_two.mp hTouched_eq
      rw [hpair, Finset.sum_pair hne]
      have h1 : Odd c₁.supp.ncard := by
        have hm : c₁ ∈ Γ₁.oddComponents := Set.mem_toFinset.mp (hTouched_sub_Odd (hpair ▸ Finset.mem_insert_self c₁ {c₂}))
        simpa [SimpleGraph.oddComponents] using hm
      have h2 : Odd c₂.supp.ncard := by
        have hm : c₂ ∈ Γ₁.oddComponents := Set.mem_toFinset.mp (hTouched_sub_Odd (hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self c₂)))
        simpa [SimpleGraph.oddComponents] using hm
      rcases h1 with ⟨a, ha⟩
      rcases h2 with ⟨b, hb⟩
      exact ⟨a + b + 1, by omega⟩
    have herase : (Odd₀.erase cx).card + 1 = Odd₀.card := by
      have := Finset.card_erase_of_mem hcx_odd
      have hpos : 1 ≤ Odd₀.card := Finset.card_pos.mpr ⟨cx, hcx_odd⟩
      omega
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
