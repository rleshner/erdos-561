module

public import Erdos561.Core.ExactCases
public import Erdos561.Core.LovaszFactor

@[expose] public section

/-!
# Converse Direction of the Tutte Gadget Reduction & Unconditional Erdős #561 Theorems

This file completes the unconditional proof of `lovasz_ab_factor_criterion : LovaszABFactorCriterion`
from `SimpleGraph.tutte` and `oddCompCount_erase_ge`, and derives the unconditional theorems:
- `erdos_561_unconditional` (all `s, t ≥ 1`, no parity restrictions, under the per-level Odd-Odd or
  Lovász quadratic edge-count criterion),
- `erdos_561_large_stars` (all `s, t ≥ 1`, all parities, whenever `n_s + m_t ≥ 2(s + t)`).
-/

namespace Erdos561

open SimpleGraph Finset

/-- All half-edge vertices at `v` in `GadgetVert G α β`. -/
noncomputable def halfFinset {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (α β : ℕ) (v : Fin N) : Finset (GadgetVert G α β) := by
  classical
  exact Finset.univ.filter (fun x => match x with | .half u _ _ => u = v | _ => False)

lemma card_halfFinset {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (α β : ℕ) (v : Fin N) : (halfFinset G α β v).card = G.degree v := by
  classical
  rw [← G.card_neighborFinset_eq_degree v]
  refine Finset.card_bij (fun x _ => match x with | .half _ w _ => w | _ => v) ?_ ?_ ?_
  · intro x hx
    cases x with
    | half u w h =>
      have hu : u = v := (Finset.mem_filter.mp hx).2
      subst u; exact (mem_neighborFinset G v w).mpr h
    | must _ _ => simp [halfFinset] at hx
    | flex _ _ => simp [halfFinset] at hx
    | parity _ => simp [halfFinset] at hx
  · intro x₁ hx₁ x₂ hx₂ heq
    cases x₁ with
    | half u₁ w₁ h₁ =>
      have hu₁ : u₁ = v := (Finset.mem_filter.mp hx₁).2; subst u₁
      cases x₂ with
      | half u₂ w₂ h₂ =>
        have hu₂ : u₂ = v := (Finset.mem_filter.mp hx₂).2; subst u₂
        dsimp at heq; subst heq; rfl
      | must _ _ => simp [halfFinset] at hx₂
      | flex _ _ => simp [halfFinset] at hx₂
      | parity _ => simp [halfFinset] at hx₂
    | must _ _ => simp [halfFinset] at hx₁
    | flex _ _ => simp [halfFinset] at hx₁
    | parity _ => simp [halfFinset] at hx₁
  · intro w hw
    have hadj : G.Adj v w := (mem_neighborFinset G v w).mp hw
    exact ⟨.half v w hadj, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩

/-- All global-clique vertices (`flex` and `parity`) in `GadgetVert G α β`. -/
noncomputable def flexAllFinset {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (α β : ℕ) : Finset (GadgetVert G α β) := by
  classical
  exact Finset.univ.filter (fun x => match x with | .flex _ _ => True | .parity _ => True | _ => False)

lemma flexAllFinset_clique {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (α β : ℕ) {x y : GadgetVert G α β} (hx : x ∈ flexAllFinset G α β) (hy : y ∈ flexAllFinset G α β)
    (hne : x ≠ y) : (gadgetGraph G α β).Adj x y := by
  cases x <;> cases y <;> simp only [flexAllFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
  · simp only [gadgetGraph, gadgetAdj]
    rintro ⟨rfl, hj⟩
    exact hne (by congr 1; exact eq_of_heq hj)
  · simp [gadgetGraph, gadgetAdj]
  · simp [gadgetGraph, gadgetAdj]
  · exact absurd rfl hne

/-- Which base vertex `v : Fin N` a gadget vertex belongs to (if not `parity`). -/
def belongsTo {N : ℕ} {G : SimpleGraph (Fin N)} [DecidableRel G.Adj] {α β : ℕ}
    (v : Fin N) : GadgetVert G α β → Prop
  | .half u _ _ => u = v
  | .must u _ => u = v
  | .flex u _ => u = v
  | .parity _ => False

set_option maxHeartbeats 800000 in
/-- **Unconditional Lovász `(α, β)`-Factor Criterion with Component Parity & Tutte–Berge Deficiency**
via `SimpleGraph.tutte`. Preserves the full deficiency bound
`(oddCompCount (gadgetGraph G α β) A - A.card) + lovaszA G α β S T ≤ Cs.card + 1` for every
`A : Finset (GadgetVert G α β)`. -/
theorem lovasz_ab_factor_criterion_deficiency
    (N : ℕ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (α β : ℕ) (hα : 1 ≤ α) (hβ : 1 ≤ β)
    (hdeg : ∀ v : Fin N, G.degree v ≤ α + β)
    (hno : ¬ HasABColoring G α β) :
    ∃ (S T : Finset (Fin N)) (Cs : Finset (Finset (Fin N))),
      Disjoint S T ∧
      (∀ C ∈ Cs, C ⊆ Finset.univ \ (S ∪ T)) ∧
      (∀ C ∈ Cs, C.Nonempty) ∧
      (Cs : Set (Finset (Fin N))).PairwiseDisjoint id ∧
      (∀ C ∈ Cs, ∀ u ∈ C, ∀ w ∈ Finset.univ \ (S ∪ T), G.Adj u w → w ∈ C) ∧
      (∀ C ∈ Cs, ∀ v ∈ C, G.degree v = α + β) ∧
      lovaszA G α β S T < (Cs.card : ℤ) ∧
      (∀ C ∈ Cs, Odd (β * C.card + (crossEdges G C S).card)) ∧
      (∀ A : Finset (GadgetVert G α β),
        ((oddCompCount (gadgetGraph G α β) A : ℤ) - (A.card : ℤ)) + lovaszA G α β S T ≤
          (Cs.card : ℤ) + 1) := by
  classical
  let W := GadgetVert G α β
  let Γ : SimpleGraph W := gadgetGraph G α β
  -- Step 1: No perfect matching in `Γ`, so by Tutte's theorem a Tutte violator exists.
  have hnoPM : ∀ M : Γ.Subgraph, ¬ M.IsPerfectMatching := fun M hM =>
    hno (hasABColoring_of_perfectMatching G α β hdeg M hM)
  have hexViol : ∃ u : Set W, Γ.IsTutteViolator u := by
    by_contra hall
    push Not at hall
    obtain ⟨M, hM⟩ := SimpleGraph.tutte.mpr hall
    exact hnoPM M hM
  obtain ⟨u₀, hu₀⟩ := hexViol
  -- Step 2: Maximize `def(U) = oddCompCount Γ U - U.card` and among maximizers minimize `U.card`.
  let defVal : Finset W → ℤ := fun U => (oddCompCount Γ U : ℤ) - (U.card : ℤ)
  obtain ⟨U_max, _, hU_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Finset W)) defVal Finset.univ_nonempty
  let MaxSet : Finset (Finset W) := Finset.univ.filter (fun U => defVal U = defVal U_max)
  have hMaxSet_ne : MaxSet.Nonempty := ⟨U_max, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  obtain ⟨U, hU_mem, hU_min⟩ := Finset.exists_min_image MaxSet Finset.card hMaxSet_ne
  have hU_max_eq : defVal U = defVal U_max := (Finset.mem_filter.mp hU_mem).2
  have hU_ge : ∀ U' : Finset W, defVal U' ≤ defVal U := fun U' =>
    hU_max_eq.symm ▸ hU_max U' (Finset.mem_univ _)
  have hdef_pos : (1 : ℤ) ≤ defVal U := by
    have hu₀_fin : (u₀.toFinset.card : ℤ) < (oddCompCount Γ u₀.toFinset : ℤ) := by
      unfold SimpleGraph.IsTutteViolator at hu₀
      unfold oddCompCount
      rw [Set.coe_toFinset]
      rw [Set.ncard_eq_toFinset_card'] at hu₀
      exact_mod_cast hu₀
    have hle := hU_ge u₀.toFinset
    dsimp only [defVal] at hle ⊢
    omega
  -- Since `|W|` is even, `oddCompCount Γ U - U.card` is even, hence `≥ 2`.
  have hdef_ge2 : (U.card : ℤ) + 2 ≤ (oddCompCount Γ U : ℤ) := by
    have heven := card_gadgetVert_even G α β hdeg
    have hpar := oddCompCount_parity Γ U
    change (oddCompCount Γ U + U.card) % 2 = Fintype.card (GadgetVert G α β) % 2 at hpar
    rcases heven with ⟨k, hk⟩
    have hmod : (oddCompCount Γ U + U.card) % 2 = 0 := by omega
    dsimp only [defVal] at hdef_pos
    omega
  let Γ₁ := ((⊤ : Γ.Subgraph).deleteVerts (U : Set W)).coe
  have hΓ₁_adj : ∀ a b : ((⊤ : Γ.Subgraph).deleteVerts (U : Set W)).verts,
      Γ₁.Adj a b ↔ Γ.Adj a.1 b.1 := by
    intro a b
    have ha := a.2; have hb := b.2
    simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff, Set.mem_univ,
      Finset.mem_coe, true_and] at ha hb
    simp [Γ₁, ha, hb]
  -- `Γ₁` has at least one connected component (since `oddCompCount Γ U ≥ 2`).
  have hΓ₁_ne : Nonempty Γ₁.ConnectedComponent := by
    have hpos : 0 < Γ₁.oddComponents.ncard := by
      change (U.card : ℤ) + 2 ≤ (Γ₁.oddComponents.ncard : ℤ) at hdef_ge2; omega
    obtain ⟨c, _⟩ := Set.nonempty_of_ncard_ne_zero (Nat.ne_of_gt hpos)
    exact ⟨c⟩
  let c₀ : Γ₁.ConnectedComponent := Classical.arbitrary _
  -- Step 3: Minimality consequence — no `x ∈ U` touches ≤ 2 components of `Γ₁`.
  have hno_touch2 : ∀ x ∈ U, ¬ ∃ c₁ c₂ : Γ₁.ConnectedComponent,
      ∀ y : ((⊤ : Γ.Subgraph).deleteVerts (U : Set W)).verts,
        Γ.Adj x y.1 → Γ₁.connectedComponentMk y = c₁ ∨ Γ₁.connectedComponentMk y = c₂ := by
    intro x hx htouch
    have her := oddCompCount_erase_ge Γ U x hx htouch
    have hcard_er : (U.erase x).card + 1 = U.card := by
      have := Finset.card_erase_of_mem hx
      have hpos : 1 ≤ U.card := Finset.card_pos.mpr ⟨x, hx⟩
      omega
    have hdef_le : defVal U ≤ defVal (U.erase x) := by
      dsimp only [defVal]; omega
    have hdef_eq : defVal (U.erase x) = defVal U_max := le_antisymm (hU_max _ (Finset.mem_univ _)) (hU_max_eq ▸ hdef_le)
    have hmem_er : U.erase x ∈ MaxSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdef_eq⟩
    have hmin_le := hU_min (U.erase x) hmem_er
    omega
  -- Helper: all vertices of `flexAllFinset G α β` outside `U` lie in one component `cFlex`.
  have hFlex_comp : ∃ cFlex : Γ₁.ConnectedComponent,
      ∀ y : ((⊤ : Γ.Subgraph).deleteVerts (U : Set W)).verts,
        y.1 ∈ flexAllFinset G α β → Γ₁.connectedComponentMk y = cFlex := by
    by_cases hex : ∃ y : ((⊤ : Γ.Subgraph).deleteVerts (U : Set W)).verts, y.1 ∈ flexAllFinset G α β
    · obtain ⟨y₀, hy₀⟩ := hex
      refine ⟨Γ₁.connectedComponentMk y₀, fun y hy => ?_⟩
      by_cases heq : y = y₀
      · rw [heq]
      · rw [ConnectedComponent.eq]
        have hne : y.1 ≠ y₀.1 := fun h => heq (Subtype.ext h)
        exact Adj.reachable ((hΓ₁_adj y y₀).mpr (flexAllFinset_clique G α β hy hy₀ hne))
    · push Not at hex
      exact ⟨c₀, fun y hy => absurd hy (hex y)⟩
  obtain ⟨cFlex, hcFlex⟩ := hFlex_comp
  -- Step 4: Partition `Fin N` into `S`, `T`, `Y`.
  let S : Finset (Fin N) := Finset.univ.filter (fun v => coreFinset G α β v ⊆ U)
  let T : Finset (Fin N) := (Finset.univ \ S).filter (fun v => halfFinset G α β v ⊆ U)
  let Y : Finset (Fin N) := Finset.univ \ (S ∪ T)
  have hST : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro v hvS hvT
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hvT).1).2 hvS
  -- Fact A: `parity h ∉ U`.
  have hparity_notU : ∀ h : Odd (α * N), GadgetVert.parity (G := G) (α := α) (β := β) h ∉ U := by
    intro h hmem
    apply hno_touch2 (.parity h) hmem
    refine ⟨cFlex, cFlex, fun y hy => Or.inl (hcFlex y ?_)⟩
    cases hy1 : y.1 with
    | flex _ _ => simp [flexAllFinset]
    | parity _ => simp [flexAllFinset]
    | half _ _ _ => rw [hy1] at hy; simp [Γ, gadgetGraph, gadgetAdj] at hy
    | must _ _ => rw [hy1] at hy; simp [Γ, gadgetGraph, gadgetAdj] at hy
  -- Fact B: For `v ∈ S`, `Disjoint (halfFinset G α β v) U`.
  have hS_half : ∀ v ∈ S, Disjoint (halfFinset G α β v) U := by
    intro v hvS
    have hcore_sub : coreFinset G α β v ⊆ U := (Finset.mem_filter.mp hvS).2
    rw [Finset.disjoint_left]
    intro x hx hxU
    cases hx_eq : x with
    | half u w h =>
      rw [hx_eq] at hx hxU
      have hu : u = v := (Finset.mem_filter.mp hx).2; subst u
      apply hno_touch2 (.half v w h) hxU
      by_cases hwu : GadgetVert.half (G := G) (α := α) (β := β) w v h.symm ∈ U
      · refine ⟨c₀, c₀, fun y hy => ?_⟩
        exfalso
        have hy_notU : y.1 ∉ U := by
          have := y.2; simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff,
            Set.mem_univ, Finset.mem_coe, true_and] at this; exact this
        cases hy1 : y.1 with
        | half u' w' h' =>
          rw [hy1] at hy hy_notU; simp only [Γ, gadgetGraph, gadgetAdj] at hy
          rcases hy with ⟨rfl, rfl⟩; exact hy_notU hwu
        | must u' i =>
          rw [hy1] at hy hy_notU; simp only [Γ, gadgetGraph, gadgetAdj] at hy; subst hy
          exact hy_notU (hcore_sub (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)))
        | flex u' j =>
          rw [hy1] at hy hy_notU; simp only [Γ, gadgetGraph, gadgetAdj] at hy; subst hy
          exact hy_notU (hcore_sub (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)))
        | parity _ => rw [hy1] at hy; simp [Γ, gadgetGraph, gadgetAdj] at hy
      · let y₀ : ((⊤ : Γ.Subgraph).deleteVerts (U : Set W)).verts :=
          ⟨.half w v h.symm, by simp [hwu]⟩
        refine ⟨Γ₁.connectedComponentMk y₀, c₀, fun y hy => Or.inl ?_⟩
        have hy_notU : y.1 ∉ U := by
          have := y.2; simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff,
            Set.mem_univ, Finset.mem_coe, true_and] at this; exact this
        cases hy1 : y.1 with
        | half u' w' h' =>
          rw [hy1] at hy; simp only [Γ, gadgetGraph, gadgetAdj] at hy
          rcases hy with ⟨rfl, rfl⟩
          have : y = y₀ := Subtype.ext hy1
          rw [this]
        | must u' i =>
          rw [hy1] at hy hy_notU; simp only [Γ, gadgetGraph, gadgetAdj] at hy; subst hy
          exact absurd (hcore_sub (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))) hy_notU
        | flex u' j =>
          rw [hy1] at hy hy_notU; simp only [Γ, gadgetGraph, gadgetAdj] at hy; subst hy
          exact absurd (hcore_sub (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩))) hy_notU
        | parity _ => rw [hy1] at hy; simp [Γ, gadgetGraph, gadgetAdj] at hy
    | must _ _ => simp [halfFinset, hx_eq] at hx
    | flex _ _ => simp [halfFinset, hx_eq] at hx
    | parity _ => simp [halfFinset, hx_eq] at hx
  -- Fact C: For `v ∈ T`, `Disjoint (coreFinset G α β v) U`.
  have hT_core : ∀ v ∈ T, Disjoint (coreFinset G α β v) U := by
    intro v hvT
    have hhalf_sub : halfFinset G α β v ⊆ U := (Finset.mem_filter.mp hvT).2
    rw [Finset.disjoint_left]
    intro x hx hxU
    rcases Finset.mem_union.mp hx with hmust | hflex
    · rcases Finset.mem_image.mp hmust with ⟨i, _, rfl⟩
      apply hno_touch2 (.must v i) hxU
      refine ⟨c₀, c₀, fun y hy => ?_⟩
      exfalso
      have hy_notU : y.1 ∉ U := by
        have := y.2; simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff,
          Set.mem_univ, Finset.mem_coe, true_and] at this; exact this
      cases hy1 : y.1 with
      | half u' w' h' =>
        rw [hy1] at hy hy_notU; simp only [Γ, gadgetGraph, gadgetAdj] at hy; subst hy
        exact hy_notU (hhalf_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩))
      | must _ _ => rw [hy1] at hy; simp [Γ, gadgetGraph, gadgetAdj] at hy
      | flex _ _ => rw [hy1] at hy; simp [Γ, gadgetGraph, gadgetAdj] at hy
      | parity _ => rw [hy1] at hy; simp [Γ, gadgetGraph, gadgetAdj] at hy
    · rcases Finset.mem_image.mp hflex with ⟨j, _, rfl⟩
      apply hno_touch2 (.flex v j) hxU
      refine ⟨cFlex, cFlex, fun y hy => Or.inl (hcFlex y ?_)⟩
      have hy_notU : y.1 ∉ U := by
        have := y.2; simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff,
          Set.mem_univ, Finset.mem_coe, true_and] at this; exact this
      cases hy1 : y.1 with
      | half u' w' h' =>
        rw [hy1] at hy hy_notU; simp only [Γ, gadgetGraph, gadgetAdj] at hy; subst hy
        exact absurd (hhalf_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)) hy_notU
      | must _ _ => rw [hy1] at hy; simp [Γ, gadgetGraph, gadgetAdj] at hy
      | flex _ _ => simp [flexAllFinset]
      | parity _ => simp [flexAllFinset]
  -- Fact D: For `v ∈ Y`, `Disjoint (halfFinset G α β v) U`.
  have hY_half : ∀ v ∈ Y, Disjoint (halfFinset G α β v) U := by
    intro v hvY
    have hvnotS : v ∉ S := fun h => (Finset.mem_sdiff.mp hvY).2 (Finset.mem_union_left _ h)
    have hvnotT : v ∉ T := fun h => (Finset.mem_sdiff.mp hvY).2 (Finset.mem_union_right _ h)
    have hex_h0 : ∃ h0 ∈ halfFinset G α β v, h0 ∉ U := by
      by_contra hall; push Not at hall
      exact hvnotT (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvnotS⟩, hall⟩)
    obtain ⟨h0, hh0_mem, hh0_notU⟩ := hex_h0
    let y_h0 : ((⊤ : Γ.Subgraph).deleteVerts (U : Set W)).verts :=
      ⟨h0, by simp [hh0_notU]⟩
    rw [Finset.disjoint_left]
    intro x hx hxU
    cases hx_eq : x with
    | half u w h =>
      rw [hx_eq] at hx hxU
      have hu : u = v := (Finset.mem_filter.mp hx).2; subst u
      apply hno_touch2 (.half v w h) hxU
      let c_other : Γ₁.ConnectedComponent :=
        if hwu : GadgetVert.half (G := G) (α := α) (β := β) w v h.symm ∈ U then c₀
        else Γ₁.connectedComponentMk ⟨.half w v h.symm, by simp [hwu]⟩
      refine ⟨Γ₁.connectedComponentMk y_h0, c_other, fun y hy => ?_⟩
      cases hy1 : y.1 with
      | half u' w' h' =>
        right
        rw [hy1] at hy; simp only [Γ, gadgetGraph, gadgetAdj] at hy
        rcases hy with ⟨hu', hw'⟩; subst u'; subst w'
        have hwu : GadgetVert.half (G := G) (α := α) (β := β) w v h.symm ∉ U := by
          have := y.2; simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff,
            Set.mem_univ, Finset.mem_coe, true_and] at this; rwa [hy1] at this
        simp only [c_other, dif_neg hwu]
        congr 1; exact Subtype.ext hy1
      | must u' i =>
        left
        rw [hy1] at hy; simp only [Γ, gadgetGraph, gadgetAdj] at hy; subst hy
        rw [ConnectedComponent.eq]
        apply Adj.reachable
        rw [hΓ₁_adj, hy1]
        cases hh0_eq : h0 with
        | half u₀ w₀ h₀ =>
          rw [hh0_eq] at hh0_mem
          have hu₀ : u₀ = v := (Finset.mem_filter.mp hh0_mem).2; subst u₀
          simp [Γ, gadgetGraph, gadgetAdj, y_h0, hh0_eq]
        | must _ _ => simp [halfFinset, hh0_eq] at hh0_mem
        | flex _ _ => simp [halfFinset, hh0_eq] at hh0_mem
        | parity _ => simp [halfFinset, hh0_eq] at hh0_mem
      | flex u' j =>
        left
        rw [hy1] at hy; simp only [Γ, gadgetGraph, gadgetAdj] at hy; subst hy
        rw [ConnectedComponent.eq]
        apply Adj.reachable
        rw [hΓ₁_adj, hy1]
        cases hh0_eq : h0 with
        | half u₀ w₀ h₀ =>
          rw [hh0_eq] at hh0_mem
          have hu₀ : u₀ = v := (Finset.mem_filter.mp hh0_mem).2; subst u₀
          simp [Γ, gadgetGraph, gadgetAdj, y_h0, hh0_eq]
        | must _ _ => simp [halfFinset, hh0_eq] at hh0_mem
        | flex _ _ => simp [halfFinset, hh0_eq] at hh0_mem
        | parity _ => simp [halfFinset, hh0_eq] at hh0_mem
      | parity _ => rw [hy1] at hy; simp [Γ, gadgetGraph, gadgetAdj] at hy
    | must _ _ => simp [halfFinset, hx_eq] at hx
    | flex _ _ => simp [halfFinset, hx_eq] at hx
    | parity _ => simp [halfFinset, hx_eq] at hx
  -- Fact E: For `v ∈ Y`, `Disjoint (coreFinset G α β v) U`.
  have hY_core : ∀ v ∈ Y, Disjoint (coreFinset G α β v) U := by
    intro v hvY
    have hvnotS : v ∉ S := fun h => (Finset.mem_sdiff.mp hvY).2 (Finset.mem_union_left _ h)
    have hex_c0 : ∃ c ∈ coreFinset G α β v, c ∉ U := by
      by_contra hall; push Not at hall
      exact hvnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩)
    obtain ⟨cv, hcv_mem, hcv_notU⟩ := hex_c0
    let y_cv : ((⊤ : Γ.Subgraph).deleteVerts (U : Set W)).verts :=
      ⟨cv, by simp [hcv_notU]⟩
    rw [Finset.disjoint_left]
    intro x hx hxU
    rcases Finset.mem_union.mp hx with hmust | hflex
    · rcases Finset.mem_image.mp hmust with ⟨i, _, rfl⟩
      apply hno_touch2 (.must v i) hxU
      refine ⟨Γ₁.connectedComponentMk y_cv, c₀, fun y hy => Or.inl ?_⟩
      cases hy1 : y.1 with
      | half u' w' h' =>
        rw [hy1] at hy; simp only [Γ, gadgetGraph, gadgetAdj] at hy; subst hy
        rw [ConnectedComponent.eq]
        apply Adj.reachable
        rw [hΓ₁_adj, hy1]
        rcases Finset.mem_union.mp hcv_mem with hm | hf
        · rcases Finset.mem_image.mp hm with ⟨i', _, rfl⟩; simp [Γ, gadgetGraph, gadgetAdj, y_cv]
        · rcases Finset.mem_image.mp hf with ⟨j', _, rfl⟩; simp [Γ, gadgetGraph, gadgetAdj, y_cv]
      | must _ _ => rw [hy1] at hy; simp [Γ, gadgetGraph, gadgetAdj] at hy
      | flex _ _ => rw [hy1] at hy; simp [Γ, gadgetGraph, gadgetAdj] at hy
      | parity _ => rw [hy1] at hy; simp [Γ, gadgetGraph, gadgetAdj] at hy
    · rcases Finset.mem_image.mp hflex with ⟨j, _, rfl⟩
      apply hno_touch2 (.flex v j) hxU
      refine ⟨Γ₁.connectedComponentMk y_cv, cFlex, fun y hy => ?_⟩
      cases hy1 : y.1 with
      | half u' w' h' =>
        left
        rw [hy1] at hy; simp only [Γ, gadgetGraph, gadgetAdj] at hy; subst hy
        rw [ConnectedComponent.eq]
        apply Adj.reachable
        rw [hΓ₁_adj, hy1]
        rcases Finset.mem_union.mp hcv_mem with hm | hf
        · rcases Finset.mem_image.mp hm with ⟨i', _, rfl⟩; simp [Γ, gadgetGraph, gadgetAdj, y_cv]
        · rcases Finset.mem_image.mp hf with ⟨j', _, rfl⟩; simp [Γ, gadgetGraph, gadgetAdj, y_cv]
      | must _ _ => rw [hy1] at hy; simp [Γ, gadgetGraph, gadgetAdj] at hy
      | flex _ _ => right; exact hcFlex y (by simp [flexAllFinset, hy1])
      | parity _ => right; exact hcFlex y (by simp [flexAllFinset, hy1])
  -- Step 5: Exact cardinality `U.card = α * S.card + ∑ v ∈ T, G.degree v`.
  have hU_eq : U = S.biUnion (coreFinset G α β) ∪ T.biUnion (halfFinset G α β) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_biUnion]
    constructor
    · intro hxU
      cases hx_eq : x with
      | half u w h =>
        rw [hx_eq] at hxU
        have hx_half : GadgetVert.half (G := G) (α := α) (β := β) u w h ∈ halfFinset G α β u :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        by_cases huS : u ∈ S
        · exact absurd hxU (Finset.disjoint_left.mp (hS_half u huS) hx_half)
        · by_cases huT : u ∈ T
          · exact Or.inr ⟨u, huT, hx_half⟩
          · have huY : u ∈ Y := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [huS, huT]⟩
            exact absurd hxU (Finset.disjoint_left.mp (hY_half u huY) hx_half)
      | must v i =>
        rw [hx_eq] at hxU
        have hx_core : GadgetVert.must (G := G) (α := α) (β := β) v i ∈ coreFinset G α β v :=
          Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
        by_cases hvS : v ∈ S
        · exact Or.inl ⟨v, hvS, hx_core⟩
        · by_cases hvT : v ∈ T
          · exact absurd hxU (Finset.disjoint_left.mp (hT_core v hvT) hx_core)
          · have hvY : v ∈ Y := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hvS, hvT]⟩
            exact absurd hxU (Finset.disjoint_left.mp (hY_core v hvY) hx_core)
      | flex v j =>
        rw [hx_eq] at hxU
        have hx_core : GadgetVert.flex (G := G) (α := α) (β := β) v j ∈ coreFinset G α β v :=
          Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
        by_cases hvS : v ∈ S
        · exact Or.inl ⟨v, hvS, hx_core⟩
        · by_cases hvT : v ∈ T
          · exact absurd hxU (Finset.disjoint_left.mp (hT_core v hvT) hx_core)
          · have hvY : v ∈ Y := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hvS, hvT]⟩
            exact absurd hxU (Finset.disjoint_left.mp (hY_core v hvY) hx_core)
      | parity h =>
        rw [hx_eq] at hxU; exact absurd hxU (hparity_notU h)
    · rintro (⟨v, hvS, hx⟩ | ⟨v, hvT, hx⟩)
      · exact (Finset.mem_filter.mp hvS).2 hx
      · exact (Finset.mem_filter.mp hvT).2 hx
  have hU_card : U.card = α * S.card + ∑ v ∈ T, G.degree v := by
    have hdisj_ST_biU : Disjoint (S.biUnion (coreFinset G α β)) (T.biUnion (halfFinset G α β)) := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      rcases Finset.mem_biUnion.mp h1 with ⟨v₁, _, hx1⟩
      rcases Finset.mem_biUnion.mp h2 with ⟨v₂, _, hx2⟩
      rcases Finset.mem_union.mp hx1 with hm | hf
      · rcases Finset.mem_image.mp hm with ⟨i, _, rfl⟩; simp [halfFinset] at hx2
      · rcases Finset.mem_image.mp hf with ⟨j, _, rfl⟩; simp [halfFinset] at hx2
    have hdisj_core : Set.PairwiseDisjoint (S : Set (Fin N)) (coreFinset G α β) := by
      intro v₁ _ v₂ _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro x h1 h2
      rcases Finset.mem_union.mp h1 with hm1 | hf1 <;> rcases Finset.mem_union.mp h2 with hm2 | hf2
      · rcases Finset.mem_image.mp hm1 with ⟨i₁, _, rfl⟩
        rcases Finset.mem_image.mp hm2 with ⟨i₂, _, h⟩; injection h with hv; exact hne hv.symm
      · rcases Finset.mem_image.mp hm1 with ⟨i₁, _, rfl⟩
        rcases Finset.mem_image.mp hf2 with ⟨j₂, _, h⟩; cases h
      · rcases Finset.mem_image.mp hf1 with ⟨j₁, _, rfl⟩
        rcases Finset.mem_image.mp hm2 with ⟨i₂, _, h⟩; cases h
      · rcases Finset.mem_image.mp hf1 with ⟨j₁, _, rfl⟩
        rcases Finset.mem_image.mp hf2 with ⟨j₂, _, h⟩; injection h with hv; exact hne hv.symm
    have hdisj_half : Set.PairwiseDisjoint (T : Set (Fin N)) (halfFinset G α β) := by
      intro v₁ _ v₂ _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro x h1 h2
      cases x with
      | half u w h =>
        have e1 : u = v₁ := (Finset.mem_filter.mp h1).2
        have e2 : u = v₂ := (Finset.mem_filter.mp h2).2
        exact hne (e1.symm.trans e2)
      | must _ _ => simp [halfFinset] at h1
      | flex _ _ => simp [halfFinset] at h1
      | parity _ => simp [halfFinset] at h1
    rw [hU_eq, Finset.card_union_of_disjoint hdisj_ST_biU,
      Finset.card_biUnion hdisj_core, Finset.card_biUnion hdisj_half]
    congr 1
    · calc ∑ v ∈ S, (coreFinset G α β v).card = ∑ _v ∈ S, α :=
            Finset.sum_congr rfl (fun v _ => card_coreFinset G α β hdeg v)
        _ = α * S.card := by simp [mul_comm]
    · exact Finset.sum_congr rfl (fun v _ => card_halfFinset G α β v)
  -- Step 6: Classify all odd components of `Γ₁`.
  let OddAll : Finset Γ₁.ConnectedComponent := Γ₁.oddComponents.toFinset
  have hOddAll_card : oddCompCount Γ U = OddAll.card := by
    unfold oddCompCount; rw [Set.ncard_eq_toFinset_card']
  let OddFlex : Finset Γ₁.ConnectedComponent := OddAll.filter (fun K => K = cFlex)
  let OddMustT : Finset Γ₁.ConnectedComponent :=
    OddAll.filter (fun K => ∃ v ∈ T, ∃ i : Fin (G.degree v - β),
      ∃ hv : GadgetVert.must (G := G) (α := α) (β := β) v i ∈ ((⊤ : Γ.Subgraph).deleteVerts (U : Set W)).verts,
        Γ₁.connectedComponentMk ⟨.must v i, hv⟩ = K)
  let OddHalfST : Finset Γ₁.ConnectedComponent :=
    OddAll.filter (fun K => ∃ u ∈ S, ∃ v ∈ T, ∃ h : G.Adj u v,
      ∃ hv : GadgetVert.half (G := G) (α := α) (β := β) u v h ∈ ((⊤ : Γ.Subgraph).deleteVerts (U : Set W)).verts,
        Γ₁.connectedComponentMk ⟨.half u v h, hv⟩ = K)
  let OddY : Finset Γ₁.ConnectedComponent := OddAll \ (OddFlex ∪ OddMustT ∪ OddHalfST)
  have hOddFlex_le : OddFlex.card ≤ 1 := by
    have hsub : OddFlex ⊆ {cFlex} := fun K hK => Finset.mem_singleton.mpr (Finset.mem_filter.mp hK).2
    exact le_trans (Finset.card_le_card hsub) (by simp)
  have hOddMustT_le : OddMustT.card ≤ ∑ v ∈ T, (G.degree v - β) := by
    let MustT : Finset W := T.biUnion (fun v => Finset.univ.image (GadgetVert.must (G := G) (α := α) (β := β) v))
    have hMustT_card : MustT.card = ∑ v ∈ T, (G.degree v - β) := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl (fun v _ => ?_)
        rw [Finset.card_image_of_injective _ (fun i₁ i₂ h => by injection h), Finset.card_univ, Fintype.card_fin]
      · intro v₁ _ v₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro x h1 h2
        rcases Finset.mem_image.mp h1 with ⟨i₁, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨i₂, _, h⟩; injection h with hv; exact hne hv.symm
    have hchoose : ∀ K : {c : Γ₁.ConnectedComponent // c ∈ OddMustT},
        ∃ x ∈ MustT, ∃ hx, Γ₁.connectedComponentMk ⟨x, hx⟩ = K.1 := by
      rintro ⟨K, hK⟩
      obtain ⟨v, hvT, i, hv, heq⟩ := (Finset.mem_filter.mp hK).2
      exact ⟨.must v i, Finset.mem_biUnion.mpr ⟨v, hvT, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩, hv, heq⟩
    choose fM hfM_mem hfM_v hfM_eq using hchoose
    have hfM_inj : Function.Injective fM := by
      intro K₁ K₂ heq
      apply Subtype.ext
      rw [← hfM_eq K₁, ← hfM_eq K₂]
      congr 1; exact Subtype.ext heq
    calc OddMustT.card = Fintype.card {c : Γ₁.ConnectedComponent // c ∈ OddMustT} := (Fintype.card_coe _).symm
      _ = (Finset.univ.image fM).card := by rw [Finset.card_image_of_injective _ hfM_inj, Finset.card_univ]
      _ ≤ MustT.card := Finset.card_le_card (fun x hx => by rcases Finset.mem_image.mp hx with ⟨K, _, rfl⟩; exact hfM_mem K)
      _ = ∑ v ∈ T, (G.degree v - β) := hMustT_card
  have hOddHalfST_le : OddHalfST.card ≤ (crossEdges G S T).card := by
    have hchoose : ∀ K : {c : Γ₁.ConnectedComponent // c ∈ OddHalfST},
        ∃ p ∈ crossEdges G S T, ∃ h : G.Adj p.1 p.2, ∃ hv, Γ₁.connectedComponentMk ⟨.half p.1 p.2 h, hv⟩ = K.1 := by
      rintro ⟨K, hK⟩
      obtain ⟨u, huS, v, hvT, h, hv, heq⟩ := (Finset.mem_filter.mp hK).2
      exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huS, hvT⟩, h⟩, h, hv, heq⟩
    choose fH hfH_mem hfH_adj hfH_v hfH_eq using hchoose
    have hfH_inj : Function.Injective fH := by
      intro K₁ K₂ heq
      apply Subtype.ext
      rw [← hfH_eq K₁, ← hfH_eq K₂]
      congr 1; apply Subtype.ext
      have h1 : (fH K₁).1 = (fH K₂).1 := congrArg Prod.fst heq
      have h2 : (fH K₁).2 = (fH K₂).2 := congrArg Prod.snd heq
      have : GadgetVert.half (G := G) (α := α) (β := β) (fH K₁).1 (fH K₁).2 (hfH_adj K₁) =
          .half (fH K₂).1 (fH K₂).2 (hfH_adj K₂) := by congr 1
      exact this
    calc OddHalfST.card = Fintype.card {c : Γ₁.ConnectedComponent // c ∈ OddHalfST} := (Fintype.card_coe _).symm
      _ = (Finset.univ.image fH).card := by rw [Finset.card_image_of_injective _ hfH_inj, Finset.card_univ]
      _ ≤ (crossEdges G S T).card := Finset.card_le_card (fun p hp => by
            rcases Finset.mem_image.mp hp with ⟨K, _, rfl⟩; exact hfH_mem K)
  -- Step 7: Project each `K ∈ OddY` to a `D`-degree connected component `proj K ⊆ Y` of `G[Y]`.
  let proj : Γ₁.ConnectedComponent → Finset (Fin N) := fun K =>
    Y.filter (fun w => ∃ x : ((⊤ : Γ.Subgraph).deleteVerts (U : Set W)).verts,
      Γ₁.connectedComponentMk x = K ∧ belongsTo w x.1)
  have hY_verts_in : ∀ w ∈ Y, ∀ x : W, belongsTo w x →
      x ∈ ((⊤ : Γ.Subgraph).deleteVerts (U : Set W)).verts := by
    intro w hwY x hbel
    simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff, Set.mem_univ,
      Finset.mem_coe, true_and]
    cases x with
    | half u v h =>
      have hu : u = w := hbel; subst w
      exact Finset.disjoint_left.mp (hY_half u hwY) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
    | must u i =>
      have hu : u = w := hbel; subst w
      exact Finset.disjoint_left.mp (hY_core u hwY)
        (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
    | flex u j =>
      have hu : u = w := hbel; subst w
      exact Finset.disjoint_left.mp (hY_core u hwY)
        (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩))
    | parity _ => exact False.elim hbel
  have hproj_deg : ∀ K ∈ OddY, ∀ w ∈ proj K, G.degree w = α + β := by
    intro K hKY w hw
    have hK_all : K ∈ OddAll := (Finset.mem_sdiff.mp hKY).1
    have hK_notFlex : K ≠ cFlex := fun h =>
      (Finset.mem_sdiff.mp hKY).2 (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hK_all, h⟩)))
    have hwY : w ∈ Y := (Finset.mem_filter.mp hw).1
    obtain ⟨x, hxK, hxbel⟩ := (Finset.mem_filter.mp hw).2
    by_contra hneD
    have hltD : G.degree w < α + β := lt_of_le_of_ne (hdeg w) hneD
    have hflex_pos : 0 < α - (G.degree w - β) := by omega
    let jf : Fin (α - (G.degree w - β)) := ⟨0, hflex_pos⟩
    let xf : ((⊤ : Γ.Subgraph).deleteVerts (U : Set W)).verts :=
      ⟨.flex w jf, hY_verts_in w hwY (.flex w jf) rfl⟩
    have hxf_flex : Γ₁.connectedComponentMk xf = cFlex := hcFlex xf (by simp [flexAllFinset, xf])
    apply hK_notFlex
    rw [← hxK, ← hxf_flex]
    cases hx1 : x.1 with
    | flex u j =>
      have h1 : Γ₁.connectedComponentMk x = cFlex := hcFlex x (by simp [flexAllFinset, hx1])
      rw [h1, hxf_flex]
    | half u v h =>
      rw [hx1] at hxbel; have hu : u = w := hxbel
      rw [ConnectedComponent.eq]
      exact Adj.reachable ((hΓ₁_adj x xf).mpr (by rw [hx1]; simp [Γ, gadgetGraph, gadgetAdj, xf, hu]))
    | must u i =>
      rw [hx1] at hxbel; have hu : u = w := hxbel
      have hdeg_pos : 0 < G.degree w := by have := i.isLt; have hdegu : G.degree u = G.degree w := congrArg (fun v => G.degree v) hu; omega
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (G.card_neighborFinset_eq_degree w ▸ hdeg_pos)
      have hadj : G.Adj w v := (mem_neighborFinset G w v).mp hv
      let xh : ((⊤ : Γ.Subgraph).deleteVerts (U : Set W)).verts :=
        ⟨.half w v hadj, hY_verts_in w hwY (.half w v hadj) rfl⟩
      rw [ConnectedComponent.eq]
      have h1 : Γ₁.Adj x xh := (hΓ₁_adj x xh).mpr (by rw [hx1]; simp [Γ, gadgetGraph, gadgetAdj, xh, hu])
      have h2 : Γ₁.Adj xh xf := (hΓ₁_adj xh xf).mpr (by simp [Γ, gadgetGraph, gadgetAdj, xh, xf])
      exact h1.reachable.trans h2.reachable
    | parity _ => rw [hx1] at hxbel; exact False.elim hxbel
  have hY_degD_connected : ∀ w ∈ Y, G.degree w = α + β →
      ∀ x₁ x₂ : ((⊤ : Γ.Subgraph).deleteVerts (U : Set W)).verts,
        belongsTo w x₁.1 → belongsTo w x₂.1 →
        Γ₁.connectedComponentMk x₁ = Γ₁.connectedComponentMk x₂ := by
    intro w hwY hdegw x₁ x₂ h1 h2
    have hm_pos : 0 < G.degree w - β := by omega
    let im : Fin (G.degree w - β) := ⟨0, hm_pos⟩
    let xm : ((⊤ : Γ.Subgraph).deleteVerts (U : Set W)).verts :=
      ⟨.must w im, hY_verts_in w hwY (.must w im) rfl⟩
    have hto_m : ∀ x : ((⊤ : Γ.Subgraph).deleteVerts (U : Set W)).verts,
        belongsTo w x.1 → Γ₁.connectedComponentMk x = Γ₁.connectedComponentMk xm := by
      intro x hxbel
      cases hx1 : x.1 with
      | half u v h =>
        rw [hx1] at hxbel; have hu : u = w := hxbel
        rw [ConnectedComponent.eq]
        exact Adj.reachable ((hΓ₁_adj x xm).mpr (by rw [hx1]; simp [Γ, gadgetGraph, gadgetAdj, xm, hu]))
      | must u i =>
        rw [hx1] at hxbel; have hu : u = w := hxbel
        have hdeg_pos : 0 < G.degree w := by omega
        obtain ⟨v, hv⟩ := Finset.card_pos.mp (G.card_neighborFinset_eq_degree w ▸ hdeg_pos)
        have hadj : G.Adj w v := (mem_neighborFinset G w v).mp hv
        let xh : ((⊤ : Γ.Subgraph).deleteVerts (U : Set W)).verts :=
          ⟨.half w v hadj, hY_verts_in w hwY (.half w v hadj) rfl⟩
        rw [ConnectedComponent.eq]
        exact ((hΓ₁_adj x xh).mpr (by rw [hx1]; simp [Γ, gadgetGraph, gadgetAdj, xh, hu])).reachable.trans
          ((hΓ₁_adj xh xm).mpr (by simp [Γ, gadgetGraph, gadgetAdj, xh, xm])).reachable
      | flex u j =>
        rw [hx1] at hxbel; have hu : u = w := hxbel
        have := j.isLt; have hdegu : G.degree u = G.degree w := congrArg (fun v => G.degree v) hu; omega
      | parity _ => rw [hx1] at hxbel; exact False.elim hxbel
    exact (hto_m x₁ h1).trans (hto_m x₂ h2).symm
  have hproj_ne : ∀ K ∈ OddY, (proj K).Nonempty := by
    intro K hKY
    have hK_all : K ∈ OddAll := (Finset.mem_sdiff.mp hKY).1
    have hK_notFlex : K ≠ cFlex := fun h =>
      (Finset.mem_sdiff.mp hKY).2 (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hK_all, h⟩)))
    have hK_notMustT : K ∉ OddMustT := fun h =>
      (Finset.mem_sdiff.mp hKY).2 (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    have hK_notHalfST : K ∉ OddHalfST := fun h =>
      (Finset.mem_sdiff.mp hKY).2 (Finset.mem_union_right _ h)
    obtain ⟨x, rfl⟩ := K.exists_rep
    have hx_notU : x.1 ∉ U := by
      have := x.2; simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff,
        Set.mem_univ, Finset.mem_coe, true_and] at this; exact this
    cases hx1 : x.1 with
    | parity h =>
      exact absurd (hcFlex x (by simp [flexAllFinset, hx1])) hK_notFlex
    | flex v j =>
      exact absurd (hcFlex x (by simp [flexAllFinset, hx1])) hK_notFlex
    | must v i =>
      by_cases hvS : v ∈ S
      · exfalso
        have hmem : x.1 ∈ coreFinset G α β v := by
          rw [hx1]; exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
        exact hx_notU ((Finset.mem_filter.mp hvS).2 hmem)
      · by_cases hvT : v ∈ T
        · exfalso
          apply hK_notMustT
          refine Finset.mem_filter.mpr ⟨hK_all, v, hvT, i, by rw [← hx1]; exact x.2, ?_⟩
          congr 1; exact Subtype.ext hx1.symm
        · have hvY : v ∈ Y := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hvS, hvT]⟩
          exact ⟨v, Finset.mem_filter.mpr ⟨hvY, x, rfl, by rw [hx1]; rfl⟩⟩
    | half u v h =>
      by_cases huY : u ∈ Y
      · exact ⟨u, Finset.mem_filter.mpr ⟨huY, x, rfl, by rw [hx1]; rfl⟩⟩
      · by_cases huT : u ∈ T
        · exfalso
          have hmem : x.1 ∈ halfFinset G α β u := by
            rw [hx1]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
          exact hx_notU ((Finset.mem_filter.mp huT).2 hmem)
        · have huS : u ∈ S := by
            by_contra hnotS
            exact huY (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hnotS, huT]⟩)
          by_cases hvT : v ∈ T
          · exfalso
            apply hK_notHalfST
            refine Finset.mem_filter.mpr ⟨hK_all, u, huS, v, hvT, h, by rw [← hx1]; exact x.2, ?_⟩
            congr 1; exact Subtype.ext hx1.symm
          · by_cases hvY : v ∈ Y
            · let y : ((⊤ : Γ.Subgraph).deleteVerts (U : Set W)).verts :=
                ⟨.half v u h.symm, hY_verts_in v hvY (.half v u h.symm) rfl⟩
              have hxy : Γ₁.Adj x y := (hΓ₁_adj x y).mpr (by rw [hx1]; simp [Γ, gadgetGraph, gadgetAdj, y])
              exact ⟨v, Finset.mem_filter.mpr ⟨hvY, y, ConnectedComponent.eq.mpr hxy.reachable.symm, rfl⟩⟩
            · exfalso
              have hvS : v ∈ S := by
                by_contra hnotS
                exact hvY (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hnotS, hvT]⟩)
              have hvu_notU : GadgetVert.half (G := G) (α := α) (β := β) v u h.symm ∉ U :=
                Finset.disjoint_left.mp (hS_half v hvS) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
              let y : ((⊤ : Γ.Subgraph).deleteVerts (U : Set W)).verts :=
                ⟨.half v u h.symm, by simp [hvu_notU]⟩
              have hne_xy : x ≠ y := by
                intro heq
                have h1 := congrArg Subtype.val heq
                rw [hx1] at h1; injection h1 with huv
                exact G.ne_of_adj h huv
              have hsupp_eq : (Γ₁.connectedComponentMk x).supp = {x, y} := by
                ext z
                simp only [ConnectedComponent.mem_supp_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
                constructor
                · intro hz
                  have hreach : Γ₁.Reachable x z := (ConnectedComponent.eq.mp hz).symm
                  obtain ⟨p⟩ := hreach
                  have hstep : ∀ (a b : ((⊤ : Γ.Subgraph).deleteVerts (U : Set W)).verts),
                      a = x ∨ a = y → Γ₁.Adj a b → b = x ∨ b = y := by
                    intro a b ha hab
                    have hab' := (hΓ₁_adj a b).mp hab
                    have hb_notU : b.1 ∉ U := by
                      have := b.2; simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top,
                        Set.mem_sdiff, Set.mem_univ, Finset.mem_coe, true_and] at this; exact this
                    rcases ha with rfl | rfl
                    · rw [hx1] at hab'
                      cases hb1 : b.1 with
                      | half u' w' h' =>
                        rw [hb1] at hab'; simp only [Γ, gadgetGraph, gadgetAdj] at hab'
                        rcases hab' with ⟨rfl, rfl⟩; right; exact Subtype.ext hb1
                      | must u' i =>
                        rw [hb1] at hab' hb_notU; simp only [Γ, gadgetGraph, gadgetAdj] at hab'; subst hab'
                        exact absurd ((Finset.mem_filter.mp huS).2 (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))) hb_notU
                      | flex u' j =>
                        rw [hb1] at hab' hb_notU; simp only [Γ, gadgetGraph, gadgetAdj] at hab'; subst hab'
                        exact absurd ((Finset.mem_filter.mp huS).2 (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩))) hb_notU
                      | parity _ => rw [hb1] at hab'; simp [Γ, gadgetGraph, gadgetAdj] at hab'
                    · dsimp only [y] at hab'
                      cases hb1 : b.1 with
                      | half u' w' h' =>
                        rw [hb1] at hab'; simp only [Γ, gadgetGraph, gadgetAdj] at hab'
                        rcases hab' with ⟨rfl, rfl⟩; left; exact Subtype.ext (hb1.trans hx1.symm)
                      | must u' i =>
                        rw [hb1] at hab' hb_notU; simp only [Γ, gadgetGraph, gadgetAdj] at hab'; subst hab'
                        exact absurd ((Finset.mem_filter.mp hvS).2 (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))) hb_notU
                      | flex u' j =>
                        rw [hb1] at hab' hb_notU; simp only [Γ, gadgetGraph, gadgetAdj] at hab'; subst hab'
                        exact absurd ((Finset.mem_filter.mp hvS).2 (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩))) hb_notU
                      | parity _ => rw [hb1] at hab'; simp [Γ, gadgetGraph, gadgetAdj] at hab'
                  have hwalk : ∀ {a b : ((⊤ : Γ.Subgraph).deleteVerts (U : Set W)).verts}
                      (q : Γ₁.Walk a b), a = x ∨ a = y → b = x ∨ b = y := by
                    intro a b q
                    induction q with
                    | nil => exact id
                    | cons hab _ ih => intro ha; exact ih (hstep _ _ ha hab)
                  exact hwalk p (Or.inl rfl)
                · rintro (rfl | rfl)
                  · rfl
                  · exact ConnectedComponent.eq.mpr ((hΓ₁_adj x y).mpr (by rw [hx1]; simp [Γ, gadgetGraph, gadgetAdj, y])).reachable.symm
              have hOdd : Odd (Γ₁.connectedComponentMk x).supp.ncard := by
                have hm : Γ₁.connectedComponentMk x ∈ Γ₁.oddComponents := Set.mem_toFinset.mp hK_all
                simpa [SimpleGraph.oddComponents] using hm
              rw [hsupp_eq, Set.ncard_pair hne_xy] at hOdd
              rcases hOdd with ⟨k, hk⟩; omega
  have hproj_comp : ∀ K ∈ OddY, ∀ u ∈ proj K, ∀ w ∈ Y, G.Adj u w → w ∈ proj K := by
    intro K hKY u hu w hwY hadj
    have huY : u ∈ Y := (Finset.mem_filter.mp hu).1
    have hdegu : G.degree u = α + β := hproj_deg K hKY u hu
    obtain ⟨x, hxK, hxbel⟩ := (Finset.mem_filter.mp hu).2
    let xh : ((⊤ : Γ.Subgraph).deleteVerts (U : Set W)).verts :=
      ⟨.half u w hadj, hY_verts_in u huY (.half u w hadj) rfl⟩
    let yh : ((⊤ : Γ.Subgraph).deleteVerts (U : Set W)).verts :=
      ⟨.half w u hadj.symm, hY_verts_in w hwY (.half w u hadj.symm) rfl⟩
    have h1 : Γ₁.connectedComponentMk xh = K := (hY_degD_connected u huY hdegu xh x rfl hxbel).trans hxK
    have h2 : Γ₁.connectedComponentMk yh = Γ₁.connectedComponentMk xh :=
      ConnectedComponent.eq.mpr ((hΓ₁_adj xh yh).mpr (by simp [Γ, gadgetGraph, gadgetAdj, xh, yh])).reachable.symm
    exact Finset.mem_filter.mpr ⟨hwY, yh, h2.trans h1, rfl⟩
  have hproj_disj : ∀ K₁ ∈ OddY, ∀ K₂ ∈ OddY, K₁ ≠ K₂ → Disjoint (proj K₁) (proj K₂) := by
    intro K₁ hK₁ K₂ hK₂ hne
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    have hwY : w ∈ Y := (Finset.mem_filter.mp hw1).1
    have hdegw : G.degree w = α + β := hproj_deg K₁ hK₁ w hw1
    obtain ⟨x₁, hx₁K, hx₁bel⟩ := (Finset.mem_filter.mp hw1).2
    obtain ⟨x₂, hx₂K, hx₂bel⟩ := (Finset.mem_filter.mp hw2).2
    exact hne (hx₁K.symm.trans ((hY_degD_connected w hwY hdegw x₁ x₂ hx₁bel hx₂bel).trans hx₂K))
  let Cs : Finset (Finset (Fin N)) := OddY.image proj
  have hproj_inj : Set.InjOn proj (OddY : Set Γ₁.ConnectedComponent) := by
    intro K₁ hK₁ K₂ hK₂ heq
    by_contra hne
    have hdisj := hproj_disj K₁ hK₁ K₂ hK₂ hne
    obtain ⟨w, hw⟩ := hproj_ne K₁ hK₁
    exact Finset.disjoint_left.mp hdisj hw (heq ▸ hw)
  have hCs_card : Cs.card = OddY.card := Finset.card_image_of_injOn hproj_inj
  -- Step 8: Count odd components and deduce `lovaszA G α β S T < Cs.card`!
  have hOddAll_le : OddAll.card ≤ OddFlex.card + OddMustT.card + OddHalfST.card + OddY.card := by
    have hsub : OddAll ⊆ (OddFlex ∪ OddMustT ∪ OddHalfST) ∪ OddY := by
      intro K hK
      by_cases h : K ∈ OddFlex ∪ OddMustT ∪ OddHalfST
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hK, h⟩)
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (OddFlex ∪ OddMustT ∪ OddHalfST) OddY
    have h3 := Finset.card_union_le (OddFlex ∪ OddMustT) OddHalfST
    have h4 := Finset.card_union_le OddFlex OddMustT
    omega
  have hmin_sum : ∑ v ∈ T, (min (G.degree v) β : ℤ) + ∑ v ∈ T, ((G.degree v - β : ℕ) : ℤ) =
      ∑ v ∈ T, (G.degree v : ℤ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun v _ => by omega)
  have hdef_ub : ∀ A : Finset (GadgetVert G α β),
      ((oddCompCount (gadgetGraph G α β) A : ℤ) - (A.card : ℤ)) + lovaszA G α β S T ≤
        (Cs.card : ℤ) + 1 := by
    intro A
    have hA_le : (oddCompCount (gadgetGraph G α β) A : ℤ) - (A.card : ℤ) ≤
        (OddAll.card : ℤ) - ((α * S.card + ∑ v ∈ T, G.degree v : ℕ) : ℤ) := by
      rw [← hU_card, ← hOddAll_card]; exact hU_ge A
    have hA_le' : (oddCompCount (gadgetGraph G α β) A : ℤ) - (A.card : ℤ) ≤
        (OddAll.card : ℤ) - ((α : ℤ) * (S.card : ℤ) + ∑ v ∈ T, (G.degree v : ℤ)) := by
      simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_sum] using hA_le
    have h2 : (OddAll.card : ℤ) ≤ 1 + ((∑ v ∈ T, (G.degree v - β) : ℕ) : ℤ) +
        ((crossEdges G S T).card : ℤ) + (Cs.card : ℤ) := by
      have : OddAll.card ≤ 1 + ∑ v ∈ T, (G.degree v - β) + (crossEdges G S T).card + Cs.card := by omega
      exact_mod_cast this
    have h2' : (OddAll.card : ℤ) ≤ 1 + ∑ v ∈ T, ((G.degree v - β : ℕ) : ℤ) +
        ((crossEdges G S T).card : ℤ) + (Cs.card : ℤ) := by
      simpa [Nat.cast_sum] using h2
    unfold lovaszA; linarith
  have hviol : lovaszA G α β S T < (Cs.card : ℤ) := by
    unfold lovaszA
    have h1 : ((α * S.card + ∑ v ∈ T, G.degree v : ℕ) : ℤ) + 2 ≤ (OddAll.card : ℤ) := by
      rw [← hU_card, ← hOddAll_card]; exact hdef_ge2
    have h2 : (OddAll.card : ℤ) ≤ 1 + ((∑ v ∈ T, (G.degree v - β) : ℕ) : ℤ) +
        ((crossEdges G S T).card : ℤ) + (Cs.card : ℤ) := by
      have : OddAll.card ≤ 1 + ∑ v ∈ T, (G.degree v - β) + (crossEdges G S T).card + Cs.card := by omega
      exact_mod_cast this
    have h1' : (α : ℤ) * (S.card : ℤ) + ∑ v ∈ T, (G.degree v : ℤ) + 2 ≤ (OddAll.card : ℤ) := by
      simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_sum] using h1
    have h2' : (OddAll.card : ℤ) ≤ 1 + ∑ v ∈ T, ((G.degree v - β : ℕ) : ℤ) +
        ((crossEdges G S T).card : ℤ) + (Cs.card : ℤ) := by
      simpa [Nat.cast_sum] using h2
    linarith
  have hproj_parity : ∀ K ∈ OddY, Odd (β * (proj K).card + (crossEdges G (proj K) S).card) := by
    intro K hKY
    have hK_all : K ∈ OddAll := (Finset.mem_sdiff.mp hKY).1
    have hK_notFlex : K ≠ cFlex := fun h =>
      (Finset.mem_sdiff.mp hKY).2 (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hK_all, h⟩)))
    have hK_notMustT : K ∉ OddMustT := fun h =>
      (Finset.mem_sdiff.mp hKY).2 (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    have hK_notHalfST : K ∉ OddHalfST := fun h =>
      (Finset.mem_sdiff.mp hKY).2 (Finset.mem_union_right _ h)
    have hK_odd : Odd K.supp.ncard := by
      have hm : K ∈ Γ₁.oddComponents := Set.mem_toFinset.mp hK_all
      simpa [SimpleGraph.oddComponents] using hm
    let KW : Finset W := K.supp.toFinset.image Subtype.val
    have hKW_odd : Odd KW.card := by
      rw [Finset.card_image_of_injective _ Subtype.val_injective, ← Set.ncard_eq_toFinset_card']
      exact hK_odd
    let C := proj K
    let M_set : Finset W := C.biUnion (fun w => Finset.univ.image (GadgetVert.must (G := G) (α := α) (β := β) w))
    let H_Y : Finset W := C.biUnion (halfFinset G α β)
    let H_S : Finset W := (crossEdges G S C).attach.image
      (fun p => GadgetVert.half (G := G) (α := α) (β := β) p.1.1 p.1.2 (by have hp := p.2; simp only [crossEdges, Finset.mem_filter] at hp; exact hp.2))
    have hKW_eq : KW = (M_set ∪ H_Y) ∪ H_S := by
      ext x
      simp only [KW, Finset.mem_image, Set.mem_toFinset, ConnectedComponent.mem_supp_iff,
        Finset.mem_union, M_set, H_Y, H_S, Finset.mem_biUnion, Finset.mem_attach, true_and]
      constructor
      · rintro ⟨x', hx'K, rfl⟩
        have hx'_notU : x'.1 ∉ U := by
          have := x'.2; simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff, Set.mem_univ,
            Finset.mem_coe, true_and] at this; exact this
        cases hx1 : x'.1 with
        | parity h =>
          exact absurd (hx'K.symm.trans (hcFlex x' (by simp [flexAllFinset, hx1]))) hK_notFlex
        | flex v j =>
          exact absurd (hx'K.symm.trans (hcFlex x' (by simp [flexAllFinset, hx1]))) hK_notFlex
        | must v i =>
          have hvnotS : v ∉ S := fun hvS => hx'_notU ((Finset.mem_filter.mp hvS).2
            (by rw [hx1]; exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)))
          have hvnotT : v ∉ T := fun hvT => hK_notMustT (Finset.mem_filter.mpr
            ⟨hK_all, v, hvT, i, by rw [← hx1]; exact x'.2, by rw [← hx'K]; congr 1; exact Subtype.ext hx1.symm⟩)
          have hvY : v ∈ Y := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hvnotS, hvnotT]⟩
          have hvC : v ∈ C := Finset.mem_filter.mpr ⟨hvY, x', hx'K, by rw [hx1]; rfl⟩
          exact Or.inl (Or.inl ⟨v, hvC, i, Finset.mem_univ _, rfl⟩)
        | half u v h =>
          have hunotT : u ∉ T := fun huT => hx'_notU ((Finset.mem_filter.mp huT).2
            (by rw [hx1]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩))
          by_cases huY : u ∈ Y
          · have huC : u ∈ C := Finset.mem_filter.mpr ⟨huY, x', hx'K, by rw [hx1]; rfl⟩
            exact Or.inl (Or.inr ⟨u, huC, by simp [halfFinset]⟩)
          · have huS : u ∈ S := by
              by_contra hnotS; exact huY (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hnotS, hunotT]⟩)
            have hvnotT : v ∉ T := fun hvT => hK_notHalfST (Finset.mem_filter.mpr
              ⟨hK_all, u, huS, v, hvT, h, by rw [← hx1]; exact x'.2, by rw [← hx'K]; congr 1; exact Subtype.ext hx1.symm⟩)
            have hvY : v ∈ Y := by
              by_contra hvnotY
              have hvS : v ∈ S := by
                by_contra hnotS; exact hvnotY (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hnotS, hvnotT]⟩)
              obtain ⟨w, hwC⟩ := hproj_ne K hKY
              have hwY : w ∈ Y := (Finset.mem_filter.mp hwC).1
              obtain ⟨z, hzK, hzbel⟩ := (Finset.mem_filter.mp hwC).2
              have hreach : Γ₁.Reachable x' z := ConnectedComponent.eq.mp (hx'K.trans hzK.symm)
              obtain ⟨p⟩ := hreach
              have hvu_notU : GadgetVert.half (G := G) (α := α) (β := β) v u h.symm ∉ U :=
                Finset.disjoint_left.mp (hS_half v hvS) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
              let y' : ((⊤ : Γ.Subgraph).deleteVerts (U : Set W)).verts := ⟨.half v u h.symm, by simp [hvu_notU]⟩
              have hstep : ∀ (a b : ((⊤ : Γ.Subgraph).deleteVerts (U : Set W)).verts),
                  a = x' ∨ a = y' → Γ₁.Adj a b → b = x' ∨ b = y' := by
                intro a b ha hab
                have hab' := (hΓ₁_adj a b).mp hab
                have hb_notU : b.1 ∉ U := by
                  have := b.2; simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top,
                    Set.mem_sdiff, Set.mem_univ, Finset.mem_coe, true_and] at this; exact this
                rcases ha with rfl | rfl
                · rw [hx1] at hab'
                  cases hb1 : b.1 with
                  | half u' w' h' =>
                    rw [hb1] at hab'; simp only [Γ, gadgetGraph, gadgetAdj] at hab'
                    rcases hab' with ⟨rfl, rfl⟩; right; exact Subtype.ext hb1
                  | must u' i =>
                    rw [hb1] at hab' hb_notU; simp only [Γ, gadgetGraph, gadgetAdj] at hab'; subst hab'
                    exact absurd ((Finset.mem_filter.mp huS).2 (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))) hb_notU
                  | flex u' j =>
                    rw [hb1] at hab' hb_notU; simp only [Γ, gadgetGraph, gadgetAdj] at hab'; subst hab'
                    exact absurd ((Finset.mem_filter.mp huS).2 (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩))) hb_notU
                  | parity _ => rw [hb1] at hab'; simp [Γ, gadgetGraph, gadgetAdj] at hab'
                · dsimp only [y'] at hab'
                  cases hb1 : b.1 with
                  | half u' w' h' =>
                    rw [hb1] at hab'; simp only [Γ, gadgetGraph, gadgetAdj] at hab'
                    rcases hab' with ⟨rfl, rfl⟩; left; exact Subtype.ext (hb1.trans hx1.symm)
                  | must u' i =>
                    rw [hb1] at hab' hb_notU; simp only [Γ, gadgetGraph, gadgetAdj] at hab'; subst hab'
                    exact absurd ((Finset.mem_filter.mp hvS).2 (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))) hb_notU
                  | flex u' j =>
                    rw [hb1] at hab' hb_notU; simp only [Γ, gadgetGraph, gadgetAdj] at hab'; subst hab'
                    exact absurd ((Finset.mem_filter.mp hvS).2 (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩))) hb_notU
                  | parity _ => rw [hb1] at hab'; simp [Γ, gadgetGraph, gadgetAdj] at hab'
              have hwalk : ∀ {a b : ((⊤ : Γ.Subgraph).deleteVerts (U : Set W)).verts}
                  (q : Γ₁.Walk a b), a = x' ∨ a = y' → b = x' ∨ b = y' := by
                intro a b q; induction q with | nil => exact id | cons hab _ ih => intro ha; exact ih (hstep _ _ ha hab)
              rcases hwalk p (Or.inl rfl) with hz_eq | hz_eq
              · rw [hz_eq, hx1] at hzbel; exact (Finset.mem_sdiff.mp hwY).2 (Finset.mem_union_left _ (hzbel ▸ huS))
              · rw [hz_eq] at hzbel; exact (Finset.mem_sdiff.mp hwY).2 (Finset.mem_union_left _ (hzbel ▸ hvS))
            let y' : ((⊤ : Γ.Subgraph).deleteVerts (U : Set W)).verts :=
              ⟨.half v u h.symm, hY_verts_in v hvY (.half v u h.symm) rfl⟩
            have hxy : Γ₁.Adj x' y' := (hΓ₁_adj x' y').mpr (by rw [hx1]; simp [Γ, gadgetGraph, gadgetAdj, y'])
            have hvC : v ∈ C := Finset.mem_filter.mpr ⟨hvY, y', (ConnectedComponent.eq.mpr hxy.reachable.symm).trans hx'K, rfl⟩
            exact Or.inr ⟨⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huS, hvC⟩, h⟩⟩, rfl⟩
      · rintro ((⟨w, hwC, i, _, rfl⟩ | ⟨w, hwC, hwH⟩) | ⟨⟨⟨u, w⟩, huw⟩, rfl⟩)
        · have hwY : w ∈ Y := (Finset.mem_filter.mp hwC).1
          obtain ⟨z, hzK, hzbel⟩ := (Finset.mem_filter.mp hwC).2
          have hx_in := hY_verts_in w hwY (.must w i) rfl
          exact ⟨⟨.must w i, hx_in⟩, (hY_degD_connected w hwY (hproj_deg K hKY w hwC) ⟨.must w i, hx_in⟩ z rfl hzbel).trans hzK, rfl⟩
        · have hwY : w ∈ Y := (Finset.mem_filter.mp hwC).1
          obtain ⟨z, hzK, hzbel⟩ := (Finset.mem_filter.mp hwC).2
          cases hx1 : x with
          | half u v h =>
            rw [hx1] at hwH; have hu : u = w := (Finset.mem_filter.mp hwH).2; subst hu
            have hx_in := hY_verts_in u hwY (.half u v h) rfl
            exact ⟨⟨.half u v h, hx_in⟩, (hY_degD_connected u hwY (hproj_deg K hKY u hwC) ⟨.half u v h, hx_in⟩ z rfl hzbel).trans hzK, rfl⟩
          | must _ _ => simp [halfFinset, hx1] at hwH
          | flex _ _ => simp [halfFinset, hx1] at hwH
          | parity _ => simp [halfFinset, hx1] at hwH
        · have huS : u ∈ S := (Finset.mem_product.mp (Finset.mem_filter.mp huw).1).1
          have hwC : w ∈ C := (Finset.mem_product.mp (Finset.mem_filter.mp huw).1).2
          have hadj : G.Adj u w := (Finset.mem_filter.mp huw).2
          have hwY : w ∈ Y := (Finset.mem_filter.mp hwC).1
          obtain ⟨z, hzK, hzbel⟩ := (Finset.mem_filter.mp hwC).2
          have hx_notU : GadgetVert.half (G := G) (α := α) (β := β) u w hadj ∉ U :=
            Finset.disjoint_left.mp (hS_half u huS) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
          let xh : ((⊤ : Γ.Subgraph).deleteVerts (U : Set W)).verts := ⟨.half u w hadj, by simp [hx_notU]⟩
          let yh : ((⊤ : Γ.Subgraph).deleteVerts (U : Set W)).verts :=
            ⟨.half w u hadj.symm, hY_verts_in w hwY (.half w u hadj.symm) rfl⟩
          have hxy : Γ₁.Adj xh yh := (hΓ₁_adj xh yh).mpr (by simp [Γ, gadgetGraph, gadgetAdj, xh, yh])
          have hyK : Γ₁.connectedComponentMk yh = K :=
            (hY_degD_connected w hwY (hproj_deg K hKY w hwC) yh z rfl hzbel).trans hzK
          exact ⟨xh, (ConnectedComponent.eq.mpr hxy.reachable).trans hyK, rfl⟩
    have hdisj_MH : Disjoint M_set H_Y := by
      rw [Finset.disjoint_left]; intro x h1 h2
      rcases Finset.mem_biUnion.mp h1 with ⟨w₁, _, hm⟩
      rcases Finset.mem_image.mp hm with ⟨i, _, rfl⟩
      rcases Finset.mem_biUnion.mp h2 with ⟨w₂, _, hh⟩
      simp [halfFinset] at hh
    have hdisj_MHS : Disjoint (M_set ∪ H_Y) H_S := by
      rw [Finset.disjoint_left]; intro x h1 h2
      rcases Finset.mem_image.mp h2 with ⟨⟨⟨u, w⟩, huw⟩, _, rfl⟩
      have huS : u ∈ S := (Finset.mem_product.mp (Finset.mem_filter.mp huw).1).1
      rcases Finset.mem_union.mp h1 with hM | hH
      · rcases Finset.mem_biUnion.mp hM with ⟨w₁, _, hm⟩
        rcases Finset.mem_image.mp hm with ⟨i, _, heq⟩; cases heq
      · rcases Finset.mem_biUnion.mp hH with ⟨w₂, hw₂C, hh⟩
        have hu_eq : u = w₂ := (Finset.mem_filter.mp hh).2
        have hw₂Y : w₂ ∈ Y := (Finset.mem_filter.mp hw₂C).1
        exact (Finset.mem_sdiff.mp hw₂Y).2 (Finset.mem_union_left _ (hu_eq ▸ huS))
    have hM_card : M_set.card = α * C.card := by
      rw [Finset.card_biUnion]
      · calc ∑ w ∈ C, (Finset.univ.image (GadgetVert.must (G := G) (α := α) (β := β) w)).card
            = ∑ w ∈ C, (G.degree w - β) := Finset.sum_congr rfl (fun w _ => by
                rw [Finset.card_image_of_injective _ (fun i₁ i₂ h => by injection h), Finset.card_univ, Fintype.card_fin])
          _ = ∑ _w ∈ C, α := Finset.sum_congr rfl (fun w hw => by have := hproj_deg K hKY w hw; omega)
          _ = α * C.card := by simp [mul_comm]
      · intro w₁ _ w₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro x h1 h2
        rcases Finset.mem_image.mp h1 with ⟨i₁, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨i₂, _, h⟩; injection h with hw; exact hne hw.symm
    have hHY_card : H_Y.card = (α + β) * C.card := by
      rw [Finset.card_biUnion]
      · calc ∑ w ∈ C, (halfFinset G α β w).card = ∑ w ∈ C, G.degree w := Finset.sum_congr rfl (fun w _ => card_halfFinset G α β w)
          _ = ∑ _w ∈ C, (α + β) := Finset.sum_congr rfl (fun w hw => hproj_deg K hKY w hw)
          _ = (α + β) * C.card := by simp [mul_comm]
      · intro w₁ _ w₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro x h1 h2
        cases x with
        | half u v h => exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        | must _ _ => simp [halfFinset] at h1
        | flex _ _ => simp [halfFinset] at h1
        | parity _ => simp [halfFinset] at h1
    have hHS_card : H_S.card = (crossEdges G C S).card := by
      rw [Finset.card_image_of_injective, Finset.card_attach, crossEdges_symm]
      rintro ⟨⟨u₁, w₁⟩, h1⟩ ⟨⟨u₂, w₂⟩, h2⟩ heq
      injection heq with hu hw; exact Subtype.ext (Prod.ext hu hw)
    rw [hKW_eq, Finset.card_union_of_disjoint hdisj_MHS, Finset.card_union_of_disjoint hdisj_MH,
      hM_card, hHY_card, hHS_card] at hKW_odd
    rcases hKW_odd with ⟨r, hr⟩
    dsimp only [C] at hr
    rw [Nat.add_mul] at hr
    exact ⟨r - α * (proj K).card, by omega⟩
  refine ⟨S, T, Cs, hST, ?_, ?_, ?_, ?_, ?_, hviol, ?_, hdef_ub⟩
  · intro C hC
    rcases Finset.mem_image.mp hC with ⟨K, _, rfl⟩
    exact Finset.filter_subset _ Y
  · intro C hC
    rcases Finset.mem_image.mp hC with ⟨K, hK, rfl⟩
    exact hproj_ne K hK
  · intro C₁ hC₁ C₂ hC₂ hne
    rcases Finset.mem_image.mp hC₁ with ⟨K₁, hK₁, rfl⟩
    rcases Finset.mem_image.mp hC₂ with ⟨K₂, hK₂, rfl⟩
    exact hproj_disj K₁ hK₁ K₂ hK₂ (fun h => hne (by rw [h]))
  · intro C hC u hu w hwY hadj
    rcases Finset.mem_image.mp hC with ⟨K, hK, rfl⟩
    exact hproj_comp K hK u hu w hwY hadj
  · intro C hC v hv
    rcases Finset.mem_image.mp hC with ⟨K, hK, rfl⟩
    exact hproj_deg K hK v hv
  · intro C hC
    rcases Finset.mem_image.mp hC with ⟨K, hK, rfl⟩
    exact hproj_parity K hK

/-- **Unconditional Lovász `(α, β)`-Factor Criterion with Component Parity** via `SimpleGraph.tutte`. -/
theorem lovasz_ab_factor_criterion_parity
    (N : ℕ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (α β : ℕ) (hα : 1 ≤ α) (hβ : 1 ≤ β)
    (hdeg : ∀ v : Fin N, G.degree v ≤ α + β)
    (hno : ¬ HasABColoring G α β) :
    ∃ (S T : Finset (Fin N)) (Cs : Finset (Finset (Fin N))),
      Disjoint S T ∧
      (∀ C ∈ Cs, C ⊆ Finset.univ \ (S ∪ T)) ∧
      (∀ C ∈ Cs, C.Nonempty) ∧
      (Cs : Set (Finset (Fin N))).PairwiseDisjoint id ∧
      (∀ C ∈ Cs, ∀ u ∈ C, ∀ w ∈ Finset.univ \ (S ∪ T), G.Adj u w → w ∈ C) ∧
      (∀ C ∈ Cs, ∀ v ∈ C, G.degree v = α + β) ∧
      lovaszA G α β S T < (Cs.card : ℤ) ∧
      (∀ C ∈ Cs, Odd (β * C.card + (crossEdges G C S).card)) := by
  obtain ⟨S, T, Cs, h1, h2, h3, h4, h5, h6, h7, h8, _⟩ :=
    lovasz_ab_factor_criterion_deficiency N G α β hα hβ hdeg hno
  exact ⟨S, T, Cs, h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- **Unconditional Proof of `LovaszABFactorCriterion`** via Mathlib's `SimpleGraph.tutte`. -/
theorem lovasz_ab_factor_criterion : LovaszABFactorCriterion := by
  intro N G _ α β hα hβ hdeg hno
  obtain ⟨S, T, Cs, h1, h2, h3, h4, h5, h6, h7, _⟩ :=
    lovasz_ab_factor_criterion_parity N G α β hα hβ hdeg hno
  exact ⟨S, T, Cs, h1, h2, h3, h4, h5, h6, h7⟩

/-! ### Unconditional Corollaries for Erdős Problem #561 (Zero Hypotheses, Zero `sorry`s) -/

/-- **Unconditional General `s, t ≥ 1` Theorem (No Parity Restrictions)**:
For ALL $s, t \ge 1$ and arbitrary parities, if at every level $d \in \{0, \dots, s+t-2\}$
either $\ell_{d+2}$ is achieved by an odd-odd pair OR
$(\ell_{d+2} - 1) \cdot \ell_{d+2} \ge 2 L_d(n, m)$, then
$$\hat{R}(F(s, n), F(t, m)) = \sum_{k=2}^{s+t} \ell_k(n, m).$$ -/
theorem erdos_561_unconditional (s t : ℕ) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (n : Fin s → ℕ) (m : Fin t → ℕ)
    (hn : Antitone n) (hm : Antitone m) (hn1 : ∀ i, 1 ≤ n i) (hm1 : ∀ j, 1 ≤ m j)
    (hcond : ∀ d : ℕ, d ≤ s + t - 2 →
      (∃ (i : Fin s) (j : Fin t), (i.val + 1) + (j.val + 1) = d + 2 ∧
        ell s t n m (d + 2) = n i + m j - 1 ∧ Odd (n i) ∧ Odd (m j)) ∨
      2 * targetL s t n m d ≤ (ell s t n m (d + 2) - 1) * ell s t n m (d + 2)) :
    sizeRamsey (starForest s n) (starForest t m) = targetL s t n m 0 :=
  erdos_561_of_lovasz_factor lovasz_ab_factor_criterion s t hs ht n m hn hm hn1 hm1 hcond

/-- **Unconditional Large-Star Regime Theorem (ALL `s, t ≥ 1`, ALL Parities)**:
Erdős Problem #561 holds unconditionally for **every** pair of star forests
$F(s, n), F(t, m)$ (arbitrary $s, t \ge 1$, no parity restrictions) whenever
$n_s + m_t \ge 2(s + t)$. -/
theorem erdos_561_large_stars (s t : ℕ) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (n : Fin s → ℕ) (m : Fin t → ℕ)
    (hn : Antitone n) (hm : Antitone m) (hn1 : ∀ i, 1 ≤ n i) (hm1 : ∀ j, 1 ≤ m j)
    (hlarge : 2 * (s + t) ≤ n ⟨s - 1, by omega⟩ + m ⟨t - 1, by omega⟩) :
    sizeRamsey (starForest s n) (starForest t m) = targetL s t n m 0 :=
  erdos_561_large_stars_of_lovasz lovasz_ab_factor_criterion s t hs ht n m hn hm hn1 hm1 hlarge

end Erdos561
