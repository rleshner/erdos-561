module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenSampleCover

public section

open SimpleGraph Finset
open scoped Classical

namespace Erdos561


/-- A cover lowering the degree at every component vertex augments a pure
hitting set in the residual graph to one in the original graph. -/
theorem fitBdry_component_pure_tau {c : CaseIICtx} {h t : ℕ} (Q : Finset (Fin c.N))
    (hit : ∀ K∈c.Ks, ∀ x ∈ K, x∉Q → t≤degIn c.G Q x) (enough : c.D≤h+t) :
    tauAB c.G h 0 ≤ Q.card+c.X.card+tauAB c.H h 0 := by
  classical
  obtain ⟨Z,col,card⟩ := exists_min_tauAB c.H h 0
  have deg := (hasABColoring_zero_iff _ h).mp col
  let U := Q ∪ c.X ∪ Z
  let G' := deleteVertsEdges c.G U
  have small (x : Fin c.N) : G'.degree x ≤ h := by
    rw [←G'.card_neighborFinset_eq_degree]
    by_cases isolated : x∈U
    · have empty : G'.neighborFinset x = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro y hy
        rw [mem_neighborFinset] at hy
        exact hy.2.1 isolated
      simp [empty]
    by_cases inside : ∃ K∈c.Ks, x∈K
    · obtain ⟨K,mem,inside⟩ := inside
      have disj : Disjoint (G'.neighborFinset x) (Q.filter (c.G.Adj x)) := by
        apply Finset.disjoint_left.mpr
        intro y removed kept
        rw [mem_neighborFinset] at removed
        change c.G.Adj x y ∧ x ∉ U ∧ y ∉ U at removed
        exact removed.2.2 (mem_union_left _ (mem_union_left _ (mem_filter.mp kept).1))
      have sub : G'.neighborFinset x ∪ Q.filter (c.G.Adj x) ⊆ c.G.neighborFinset x := by
        intro y hy
        rw [mem_neighborFinset]
        rcases mem_union.mp hy with keep | removed
        · rw [mem_neighborFinset] at keep
          exact keep.1
        · exact (mem_filter.mp removed).2
      have sum := card_le_card sub
      rw [card_union_of_disjoint disj,SimpleGraph.card_neighborFinset_eq_degree] at sum
      have get := hit K mem x inside (fun q => isolated (mem_union_left _ (mem_union_left _ q)))
      change t ≤ (Q.filter (c.G.Adj x)).card at get
      have dx := c.hdegG x
      rw [G'.card_neighborFinset_eq_degree]
      exact (show G'.degree x ≤ h by
        rw [c.G.card_neighborFinset_eq_degree] at sum
        omega)
    · have sub : G'.neighborFinset x ⊆ (deleteVertsEdges c.H Z).neighborFinset x := by
        intro y hy
        rw [mem_neighborFinset] at hy ⊢
        change c.G.Adj x y ∧ x ∉ U ∧ y ∉ U at hy
        obtain ⟨edge,hx,hy⟩ := hy
        simp only [U,mem_union,not_or] at hx hy
        refine ⟨⟨?_,hx.1.2,hy.1.2⟩,hx.2,hy.2⟩
        exact (delIntEdgesList_adj_iff ..).mpr ⟨edge,fun K mem xy => inside ⟨K,mem,xy.1⟩⟩
      exact
        (card_le_card sub).trans (show ((deleteVertsEdges c.H Z).neighborFinset x).card ≤ h by
          rw [card_neighborFinset_eq_degree]; exact deg x)
  have cover := tauAB_le_of_coloring ((hasABColoring_zero_iff G' h).mpr small)
  exact cover.trans ((card_union_le ..).trans (Nat.add_le_add (card_union_le ..) card.le))

theorem fitBdry_single_pure_tau {c : CaseIICtx} {j h t : ℕ} (w : TrappedWitness c j)
    (single : c.Ks.length=1) (Q : Finset (Fin c.N))
    (hit : ∀ x ∈ w.K_star, x∉Q → t≤degIn c.G Q x) (enough : c.D≤h+t) :
    tauAB c.G h 0 ≤ Q.card+c.X.card+tauAB c.H h 0 := by
  obtain ⟨K,only⟩ := List.length_eq_one_iff.mp single
  have eq : w.K_star=K := by simpa only [only,List.mem_singleton] using w.hK
  apply fitBdry_component_pure_tau Q _ enough
  intro L mem
  have : L=w.K_star := (List.mem_singleton.mp (only ▸ mem)).trans eq.symm
  exact this ▸ hit

/-- At the four highest layers, reducing the degree in every extracted component
costs at most one third of its vertices. -/
theorem fitBdry_high_pure_saving {c : CaseIICtx} {j h : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (large : 37≤c.D) (enough : c.D≤h+4) :
    4*tauAB c.G h 0+w.w_star ≤ 4*(c.Δ+tauAB c.H h 0) := by
  classical
  let I := c.Ks.toFinset
  have cover (K : Finset (Fin c.N)) (hk : K∈I) :
      ∃ Q ⊆ K, 3*Q.card≤K.card ∧ ∀ z∈K, z∉Q → 4≤degIn c.G Q z := by
    have bound := top.hbdry3 K (List.mem_toFinset.mp hk)
    apply fitBdry_four_neighbor_set_sample (D:=25) c.G K le_rfl
    intro z hz
    have defect : c.D-degIn c.G K z ≤ bdryDef c.G c.D K :=
      single_le_sum (f := fun x => c.D-degIn c.G K x) (fun _ _ => Nat.zero_le _) hz
    omega
  let part (K : Finset (Fin c.N)) := if hk : K∈I then (cover K hk).choose else ∅
  let Q := I.biUnion part
  have bound (K : Finset (Fin c.N)) (hk : K∈I) : 4*(part K).card ≤ 3*(K.card/2) := by
    have size := (c.hK_bounds (List.mem_toFinset.mp hk)).2.2.1
    have card := (cover K hk).choose_spec.2.1
    simp only [part,dif_pos hk]
    omega
  have kept (K : Finset (Fin c.N)) (mem : K∈c.Ks) (z) (hz : z∈K) (nz : z∉Q) : 4≤degIn c.G Q z := by
    have hk : K∈I := List.mem_toFinset.mpr mem
    have sub : part K ⊆ Q := fun x hx => mem_biUnion.mpr ⟨K,hk,hx⟩
    have within : z ∉ part K := fun yes => nz (sub yes)
    simp only [part,dif_pos hk] at within
    have got := (cover K hk).choose_spec.2.2 z hz within
    apply got.trans (card_le_card (filter_subset_filter _ ?_))
    simpa only [part,dif_pos hk] using sub
  have tau := fitBdry_component_pure_tau Q kept enough
  have size := sum_le_sum bound
  rw [←Finset.mul_sum,←Finset.mul_sum] at size
  have sz := card_biUnion_le (s:=I) (t:=part)
  have included : w.w_star ≤ ∑ K ∈ I, K.card/2 :=
    single_le_sum (f:=fun K : Finset (Fin c.N) => K.card/2) (fun _ _ => Nat.zero_le _) (List.mem_toFinset.mpr w.hK)
  have mass : (∑ K ∈ I, K.card/2)+c.X.card=c.Δ := by
    rw [List.sum_toFinset _ c.hnd]
    rfl
  change Q.card ≤ _ at sz
  omega

end Erdos561
