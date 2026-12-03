module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenSampleCover
public import Mathlib.Combinatorics.Enumerative.DoubleCounting

public section

open SimpleGraph Finset
open scoped Classical

namespace Erdos561

private lemma degIn_insert_at {N : ℕ} (G : SimpleGraph (Fin N)) (U : Finset (Fin N))
    {x : Fin N} (out : x ∉ U) (z : Fin N) :
    degIn G (insert x U) z = degIn G U z + if G.Adj z x then 1 else 0 := by
  classical
  by_cases adj : G.Adj z x
  · simp only [degIn,Finset.filter_insert,adj,if_true,
      Finset.card_insert_of_notMem (fun hx => out (Finset.mem_filter.mp hx).1)]
  · simp only [degIn,Finset.filter_insert,adj,if_false,Nat.add_zero]

/-- In a component of sufficiently large minimum degree one can remove at most a third of the
vertices and take at least four neighbors from every vertex that remains. -/
theorem fitBdry_four_neighbor_set_min {N D : ℕ} (G : SimpleGraph (Fin N)) (K : Finset (Fin N))
    (large : 147 ≤ D) (full : ∀ z ∈ K, D ≤ degIn G K z) :
    ∃ Q ⊆ K, 3*Q.card ≤ K.card ∧ ∀ z ∈ K, z ∉ Q → 4 ≤ degIn G Q z := by
  classical
  let deficit (U : Finset (Fin N)) (z : Fin N) := 4 - degIn G U z
  let potential (U : Finset (Fin N)) := 24*U.card + ∑ z ∈ K, deficit U z
  obtain ⟨U,uK,best⟩ := exists_min_image K.powerset potential (powerset_nonempty _)
  have sub := mem_powerset.mp uK
  have lo := best ∅ (mem_powerset.mpr (empty_subset _))
  have cap : 24*U.card ≤ 4*K.card := by
    apply le_trans (Nat.le_add_right ..) lo |>.trans
    simp [potential,deficit,degIn,Nat.mul_comm]
  let B := K.filter (fun z => degIn G U z < 4)
  have degree (x) (hx : x ∈ K \ U) : ((B.filter (fun z => G.Adj z x)).card) ≤ 24 := by
    obtain ⟨xK,out⟩ := mem_sdiff.mp hx
    have better := best (insert x U) (mem_powerset.mpr (insert_subset xK sub))
    have inside (z) (zK : z ∈ K) : deficit (insert x U) z +
        (if z ∈ B.filter (fun y => G.Adj y x) then 1 else 0) ≤ deficit U z := by
      by_cases adjacent : G.Adj z x <;> by_cases low : degIn G U z < 4 <;>
        simp [deficit,degIn_insert_at G U out,B,zK,adjacent,low] <;> omega
    have total := sum_le_sum inside
    have setSub : B.filter (fun y => G.Adj y x) ⊆ K :=
      (filter_subset ..).trans (filter_subset ..)
    have same : K.filter (fun z => z ∈ B.filter (fun y => G.Adj y x)) = B.filter (fun y => G.Adj y x) :=
      filter_mem_eq_inter.trans (inter_eq_right.mpr setSub)
    simp only [sum_add_distrib,sum_boole,same,Nat.cast_id] at total
    simp only [potential,card_insert_of_notMem out,Nat.mul_add,Nat.mul_one] at better
    omega
  have lower (z) (hz : z ∈ B) : 144 ≤ ((K \ U).filter (fun x => G.Adj z x)).card := by
    obtain ⟨zK,low⟩ := mem_filter.mp hz
    have part := sum_sdiff (s₁ := U) (s₂ := K) (f := fun y => if G.Adj z y then (1:ℕ) else 0) sub
    simp only [sum_boole,Nat.cast_id] at part
    have all := full z zK
    change D ≤ (K.filter (fun y => G.Adj z y)).card at all
    change (U.filter (fun y => G.Adj z y)).card < 4 at low
    omega
  have counted := card_nsmul_le_card_nsmul (r := fun (z x : Fin N) => G.Adj z x)
    (s := B) (t := K \ U) (m := 144) (n := (24:ℕ)) lower degree
  simp only [nsmul_eq_mul,Nat.cast_id] at counted
  have bcard : 6*B.card ≤ K.card := by
    have le := card_le_card (sdiff_subset (s := K) (t := U))
    omega
  refine ⟨U ∪ B,union_subset sub (filter_subset ..),?_,?_⟩
  · have le := card_union_le U B
    omega
  · intro z zK out
    have low : 4 ≤ degIn G U z := le_of_not_gt (fun bad => out (mem_union_right _ (mem_filter.mpr ⟨zK,bad⟩)))
    exact low.trans (card_le_card (filter_subset_filter _ (subset_union_left (s₁ := U) (s₂ := B))))


/-- The four-neighbor cover for a regular component. -/
theorem fitBdry_four_neighbor_set {N D : ℕ} (G : SimpleGraph (Fin N)) (K : Finset (Fin N))
    (large : 147 ≤ D) (full : ∀ z ∈ K, degIn G K z = D) :
    ∃ Q ⊆ K, 3*Q.card ≤ K.card ∧ ∀ z ∈ K, z ∉ Q → 4 ≤ degIn G Q z :=
  fitBdry_four_neighbor_set_min G K large fun z hz => (full z hz).ge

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
