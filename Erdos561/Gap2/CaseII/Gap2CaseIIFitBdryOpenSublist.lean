module
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenHighMixed
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenSelectivePure
public section
open Finset SimpleGraph
open scoped Classical
namespace Erdos561

theorem fitBdry_sublist_mixed_peel {c : CaseIICtx} (top : CaseIITopData c)
    {P : List (Finset (Fin c.N))} (sub : P.Sublist c.Ks) (ne : P ≠ [])
    {m : ℕ} (size : ∀ K∈P, K.card/2≤m)
    (wide : prefixMass P+m≤layerW c.F (c.D-1))
    {u v cost : ℕ} (hu : 2≤u) (hv : 2≤v) (eq : u+v=c.D+1)
    (pay : c.need+cost+Nat.log 2 (c.D-1)+2≤prefixCredit c.G c.D P+prefixMass P)
    (last : layerW c.F c.D≤cost+tauAB (delIntEdgesList c.G P) (u-1) (v-1)) : c.Goal := by
  let H := delIntEdgesList c.G P
  let S := finsetAdd c.S (achievableSet P ∅)
  let F := shiftFam c.n c.m (c.d+prefixMass P) S c.k
  have nd := c.hnd.sublist sub
  have dis := c.hdisj.sublist sub
  have caps (z) (mem : z∈S) : z≤c.d+prefixMass P := by
    obtain ⟨x,hx,t,ht,rfl⟩ := mem_finsetAdd_iff.mp mem
    have bound := achievableSet_le_delta nd ht
    simp only [card_empty,Nat.add_zero] at bound
    exact Nat.add_le_add (c.hS x hx) bound
  have arr : ArrowsFam H F := by
    simpa only [card_empty,Nat.add_zero,deleteVertsEdges_empty,H,S,F,prefixMass] using
      arrowsFam_shiftFam_of_oddDegD_extract c.hn c.hm c.hS c.hG P nd dis ∅
  have d5 := c.hD5
  have indices : 1≤c.D-1 ∧ c.D-1≤c.D := by omega
  have equal : P.map (fun K => (K.card-1)/2)=P.map (fun K=>K.card/2) :=
    List.map_congr_left fun K hK => by have := c.hodd _ (sub.subset hK); omega
  obtain ⟨K,hK⟩ := List.exists_mem_of_ne_nil P ne
  have wk := (c.hK_bounds (sub.subset hK)).2.2.1
  have wt := List.le_sum_of_mem (List.mem_map_of_mem (f:=fun J : Finset (Fin c.N) => J.card/2) hK)
  have pos : 1≤(P.map (fun J=>(J.card-1)/2)).sum+(∅ : Finset (Fin c.N)).card := by
    rw [equal,card_empty];omega
  have lt := targetLFam_shiftFam_extract_lt (by omega : 3≤c.D) c.hn c.hm c.hS top.hell nd
    (fun J hJ => (c.hcomp J (sub.subset hJ)).toOddDegDComp) pos
  rw [equal,card_empty,Nat.add_zero] at lt
  have smaller : targetLFam F<c.L_bound := top.hL_eq ▸ lt
  let I := Icc 1 (c.D-1)
  have maxpos := size K hK
  have row (h) (hh : h∈I) : layerW c.F h ≤ prefixMass P+layerW F h := by
    have range := mem_Icc.mp hh
    have mon := layerW_antitone_h c.F range.2
    by_contra! fail
    obtain ⟨L,hL,big⟩ := component_weight_of_trapped_layer (g:=m-1) c.hn c.hm c.hS P nd ∅ range.1
      (by simp only [card_empty,Nat.add_zero];change prefixMass P+(m-1)<layerW c.F h;omega)
      (by simpa only [card_empty,Nat.add_zero,F,S,prefixMass,CaseIICtx.F] using fail)
    have hl := size L hL
    simp only [card_empty,Nat.zero_add] at big
    omega
  have all := sum_le_sum (s:=I) row
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul] at all
  have peel := degree_peel_sum_topTau_skip_allM_exp (D:=c.D) (M:=c.D-1) (s:=c.D+1)
    (by omega) (by omega) (by omega : 1≤u-1) (by omega : 1≤v-1) (by omega)
    c.hn c.hm caps arr c.hIH smaller (fun h=>h-1) (fun _=>0)
    (fun h _ => ⟨Nat.add_zero _,Or.inr (.inl rfl)⟩) (fun h _ => Nat.add_zero _)
  rw [Icc_eq_empty_of_lt (by omega : c.D+1-1<c.D-1+2),Icc_eq_empty_of_lt (by omega : c.D<c.D+1+1)] at peel
  simp only [sum_empty,Nat.add_zero] at peel
  change (∑ h∈I,layerW F h)+tauAB H (u-1) (v-1)≤_ at peel
  change (∑ h∈I, layerW c.F h) ≤ I.card*prefixMass P+(∑ h∈I,layerW F h) at all
  have edges := delIntEdgesList_edges_sum c.G P dis
  have localEdge (J) (hJ : J∈P) :
      (inducedOn c.G J).edgeSet.ncard = c.D*(J.card/2)+(c.D-bdryDef c.G c.D J)/2 := by
    have mem := sub.subset hJ
    have card : (J.card-1)/2=J.card/2 := by have := c.hodd _ mem; omega
    simpa only [card] using oddDegDComp_edges (c.hcomp _ mem).toOddDegDComp
  have ed : (P.map (fun J => (inducedOn c.G J).edgeSet.ncard)).sum =
      c.D*prefixMass P+prefixCredit c.G c.D P := by
    rw [←List.sum_toFinset _ nd]
    rw [sum_congr rfl (fun J hJ => localEdge J (List.mem_toFinset.mp hJ))]
    rw [sum_add_distrib,←mul_sum,List.sum_toFinset _ nd,List.sum_toFinset _ nd]
  rw [ed] at edges
  have id : Icc 1 c.D=insert c.D I := by ext h; simp only [I,mem_Icc,mem_insert]; omega
  have g : c.D ∉ I := by simp only [I,mem_Icc]; omega
  have card : I.card = c.D-1 := by dsimp [I]; rw [Nat.card_Icc]; omega
  have mul : I.card*prefixMass P + prefixMass P = c.D*prefixMass P := by
    rw [←Nat.succ_mul,card,show (c.D-1).succ=c.D by omega]
  change (∑ h∈Icc 1 c.D,layerW c.F h)+c.need≤c.G.edgeSet.ncard
  rw [id,sum_insert g]
  change c.G.edgeSet.ncard = c.D*prefixMass P+prefixCredit c.G c.D P+H.edgeSet.ncard at edges
  change layerW c.F c.D≤cost+tauAB H (u-1) (v-1) at last
  split_ifs at peel <;> omega


/-- A mixed last layer wider than the total weight and the largest component
admits a partition realizing the component capacities without an overlap. -/
theorem fitBdry_sublist_mixed_last {c : CaseIICtx} {A B : List ℕ}
    {P : List (Finset (Fin c.N))} (sub : P.Sublist c.Ks) {m : ℕ}
    (size : ∀ K∈P,K.card/2≤m) {u v : ℕ} (hu : 2≤u) (hv : 2≤v)
    (mem : (A,B)∈c.F) (r : 1≤countGe A u) (b : 1≤countGe B v)
    (width : layerW c.F c.D=countGe A u+countGe B v-1)
    (wide : prefixMass P+m≤layerW c.F c.D) :
    layerW c.F c.D ≤ (P.map (fun K=>gap2Q (K.card/2) (bdryDef c.G c.D K) 2)).sum+
      tauAB (delIntEdgesList c.G P) (u-1) (v-1) := by
  let S := P.toFinset
  let q (K : Finset (Fin c.N)) h := (K.card+bdryDef c.G c.D K)/(h+1)
  have bound K (hk : K∈S) (h : ℕ) (lo : 2≤h) :
      q K h ≤ gap2Q (K.card/2) (bdryDef c.G c.D K) 2 := by
    have odd := c.hodd _ (sub.subset (List.mem_toFinset.mp hk))
    change K.card=2*(K.card/2)+1 at odd
    have cmp := gap2Q_anti (K.card/2) (bdryDef c.G c.D K) lo
    change (2*(K.card/2)+1+_)/_≤_ at cmp
    simpa only [q,←odd] using cmp
  let cap (K : Finset (Fin c.N)) := gap2Q (K.card/2) (bdryDef c.G c.D K) 2
  have fits K (hk : K∈S) : cap K≤K.card/2 := by
    have g := c.hK_bounds (sub.subset (List.mem_toFinset.mp hk))
    change (2*(K.card/2)+1+bdryDef c.G c.D K)/3≤K.card/2
    omega
  have sums := List.sum_toFinset cap (c.hnd.sublist sub)
  change (∑K∈S,cap K)=_ at sums
  rcases fitBdry_split_capacities S (fun K=>q K u) (fun K=>q K v) r b with ⟨R,rs,red,blue⟩|⟨K,hk,cmp⟩
  · have step := fitBdry_partition_obstruction sub mem hu hv R rs red blue
    have l := sum_le_sum (s:=R) (fun K hK => bound K (rs hK) u hu)
    have rr := sum_le_sum (s:=S \ R) (fun K hK => bound K (mem_sdiff.mp hK).1 v hv)
    have total := sum_sdiff rs (f:=cap)
    change (∑K∈R,q K u)≤∑K∈R,cap K at l
    change (∑K∈S \ R,q K v)≤∑K∈S \ R,cap K at rr
    change countGe A u+countGe B v≤(∑K∈R,q K u)+(∑K∈S \ R,q K v)+1+_ at step
    change _≤(P.map cap).sum+_
    omega
  · have le := sum_le_sum (s:=S) (fun J hJ => (max_le (bound J hJ u hu) (bound J hJ v hv)).trans (fits J hJ))
    have sm := ((min_le_left (q K u) (q K v)).trans (bound K hk u hu)).trans ((fits K hk).trans (size _ (List.mem_toFinset.mp hk)))
    have mass : (∑K∈S,K.card/2)=prefixMass P := List.sum_toFinset _ (c.hnd.sublist sub)
    omega


/-- The upper layer and the partial extraction finance the needed top width
if the retained component weights cover the allocation and peeling costs. -/
theorem fitBdry_double_sublist_mixed_close {c : CaseIICtx} {j k : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v)
    {P : List (Finset (Fin c.N))} (sub : P.Sublist c.Ks) (ne : P≠[]) {m : ℕ}
    (size : ∀ K∈P,K.card/2≤m) (small : prefixMass P+m+w.w_star≤c.Δ) (many : 3≤c.Ks.length)
    (pay : c.need+(P.map (fun K=>gap2Q (K.card/2) (bdryDef c.G c.D K) 2)).sum+
      Nat.log 2 (c.D-1)+2≤prefixCredit c.G c.D P+prefixMass P) : c.Goal := by
  by_contra fail
  have slab := fitBdry_double_last_slacks top w v o p fail
  have hd := c.hD5
  have mono := layerW_antitone_h c.F (show c.D-1≤c.D by omega)
  obtain pure|⟨A,B,U,V,mem,hu,hv,eq,red,blue,_,width⟩ :=
    fitBdry_width_endpoint_or_interior top (h:=c.D) (by omega)
  · exact fail (fitBdry_double_selective_pure top w v o p (by omega) (.inl many) pure)
  have last := fitBdry_sublist_mixed_last sub size hu hv mem red blue width (by omega)
  exact fail (fitBdry_sublist_mixed_peel top sub ne size (by omega) hu hv eq pay last)

end Erdos561
