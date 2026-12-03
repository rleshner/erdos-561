module
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenLastFour
public import Erdos561.Gap3.Core.Gap3DominatingEndpoint
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenSelectiveRows
public section
open Finset SimpleGraph
open scoped Classical
namespace Erdos561

/-- Domination bounds the extra mandatory vertices on the erased components. -/
theorem fitBdry_sublist_pure_tau {c : CaseIICtx} (P : List (Finset (Fin c.N)))
    (sub : P.Sublist c.Ks) :
    tauAB c.G (c.D-1) 0+P.length*((c.D-2)/2) ≤
      prefixMass P + tauAB (delIntEdgesList c.G P) (c.D-1) 0 := by
  let H := delIntEdgesList c.G P
  obtain ⟨Z,col,sz⟩ := exists_min_tauAB H (c.D-1) 0
  have bound := gap3_tauK_top_dom c.hdegG (c.hnd.sublist sub) ((hasABColoring_zero_iff _ _).mp col)
  change tauAB c.G (c.D-1) 0≤Z.card+(P.map (domNumOn c.G)).sum at bound
  have row (K) (mem : K∈c.Ks) : domNumOn c.G K+(c.D-2)/2≤K.card/2 := by
    have d5 := c.hD5
    have co := (c.hcomp _ mem).toOddDegDComp
    have cap := c.hK_bounds mem
    have lim := small_comp_domination (D:=c.D) (by omega) c.G K (c.hodd K mem)
      co.hge (fun z _ => (show degIn c.G K z ≤ c.G.degree z by
        unfold degIn
        rw [← c.G.card_neighborFinset_eq_degree]
        exact card_le_card fun y hy => (mem_neighborFinset _ _ _).mpr (mem_filter.mp hy).2).trans (c.hdegG z))
      (show bdryDef c.G c.D K ≤ c.D-1 by have h := cap.1; omega)
    have h := cap.2.2.2
    omega
  have all := sum_le_sum (s:=P.toFinset) (fun K h => row K (sub.subset (List.mem_toFinset.mp h)))
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,List.toFinset_card_of_nodup (c.hnd.sublist sub),
    List.sum_toFinset _ (c.hnd.sublist sub),List.sum_toFinset _ (c.hnd.sublist sub)] at all
  change (P.map (domNumOn c.G)).sum+P.length*((c.D-2)/2)≤prefixMass P at all
  change _=tauAB (delIntEdgesList c.G P) (c.D-1) 0 at sz
  omega

/-- Erase a sublist, fund its final pure width by domination, and retain the lower widths through the shifted family. -/
theorem fitBdry_sublist_pure_close {c : CaseIICtx} (top : CaseIITopData c)
    {P : List (Finset (Fin c.N))} (sub : P.Sublist c.Ks) (ne : P ≠ [])
    {m : ℕ} (size : ∀ K∈P, K.card/2≤m)
    (wide : prefixMass P+m≤layerW c.F (c.D-1))
    (pay : c.need≤prefixCredit c.G c.D P+P.length*((c.D-2)/2))
    (last : layerW c.F c.D ≤ tauAB c.G (c.D-1) 0) : c.Goal := by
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
  have peel := degree_peel_sum_zeroOffset (D:=c.D) indices.1 indices.2 c.hn c.hm caps arr c.hIH smaller
    (fun h => h-1) (fun _ => 0) (fun h _ => ⟨Nat.add_zero _,Or.inr (.inl rfl)⟩)
  have upper : c.D-1+1=c.D := by omega
  simp only [upper,Icc_self,sum_singleton] at peel
  change (∑ h∈I,layerW F h)+tauAB H (c.D-1) 0≤H.edgeSet.ncard at peel
  change (∑ h∈I, layerW c.F h) ≤ I.card*prefixMass P+(∑ h∈I,layerW F h) at all
  have termina := fitBdry_sublist_pure_tau P sub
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
  change _ ≤ prefixMass P+tauAB H (c.D-1) 0 at termina
  omega

private theorem three_credit {D a b c n : ℕ} (d5 : 5≤D)
    (ha : 3*a<D) (hb : 3*b<D) (hc : 3*c<D) (lo : D≤7 → a≤1 ∧ b≤1 ∧ c≤1)
    (need : n≤max 1 a+max 1 b+max 1 c) (pay : n≤(D-b)/2+(D-c)/2) :
    n≤(D-c)/2+(D-2)/2 := by
  by_cases d : D≤7
  · obtain ⟨_,_,_⟩ := lo d
    omega
  omega

/-- With unpaid opposite anchors, the final two deficits together are less than the maximal component weight. -/
theorem fitBdry_double_last_slacks {c : CaseIICtx} {j k : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v)
    (fail : ¬c.Goal) :
    c.Δ-layerW c.F (c.D-1)+(c.Δ-layerW c.F c.D)<w.w_star := by
  have same : v.w_star=w.w_star := congrArg (fun n : ℕ => n/2) (le_antisymm (o.hK_max _ v.hK) (p.hK_max _ w.hK))
  have wb := top.hbdry_bonus _ w.hK
  have vb := top.hbdry_bonus _ v.hK
  change w.b_star≤c.Bonus at wb
  change v.b_star≤c.Bonus at vb
  have sw := fitBdry_bstar_lt_wstar top w
  have sv := fitBdry_bstar_lt_wstar top.swap v
  have hd := c.hD5
  let g h := c.Δ-layerW c.F h
  let I := Icc 2 c.D
  have mem : c.D∈I := mem_Icc.mpr ⟨by omega,le_rfl⟩
  have pen : c.D-1∈I.erase c.D := mem_erase.mpr ⟨by omega,mem_Icc.mpr ⟨by omega,by omega⟩⟩
  have le := single_le_sum (f:=g) (fun _ _ => Nat.zero_le _) pen
  have sum := sum_erase_add I g mem
  change g (c.D-1)+g c.D<w.w_star
  by_contra! bad
  apply fail (fitBdry_double_matching_budget top w v o p ?_)
  change _≤2*(c.Bonus+(∑h∈I,g h)+1)
  omega

/-- A pure terminal width closes the opposite-overflow case with at least three
components, or when the other components have at most half the distinguished weight. -/
theorem fitBdry_double_selective_pure {c : CaseIICtx} {j k : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v)
    (multiple : 2≤c.Ks.length)
    (size : 3≤c.Ks.length ∨ ∀ L∈c.Ks.erase w.K_star,2*(L.card/2)≤w.w_star)
    (last : layerW c.F c.D ≤ tauAB c.G (c.D-1) 0) : c.Goal := by
  classical
  by_contra fail
  let R := c.Ks.erase w.K_star
  have first := List.perm_cons_erase w.hK
  have nf : c.Ks.length=R.length+1 := first.length_eq
  have wgt : prefixMass c.Ks=w.w_star+prefixMass R :=
    (first.map (fun K => K.card/2)).sum_eq
  have mass : prefixMass c.Ks+c.X.card=c.Δ := rfl
  have slab := fitBdry_double_last_slacks top w v o p fail
  have fund := top.hneed_omit _ w.hK multiple
  change c.need≤prefixCredit c.G c.D R at fund
  have subR : R.Sublist c.Ks := List.erase_sublist ..
  have nR : R≠[] := by intro e; simp [e] at nf; omega
  obtain ⟨B,hB,maxB⟩ := exists_max_mem R nR (fun K=>K.card/2)
  have hd := c.hD5
  have mono := layerW_antitone_h c.F (show c.D-1≤c.D by omega)
  rcases size with many | small
  · let P := R.erase B
    have subP : P.Sublist c.Ks := (List.erase_sublist ..).trans subR
    have next := List.perm_cons_erase hB
    have np : R.length=P.length+1 := next.length_eq
    have nt : P≠[] := by intro e; simp [e] at np; omega
    have wt : prefixMass R=B.card/2+prefixMass P := (next.map (fun K=>K.card/2)).sum_eq
    have price : prefixCredit c.G c.D R=(c.D-bdryDef c.G c.D B)/2+prefixCredit c.G c.D P :=
      (next.map (fun K=>(c.D-bdryDef c.G c.D K)/2)).sum_eq
    have credit : c.need≤prefixCredit c.G c.D P+P.length*((c.D-2)/2) := by
      by_cases manyP : 2≤P.length
      · have dp := Nat.mul_le_mul_right ((c.D-2)/2) manyP
        omega
      have one : P.length=1 := by omega
      obtain ⟨C,ec⟩ := List.length_eq_one_iff.mp one
      have eps : prefixCredit c.G c.D P=(c.D-bdryDef c.G c.D C)/2 := by simp [ec,prefixCredit]
      have need := c.hneed_bdry
      have bd1 := (first.map (fun K=>max 1 (bdryDef c.G c.D K))).sum_eq
      have bd2 := (next.map (fun K=>max 1 (bdryDef c.G c.D K))).sum_eq
      change _=max 1 (bdryDef c.G c.D w.K_star)+(R.map _).sum at bd1
      change _=max 1 (bdryDef c.G c.D B)+(P.map _).sum at bd2
      rw [bd1,bd2,ec] at need
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at need
      have cm : C∈c.Ks := subP.subset (ec ▸ List.mem_singleton_self _)
      have bm := subR.subset hB
      rw [eps,one,one_mul]
      apply three_credit hd (c.hK_bounds w.hK).1 (c.hK_bounds bm).1 (c.hK_bounds cm).1
        (fun h => ⟨top.hbdry7 _ w.hK h,top.hbdry7 _ bm h,top.hbdry7 _ cm h⟩)
        (by omega) (by omega)
    apply fail (fitBdry_sublist_pure_close top subP nt (m:=B.card/2)
      (fun A hA => maxB A (List.mem_of_mem_erase hA)) (by omega) credit last)
  · have big := small B hB
    apply fail (fitBdry_sublist_pure_close top subR nR maxB (by omega) (by omega) last)

/-- When the omitted components have enough credit to pay the top width, the
two unremoved components force every row to survive monochromatic extraction. -/
theorem fitBdry_double_selective_funded {c : CaseIICtx} {j k : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v)
    (many : 3≤c.Ks.length)
    (fund : 2*(c.Ks.length-2)≥c.need ∨ c.D=6 ∨ c.D=7 ∨
      ∀ B∈c.Ks.erase w.K_star,c.need≤prefixCredit c.G c.D ((c.Ks.erase w.K_star).erase B)) : c.Goal := by
  classical
  by_contra fail
  let R := c.Ks.erase w.K_star
  have first := List.perm_cons_erase w.hK
  have nf : c.Ks.length=R.length+1 := first.length_eq
  have wgt : prefixMass c.Ks=w.w_star+prefixMass R :=
    (first.map (fun K=>K.card/2)).sum_eq
  have mass : prefixMass c.Ks+c.X.card=c.Δ := rfl
  have slab := fitBdry_double_last_slacks top w v o p fail
  have subR : R.Sublist c.Ks := List.erase_sublist ..
  have nR : R≠[] := by intro e; simp [e] at nf; omega
  obtain ⟨B,hB,maxB⟩ := exists_max_mem R nR (fun K=>K.card/2)
  let P := R.erase B
  have subP : P.Sublist c.Ks := (List.erase_sublist ..).trans subR
  have next := List.perm_cons_erase hB
  have np : R.length=P.length+1 := next.length_eq
  have nt : P≠[] := by intro e; simp [e] at np; omega
  have wt : prefixMass R=B.card/2+prefixMass P := (next.map (fun K=>K.card/2)).sum_eq
  have combined (deg : c.D=6 ∨ c.D=7) : c.need ≤ prefixCredit c.G c.D P := by
    have bd (K) (hK : K∈c.Ks) : bdryDef c.G c.D K≤1 :=
      top.hbdry7 K hK (by rcases deg with h|h <;> omega)
    have price : P.map (fun K=>(c.D-bdryDef c.G c.D K)/2)=P.map (fun _=>3) := by
      apply List.map_congr_left; intro K hK
      have cap := bd K (subP.subset hK)
      have par := (c.hK_bounds (subP.subset hK)).2.1
      rcases deg with h|h <;> omega
    have charges : c.Ks.map (fun K=>max 1 (bdryDef c.G c.D K))=c.Ks.map (fun _=>1) :=
      List.map_congr_left (fun K hK => max_eq_left (bd K hK))
    have need := c.hneed_bdry
    rw [charges] at need
    simp only [List.map_const',List.sum_replicate,nsmul_eq_mul,Nat.mul_one] at need
    change c.need ≤ c.Ks.length at need
    unfold prefixCredit; rw [price]
    simp only [List.map_const',List.sum_replicate,nsmul_eq_mul]
    change c.need ≤ P.length*3
    omega
  apply fail (fitBdry_funded_sublist_close top subP nt (M:=B.card/2) _ _ _)
  · exact fun K hK => maxB K (List.mem_of_mem_erase hK)
  · rcases fund with enough | d6 | d7 | given
    · have le := (smallBdryComp_Ks_sum_bounds c.hD5 c.hα3 P
        (fun K hK => c.hcomp K (subP.subset hK))).2.1
      change 2*P.length≤prefixCredit c.G c.D P at le
      omega
    · exact combined (.inl d6)
    · exact combined (.inr d7)
    · exact given B hB
  · omega

end Erdos561
