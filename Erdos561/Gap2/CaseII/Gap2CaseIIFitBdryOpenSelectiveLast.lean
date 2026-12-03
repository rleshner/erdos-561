module
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenSelectivePair
public section
open Finset SimpleGraph
open scoped Classical
namespace Erdos561

/-- The arbitrary-split peel charges one less unit when either cell index is two. -/
def fitBdryTerminalFee (D U V : ℕ) := Nat.log 2 (D-1)+1+(if U=2 ∨ V=2 then 0 else 1)

/-- Keep a mixed terminal hitting number alongside the entire induction prefix
after erasing one capped component and any sublist of the other components. -/
theorem fitBdry_sublist_last_mixed_close {c : CaseIICtx} (top : CaseIITopData c)
    {K : Finset (Fin c.N)} (mem : K∈c.Ks) {P : List (Finset (Fin c.N))}
    (sub : P.Sublist c.Ks) (away : K∉P) {p U V : ℕ} (ep : 1≤p)
    (lower : (∑ h∈Icc 1 (c.D-1),layerW c.F h)≤(c.D-1)*(K.card/2+prefixMass P)+
      ∑ h∈Icc 1 (c.D-1),layerW (fitBdrySelectedAfter K p P) h)
    (hu : 2≤U) (hv : 2≤V) (eq : U+V=c.D+1)
    (dues : layerW c.F c.D+fitBdryTerminalFee c.D U V+c.need ≤ K.card/2+prefixMass P+
      tauAB (delIntEdgesList (delIntEdges c.G K) P) (U-1) (V-1)+
      ((c.D-bdryDef c.G c.D K)/2+prefixCredit c.G c.D P)) : c.Goal := by
  let k := K.card/2
  let b := bdryDef c.G c.D K
  let a := cappedRemQ c.n k b p
  let m := cappedRemQ c.m k b p
  let J := finsetAdd (finsetAdd c.S {0,p}) (achievableSet P ∅)
  let F := fitBdrySelectedAfter K p P
  let H := delIntEdgesList (delIntEdges c.G K) P
  obtain ⟨bounded,arr,lt⟩ := fitBdry_selective_mixed_data top mem sub ep
  change ∀ z∈J,z≤c.d+p+prefixMass P at bounded
  change ArrowsFam H (shiftFam a m (c.d+p+prefixMass P) J 0) at arr
  change targetLFam (shiftFam a m (c.d+p+prefixMass P) J 0)<c.L_bound at lt
  have va := (cappedRemQ_spec c.hn k b p ep).1
  have vm := (cappedRemQ_spec c.hm k b p ep).1
  have ih : IH_shift_le 0 c.L_bound := top.hk0 ▸ c.hIH
  have hd := c.hD5
  have peel := degree_peel_sum_topTau_skip_allM_exp (D:=c.D) (s:=c.D+1) (M:=c.D-1) (α₀:=U-1) (β₀:=V-1)
    (by omega) (by omega) (by omega) (by omega) (by omega) va vm bounded arr ih lt
    (fun h=>h-1) (fun _=>0) (fun _ _=>⟨Nat.add_zero _,.inr (.inl rfl)⟩) (fun _ _=>Nat.add_zero _)
  have emp : Icc (c.D-1+2) (c.D+1-1)=∅ := Icc_eq_empty (by omega)
  have emp' : Icc (c.D+1+1) c.D=∅ := Icc_eq_empty (by omega)
  simp only [emp,emp',sum_empty,Nat.add_zero] at peel
  have ie : (3≤c.D-1 ∧ (U-1=1 ∨ V-1=1)) ↔ (U=2 ∨ V=2) := by omega
  rw [if_congr ie rfl rfl] at peel
  change (∑ h∈Icc 1 (c.D-1),layerW F h)+tauAB H (U-1) (V-1)≤H.edgeSet.ncard+fitBdryTerminalFee c.D U V at peel
  have nd := c.hnd.sublist sub
  have disj := c.hdisj.sublist sub
  have pair L (hL : L∈P) : Disjoint K L := c.hdisj.forall mem (sub.subset hL) (fun h => away (h ▸ hL))
  have edges := delIntEdgesList_edges_sum c.G (K::P) (List.pairwise_cons.mpr ⟨pair,disj⟩)
  simp only [List.map_cons,List.sum_cons,delIntEdgesList] at edges
  have localEdge (L) (hL : L∈c.Ks) : (inducedOn c.G L).edgeSet.ncard=
      c.D*(L.card/2)+(c.D-bdryDef c.G c.D L)/2 := by
    have n : (L.card-1)/2=L.card/2 := by have := c.hodd _ hL;omega
    simpa only [n] using oddDegDComp_edges (c.hcomp _ hL).toOddDegDComp
  have rest : (P.map (fun L=>(inducedOn c.G L).edgeSet.ncard)).sum =
      c.D*prefixMass P+prefixCredit c.G c.D P := by
    rw [←List.sum_toFinset _ nd]
    rw [sum_congr rfl (fun L hL =>localEdge L (sub.subset (List.mem_toFinset.mp hL)))]
    rw [sum_add_distrib,←mul_sum,List.sum_toFinset _ nd,List.sum_toFinset _ nd]
  rw [localEdge K mem,rest] at edges
  change c.G.edgeSet.ncard=c.D*k+(c.D-b)/2+(c.D*prefixMass P+prefixCredit c.G c.D P)+H.edgeSet.ncard at edges
  have mul : (c.D-1)*(k+prefixMass P)+(k+prefixMass P)=c.D*k+c.D*prefixMass P := by
    rw [←Nat.succ_mul,show (c.D-1).succ=c.D by omega,Nat.mul_add]
  have id : Icc 1 c.D=insert c.D (Icc 1 (c.D-1)) := by ext h;simp only [mem_insert,mem_Icc];omega
  change (∑ h∈Icc 1 c.D,layerW c.F h)+c.need≤c.G.edgeSet.ncard
  rw [id,sum_insert (by simp only [mem_Icc];omega)]
  change _≤(c.D-1)*(k+prefixMass P)+(∑ h∈Icc 1 (c.D-1),layerW F h) at lower
  change _≤k+prefixMass P+tauAB H (U-1) (V-1)+((c.D-b)/2+prefixCredit c.G c.D P) at dues
  omega

/-- The capped one-component prefix and any mixed terminal cell with sufficient
logarithmic slack prove the complete bound. -/
theorem fitBdry_pair_last_mixed_close {c : CaseIICtx} (top : CaseIITopData c)
    {K : Finset (Fin c.N)} (mem : K∈c.Ks) {p U V : ℕ} (ep : 1≤p)
    (lower : (∑ h∈Icc 1 (c.D-1),layerW c.F h)≤(c.D-1)*(K.card/2)+
      ∑ h∈Icc 1 (c.D-1),layerW (fitBdrySelected c K p) h)
    (hu : 2≤U) (hv : 2≤V) (eq : U+V=c.D+1)
    (dues : layerW c.F c.D+(Nat.log 2 (c.D-1)+2)+c.need ≤ K.card/2+
      tauAB (delIntEdges c.G K) (U-1) (V-1)+(c.D-bdryDef c.G c.D K)/2) : c.Goal := by
  have sh : finsetAdd (finsetAdd c.S {0,p}) (achievableSet ([] : List (Finset (Fin c.N))) ∅) =
      finsetAdd c.S {0,p} := by ext z; simp [mem_finsetAdd_iff,mem_achievableSet_iff]
  refine fitBdry_sublist_last_mixed_close top mem (P:=[]) (List.nil_sublist _) (by simp) ep ?_ hu hv eq ?_
  · simpa only [fitBdrySelectedAfter,fitBdrySelected,prefixMass,List.map_nil,List.sum_nil,Nat.add_zero,sh] using lower
  · simp only [prefixMass,prefixCredit,List.map_nil,List.sum_nil,Nat.add_zero,delIntEdgesList]
    unfold fitBdryTerminalFee
    split_ifs <;> omega

end Erdos561
