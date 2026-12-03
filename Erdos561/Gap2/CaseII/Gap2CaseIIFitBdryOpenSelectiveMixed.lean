module
public import Erdos561.Gap2.CaseII.Gap2CaseIIMixedResidual
public import Erdos561.Gap3.Leaf3.Gap3Leaf3PrefixCount
public section
open Finset SimpleGraph
open scoped Classical
namespace Erdos561

/-- Capping one component and then erasing a sublist yields a smaller induction
instance on the graph with those internal edges removed. -/
theorem fitBdry_selective_mixed_data {c : CaseIICtx} (top : CaseIITopData c)
    {L : Finset (Fin c.N)} (mem : L ∈ c.Ks) {P : List (Finset (Fin c.N))}
    (sub : P.Sublist c.Ks) {p : ℕ} (positive : 1≤p) :
    let A := cappedRemQ c.n (L.card/2) (bdryDef c.G c.D L) p
    let B := cappedRemQ c.m (L.card/2) (bdryDef c.G c.D L) p
    let J := finsetAdd (finsetAdd c.S {0,p}) (achievableSet P ∅)
    let F := shiftFam A B (c.d+p+prefixMass P) J 0
    (∀ z∈J, z≤c.d+p+prefixMass P) ∧
      ArrowsFam (delIntEdgesList (delIntEdges c.G L) P) F ∧ targetLFam F<c.L_bound := by
  let w := L.card/2
  let b := bdryDef c.G c.D L
  let A := cappedRemQ c.n w b p
  let B := cappedRemQ c.m w b p
  let S := finsetAdd c.S {0,p}
  let J := finsetAdd S (achievableSet P ∅)
  let F := shiftFam A B (c.d+p+prefixMass P) J 0
  obtain ⟨va,ca⟩ := cappedRemQ_spec c.hn w b p positive
  obtain ⟨vb,cb⟩ := cappedRemQ_spec c.hm w b p positive
  have ar : ArrowsFam c.G (shiftFam c.n c.m c.d c.S 0) := top.hk0 ▸ c.hG
  have shift : finsetAdd c.S (achievableSet ([] : List (Finset (Fin c.N))) ∅) = c.S := by
    ext z
    simp [mem_finsetAdd_iff,mem_achievableSet_iff]
  have member : L ∈ [L] := List.mem_singleton_self _
  have defect := sum_degree_delIntEdgesList_le_bdryDef member (c.hcomp _ mem)
  have first : ArrowsFam (delIntEdges c.G L) (shiftFam A B (c.d+p) S 0) := by
    apply arrows_mixed_endpoints c.hn c.hm c.hS positive
    · have h := arrowsFam_exactRemQK_shiftFam_red c.hn c.hm c.hS ar [L] (by simp) member ∅ (c.hodd _ mem) defect
      simpa [List.erase_cons_head,delIntEdgesList,deleteVertsEdges_empty,shift,w,b] using h
    · have h := arrowsFam_exactRemQK_shiftFam_blue c.hn c.hm c.hS ar [L] (by simp) member ∅ (c.hodd _ mem) defect
      simpa [List.erase_cons_head,delIntEdgesList,deleteVertsEdges_empty,shift,w,b] using h
  have bounded (z : ℕ) (hz : z∈S) : z≤c.d+p := by
    obtain ⟨t,ht,i,hi,rfl⟩ := mem_finsetAdd_iff.mp hz
    exact Nat.add_le_add (c.hS t ht) (by simp only [mem_insert,mem_singleton] at hi; omega)
  have disj := c.hdisj.sublist sub
  have nodup := c.hnd.sublist sub
  have arr : ArrowsFam (delIntEdgesList (delIntEdges c.G L) P) F := by
    simpa only [card_empty,Nat.add_zero,deleteVertsEdges_empty,S,J,F,prefixMass] using
      arrowsFam_shiftFam_of_oddDegD_extract va vb bounded first P nodup disj ∅
  have offset (j) (hj : j ∈ achievableSet P (∅ : Finset (Fin c.N))) : j≤prefixMass P := by
    simpa only [card_empty,Nat.add_zero,prefixMass] using achievableSet_le_delta nodup hj
  have finalBound (z) (hz : z ∈ J) : z ≤ c.d+p+prefixMass P := by
    obtain ⟨a,ha,j,hj,rfl⟩ := mem_finsetAdd_iff.mp hz
    exact Nat.add_le_add (bounded a ha) (offset j hj)
  have vf : IsValidFam F := isValidFam_shiftFam va vb _ _ _
  have strict (h : ℕ) (hh : 1≤h) (pos : 0<layerW F h) : layerW F h<layerW c.F h := by
    obtain ⟨z,hz,u,v,hu,hv,sum,red,blue,width⟩ := layerW_shiftFam_achieved_UV va vb finalBound hh pos
    obtain ⟨s,hs,x,hx,rfl⟩ := mem_finsetAdd_iff.mp hz
    obtain ⟨t,ht,i,hi,rfl⟩ := mem_finsetAdd_iff.mp hs
    have rx := offset x hx
    have td := c.hS t ht
    have lim : i≤p := by simp only [mem_insert,mem_singleton] at hi; omega
    have a := (ca u hu).le.trans (min_le_left ..)
    have b := (cb v hv).le.trans (min_le_left ..)
    have pre := layerW_shiftFam_ge_of_UV (k:=c.k) c.hn c.hm c.hS ht hh hu hv
      (by rw [top.hk0]; exact sum) (by omega) (by omega)
    change _ ≤ layerW c.F h at pre
    change layerW F h = _ at width
    omega
  have lt : targetLFam F<c.L_bound := by
    rw [top.hL_eq]
    by_cases zero : targetLFam F=0
    · rw [zero,←top.hL_eq]
      exact (Nat.zero_le _).trans_lt c.hF'_lt
    let I := Icc 1 (ellFam F 2)
    have eq := targetLFam_eq_sum_layerW vf
    change targetLFam F=∑ h∈I,layerW F h at eq
    have ne : ∃ h∈I,0<layerW F h := by
      by_contra! none
      exact zero (eq.trans (sum_eq_zero (fun h hh => Nat.eq_zero_of_le_zero (none h hh))))
    obtain ⟨h,hh,pos⟩ := ne
    have per (i : ℕ) (hi : i∈I) : layerW F i≤layerW c.F i := by
      by_cases z : layerW F i=0
      · rw [z]; exact Nat.zero_le _
      exact (strict i (mem_Icc.mp hi).1 (Nat.pos_of_ne_zero z)).le
    have smaller : (∑ i∈I,layerW F i)<∑ i∈I,layerW c.F i :=
      sum_lt_sum per ⟨h,hh,strict h (mem_Icc.mp hh).1 pos⟩
    exact eq ▸ smaller.trans_le (sum_layerW_Icc_le_targetLFam c.hF_val _)
  exact ⟨finalBound,arr,lt⟩

/-- Select one component for the capped mixed-family deletion, then remove any
disjoint sublist of components monochromatically. -/
theorem fitBdry_selective_mixed_sublist_close {c : CaseIICtx} (top : CaseIITopData c)
    {L : Finset (Fin c.N)} (mem : L ∈ c.Ks) {P : List (Finset (Fin c.N))}
    (sub : P.Sublist c.Ks) (outside : L∉P) {p : ℕ} (positive : 1≤p)
    (topfund : c.need≤(c.D-bdryDef c.G c.D L)/2+prefixCredit c.G c.D P)
    (rows : (∑ h∈Icc 1 c.D,layerW c.F h) ≤ c.D*(L.card/2+prefixMass P)+
      ∑ h∈Icc 1 c.D,layerW (shiftFam (cappedRemQ c.n (L.card/2) (bdryDef c.G c.D L) p)
        (cappedRemQ c.m (L.card/2) (bdryDef c.G c.D L) p) (c.d+p+prefixMass P)
        (finsetAdd (finsetAdd c.S {0,p}) (achievableSet P ∅)) 0) h) : c.Goal := by
  let w := L.card/2
  let b := bdryDef c.G c.D L
  let A := cappedRemQ c.n w b p
  let B := cappedRemQ c.m w b p
  let S := finsetAdd c.S {0,p}
  let J := finsetAdd S (achievableSet P ∅)
  let F := shiftFam A B (c.d+p+prefixMass P) J 0
  have va := (cappedRemQ_spec c.hn w b p positive).1
  have vb := (cappedRemQ_spec c.hm w b p positive).1
  have vf : IsValidFam F := isValidFam_shiftFam va vb _ _ _
  have disj := c.hdisj.sublist sub
  have nodup := c.hnd.sublist sub
  obtain ⟨finalBound,arr,lt⟩ := fitBdry_selective_mixed_data top mem sub positive
  change ArrowsFam (delIntEdgesList (delIntEdges c.G L) P) F at arr
  change targetLFam F<c.L_bound at lt
  have low := c.hIH (Nat.zero_le c.k) va vb finalBound arr lt
  have sum := (sum_layerW_Icc_le_targetLFam vf c.D).trans low
  have pair (J) (hJ : J∈P) : Disjoint L J :=
    c.hdisj.forall mem (sub.subset hJ) (fun eq => outside (eq ▸ hJ))
  have edges := delIntEdgesList_edges_sum c.G (L::P) (List.pairwise_cons.mpr ⟨pair,disj⟩)
  simp only [List.map_cons,List.sum_cons,delIntEdgesList] at edges
  have localEdge (J) (hJ : J∈c.Ks) :
      (inducedOn c.G J).edgeSet.ncard = c.D*(J.card/2)+(c.D-bdryDef c.G c.D J)/2 := by
    have card : (J.card-1)/2=J.card/2 := by have := c.hodd _ hJ; omega
    simpa only [card] using oddDegDComp_edges (c.hcomp _ hJ).toOddDegDComp
  have rest : (P.map (fun J => (inducedOn c.G J).edgeSet.ncard)).sum =
      c.D*prefixMass P+prefixCredit c.G c.D P := by
    rw [←List.sum_toFinset _ nodup]
    rw [sum_congr rfl (fun K hK => localEdge K (sub.subset (List.mem_toFinset.mp hK)))]
    rw [sum_add_distrib,←mul_sum,List.sum_toFinset _ nodup,List.sum_toFinset _ nodup]
  rw [localEdge L mem,rest] at edges
  change (∑ h∈Icc 1 c.D,layerW c.F h)≤c.D*(L.card/2+prefixMass P)+∑ h∈Icc 1 c.D,layerW F h at rows
  rw [Nat.mul_add] at rows
  unfold CaseIICtx.Goal
  omega

/-- The two monochromatic extractions of one component yield a strictly smaller
mixed shift family on the graph with just the internal edges of that component removed. -/
theorem fitBdry_selective_mixed_close {c : CaseIICtx} (top : CaseIITopData c)
    {L : Finset (Fin c.N)} (mem : L ∈ c.Ks) {p : ℕ} (positive : 1 ≤ p)
    (topfund : c.need ≤ (c.D-bdryDef c.G c.D L)/2)
    (rows : (∑ h∈Icc 1 c.D, layerW c.F h) ≤ c.D*(L.card/2)+
      ∑ h∈Icc 1 c.D, layerW (shiftFam (cappedRemQ c.n (L.card/2) (bdryDef c.G c.D L) p)
        (cappedRemQ c.m (L.card/2) (bdryDef c.G c.D L) p) (c.d+p) (finsetAdd c.S {0,p}) 0) h) :
    c.Goal := by
  have shift : finsetAdd (finsetAdd c.S {0,p}) (achievableSet ([] : List (Finset (Fin c.N))) ∅) =
      finsetAdd c.S {0,p} := by
    ext z; simp [mem_finsetAdd_iff,mem_achievableSet_iff]
  apply fitBdry_selective_mixed_sublist_close top mem (P:=[]) (List.nil_sublist _) (by simp) positive
  · simpa only [prefixCredit,List.map_nil,List.sum_nil,Nat.add_zero] using topfund
  · simpa only [prefixMass,List.map_nil,List.sum_nil,Nat.add_zero,shift] using rows

end Erdos561
