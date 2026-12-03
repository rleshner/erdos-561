module
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenExtremeFrontier
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenBlueTop
public section
open Finset
open scoped Classical
namespace Erdos561

/-- A red star of height at least the anchor would require more opposite leaves
than the width at the anchor admits. -/
private lemma no_large_red {c : CaseIICtx} {j r : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (single : c.Ks.length=1)
    (hj : 4≤j) (r4 : 4≤r) (upper : r<j) (big : w.w_star+2≤countGe w.b' 2)
    (packing : countGe w.a' 2+2≤countGe w.b' j) (area : j*countGe w.b' j≤w.w_star)
    (raw : layerW c.F r+c.d+1≤countGe c.n (r-1)+countGe c.m 2)
    (high : c.Δ<layerW c.F r) {A B : List ℕ} (mem : (A,B)∈c.F) :
    countGe A j=0 := by
  by_contra nz
  have red : 1≤countGe A j := Nat.pos_of_ne_zero nz
  obtain ⟨za,zb⟩ := fitBdry_single_rest_zero w single
  have mass := w.hsumΔ
  change w.W₁+w.w_star+w.W₂+c.X.card=c.Δ at mass
  rw [za,zb,Nat.zero_add,Nat.add_zero] at mass
  have units := fitBdry_match_counts_single top w o (by omega)
    (big.trans (Nat.le_add_left ..)) packing single
  rw [zb,Nat.zero_add] at units
  obtain ⟨i,hi,_,bw⟩ := fitBdry_k0_witness_shift w top.hk0
  have b' : w.b'=c.m.drop ((c.d-i)+c.X.card) := by
    change w.b.drop (w.W₂+c.X.card)=_
    rw [zb,Nat.zero_add,bw,List.drop_drop]
  rw [b',List.length_drop,ns_countGe_drop_antitone c.hm.2.2] at units
  rw [b',ns_countGe_drop_antitone c.hm.2.2] at big
  have nlow : w.w_star+8+3*c.X.card ≤ c.m.length-countGe c.m 2 := by omega
  obtain ⟨t,ht,aw,bw⟩ := fitBdry_source_drops top.hk0 mem
  obtain ⟨va,vb⟩ := c.hF_val _ mem
  have p : 1≤countGe A (r-1) := red.trans (countGe_antitone_nat A (by omega))
  have eqA : countGe A (r-1)+t=countGe c.n (r-1) := by
    rw [aw,ns_countGe_drop_antitone c.hn.2.2] at p ⊢; omega
  have eqB : B.length+(c.d-t)=c.m.length := by
    have bp := isValidSeq_length_pos vb
    rw [bw,List.length_drop] at bp ⊢; omega
  have tbound := c.hS t ht
  have count : 2*w.w_star+4*c.X.card+10 ≤ countGe A (r-1)+B.length := by
    omega
  have ms : (B,A)∈c.swap.F := by
    rw [show c.swap.F=c.F.image Prod.swap from shiftFam_swap c.hS]
    exact mem_image.mpr ⟨_,mem,rfl⟩
  have charge := fitBdry_source_parity_count top.swap ms (r-1)
  have two := Nat.mul_le_mul_right (countGe A (r-1)) (show 2≤2*((r-1-1)/2) by omega)
  have one : 1≤countGe B 1 := (countGe_one_eq_length vb).symm ▸ isValidSeq_length_pos vb
  have lower := layerW_singleton_ge_of_countGe va vb red one
  change countGe A j+countGe B 1-1 ≤ layerW {(A,B)} (j+1-1) at lower
  rw [Nat.add_sub_cancel,countGe_one_eq_length vb] at lower
  change countGe A j+B.length-1≤layerW {(A,B)} j at lower
  have le : layerW {(A,B)} j ≤ layerW c.F j := by
    rw [layerW_eq_sup_singleton c.hF_val j (by omega)]
    exact le_sup (f:=fun p => layerW {p} j) mem
  have loc := fitBdry_open_mixed_anchor_eq w o.hu1
  have short : w.a'.length≤w.w_star := by linarith only [o.hfitA,w.hK_card,Nat.zero_le (excessSum w.a')]
  have four := Nat.mul_le_mul_right (countGe w.b' j) hj
  have blen : B.length ≤ layerW c.F j := by omega
  have cap : 2+2*countGe A (r-1)≤B.length := by linarith only [two,charge]
  have bcap : layerW c.F j≤c.X.card+w.a'.length+countGe w.b' j := by omega
  linarith only [count,cap,blen,bcap,short,four,area,Nat.zero_le c.X.card]

/-- A mixed violation at height at least four leaves at most one third of the
single component's weight in the last row, in addition to the exterior vertices. -/
theorem fitBdry_extreme_last_third {c : CaseIICtx} {j r : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (single : c.Ks.length=1)
    (hj : 3≤j) (r4 : 4≤r) (big : w.w_star+2≤countGe w.b' 2)
    (packing : countGe w.a' 2+2≤countGe w.b' j) (area : j*countGe w.b' j≤w.w_star)
    (hno : ∀ k∈c.T, ¬IsZOCovered c k → ∀ v : TrappedWitness c k, v.v≠1)
    (z : FitBdryViolatingSlice w r) :
    3*layerW c.F c.D ≤ 3*c.X.card+w.w_star := by
  have bounds := fitBdry_extreme_slice_before top w o single hj big hno z
  have j5 : 5≤j := by omega
  have cut := fitBdry_open_anchor_cutoff w top o
  rw [fitBdry_single_boundary_zero top w single,Nat.add_zero] at cut
  have hs : w.a'.length ≤ w.w_star := by linarith only [o.hfitA,w.hK_card,Nat.zero_le (excessSum w.a')]
  have mixed : ¬layerW c.F r+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' r-1) := by
    have hp := isValidSeq_length_pos w.ha'
    have hz := z.hgt
    omega
  have raw := (fitBdry_extreme_mixed_source top w o single hno z.hh z.hnotZO mixed).1
  have front := (fitBdry_extreme_mixed_frontier top w o single hj big packing hno z.hh z.hnotZO mixed).2
  have high : c.Δ<layerW c.F r := by have gt := z.hgt; omega
  by_cases empty : layerW c.F c.D=0
  · rw [empty,Nat.mul_zero]; exact Nat.zero_le _
  obtain ⟨t,ht,U,V,hu,hv,eq,ar,bl,width⟩ := layerW_shiftFam_achieved_UV c.hn c.hm c.hS
    (show 1≤c.D by omega) (show 1≤layerW c.F c.D by omega)
  rw [top.hk0,Nat.add_zero] at eq
  let A := c.n.drop t
  let B := c.m.drop (c.d-t)
  have mem : (A,B)∈c.F := shiftFam_mem_of_positive_counts c.hn c.hm top.hk0 ht ar bl
  have red : 1≤countGe A U := by dsimp only [A]; rw [ns_countGe_drop_antitone c.hn.2.2]; omega
  have blue : 1≤countGe B V := by dsimp only [B]; rw [ns_countGe_drop_antitone c.hm.2.2]; omega
  have u2 : 2≤U := by
    by_contra! low
    rw [show V=c.D by omega] at blue
    exact fitBdry_extreme_no_blue_top top w o single j5 big mem blue
  have v2 : 2≤V := by
    by_contra! low
    have tall := no_large_red top w o single (by omega) r4 bounds.2 big packing area raw high mem
    have pos := red.trans (countGe_antitone_nat A (show j≤U by omega))
    omega
  have ur : U<r := by
    by_contra! large
    exact front ⟨t,ht,ar.trans_le (countGe_antitone_nat c.n large),bl.trans_le (countGe_antitone_nat c.m v2)⟩
  have v8 : 8≤V := by omega
  obtain ⟨za,zb⟩ := fitBdry_single_rest_zero w single
  have aa : w.a'=w.a := by change w.a.drop w.W₁=_; rw [za,List.drop_zero]
  have cap := fitBdry_source_parity_count top w.hmem 8
  change 2+6*countGe w.b 8≤w.a.length at cap
  have ra := countGe_antitone_nat c.n u2
  have rb := countGe_antitone_nat c.m v8
  have ea := fitBdry_Ea_lt_c w o.hu1 o.hfitA o.hnotZO
  have x2 := mul_countGe_le_excessSum w.ha' (by decide : 2≤2)
  change 1*countGe w.a' 2 ≤ excessSum w.a' at x2
  rw [Nat.one_mul] at x2
  have s2 : countGe w.a' 2+w.a'.length≤w.w_star := by omega
  have five := Nat.mul_le_mul_right (countGe w.b' j) j5
  obtain ⟨i,hi,aw,bw⟩ := fitBdry_k0_witness_shift w top.hk0
  have rc : countGe c.n 2≤countGe w.a' 2+i := by rw [aa,aw,ns_countGe_drop_antitone c.hn.2.2]; omega
  have bc : countGe c.m 8≤countGe w.b 8+(c.d-i) := by rw [bw,ns_countGe_drop_antitone c.hm.2.2]; omega
  rw [← aa] at cap
  have bound := c.hS i hi
  change layerW c.F c.D=countGe c.n U+countGe c.m V-c.d-1 at width
  omega

end Erdos561
