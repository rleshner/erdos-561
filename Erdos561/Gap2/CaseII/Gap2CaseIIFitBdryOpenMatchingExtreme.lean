module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenMatchingSlice
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenMatchCounts

public section

open Finset

namespace Erdos561

private lemma ones_after_drop {B b : List ℕ} (val : IsValidSeq B) {t : ℕ}
    (eq : b=B.drop t) (nz : 1≤countGe b 2) :
    b.length-countGe b 2=B.length-countGe B 2 := by
  rw [eq,List.length_drop,ns_countGe_drop_antitone val.2.2]
  rw [eq,ns_countGe_drop_antitone val.2.2] at nz
  have cap : countGe B 2 ≤ B.length := List.length_filter_le ..
  omega

/-- The original blue singleton pool exceeds the entire width of the trapped
anchor once at least two more blue two-stars than half-component size remain. -/
theorem fitBdry_extreme_blue_ones {c : CaseIICtx} {j : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (single : c.Ks.length=1)
    (hj : 3≤j) (large : w.w_star+2≤countGe w.b' 2) :
    layerW c.F j < c.m.length-countGe c.m 2 := by
  obtain ⟨z₁,z₂⟩ := fitBdry_single_rest_zero w single
  have hs : w.a'.length ≤ w.w_star := by linarith only [o.hfitA,w.hK_card,Nat.zero_le (excessSum w.a')]
  have limits := fitBdry_match_counts top w o.hu1 ((by decide : 2≤3).trans hj)
  dsimp only at limits
  rw [z₁,z₂,Nat.zero_add,Nat.add_zero] at limits
  have tail := Nat.mul_le_mul_right (countGe w.b' j) (show 1≤j-2 by omega)
  have x := Nat.mul_le_mul_right c.X.card (show 1≤j-1 by omega)
  rw [Nat.one_mul] at tail x
  have long := limits.resolve_left (fun low => by
    linarith only [low,hs,large,tail,x,Nat.zero_le (countGe w.b' j),Nat.zero_le c.X.card])
  have nz : 1≤countGe w.b' 2 := by linarith only [large,Nat.zero_le w.w_star]
  obtain ⟨i,_,_,hb⟩ := fitBdry_k0_witness_shift w top.hk0
  have bw : w.b'=c.m.drop ((c.d-i)+c.X.card) := by
    change w.b.drop (w.W₂+c.X.card)=_
    rw [z₂,Nat.zero_add,hb,List.drop_drop]
  have same := ones_after_drop c.hm bw nz
  have ht : countGe w.b' 2 ≤ w.b'.length := List.length_filter_le ..
  have hv : w.v=j := by linarith only [o.hu1,w.huv]
  have width : layerW c.F j=(w.W₁+w.W₂+c.X.card)+(countGe w.a' w.u+countGe w.b' w.v-1) := w.hWh
  rw [z₁,z₂,Nat.zero_add,o.hu1,hv,countGe_one_eq_length w.ha'] at width
  linarith only [same,Nat.sub_add_cancel ht,width,long,tail,x,large,hs,
    Nat.sub_le (w.a'.length+countGe w.b' j) 1,Nat.zero_le (countGe w.b' j)]

/-- No actual source simultaneously reaches the red anchor height and blue
height two once the blue one-star pool exceeds that anchor. -/
theorem fitBdry_extreme_source_separation {c : CaseIICtx} {j : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (single : c.Ks.length=1)
    (hj : 3≤j) (large : w.w_star+2≤countGe w.b' 2) {A B : List ℕ} (m : (A,B)∈c.F)
    (blue : 1≤countGe B 2) : countGe A j=0 := by
  obtain ⟨t,_,_,eb⟩ := fitBdry_source_drops top.hk0 m
  have same := ones_after_drop c.hm eb blue
  have pool := fitBdry_extreme_blue_ones top w o single hj large
  by_contra n
  have red : 1 ≤ countGe A j := Nat.pos_of_ne_zero n
  have vb : IsValidSeq B := (c.hF_val _ m).2
  have bp : 1 ≤ countGe B 1 := (countGe_one_eq_length vb).symm ▸ isValidSeq_length_pos vb
  have low := layerW_singleton_ge_of_countGe (c.hF_val _ m).1 vb red bp
  change countGe A j+countGe B 1-1 ≤ layerW {(A,B)} (j+1-1) at low
  rw [Nat.add_sub_cancel,countGe_one_eq_length vb] at low
  have ub : layerW {(A,B)} j ≤ layerW c.F j := by
    rw [layerW_eq_sup_singleton c.hF_val j ((by decide : 1≤3).trans hj)]
    exact Finset.le_sup (f := fun p => layerW {p} j) m
  linarith only [ub,low,red,pool,same,Nat.sub_le B.length (countGe B 2),
    Nat.sub_add_cancel (red.trans (Nat.le_add_right (countGe A j) B.length))]

/-- At the true top the red head is below the anchor, the blue head reaches it,
and the actual red list must fit within half the distinguished component. -/
theorem fitBdry_extreme_top_shape {c : CaseIICtx} {j : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (single : c.Ks.length=1)
    (hj : 3≤j) (large : w.w_star+2≤countGe w.b' 2) :
    ∃ A B : List ℕ, ∃ _m : (A,B)∈c.F, 1≤countGe A 2 ∧ countGe A j=0 ∧
      1≤countGe B (c.D+3-j) ∧ A.length≤w.w_star ∧
      countGe A 2 ≤ countGe w.a' 2 + (w.w_star-w.a'.length) := by
  obtain ⟨A,B,m,ha,hb,eq,_⟩ := top.hex_top
  have a := (c.hF_val _ m).1
  have b := (c.hF_val _ m).2
  have ah := (getElem_ge_iff_lt_countGe a.2.2 (isValidSeq_length_pos a) 2).mp ha
  have bh := (getElem_ge_iff_lt_countGe b.2.2 (isValidSeq_length_pos b) 2).mp hb
  have red := fitBdry_extreme_source_separation top w o single hj large m bh
  have rh : A[0]'(isValidSeq_length_pos a)<j := by
    by_contra! hi
    have h := (getElem_ge_iff_lt_countGe a.2.2 (isValidSeq_length_pos a) j).mp hi
    exact Nat.not_lt_zero _ (red ▸ h)
  have bc : c.D+3-j ≤ B[0]'(isValidSeq_length_pos b) := by
    linarith only [rh,eq,Nat.sub_add_cancel (show j ≤ c.D+3 from w.hh_bounds.2.trans (Nat.le_add_right ..))]
  have maxcut := fitBdry_open_anchor_cutoff w top o
  rw [fitBdry_single_boundary_zero top w single,Nat.add_zero] at maxcut
  have bgt := (getElem_ge_iff_lt_countGe b.2.2 (isValidSeq_length_pos b) (c.D+3-j)).mp bc
  have bj : j ≤ B[0]'(isValidSeq_length_pos b) := by
    linarith only [bc,maxcut,Nat.sub_add_cancel (show j ≤ c.D+3 from w.hh_bounds.2.trans (Nat.le_add_right ..))]
  have blue := (getElem_ge_iff_lt_countGe b.2.2 (isValidSeq_length_pos b) j).mp bj
  obtain ⟨z₁,z₂⟩ := fitBdry_single_rest_zero w single
  have len := fitBdry_source_high_blue_length w top.hk0 o.hu1 m (z₂ ▸ blue)
  have bound := fitBdry_source_high_blue_counts w top.hk0 o.hu1 m (z₂ ▸ blue) 2
  rw [z₁,Nat.zero_add] at len
  rw [z₁,Nat.add_zero] at bound
  exact ⟨A,B,m,ah,red,bgt,len,bound⟩

/-- If the red sequence has at least as many one-stars as the blue sequence,
one overflowing component already bounds every interior original cell. -/
theorem fitBdry_mixed_bound_of_one_stars {c : CaseIICtx} {j : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (single : c.Ks.length=1)
    (ones : c.m.length-countGe c.m 2 ≤ c.n.length-countGe c.n 2) :
    countGe c.n 2+countGe c.m 2 ≤ c.d+c.Δ+1 := by
  by_contra! mixed
  obtain ⟨fit,large⟩ := fitBdry_mixed_count_bounds top w o mixed
  obtain ⟨r,b⟩ := fitBdry_single_rest_zero w single
  have red : w.a'=w.a := by change w.a.drop w.W₁=w.a; rw [r,List.drop_zero]
  rw [red] at fit large
  have blue : countGe w.b' 2 ≤ countGe w.b 2 := by
    change countGe (w.b.drop _) 2 ≤ _
    rw [ns_countGe_drop_antitone w.hb.2.2]
    exact Nat.sub_le ..
  have eb := mul_countGe_le_excessSum w.hb (by decide : 2≤2)
  simp only [Nat.reduceSub,Nat.one_mul] at eb
  have long := ((fitBdry_source_matching_obstruction top w.hmem).1).resolve_left (by omega)
  obtain ⟨_,_,aw,bw⟩ := fitBdry_k0_witness_shift w top.hk0
  have sameB := ones_after_drop c.hm bw (by omega : 1≤countGe w.b 2)
  have redLong {A B : List ℕ} (src : (A,B) ∈ c.F) (two : 1≤countGe A 2) :
      countGe w.b 2 < A.length := by
    obtain ⟨_,_,aa,_⟩ := fitBdry_source_drops top.hk0 src
    have sameA := ones_after_drop c.hn aa two
    omega
  have zero : countGe w.a 2=0 := by
    by_contra nz
    have := redLong w.hmem (Nat.pos_of_ne_zero nz)
    omega
  rw [zero,Nat.zero_add] at large
  obtain ⟨A,B,src,two,short⟩ :
      ∃ A B : List ℕ, (A,B)∈c.F ∧ 1≤countGe A 2 ∧ A.length≤w.w_star := by
    by_cases hj : 3≤j
    · obtain ⟨A,B,src,two,_,_,len,_⟩ := fitBdry_extreme_top_shape top w o single hj large
      exact ⟨A,B,src,two,len⟩
    obtain ⟨A,B,src,ha,hb,_,_⟩ := top.hex_top
    have va := (c.hF_val _ src).1
    have vb := (c.hF_val _ src).2
    have ja : j=2 := by have := w.hh_bounds.1; omega
    have pa := (getElem_ge_iff_lt_countGe va.2.2 (isValidSeq_length_pos va) 2).mp ha
    have pb := (getElem_ge_iff_lt_countGe vb.2.2 (isValidSeq_length_pos vb) 2).mp hb
    have hpos : w.W₂<countGe B j := by rw [b,ja]; exact pb
    have len := fitBdry_source_high_blue_length w top.hk0 o.hu1 src hpos
    exact ⟨A,B,src,pa,by simpa only [r,Nat.zero_add] using len⟩
  have := redLong src two
  omega

/-- The low-degree comparison holds at every one-component violation when
the red one-star pool is at least as large as the blue one. -/
theorem fitBdry_single_violation_low {c : CaseIICtx} {j h : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (z : FitBdryViolatingSlice w h)
    (single : c.Ks.length=1) (ones : c.m.length-countGe c.m 2 ≤ c.n.length-countGe c.n 2) :
    c.n.length-countGe c.n h < c.m.length-countGe c.m h :=
  fitBdry_match_violation_low_counts top.hk0 w
    (by linarith only [o.hfitA,w.hK_card,Nat.zero_le (excessSum w.a')])
    ((by decide : 1≤2).trans (mem_Icc.mp z.hh).1)
    (.inr (fitBdry_mixed_bound_of_one_stars top w o single ones)) z.hgt

theorem fitBdry_extreme_flat_close {c : CaseIICtx} {j : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (single : c.Ks.length=1)
    (hj : 3≤j) (large : w.w_star+2≤countGe w.b' 2) (flat : w.a'.length=w.w_star) : c.Goal := by
  obtain ⟨A,_,_,nz,_,_,_,bound⟩ := fitBdry_extreme_top_shape top w o single hj large
  have e := fitBdry_Ea_lt_c w o.hu1 o.hfitA o.hnotZO
  have x : countGe w.a' 2 ≤ excessSum w.a' := by
    simpa only [Nat.reduceSub,Nat.one_mul] using mul_countGe_le_excessSum w.ha' (by decide : 2≤2)
  rw [flat] at e bound
  exfalso
  omega

private lemma extreme_top_count {c : CaseIICtx} {j : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (single : c.Ks.length=1)
    {A B : List ℕ} (m : (A,B)∈c.F) (tall : 1 ≤ countGe B j) (len : A.length ≤ w.w_star) :
    2 + c.X.card ≤ countGe B j := by
  obtain ⟨i,hi,ai,bi⟩ := fitBdry_k0_witness_shift w top.hk0
  obtain ⟨t,ht,at',bt⟩ := fitBdry_source_drops top.hk0 m
  obtain ⟨zeroA,zeroB⟩ := fitBdry_single_rest_zero w single
  have a : w.a'=c.n.drop i := by
    change w.a.drop w.W₁ = _
    rw [zeroA, List.drop_zero, ai]
  have b : w.b'=c.m.drop ((c.d-i)+c.X.card) := by
    change w.b.drop (w.W₂+c.X.card) = _
    rw [zeroB, Nat.zero_add, bi, List.drop_drop]
  have eqA {L : List ℕ} {t : ℕ} (eq : L=c.n.drop t) (pos : 1≤L.length) :
      L.length+t=c.n.length := by
    rw [eq, List.length_drop] at pos ⊢
    exact Nat.sub_add_cancel (by omega)
  have eqB {L : List ℕ} {t : ℕ} (eq : L=c.m.drop t) (pos : 1≤countGe L j) :
      countGe L j+t=countGe c.m j := by
    rw [eq, ns_countGe_drop_antitone c.hm.2.2] at pos ⊢
    exact Nat.sub_add_cancel (by omega)
  have vj : w.v=j := by linarith only [o.hu1,w.huv]
  have yj := w.hyv_lo.trans_eq (congrArg (countGe w.b') vj)
  have width := w.hWh
  change layerW c.F j=(w.W₁+w.W₂+c.X.card)+(countGe w.a' w.u+countGe w.b' w.v-1) at width
  rw [o.hu1,vj,countGe_one_eq_length w.ha'] at width
  have mass : w.W₁+w.w_star+w.W₂+c.X.card=c.Δ := w.hsumΔ
  have trapped := (mem_trappedLayers_iff.mp w.hhT).2
  have pos := isValidSeq_length_pos w.ha'
  have needed : w.w_star+2 ≤ w.a'.length+countGe w.b' j := by
    linarith only [width,mass,trapped,Nat.zero_le (layerW c.F' j),
      Nat.sub_add_cancel (pos.trans (Nat.le_add_right w.a'.length (countGe w.b' j)))]
  linarith only [eqA a pos, eqA at' (isValidSeq_length_pos (c.hF_val _ m).1),
    eqB bt tall, eqB b ((by decide : 1≤2).trans yj), needed, len,
    Nat.sub_add_cancel (c.hS i hi), Nat.sub_add_cancel (c.hS t ht)]

private lemma refined_charge {c : CaseIICtx} (top : CaseIITopData c)
    {A B : List ℕ} (m : (A,B)∈c.F) {j L X : ℕ}
    (many : 2+X ≤ countGe B j) (one : 1 ≤ countGe B L) (high : j ≤ L) :
    ∃ k, k < A.length ∧ 1+2*((L-1)/2)+2*((j-1)/2)*(1+X) ≤ k-k/c.D := by
  classical
  have val := (c.hF_val _ m).2
  let i : Fin B.length := ⟨0, isValidSeq_length_pos val⟩
  have first : L ≤ B[i] := (getElem_ge_iff_lt_countGe val.2.2 i.isLt L).mpr one
  let H := (univ : Finset (Fin B.length)).filter (fun x => j ≤ B[x])
  have mem : i ∈ H := mem_filter.mpr ⟨mem_univ _, high.trans first⟩
  have pop : H.card=countGe B j := (countGe_eq_card_fin B j).symm
  let v := fun x : Fin B.length => (B[x]-1)/2
  have charge : (H.erase i).card*((j-1)/2) ≤ ∑ x ∈ H.erase i, v x := by
    rw [← Nat.nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro x hx
    exact Nat.div_le_div_right (Nat.sub_le_sub_right (mem_filter.mp (mem_of_mem_erase hx)).2 1)
  have first_charge : (L-1)/2 ≤ v i := Nat.div_le_div_right (Nat.sub_le_sub_right first 1)
  have all := sum_le_sum_of_subset (f := v) (subset_univ H)
  have erase := sum_erase_add H v mem
  have size : (1+X)*((j-1)/2) ≤ (H.erase i).card*((j-1)/2) := by
    apply Nat.mul_le_mul_right
    rw [card_erase_of_mem mem, pop]
    omega
  have sums : (L-1)/2 + ((j-1)/2)*(1+X) ≤ ∑ x, v x := by
    rw [Nat.mul_comm ((j-1)/2)]
    linarith only [charge,first_charge,all,erase,size]
  obtain ⟨k,ks,cpw⟩ := fitBdry_source_parity_charge_index top m
  change 1+2*(∑ x, v x) ≤ k-k/c.D at cpw
  refine ⟨k,ks,?_⟩
  calc
    1+2*((L-1)/2)+2*((j-1)/2)*(1+X) = 1+2*((L-1)/2+((j-1)/2)*(1+X)) := by ring
    _ ≤ k-k/c.D := by linarith only [sums,cpw]

/-- At the genuine top the first blue star reaches degree `D+3-j` and at least
`1+|X|` further stars reach `j`. Charging their excess in pairs forces a lower
bound on the half-size of the single distinguished component. -/
theorem fitBdry_extreme_single_size {c : CaseIICtx} {j : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (single : c.Ks.length=1)
    (hj : 3≤j) (large : w.w_star+2≤countGe w.b' 2) :
    c.D+3+2*((j-1)/2)*c.X.card ≤ w.w_star := by
  obtain ⟨A,B,m,_,_,one,len,_⟩ := fitBdry_extreme_top_shape top w o single hj large
  have cut := fitBdry_open_anchor_cutoff w top o
  have b := fitBdry_single_boundary_zero top w single
  rw [b, Nat.add_zero] at cut
  have above : j ≤ c.D+3-j := by omega
  have two := extreme_top_count top w o single m (one.trans (countGe_antitone_nat B above)) len
  obtain ⟨k,ks,charge⟩ := refined_charge top m two one above
  have parity := (c.hK_bounds w.hK).2.1
  change (c.D-w.b_star)%2=0 at parity
  rw [b, Nat.sub_zero] at parity
  have top_charge : 2*((c.D+3-j-1)/2)+2*((j-1)/2)=c.D := by omega
  have total : c.D+1+2*((j-1)/2)*c.X.card ≤ k-k/c.D := by
    rw [Nat.mul_add,Nat.mul_one] at charge
    linarith only [charge,top_charge]
  have kd : c.D ≤ k := by
    linarith only [total, Nat.sub_le k (k/c.D), Nat.zero_le (2*((j-1)/2)*c.X.card)]
  have dpos : 0 < c.D := (by decide : 0<5).trans_le c.hD5
  have kd1 : 1 ≤ k/c.D := (Nat.le_div_iff_mul_le dpos).mpr (by simpa only [Nat.one_mul] using kd)
  have out := Nat.sub_add_cancel (Nat.div_le_self k c.D)
  linarith only [total,kd1,out,ks,len]

end Erdos561
