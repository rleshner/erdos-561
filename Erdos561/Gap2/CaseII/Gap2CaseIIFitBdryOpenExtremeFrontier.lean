module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenMatchingExtremeTail

public section

open Finset
namespace Erdos561

/-- A shift retaining an h-star in red and a two-star in blue retains the
maximizing red endpoint after extraction, and gives a zero-offset certificate. -/
private lemma supported_prefix {c : CaseIICtx} {j h : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (single : c.Ks.length=1)
    (hj : 3≤j) (large : w.w_star+2≤countGe w.b' 2)
    (packing : countGe w.a' 2+2≤countGe w.b' j)
    (h2 : 2≤h) (source : ∃ t∈c.S,t<countGe c.n h ∧ c.d-t<countGe c.m 2) :
    layerW c.F h≤c.Δ+layerW c.F' h ∧
    (3≤h → layerW c.F h≤c.Δ+tauAB c.H (h-1) 0) := by
  obtain ⟨t,ht,red,blue⟩ := source
  have short : w.a'.length ≤ w.w_star := by
    linarith only [o.hfitA,w.hK_card,Nat.zero_le (excessSum w.a')]
  obtain ⟨za,zb⟩ := fitBdry_single_rest_zero w single
  have mass : w.w_star+c.X.card=c.Δ := by
    have a := w.hsumΔ
    change w.W₁+w.w_star+w.W₂+c.X.card=c.Δ at a
    simpa only [za,zb,Nat.zero_add,Nat.add_zero] using a
  have aa : w.a'=w.a := by change w.a.drop w.W₁=_; rw [za,List.drop_zero]
  have bb : w.b'=w.b.drop c.X.card := by change w.b.drop (w.W₂+c.X.card)=_; rw [zb,Nat.zero_add]
  rw [aa] at packing short
  rw [bb,ns_countGe_drop_antitone w.hb.2.2] at large packing
  have y3 := countGe_antitone_nat w.b hj
  have charge := fitBdry_count_two_layers w.b (by decide : 2≤3)
  change countGe w.b 2+1*countGe w.b 3 ≤ excessSum w.b at charge
  rw [Nat.one_mul] at charge
  have long := ((fitBdry_source_matching_obstruction top w.hmem).1).resolve_left
    (show ¬excessSum w.b < w.a.length by omega)
  obtain ⟨i,hi,ai,bi⟩ := fitBdry_k0_witness_shift w top.hk0
  have ai2 : countGe c.n 2 ≤ countGe w.a 2+i := by
    rw [ai,ns_countGe_drop_antitone c.hn.2.2]; omega
  have bi2 : countGe w.b 2+(c.d-i)=countGe c.m 2 := by
    rw [bi,ns_countGe_drop_antitone c.hm.2.2] at large ⊢
    omega
  have blen : w.b.length+(c.d-i)=c.m.length := by
    have pos := isValidSeq_length_pos w.hb
    rw [bi,List.length_drop] at pos ⊢
    omega
  have td := c.hS t ht
  have id := c.hS i hi
  have kill (u : ℕ) (u2 : 2≤u) : countGe c.n u+countGe c.m 2 ≤ countGe c.n h+c.m.length := by
    have n2 := countGe_antitone_nat c.n u2
    omega
  have keep : c.d+c.Δ-t<c.m.length := by omega
  have rt : t∈c.S' := by simpa only [za,Nat.add_zero] using fitBdry_shift_mem_S' w ht
  have mr := shiftFam_mem_of_positive_counts c.hn c.hm top.hk0 rt red ((countGe_one_eq_length c.hm).symm ▸ keep)
  have val := c.hF'_val _ mr
  have red' : 1≤countGe (c.n.drop t) h := by rw [ns_countGe_drop_antitone c.hn.2.2]; omega
  have tau := arrows_starForest_v1_le_tauAB val.1 val.2 (c.hH_arr _ mr)
    (show 2≤h by omega) red' (isValidSeq_length_pos val.2)
  change countGe (c.n.drop t) h+(c.m.drop (c.d+c.Δ-t)).length-1 ≤ tauAB c.H (h-1) 0 at tau
  rw [ns_countGe_drop_antitone c.hn.2.2,List.length_drop] at tau
  have pureBlue (h3 : 3≤h) : c.n.length+countGe c.m h ≤ countGe c.n h+c.m.length := by
    have an := isValidSeq_length_pos w.ha
    have al := congrArg List.length ai
    rw [List.length_drop] at al
    have bh : countGe c.m h ≤ countGe w.b 3+(c.d-i) := by
      have bh3 := countGe_antitone_nat c.m h3
      rw [bi,ns_countGe_drop_antitone c.hm.2.2]
      omega
    omega
  have residual := layerW_shiftFam_ge_of_UV (k := c.k) c.hn c.hm c.hS' rt
    (show 1≤h by omega) (show 1≤h by omega) (by decide : 1≤1)
    (by rw [top.hk0,Nat.add_zero]) red ((countGe_one_eq_length c.hm).symm ▸ keep)
  change countGe c.n h+countGe c.m 1-(c.d+c.Δ)-1 ≤ layerW c.F' h at residual
  rw [countGe_one_eq_length c.hm] at residual
  have alt (two : h=2) : countGe c.n 1+countGe c.m 2-(c.d+c.Δ)-1 ≤ layerW c.F' h := by
    subst h
    have ar : i < countGe c.n 1 := by
      have pos := isValidSeq_length_pos w.ha
      rw [ai,List.length_drop] at pos
      rw [countGe_one_eq_length c.hn]
      omega
    have ri : i∈c.S' := by simpa only [za,Nat.add_zero] using fitBdry_shift_mem_S' w hi
    exact layerW_shiftFam_ge_of_UV c.hn c.hm c.hS' ri (by decide) (by decide) (by decide)
      (by rw [top.hk0]) ar (by omega)
  by_cases free : layerW c.F h≤c.Δ
  · exact ⟨free.trans (Nat.le_add_right ..),fun _ => free.trans (Nat.le_add_right ..)⟩
  obtain ⟨_,_,U,V,u,v,eq,_,_,width⟩ := layerW_shiftFam_achieved_UV c.hn c.hm c.hS
    (show 1≤h by omega) (show 1≤layerW c.F h by omega)
  change layerW c.F h = countGe c.n U+countGe c.m V-c.d-1 at width
  rw [top.hk0,Nat.add_zero] at eq
  by_cases first : h=2 ∧ U=1
  · rw [first.2,show V=2 by have := first.1; omega] at width
    have bound := alt first.1
    exact ⟨by omega,fun impossible => by have := first.1; omega⟩
  have fin : layerW c.F h+c.d+1≤countGe c.n h+c.m.length := by
    by_cases v1 : V=1
    · rw [v1,show U=h by omega,countGe_one_eq_length c.hm] at width
      omega
    by_cases u1 : U=1
    · rw [u1,show V=h by omega,countGe_one_eq_length c.hn] at width
      have bound := pureBlue (by omega)
      omega
    by_cases vtwo : V=2
    · have cmp := kill U (by omega)
      rw [vtwo] at width
      omega
    have n2 := countGe_antitone_nat c.n (show 2≤U by omega)
    have m3 := countGe_antitone_nat c.m (show 3≤V by omega)
    have small := fitBdry_single_raw_capacity top w o single
    omega
  exact ⟨by omega,fun _ => by omega⟩

/-- A non-covered departure from the blue endpoint uses the split (h−1,2)
at an actual source shift. -/
theorem fitBdry_extreme_mixed_source {c : CaseIICtx} {j h : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (single : c.Ks.length=1)
    (hno : ∀ k ∈ c.T, ¬IsZOCovered c k → ∀ v : TrappedWitness c k, v.v ≠ 1)
    (hh : h ∈ Icc 2 c.D) (hn : ¬IsZOCovered c h)
    (mixed : ¬layerW c.F h+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' h-1)) :
    layerW c.F h+c.d+1 ≤ countGe c.n (h-1)+countGe c.m 2 ∧
    ∃ t ∈ c.S, t<countGe c.n (h-1) ∧ c.d-t<countGe c.m 2 := by
  have high : c.Δ < layerW c.F h := by
    by_contra! le
    exact hn ⟨0,h-1,Nat.zero_add _,Or.inl rfl,le.trans (Nat.le_add_right ..)⟩
  obtain ⟨U,V,hu,hv,eq,bnd,raw,src⟩ := fitBdry_nonZO_uv_with_source top.hk0 w hno hh hn
  have u2 : 2≤U := by
    by_contra! small
    rw [show U=1 by omega,show V=h by omega,countGe_one_eq_length w.ha'] at bnd
    exact mixed bnd
  have vtwo : V=2 := by
    by_contra ne
    have ac := countGe_antitone_nat c.n u2
    have bc := countGe_antitone_nat c.m (show 3≤V by omega)
    linarith only [ac,bc,raw,high,fitBdry_single_raw_capacity top w o single]
  have ue : U=h-1 := by omega
  rw [ue,vtwo] at raw src
  exact ⟨raw,src⟩

/-- At an extreme blue singleton violation the largest red degree which can
coexist with a blue two-star in any source shift is exactly one below the slice. -/
theorem fitBdry_extreme_mixed_frontier {c : CaseIICtx} {j h : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (single : c.Ks.length=1)
    (hj : 3≤j) (large : w.w_star+2≤countGe w.b' 2)
    (packing : countGe w.a' 2+2≤countGe w.b' j)
    (hno : ∀ k ∈ c.T, ¬IsZOCovered c k → ∀ v : TrappedWitness c k, v.v ≠ 1)
    (hh : h ∈ Icc 2 c.D) (hn : ¬IsZOCovered c h)
    (mixed : ¬layerW c.F h+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' h-1)) :
    (∃ t ∈ c.S, t<countGe c.n (h-1) ∧ c.d-t<countGe c.m 2) ∧
    ¬∃ t ∈ c.S, t<countGe c.n h ∧ c.d-t<countGe c.m 2 := by
  obtain ⟨_,src⟩ := fitBdry_extreme_mixed_source top w o single hno hh hn mixed
  have h3 : 3≤h := by
    by_contra! low
    have two : h=2 := by have := (mem_Icc.mp hh).1; omega
    have trigger : gap2Q w.w_star w.b_star 2<countGe w.b' 2 := by
      rw [fitBdry_single_boundary_zero top w single,gap2Q,Nat.add_zero]
      omega
    exact hn (two ▸ fitBdry_y2_gt_q2_ZO2 top w hno trigger)
  refine ⟨src,?_⟩
  intro support
  have covered := supported_prefix top w o single hj large packing (mem_Icc.mp hh).1 support
  exact hn ⟨h-1,0,Nat.add_zero _,Or.inr (Or.inl rfl),covered.2 h3⟩

private lemma violating_mixed {c : CaseIICtx} {j r : ℕ} (w : TrappedWitness c j)
    (o : FitBdryOneFitOverflow w) (z : FitBdryViolatingSlice w r) :
    ¬layerW c.F r+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' r-1) := by
  have hs : w.a'.length ≤ w.w_star := by linarith only [o.hfitA,w.hK_card,Nat.zero_le (excessSum w.a')]
  have hp := isValidSeq_length_pos w.ha'
  have hz := z.hgt
  omega

/-- Two non-covered departures from the blue endpoint must have the same height. -/
theorem fitBdry_extreme_unique_mixed {c : CaseIICtx} {j r : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (single : c.Ks.length=1)
    (hj : 3≤j) (large : w.w_star+2≤countGe w.b' 2)
    (packing : countGe w.a' 2+2≤countGe w.b' j)
    (hno : ∀ k ∈ c.T, ¬IsZOCovered c k → ∀ v : TrappedWitness c k, v.v ≠ 1)
    (z : FitBdryViolatingSlice w r) {h : ℕ} (hh : h∈Icc 2 c.D) (hn : ¬IsZOCovered c h)
    (different : h≠r) : layerW c.F h+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' h-1) := by
  by_contra absent
  obtain ⟨left,noLeft⟩ := fitBdry_extreme_mixed_frontier top w o single hj large packing hno hh hn absent
  obtain ⟨right,noRight⟩ := fitBdry_extreme_mixed_frontier top w o single hj large packing hno z.hh z.hnotZO (violating_mixed w o z)
  have mono {u v : ℕ} (uv : u≤v) :
      (∃ t∈c.S,t<countGe c.n v ∧ c.d-t<countGe c.m 2) →
      (∃ t∈c.S,t<countGe c.n u ∧ c.d-t<countGe c.m 2) := by
    rintro ⟨t,ht,ar,bl⟩
    exact ⟨t,ht,ar.trans_le (countGe_antitone_nat c.n uv),bl⟩
  rcases lt_or_gt_of_ne different with less|more
  · exact noLeft (mono (by omega : h≤r-1) right)
  · exact noRight (mono (by omega : r≤h-1) left)

/-- Every layer strictly before the exceptional slice is retained by extraction. -/
theorem fitBdry_extreme_prefix_before {c : CaseIICtx} {j r : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (single : c.Ks.length=1)
    (hj : 3≤j) (large : w.w_star+2≤countGe w.b' 2)
    (packing : countGe w.a' 2+2≤countGe w.b' j)
    (hno : ∀ k ∈ c.T, ¬IsZOCovered c k → ∀ v : TrappedWitness c k, v.v ≠ 1)
    (z : FitBdryViolatingSlice w r) {h : ℕ} (pos : 1≤h) (below : h<r) :
    layerW c.F h ≤ c.Δ+layerW c.F' h ∧
      (3≤h → layerW c.F h ≤ c.Δ+tauAB c.H (h-1) 0) := by
  by_cases one : h=1
  · subst h
    exact ⟨c.h1_untrapped,fun small => by omega⟩
  obtain ⟨⟨t,ht,red,blue⟩,_⟩ := fitBdry_extreme_mixed_frontier top w o single hj large packing
    hno z.hh z.hnotZO (violating_mixed w o z)
  exact supported_prefix top w o single hj large packing (by omega)
    ⟨t,ht,red.trans_le (countGe_antitone_nat c.n (by omega : h≤r-1)),blue⟩

end Erdos561
