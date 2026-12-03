module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenMatchingExtreme

public section

open Finset

namespace Erdos561

private lemma mixed_capacity {c : CaseIICtx} {j : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (single : c.Ks.length=1) :
    countGe w.a' 2+countGe w.b' 3 ≤ w.w_star := by
  have hs : w.a'.length ≤ w.w_star := by linarith only [o.hfitA,w.hK_card,Nat.zero_le (excessSum w.a')]
  have hx : countGe w.a' 2 ≤ excessSum w.a' := by
    simpa only [Nat.reduceSub,Nat.one_mul] using mul_countGe_le_excessSum w.ha' (by decide : 2≤2)
  have cap := fitBdry_source_parity_count top w.hmem 3
  change 2+2*countGe w.b 3 ≤ w.a.length at cap
  have zero := (fitBdry_single_rest_zero w single).1
  have eq : w.a'=w.a := by change w.a.drop w.W₁=_; rw [zero,List.drop_zero]
  have blue : countGe w.b' 3 ≤ countGe w.b 3 := by
    change countGe (w.b.drop _) 3 ≤ _
    rw [ns_countGe_drop_antitone w.hb.2.2]
    exact Nat.sub_le .. 
  rw [← eq] at cap
  linarith only [cap,blue,Nat.zero_le (countGe w.b 3),hx,fitBdry_Ea_lt_c w o.hu1 o.hfitA o.hnotZO,
    Nat.sub_add_cancel (Nat.le_succ_of_le hs)]

lemma fitBdry_single_raw_capacity {c : CaseIICtx} {j : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (single : c.Ks.length=1) :
    countGe c.n 2+countGe c.m 3 ≤ c.d+c.Δ := by
  obtain ⟨i,hi,aa,bb⟩ := fitBdry_k0_witness_shift w top.hk0
  have a : countGe w.a' 2=countGe c.n 2-(i+w.W₁) := by
    change countGe (w.a.drop _) 2=_
    rw [aa,List.drop_drop,ns_countGe_drop_antitone c.hn.2.2]
  have b : countGe w.b' 3=countGe c.m 3-((c.d-i)+(w.W₂+c.X.card)) := by
    change countGe (w.b.drop _) 3=_
    rw [bb,List.drop_drop,ns_countGe_drop_antitone c.hm.2.2]
  have sub (x y : ℕ) : x ≤ x-y+y := by omega
  have mass : w.W₁+w.w_star+w.W₂+c.X.card=c.Δ := w.hsumΔ
  linarith only [a,b,sub (countGe c.n 2) (i+w.W₁),sub (countGe c.m 3) ((c.d-i)+(w.W₂+c.X.card)),
    mass,Nat.sub_add_cancel (c.hS i hi),mixed_capacity top w o single]

lemma shiftFam_mem_of_positive_counts {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
    {d t U V k : ℕ} {S : Finset ℕ} (hk : k=0) (ht : t∈S) (a : t<countGe n U) (b : d-t<countGe m V) :
    (n.drop t,m.drop (d-t))∈shiftFam n m d S k := by
  subst k
  have ne {l : List ℕ} {i u : ℕ} (v : i<countGe l u) : l.drop i ≠ [] := by
    intro nil
    have e := congrArg List.length nil
    rw [List.length_drop,List.length_nil] at e
    have bound : countGe l u≤l.length := List.length_filter_le ..
    omega
  exact mem_shiftFam_iff.mpr ⟨⟨ne a,ne b⟩,t,ht,0,le_rfl,
    (dropSeqIter_zero (fun y hy => hn.2.1 y (List.mem_of_mem_drop hy))).symm,
    (dropSeqIter_zero (fun y hy => hm.2.1 y (List.mem_of_mem_drop hy))).symm⟩

private lemma residual_head_separation {c : CaseIICtx} {j : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (single : c.Ks.length=1)
    (hj : 3≤j) (large : w.w_star+2≤countGe w.b' 2) {t : ℕ} (ht : t∈c.S')
    (a : t<countGe c.n j) (b : c.d+c.Δ-t<countGe c.m 2) : False := by
  obtain ⟨i,hi,z,hz,rfl⟩ := mem_finsetAdd_iff.mp ht
  have zle : z≤c.Δ := achievableSet_le_delta c.hnd hz
  have ile := c.hS i hi
  have ai : i<countGe c.n j := (Nat.le_add_right ..).trans_lt a
  have bi : c.d-i<countGe c.m 2 := by omega
  have mem : (c.n.drop i,c.m.drop (c.d-i))∈c.F := shiftFam_mem_of_positive_counts c.hn c.hm top.hk0 hi ai bi
  have blue : 1≤countGe (c.m.drop (c.d-i)) 2 := by rw [ns_countGe_drop_antitone c.hm.2.2]; omega
  have no := fitBdry_extreme_source_separation top w o single hj large mem blue
  rw [ns_countGe_drop_antitone c.hn.2.2] at no
  omega

private lemma outside_covered {c : CaseIICtx} {j h : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (single : c.Ks.length=1)
    (hj : 3≤j) (large : w.w_star+2≤countGe w.b' 2) (above : j<h)
    (hh : h ∈ Icc 2 c.D) (out : h∉c.T) : IsZOCovered c h := by
  have le : layerW c.F h ≤ c.Δ+layerW c.F' h :=
    Nat.le_of_not_gt (fun gt => out (mem_trappedLayers_iff.mpr ⟨hh,gt⟩))
  by_cases pos : 1≤layerW c.F' h
  swap
  · rw [Nat.eq_zero_of_not_pos pos,Nat.add_zero] at le
    exact ⟨0,h-1,Nat.zero_add _,Or.inl rfl,le.trans (Nat.le_add_right ..)⟩
  have hh2 := (mem_Icc.mp hh).1
  obtain ⟨t,ht,U,V,u,v,eq,ar,br,width⟩ := layerW_shiftFam_achieved_UV c.hn c.hm c.hS'
    ((by decide : 1≤2).trans hh2) pos
  rw [top.hk0,Nat.add_zero] at eq
  have mem : (c.n.drop t,c.m.drop (c.d+c.Δ-t)) ∈ c.F' := shiftFam_mem_of_positive_counts c.hn c.hm top.hk0 ht ar br
  have va := (c.hF'_val _ mem).1
  have vb := (c.hF'_val _ mem).2
  let A := c.n.drop t
  let B := c.m.drop (c.d+c.Δ-t)
  have a : 1 ≤ countGe A U := by dsimp only [A]; rw [ns_countGe_drop_antitone c.hn.2.2]; omega
  have b : 1 ≤ countGe B V := by dsimp only [B]; rw [ns_countGe_drop_antitone c.hm.2.2]; omega
  have same : layerW c.F' h=countGe A U+countGe B V-1 := by
    change layerW c.F' h=_ at width
    dsimp only [A,B]
    rw [width,ns_countGe_drop_antitone c.hn.2.2,ns_countGe_drop_antitone c.hm.2.2]
    have rt := c.hS' t ht
    omega
  by_cases pu : U=1
  · have vh : V=h := by omega
    rw [pu,vh,countGe_one_eq_length va] at same
    have tau := arrows_starForest_v1_le_tauAB vb va (arrows_symm (c.hH_arr _ mem)) hh2 (vh ▸ b) (isValidSeq_length_pos va)
    rw [Nat.add_comm] at tau
    exact ⟨h-1,0,Nat.add_zero _,Or.inr (Or.inl rfl),by linarith only [tau,same,le]⟩
  by_cases pv : V=1
  · have uh : U=h := by omega
    rw [pv,uh,countGe_one_eq_length vb] at same
    have tau := arrows_starForest_v1_le_tauAB va vb (c.hH_arr _ mem) hh2 (uh ▸ a) (isValidSeq_length_pos vb)
    exact ⟨h-1,0,Nat.add_zero _,Or.inr (Or.inl rfl),by linarith only [tau,same,le]⟩
  have v2 : V=2 := by
    by_contra ne
    have a2 := ar.trans_le (countGe_antitone_nat c.n (show 2≤U by omega))
    have b3 := br.trans_le (countGe_antitone_nat c.m (show 3≤V by omega))
    have cap := fitBdry_single_raw_capacity top w o single
    linarith only [a2,b3,cap,Nat.sub_add_cancel (c.hS' t ht)]
  exact False.elim (residual_head_separation top w o single hj large ht
    (ar.trans_le (countGe_antitone_nat c.n (show j≤U by omega))) (v2 ▸ br))

/-- Above the blue anchor, a non-covered layer must be trapped and purely blue. -/
theorem fitBdry_extreme_above_pure {c : CaseIICtx} {j h : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (single : c.Ks.length=1)
    (hj : 3≤j) (large : w.w_star+2≤countGe w.b' 2)
    (hno : ∀ k ∈ c.T, ¬IsZOCovered c k → ∀ v : TrappedWitness c k, v.v ≠ 1)
    (above : j<h) (hh : h∈Icc 2 c.D) (hn : ¬IsZOCovered c h) :
    layerW c.F h+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' h-1) := by
  have trapped : h∈c.T := Classical.byContradiction (fun out =>
    hn (outside_covered top w o single hj large above hh out))
  let z := c.witness_of_mem_T trapped
  have v2 : 2≤z.v := lt_of_le_of_ne z.hv1 (Ne.symm (hno h trapped hn z))
  have compare := fitBdry_open_multi_compare_witness w z top.hk0
  have pure : z.u=1 := by
    by_contra ne
    have u2 : 2≤z.u := lt_of_le_of_ne z.hu1 (Ne.symm ne)
    have v : z.v=2 := by
      by_contra oth
      have cap := mixed_capacity top w o single
      have ua := countGe_antitone_nat w.a' u2
      have vb := countGe_antitone_nat w.b' (show 3≤z.v by omega)
      have positive : c.Δ<layerW c.F h := Nat.lt_of_not_ge (fun sm =>
        hn ⟨0,h-1,Nat.zero_add _,Or.inl rfl,sm.trans (Nat.le_add_right ..)⟩)
      linarith only [cap,ua,vb,compare,positive,Nat.sub_le (countGe w.a' z.u+countGe w.b' z.v) 1]
    have uj : j≤z.u := by have eq := z.huv; omega
    have red : 1 ≤ countGe z.a z.u := by
      have hp := z.hxu_lo
      change c.X.card+2 ≤ countGe (z.a.drop z.W₁) z.u at hp
      rw [ns_countGe_drop_antitone z.ha.2.2] at hp
      omega
    have blue : 1 ≤ countGe z.b 2 := by
      have hp := z.hyv_lo
      change 2 ≤ countGe (z.b.drop _) z.v at hp
      rw [v,ns_countGe_drop_antitone z.hb.2.2] at hp
      omega
    have no := fitBdry_extreme_source_separation top w o single hj large z.hmem blue
    exact Nat.not_lt_zero _ (no ▸ (red.trans (countGe_antitone_nat z.a uj)))
  have vh : z.v=h := by linarith only [pure,z.huv]
  rw [pure,vh,countGe_one_eq_length w.ha'] at compare
  exact compare

/-- The only possible violating slices in the extreme one-component case occur
strictly between height two and the blue anchor. -/
theorem fitBdry_extreme_slice_before {c : CaseIICtx} {j h : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (single : c.Ks.length=1)
    (hj : 3≤j) (large : w.w_star+2≤countGe w.b' 2)
    (hno : ∀ k ∈ c.T, ¬IsZOCovered c k → ∀ v : TrappedWitness c k, v.v ≠ 1)
    (z : FitBdryViolatingSlice w h) : 3≤h ∧ h<j := by
  have hit : gap2Q w.w_star w.b_star 2 < countGe w.b' 2 := by
    rw [fitBdry_single_boundary_zero top w single,gap2Q,Nat.add_zero]
    omega
  have lo : 3≤h := by
    have ht := (mem_Icc.mp z.hh).1
    have neq : h≠2 := fun eq => z.hnotZO (eq ▸ fitBdry_y2_gt_q2_ZO2 top w hno hit)
    omega
  refine ⟨lo,?_⟩
  by_contra! ge
  have pure : layerW c.F h+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' h-1) := by
    rcases lt_or_eq_of_le ge with up | rfl
    · exact fitBdry_extreme_above_pure top w o single hj large hno up z.hh z.hnotZO
    · have hb := fitBdry_open_multi_compare_witness w w top.hk0
      rw [o.hu1,show w.v=j by linarith only [o.hu1,w.huv],countGe_one_eq_length w.ha'] at hb
      exact hb
  have hs : w.a'.length ≤ w.w_star := by linarith only [o.hfitA,w.hK_card,Nat.zero_le (excessSum w.a')]
  have bound := (fitBdry_open_multi_anchor_bound w hs z.hnotZO pure).1
  have trunc (x y : ℕ) : x ≤ x-y+y := by omega
  linarith only [bound,z.hgt,trunc (countGe w.b' h) (w.w_star+1-w.a'.length)]

/-- A height-three anchor cannot occur in the single-component extreme residual. -/
theorem fitBdry_extreme_three_close {c : CaseIICtx} {j h : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (single : c.Ks.length=1)
    (hj : j=3) (large : w.w_star+2≤countGe w.b' 2)
    (hno : ∀ k ∈ c.T, ¬IsZOCovered c k → ∀ v : TrappedWitness c k, v.v ≠ 1)
    (z : FitBdryViolatingSlice w h) : c.Goal := by
  obtain ⟨lo,up⟩ := fitBdry_extreme_slice_before top w o single hj.ge large hno z
  exact False.elim (by omega)

end Erdos561
