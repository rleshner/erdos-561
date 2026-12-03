module
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenFiveCross
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenSelectivePure
public section
open Finset SimpleGraph
open scoped Classical
namespace Erdos561

theorem fitBdry_blue_small_last_close {c : CaseIICtx} {j : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w)
    (hno : ∀ h∈c.T, ¬IsZOCovered c h → ∀ v : TrappedWitness c h, v.v≠1)
    (trigger : gap2Q w.w_star w.b_star 2<countGe w.b' 2) (low : c.D+w.b_star≤7)
    (cap : min (countGe w.b' j) (2*(w.w_star+1-w.a'.length)-excessSum w.a') ≤ c.Bonus+(c.Δ-layerW c.F c.D)) : c.Goal := by
  apply fitBdry_blue_split_budget_or top w o hno trigger
  right
  refine ⟨low,?_⟩
  have tail := single_le_sum (s:=Icc 3 c.D) (f:=fitBdrySplitSlack c) (fun _ _ => Nat.zero_le _)
    (mem_Icc.mpr (show 3≤c.D ∧ c.D≤c.D by have := c.hD5;omega))
  have term := fitBdry_split_slack (c:=c) (h:=c.D) (a:=0) (b:=c.D-1) (Nat.zero_add _)
  omega

private theorem supported_width {c : CaseIICtx} {A B : List ℕ} (mem : (A,B)∈c.F) {u v : ℕ}
    (height : 1≤u+v-1) (a : 1≤countGe A u) (b : 1≤countGe B v) :
    countGe A u+countGe B v-1≤layerW c.F (u+v-1) := by
  obtain ⟨va,vb⟩ := c.hF_val _ mem
  have init := layerW_singleton_ge_of_countGe va vb a b
  rw [layerW_eq_sup_singleton c.hF_val _ height]
  exact init.trans (le_sup (f:=fun q=>layerW {q} (u+v-1)) mem)

/-- If a source supports a five-star on red and a two-star on blue, the blue
count at height two also bounds its contribution to the preceding mixed row. -/
theorem fitBdry_five_red_top {c : CaseIICtx} (top : CaseIITopData c) {j : ℕ}
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (hj : j=3) (degree : c.D=5)
    (small : c.need≤3) (pack : j*countGe w.b' j≤w.w_star)
    (raw : layerW c.F c.D=countGe c.n 4+countGe c.m 2-c.d-1)
    {A B : List ℕ} (mem : (A,B)∈c.F) (a : 1≤countGe A 5) (b : 1≤countGe B 2) :
    countGe w.b' j≤c.Bonus+(c.Δ-layerW c.F c.D) := by
  subst j
  have a4 := a.trans (countGe_antitone_nat A (by decide : 4≤5))
  have mag := countGe_antitone_nat A (by decide : 3≤4)
  have a3 := a4.trans mag
  have one : 1≤countGe B 1 := b.trans (countGe_antitone_nat B (by decide : 1≤2))
  have high := supported_width mem (by decide : 1≤5+2-1) a b
  change countGe A 5+countGe B 2-1≤layerW c.F 6 at high
  have need : c.need=layerW c.F 6 := by rw [top.hneed_eq,degree]
  have middle := supported_width mem (by decide : 1≤3+1-1) a3 one
  change countGe A 3+countGe B 1-1≤layerW c.F 3 at middle
  rw [countGe_one_eq_length (c.hF_val _ mem).2] at middle
  have rev : (B,A)∈c.swap.F := by rw [show c.swap.F=c.F.image Prod.swap from shiftFam_swap c.hS];exact mem_image.mpr ⟨_,mem,rfl⟩
  have parity := fitBdry_source_parity_count top.swap rev 4
  change 2+2*countGe A 4≤B.length at parity
  obtain ⟨t,ht,aa,bb⟩ := fitBdry_source_drops top.hk0 mem
  have x : countGe A 4+t=countGe c.n 4 := by rw [aa,ns_countGe_drop_antitone c.hn.2.2] at a4 ⊢;omega
  have y : countGe B 2+(c.d-t)=countGe c.m 2 := by rw [bb,ns_countGe_drop_antitone c.hm.2.2] at b ⊢;omega
  have td := c.hS t ht
  have anchor := fitBdry_open_mixed_anchor_eq w o.hu1
  have fit := o.hfitA
  have hs : w.a'.length≤w.w_star := by linarith only [fit,w.hK_card,Nat.zero_le (excessSum w.a')]
  have mass := w.hsumΔ
  change w.W₁+w.w_star+w.W₂+c.X.card=c.Δ at mass
  have bonus := c.hBonus_pos
  change countGe A 3+B.length-1≤layerW c.F 3 at middle
  have topCap : countGe B 2≤3 := by omega
  have last : layerW c.F c.D≤countGe A 4+2 := by omega
  have prior : 3*countGe A 4+1≤layerW c.F 3 := by omega
  omega


/-- With three components, the smaller of the two outside the witness can pay
the final pure layer together with the top width at degree five. -/
private theorem five_pure {c : CaseIICtx} {j : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (degree : c.D=5) (three : c.Ks.length=3)
    (need : c.need=3) (wide : c.Δ-w.w_star≤layerW c.F c.D)
    (last : layerW c.F c.D≤tauAB c.G (c.D-1) 0) : c.Goal := by
  let R := c.Ks.erase w.K_star
  have first := List.perm_cons_erase w.hK
  have len : c.Ks.length=R.length+1 := first.length_eq
  have m1 : prefixMass c.Ks=w.w_star+prefixMass R := (first.map (fun K=>K.card/2)).sum_eq
  have mt : prefixMass c.Ks+c.X.card=c.Δ := rfl
  have ne : R≠[] := by intro eq; simp [eq] at len; omega
  obtain ⟨B,b,largest⟩ := exists_max_mem R ne (fun K=>K.card/2)
  let P := R.erase B
  have second := List.perm_cons_erase b
  have len2 : R.length=P.length+1 := second.length_eq
  have m2 : prefixMass R=B.card/2+prefixMass P := (second.map (fun K=>K.card/2)).sum_eq
  obtain ⟨K,eq⟩ := List.length_eq_one_iff.mp (show P.length=1 by omega)
  have sub : P.Sublist c.Ks := (List.erase_sublist ..).trans (List.erase_sublist ..)
  have kP : K∈P := eq ▸ List.mem_singleton_self _
  have bd := top.hbdry7 K (sub.subset kP) (by omega)
  have mono := layerW_antitone_h c.F (show c.D-1≤c.D by omega)
  apply fitBdry_sublist_pure_close top sub (by simp [eq]) (m:=B.card/2)
    (fun L hL => largest _ (List.mem_of_mem_erase hL)) (by omega) _ last
  rw [degree] at bd
  simp [eq,prefixCredit,degree,need]
  omega

/-- At degree five a positive top source with three extracted components pays
the last mixed row in either orientation. -/
theorem fitBdry_blue_five_finish {c : CaseIICtx} {j r : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (z : FitBdryViolatingSlice w r)
    (hno : ∀ h∈c.T, ¬IsZOCovered c h → ∀ v : TrappedWitness c h, v.v≠1)
    (j3 : 3≤j) (big : w.w_star+2≤countGe w.b' 2)
    (pack : j*countGe w.b' j≤w.w_star)
    (trigger : gap2Q w.w_star w.b_star 2<countGe w.b' 2)
    (degree : c.D=5) (three : c.Ks.length=3) (need : c.need=3) : c.Goal := by
  have bon := c.hBonus_ge
  have bound := top.hbdry7 _ w.hK (by omega)
  change w.b_star≤1 at bound
  have cut := fitBdry_open_anchor_cutoff w top o
  obtain rfl : j=3 := by omega
  have pay := fitBdry_blue_small_last_close top w o hno trigger (by omega)
  rcases fitBdry_width_endpoint_or_interior top (h:=c.D) (by omega) with pure|⟨A,B,U,V,_,hu,hv,sum,_,_,raw,_⟩
  · by_cases wide : c.Δ-w.w_star≤layerW c.F c.D
    · exact five_pure top w degree three need wide pure
    · apply pay; omega
  by_cases large : 3≤V
  · have cut := fitBdry_anchor_mixed_third top w o (by decide) hu large raw
    apply pay; omega
  obtain rfl : V=2 := by omega
  obtain rfl : U=4 := by omega
  obtain red | blue := top.hfive_source degree three need
  · obtain ⟨t,mem,a,b⟩ := red
    have src := shiftFam_mem_of_positive_counts c.hn c.hm top.hk0 mem a b
    have ra : 1≤countGe (c.n.drop t) 5 := by rw [ns_countGe_drop_antitone c.hn.2.2]; omega
    have bl : 1≤countGe (c.m.drop (c.d-t)) 2 := by rw [ns_countGe_drop_antitone c.hm.2.2]; omega
    exact pay ((min_le_left ..).trans (fitBdry_five_red_top top w o rfl degree need.le pack raw src ra bl))
  · exact pay (fitBdry_five_cross_credit top w o z hno big pack degree need (by omega) (degree ▸ raw) blue)

end Erdos561
