module
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenMixedWindowThree
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenMatchingExtremeTail
public section
namespace Erdos561
open Finset
open scoped Classical

private lemma cross_ones {c : CaseIICtx} {r : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c 3) (o : FitBdryOneFitOverflow w) (z : FitBdryViolatingSlice w r)
    (hno : ∀ h∈c.T, ¬IsZOCovered c h → ∀ v : TrappedWitness c h, v.v≠1) :
    c.m.length-countGe c.m 2 < countGe w.b' 3 := by
  obtain ⟨u,v,hu,hv,eq,bound,raw,t,mem,red,blue⟩ :=
    fitBdry_nonZO_uv_with_source top.hk0 w hno z.hh z.hnotZO
  have gt := z.hgt
  have sh : w.a'.length≤w.w_star := by linarith only [o.hfitA,w.hK_card,Nat.zero_le (excessSum w.a')]
  have u2 : 2≤u := by
    by_contra! small
    have ou : u=1 := by omega
    rw [ou,show v=r by omega,countGe_one_eq_length w.ha'] at bound
    omega
  have row := layerW_shiftFam_ge_of_UV (k:=c.k) c.hn c.hm c.hS mem ((by decide : 1≤2).trans (mem_Icc.mp z.hh).1)
    (U:=u) (V:=v) hu (by omega) (by rw [top.hk0];omega) red blue
  change _≤layerW c.F r at row
  have rawEq : layerW c.F r=countGe c.n u+countGe c.m v-c.d-1 := by omega
  have v2 : v=2 := by
    by_contra nv
    have cut := fitBdry_anchor_mixed_third top w o (by decide) u2 (by omega : 3≤v) rawEq
    omega
  have anchor := fitBdry_open_mixed_anchor_eq w o.hu1
  have u3 : 3≤u := by
    by_contra! low
    have er : r=3 := by omega
    rw [er] at gt
    have y : 2≤countGe w.b' 3 := by
      have h := w.hyv_lo
      change 2≤countGe w.b' w.v at h
      rwa [show w.v=3 by have := w.huv;have := o.hu1;omega] at h
    omega
  subst v
  have rr : t<countGe c.n 3 := red.trans_le (countGe_antitone_nat c.n u3)
  have bl := Nat.lt_of_lt_of_le blue (List.length_filter_le ..)
  have low := layerW_shiftFam_ge_of_UV (h:=3) (k:=c.k) c.hn c.hm c.hS mem (by decide)
    (U:=3) (V:=1) (by decide) (by decide) (by rw [top.hk0]) rr ((countGe_one_eq_length c.hm).symm ▸ bl)
  change _≤layerW c.F 3 at low
  rw [countGe_one_eq_length c.hm] at low
  have order := countGe_antitone_nat c.n u3
  have len : countGe c.m 2≤c.m.length := List.length_filter_le ..
  have y := w.hyv_lo
  change 2≤countGe w.b' w.v at y
  rw [show w.v=3 by have := w.huv;have := o.hu1;omega] at y
  clear * - raw low order gt anchor sh len y
  omega

set_option maxHeartbeats 600000 in
/-- In degree five, a blue height-five star in a top source bounds a terminal
(4,2) slice using matching obstructions at both source shifts. -/
theorem fitBdry_five_cross_credit {c : CaseIICtx} {r : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c 3) (o : FitBdryOneFitOverflow w) (z : FitBdryViolatingSlice w r)
    (hno : ∀ h∈c.T, ¬IsZOCovered c h → ∀ v : TrappedWitness c h, v.v≠1)
    (big : w.w_star+2≤countGe w.b' 2) (pack : 3*countGe w.b' 3≤w.w_star)
    (degree : c.D=5) (need : c.need=3) (bonus : 3≤c.Bonus)
    (last : layerW c.F 5=countGe c.n 4+countGe c.m 2-c.d-1)
    (source : ∃t∈c.S,t<countGe c.n 2 ∧ c.d-t<countGe c.m 5) :
    min (countGe w.b' 3) (2*(w.w_star+1-w.a'.length)-excessSum w.a') ≤
      c.Bonus+(c.Δ-layerW c.F c.D) := by
  have ones := cross_ones top w o z hno
  obtain ⟨t,mem,red,blue⟩ := source
  have eqt := c.hS t mem
  have low := layerW_shiftFam_ge_of_UV (h:=6) (k:=c.k) c.hn c.hm c.hS mem (by decide)
    (U:=2) (V:=5) (by decide) (by decide) (by rw [top.hk0]) red blue
  change _≤layerW c.F 6 at low
  have upper : layerW c.F 6=3 := by simpa only [degree] using top.hneed_eq.symm.trans need
  rw [upper] at low
  have src := shiftFam_mem_of_positive_counts c.hn c.hm top.hk0 mem red blue
  let A := c.n.drop t
  let B := c.m.drop (c.d-t)
  change (A,B)∈c.F at src
  have ar : countGe A 2=countGe c.n 2-t := ns_countGe_drop_antitone c.hn.2.2 _ _
  have br (i) : countGe B i=countGe c.m i-(c.d-t) := ns_countGe_drop_antitone c.hm.2.2 _ _
  have al : A.length=c.n.length-t := List.length_drop
  have bl : B.length=c.m.length-(c.d-t) := List.length_drop
  obtain ⟨i,hi,ai,bi⟩ := fitBdry_k0_witness_shift w top.hk0
  have eqi := c.hS i hi
  have aw (v) : countGe w.a v=countGe c.n v-i := by rw [ai,ns_countGe_drop_antitone c.hn.2.2]
  have bw (v) : countGe w.b v=countGe c.m v-(c.d-i) := by rw [bi,ns_countGe_drop_antitone c.hm.2.2]
  have wl : w.b.length=c.m.length-(c.d-i) := by rw [bi,List.length_drop]
  have wa : w.a.length=c.n.length-i := by rw [ai,List.length_drop]
  have ba (v) : countGe w.b' v=countGe w.b v-(w.W₂+c.X.card) := ns_countGe_drop_antitone w.hb.2.2 _ _
  have charge := fitBdry_count_two_layers w.b (by decide : 2≤3)
  simp only [Nat.reduceSub,Nat.one_mul] at charge
  have b2 := ba 2
  have b3 := ba 3
  have u := bw 2
  have fit := (fitBdry_source_matching_obstruction top w.hmem).1
  have long : excessSum w.b < w.a.length := by
    rcases fit with yes|no
    · exact yes
    · clear * - charge no b2 big ones u wl b3 pack
      omega
  have sh : w.a'.length≤w.w_star := by linarith only [o.hfitA,w.hK_card,Nat.zero_le (excessSum w.a')]
  have drop : w.a'.length=w.a.length-w.W₁ := List.length_drop
  have nz := isValidSeq_length_pos w.ha'
  have mass := w.hsumΔ
  change w.W₁+w.w_star+w.W₂+c.X.card=c.Δ at mass
  have raw : layerW c.F 5≤countGe w.a 4+countGe w.b 2-1 := by have := aw 4;omega
  have AN := countGe_antitone_nat c.n (by decide : 2≤4)
  have BM := countGe_antitone_nat c.m (by decide : 2≤5)
  have alt := (fitBdry_source_matching_obstruction top src).1
  have cp := fitBdry_count_two_layers B (by decide : 2≤5)
  change countGe B 2+3*countGe B 5≤excessSum B at cp
  have b2t := br 2
  have b5t := br 5
  rw [degree]
  have first : layerW c.F 5+countGe w.b' 3+2≤countGe w.a 4+w.a.length := by
    clear * - raw charge long b3 big b2
    omega
  have redLength : w.a.length+(w.w_star+1-w.a'.length)≤c.Δ+1 := by
    clear * - drop nz mass sh
    omega
  by_cases empty : countGe w.a 4=0
  · clear * - first redLength empty bonus
    omega
  have inside := aw 4
  have topSize : layerW c.F 5+countGe B 5≤countGe B 2+3 := by
    clear * - last AN BM b2t b5t low red blue eqt
    omega
  rcases alt with short | many
  · have second : layerW c.F 5+countGe w.a 4≤w.a.length+1 := by
      clear * - topSize short cp ar b5t blue low red al wa inside AN empty eqt
      omega
    clear * - first redLength second bonus
    omega
  · have tiny : layerW c.F 5≤countGe w.b' 3+1 := by
      clear * - topSize cp many b2t b5t ones bl blue BM
      omega
    clear * - tiny pack mass bonus
    omega
end Erdos561
