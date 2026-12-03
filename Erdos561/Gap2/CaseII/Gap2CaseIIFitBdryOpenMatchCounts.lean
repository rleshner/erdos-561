module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenDoubleTop
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenMatchingObstruction

public section

open Finset

namespace Erdos561

lemma fitBdry_count_two_layers (l : List ℕ) {h : ℕ} (hh : 2 ≤ h) :
    countGe l 2+(h-2)*countGe l h ≤ excessSum l := by
  have weigh (t k : ℕ) : k*countGe l t=∑ i : Fin l.length, if t ≤ l[i] then k else 0 := by
    rw [countGe_eq_card_fin,← Finset.sum_filter,Finset.sum_const,smul_eq_mul,Nat.mul_comm]
  rw [← Nat.one_mul (countGe l 2),weigh,weigh,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : h ≤ l[i]
  · rw [if_pos hi,if_pos (hh.trans hi)]
    omega
  · rw [if_neg hi,Nat.add_zero]
    split <;> omega

private lemma drop_len (l : List ℕ) (p : ℕ) (h : 1 ≤ (l.drop p).length) :
    (l.drop p).length+p=l.length := by
  rw [List.length_drop] at h ⊢
  exact Nat.sub_add_cancel (Nat.le_of_lt (Nat.sub_pos_iff_lt.mp h))

/-- The retained blue counts charge every deleted blue star through its
trapped height. Either this charge falls below the original red length or the
original blue forest must contain more than twice this charge in stars. -/
theorem fitBdry_match_counts {c : CaseIICtx} {h : ℕ} (top : CaseIITopData c) (w : TrappedWitness c h)
    (hu : w.u=1) (hh : 2 ≤ h)
    :
    let P := w.W₂+c.X.card
    let R := countGe w.b' 2+(h-2)*countGe w.b' h+(h-1)*P
    R < w.a'.length+w.W₁ ∨ 2*R+1 < w.b'.length+P := by
  let P := w.W₂+c.X.card
  have hv : w.v=h := by linarith only [w.huv,hu]
  have hy : 2 ≤ countGe w.b' h := w.hyv_lo.trans_eq (congrArg (countGe w.b') hv)
  have hin (u) (hp : 1 ≤ countGe w.b' u) : countGe w.b' u+P=countGe w.b u := by
    change countGe (w.b.drop P) u+P=countGe w.b u
    change 1 ≤ countGe (w.b.drop P) u at hp
    rw [ns_countGe_drop_antitone w.hb.2.2] at hp ⊢
    exact Nat.sub_add_cancel (Nat.le_of_lt (Nat.sub_pos_iff_lt.mp hp))
  have hy2 := hin 2 ((by decide : 1 ≤ 2).trans (hy.trans (countGe_antitone_nat w.b' hh)))
  have hyh := congrArg (fun n => (h-2)*n) (hin h ((by decide : 1 ≤ 2).trans hy))
  rw [Nat.mul_add] at hyh
  have heq : h-1=(h-2)+1 := by omega
  have hmul := congrArg (fun n => n*P) heq
  rw [Nat.add_mul,Nat.one_mul] at hmul
  have hE : countGe w.b' 2+(h-2)*countGe w.b' h+(h-1)*P ≤ excessSum w.b := by
    linarith only [fitBdry_count_two_layers w.b hh,hy2,hyh,hmul]
  have lenA : w.a'.length+w.W₁=w.a.length := drop_len w.a w.W₁ (isValidSeq_length_pos w.ha')
  have lenB : w.b'.length+P=w.b.length := drop_len w.b P (isValidSeq_length_pos w.hb')
  rcases (fitBdry_source_matching_obstruction top w.hmem).1 with small | long
  · exact Or.inl ((hE.trans_lt small).trans_eq lenA.symm)
  · apply Or.inr
    change 2*(countGe w.b' 2+(h-2)*countGe w.b' h+(h-1)*P)+1 < w.b'.length+P
    linarith only [hE,long,lenB]

/-- The number of blue singletons in a residual with a bounded original red
component weight. This includes every one-component witness. -/
theorem fitBdry_match_counts_many_ones {c : CaseIICtx} {h : ℕ} (top : CaseIITopData c) (w : TrappedWitness c h)
    (o : FitBdryOneFitOverflow w) (hh : 3 ≤ h)
    (dom : w.w_star+2 ≤ countGe w.a' 3+countGe w.b' 2)
    (packs : countGe w.a' 2+2 ≤ countGe w.b' h)
    (weight : w.W₁ ≤ (h-1)*(w.W₂+c.X.card)+4)
    :
    w.w_star+8+countGe w.a' 2+3*(w.W₂+c.X.card) ≤ w.b'.length-countGe w.b' 2 := by
  have bounds := fitBdry_match_counts top w o.hu1 ((by decide : 2 ≤ 3).trans hh)
  let P := w.W₂+c.X.card
  have hs : w.a'.length ≤ w.w_star := by linarith only [o.hfitA,w.hK_card,Nat.zero_le (excessSum w.a')]
  have x := countGe_antitone_nat w.a' (by decide : 2 ≤ 3)
  have hh2 : 1 ≤ h-2 := by omega
  have hh1 : 2 ≤ h-1 := by omega
  have mul := Nat.mul_le_mul_right (countGe w.b' h) hh2
  have p := Nat.mul_le_mul_right P hh1
  rw [Nat.one_mul] at mul
  change w.W₁ ≤ (h-1)*P+4 at weight
  change _ < _ ∨ _ < w.b'.length+P at bounds
  have yt : countGe w.b' 2 ≤ w.b'.length :=
    (countGe_antitone_nat w.b' (by decide : 1 ≤ 2)).trans_eq (countGe_one_eq_length w.hb')
  have lt := bounds.resolve_left (fun poor => by
    change countGe w.b' 2+(h-2)*countGe w.b' h+(h-1)*P < _ at poor
    linarith only [poor,weight,x,dom,packs,hs,mul])
  change 2*(countGe w.b' 2+(h-2)*countGe w.b' h+(h-1)*P)+1 < _ at lt
  change w.w_star+8+countGe w.a' 2+3*P ≤ _
  linarith only [Nat.succ_le_of_lt lt,p,mul,packs,dom,x,Nat.sub_add_cancel yt]

theorem fitBdry_match_counts_single {c : CaseIICtx} {h : ℕ} (top : CaseIITopData c) (w : TrappedWitness c h)
    (o : FitBdryOneFitOverflow w) (hh : 3 ≤ h)
    (dom : w.w_star+2 ≤ countGe w.a' 3+countGe w.b' 2)
    (packs : countGe w.a' 2+2 ≤ countGe w.b' h) (single : c.Ks.length=1)
    :
    w.w_star+8+countGe w.a' 2+3*(w.W₂+c.X.card) ≤ w.b'.length-countGe w.b' 2 := by
  apply fitBdry_match_counts_many_ones top w o hh dom packs
  rw [(fitBdry_single_rest_zero w single).1]
  exact Nat.zero_le _

private theorem fit_two {c : CaseIICtx} {j : ℕ} (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) :
    w.a'.length+countGe w.a' 2 ≤ w.w_star := by
  have hE := fitBdry_Ea_lt_c w o.hu1 o.hfitA o.hnotZO
  have hs : w.a'.length ≤ w.w_star := by linarith only [o.hfitA,w.hK_card,Nat.zero_le (excessSum w.a')]
  have hcount := mul_countGe_le_excessSum w.ha' (by decide : 2 ≤ 2)
  simp only [Nat.reduceSub,Nat.one_mul] at hcount
  linarith only [hE,hcount,Nat.sub_add_cancel (Nat.le_succ_of_le hs)]

private lemma same_ones {n a b : List ℕ} (hn : IsValidSeq n) {i j : ℕ}
    (ea : a=n.drop i) (eb : b=n.drop j) (ha : 1 ≤ countGe a 2) (hb : 1 ≤ countGe b 2) :
    a.length+countGe b 2=b.length+countGe a 2 := by
  subst a b
  rw [ns_countGe_drop_antitone hn.2.2] at ha hb
  rw [List.length_drop,List.length_drop,ns_countGe_drop_antitone hn.2.2,ns_countGe_drop_antitone hn.2.2]
  have c2 : countGe n 2≤n.length := (countGe_antitone_nat n (by decide : 1≤2)).trans_eq (countGe_one_eq_length hn)
  have hi := Nat.le_of_lt (Nat.sub_pos_iff_lt.mp ha)
  have hj := Nat.le_of_lt (Nat.sub_pos_iff_lt.mp hb)
  linarith only [Nat.sub_add_cancel hi,Nat.sub_add_cancel hj,Nat.sub_add_cancel (hi.trans c2),Nat.sub_add_cancel (hj.trans c2)]

private theorem interior_size {c : CaseIICtx} {j h : ℕ} (v : TrappedWitness c j)
    (z : FitBdryViolatingSlice v h) (v2 : 2 ≤ z.V) :
    v.w_star+2 ≤ countGe v.a' 2+countGe v.b' 2 := by
  have hd : c.Δ < layerW c.F h := Nat.lt_of_not_ge (fun q =>
    z.hnotZO ⟨0,h-1,Nat.zero_add _,Or.inl rfl,q.trans (Nat.le_add_right ..)⟩)
  have hu := (countGe_antitone_nat v.a' z.hU)
  have hv := (countGe_antitone_nat v.b' v2)
  have hp : 1 ≤ countGe v.a' z.U+countGe v.b' z.V := by
    by_contra hn
    have hzero := Nat.eq_zero_of_not_pos hn
    have hh := z.hbound
    rw [hzero,Nat.zero_sub,Nat.add_zero] at hh
    linarith only [hd,hh,Nat.zero_le v.w_star]
  linarith only [z.hbound,hd,Nat.sub_add_cancel hp,hu,hv]

private theorem ratio_at {c : CaseIICtx} {j : ℕ} (top : CaseIITopData c)
    (v : TrappedWitness c j) (o : FitBdryOneFitOverflow v)
    {n a : List ℕ} (hn : IsValidSeq n) {i k : ℕ} (ea : a=n.drop i) (eb : v.b=n.drop k)
    (fit : a.length+countGe a 2≤v.w_star)
    (size : v.w_star+2 ≤ countGe v.a' 2+countGe v.b' 2) (weight : v.W₁≤v.W₂+c.X.card+2) (x : 1 ≤ countGe a 2) :
    2*countGe a 2+4+(v.W₂+c.X.card) ≤ countGe v.a' 2 := by
  let P := v.W₂+c.X.card
  have f := fit_two v o
  have y : 1 ≤ countGe v.b' 2 := by linarith only [f,size,Nat.zero_le v.a'.length]
  have bcnt : countGe v.b' 2+P=countGe v.b 2 := by
    change countGe (v.b.drop P) 2+P=countGe v.b 2
    change 1 ≤ countGe (v.b.drop P) 2 at y
    rw [ns_countGe_drop_antitone v.hb.2.2] at y ⊢
    exact Nat.sub_add_cancel (Nat.le_of_lt (Nat.sub_pos_iff_lt.mp y))
  have bpos : 1≤countGe v.b 2 := by linarith only [bcnt,y,Nat.zero_le P]
  have ones := same_ones hn ea eb x bpos
  have led := mul_countGe_le_excessSum v.hb (by decide : 2 ≤ 2)
  simp only [Nat.reduceSub,Nat.one_mul] at led
  have len : v.a'.length+v.W₁=v.a.length := drop_len v.a v.W₁ (isValidSeq_length_pos v.ha')
  change v.W₁≤P+2 at weight
  have ob := ((fitBdry_source_matching_obstruction top v.hmem).1).resolve_left
    (fun hsmall => by linarith only [hsmall,bcnt,size,f,led,len,weight])
  change 2*countGe a 2+4+P ≤ _
  linarith only [Nat.succ_le_of_lt ob,led,ones,fit,bcnt,size]

/-- An interior violation in one orientation forces its short two-star count
to more than double the other orientation's count. In both orientations at
once this leaves only two red matchings. -/
private theorem opposite_ratios {c : CaseIICtx} {j k : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v)
    (ww : w.W₁≤w.W₂+c.X.card+2) (vw : v.W₁≤v.W₂+c.X.card+2) :
    (w.w_star+2 ≤ countGe w.a' 2+countGe w.b' 2 → 1 ≤ countGe v.a' 2 → 2*countGe v.a' 2+4+(w.W₂+c.X.card) ≤ countGe w.a' 2) ∧
    (v.w_star+2 ≤ countGe v.a' 2+countGe v.b' 2 → 1 ≤ countGe w.a' 2 → 2*countGe w.a' 2+4+(v.W₂+c.X.card) ≤ countGe v.a' 2) ∧
    (w.w_star+2 ≤ countGe w.a' 2+countGe w.b' 2 → v.w_star+2 ≤ countGe v.a' 2+countGe v.b' 2 → countGe w.a' 2=0 ∧ countGe v.a' 2=0) := by
  obtain ⟨i,_,wa,wb⟩ := fitBdry_k0_witness_shift w top.hk0
  obtain ⟨t,_,va,vb⟩ := fitBdry_k0_witness_shift v top.swap.hk0
  have A : w.a'=c.n.drop (i+w.W₁) := by change w.a.drop w.W₁=_; rw [wa,List.drop_drop]
  have B : v.a'=c.m.drop (t+v.W₁) := by change v.a.drop v.W₁=_; rw [va,List.drop_drop]; rfl
  have same : w.w_star=v.w_star := congrArg (fun n : ℕ => n/2) (le_antisymm (p.hK_max _ w.hK) (o.hK_max _ v.hK))
  have wf := (fit_two w o).trans_eq same
  have vf := (fit_two v p).trans_eq same.symm
  have lo := fun z2 x => ratio_at top w o c.hm B wb vf z2 ww x
  have hi := fun y2 x => ratio_at top.swap v p c.hn A vb wf y2 vw x
  refine ⟨lo,hi,?_⟩
  intro z2 y2
  by_cases a : 1 ≤ countGe w.a' 2
  · have up := hi y2 a
    have b : 1 ≤ countGe v.a' 2 := by linarith only [up,a,Nat.zero_le (v.W₂+c.X.card)]
    have low := lo z2 b
    exact False.elim (by linarith only [up,low,a,Nat.zero_le (w.W₂+c.X.card),Nat.zero_le (v.W₂+c.X.card)])
  · have az := Nat.eq_zero_of_not_pos a
    refine ⟨az,Nat.eq_zero_of_not_pos (fun bp => ?_)⟩
    have low := lo z2 bp
    linarith only [low,az,bp,Nat.zero_le (w.W₂+c.X.card)]

/-- The two numerical comparisons specialized to selected violating slices. -/
theorem fitBdry_match_opposite_counts {c : CaseIICtx} {j k h r : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v)
    (z : FitBdryViolatingSlice w h) (y : FitBdryViolatingSlice v r)
    (ww : w.W₁≤w.W₂+c.X.card+2) (vw : v.W₁≤v.W₂+c.X.card+2) :
    (2 ≤ z.V → 1 ≤ countGe v.a' 2 → 2*countGe v.a' 2+4+(w.W₂+c.X.card) ≤ countGe w.a' 2) ∧
    (2 ≤ y.V → 1 ≤ countGe w.a' 2 → 2*countGe w.a' 2+4+(v.W₂+c.X.card) ≤ countGe v.a' 2) ∧
    (2 ≤ z.V → 2 ≤ y.V → countGe w.a' 2=0 ∧ countGe v.a' 2=0) := by
  obtain ⟨left,right,none⟩ := opposite_ratios top w v o p ww vw
  exact ⟨fun h => left (interior_size w z h),fun h => right (interior_size v y h),
    fun a b => none (interior_size w z a) (interior_size v y b)⟩

private theorem interior_long {c : CaseIICtx} {j : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (size : w.w_star+2≤countGe w.a' 2+countGe w.b' 2)
    (x : countGe w.a' 2=0) (single : c.Ks.length=1)
    {a b : List ℕ} (m : (a,b)∈c.F) (bp : 1≤countGe b 2) : w.w_star < b.length := by
  have low := fitBdry_single_rest_zero w single
  have wA : w.a'=w.a := by change w.a.drop w.W₁=_; rw [low.1,List.drop_zero]
  have aLen := fit_two w o
  rw [x,Nat.add_zero,wA] at aLen
  have hbig : w.w_star < countGe w.b' 2 := by linarith only [size,x]
  have rem : countGe w.b' 2≤countGe w.b 2 := by
    change countGe (w.b.drop (w.W₂+c.X.card)) 2 ≤ _
    rw [ns_countGe_drop_antitone w.hb.2.2]
    exact Nat.sub_le .. 
  have cb := mul_countGe_le_excessSum w.hb (by decide : 2 ≤ 2)
  simp only [Nat.reduceSub,Nat.one_mul] at cb
  have ob := ((fitBdry_source_matching_obstruction top w.hmem).1).resolve_left
    (fun small => by linarith only [small,aLen,hbig,rem,cb])
  obtain ⟨i,_,_,wb⟩ := fitBdry_k0_witness_shift w top.hk0
  obtain ⟨t,_,_,be⟩ := fitBdry_source_drops top.hk0 m
  have eq := same_ones c.hm be wb bp (Nat.succ_le_of_lt ((Nat.zero_le w.w_star).trans_lt (hbig.trans_le rem)))
  linarith only [ob,eq,bp,cb,hbig,rem]

/-- With a single distinguished component the two opposite violations cannot
both have interior blue index. The source achieving the true maximum head
sum would otherwise have both lengths above the component's capacity. -/
theorem fitBdry_match_opposite_small {c : CaseIICtx} {j k : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v) (single : c.Ks.length=1) :
    countGe w.a' 2+countGe w.b' 2≤w.w_star+1 ∨ countGe v.a' 2+countGe v.b' 2≤v.w_star+1 := by
  by_contra! interior
  obtain ⟨z₁,z₂⟩ := fitBdry_single_rest_zero w single
  obtain ⟨y₁,y₂⟩ := fitBdry_single_rest_zero v single
  have vz := Nat.succ_le_of_lt interior.1
  have vy := Nat.succ_le_of_lt interior.2
  obtain ⟨zw,yv⟩ := (opposite_ratios top w v o p
    (z₁ ▸ Nat.zero_le _) (y₁ ▸ Nat.zero_le _)).2.2 vz vy
  obtain ⟨A,B,m,ha,hb,sum,_⟩ := top.hex_top
  have ms : (B,A)∈c.swap.F := by
    rw [show c.swap.F=c.F.image Prod.swap from shiftFam_swap c.hS]
    exact mem_image.mpr ⟨(A,B),m,rfl⟩
  have ag := (getElem_ge_iff_lt_countGe (c.hF_val _ m).1.2.2 (isValidSeq_length_pos (c.hF_val _ m).1) 2).mp ha
  have bg := (getElem_ge_iff_lt_countGe (c.hF_val _ m).2.2.2 (isValidSeq_length_pos (c.hF_val _ m).2) 2).mp hb
  have al := interior_long top.swap v p vy yv single ms ag
  have bl := interior_long top w o vz zw single m bg
  have size : w.w_star=v.w_star := congrArg (fun n : ℕ => n/2) (le_antisymm (p.hK_max _ w.hK) (o.hK_max _ v.hK))
  have la : A[0]'(isValidSeq_length_pos (c.hF_val _ m).1) < k := by
    by_contra! high
    have aq := (getElem_ge_iff_lt_countGe (c.hF_val _ m).1.2.2 (isValidSeq_length_pos (c.hF_val _ m).1) k).mp high
    have lim := fitBdry_source_high_blue_length v top.swap.hk0 p.hu1 ms (y₂ ▸ aq)
    linarith only [lim,bl,size,y₁]
  have lb : B[0]'(isValidSeq_length_pos (c.hF_val _ m).2) < j := by
    by_contra! high
    have bq := (getElem_ge_iff_lt_countGe (c.hF_val _ m).2.2.2 (isValidSeq_length_pos (c.hF_val _ m).2) j).mp high
    have lim := fitBdry_source_high_blue_length w top.hk0 o.hu1 m (z₂ ▸ bq)
    linarith only [lim,al,size,z₁]
  have ca := fitBdry_open_anchor_cutoff w top o
  have cb := fitBdry_open_anchor_cutoff v top.swap p
  rw [fitBdry_single_boundary_zero top w single,Nat.add_zero] at ca
  rw [fitBdry_single_boundary_zero top.swap v single,Nat.add_zero] at cb
  change 2*k≤c.D at cb
  linarith only [la,lb,ca,cb,sum]

/-- At least one of the two violating slices attains its blue endpoint. -/
theorem fitBdry_match_opposite_endpoint {c : CaseIICtx} {j k h r : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v)
    (z : FitBdryViolatingSlice w h) (y : FitBdryViolatingSlice v r)
    (single : c.Ks.length=1) : z.V=1 ∨ y.V=1 := by
  rcases fitBdry_match_opposite_small top w v o p single with small | small
  · left
    by_contra hn
    exact (Nat.not_lt.mpr small) (interior_size w z (lt_of_le_of_ne z.hV (Ne.symm hn)))
  · right
    by_contra hn
    exact (Nat.not_lt.mpr small) (interior_size v y (lt_of_le_of_ne y.hV (Ne.symm hn)))

private lemma sub_add_bound (a b : ℕ) : a≤a-b+b := by omega

theorem fitBdry_realized_width {c : CaseIICtx} {j : ℕ} (hk : c.k=0)
    (w : TrappedWitness c j) {U V H : ℕ}
    (eq : H+c.d+1=countGe c.n U+countGe c.m V) :
    H+w.w_star≤c.Δ+(countGe w.a' U+countGe w.b' V-1) := by
  obtain ⟨i,hi,aa,bb⟩ := fitBdry_k0_witness_shift w hk
  have a : countGe w.a' U = countGe c.n U-(i+w.W₁) := by
    change countGe (w.a.drop _) U = _
    rw [aa,List.drop_drop,ns_countGe_drop_antitone c.hn.2.2]
  have b : countGe w.b' V = countGe c.m V-((c.d-i)+(w.W₂+c.X.card)) := by
    change countGe (w.b.drop _) V = _
    rw [bb,List.drop_drop,ns_countGe_drop_antitone c.hm.2.2]
  have mass : w.W₁+w.w_star+w.W₂+c.X.card=c.Δ := w.hsumΔ
  have hid := c.hS i hi
  omega

/-- At or above a trapped blue threshold of at least three, the fitting red
forest and the blue packing each use at most a third of the component. -/
theorem fitBdry_anchor_mixed_third {c : CaseIICtx} {j h U V : ℕ}
    (top : CaseIITopData c) (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w)
    (hj : 3≤j) (hu : 2≤U) (hv : j≤V)
    (raw : layerW c.F h=countGe c.n U+countGe c.m V-c.d-1) :
    3*layerW c.F h+w.w_star≤3*c.Δ := by
  have mass := w.hsumΔ
  change w.W₁+w.w_star+w.W₂+c.X.card=c.Δ at mass
  by_cases zero : layerW c.F h=0
  · omega
  have paid := fitBdry_realized_width top.hk0 w (show layerW c.F h+c.d+1=countGe c.n U+countGe c.m V by omega)
  have fit := fit_two w o
  have sh : w.a'.length≤w.w_star := by omega
  have src := fitBdry_open_multi_compare_witness w w top.hk0
  rw [o.hu1,show w.v=j by have := o.hu1; have := w.huv; omega,countGe_one_eq_length w.ha'] at src
  have p := fitBdry_open_budget_pack_three top w sh hj o.hnotZO src
  have m := (Nat.mul_le_mul_right (countGe w.b' j) hj).trans ((fitBdry_open_filtered_mul ..).trans p)
  have gt : c.Δ<layerW c.F j := by
    by_contra! le
    exact o.hnotZO ⟨0,j-1,zero_add _,Or.inl rfl,le.trans (Nat.le_add_right ..)⟩
  have a := countGe_antitone_nat w.a' hu
  have b := countGe_antitone_nat w.b' hv
  omega

/-- An interior width above baseline forces a large two-star count after the
chosen components have been removed. -/
theorem fitBdry_mixed_count_bounds {c : CaseIICtx} {j : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w)
    (big : c.d+c.Δ+1 < countGe c.n 2+countGe c.m 2) :
    w.a'.length+countGe w.a' 2 ≤ w.w_star ∧
      w.w_star+2 ≤ countGe w.a' 2+countGe w.b' 2 := by
  let H := countGe c.n 2+countGe c.m 2-(c.d+1)
  have eq : H+c.d+1=countGe c.n 2+countGe c.m 2 := by dsimp only [H]; omega
  have bound := fitBdry_realized_width top.hk0 w eq
  exact ⟨fit_two w o,by omega⟩

/-- For one component, no interior pair of original degrees can give a layer
width above the component baseline, even at a covered height. -/
theorem fitBdry_match_opposite_original {c : CaseIICtx} {j k : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v) (single : c.Ks.length=1) :
    countGe c.n 2+countGe c.m 2 ≤ c.d+c.Δ+1 := by
  by_contra! big
  let H := countGe c.n 2+countGe c.m 2-(c.d+1)
  have he : H+c.d+1=countGe c.n 2+countGe c.m 2 := by
    dsimp only [H]
    omega
  have wpos : c.Δ < H := by linarith only [he,big]
  have ew := fitBdry_realized_width top.hk0 w he
  have es : H+c.swap.d+1=countGe c.swap.n 2+countGe c.swap.m 2 := he.trans (Nat.add_comm ..)
  have ev := fitBdry_realized_width (c := c.swap) top.hk0 v es
  change H+v.w_star ≤ c.Δ+(countGe v.a' 2+countGe v.b' 2-1) at ev
  rcases fitBdry_match_opposite_small top w v o p single with small | small
  · linarith only [ew,small,wpos,Nat.sub_add_cancel (by omega : 1 ≤ countGe w.a' 2+countGe w.b' 2)]
  · linarith only [ev,small,wpos,Nat.sub_add_cancel (by omega : 1 ≤ countGe v.a' 2+countGe v.b' 2)]

private lemma one_impossible {c : CaseIICtx} {j h : ℕ} (w : TrappedWitness c j)
    (hs : w.a'.length ≤ w.w_star) (big : c.Δ+(countGe w.b' h-(w.w_star+1-w.a'.length))<layerW c.F h)
    (small : layerW c.F h+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' h-1)) : False := by
  have hc := Nat.sub_add_cancel (Nat.le_succ_of_le hs)
  have hs1 := isValidSeq_length_pos w.ha'
  have pos := Nat.sub_add_cancel (hs1.trans (Nat.le_add_right w.a'.length (countGe w.b' h)))
  have diff : countGe w.b' h≤(countGe w.b' h-(w.w_star+1-w.a'.length))+(w.w_star+1-w.a'.length) :=
    sub_add_bound ..
  linarith only [hc,pos,small,diff,big]

/-- When the interior degree pairs fit under the extraction baseline, a
violation must be realized by the opposite endpoint. In particular its
original forest has strictly more stars below this height. -/
theorem fitBdry_match_violation_low_counts {c : CaseIICtx} {j h : ℕ} (hk : c.k=0)
    (w : TrappedWitness c j) (short : w.a'.length ≤ w.w_star) (hh : 1 ≤ h)
    (mixed : h ≤ 2 ∨ countGe c.n 2+countGe c.m 2 ≤ c.d+c.Δ+1)
    (big : c.Δ+(countGe w.b' h-(w.w_star+1-w.a'.length)) < layerW c.F h) :
    c.n.length-countGe c.n h < c.m.length-countGe c.m h := by
  have pos : 1 ≤ layerW c.F h := (Nat.zero_le _).trans_lt big
  obtain ⟨_,_,U,V,hu,hv,sum,_,_,eq⟩ := layerW_shiftFam_achieved_UV c.hn c.hm c.hS hh pos
  rw [hk,Nat.add_zero] at sum
  change layerW c.F h=countGe c.n U+countGe c.m V-c.d-1 at eq
  have raw : layerW c.F h+c.d+1=countGe c.n U+countGe c.m V := by omega
  have blue : c.n.length+countGe c.m h < layerW c.F h+c.d+1 := by
    by_contra! large
    let H := c.n.length+countGe c.m h-c.d-1
    have cap : H+c.d+1=countGe c.n 1+countGe c.m h := by
      rw [countGe_one_eq_length c.hn]
      dsimp only [H]
      omega
    have bound := fitBdry_realized_width hk w cap
    rw [countGe_one_eq_length w.ha'] at bound
    apply one_impossible w short big
    exact le_trans (Nat.add_le_add_right (by dsimp only [H]; omega) _) bound
  have u2 : 2 ≤ U := by
    by_contra! small
    rw [show U=1 by omega,show V=h by omega,countGe_one_eq_length c.hn] at raw
    omega
  have v1 : V=1 := by
    by_contra ne
    have a := countGe_antitone_nat c.n u2
    have b := countGe_antitone_nat c.m (show 2≤V by omega)
    omega
  rw [v1,show U=h by omega,countGe_one_eq_length c.hm] at raw
  have : countGe c.n h ≤ c.n.length := List.length_filter_le ..
  have : countGe c.m h ≤ c.m.length := List.length_filter_le ..
  omega

/-- Opposite violations at the same height would give conflicting comparisons
of the two low-degree counts. -/
theorem fitBdry_match_opposite_cover {c : CaseIICtx} {j k h : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v)
    (single : c.Ks.length=1) (hh : h ∈ Icc 2 c.D) (_hn : ¬IsZOCovered c h) :
    layerW c.F h ≤ c.Δ+(countGe w.b' h-(w.w_star+1-w.a'.length)) ∨
    layerW c.F h ≤ c.Δ+(countGe v.b' h-(v.w_star+1-v.a'.length)) := by
  by_contra! fails
  have cap := fitBdry_match_opposite_original top w v o p single
  have hh1 := (by decide : 1 ≤ 2).trans (mem_Icc.mp hh).1
  have left := fitBdry_match_violation_low_counts top.hk0 w
    ((Nat.le_add_right _ _).trans (fit_two w o)) hh1 (.inr cap) fails.1
  have right : c.swap.Δ+(countGe v.b' h-(v.w_star+1-v.a'.length)) < layerW c.swap.F h := by
    rw [swap_layerW_F]
    exact fails.2
  have rev := fitBdry_match_violation_low_counts (c := c.swap) top.hk0 v
    ((Nat.le_add_right _ _).trans (fit_two v p)) hh1
    (.inr ((Nat.add_comm (countGe c.m 2) (countGe c.n 2)).le.trans cap)) right
  exact (Nat.not_lt_of_ge left.le) rev

/-- Opposite violations force opposite strict orders of the original low-degree counts. -/
theorem fitBdry_match_opposite_crossing {c : CaseIICtx} {j k h r : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v)
    (z : FitBdryViolatingSlice w h) (y : FitBdryViolatingSlice v r)
    (single : c.Ks.length=1) :
    c.n.length-countGe c.n h < c.m.length-countGe c.m h ∧
      c.m.length-countGe c.m r < c.n.length-countGe c.n r := by
  have cap := fitBdry_match_opposite_original top w v o p single
  have get {t : CaseIICtx} {J H} (ht : CaseIITopData t) (f : TrappedWitness t J)
      (x : FitBdryOneFitOverflow f) (d : FitBdryViolatingSlice f H)
      (small : countGe t.n 2+countGe t.m 2 ≤ t.d+t.Δ+1) :=
    fitBdry_match_violation_low_counts ht.hk0 f ((Nat.le_add_right _ _).trans (fit_two f x))
      ((by decide : 1≤2).trans (mem_Icc.mp d.hh).1) (.inr small) d.hgt
  exact ⟨get top w o z cap,get top.swap v p y ((Nat.add_comm ..).le.trans cap)⟩

/-- Opposite violations belong to different heights in the one-component case. -/
theorem fitBdry_match_opposite_heights {c : CaseIICtx} {j k h r : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v)
    (z : FitBdryViolatingSlice w h) (y : FitBdryViolatingSlice v r)
    (single : c.Ks.length=1) : h ≠ r := by
  rintro rfl
  obtain ⟨left,right⟩ := fitBdry_match_opposite_crossing top w v o p z y single
  exact (Nat.lt_asymm left right)

end Erdos561
