module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenFacts
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenContext
public import Erdos561.Gap2.CaseII.Gap2CaseIISwapRem

public section

open Finset

namespace Erdos561

private lemma length_of_drop {l a : List ℕ} {i : ℕ} (he : a = l.drop i) (hp : 1 ≤ a.length) :
    a.length+i=l.length := by
  rw [he,List.length_drop] at hp ⊢
  exact Nat.sub_add_cancel (by omega)

/-- Leaving exactly one original red entry is an unavailable shift in the
residual family at every trapped blue boundary. -/
theorem fitBdry_double_missing_last {c : CaseIICtx} {h : ℕ} (w : TrappedWitness c h)
    (hk : c.k=0) (hu : w.u=1) : c.n.length-1 ∉ c.S' := by
  intro hz
  have hv : w.v=h := by linarith only [w.huv,hu]
  obtain ⟨i,hi,ha,hb⟩ := fitBdry_k0_witness_shift w hk
  have ea : w.a'=c.n.drop (i+w.W₁) := by change w.a.drop w.W₁=_; rw [ha,List.drop_drop]
  have eb : w.b'=c.m.drop ((c.d-i)+(w.W₂+c.X.card)) := by
    change w.b.drop (w.W₂+c.X.card)=_; rw [hb,List.drop_drop]
  have an := length_of_drop ea (isValidSeq_length_pos w.ha')
  have bp : 1 ≤ countGe w.b' h := by
    have H := w.hyv_lo; change 2 ≤ countGe w.b' w.v at H; rw [hv] at H; exact (by decide : 1≤2).trans H
  have bn : countGe w.b' h+((c.d-i)+(w.W₂+c.X.card))=countGe c.m h := by
    rw [eb,ns_countGe_drop_antitone c.hm.2.2] at bp ⊢
    exact Nat.sub_add_cancel (Nat.le_of_lt (Nat.sub_pos_iff_lt.mp bp))
  have eq := w.hWh
  change layerW c.F h=(w.W₁+w.W₂+c.X.card)+(countGe w.a' w.u+countGe w.b' w.v-1) at eq
  rw [hu,hv,countGe_one_eq_length w.ha'] at eq
  have npos := isValidSeq_length_pos c.hn
  have W : layerW c.F h+c.d+1=c.n.length+countGe c.m h := by
    linarith only [an,bn,eq,Nat.sub_add_cancel (c.hS i hi),Nat.sub_add_cancel (bp.trans (Nat.le_add_left _ w.a'.length))]
  have trapped := (mem_trappedLayers_iff.mp w.hhT).2
  have hZ := c.hS' _ hz
  have B : c.d+c.Δ-(c.n.length-1)<countGe c.m h := by
    linarith only [W,trapped,Nat.sub_add_cancel npos,Nat.sub_add_cancel hZ,Nat.zero_le (layerW c.F' h)]
  have A : c.n.length-1<countGe c.n 1 := by rw [countGe_one_eq_length c.hn]; omega
  have gg := layerW_shiftFam_ge_of_UV c.hn c.hm c.hS' hz (k := c.k) (h := h)
    (le_trans (by decide : 1≤2) w.hh_bounds.1) le_rfl (le_trans (by decide) w.hh_bounds.1)
    (by rw [hk]; omega : 1+h=h+c.k+1) A B
  change countGe c.n 1+countGe c.m h-(c.d+c.Δ)-1 ≤ layerW c.F' h at gg
  rw [countGe_one_eq_length c.hn] at gg
  have ge : c.d+c.Δ<c.n.length+countGe c.m h := by linarith only [W,trapped,Nat.zero_le (layerW c.F' h)]
  have pos : 1 ≤ c.n.length+countGe c.m h-(c.d+c.Δ) := Nat.sub_pos_of_lt ge
  linarith only [gg,W,trapped,Nat.sub_add_cancel pos,Nat.sub_add_cancel (Nat.le_of_lt ge)]

lemma fitBdry_single_rest_zero {c : CaseIICtx} {h : ℕ} (w : TrappedWitness c h) (single : c.Ks.length=1) :
    w.W₁=0 ∧ w.W₂=0 := by
  obtain ⟨K,hK⟩ := List.length_eq_one_iff.mp single
  have eq : w.K_star=K := by have h := w.hK; simpa only [hK,List.mem_singleton] using h
  have ee : c.Ks.toFinset.erase w.K_star=∅ := by simp only [hK,eq,List.toFinset_cons,List.toFinset_nil,insert_empty_eq,erase_singleton]
  have aa : w.Ks₁=∅ := Finset.subset_empty.mp (ee ▸ w.hKs₁)
  change (∑ K ∈ w.Ks₁, K.card/2)=0 ∧ (∑ K ∈ (c.Ks.toFinset.erase w.K_star) \ w.Ks₁,K.card/2)=0
  rw [ee,aa]
  exact ⟨rfl,rfl⟩

lemma fitBdry_source_add_reserve {c : CaseIICtx} {h : ℕ} (w : TrappedWitness c h)
    {i u : ℕ} (hi : i ∈ c.S) (hu : u ≤ c.X.card) : i+(w.w_star+u) ∈ c.S' := by
  apply mem_finsetAdd_iff.mpr
  refine ⟨i,hi,w.w_star+u,mem_achievableSet_iff.mpr ⟨{w.K_star},?_,u,hu,?_⟩,rfl⟩
  · exact singleton_subset_iff.mpr (List.mem_toFinset.mpr w.hK)
  · rw [sum_singleton]; rfl

/-- With a single component, opposite overflows force a hole in the original
source shifts, even after thickening each source by every number up to `|X|`.
The hole lies strictly below one actual source and at least `|X|` above another. -/
theorem fitBdry_double_one_gap {c : CaseIICtx} {h r : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c h) (v : TrappedWitness c.swap r)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v) (single : c.Ks.length=1) :
    ∃ i ∈ c.S, ∃ j ∈ c.S, ∃ q, j+c.X.card ≤ q ∧ q < i ∧ q+w.w_star+1=c.n.length ∧
      ∀ t ∈ c.S, ¬(t ≤ q ∧ q ≤ t+c.X.card) := by
  obtain ⟨i,hi,ha,_⟩ := fitBdry_k0_witness_shift w top.hk0
  obtain ⟨u,hu,_,hb⟩ := fitBdry_k0_witness_shift v top.hk0
  change u ∈ c.S.image (fun z => c.d-z) at hu
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
  have i0 := (fitBdry_single_rest_zero w single).1
  have j0 := (fitBdry_single_rest_zero v single).2
  have wa : w.a'=c.n.drop i := by change w.a.drop w.W₁=_; rw [i0,List.drop_zero,ha]
  have vb : v.b'=c.n.drop (j+c.X.card) := by
    change v.b.drop (v.W₂+c.X.card)=_; rw [j0,Nat.zero_add,hb,List.drop_drop]
    change c.n.drop ((c.d-(c.d-j))+c.X.card)=_; rw [Nat.sub_sub_self (c.hS j hj)]
  have lenA := length_of_drop wa (isValidSeq_length_pos w.ha')
  have lenB := length_of_drop vb (isValidSeq_length_pos v.hb')
  have hw : w.w_star=v.w_star := congrArg (fun n : ℕ => n/2) (le_antisymm (p.hK_max _ w.hK) (o.hK_max _ v.hK))
  have hs : w.a'.length≤w.w_star := by linarith only [o.hfitA,w.hK_card,Nat.zero_le (excessSum w.a')]
  have hlen : w.w_star+1≤c.n.length := by linarith only [p.ht_gt,hw,lenB,Nat.zero_le (j+c.X.card)]
  let q := c.n.length-(w.w_star+1)
  have qsum : q+(w.w_star+1)=c.n.length := Nat.sub_add_cancel hlen
  refine ⟨i,hi,j,hj,q,by linarith only [lenB,p.ht_gt,hw,qsum],by linarith only [lenA,hs,qsum],by linarith only [qsum],?_⟩
  rintro t ht ⟨tl,th⟩
  have rem := Nat.sub_add_cancel tl
  have hv : q-t≤c.X.card := by linarith only [rem,th]
  have he : t+(w.w_star+(q-t))=c.n.length-1 := by linarith only [rem,qsum,Nat.sub_add_cancel (isValidSeq_length_pos c.hn)]
  exact fitBdry_double_missing_last w top.hk0 o.hu1 (he ▸ fitBdry_source_add_reserve w ht hv)

/-- No opposite overflows occur for one distinguished component when the
source shifts fill the interval between their endpoints after adding `0..|X|`. -/
theorem fitBdry_double_one_interval_close {c : CaseIICtx} {h r : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c h) (v : TrappedWitness c.swap r)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v) (single : c.Ks.length=1)
    (fill : ∀ i ∈ c.S, ∀ j ∈ c.S, ∀ q, j+c.X.card ≤ q → q < i → ∃ t ∈ c.S, t≤q ∧ q≤t+c.X.card) : c.Goal := by
  obtain ⟨i,hi,j,hj,q,lo,up,_,absent⟩ := fitBdry_double_one_gap top w v o p single
  obtain ⟨t,ht,mem⟩ := fill i hi j hj q lo up
  exact False.elim (absent t ht mem)

private lemma boundary_bracket {c : CaseIICtx} {h : ℕ} (w : TrappedWitness c h)
    (hk : c.k=0) (o : FitBdryOneFitOverflow w) :
    ∃ z ∈ c.S', z+w.w_star ∈ c.S' ∧ z < c.n.length-1 ∧ c.n.length-1 < z+w.w_star ∧
      c.d+c.Δ+w.b'.length=z+w.w_star+c.m.length := by
  obtain ⟨i,hi,ha,hb⟩ := fitBdry_k0_witness_shift w hk
  let z := i+w.W₁
  have rest : z ∈ c.S_rest w.K_star := fitBdry_shift_mem_S_rest w hi
  have a : w.a'=c.n.drop z := by change w.a.drop w.W₁=_; rw [ha,List.drop_drop]
  have b : w.b'=c.m.drop ((c.d-i)+(w.W₂+c.X.card)) := by change w.b.drop (w.W₂+c.X.card)=_; rw [hb,List.drop_drop]
  have la := length_of_drop a (isValidSeq_length_pos w.ha')
  have lb := length_of_drop b (isValidSeq_length_pos w.hb')
  have s : w.a'.length ≤ w.w_star := by linarith only [o.hfitA,w.hK_card,Nat.zero_le (excessSum w.a')]
  have s2 : 2 ≤ w.a'.length := by
    have hx := w.hxu_lo
    change c.X.card+2 ≤ countGe w.a' w.u at hx
    rw [o.hu1,countGe_one_eq_length w.ha'] at hx
    linarith only [hx,Nat.zero_le c.X.card]
  have ht : w.W₁+w.w_star+w.W₂+c.X.card=c.Δ := w.hsumΔ
  refine ⟨z,(c.mem_S'_iff_S_rest w.hK _).mpr (.inl rest),
    (c.mem_S'_iff_S_rest w.hK _).mpr (.inr ⟨z,rest,rfl⟩),?_,?_,?_⟩
  · linarith only [la,s2,Nat.sub_add_cancel (isValidSeq_length_pos c.hn)]
  · linarith only [la,s,Nat.sub_add_cancel (isValidSeq_length_pos c.hn)]
  · dsimp only [z]; linarith only [lb,ht,Nat.sub_add_cancel (c.hS i hi)]

/-- The missing red position lies strictly between two achievable residual shifts. -/
theorem fitBdry_one_interior_hole {c : CaseIICtx} {h : ℕ} (w : TrappedWitness c h)
    (hk : c.k=0) (o : FitBdryOneFitOverflow w) :
    ∃ i ∈ c.S', ∃ j ∈ c.S', i<c.n.length-1 ∧ c.n.length-1<j ∧ c.n.length-1 ∉ c.S' := by
  obtain ⟨z,hz,he,ha,hb,_⟩ := boundary_bracket w hk o
  exact ⟨z,hz,z+w.w_star,he,ha,hb,fitBdry_double_missing_last w hk o.hu1⟩

private lemma reflected (c : CaseIICtx) {y : ℕ} (hy : y ≤ c.d+c.Δ) :
    y ∈ c.swap.S' ↔ c.d+c.Δ-y ∈ c.S' := by
  have eq : c.swap.S'=c.S'.image (fun z => c.d+c.Δ-z) := by
    ext z
    simp only [CaseIICtx.S',mem_finsetAdd_iff,Finset.mem_image,CaseIICtx.swap]
    constructor
    · rintro ⟨_,⟨x,hx,rfl⟩,b,hb,rfl⟩
      have bh : b≤c.Δ := achievableSet_le_delta c.hnd hb
      have hsym := CaseIICtx.caseII_achievableSet_symm c.hnd c.X hb
      refine ⟨x+(c.Δ-b),⟨x,hx,c.Δ-b,hsym,rfl⟩,?_⟩
      have xh := c.hS x hx
      change c.d+c.Δ-(x+(c.Δ-b))=c.d-x+b; omega
    · rintro ⟨_,⟨x,hx,b,hb,rfl⟩,rfl⟩
      have bh : b≤c.Δ := achievableSet_le_delta c.hnd hb
      have hsym := CaseIICtx.caseII_achievableSet_symm c.hnd c.X hb
      refine ⟨c.d-x,⟨x,hx,rfl⟩,c.Δ-b,hsym,?_⟩
      have xh := c.hS x hx
      change c.d-x+(c.Δ-b)=c.d+c.Δ-(x+b); omega
  rw [eq,mem_image]
  constructor
  · rintro ⟨z,hz,rfl⟩; rwa [Nat.sub_sub_self (c.hS' z hz)]
  · intro h; exact ⟨_,h,Nat.sub_sub_self hy⟩

/-- Two missing positions between three achievable residual shifts. -/
@[expose] def FitBdryTwoGaps (S : Finset ℕ) : Prop :=
  ∃ l ∈ S, ∃ a, a ∉ S ∧ ∃ m ∈ S, ∃ b, b ∉ S ∧ ∃ r ∈ S, l<a ∧ a<m ∧ m<b ∧ b<r

/-- Opposite overflowing boundaries force at least three runs of consecutive
achievable shifts, even when their distinguished components differ. -/
theorem fitBdry_double_two_gaps {c : CaseIICtx} {h r : ℕ} (w : TrappedWitness c h)
    (v : TrappedWitness c.swap r) (hk : c.k=0) (o : FitBdryOneFitOverflow w)
    (p : FitBdryOneFitOverflow v) : FitBdryTwoGaps c.S' := by
  obtain ⟨m,hm,hr,hmb,hbr,eq⟩ := boundary_bracket w hk o
  obtain ⟨t,_,ht,_,h',_⟩ := boundary_bracket v hk p
  change c.m.length-1 < t+v.w_star at h'
  have hi : t+v.w_star ≤ c.d+c.Δ := c.swap.hS' _ ht
  have ahi := (Nat.le_of_lt h').trans hi
  let l := c.d+c.Δ-(t+v.w_star)
  let a := c.d+c.Δ-(c.m.length-1)
  have ha : a ∉ c.S' := fun yes => fitBdry_double_missing_last v hk p.hu1 ((reflected c ahi).mpr yes)
  have hl : l ∈ c.S' := (reflected c hi).mp ht
  have lta : l < a := by dsimp only [a,l]; linarith only [h',Nat.sub_add_cancel hi,Nat.sub_add_cancel ahi]
  have am : a ≤ m := by
    dsimp only [a]
    linarith only [eq,o.ht_gt,Nat.sub_add_cancel ahi,Nat.sub_add_cancel (isValidSeq_length_pos c.hm)]
  exact ⟨l,hl,a,ha,m,hm,c.n.length-1,fitBdry_double_missing_last w hk o.hu1,m+w.w_star,hr,
    lta,lt_of_le_of_ne am (fun e => ha (e ▸ hm)),hmb,hbr⟩

private lemma tight_source {c : CaseIICtx} {h r : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c h) (v : TrappedWitness c.swap r)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v) (single : c.Ks.length=1)
    (tiny : c.d ≤ c.X.card+2) : c.n.length=c.d+w.w_star ∧ ∀ t ∈ c.S, t=0 ∨ t=c.d := by
  obtain ⟨i,hi,j,hj,q,lo,up,eq,miss⟩ := fitBdry_double_one_gap top w v o p single
  have strict : j+c.X.card < q := lt_of_le_of_ne lo (fun he => miss j hj ⟨(Nat.le_add_right ..).trans lo,he.ge⟩)
  have bound := c.hS i hi
  have qd : q+1=c.d := by omega
  refine ⟨by linarith only [eq,qd],?_⟩
  intro t ht
  by_cases zero : t=0
  · exact .inl zero
  right
  by_contra dif
  have tl := c.hS t ht
  exact miss t ht ⟨by omega,by omega⟩

private lemma short_at_top {c : CaseIICtx} {h : ℕ} (w : TrappedWitness c h)
    (hk : c.k=0) (o : FitBdryOneFitOverflow w) (single : c.Ks.length=1)
    (len : c.n.length=c.d+w.w_star) : countGe c.n 2 ≤ c.d := by
  obtain ⟨i,hi,ha,_⟩ := fitBdry_k0_witness_shift w hk
  have wa : w.a'=c.n.drop i := by change w.a.drop w.W₁=_; rw [(fitBdry_single_rest_zero w single).1,List.drop_zero,ha]
  have la := length_of_drop wa (isValidSeq_length_pos w.ha')
  have hs : w.a'.length ≤ w.w_star := by linarith only [o.hfitA,w.hK_card,Nat.zero_le (excessSum w.a')]
  have se : w.a'.length=w.w_star := by linarith only [la,len,hs,c.hS i hi]
  have tiny := fitBdry_Ea_lt_c w o.hu1 o.hfitA o.hnotZO
  have E : excessSum w.a'=0 := by rw [se] at tiny; omega
  have lim : countGe w.a' 2 ≤ excessSum w.a' := by
    simpa only [Nat.reduceSub,Nat.one_mul] using mul_countGe_le_excessSum w.ha' (by decide : 2≤2)
  rw [E,wa,ns_countGe_drop_antitone c.hn.2.2] at lim
  exact (Nat.sub_eq_zero_iff_le.mp (Nat.eq_zero_of_le_zero lim)).trans (c.hS i hi)

private lemma top_shift {c : CaseIICtx} (top : CaseIITopData c) :
    ∃ t ∈ c.S, t < countGe c.n 2 ∧ c.d-t < countGe c.m 2 := by
  obtain ⟨a,b,m,ha,hb,_,_⟩ := top.hex_top
  have va := (c.hF_val _ m).1
  have vb := (c.hF_val _ m).2
  have ca := (getElem_ge_iff_lt_countGe va.2.2 (isValidSeq_length_pos va) 2).mp ha
  have cb := (getElem_ge_iff_lt_countGe vb.2.2 (isValidSeq_length_pos vb) 2).mp hb
  obtain ⟨_,t,ht,j,hj,ea,eb⟩ := mem_shiftFam_iff.mp m
  have jj : j=0 := Nat.le_zero.mp (top.hk0 ▸ hj)
  subst j
  change a=dropSeqIter (c.n.drop t) 0 at ea
  change b=dropSeqIter (c.m.drop (c.d-t)) (c.k-0) at eb
  rw [dropSeqIter_zero (fun y hy => c.hn.2.1 y (List.mem_of_mem_drop hy))] at ea
  rw [top.hk0,Nat.sub_zero,dropSeqIter_zero (fun y hy => c.hm.2.1 y (List.mem_of_mem_drop hy))] at eb
  rw [ea,ns_countGe_drop_antitone c.hn.2.2] at ca
  rw [eb,ns_countGe_drop_antitone c.hm.2.2] at cb
  exact ⟨t,ht,Nat.sub_pos_iff_lt.mp ca,Nat.sub_pos_iff_lt.mp cb⟩

/-- Even sparse sources exclude double overflow for one component when the delete-set
size is within two of the original shift parameter. The two extreme sources would
both have a short sequence consisting of ones, excluding the required top pair. -/
theorem fitBdry_double_one_small_close {c : CaseIICtx} {h r : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c h) (v : TrappedWitness c.swap r)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v) (single : c.Ks.length=1)
    (tiny : c.d ≤ c.X.card+2) : c.Goal := by
  obtain ⟨nlen,ends⟩ := tight_source top w v o p single tiny
  have alt : ∃ u : TrappedWitness c.swap.swap h, FitBdryOneFitOverflow u := by
    rw [swap_swap_eq]; exact ⟨w,o⟩
  obtain ⟨u,ou⟩ := alt
  obtain ⟨mlen,_⟩ := tight_source top.swap v u p ou single tiny
  have n2 := short_at_top w top.hk0 o single nlen
  have m2 := short_at_top v top.hk0 p single mlen
  change countGe c.m 2 ≤ c.d at m2
  obtain ⟨t,ht,nt,mt⟩ := top_shift top
  exfalso
  rcases ends t ht with rfl | rfl
  · rw [Nat.sub_zero] at mt; exact (Nat.not_lt_of_ge m2) mt
  · exact (Nat.not_lt_of_ge n2) nt

end Erdos561
