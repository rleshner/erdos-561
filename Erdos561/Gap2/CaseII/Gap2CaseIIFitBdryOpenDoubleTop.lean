module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenDoubleShift
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenCutoff

public section

open Finset

namespace Erdos561

lemma fitBdry_source_drops {c : CaseIICtx} {a b : List ℕ}
    (hk : c.k=0) (m : (a,b) ∈ c.F) :
    ∃ t ∈ c.S, a=c.n.drop t ∧ b=c.m.drop (c.d-t) := by
  obtain ⟨_,t,ht,j,hj,ea,eb⟩ := mem_shiftFam_iff.mp m
  have jj : j=0 := Nat.le_zero.mp (hk ▸ hj)
  subst j
  dsimp only at ea eb
  refine ⟨t,ht,?_,?_⟩
  · rw [ea]; exact dropSeqIter_zero (fun y hy => c.hn.2.1 y (List.mem_of_mem_drop hy))
  · rw [eb,hk,Nat.sub_zero]; exact dropSeqIter_zero (fun y hy => c.hm.2.1 y (List.mem_of_mem_drop hy))

private lemma reserved_shift {c : CaseIICtx} {h : ℕ} (w : TrappedWitness c h)
    {t u : ℕ} (ht : t ∈ c.S) (hu : u ≤ c.X.card) : (t+w.W₁+w.w_star)+u ∈ c.S' := by
  have rest : t+(w.W₁+u) ∈ c.S_rest w.K_star := by
    apply mem_finsetAdd_iff.mpr
    refine ⟨t,ht,_,mem_achievableSet_iff.mpr ⟨w.Ks₁,?_,u,hu,rfl⟩,rfl⟩
    intro K hK
    have hh := mem_erase.mp (w.hKs₁ hK)
    exact List.mem_toFinset.mpr (c.hnd.mem_erase_iff.mpr ⟨hh.1,List.mem_toFinset.mp hh.2⟩)
  apply (c.mem_S'_iff_S_rest w.hK _).mpr
  exact Or.inr ⟨_,rest,by ac_rfl⟩

private lemma excludes_joint {c : CaseIICtx} {h : ℕ} (w : TrappedWitness c h)
    (hk : c.k=0) (hu : w.u=1) {z : ℕ} (hz : z ∈ c.S') (red : z<c.n.length)
    (blue : c.d+c.Δ-z<countGe c.m h) : False := by
  obtain ⟨_,x,hx,j,hj,ea,eb⟩ := mem_shiftFam_iff.mp w.hmem
  have jj : j=0 := Nat.le_zero.mp (hk ▸ hj)
  have hv : w.v=h := by linarith only [hu,w.huv]
  rw [← countGe_one_eq_length c.hn] at red
  apply untrapped_no_dom w hx hj ea eb hz red blue
  rw [hu,hv,hk,jj]
  exact ⟨le_rfl,le_rfl⟩

/-- At each source with more than the complementary component mass of blue stars
reaching the anchor, its original red sequence fits in the selected components. -/
theorem fitBdry_source_high_blue_length {c : CaseIICtx} {h : ℕ} (w : TrappedWitness c h)
    (hk : c.k=0) (hu : w.u=1) {a b : List ℕ} (m : (a,b)∈c.F)
    (blue : w.W₂ < countGe b h) : a.length ≤ w.W₁+w.w_star := by
  obtain ⟨t,ht,ea,eb⟩ := fitBdry_source_drops hk m
  let z := t+w.W₁+w.w_star
  have lower : c.n.length ≤ z := by
    by_contra! low
    have nz : z ≤ c.n.length-1 := by omega
    by_cases reach : c.n.length-1-z ≤ c.X.card
    · have e := Nat.add_sub_of_le nz
      exact fitBdry_double_missing_last w hk hu (e ▸ reserved_shift w ht reach)
    · have red : z+c.X.card < c.n.length := by omega
      have hq := reserved_shift w ht (le_refl c.X.card)
      have mass : w.W₁+w.w_star+w.W₂+c.X.card=c.Δ := w.hsumΔ
      have comp : c.d+c.Δ-(z+c.X.card)=(c.d-t)+w.W₂ := by
        dsimp only [z]
        linarith only [mass,Nat.sub_add_cancel (c.hS t ht),Nat.sub_add_cancel (c.hS' _ hq)]
      rw [eb,ns_countGe_drop_antitone c.hm.2.2] at blue
      apply excludes_joint w hk hu hq red
      rw [comp]
      omega
  rw [ea,List.length_drop]
  dsimp only [z] at lower
  omega

/-- Complementary component reserves separate the two source forests at both
anchor heights. This also applies to extractions with several components. -/
theorem fitBdry_opposite_anchor_counts {c : CaseIICtx} (hk : c.k=0) {j k : ℕ}
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v)
    (balance : v.W₁ ≤ w.W₂+c.X.card) :
    countGe w.a k ≤ v.W₂ ∧ v.W₂+c.X.card+2 ≤ countGe v.b k ∧
    countGe v.a j ≤ w.W₂ ∧ w.W₂+c.X.card+2 ≤ countGe w.b j := by
  have bound {d : CaseIICtx} {h : ℕ} (x : TrappedWitness d h) (ox : FitBdryOneFitOverflow x)
      (dk : d.k=0) {A B : List ℕ} (m : (A,B) ∈ d.F) (long : x.W₁+x.w_star < A.length) :
      countGe B h ≤ x.W₂ ∧ x.W₂+d.X.card+2 ≤ countGe x.b h := by
    have pos : 2 ≤ countGe (x.b.drop (x.W₂+d.X.card)) x.v := x.hyv_lo
    rw [show x.v=h by linarith only [ox.hu1,x.huv],ns_countGe_drop_antitone x.hb.2.2] at pos
    exact ⟨le_of_not_gt (fun hb => (Nat.not_le_of_lt long)
      (fitBdry_source_high_blue_length x dk ox.hu1 m hb)),by omega⟩
  have sw : c.swap.F=c.F.image Prod.swap := shiftFam_swap c.hS
  have wm : (w.b,w.a) ∈ c.swap.F := sw ▸ mem_image.mpr ⟨_,w.hmem,rfl⟩
  have vm : (v.b,v.a) ∈ c.F := by
    have m := v.hmem
    rw [sw,mem_image] at m
    obtain ⟨⟨A,B⟩,pq,e⟩ := m
    obtain ⟨rfl,rfl⟩ := Prod.mk_inj.mp e
    exact pq
  have same : w.w_star=v.w_star :=
    congrArg (fun n : ℕ => n/2) (le_antisymm (p.hK_max _ w.hK) (o.hK_max _ v.hK))
  have wm' : w.W₁+w.w_star+w.W₂+c.X.card=c.Δ := w.hsumΔ
  have vm' : v.W₁+v.w_star+v.W₂+c.X.card=c.Δ := v.hsumΔ
  have wo := o.ht_gt
  have vo := p.ht_gt
  change w.w_star+1 ≤ (w.b.drop (w.W₂+c.X.card)).length at wo
  change v.w_star+1 ≤ (v.b.drop (v.W₂+c.X.card)).length at vo
  rw [List.length_drop] at wo vo
  obtain ⟨red,blue⟩ := bound v p hk wm (by omega)
  exact ⟨red,blue,bound w o hk vm (by omega)⟩

/-- Balanced opposite overflows require two original shifts at least
`|X|+2` apart, even for an extraction with more than one component. -/
theorem fitBdry_opposite_shift_gap {c : CaseIICtx} (hk : c.k=0) {j k : ℕ}
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v)
    (balance : v.W₁ ≤ w.W₂+c.X.card) :
    ∃ i ∈ c.S, ∃ t ∈ c.S, t+c.X.card+2 ≤ i := by
  obtain ⟨i,hi,wa,_⟩ := fitBdry_k0_witness_shift w hk
  obtain ⟨z,hz,_,vb⟩ := fitBdry_k0_witness_shift v hk
  change z ∈ c.S.image (fun t => c.d-t) at hz
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
  change v.b=c.n.drop (c.d-(c.d-t)) at vb
  rw [Nat.sub_sub_self (c.hS t ht)] at vb
  obtain ⟨a,b,_⟩ := fitBdry_opposite_anchor_counts hk w v o p balance
  rw [wa,ns_countGe_drop_antitone c.hn.2.2] at a
  rw [vb,ns_countGe_drop_antitone c.hn.2.2] at b
  exact ⟨i,hi,t,ht,by omega⟩

/-- A global count bound on all original pairs above a trapped blue anchor. -/
theorem fitBdry_source_high_blue_counts {c : CaseIICtx} {h : ℕ} (w : TrappedWitness c h)
    (hk : c.k=0) (hu : w.u=1) {a b : List ℕ} (m : (a,b)∈c.F)
    (blue : w.W₂ < countGe b h) (U : ℕ) :
    countGe a U ≤ countGe w.a' U + w.W₁+(w.w_star-w.a'.length) := by
  obtain ⟨t,_,ea,_⟩ := fitBdry_source_drops hk m
  obtain ⟨i,_,ai,_⟩ := fitBdry_k0_witness_shift w hk
  have aw : w.a'=c.n.drop (i+w.W₁) := by
    change w.a.drop w.W₁=_; rw [ai,List.drop_drop]
  have len := fitBdry_source_high_blue_length w hk hu m blue
  rw [ea,List.length_drop] at len
  have pos := isValidSeq_length_pos w.ha'
  have eq : w.a'.length+(i+w.W₁)=c.n.length := by
    rw [aw,List.length_drop] at pos ⊢
    exact Nat.sub_add_cancel (by omega)
  have order : i≤t+(w.w_star-w.a'.length) := by omega
  have e : countGe w.a' U = countGe c.n U-(i+w.W₁) := by
    rw [aw,ns_countGe_drop_antitone c.hn.2.2]
  rw [ea,ns_countGe_drop_antitone c.hn.2.2,e]
  omega

lemma fitBdry_single_boundary_zero {c : CaseIICtx} {h : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c h) (single : c.Ks.length=1) : w.b_star=0 := by
  by_contra hn
  have ge : 1 ≤ (c.Ks.map (bdryDef c.G c.D)).sum :=
    le_trans (Nat.pos_of_ne_zero hn) (List.le_sum_of_mem (List.mem_map_of_mem w.hK))
  have := top.hb_pos_Ks2 ge
  omega

private lemma top_below_flat {c : CaseIICtx} {h : ℕ} (w : TrappedWitness c h)
    (hk : c.k=0) (o : FitBdryOneFitOverflow w) (single : c.Ks.length=1)
    (flat : w.a'.length=w.w_star) {a b : List ℕ} (m : (a,b)∈c.F)
    (red : 2 ≤ a[0]'(isValidSeq_length_pos (c.hF_val _ m).1)) :
    b[0]'(isValidSeq_length_pos (c.hF_val _ m).2) < h := by
  by_contra! high
  obtain ⟨z₁,z₂⟩ := fitBdry_single_rest_zero w single
  have ea := fitBdry_Ea_lt_c w o.hu1 o.hfitA o.hnotZO
  rw [flat] at ea
  have none : countGe w.a' 2 = 0 := by
    have e : countGe w.a' 2 ≤ excessSum w.a' := by
      simpa only [Nat.reduceSub,Nat.one_mul] using mul_countGe_le_excessSum w.ha' (by decide : 2≤2)
    omega
  have va := (c.hF_val _ m).1
  have vb := (c.hF_val _ m).2
  have ca := (getElem_ge_iff_lt_countGe va.2.2 (isValidSeq_length_pos va) 2).mp red
  have cb := (getElem_ge_iff_lt_countGe vb.2.2 (isValidSeq_length_pos vb) h).mp high
  have bound := fitBdry_source_high_blue_counts w hk o.hu1 m (z₂ ▸ cb) 2
  rw [flat,none,z₁,Nat.sub_self,Nat.zero_add] at bound
  exact Nat.not_lt_of_ge bound ca

/-- With one component and both fitting lists of full half-component length, the
two anchor height bounds exclude the genuine top pair. -/
theorem fitBdry_double_one_flat_close {c : CaseIICtx} {h r : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c h) (v : TrappedWitness c.swap r)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v) (single : c.Ks.length=1)
    (aw : w.a'.length=w.w_star) (av : v.a'.length=v.w_star) : c.Goal := by
  obtain ⟨a,b,m,ha,hb,hs,_⟩ := top.hex_top
  have ms : (b,a)∈c.swap.F := by
    rw [show c.swap.F=c.F.image Prod.swap from shiftFam_swap c.hS]
    exact mem_image.mpr ⟨(a,b),m,rfl⟩
  have loB := top_below_flat w top.hk0 o single aw m ha
  have loA := top_below_flat v top.hk0 p single av ms hb
  have ca := fitBdry_open_anchor_cutoff w top o
  have cb := fitBdry_open_anchor_cutoff v top.swap p
  rw [fitBdry_single_boundary_zero top w single,Nat.add_zero] at ca
  rw [fitBdry_single_boundary_zero top.swap v single,Nat.add_zero] at cb
  change 2*r ≤ c.D at cb
  exfalso
  linarith only [loA,loB,ca,cb,hs]

end Erdos561
