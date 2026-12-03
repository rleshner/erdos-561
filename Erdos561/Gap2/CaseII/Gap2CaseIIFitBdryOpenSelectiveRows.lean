module
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenOppositeBudget
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenSelectiveMixed
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenExtremeFrontier
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenMixedWindowThree
public section
namespace Erdos561
open Finset
open scoped Classical

@[expose] noncomputable def fitBdrySelected (c : CaseIICtx) (K : Finset (Fin c.N)) (p : ℕ) :=
  shiftFam (cappedRemQ c.n (K.card/2) (bdryDef c.G c.D K) p)
    (cappedRemQ c.m (K.card/2) (bdryDef c.G c.D K) p) (c.d+p) (finsetAdd c.S {0,p}) 0

private lemma capped_loss {n : List ℕ} (hn : IsValidSeq n) {k b p h : ℕ}
    (hp : 1≤p) (pdef : p=gap2Q k b 2) (hh : 1≤h) :
    countGe n h ≤ countGe (cappedRemQ n k b p) h+(if h=1 then k-p else 0) := by
  have spec := (cappedRemQ_spec hn k b p hp).2 h hh
  by_cases pos : 0<countGe n h
  · have raw := exactRemQKCount_ge_sub n k b 0 (v:=h) le_rfl (le_headD_of_countGe_pos hn pos)
    simp only [if_neg (by omega : ¬h≤0),Nat.sub_zero] at raw
    by_cases one : h=1
    · have := min_le_left k (gap2Q k b h)
      rw [spec,if_pos one]
      omega
    · have q := gap2Q_anti k b (by omega : 2≤h)
      rw [spec,if_neg one]
      omega
  · omega

lemma fitBdry_selected_cell {c : CaseIICtx} {K : Finset (Fin c.N)} {p h u v z : ℕ}
    (hp : 1≤p) (pdef : p=gap2Q (K.card/2) (bdryDef c.G c.D K) 2)
    (hz : z∈c.S) (hu : 1≤u) (hv : 1≤v) (eq : u+v=h+1)
    (use : ∃ d0, (d0=0 ∨ d0=p) ∧
      z+d0+(if u=1 then K.card/2-p else 0)<countGe c.n u ∧
      (c.d-z)+(p-d0)+(if v=1 then K.card/2-p else 0)<countGe c.m v) :
    countGe c.n u+countGe c.m v-c.d-1 ≤ layerW (fitBdrySelected c K p) h+p+
      (if u=1 then K.card/2-p else 0)+(if v=1 then K.card/2-p else 0) := by
  obtain ⟨d0,dich,r,b⟩ := use
  let a := cappedRemQ c.n (K.card/2) (bdryDef c.G c.D K) p
  let m := cappedRemQ c.m (K.card/2) (bdryDef c.G c.D K) p
  have va : IsValidSeq a := (cappedRemQ_spec c.hn _ _ _ hp).1
  have vb : IsValidSeq m := (cappedRemQ_spec c.hm _ _ _ hp).1
  have size : d0≤p := by omega
  have zd := c.hS z hz
  have capA := capped_loss c.hn hp pdef hu
  have capB := capped_loss c.hm hp pdef hv
  change countGe c.n u ≤ countGe a u+_ at capA
  change countGe c.m v ≤ countGe m v+_ at capB
  have mz : z+d0 ∈ finsetAdd c.S {0,p} := mem_finsetAdd_iff.mpr
    ⟨z,hz,d0,by simpa only [mem_insert,mem_singleton] using dich,rfl⟩
  have bd (i) (hi : i∈finsetAdd c.S {0,p}) : i≤c.d+p := by
    obtain ⟨x,xs,f,fs,rfl⟩ := mem_finsetAdd_iff.mp hi
    have fs' : f=0 ∨ f=p := by simpa only [mem_insert,mem_singleton] using fs
    have := c.hS x xs
    omega
  have row := layerW_shiftFam_ge_of_UV (k:=0) va vb bd mz (by omega : 1≤h)
    hu hv (by omega) (by omega : _ < countGe a u) (by omega : _ < countGe m v)
  change countGe a u+countGe m v-(c.d+p)-1≤layerW (fitBdrySelected c K p) h at row
  omega

private theorem attained {c : CaseIICtx} {h : ℕ} (top : CaseIITopData c)
    (hh : 1≤h) (positive : 1≤layerW c.F h) :
    ∃ z ∈ c.S, ∃ u v, 1≤u ∧ 1≤v ∧ u+v=h+1 ∧
      z<countGe c.n u ∧ c.d-z<countGe c.m v ∧
      layerW c.F h=countGe c.n u+countGe c.m v-c.d-1 := by
  obtain ⟨z,hm,u,v,hu,hv,eq,ar,bl,width⟩ := layerW_shiftFam_achieved_UV c.hn c.hm c.hS hh positive
  rw [top.hk0,Nat.add_zero] at eq
  exact ⟨z,hm,u,v,hu,hv,eq,ar,bl,width⟩

lemma fitBdry_selected_source {c : CaseIICtx} (top : CaseIITopData c)
    {K : Finset (Fin c.N)} {p h u v : ℕ} (hp : 1≤p)
    (pdef : p=gap2Q (K.card/2) (bdryDef c.G c.D K) 2)
    (hu : 1≤u) (hv : 1≤v) (eq : u+v=h+1)
    {A B : List ℕ} (mem : (A,B)∈c.F)
    (dom : layerW c.F h≤countGe c.n u+countGe c.m v-c.d-1)
    (use : ∃ d0, (d0=0 ∨ d0=p) ∧ (d0+(if u=1 then K.card/2-p else 0))<countGe A u ∧
      p-d0+(if v=1 then K.card/2-p else 0)<countGe B v) :
    layerW c.F h ≤ layerW (fitBdrySelected c K p) h+p+
      (if u=1 then K.card/2-p else 0)+(if v=1 then K.card/2-p else 0) := by
  obtain ⟨z,hz,aw,bw⟩ := fitBdry_source_drops top.hk0 mem
  obtain ⟨d0,d,r,b⟩ := use
  rw [aw,ns_countGe_drop_antitone c.hn.2.2] at r
  rw [bw,ns_countGe_drop_antitone c.hm.2.2] at b
  exact dom.trans (fitBdry_selected_cell hp pdef hz hu hv eq ⟨d0,d,by omega,by omega⟩)

lemma fitBdry_selected_high {c : CaseIICtx} (top : CaseIITopData c)
    {K : Finset (Fin c.N)} {p h : ℕ} (hp : 1≤p) (pk : p≤K.card/2)
    (pdef : p=gap2Q (K.card/2) (bdryDef c.G c.D K) 2) (hh : 3≤h)
    (tall : 3*(K.card/2) ≤ 2*layerW c.F h) (mid : 2*p≤layerW c.F h) :
    layerW c.F h≤layerW (fitBdrySelected c K p) h+K.card/2 := by
  obtain ⟨z,hz,u,v,hu,hv,eq,r,b,width⟩ := attained (h:=h) top (by omega) (by omega)
  by_cases u1 : u=1
  · subst u
    have vh : v=h := by omega
    subst v
    let A := c.n.drop z
    let B := c.m.drop (c.d-z)
    have mem : (A,B)∈c.F := shiftFam_mem_of_positive_counts c.hn c.hm top.hk0 hz r b
    have a : countGe A 1=c.n.length-z := by
      change countGe (c.n.drop z) 1=_
      rw [ns_countGe_drop_antitone c.hn.2.2,countGe_one_eq_length c.hn]
    have al : countGe A 1=A.length := countGe_one_eq_length (c.hF_val _ mem).1
    have bl : countGe B h=countGe c.m h-(c.d-z) := ns_countGe_drop_antitone c.hm.2.2 _ _
    have bp : 1≤countGe B h := by omega
    have parity := fitBdry_source_parity_count top mem h
    have bound := Nat.mul_le_mul_right (countGe B h) (show 2≤2*((h-1)/2) by omega)
    rw [countGe_one_eq_length c.hn] at r width
    have zd := c.hS z hz
    apply (fitBdry_selected_source (h:=h) top hp pdef (Nat.le_refl 1) (by omega : 1≤h) (by omega) mem
      (by rw [countGe_one_eq_length c.hn]; exact width.le) ⟨p,Or.inr rfl,by simp only [ite_true]; omega,
      by simp only [if_neg (show h≠1 by omega),Nat.add_zero,Nat.sub_self]; omega⟩).trans
    simp only [ite_true, if_neg (show h≠1 by omega),Nat.add_zero]; omega
  by_cases v1 : v=1
  · subst v
    have uh : u=h := by omega
    subst u
    let A := c.n.drop z
    let B := c.m.drop (c.d-z)
    have mem : (A,B)∈c.F := shiftFam_mem_of_positive_counts c.hn c.hm top.hk0 hz r b
    have ms : (B,A)∈c.swap.F := by
      rw [show c.swap.F=c.F.image Prod.swap from shiftFam_swap c.hS]; exact mem_image.mpr ⟨_,mem,rfl⟩
    have ar : countGe A h=countGe c.n h-z := ns_countGe_drop_antitone c.hn.2.2 _ _
    have ap : 1≤countGe A h := by omega
    have bl : countGe B 1=c.m.length-(c.d-z) := by
      change countGe (c.m.drop _) 1=_
      rw [ns_countGe_drop_antitone c.hm.2.2,countGe_one_eq_length c.hm]
    have bc : countGe B 1=B.length := countGe_one_eq_length (c.hF_val _ mem).2
    have parity := fitBdry_source_parity_count top.swap ms h
    have bound := Nat.mul_le_mul_right (countGe A h) (show 2≤2*((h-1)/2) by omega)
    rw [countGe_one_eq_length c.hm] at b width
    have zd := c.hS z hz
    apply (fitBdry_selected_source (h:=h) top hp pdef (by omega : 1≤h) (Nat.le_refl 1) (by omega) mem
      (by rw [countGe_one_eq_length c.hm]; exact width.le) ⟨0,Or.inl rfl,by simp only [if_neg (show h≠1 by omega),Nat.add_zero]; omega,
      by simp only [Nat.sub_zero, ite_true]; omega⟩).trans
    simp only [ite_true, if_neg (show h≠1 by omega),Nat.add_zero]; omega
  · have hit : ∃ d0, (d0=0 ∨ d0=p) ∧ z+d0<countGe c.n u ∧ c.d-z+(p-d0)<countGe c.m v := by
      have zd := c.hS z hz
      by_cases ax : z+p<countGe c.n u
      · exact ⟨p,Or.inr rfl,ax,by omega⟩
      exact ⟨0,Or.inl rfl,by omega,by omega⟩
    have low := fitBdry_selected_cell (h:=h) hp pdef hz hu hv eq (by simpa only [if_neg u1,if_neg v1,Nat.add_zero] using hit)
    simp only [if_neg u1,if_neg v1,Nat.add_zero] at low
    omega

private lemma selected_one {c : CaseIICtx} {j : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) {K : Finset (Fin c.N)} {p : ℕ}
    (big : w.w_star+2≤countGe w.b' 2) (low : K.card/2-p<w.a'.length)
    (small : K.card/2≤w.w_star) (hp : 1≤p) (pk : p≤K.card/2)
    (pdef : p=gap2Q (K.card/2) (bdryDef c.G c.D K) 2) :
    layerW c.F 1 ≤ layerW (fitBdrySelected c K p) 1+K.card/2+(K.card/2-p) := by
  by_cases positive : 1≤layerW c.F 1
  swap
  · omega
  obtain ⟨_,_,u,v,hu,hv,eq,_,_,width⟩ := attained top le_rfl positive
  have u1 : u=1 := by omega
  have v1 : v=1 := by omega
  rw [u1,v1] at width
  have al : w.a'.length≤w.a.length := by change (w.a.drop _).length≤_; simp
  have bt : countGe w.b' 2≤w.b'.length := List.length_filter_le ..
  have bl : w.b'.length≤w.b.length := by change (w.b.drop _).length≤_; simp
  have b := fitBdry_selected_source (h:=1) top hp pdef le_rfl le_rfl rfl w.hmem width.le
    ⟨0,Or.inl rfl,by rw [countGe_one_eq_length w.ha]; simp; omega,
      by rw [countGe_one_eq_length w.hb]; simp; omega⟩
  simpa only [ite_true, Nat.add_assoc,Nat.add_sub_of_le pk] using b

private lemma selected_donor {c : CaseIICtx} {j r : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (z : FitBdryViolatingSlice w r)
    (hno : ∀ h∈c.T, ¬IsZOCovered c h → ∀ v : TrappedWitness c h, v.v≠1)
    {K : Finset (Fin c.N)} {p : ℕ} (hp : 1≤p) (pk : p≤K.card/2)
    (pdef : p=gap2Q (K.card/2) (bdryDef c.G c.D K) 2)
    (mass : 2*(K.card/2)≤c.Δ) :
    layerW c.F r≤layerW (fitBdrySelected c K p) r+p := by
  obtain ⟨u,v,hu,hv,eq,bound,raw,t,ht,ar,bl⟩ := fitBdry_nonZO_uv_with_source top.hk0 w hno z.hh z.hnotZO
  have gt := z.hgt
  have short : w.a'.length≤w.w_star := by linarith only [o.hfitA,w.hK_card,Nat.zero_le (excessSum w.a')]
  have u2 : u≠1 := by
    rintro rfl
    have vr : v=r := by omega
    rw [vr,countGe_one_eq_length w.ha'] at bound
    omega
  have v2 : v≠1 := by omega
  have td := c.hS t ht
  have use : ∃ d0, (d0=0 ∨ d0=p) ∧ t+d0<countGe c.n u ∧ c.d-t+(p-d0)<countGe c.m v := by
    by_cases a : t+p<countGe c.n u
    · exact ⟨p,Or.inr rfl,a,by omega⟩
    exact ⟨0,Or.inl rfl,by omega,by omega⟩
  have pay := fitBdry_selected_cell (h:=r) hp pdef ht hu (by omega : 1≤v) eq
    (by simpa only [if_neg u2,if_neg v2,Nat.add_zero] using use)
  simp only [if_neg u2,if_neg v2,Nat.add_zero] at pay
  omega

private lemma selected_two {c : CaseIICtx} {K : Finset (Fin c.N)} {p j : ℕ}
    (top : CaseIITopData c) (w : TrappedWitness c j)
    (big : w.w_star+2≤countGe w.b' 2)
    (low : K.card/2-p < w.a'.length-countGe w.a' 2) (small : K.card/2≤w.w_star)
    (hp : 1≤p) (pk : p≤K.card/2) (pdef : p=gap2Q (K.card/2) (bdryDef c.G c.D K) 2)
    (wide : 2*(K.card/2)<layerW c.F 2) :
    layerW c.F 2 ≤ layerW (fitBdrySelected c K p) 2+K.card/2 := by
  obtain ⟨z,hz,u,v,hu,hv,sum,red,blue,width⟩ := attained top (h:=2) (by decide) (by omega)
  obtain ⟨i,hi,aw,bw⟩ := fitBdry_k0_witness_shift w top.hk0
  have nle : countGe c.n 2 ≤ c.n.length := List.length_filter_le ..
  have mle : countGe c.m 2 ≤ c.m.length := List.length_filter_le ..
  have redtail : w.a'=c.n.drop (i+w.W₁) := by change w.a.drop w.W₁=_; rw [aw,List.drop_drop]
  have short := low
  rw [redtail,List.length_drop,ns_countGe_drop_antitone c.hn.2.2] at short
  have enough : K.card/2-p < w.a.length := by rw [aw,List.length_drop]; omega
  have bluecnt : p<countGe w.b 2 := by
    change _ ≤ countGe (w.b.drop (w.W₂+c.X.card)) 2 at big
    rw [ns_countGe_drop_antitone w.hb.2.2] at big
    omega
  have ai : i<countGe c.n 1 := by
    have a := isValidSeq_length_pos w.ha
    rw [countGe_one_eq_length c.hn,aw,List.length_drop] at *; omega
  have bi : c.d-i<countGe c.m 2 := by rw [bw,ns_countGe_drop_antitone c.hm.2.2] at bluecnt; omega
  have base := layerW_shiftFam_ge_of_UV (h:=2) (k:=c.k) c.hn c.hm c.hS hi (by decide)
    (U:=1) (V:=2) (by decide) (by decide) (by rw [top.hk0]) ai bi
  change _≤layerW c.F 2 at base
  by_cases one : u=1
  · rw [one,show v=2 by omega] at width
    have a := fitBdry_selected_source top hp pdef (by decide : 1≤1) (by decide : 1≤2)
      (by decide : 1+2=2+1) w.hmem width.le
      (by refine ⟨0,.inl rfl,?_,?_⟩ <;> simp only [if_neg (by decide : ¬(2:ℕ)=1),if_true,Nat.zero_add,Nat.sub_zero,Nat.add_zero,
        countGe_one_eq_length w.ha] <;> omega)
    simp only [if_neg (by decide : ¬(2:ℕ)=1),if_true,Nat.add_zero] at a
    omega
  rw [show u=2 by omega,show v=1 by omega,countGe_one_eq_length c.hm] at width
  rw [countGe_one_eq_length c.hn] at base
  have original : K.card/2-p < c.m.length-countGe c.m 2 := by omega
  obtain ⟨A,B,mem,ra,bl,_,_⟩ := top.hex_top
  obtain ⟨va,vb⟩ := c.hF_val _ mem
  have a2 : 1≤countGe A 2 := (getElem_ge_iff_lt_countGe va.2.2 (isValidSeq_length_pos va) 2).mp ra
  have b2 : 1≤countGe B 2 := (getElem_ge_iff_lt_countGe vb.2.2 (isValidSeq_length_pos vb) 2).mp bl
  obtain ⟨t,ht,ta,tb⟩ := fitBdry_source_drops top.hk0 mem
  have td := c.hS t ht
  have aeq : countGe A 2+t=countGe c.n 2 := by rw [ta,ns_countGe_drop_antitone c.hn.2.2] at a2 ⊢; omega
  have beq : B.length+(c.d-t)=c.m.length := by
    have pos := isValidSeq_length_pos vb
    rw [tb,List.length_drop] at pos ⊢; omega
  have blen : K.card/2-p < B.length := by rw [tb,ns_countGe_drop_antitone c.hm.2.2] at b2; omega
  have side : ∃ d0, (d0=0 ∨ d0=p) ∧ d0 < countGe A 2 ∧ p-d0+(K.card/2-p)<B.length := by
    by_cases many : K.card/2<B.length
    · exact ⟨0,.inl rfl,by omega,by omega⟩
    · exact ⟨p,.inr rfl,by omega,by omega⟩
  rw [←countGe_one_eq_length c.hm] at width
  have b := fitBdry_selected_source top hp pdef (by decide : 1≤2) (by decide : 1≤1)
    (by decide : 2+1=2+1) mem width.le
    (by simpa only [if_pos (show (1:ℕ)=1 from rfl),if_neg (by decide : ¬(2:ℕ)=1),if_true,Nat.add_zero,countGe_one_eq_length vb] using side)
  simp only [if_neg (by decide : ¬(2:ℕ)=1),if_true,Nat.add_zero] at b
  omega

private lemma selective_sum {c : CaseIICtx} {j r : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (z : FitBdryViolatingSlice w r)
    (hno : ∀ h∈c.T, ¬IsZOCovered c h → ∀ v : TrappedWitness c h, v.v≠1)
    {K : Finset (Fin c.N)} (mem : K∈c.Ks) (mass : K.card/2+w.w_star≤c.Δ)
    (small : K.card/2≤w.w_star) (j3 : 3≤j) (big : w.w_star+2≤countGe w.b' 2)
    (pack : j*countGe w.b' j≤w.w_star) (x2 : countGe w.a' 2+2≤countGe w.b' j)
    (unpaid : ¬w.w_star≤2*(c.Bonus+(c.Δ+tauAB c.H 0 1-layerW c.F 2)+
      (∑ h ∈ Icc 3 c.D, fitBdrySplitSlack c h)+1))
    (rowTwo : ∀ p, 1≤p → p≤K.card/2 → p=gap2Q (K.card/2) (bdryDef c.G c.D K) 2 →
      K.card/2-p<w.a'.length-countGe w.a' 2 → 2*(K.card/2)<layerW c.F 2 →
      layerW c.F 2≤layerW (fitBdrySelected c K p) 2+K.card/2) :
    let p := gap2Q (K.card/2) (bdryDef c.G c.D K) 2
    (∑ h∈Icc 1 c.D,layerW c.F h) ≤ c.D*(K.card/2)+(∑ h∈Icc 1 c.D,layerW (fitBdrySelected c K p) h) := by
  intro p
  let k := K.card/2
  let b := bdryDef c.G c.D K
  have ko := (c.hcomp _ mem).hge
  have odd := c.hodd K mem
  have bound := c.hK_bounds mem
  have geom : 3*b < 2*k := by
    have bd : 3*b<c.D := bound.1
    have kd : c.D≤2*k := bound.2.2.2
    omega
  have k3 : 3≤k := bound.2.2.1
  have eq : p=(2*k+1+b)/3 := rfl
  have pk : p≤k := by omega
  have hp : 1≤p := by omega
  have db : b≤c.Bonus := top.hbdry_bonus _ mem
  have d5 := c.hD5
  have tail := single_le_sum (f:=fitBdrySplitSlack c) (fun _ _ => Nat.zero_le _)
    (mem_Icc.mpr (show 3≤c.D ∧ c.D≤c.D by omega))
  have slack := fitBdry_split_slack (c:=c) (h:=c.D) (a:=0) (b:=c.D-1) (Nat.zero_add _)
  have hD : 3*k≤2*layerW c.F c.D := by
    change k+w.w_star≤c.Δ at mass
    omega
  have mid : 2*p≤layerW c.F c.D := by
    change k+w.w_star≤c.Δ at mass
    omega
  have loc := fitBdry_open_mixed_anchor_eq w o.hu1
  have trap := (mem_trappedLayers_iff.mp w.hhT).2
  have y3 := Nat.mul_le_mul_right (countGe w.b' j) j3
  have sz : w.w_star+2≤w.a'.length+countGe w.b' j := by omega
  have low : k-p<w.a'.length-countGe w.a' 2 := by
    change k≤w.w_star at small
    omega
  have lo2 := layerW_antitone_h c.F (show 2≤j by omega)
  have wide : 2*k<layerW c.F 2 := by
    change k+w.w_star≤c.Δ at mass
    change k≤w.w_star at small
    omega
  have one := selected_one top w big (K:=K) (by change k-p<_;omega) small hp pk rfl
  have two := rowTwo p hp pk rfl low wide
  have donor := selected_donor top w o z hno (K:=K) hp pk rfl (by change 2*k≤_; change k+w.w_star≤c.Δ at mass;change k≤w.w_star at small;omega)
  have zr := mem_Icc.mp z.hh
  have all (h) (hh : h∈Icc 2 c.D) : layerW c.F h ≤ layerW (fitBdrySelected c K p) h+k := by
    have hh' := mem_Icc.mp hh
    by_cases h2 : h=2
    · simpa [h2,k] using two
    have mon := layerW_antitone_h c.F hh'.2
    exact fitBdry_selected_high top hp pk rfl (by omega) (by change 3*k≤_;omega) (by omega)
  let T := (Icc 2 c.D).erase r
  have sum := sum_le_sum (s:=T) (fun h hh => all h (mem_of_mem_erase hh))
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at sum
  have table (f : ℕ → ℕ) : (∑ h ∈ Icc 1 c.D,f h) = f 1+((∑ h ∈ T,f h)+f r) := by
    rw [sum_erase_add (Icc 2 c.D) f z.hh]
    have ids : Icc 1 c.D=insert 1 (Icc 2 c.D) := by ext h; simp; omega
    rw [ids,sum_insert (by simp)]
  rw [table (layerW c.F),table (layerW (fitBdrySelected c K p))]
  have card : T.card+2=c.D := by
    have q := card_erase_add_one z.hh
    rw [Nat.card_Icc] at q
    change T.card+1=_ at q
    omega
  have arith : T.card*k+2*k=c.D*k := by rw [← Nat.add_mul,card]
  change layerW c.F 1 ≤ _+k+(k-p) at one
  change _≤_+T.card*k at sum
  change _ ≤ c.D*k+_
  omega

/-- Erase a second component and retain the high mixed source in both
monochromatic remainders. Its saved width pays the extra first-row loss. -/
theorem fitBdry_blue_selective_close {c : CaseIICtx} {j r : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (z : FitBdryViolatingSlice w r)
    (hno : ∀ h∈c.T, ¬IsZOCovered c h → ∀ v : TrappedWitness c h, v.v≠1)
    (j3 : 3≤j) (big : w.w_star+2≤countGe w.b' 2)
    (pack : j*countGe w.b' j≤w.w_star) (x2 : countGe w.a' 2+2≤countGe w.b' j)
    (trigger : gap2Q w.w_star w.b_star 2<countGe w.b' 2)
    {K : Finset (Fin c.N)} (mem : K∈c.Ks) (distinct : K≠w.K_star)
    (topfund : c.need≤(c.D-bdryDef c.G c.D K)/2) : c.Goal := by
  have mass : K.card/2+w.w_star ≤ c.Δ := by
    have sub : ({K,w.K_star} : Finset _) ⊆ c.Ks.toFinset :=
      insert_subset (List.mem_toFinset.mpr mem) (singleton_subset_iff.mpr (List.mem_toFinset.mpr w.hK))
    have le := sum_le_sum_of_subset_of_nonneg (f:=fun i : Finset (Fin c.N) => i.card/2)
      sub (fun _ _ _ => Nat.zero_le _)
    rw [sum_insert (by simpa using distinct),sum_singleton,List.sum_toFinset _ c.hnd] at le
    exact le.trans (Nat.le_add_right ..)
  have small : K.card/2≤w.w_star := Nat.div_le_div_right (o.hK_max _ mem)
  by_cases paid : w.w_star ≤ 2*(c.Bonus+(c.Δ+tauAB c.H 0 1-layerW c.F 2)+
      (∑ h ∈ Icc 3 c.D, fitBdrySplitSlack c h)+1)
  · exact fitBdry_blue_split_budget top w o hno trigger paid
  let p := gap2Q (K.card/2) (bdryDef c.G c.D K) 2
  have kp := (c.hK_bounds mem).2.2.1
  have hp : 1≤p := by unfold p gap2Q; omega
  apply fitBdry_selective_mixed_close top mem hp topfund
  exact selective_sum top w o z hno mem mass small j3 big pack x2 paid
    (fun _ ep le eq lo hi => selected_two top w big lo small ep le eq hi)


@[expose] noncomputable def fitBdrySelectedAfter {c : CaseIICtx} (K : Finset (Fin c.N)) (p : ℕ)
    (P : List (Finset (Fin c.N))) :=
  shiftFam (cappedRemQ c.n (K.card/2) (bdryDef c.G c.D K) p)
    (cappedRemQ c.m (K.card/2) (bdryDef c.G c.D K) p) (c.d+p+prefixMass P)
    (finsetAdd (finsetAdd c.S {0,p}) (achievableSet P ∅)) 0

theorem fitBdry_selected_after_retains {c : CaseIICtx} {K : Finset (Fin c.N)} {p g : ℕ}
    (hp : 1≤p) (P : List (Finset (Fin c.N))) (nd : P.Nodup)
    (small : ∀ L∈P,L.card/2≤g+1) (high : prefixMass P+g<layerW (fitBdrySelected c K p) c.D)
    {h : ℕ} (hh : h∈Icc 1 c.D) :
    layerW (fitBdrySelected c K p) h ≤ prefixMass P+layerW (fitBdrySelectedAfter K p P) h := by
  let a := cappedRemQ c.n (K.card/2) (bdryDef c.G c.D K) p
  let b := cappedRemQ c.m (K.card/2) (bdryDef c.G c.D K) p
  have va : IsValidSeq a := (cappedRemQ_spec c.hn _ _ _ hp).1
  have vb : IsValidSeq b := (cappedRemQ_spec c.hm _ _ _ hp).1
  have bd (i) (hi : i∈finsetAdd c.S {0,p}) : i≤c.d+p := by
    obtain ⟨x,xs,f,fs,rfl⟩ := mem_finsetAdd_iff.mp hi
    have fs' : f=0 ∨ f=p := by simpa only [mem_insert,mem_singleton] using fs
    have := c.hS x xs
    omega
  have ⟨hlo,hD⟩ := mem_Icc.mp hh
  have wide := high.trans_le (layerW_antitone_h _ hD)
  by_contra! bad
  obtain ⟨L,mem,large⟩ := component_weight_of_trapped_layer (g:=g) va vb (k:=0) bd P nd ∅ hlo
    (by simpa only [fitBdrySelected,a,b,prefixMass,card_empty,Nat.add_zero] using wide)
    (by simpa only [fitBdrySelectedAfter,fitBdrySelected,a,b,prefixMass,card_empty,Nat.add_zero] using bad)
  have := small L mem
  omega

private theorem selected_after_sum {c : CaseIICtx} {j r : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (z : FitBdryViolatingSlice w r)
    (hno : ∀ h∈c.T, ¬IsZOCovered c h → ∀ v : TrappedWitness c h, v.v≠1)
    (j3 : 3≤j) (big : w.w_star+2≤countGe w.b' 2)
    (pack : j*countGe w.b' j≤w.w_star) (x2 : countGe w.a' 2+2≤countGe w.b' j)
    {K : Finset (Fin c.N)} (mem : K∈c.Ks) (P : List (Finset (Fin c.N))) (nd : P.Nodup)
    (light : ∀ L∈P,L.card/2≤w.w_star/2+c.Bonus+1)
    (mass : K.card/2+w.w_star+prefixMass P ≤ c.Δ)
    (unpaid : ¬w.w_star≤2*(c.Bonus+(c.Δ+tauAB c.H 0 1-layerW c.F 2)+
      (∑ h ∈ Icc 3 c.D, fitBdrySplitSlack c h)+1)) :
    let p := gap2Q (K.card/2) (bdryDef c.G c.D K) 2
    (∑ h∈Icc 1 c.D,layerW c.F h) ≤ c.D*(K.card/2+prefixMass P)+
      (∑ h∈Icc 1 c.D,layerW (fitBdrySelectedAfter K p P) h) := by
  intro p
  let k := K.card/2
  let b := bdryDef c.G c.D K
  have geom : 3*b<2*k := (c.hK_bounds mem).1.trans_le (c.hK_bounds mem).2.2.2
  have k3 : 3≤k := (c.hK_bounds mem).2.2.1
  have eq : p=(2*k+1+b)/3 := rfl
  have pk : p≤k := by omega
  have hp : 1≤p := by omega
  have db : b≤c.Bonus := top.hbdry_bonus _ mem
  have small : k≤w.w_star := Nat.div_le_div_right (o.hK_max _ mem)
  have d5 := c.hD5
  have tail := single_le_sum (f:=fitBdrySplitSlack c) (fun _ _ => Nat.zero_le _)
    (mem_Icc.mpr (show 3≤c.D ∧ c.D≤c.D by omega))
  have slack := fitBdry_split_slack (c:=c) (h:=c.D) (a:=0) (b:=c.D-1) (Nat.zero_add _)
  change k+w.w_star+prefixMass P≤c.Δ at mass
  have last := fitBdry_selected_high (h:=c.D) top hp pk rfl (by omega) (by change 3*k≤_;omega) (by omega)
  change _ ≤ layerW (fitBdrySelected c K p) c.D+k at last
  have total := sum_le_sum (s:=Icc 1 c.D) (fun h hh =>
    fitBdry_selected_after_retains (K:=K) hp P nd light (by omega) hh)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Icc] at total
  have paid := selective_sum top w o z hno mem (by change k+w.w_star≤_;omega) small j3 big pack x2 unpaid
    (fun _ ep le eq lo hi => selected_two top w big lo small ep le eq hi)
  change _ ≤ c.D*k+∑h∈Icc 1 c.D,layerW (fitBdrySelected c K p) h at paid
  simp only [Nat.add_sub_cancel] at total
  change _ ≤ c.D*(k+prefixMass P)+_
  rw [Nat.mul_add, Nat.add_assoc]
  exact paid.trans (Nat.add_le_add_left total _)

/-- Delete a second component selectively and all remaining components of smaller
weight monochromatically. The extracted components may occur in any list order. -/
theorem fitBdry_blue_selective_rest_close {c : CaseIICtx} {j r : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (z : FitBdryViolatingSlice w r)
    (hno : ∀ h∈c.T, ¬IsZOCovered c h → ∀ v : TrappedWitness c h, v.v≠1)
    (j3 : 3≤j) (big : w.w_star+2≤countGe w.b' 2)
    (pack : j*countGe w.b' j≤w.w_star) (x2 : countGe w.a' 2+2≤countGe w.b' j)
    (trigger : gap2Q w.w_star w.b_star 2<countGe w.b' 2)
    {K : Finset (Fin c.N)} (mem : K∈c.Ks.erase w.K_star)
    (light : ∀ L∈(c.Ks.erase w.K_star).erase K,L.card/2≤w.w_star/2+c.Bonus+1)
    (topfund : c.need≤prefixCredit c.G c.D (c.Ks.erase w.K_star)) : c.Goal := by
  by_cases paid : w.w_star ≤ 2*(c.Bonus+(c.Δ+tauAB c.H 0 1-layerW c.F 2)+
      (∑ h ∈ Icc 3 c.D, fitBdrySplitSlack c h)+1)
  · exact fitBdry_blue_split_budget top w o hno trigger paid
  let R := c.Ks.erase w.K_star
  let P := R.erase K
  have perm := List.perm_cons_erase mem
  have frontierMass : prefixMass c.Ks=w.w_star+prefixMass R :=
    ((List.perm_cons_erase w.hK).map (fun L=>L.card/2)).sum_eq
  have secondMass : prefixMass R=K.card/2+prefixMass P :=
    (perm.map (fun L=>L.card/2)).sum_eq
  have credit : prefixCredit c.G c.D R=(c.D-bdryDef c.G c.D K)/2+prefixCredit c.G c.D P :=
    (perm.map (fun L=>(c.D-bdryDef c.G c.D L)/2)).sum_eq
  have allMass : prefixMass c.Ks≤c.Δ := Nat.le_add_right ..
  have sub : P.Sublist c.Ks := (List.erase_sublist ..).trans (List.erase_sublist ..)
  have nd : R.Nodup := c.hnd.erase _
  have kMem := List.mem_of_mem_erase mem
  have kp := (c.hK_bounds kMem).2.2.1
  let p := gap2Q (K.card/2) (bdryDef c.G c.D K) 2
  have hp : 1≤p := by unfold p gap2Q; omega
  apply fitBdry_selective_mixed_sublist_close top kMem sub nd.not_mem_erase hp (credit ▸ topfund)
  exact selected_after_sum top w o z hno j3 big pack x2 kMem P (nd.erase _) light (by omega) paid

/-- A funded nonempty sublist closes as soon as the last row exceeds its total
weight plus the largest erased component. -/
theorem fitBdry_funded_sublist_close {c : CaseIICtx} (top : CaseIITopData c)
    {P : List (Finset (Fin c.N))} (sub : P.Sublist c.Ks) (ne : P≠[])
    {M : ℕ} (largest : ∀ L∈P,L.card/2≤M) (topfund : c.need≤prefixCredit c.G c.D P)
    (wide : prefixMass P+M≤layerW c.F c.D) : c.Goal := by
  have eq : shiftFam c.n c.m c.d c.S 0 = c.F := by unfold CaseIICtx.F; rw [top.hk0]
  have ih : IH_shift_k0 (targetLFam (shiftFam c.n c.m c.d c.S 0)) := by
    rw [eq,← top.hL_eq]
    exact top.hk0 ▸ c.hIH
  have arr : ArrowsFam c.G (shiftFam c.n c.m c.d c.S 0) := eq ▸ c.hG
  have len : ellFam (shiftFam c.n c.m c.d c.S 0) 2 = c.D+1 := eq ▸ top.hell
  have fund : layerW (shiftFam c.n c.m c.d c.S 0) (c.D+1)≤prefixCredit c.G c.D P := by
    rw [eq,← top.hneed_eq];exact topfund
  apply top.goal_iff.mpr
  rw [←eq]
  by_contra fail
  have d5 := c.hD5
  obtain ⟨h,hh,_,band⟩ := exists_layer_in_prefix_band (by omega : 3≤c.D)
    c.hn c.hm c.hS arr len ih (c.hnd.sublist sub) (c.hdisj.sublist sub)
    sub.subset (fun J hj => (c.hcomp J hj).toOddDegDComp) (X:=∅) (by simp [deleteVertsEdges_empty]) ne
    largest fund fail
  rw [eq,card_empty,Nat.add_zero] at band
  exact (Nat.not_lt_of_ge (wide.trans (layerW_antitone_h c.F (mem_Icc.mp hh).2))) band

/-- When two components keep at least three halves of the maximal weight
between them, every lower row survives the extraction of all other components. -/
theorem fitBdry_blue_leave_two_close {c : CaseIICtx} {j : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w)
    (hno : ∀ h∈c.T, ¬IsZOCovered c h → ∀ v : TrappedWitness c h, v.v≠1)
    (trigger : gap2Q w.w_star w.b_star 2<countGe w.b' 2)
    {K : Finset (Fin c.N)} (mem : K∈c.Ks.erase w.K_star)
    (heavy : w.w_star/2≤K.card/2+c.Bonus+1)
    (ne : (c.Ks.erase w.K_star).erase K≠[])
    (topfund : c.need≤prefixCredit c.G c.D ((c.Ks.erase w.K_star).erase K)) : c.Goal := by
  by_cases paid : w.w_star ≤ 2*(c.Bonus+(c.Δ+tauAB c.H 0 1-layerW c.F 2)+
      (∑ h ∈ Icc 3 c.D, fitBdrySplitSlack c h)+1)
  · exact fitBdry_blue_split_budget top w o hno trigger paid
  let R := c.Ks.erase w.K_star
  let P := R.erase K
  have frontierMass : prefixMass c.Ks=w.w_star+prefixMass R :=
    ((List.perm_cons_erase w.hK).map (fun L=>L.card/2)).sum_eq
  have secondMass : prefixMass R=K.card/2+prefixMass P :=
    ((List.perm_cons_erase mem).map (fun L=>L.card/2)).sum_eq
  have sub : P.Sublist c.Ks := (List.erase_sublist ..).trans (List.erase_sublist ..)
  apply fitBdry_funded_sublist_close top sub ne
    (fun J jmem => Nat.div_le_div_right (o.hK_max J (sub.subset jmem))) topfund
  have d5 := c.hD5
  have tail := single_le_sum (f:=fitBdrySplitSlack c) (fun _ _ => Nat.zero_le _)
    (mem_Icc.mpr (show 3≤c.D ∧ c.D≤c.D by omega))
  have slack := fitBdry_split_slack (c:=c) (h:=c.D) (a:=0) (b:=c.D-1) (Nat.zero_add _)
  have mass : prefixMass c.Ks≤c.Δ := Nat.le_add_right ..
  change prefixMass P+w.w_star≤layerW c.F c.D
  omega
/-- Compare the charges of all components with the credit left after two
specified components have been withheld. -/
theorem fitBdry_omit_two_funding {c : CaseIICtx} {K J : Finset (Fin c.N)}
    (k : K∈c.Ks) (j : J∈c.Ks.erase K) {B C : ℕ}
    (bounds : ∀ Q∈c.Ks,max 1 (bdryDef c.G c.D Q)≤B ∧ C≤(c.D-bdryDef c.G c.D Q)/2)
    (pay : c.Ks.length*B≤(c.Ks.length-2)*C) :
    c.need ≤ prefixCredit c.G c.D ((c.Ks.erase K).erase J) := by
  let P := (c.Ks.erase K).erase J
  have length : P.length=c.Ks.length-2 := by
    simp only [P,List.length_erase_of_mem j,List.length_erase_of_mem k];omega
  have charges (L : List (Finset (Fin c.N))) (sub : L.Sublist c.Ks) :
      (L.map (fun Q=>max 1 (bdryDef c.G c.D Q))).sum≤L.length*B := by
    induction L with
    | nil => simp
    | cons Q L ih =>
      have head := (bounds Q (sub.subset (List.mem_cons_self ..))).1
      have tail := ih ((List.sublist_cons_self ..).trans sub)
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      omega
  have credits (L : List (Finset (Fin c.N))) (sub : L.Sublist c.Ks) :
      L.length*C≤prefixCredit c.G c.D L := by
    induction L with
    | nil => simp [prefixCredit]
    | cons Q L ih =>
      have head := (bounds Q (sub.subset (List.mem_cons_self ..))).2
      have tail := ih ((List.sublist_cons_self ..).trans sub)
      simp only [prefixCredit,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at *
      omega
  have cp := credits P ((List.erase_sublist ..).trans (List.erase_sublist ..))
  rw [length] at cp
  exact c.hneed_bdry.trans ((charges c.Ks (List.Sublist.refl _)).trans (pay.trans cp))

/-- The even-degree multiplicity of a positive-boundary extraction and its unused
component give enough top credit already at three components in degree eight. -/
theorem fitBdry_omit_two_eight {c : CaseIICtx} {K J : Finset (Fin c.N)}
    (top : CaseIITopData c) (k : K∈c.Ks) (j : J∈c.Ks.erase K)
    (degree : c.D=8) (three : 3≤c.Ks.length) :
    c.need ≤ prefixCredit c.G c.D ((c.Ks.erase K).erase J) := by
  let P := (c.Ks.erase K).erase J
  have sub : P.Sublist c.Ks := (List.erase_sublist ..).trans (List.erase_sublist ..)
  have size : P.length=c.Ks.length-2 := by
    simp only [P,List.length_erase_of_mem j,List.length_erase_of_mem k];omega
  have bound (L : List (Finset (Fin c.N))) (sub : L.Sublist c.Ks) :
      L.length*3 ≤ prefixCredit c.G c.D L := by
    induction L with
    | nil => simp
    | cons Q L ih =>
      have head := top.hbdry3 Q (sub.subset (List.mem_cons_self ..))
      have tail := ih ((List.sublist_cons_self ..).trans sub)
      simp only [prefixCredit,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at *
      omega
  have total := bound P sub
  rw [size] at total
  apply le_trans _ total
  obtain few | ⟨cap,positive⟩ := top.hneed_count 2
    (fun Q mem => by have := top.hbdry3 Q mem; omega)
  · omega
  have limit : c.β-c.α≤2 := by have := c.hα3; have := c.hsum; omega
  have count := positive (by rw [degree]; decide)
  have := Nat.mul_le_mul_right c.Ks.length limit
  omega

/-- In degrees at most nine, three components suffice to finance removal of
every component except two, with the stated degree-five count. -/
theorem fitBdry_omit_two_small_degree {c : CaseIICtx} {K J : Finset (Fin c.N)}
    (top : CaseIITopData c) (k : K∈c.Ks) (j : J∈c.Ks.erase K)
    (small : c.D≤9) (three : 3≤c.Ks.length) (five : c.D=5 → 4≤c.Ks.length)
    :
    c.need ≤ prefixCredit c.G c.D ((c.Ks.erase K).erase J) := by
  have d5 := c.hD5
  by_cases d8 : c.D=8
  · exact fitBdry_omit_two_eight top k j d8 three
  by_cases eq5 : c.D=5
  · apply fitBdry_omit_two_funding k j (B:=1) (C:=2)
    · intro Q mem
      have := top.hbdry7 Q mem (by omega)
      omega
    · have := five eq5
      omega
  apply fitBdry_omit_two_funding k j (B:=1) (C:=3)
  · intro Q mem
    have bound := top.hbdry3 Q mem
    have parity := (c.hcomp Q mem).hb_par
    by_cases d7 : c.D≤7
    · have := top.hbdry7 Q mem d7
      omega
    · omega
  · omega
end Erdos561
