module
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenSelectivePure
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenSignedCaps
public section
open Finset SimpleGraph
open scoped Classical
namespace Erdos561

private lemma short_anchor {c : CaseIICtx} {j : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) : w.w_star+3≤3*w.a.length := by
  have short : w.a'.length≤w.w_star := by have h := o.hfitA; rw [w.hK_card] at h; omega
  have bound := fitBdry_open_multi_compare_witness w w top.hk0
  have v : w.v=j := by have := w.huv; rw [o.hu1] at this; omega
  rw [o.hu1,v,countGe_one_eq_length w.ha'] at bound
  have cost := fitBdry_open_budget_reserve w short w.hh_bounds.1 o.hnotZO bound
  have mult := (Nat.mul_le_mul_right (countGe w.b' j) w.hh_bounds.1).trans (fitBdry_open_filtered_mul ..)
  have gt : c.Δ < layerW c.F j := lt_of_not_ge (fun le => o.hnotZO ⟨0,j-1,by omega,.inl rfl,le.trans (Nat.le_add_right ..)⟩)
  have size := c.hK_bounds w.hK
  change 3*w.b_star<c.D ∧ _ at size
  have geom : c.D≤2*w.w_star := size.2.2.2
  have len : w.a'.length≤w.a.length := by change (w.a.drop _).length≤_; simp
  omega

private lemma pair_first {c : CaseIICtx} {j : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) {K : Finset (Fin c.N)} (mem : K∈c.Ks) :
    let k := K.card/2
    let p := gap2Q k (bdryDef c.G c.D K) 2
    layerW c.F 1 ≤ layerW (fitBdrySelected c K p) 1+k+(k-p) := by
  intro k p
  have cap := c.hK_bounds mem
  have k3 : 3≤k := cap.2.2.1
  have bnd := cap.1.trans_le cap.2.2.2
  have pdef : p=(2*k+1+bdryDef c.G c.D K)/3 := rfl
  have hp : 1≤p := by omega
  have pk : p≤k := by omega
  have short := short_anchor top w o
  have small : k≤w.w_star := Nat.div_le_div_right (o.hK_max K mem)
  have big := o.ht_gt
  have bl : w.b'.length≤w.b.length := by change (w.b.drop _).length≤_; simp
  have pos := w.hWh_sub_Δ.2
  have mon := layerW_antitone_h c.F (by have h := w.hh_bounds.1; omega : 1≤j)
  obtain ⟨_,_,U,V,hu,hv,eq,_,_,width⟩ := layerW_shiftFam_achieved_UV c.hn c.hm c.hS le_rfl
    (by change 1≤layerW c.F 1; omega)
  rw [top.hk0,Nat.add_zero] at eq
  rw [show U=1 by omega,show V=1 by omega] at width
  have pay := fitBdry_selected_source (h:=1) (K:=K) top hp rfl le_rfl le_rfl rfl w.hmem width.le
    ⟨0,Or.inl rfl,by simp only [ite_true,countGe_one_eq_length w.ha,Nat.zero_add];omega,
     by simp only [ite_true,countGe_one_eq_length w.hb,Nat.sub_zero];omega⟩
  simp only [ite_true] at pay
  change _≤_+p+(k-p)+(k-p) at pay
  omega

private lemma pair_second_side {c : CaseIICtx} {j : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) {K : Finset (Fin c.N)} (mem : K∈c.Ks)
    (wide : 2*(K.card/2)<layerW c.F 2) (raw : fitBdry_source_end c 2) :
    let k := K.card/2
    let p := gap2Q k (bdryDef c.G c.D K) 2
    layerW c.F 2 ≤ layerW (fitBdrySelected c K p) 2+k := by
  intro k p
  have cap := c.hK_bounds mem
  have k3 : 3≤k := cap.2.2.1
  have bnd := cap.1.trans_le cap.2.2.2
  have pdef : p=(2*k+1+bdryDef c.G c.D K)/3 := rfl
  have hp : 1≤p := by omega
  have pk : p≤k := by omega
  have short := short_anchor top w o
  have small : k≤w.w_star := Nat.div_le_div_right (o.hK_max K mem)
  have wt := fitBdry_raw_end_upper top w raw
  have v : w.v=j := by have := w.huv;rw [o.hu1] at this;omega
  have bv := w.hyv_lo
  change 2≤countGe w.b' w.v at bv
  rw [v] at bv
  have hb := countGe_antitone_val w.b' w.hh_bounds.1
  change _≤countGe (w.b.drop _) 2 at hb
  rw [ns_countGe_drop_antitone w.hb.2.2] at hb
  change 2*k<layerW c.F 2 at wide
  have use : ∃ i, (i=0 ∨ i=p) ∧ i+(k-p)<w.a.length ∧ p-i<countGe w.b 2 := by
    by_cases many : k<w.a.length
    · exact ⟨p,.inr rfl,by omega,by omega⟩
    exact ⟨0,.inl rfl,by omega,by omega⟩
  have val : layerW c.F 2≤countGe c.n 1+countGe c.m 2-c.d-1 := by
    rw [countGe_one_eq_length c.hn]
    unfold fitBdry_source_end at raw
    omega
  have h := fitBdry_selected_source (K:=K) top hp rfl le_rfl (by decide : 1≤2)
    (by decide : 1+2=2+1) w.hmem val
    (by simpa only [ite_true, if_neg (by decide : ¬(2:ℕ)=1),countGe_one_eq_length w.ha,Nat.add_zero] using use)
  simp only [ite_true, if_neg (by decide : ¬(2:ℕ)=1),Nat.add_zero] at h
  change _≤_+p+(k-p) at h
  omega

private lemma selected_dup_swap {c : CaseIICtx} (K : Finset (Fin c.N)) (p h : ℕ) :
    layerW (fitBdrySelected c.swap K p) h=layerW (fitBdrySelected c K p) h := by
  let k := K.card/2
  let b := bdryDef c.G c.D K
  let S := finsetAdd c.S {0,p}
  have bd (z) (hz : z∈S) : z≤c.d+p := by
    obtain ⟨s,hs,i,hi,rfl⟩ := mem_finsetAdd_iff.mp hz
    have idx : i=0 ∨ i=p := by simpa only [mem_insert,mem_singleton] using hi
    have := c.hS s hs
    omega
  have offsets : finsetAdd c.swap.S {0,p}=S.image (fun z=>c.d+p-z) := by
    ext x
    constructor
    · intro hx
      obtain ⟨s,hs,i,hi,rfl⟩ := mem_finsetAdd_iff.mp hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp (show s∈c.S.image (fun y=>c.d-y) from hs)
      have idx : i=0 ∨ i=p := by simpa only [mem_insert,mem_singleton] using hi
      have mem : p-i∈({0,p}:Finset ℕ) := by simp only [mem_insert,mem_singleton];omega
      exact mem_image.mpr ⟨_,mem_finsetAdd_iff.mpr ⟨y,hy,p-i,mem,rfl⟩,by have := c.hS y hy;omega⟩
    · rintro hx
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
      obtain ⟨y,hy,i,hi,rfl⟩ := mem_finsetAdd_iff.mp hz
      have idx : i=0 ∨ i=p := by simpa only [mem_insert,mem_singleton] using hi
      have mem : p-i∈({0,p}:Finset ℕ) := by simp only [mem_insert,mem_singleton];omega
      have hs : c.d-y ∈ c.swap.S := mem_image.mpr ⟨y,hy,rfl⟩
      exact mem_finsetAdd_iff.mpr ⟨_,hs,p-i,mem,by have := c.hS y hy;omega⟩
  change layerW (shiftFam (cappedRemQ c.m k b p) (cappedRemQ c.n k b p) (c.d+p) (finsetAdd c.swap.S {0,p}) 0) h=_
  rw [offsets,shiftFam_swap bd,layerW_image_swap]
  rfl


private lemma full_cap {n : List ℕ} (v : IsValidSeq n) (k b : ℕ) (pos : 1≤k) {U : ℕ} (hu : 1≤U) :
    countGe (cappedRemQ n k b k) U=countGe n U := by
  have val := (cappedRemQ_spec v k b k pos).2 U hu
  rw [val,min_eq_left]
  by_cases ex : 0<countGe n U
  · have raw := exactRemQKCount_ge_sub n k b 0 (v:=U) le_rfl (le_headD_of_countGe_pos v ex)
    simp only [if_neg (by omega : ¬U≤0),Nat.sub_zero] at raw
    have := min_le_left k (gap2Q k b U)
    omega
  omega

private lemma full_cell {c : CaseIICtx} (K : Finset (Fin c.N))
    (pos : 1≤K.card/2) {t h U V : ℕ} (ht : t∈c.S) (hh : 1≤h) (hu : 1≤U) (hv : 1≤V)
    (eq : U+V=h+1) (a : t<countGe c.n U) (b : c.d-t<countGe c.m V)
    (wide : t+K.card/2<countGe c.n U ∨ c.d-t+K.card/2<countGe c.m V)
    (width : layerW c.F h=countGe c.n U+countGe c.m V-c.d-1) :
    layerW c.F h≤layerW (fitBdrySelected c K (K.card/2)) h+K.card/2 := by
  let k := K.card/2
  let B := bdryDef c.G c.D K
  let S := finsetAdd c.S {0,k}
  have bound (z) (hz : z∈S) : z≤c.d+k := by
    obtain ⟨s,hs,i,hi,rfl⟩ := mem_finsetAdd_iff.mp hz
    have dis : i=0 ∨ i=k := by simpa only [mem_insert,mem_singleton] using hi
    have := c.hS s hs
    omega
  obtain ⟨i,mem,one,two⟩ : ∃ i∈({0,k}:Finset ℕ), t+i<countGe c.n U ∧ c.d+k-(t+i)<countGe c.m V := by
    have td := c.hS t ht
    change t+k<_ ∨ c.d-t+k<_ at wide
    rcases wide with x|y
    · exact ⟨k,by simp,x,by omega⟩
    exact ⟨0,by simp,by omega,by omega⟩
  have ca := full_cap c.hn k B pos hu
  have cb := full_cap c.hm k B pos hv
  have get := layerW_shiftFam_ge_of_UV (k:=0) (cappedRemQ_spec c.hn k B k pos).1
    (cappedRemQ_spec c.hm k B k pos).1 bound (mem_finsetAdd_iff.mpr ⟨t,ht,i,mem,rfl⟩)
    hh hu hv (by omega) (by rw [ca];exact one) (by rw [cb];exact two)
  change _≤layerW (fitBdrySelected c K k) h at get
  rw [ca,cb] at get
  change layerW c.F h≤layerW (fitBdrySelected c K k) h+k
  omega

private lemma pure_bigger {c : CaseIICtx} (top : CaseIITopData c) {t h U V k : ℕ}
    (ht : t∈c.S) (lo : 3≤h) (hu : 1≤U) (hv : 1≤V) (eq : U+V=h+1)
    (rd : t<countGe c.n U) (bl : c.d-t<countGe c.m V) (pure : U=1 ∨ V=1)
    (width : layerW c.F h=countGe c.n U+countGe c.m V-c.d-1)
    (wide : 3*k≤2*layerW c.F h) :
    t+k<countGe c.n U ∨ c.d-t+k<countGe c.m V := by
  let A := c.n.drop t
  let B := c.m.drop (c.d-t)
  have mem : (A,B)∈c.F := shiftFam_mem_of_positive_counts c.hn c.hm top.hk0 ht rd bl
  have td := c.hS t ht
  rcases pure with a|b
  · subst U
    simp only [show V=h by omega,countGe_one_eq_length c.hn] at width rd bl ⊢
    have cap := fitBdry_source_parity_count top mem h
    change _+2*((h-1)/2)*countGe (c.m.drop (c.d-t)) h≤(c.n.drop t).length at cap
    have tw := Nat.mul_le_mul_right (countGe (c.m.drop (c.d-t)) h) (show 2≤2*((h-1)/2) by omega)
    rw [ns_countGe_drop_antitone c.hm.2.2] at cap tw
    rw [List.length_drop] at cap
    omega
  · subst V
    simp only [show U=h by omega,countGe_one_eq_length c.hm] at width rd bl ⊢
    have sw : (B,A)∈c.swap.F := by
      rw [show c.swap.F=c.F.image Prod.swap from shiftFam_swap c.hS]
      exact mem_image.mpr ⟨_,mem,rfl⟩
    have cap := fitBdry_source_parity_count top.swap sw h
    change _+2*((h-1)/2)*countGe (c.n.drop t) h≤(c.m.drop (c.d-t)).length at cap
    have tw := Nat.mul_le_mul_right (countGe (c.n.drop t) h) (show 2≤2*((h-1)/2) by omega)
    rw [ns_countGe_drop_antitone c.hn.2.2] at cap tw
    rw [List.length_drop] at cap
    omega

private lemma caps_last_close {c : CaseIICtx} (top : CaseIITopData c)
    (K : Finset (Fin c.N)) (mem : K∈c.Ks) {p : ℕ} (ep : 1≤p)
    (pay : c.need≤(c.D-bdryDef c.G c.D K)/2)
    (lower : (∑ h∈Icc 1 (c.D-1),layerW c.F h) ≤
      (c.D-1)*(K.card/2)+(∑ h∈Icc 1 (c.D-1),layerW (fitBdrySelected c K p) h))
    (last : layerW c.F c.D≤tauAB c.G (c.D-1) 0) : c.Goal := by
  let k := K.card/2
  let b := bdryDef c.G c.D K
  let a := cappedRemQ c.n k b p
  let m := cappedRemQ c.m k b p
  let S := finsetAdd c.S {0,p}
  let F := fitBdrySelected c K p
  let H := delIntEdges c.G K
  have should := fitBdry_selective_mixed_data top mem (P:=[]) (List.nil_sublist _) ep
  have shift : finsetAdd S (achievableSet ([] : List (Finset (Fin c.N))) ∅)=S := by
    ext z; simp [mem_finsetAdd_iff,mem_achievableSet_iff]
  have se : finsetAdd (finsetAdd c.S {0,p}) (achievableSet ([] : List (Finset (Fin c.N))) ∅)=finsetAdd c.S {0,p} := shift
  simp only [prefixMass,List.map_nil,List.sum_nil,Nat.add_zero,delIntEdgesList,se] at should
  obtain ⟨bd,ar,lt⟩ := should
  change targetLFam (shiftFam a m (c.d+p) S 0) < c.L_bound at lt
  change ArrowsFam H (shiftFam a m (c.d+p) S 0) at ar
  change ∀ z∈S,z≤c.d+p at bd
  have va := (cappedRemQ_spec c.hn k b p ep).1
  have vm := (cappedRemQ_spec c.hm k b p ep).1
  have d5 := c.hD5
  have ih : IH_shift_le 0 c.L_bound := top.hk0 ▸ c.hIH
  have peel := degree_peel_sum_zeroOffset (D:=c.D) (M:=c.D-1) (by omega) (by omega) va vm bd ar ih lt
    (fun h=>h-1) (fun _=>0) (fun h _=>⟨Nat.add_zero _,.inr (.inl rfl)⟩)
  simp only [show c.D-1+1=c.D by omega,Icc_self,sum_singleton] at peel
  change (∑ h∈Icc 1 (c.D-1),layerW F h)+tauAB H (c.D-1) 0≤H.edgeSet.ncard at peel
  have sub := List.singleton_sublist.mpr mem
  have tau := fitBdry_sublist_pure_tau [K] sub
  simp only [List.length_cons,List.length_nil,Nat.zero_add,one_mul,prefixMass,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,Nat.add_zero,delIntEdgesList] at tau
  have edge := delIntEdgesList_edges_sum c.G [K] (by simp)
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,delIntEdgesList] at edge
  have r : (K.card-1)/2=k := by have := c.hodd _ mem; dsimp [k];omega
  have ce := oddDegDComp_edges (c.hcomp K mem).toOddDegDComp
  rw [r] at ce
  rw [ce] at edge
  change c.G.edgeSet.ncard=c.D*k+(c.D-bdryDef c.G c.D K)/2+H.edgeSet.ncard at edge
  have mul : (c.D-1)*k+k=c.D*k := by rw [←Nat.succ_mul,show (c.D-1).succ=c.D by omega]
  have id : Icc 1 c.D=insert c.D (Icc 1 (c.D-1)) := by ext h;simp only [mem_Icc,mem_insert];omega
  change (∑ h∈Icc 1 c.D,layerW c.F h)+c.need≤c.G.edgeSet.ncard
  rw [id,sum_insert (by simp only [mem_Icc];omega)]
  change (∑ h∈Icc 1 (c.D-1),layerW c.F h) ≤ (c.D-1)*k+(∑ h∈Icc 1 (c.D-1),layerW F h) at lower
  change _≤ k+tauAB H (c.D-1) 0 at tau
  omega


private def MixedAt (c : CaseIICtx) (h : ℕ) :=
  ∃ t∈c.S, ∃ U V, 2≤U ∧ 2≤V ∧ U+V=h+1 ∧ t<countGe c.n U ∧ c.d-t<countGe c.m V ∧
    layerW c.F h=countGe c.n U+countGe c.m V-c.d-1

private lemma mixed_cost {c : CaseIICtx} (K : Finset (Fin c.N)) {q h : ℕ} (hp : 1≤q)
    (eq : q=gap2Q (K.card/2) (bdryDef c.G c.D K) 2) (mixed : MixedAt c h)
    (wide : 2*q≤layerW c.F h) :
    layerW c.F h≤layerW (fitBdrySelected c K q) h+q := by
  obtain ⟨t,ht,U,V,u,v,uv,rd,bl,width⟩ := mixed
  have td := c.hS t ht
  have hit : ∃ i, (i=0 ∨ i=q) ∧ t+i<countGe c.n U ∧ c.d-t+(q-i)<countGe c.m V := by
    by_cases high : t+q<countGe c.n U
    · exact ⟨q,.inr rfl,high,by omega⟩
    exact ⟨0,.inl rfl,by omega,by omega⟩
  have out := fitBdry_selected_cell hp eq ht (by omega : 1≤U) (by omega : 1≤V) uv
    (by simpa only [if_neg (show U≠1 by omega),if_neg (show V≠1 by omega),Nat.add_zero] using hit)
  simpa only [if_neg (show U≠1 by omega),if_neg (show V≠1 by omega),Nat.add_zero,←width] using out

private lemma donor_sum_cost {c : CaseIICtx} {j l r M : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap l)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v)
    (K : Finset (Fin c.N)) (mem : K∈c.Ks) (mass : 2*(K.card/2)≤c.Δ)
    (rr : r∈Icc 3 M)
    (pay : let q:=gap2Q (K.card/2) (bdryDef c.G c.D K) 2
      layerW c.F r≤layerW (fitBdrySelected c K q) r+q)
    (high : ∀ h∈Icc 3 M,h≠r →
      3*(K.card/2)≤2*layerW c.F h ∧ 2*gap2Q (K.card/2) (bdryDef c.G c.D K) 2≤layerW c.F h) :
    let k := K.card/2
    let q := gap2Q k (bdryDef c.G c.D K) 2
    (∑ h∈Icc 1 M,layerW c.F h)≤M*k+∑ h∈Icc 1 M,layerW (fitBdrySelected c K q) h := by
  intro k q
  have cap := c.hK_bounds mem
  have k3 : 3≤k := cap.2.2.1
  have geom : 3*bdryDef c.G c.D K<2*k := cap.1.trans_le cap.2.2.2
  have qdef : q=(2*k+1+bdryDef c.G c.D K)/3 := rfl
  have positive : 1≤q := by omega
  have small : q≤k := by omega
  have hd := w.hh_bounds.1
  have gt := w.hWh_sub_Δ.2
  have mono := layerW_antitone_h c.F hd
  have wide : 2*k<layerW c.F 2 := by omega
  have first := pair_first top w o mem
  have two : layerW c.F 2 ≤ layerW (fitBdrySelected c K q) 2 +k := by
    rcases fitBdry_signed_endpoints top (h:=2) (by decide) (by omega) with a|b|⟨U,V,u,v',e,_⟩
    · exact pair_second_side top w o mem wide a
    · have sw := pair_second_side top.swap v p (K:=K) mem (by rwa [swap_layerW_F]) b
      change layerW c.swap.F 2 ≤ layerW (fitBdrySelected c.swap K q) 2+k at sw
      rwa [swap_layerW_F,selected_dup_swap] at sw
    omega
  have rr' := mem_Icc.mp rr
  let I := (Icc 2 M).erase r
  have rmem : r∈Icc 2 M := mem_Icc.mpr ⟨by omega,rr'.2⟩
  have each h (hh : h ∈ I) : layerW c.F h≤layerW (fitBdrySelected c K q) h+k := by
    have hy := mem_Icc.mp (mem_of_mem_erase hh)
    by_cases two' : h=2
    · simpa only [two'] using two
    have ⟨tall,mid⟩ := high h (mem_Icc.mpr ⟨by omega,hy.2⟩) (mem_erase.mp hh).1
    exact fitBdry_selected_high top positive small rfl (by omega) tall mid
  have total := sum_le_sum (s:=I) each
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at total
  have split (f : ℕ → ℕ) : (∑ h∈Icc 1 M,f h)=f 1+((∑ h∈I,f h)+f r) := by
    rw [sum_erase_add (Icc 2 M) f rmem]
    have id : Icc 1 M=insert 1 (Icc 2 M) := by ext h;simp only [mem_insert,mem_Icc];omega
    rw [id,sum_insert (by simp)]
  have count : I.card+2=M := by
    have z := card_erase_add_one rmem
    rw [Nat.card_Icc] at z
    change I.card+1=_ at z
    omega
  have mul : I.card*k+2*k=M*k := by rw [←Nat.add_mul,count]
  rw [split,split]
  change layerW c.F 1≤layerW (fitBdrySelected c K q) 1+k+(k-q) at first
  change layerW c.F r≤layerW (fitBdrySelected c K q) r+q at pay
  change (∑ h∈I,layerW c.F h)≤(∑ h∈I,layerW (fitBdrySelected c K q) h)+I.card*k at total
  exact (by omega)

private lemma donor_sum {c : CaseIICtx} {j l r M : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap l)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v)
    (K : Finset (Fin c.N)) (mem : K∈c.Ks) (mass : 2*(K.card/2)≤c.Δ)
    (rr : r∈Icc 3 M) (mixed : MixedAt c r)
    (tall : 3*(K.card/2)≤2*layerW c.F M)
    (mid : 2*gap2Q (K.card/2) (bdryDef c.G c.D K) 2≤layerW c.F M) :
    let k := K.card/2
    let q := gap2Q k (bdryDef c.G c.D K) 2
    (∑ h∈Icc 1 M,layerW c.F h)≤M*k+∑ h∈Icc 1 M,layerW (fitBdrySelected c K q) h := by
  have pos : 1≤gap2Q (K.card/2) (bdryDef c.G c.D K) 2 := by
    have h := (c.hK_bounds mem).2.2.1
    unfold gap2Q;omega
  apply donor_sum_cost top w v o p K mem mass rr
  · exact mixed_cost K pos rfl mixed (mid.trans (layerW_antitone_h c.F (mem_Icc.mp rr).2))
  · intro h hh _
    have mon := layerW_antitone_h c.F (mem_Icc.mp hh).2
    exact ⟨tall.trans (Nat.mul_le_mul_left 2 mon),mid.trans mon⟩

private lemma ordinary_sum {c : CaseIICtx} {j M : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (K : Finset (Fin c.N)) (mem : K∈c.Ks)
    (mass : 2*(K.card/2)≤c.Δ) (none : ∀ r∈Icc 3 M,¬MixedAt c r)
    (tall : 3*(K.card/2)≤2*layerW c.F M) :
    let k := K.card/2
    (∑ h∈Icc 1 M,layerW c.F h)≤M*k+∑ h∈Icc 1 M,layerW (fitBdrySelected c K k) h := by
  intro k
  have pos : 1≤k := le_trans (by decide : 1≤3) (c.hK_bounds mem).2.2.1
  have all h (hh : h∈Icc 1 M) : layerW c.F h≤k+layerW (fitBdrySelected c K k) h := by
    have range := mem_Icc.mp hh
    have bigger := layerW_antitone_h c.F range.2
    change 3*k≤2*layerW c.F M at tall
    obtain ⟨t,ht,U,V,hu,hv,eq,a,b,width⟩ := layerW_shiftFam_achieved_UV c.hn c.hm c.hS range.1
      (by change 1≤layerW c.F h;omega)
    rw [top.hk0,Nat.add_zero] at eq
    change layerW c.F h=_ at width
    have high : t+k<countGe c.n U ∨ c.d-t+k<countGe c.m V := by
      by_cases low : h≤2
      · have m := layerW_antitone_h c.F (low.trans w.hh_bounds.1)
        have g := w.hWh_sub_Δ.2
        have td := c.hS t ht
        change 2*k≤c.Δ at mass
        omega
      have pure : U=1 ∨ V=1 := by
        by_contra! no
        exact none h (mem_Icc.mpr ⟨by omega,range.2⟩) ⟨t,ht,U,V,by omega,by omega,eq,a,b,width⟩
      exact pure_bigger top ht (by omega) hu hv eq a b pure width (by omega)
    rw [Nat.add_comm]
    exact full_cell K pos ht range.1 hu hv eq a b high width
  have sum := sum_le_sum (s:=Icc 1 M) all
  simpa only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,Nat.cast_id] using sum


/-- The entire prefix survives one capped extraction. An interior maximizing
cell pays the extra loss at height one. In its absence the ordinary extraction
retains each maximizing endpoint. -/
theorem fitBdry_pair_prefix {c : CaseIICtx} {j l M : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap l)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v)
    (K : Finset (Fin c.N)) (mem : K∈c.Ks) (mass : 2*(K.card/2)≤c.Δ)
    (tall : 3*(K.card/2)≤2*layerW c.F M)
    (mid : 2*gap2Q (K.card/2) (bdryDef c.G c.D K) 2≤layerW c.F M) :
    ∃ e, 1≤e ∧ (∑ h∈Icc 1 M,layerW c.F h) ≤
      M*(K.card/2)+∑ h∈Icc 1 M,layerW (fitBdrySelected c K e) h := by
  classical
  by_cases donor : ∃ r∈Icc 3 M,MixedAt c r
  · obtain ⟨r,rr,hit⟩ := donor
    have hk := (c.hK_bounds mem).2.2.1
    exact ⟨_,(by unfold gap2Q;omega),donor_sum top w v o p K mem mass rr hit tall mid⟩
  push Not at donor
  exact ⟨_,(by have := (c.hK_bounds mem).2.2.1;omega),ordinary_sum top w K mem mass donor tall⟩

/-- Through degree 21, the opposite matching inequality already funds the
entire prefix for a second component, independently of the terminal cell. -/
theorem fitBdry_pair_prefix_low {c : CaseIICtx} {j l : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap l)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v)
    {K : Finset (Fin c.N)} (mem : K∈c.Ks.erase w.K_star) (degree : c.D≤21) (fail : ¬c.Goal) :
    ∃ e, 1≤e ∧ (∑ h∈Icc 1 (c.D-1),layerW c.F h) ≤
      (c.D-1)*(K.card/2)+∑ h∈Icc 1 (c.D-1),layerW (fitBdrySelected c K e) h := by
  classical
  let R := c.Ks.erase w.K_star
  let k := K.card/2
  let b := bdryDef c.G c.D K
  have kMem := List.mem_of_mem_erase mem
  have first : prefixMass c.Ks=w.w_star+prefixMass R :=
    ((List.perm_cons_erase w.hK).map (fun J=>J.card/2)).sum_eq
  have second : k≤prefixMass R := List.le_sum_of_mem (List.mem_map_of_mem (f:=fun J : Finset (Fin c.N)=>J.card/2) mem)
  have delta : prefixMass c.Ks≤c.Δ := Nat.le_add_right ..
  have small : k≤w.w_star := Nat.div_le_div_right (o.hK_max K kMem)
  have same : v.w_star=w.w_star := congrArg (fun n : ℕ=>n/2) (le_antisymm (o.hK_max _ v.hK) (p.hK_max _ w.hK))
  have wb : 3*w.b_star<c.D := (c.hK_bounds w.hK).1
  have vb : 3*v.b_star<c.D := (c.hK_bounds v.hK).1
  have wd : c.D≤2*w.w_star := (c.hK_bounds w.hK).2.2.2
  have bd : b≤c.Bonus := top.hbdry_bonus K kMem
  have gb : 3*b<2*k := (c.hK_bounds kMem).1.trans_le (c.hK_bounds kMem).2.2.2
  let I := Icc 2 c.D
  let g h := c.Δ-layerW c.F h
  have hd := c.hD5
  have last : c.D∈I := mem_Icc.mpr ⟨by omega,le_rfl⟩
  have pen : c.D-1∈I.erase c.D := mem_erase.mpr ⟨by omega,mem_Icc.mpr ⟨by omega,by omega⟩⟩
  have part := single_le_sum (f:=g) (fun _ _=>Nat.zero_le _) pen
  have whole := sum_erase_add I g last
  have gain : g (c.D-1)+g c.D+c.Bonus+1<w.w_star := by
    by_contra! bad
    apply fail (fitBdry_double_matching_budget top w v o p ?_)
    change _≤2*(c.Bonus+(∑ h∈I,g h)+1)
    omega
  dsimp only [g] at gain
  have mon := layerW_antitone_h c.F (show c.D-1≤c.D by omega)
  apply fitBdry_pair_prefix top w v o p K kMem
  · change 2*k≤c.Δ;omega
  · change 3*k≤_;omega
  · change 2*((2*k+1+b)/3)≤_;omega

/-- A surviving terminal mixed cell can fund the first-row loss even when both
earlier-width thresholds hold only through the penultimate row. -/
theorem fitBdry_pair_terminal_hit_close {c : CaseIICtx} {j l U V : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap l)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v)
    (K : Finset (Fin c.N)) (mem : K∈c.Ks) (mass : 2*(K.card/2)≤c.Δ)
    (price : c.need≤(c.D-bdryDef c.G c.D K)/2)
    (tall : 3*(K.card/2)≤2*layerW c.F (c.D-1))
    (mid : 2*gap2Q (K.card/2) (bdryDef c.G c.D K) 2≤layerW c.F (c.D-1))
    {A B : List ℕ} (src : (A,B)∈c.F) (hu : 2≤U) (hv : 2≤V) (eq : U+V=c.D+1)
    (red : 1≤countGe A U) (blue : 1≤countGe B V)
    (width : layerW c.F c.D=countGe A U+countGe B V-1)
    (hit : gap2Q (K.card/2) (bdryDef c.G c.D K) 2 < max (countGe A U) (countGe B V)) : c.Goal := by
  let q := gap2Q (K.card/2) (bdryDef c.G c.D K) 2
  have pos : 1≤q := by have := (c.hK_bounds mem).2.2.1;unfold q gap2Q;omega
  have d5 := c.hD5
  apply fitBdry_selective_mixed_close top mem pos price
  apply donor_sum_cost top w v o p K mem mass (r:=c.D) (mem_Icc.mpr ⟨by omega,le_rfl⟩)
  · have raw : layerW c.F c.D≤countGe c.n U+countGe c.m V-c.d-1 := by
      obtain ⟨t,ht,ae,be⟩ := fitBdry_source_drops top.hk0 src
      have td := c.hS t ht
      rw [ae,ns_countGe_drop_antitone c.hn.2.2] at red width
      rw [be,ns_countGe_drop_antitone c.hm.2.2] at blue width
      omega
    have ih : ∃ i, (i=0 ∨ i=q) ∧ i<countGe A U ∧ q-i<countGe B V := by
      change q<max _ _ at hit
      by_cases yes : q<countGe A U
      · exact ⟨q,.inr rfl,yes,by omega⟩
      exact ⟨0,.inl rfl,by omega,by omega⟩
    have out := fitBdry_selected_source top pos rfl (by omega : 1≤U) (by omega : 1≤V) eq src raw
      (by simpa only [if_neg (show U≠1 by omega),if_neg (show V≠1 by omega),Nat.add_zero] using ih)
    simpa only [if_neg (show U≠1 by omega),if_neg (show V≠1 by omega),Nat.add_zero] using out
  · intro h hh away
    have range := mem_Icc.mp hh
    have mon := layerW_antitone_h c.F (show h≤c.D-1 by omega)
    exact ⟨tall.trans (Nat.mul_le_mul_left 2 mon),mid.trans mon⟩

/-- In a two-component opposite overflow, pure terminal widths are always
paid. A mixed final cell also pays whenever its two-color extraction survives. -/
theorem fitBdry_double_pair_close {c : CaseIICtx} {j l : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap l)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v) (two : c.Ks.length=2)
    (last : layerW c.F c.D≤tauAB c.G (c.D-1) 0 ∨ ∀ K∈c.Ks.erase w.K_star,
      3*(K.card/2)≤2*layerW c.F c.D ∧ 2*gap2Q (K.card/2) (bdryDef c.G c.D K) 2≤layerW c.F c.D) : c.Goal := by
  classical
  by_contra fail
  let R := c.Ks.erase w.K_star
  have first := List.perm_cons_erase w.hK
  have nR : R.length=1 := by have len : c.Ks.length=R.length+1 := first.length_eq; omega
  obtain ⟨K,hK⟩ := List.length_eq_one_iff.mp nR
  have km : K∈R := hK ▸ List.mem_singleton_self _
  have mem : K∈c.Ks := List.mem_of_mem_erase km
  let k := K.card/2
  let b := bdryDef c.G c.D K
  let q := gap2Q k b 2
  have weight : prefixMass c.Ks=w.w_star+prefixMass R := (first.map (fun K=>K.card/2)).sum_eq
  have mass : c.Δ=w.w_star+k+c.X.card := by
    change prefixMass c.Ks+c.X.card=_
    rw [weight,hK]
    simp [prefixMass,k]
  have small : k≤w.w_star := Nat.div_le_div_right (o.hK_max K mem)
  have mass2 : 2*(K.card/2)≤c.Δ := by change 2*k≤_;omega
  have price := top.hneed_omit _ w.hK (by omega)
  change c.need≤prefixCredit c.G c.D R at price
  rw [hK] at price
  simp only [prefixCredit,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at price
  have cap := c.hK_bounds mem
  have k3 : 3≤k := cap.2.2.1
  have qval : q=(2*k+1+b)/3 := rfl
  have positive : 1≤q := by omega
  have d5 := c.hD5
  have pure_upper (endpoint : layerW c.F c.D≤tauAB c.G (c.D-1) 0) : c.Goal := by
    let M := c.D-1
    have sum := fitBdry_double_last_slacks top w v o p fail
    have mon := layerW_antitone_h c.F (show c.D-1≤c.D by omega)
    have all := fitBdry_sublist_pure_tau c.Ks (List.Sublist.refl _)
    have cost : tauAB (delIntEdgesList c.G c.Ks) (c.D-1) 0 ≤ c.X.card :=
      tauAB_le_of_coloring (hasABColoring_zero_right c.hdegH)
    rw [two] at all
    have delta : prefixMass c.Ks+c.X.card=c.Δ := rfl
    have bh : 3*b<c.D := cap.1
    have tall : 3*k≤2*layerW c.F M := by dsimp only [M];omega
    have mid : 2*q≤layerW c.F M := by dsimp only [M];omega
    obtain ⟨e,he,lower⟩ := fitBdry_pair_prefix top w v o p K mem mass2 tall mid
    exact caps_last_close top K mem he price lower endpoint
  rcases last with endpoint|wide
  · exact fail (pure_upper endpoint)
  obtain endpt|⟨A,B,U,V,src,hu,hv,eq,red,blue,raw,_⟩ := fitBdry_width_endpoint_or_interior top (h:=c.D) (by omega)
  · exact fail (pure_upper endpt)
  obtain ⟨t,ht,ae,be⟩ := fitBdry_source_drops top.hk0 src
  rw [ae,ns_countGe_drop_antitone c.hn.2.2] at red
  rw [be,ns_countGe_drop_antitone c.hm.2.2] at blue
  have donor : MixedAt c c.D := ⟨t,ht,U,V,hu,hv,eq,by omega,by omega,raw⟩
  have ⟨tall,mid⟩ := wide K km
  have paid := donor_sum top w v o p K mem mass2 (mem_Icc.mpr ⟨by omega,le_rfl⟩) donor tall mid
  exact fail (fitBdry_selective_mixed_close top mem positive price paid)


/-- Select the second component for a capped deletion and extract all smaller
components monochromatically. The terminal mixed row saves the first-row
excess and survives every remaining shift when its excess covers their largest
half-size. -/
theorem fitBdry_double_selective_tail {c : CaseIICtx} {j l : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap l)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v)
    {K : Finset (Fin c.N)} (mem : K∈c.Ks.erase w.K_star) {m : ℕ}
    (small : ∀ L∈(c.Ks.erase w.K_star).erase K,L.card/2≤m)
    (mid : 2*gap2Q (K.card/2) (bdryDef c.G c.D K) 2≤layerW c.F c.D)
    (retained : gap2Q (K.card/2) (bdryDef c.G c.D K) 2+
      prefixMass ((c.Ks.erase w.K_star).erase K)+m≤layerW c.F c.D) : c.Goal := by
  classical
  let R := c.Ks.erase w.K_star
  let P := R.erase K
  let k := K.card/2
  let b := bdryDef c.G c.D K
  let q := gap2Q k b 2
  have first := List.perm_cons_erase w.hK
  have second := List.perm_cons_erase mem
  have subR : R.Sublist c.Ks := List.erase_sublist ..
  have subP : P.Sublist c.Ks := (List.erase_sublist ..).trans subR
  have kMem : K∈c.Ks := subR.subset mem
  have nf : c.Ks.length=R.length+1 := first.length_eq
  have ns : R.length=P.length+1 := second.length_eq
  have multiple : 2≤c.Ks.length := by omega
  have weight : prefixMass c.Ks=w.w_star+prefixMass R := (first.map (fun L=>L.card/2)).sum_eq
  have wt : prefixMass R=k+prefixMass P := (second.map (fun L=>L.card/2)).sum_eq
  have mass : prefixMass c.Ks≤c.Δ := Nat.le_add_right ..
  have maximal : k≤w.w_star := Nat.div_le_div_right (o.hK_max _ kMem)
  have mass2 : 2*(K.card/2)≤c.Δ := by change 2*k≤_;omega
  have credit : prefixCredit c.G c.D R=(c.D-b)/2+prefixCredit c.G c.D P :=
    (second.map (fun L=>(c.D-bdryDef c.G c.D L)/2)).sum_eq
  have fund := top.hneed_omit _ w.hK multiple
  change c.need≤prefixCredit c.G c.D R at fund
  have nd : R.Nodup := c.hnd.erase _
  have k3 : 3≤k := (c.hK_bounds kMem).2.2.1
  have hp : 1≤q := by dsimp [q,gap2Q];omega
  have hd := c.hD5
  rcases fitBdry_width_endpoint_or_interior top (h:=c.D) (by omega) with endpoint|⟨A,B,U,V,src,hu,hv,eq,red,blue,raw,_⟩
  · by_cases two : c.Ks.length=2
    · exact fitBdry_double_pair_close top w v o p two (.inl endpoint)
    exact fitBdry_double_selective_pure top w v o p multiple (.inl (by omega)) endpoint
  obtain ⟨t,ht,ae,be⟩ := fitBdry_source_drops top.hk0 src
  rw [ae,ns_countGe_drop_antitone c.hn.2.2] at red
  rw [be,ns_countGe_drop_antitone c.hm.2.2] at blue
  have donor : MixedAt c c.D := ⟨t,ht,U,V,hu,hv,eq,by omega,by omega,raw⟩
  have only := mixed_cost K hp rfl donor mid
  by_contra fail
  have slacks := fitBdry_double_last_slacks top w v o p fail
  have mono := layerW_antitone_h c.F (show c.D-1≤c.D by omega)
  have tall : 3*k≤2*layerW c.F (c.D-1) := by omega
  have base := donor_sum_cost top w v o p K kMem mass2 (r:=c.D) (mem_Icc.mpr ⟨by omega,le_rfl⟩) only
    (fun h hh away => by
      have span := mem_Icc.mp hh
      have mon := layerW_antitone_h c.F (show h≤c.D-1 by omega)
      exact ⟨tall.trans (Nat.mul_le_mul_left 2 mon),mid.trans (layerW_antitone_h c.F span.2)⟩)
  have high : prefixMass P+(m-1)<layerW (fitBdrySelected c K q) c.D := by
    change q+prefixMass P+m≤layerW c.F c.D at retained
    change 2*q≤layerW c.F c.D at mid
    by_cases nonzero : 0<m
    · omega
    have nil : P=[] := by
      by_contra h
      obtain ⟨J,hJ⟩ := List.exists_mem_of_ne_nil P h
      have large := (c.hK_bounds (subP.subset hJ)).2.2.1
      have low := small J hJ
      omega
    rw [nil];simp only [prefixMass,List.map_nil,List.sum_nil,Nat.zero_add];omega
  have rows := sum_le_sum (s:=Icc 1 c.D) (fun h hh =>
    fitBdry_selected_after_retains (K:=K) hp P (nd.erase _) (g:=m-1)
      (fun L hL => (small L hL).trans (by omega)) high hh)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,Nat.cast_id] at rows
  apply fail
  apply fitBdry_selective_mixed_sublist_close top kMem subP nd.not_mem_erase hp (credit ▸ fund)
  change _≤c.D*(k+prefixMass P)+∑ h∈Icc 1 c.D,layerW (fitBdrySelectedAfter K q P) h
  rw [Nat.mul_add,Nat.add_assoc]
  exact base.trans (Nat.add_le_add_left rows _)

/-- In an unpaid opposite overflow, the terminal width exceeds the combined
mass of the other components by the unused half of the boundary bonus. -/
theorem fitBdry_double_selective_light {c : CaseIICtx} {j l : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap l)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v)
    {K : Finset (Fin c.N)} (mem : K∈c.Ks.erase w.K_star)
    (mid : 2*gap2Q (K.card/2) (bdryDef c.G c.D K) 2≤layerW c.F c.D)
    (light : ∀ L∈(c.Ks.erase w.K_star).erase K,L.card/2 ≤
      K.card/2-gap2Q (K.card/2) (bdryDef c.G c.D K) 2+c.X.card+c.Bonus/2+1) : c.Goal := by
  classical
  by_contra fail
  let R := c.Ks.erase w.K_star
  let P := R.erase K
  let k := K.card/2
  let q := gap2Q k (bdryDef c.G c.D K) 2
  have same : v.w_star=w.w_star := congrArg (fun n : ℕ=>n/2) (le_antisymm (o.hK_max _ v.hK) (p.hK_max _ w.hK))
  have wB := top.hbdry_bonus _ w.hK
  have vB := top.hbdry_bonus _ v.hK
  change w.b_star≤c.Bonus at wB
  change v.b_star≤c.Bonus at vB
  have wb : 3*w.b_star<2*w.w_star := (c.hK_bounds w.hK).1.trans_le (c.hK_bounds w.hK).2.2.2
  have vb : 3*v.b_star<2*v.w_star := (c.hK_bounds v.hK).1.trans_le (c.hK_bounds v.hK).2.2.2
  have tail := single_le_sum (s:=Icc 2 c.D) (f:=fun h=>c.Δ-layerW c.F h) (fun _ _=>Nat.zero_le _)
    (mem_Icc.mpr (show 2≤c.D ∧ c.D≤c.D by have := c.hD5;omega))
  have lo : c.Δ+c.Bonus/2+1<w.w_star+layerW c.F c.D := by
    by_contra! bad
    exact fail (fitBdry_double_matching_budget top w v o p (by omega))
  have first : prefixMass c.Ks=w.w_star+prefixMass R :=
    ((List.perm_cons_erase w.hK).map (fun J=>J.card/2)).sum_eq
  have second : prefixMass R=k+prefixMass P :=
    ((List.perm_cons_erase mem).map (fun J=>J.card/2)).sum_eq
  have delta : prefixMass c.Ks+c.X.card=c.Δ := rfl
  have geom : 3*bdryDef c.G c.D K<2*k := (c.hK_bounds (List.mem_of_mem_erase mem)).1.trans_le
    (c.hK_bounds (List.mem_of_mem_erase mem)).2.2.2
  have k3 : 3≤k := (c.hK_bounds (List.mem_of_mem_erase mem)).2.2.1
  have qdef : q=(2*k+1+bdryDef c.G c.D K)/3 := rfl
  apply fail (fitBdry_double_selective_tail top w v o p mem light mid ?_)
  change q+prefixMass P+(k-q+c.X.card+c.Bonus/2+1)≤layerW c.F c.D
  omega

end Erdos561
