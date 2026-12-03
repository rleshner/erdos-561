module
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenAllocationCounts
public section
open Finset SimpleGraph
open scoped Classical
namespace Erdos561

lemma fitBdry_raw_end_residual {c : CaseIICtx} {j h : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (raw : fitBdry_source_end c h) :
    layerW c.F h+w.w_star≤c.Δ+(w.a'.length+countGe w.b' h-1) := by
  have endp := fitBdry_raw_end_upper top w raw
  have mass := w.hsumΔ
  change w.W₁+w.w_star+w.W₂+c.X.card=c.Δ at mass
  have a : w.a.length≤w.W₁+w.a'.length := by change _≤w.W₁+(w.a.drop w.W₁).length; rw [List.length_drop]; omega
  have b : countGe w.b h≤w.W₂+c.X.card+countGe w.b' h := by
    change _≤w.W₂+c.X.card+countGe (w.b.drop (w.W₂+c.X.card)) h
    rw [ns_countGe_drop_antitone w.hb.2.2]; omega
  omega

private lemma early_charge {c : CaseIICtx} {j h q R : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w)
    (raw : fitBdry_source_end c h) (high : 3≤h)
    (upper : w.W₁≤R) (large : 2*w.w_star≤3*R) (half : w.w_star≤2*(q+c.X.card)) :
    4*layerW c.F h ≤ 4*c.Δ+2*tauAB c.H 0 (h-1)+2*min q (tauAB c.H 0 (h-1))+R := by
  let C := w.w_star+1-w.a'.length
  let y := countGe w.b' h
  let T := tauAB c.H 0 (h-1)
  have short : w.a'.length≤w.w_star := by have f := o.hfitA; rw [w.hK_card] at f; omega
  have cap := fitBdry_U_bound w o.hfitA (by omega : 2≤h)
  change y≤2*C-excessSum w.a'+T at cap
  have src := fitBdry_raw_end_residual top w raw
  have pos := isValidSeq_length_pos w.ha'
  change layerW c.F h+w.w_star≤c.Δ+(w.a'.length+y-1) at src
  have py : layerW c.F h+C≤c.Δ+y := by dsimp [C]; omega
  have s : w.a.length≤w.W₁+w.a'.length := by change _≤w.W₁+(w.a.drop w.W₁).length; rw [List.length_drop]; omega
  have cp := fitBdry_source_parity_count top w.hmem 3
  change 2+2*countGe w.b 3≤w.a.length at cp
  have eq := fitBdry_raw_end_upper top w raw
  have tall := countGe_antitone_nat w.b high
  have mass := w.hsumΔ
  change w.W₁+w.w_star+w.W₂+c.X.card=c.Δ at mass
  have deficit : 2*layerW c.F h+3*C≤2*(c.Δ+q)+R := by dsimp [C]; omega
  change 4*layerW c.F h≤4*c.Δ+2*T+2*min q T+R
  by_cases lot : q<T
  · omega
  rw [min_eq_right (by omega : T≤q)]
  by_cases gt : c.Δ+T<layerW c.F h
  · have nz := fitBdry_hits_not_zo gt
    have pack := fitBdry_open_budget_pack_three top w short high nz src
    have by3 := (Nat.mul_le_mul_right (countGe w.b' h) high).trans ((fitBdry_open_filtered_mul ..).trans pack)
    change 3*y≤w.w_star at by3
    omega
  · omega

private lemma late_charge {c : CaseIICtx} {j h q : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w)
    (raw : fitBdry_source_end c h) (high : 5≤h) (degree : c.D≤7)
    (upper : w.W₁≤w.w_star) (half : w.w_star≤2*(q+c.X.card)) :
    layerW c.F h≤c.Δ+min q (tauAB c.H 0 (h-1)) := by
  have short : w.a'.length≤w.w_star := by have f := o.hfitA; rw [w.hK_card] at f; omega
  have src := fitBdry_raw_end_residual top w raw
  have s : w.a.length≤w.W₁+w.a'.length := by change _≤w.W₁+(w.a.drop w.W₁).length; rw [List.length_drop]; omega
  have cp := fitBdry_source_parity_count top w.hmem 5
  change 2+4*countGe w.b 5≤w.a.length at cp
  have raw' := fitBdry_raw_end_upper top w raw
  have tall := countGe_antitone_nat w.b high
  have mass := w.hsumΔ
  change w.W₁+w.w_star+w.W₂+c.X.card=c.Δ at mass
  have t : layerW c.F h≤c.Δ+tauAB c.H 0 (h-1) := by
    by_contra! gt
    have cut := fitBdry_open_pure_cutoff w short (by omega : 2≤h) (fitBdry_hits_not_zo gt) src
    have bd : w.b_star≤1 := top.hbdry7 _ w.hK degree
    omega
  omega

private lemma left_allocation {c : CaseIICtx} {j : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (degree : c.D≤7)
    (left : w.W₁=0) (fill : w.w_star≤2*w.W₂) :
    j=2 ∧ 2*countGe w.b' 2≤w.w_star ∧ w.w_star+2≤2*w.a'.length ∧
      countGe c.n 2+countGe c.m 2≤c.d+c.Δ+1 ∧
      (∀ h,3≤h → fitBdry_source_end c h → layerW c.F h≤c.Δ) := by
  have A : w.a'=w.a := by change w.a.drop w.W₁=w.a; rw [left,List.drop_zero]
  have sh : w.a'.length≤w.w_star := by have f := o.hfitA; rw [w.hK_card] at f; omega
  have cp := fitBdry_source_parity_count top w.hmem 3
  change 2+2*countGe w.b 3≤w.a.length at cp
  rw [←A] at cp
  have vj : w.v=j := by have := w.huv; have := o.hu1; omega
  have y := w.hyv_lo
  change 2≤countGe w.b' w.v at y
  rw [vj] at y
  have wt : j=2 := by
    have gt := w.hh_bounds.1
    by_contra! ne
    have mono := countGe_antitone_nat w.b (by omega : 3≤j)
    change 2≤countGe (w.b.drop (w.W₂+c.X.card)) j at y
    rw [ns_countGe_drop_antitone w.hb.2.2] at y
    omega
  subst j
  have src := fitBdry_open_multi_compare_witness w w top.hk0
  rw [o.hu1,vj,countGe_one_eq_length w.ha'] at src
  have p := fitBdry_open_budget_reserve w sh (by decide : 2≤2) o.hnotZO src
  have m := (fitBdry_open_filtered_mul w.b' 2).trans p
  have cap := w.hyv_hi
  change countGe w.b' w.v≤w.w_star-c.X.card at cap
  rw [vj] at cap
  have bd : w.b_star≤1 := top.hbdry7 _ w.hK degree
  have packed : 2*countGe w.b' 2≤w.w_star := by omega
  have gt : c.Δ<layerW c.F 2 := by
    by_contra! le
    exact o.hnotZO ⟨0,1,rfl,Or.inl rfl,le.trans (Nat.le_add_right ..)⟩
  have half : w.w_star+2≤2*w.a'.length := by omega
  have f := fitBdry_Ea_lt_c w o.hu1 o.hfitA o.hnotZO
  have e := mul_countGe_le_excessSum w.ha' (by decide : 2≤2)
  change 1*countGe w.a' 2≤excessSum w.a' at e
  obtain ⟨i,hi,aa,bb⟩ := fitBdry_k0_witness_shift w top.hk0
  have a : countGe c.n 2≤ i+countGe w.a' 2 := by rw [A,aa,ns_countGe_drop_antitone c.hn.2.2]; omega
  have b : countGe c.m 2≤c.d-i+w.W₂+c.X.card+countGe w.b' 2 := by
    change _≤_+countGe (w.b.drop _) 2
    rw [bb,List.drop_drop,ns_countGe_drop_antitone c.hm.2.2]; omega
  have mass := w.hsumΔ
  change w.W₁+w.w_star+w.W₂+c.X.card=c.Δ at mass
  have hx := c.hS i hi
  refine ⟨rfl,packed,half,by omega,?_⟩
  intro h high raw
  have src' := fitBdry_raw_end_upper top w raw
  have less := countGe_antitone_nat w.b high
  rw [←A] at src'
  omega


/-- In low degree, a large blue allocation excludes mixed overflows and leaves
only the two opposite endpoints at heights three and four to be paid. -/
theorem fitBdry_double_short_allocation {c : CaseIICtx} {j k : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k) (o : FitBdryOneFitOverflow w)
    (p : FitBdryOneFitOverflow v) (degree : c.D≤7) (left : w.W₁=0)
    (fill : 2*w.w_star≤3*w.W₂) (opp : v.W₁≤w.W₂) (small : v.W₁≤w.w_star) : c.Goal := by
  classical
  obtain ⟨rfl,pack,half,interior,left_end⟩ := left_allocation top w o degree left (by omega)
  let q := w.a'.length-c.X.card-1
  let T h := tauAB c.H 0 (h-1)
  let W := layerW c.F
  let R := w.W₂
  have same : v.w_star=w.w_star := congrArg (fun n : ℕ => n/2)
    (le_antisymm (o.hK_max _ v.hK) (p.hK_max _ w.hK))
  have room : v.w_star≤2*(q+c.swap.X.card) := by
    change v.w_star≤2*(q+c.X.card)
    dsimp [q]; omega
  have opposite (h : ℕ) (hh : 3≤h) (gt : c.Δ<W h) : fitBdry_source_end c.swap h := by
    rcases fitBdry_signed_endpoints top (by omega : 1≤h) (by change 0<W h; omega) with l|r|⟨u,b,lu,lb,_,raw⟩
    · exact ((Nat.not_lt_of_ge (left_end h hh l)) gt).elim
    · exact r
    · have a := countGe_antitone_nat c.n lu
      have v' := countGe_antitone_nat c.m lb
      change W h=_ at raw
      omega
  have early (h : ℕ) (hh : 3≤h) : 4*W h≤4*c.Δ+2*T h+2*min q (T h)+R := by
    by_cases gt : c.Δ<W h
    · have z := early_charge top.swap v p (opposite h hh gt) hh opp (by omega) room
      rw [swap_layerW_F] at z
      exact z
    · omega
  have late (h : ℕ) (hh : 5≤h) : 4*W h≤4*c.Δ+2*T h+2*min q (T h) := by
    by_cases gt : c.Δ<W h
    · have z := late_charge top.swap v p (opposite h (by omega) gt) hh degree (by omega) room
      rw [swap_layerW_F] at z
      change W h≤c.Δ+min q (T h) at z
      omega
    · omega
  have raw := fitBdry_open_multi_compare_witness w w top.hk0
  have v2 : w.v=2 := by have := o.hu1; have := w.huv; omega
  rw [o.hu1,v2,countGe_one_eq_length w.ha'] at raw
  have short : w.a'.length≤w.w_star := by have f := o.hfitA; rw [w.hK_card] at f; omega
  have cap := fitBdry_U_bound w o.hfitA (by decide : 2≤2)
  change countGe w.b' 2≤2*(w.w_star+1-w.a'.length)-excessSum w.a'+T 2 at cap
  change W 2+w.w_star≤c.Δ+(w.a'.length+countGe w.b' 2-1) at raw
  have r2 : 2*W 2≤2*c.Δ+T 2+countGe w.b' 2 := by omega
  have y := w.hyv_lo
  change 2≤countGe w.b' w.v at y
  rw [v2] at y
  have ex := mul_countGe_le_excessSum w.hb (by decide : 2≤2)
  change 1*countGe w.b 2≤excessSum w.b at ex
  have reserve : R+countGe w.b' 2 ≤ excessSum w.b := by
    dsimp only [R,TrappedWitness.b'] at y ⊢
    rw [ns_countGe_drop_antitone w.hb.2.2] at y ⊢
    omega
  have d5 := c.hD5
  let J := Icc 5 c.D
  have sumlate := sum_le_sum (s:=J) (fun h hh => late h (mem_Icc.mp hh).1)
  simp only [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul] at sumlate
  have three := early 3 (by decide)
  have four := early 4 (by decide)
  have join (f : ℕ → ℕ) : (∑ h∈Icc 2 c.D,f h)=f 2+f 3+f 4+∑ h∈J,f h := by
    rw [show Icc 2 c.D=insert 2 (insert 3 (insert 4 J)) by ext h; simp only [J,mem_Icc,mem_insert]; omega]
    rw [sum_insert (by simp [J]),sum_insert (by simp [J]),sum_insert (by simp [J])]
    omega
  have count : J.card+1+1+1+1=c.D := by dsimp [J]; rw [Nat.card_Icc]; omega
  have mul : J.card*(4*c.Δ)+16*c.Δ=4*(c.D*c.Δ) := by rw [←count]; ring
  have vol := fitBdry_source_volume top w o
  change 2*W 1+excessSum w.b+(∑ h∈Icc 2 c.D,T h)+(∑ h∈Icc 2 c.D,min q (T h))≤
    2*(c.Δ+c.H.edgeSet.ncard)+(c.Ks.toFinset \ w.Ks₁).card at vol
  rw [join,join] at vol
  have n := card_le_card (sdiff_subset : c.Ks.toFinset \ w.Ks₁ ⊆ c.Ks.toFinset)
  rw [List.toFinset_card_of_nodup c.hnd] at n
  have comp := c.hneed
  have he : c.D*c.Δ+c.E_const+c.H.edgeSet.ncard≤c.G.edgeSet.ncard := c.he_tot
  change (∑h∈Icc 1 c.D,W h)+c.need≤c.G.edgeSet.ncard
  rw [show Icc 1 c.D=insert 1 (Icc 2 c.D) by ext h; simp only [mem_Icc,mem_insert]; omega,
    sum_insert (by simp),join]
  linarith only [sumlate,r2,three,four,reserve,vol,n,comp,he,mul,Nat.zero_le (min q (T 2))]

end Erdos561
