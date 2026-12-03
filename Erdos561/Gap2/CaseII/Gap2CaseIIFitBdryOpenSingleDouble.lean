module
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenTwoHigh
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenLastEighth
@[expose] public section
open Finset SimpleGraph
open scoped Classical
namespace Erdos561

private noncomputable def lowDeficit (c : CaseIICtx) (h : ℕ) := layerW c.F h-(c.Δ+tauAB c.H 0 (h-1))

private theorem deficit_bounds {c : CaseIICtx} {j h : ℕ} (top : CaseIITopData c) (w : TrappedWitness c j)
    (o : FitBdryOneFitOverflow w) (single : c.Ks.length=1) (low : 2≤h)
    (bad : c.Δ+tauAB c.H 0 (h-1)<layerW c.F h) (raw : fitBdry_source_end c h) :
    2*h*lowDeficit c h ≤ w.w_star ∧ (h-1)*(2*lowDeficit c h+c.X.card) ≤ excessSum w.b ∧
    h*(layerW c.F h-c.Δ) ≤w.w_star := by
  obtain ⟨A,B,_,len,_⟩ := fitBdry_single_anchor_facts top w o single
  have gt : c.Δ<layerW c.F h := by omega
  have ⟨_,paid⟩ := fitBdry_source_end_pay top w o single raw gt
  have C : (w.w_star+1-w.a'.length)+w.a'.length=w.w_star+1 := by rw [A]; omega
  have bright : 1≤countGe w.b' h := by omega
  have sh : w.a'.length≤w.w_star := A ▸ len
  have raw' : layerW c.F h+w.w_star≤c.Δ+(w.a'.length+countGe w.b' h-1) := by omega
  have packed := fitBdry_open_budget_reserve w sh low (fitBdry_hits_not_zo bad) raw'
  rw [fitBdry_single_boundary_zero top w single,Nat.zero_sub,Nat.add_zero] at packed
  have mult := (fitBdry_open_filtered_mul (l:=w.b') (h:=h)).trans packed
  have cost := fitBdry_U_bound w o.hfitA low
  change countGe w.b' h ≤ 2*(w.w_star+1-w.a'.length)-excessSum w.a' +tauAB c.H 0 (h-1) at cost
  have dc : 2*lowDeficit c h ≤ countGe w.b' h := by unfold lowDeficit; omega
  have original : 2*lowDeficit c h+c.X.card ≤ countGe w.b h := by
    rw [B,ns_countGe_drop_antitone w.hb.2.2] at bright dc
    omega
  refine ⟨?_, (Nat.mul_le_mul_left (h-1) original).trans (mul_countGe_le_excessSum w.hb low),?_⟩
  · simpa only [Nat.mul_left_comm,Nat.mul_assoc,Nat.mul_comm] using (Nat.mul_le_mul_left h dc).trans mult
  · apply le_trans (Nat.mul_le_mul_left h ?_) mult
    omega

private theorem either_bounds {c : CaseIICtx} {j k h : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v) (single : c.Ks.length=1) (low : 2≤h)
    (big : excessSum v.b≤excessSum w.b) (xE : c.X.card≤excessSum w.b) :
    2*h*lowDeficit c h ≤ w.w_star ∧ 2*(h-1)*lowDeficit c h+c.X.card ≤ excessSum w.b ∧
      (0<lowDeficit c h → h*(layerW c.F h-c.Δ) ≤w.w_star) := by
  by_cases bad : c.Δ+tauAB c.H 0 (h-1)<layerW c.F h
  swap
  · rw [show lowDeficit c h=0 from Nat.sub_eq_zero_of_le (le_of_not_gt bad)]
    simp only [mul_zero,zero_add,Nat.zero_le,true_and,lt_self_iff_false,false_implies,and_true]
    exact xE
  have either : (2*h*lowDeficit c h≤w.w_star) ∧ (h-1)*(2*lowDeficit c h+c.X.card)≤excessSum w.b ∧ h*(layerW c.F h-c.Δ)≤w.w_star := by
    have hex := fitBdry_signed_endpoints top ((by decide : 1≤2).trans low) (by omega : 0<layerW c.F h)
    rcases hex with left|right|⟨u,b,lu,lb,_,raw⟩
    · exact deficit_bounds top w o single low bad left
    · have ss : v.w_star=w.w_star := congrArg (fun n : ℕ => n/2) (le_antisymm (o.hK_max _ v.hK) (p.hK_max _ w.hK))
      have bd : c.swap.Δ+tauAB c.swap.H 0 (h-1)<layerW c.swap.F h := by rwa [swap_layerW_F]
      have ⟨a,b,d⟩ := deficit_bounds top.swap v p single low bd right
      have de : lowDeficit c.swap h = lowDeficit c h := by unfold lowDeficit; rw [swap_layerW_F];rfl
      rw [de,ss] at a
      rw [de] at b; rw [swap_layerW_F,ss] at d
      exact ⟨a,b.trans big,d⟩
    · have orig := fitBdry_match_opposite_original top w v o p single
      have a := countGe_antitone_nat c.n lu
      have b := countGe_antitone_nat c.m lb
      omega
  have mono := Nat.mul_le_mul_right c.X.card (show 1≤h-1 by omega)
  have bounded := either.2.1
  rw [Nat.mul_add] at bounded
  rw [Nat.mul_left_comm (h-1) 2] at bounded
  exact ⟨either.1,by linarith only [bounded,mono],fun _ => either.2.2⟩

private theorem single_high_rows {c : CaseIICtx} {j k h : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v) (single : c.Ks.length=1)
    (large : 8≤c.D) (pos : h=c.D ∨ 10≤c.D ∧ h=c.D-1) :
    let gain := if h=c.D then w.w_star/4-1 else w.w_star/8-1
    layerW c.F h+gain ≤ c.Δ+min (w.a.length-c.X.card-1) (tauAB c.H 0 (h-1)) := by
  intro g
  have hi : 8≤h := by omega
  have cap := fitBdry_signed_cap_high top w v o p single hi
  obtain ⟨_,_,mass,_,_⟩ := fitBdry_single_anchor_facts top w o single
  have wge := (c.hK_bounds w.hK).2.2.1
  change 3≤w.w_star at wge
  rcases fitBdry_width_endpoint_or_interior top (by omega : 2≤h) with endpoint|⟨A,B,U,V,_,u,v2,eq,_,_,width,_⟩
  · have zero := fitBdry_single_boundary_zero top w single
    change (∑ x ∈ w.K_star, (c.D-degIn c.G w.K_star x))=0 at zero
    have full (x) (hx : x∈w.K_star) : c.D ≤degIn c.G w.K_star x := by
      have l := sum_eq_zero_iff.mp zero x hx; omega
    rcases pos with eq | ⟨ten,eq⟩
    · obtain ⟨Q,_,size,cover⟩ := fitBdry_one_neighbor_set_eight c.G w.K_star large full
      have pay := fitBdry_single_pure_tau w single Q cover (show c.D≤h-1+1 by omega)
      rw [tauAB_comm c.H (h-1) 0] at pay
      rw [w.hK_card] at size
      simp only [g,if_pos eq]
      omega
    · obtain ⟨Q,_,size,cover⟩ := fitBdry_two_neighbor_set_ten c.G w.K_star ten full
      have pay := fitBdry_single_pure_tau w single Q cover (show c.D≤h-1+2 by omega)
      rw [tauAB_comm c.H (h-1) 0] at pay
      rw [w.hK_card] at size
      simp only [g,if_neg (show h≠c.D by omega)]
      omega
  · have bound := fitBdry_double_high_interior top w v o p single hi u v2 eq width
    simp only [g]; split <;> omega

private theorem small_arith (w e x lost a b c d B s G : ℕ) (mode : s=6 ∨ s=8 ∨ s=10)
    (G6 : s=6 → G=w/8 ∧ c=0 ∧ d=0)
    (G8 : s=8 → G=w/4-1 ∧ d=0) (G10 : s=10 → G=(w/4-1)+(w/8-1))
    (bonus : s/2≤B+1) (cap2 : 4*a≤w) (cap3 : 6*b≤w) (cap4 : 8*c≤w) (cap5 : 10*d≤w)
    (vol2 : 2*a+x≤e) (vol3 : 4*b+x≤e) (vol4 : 6*c+x≤e) (vol5 : 8*d+x≤e)
    (hole : lost≤x ∨ a=0 ∧ 2*lost+w≤2*e) :
    2*(a+b+c+d)+lost ≤ 2*G+2*B+e := by
  rcases mode with rfl | rfl | rfl
  · obtain ⟨rfl,rfl,rfl⟩ := G6 rfl
    rcases hole with h|⟨rfl,h⟩ <;> omega
  · obtain ⟨rfl,rfl⟩ := G8 rfl
    rcases hole with h|⟨rfl,h⟩ <;> omega
  · obtain rfl := G10 rfl
    rcases hole with h|⟨rfl,h⟩ <;> omega

private theorem low_oriented {c : CaseIICtx} {j k : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v) (single : c.Ks.length=1)
    (small : c.D=6 ∨ c.D=8 ∨ c.D=10) (big : excessSum v.b≤excessSum w.b) : c.Goal := by
  classical
  let I := Icc 2 c.D
  let q := w.a.length-c.X.card-1
  let lost := layerW c.F 2-(c.Δ+q)
  let τ h := tauAB c.H 0 (h-1)
  let g h := if h=c.D then (if c.D=6 then w.w_star/8 else w.w_star/4-1) else if 10≤c.D ∧ h=c.D-1 then w.w_star/8-1 else 0
  obtain ⟨_,_,mass,sh,half⟩ := fitBdry_single_anchor_facts top w o single
  have same : v.w_star=w.w_star := congrArg (fun n : ℕ => n/2) (le_antisymm (o.hK_max _ v.hK) (p.hK_max _ w.hK))
  have six : 6≤c.D := by omega
  have xE : c.X.card ≤ excessSum w.b := by
    have gt := o.hnotZO
    have exc : c.Δ<layerW c.F j := lt_of_not_ge (fun le => gt ⟨0,j-1,by omega,.inl rfl,le.trans (Nat.le_add_right ..)⟩)
    have anchor := fitBdry_open_multi_compare_witness w w top.hk0
    have vj : w.v=j := by have := w.huv; have := o.hu1; omega
    rw [o.hu1,vj,countGe_one_eq_length w.ha'] at anchor
    obtain ⟨A,B,_,_,_⟩ := fitBdry_single_anchor_facts top w o single
    have n := ns_countGe_drop_antitone w.hb.2.2 c.X.card j
    have cap := mul_countGe_le_excessSum w.hb w.hh_bounds.1
    have le : countGe w.b j≤(j-1)*countGe w.b j := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right (countGe w.b j) (show 1≤j-1 by have := w.hh_bounds.1; omega)
    rw [A,B,n] at anchor
    omega
  have bounds (h) (lo : 2≤h) := either_bounds top w v o p single lo big xE
  have hole : lost≤c.X.card ∨ lowDeficit c 2=0 ∧ 2*lost+w.w_star ≤ 2*excessSum w.b := by
    by_cases le : lost≤c.X.card
    · exact .inl le
    have pos : 0<layerW c.F 2 := by dsimp [lost] at le; omega
    have del : lowDeficit c 2=0 := by
      by_contra! no
      have limited := (bounds 2 le_rfl).2.2 (Nat.pos_of_ne_zero no)
      dsimp only [q,lost] at le
      omega
    refine .inr ⟨del,?_⟩
    have bound : layerW c.F 2+1≤w.w_star+excessSum w.b := by
      rcases fitBdry_signed_endpoints top (by decide : 1≤2) pos with left|right|⟨_,_,_,_,eq,_⟩
      · have cap := fitBdry_raw_end_upper top w left
        have e := mul_countGe_le_excessSum w.hb (by decide : 2≤2)
        omega
      · have cap := fitBdry_raw_end_upper top.swap v right
        rw [swap_layerW_F] at cap
        have e := mul_countGe_le_excessSum v.hb (by decide : 2≤2)
        have ⟨_,_,_,vs,_⟩ := fitBdry_single_anchor_facts top.swap v p single
        omega
      · omega
    dsimp only [q,lost] at le ⊢
    omega
  have point (h) (hi : h∈I) : 2*layerW c.F h+2*g h ≤ 2*c.Δ+τ h+min q (τ h)+2*lowDeficit c h+(if h=2 then lost else 0) := by
    by_cases fin : h=c.D ∨ 10≤c.D ∧ h=c.D-1
    · by_cases small6 : c.D=6
      · have hD : h=c.D := by omega
        have raw := fitBdry_double_single_last_eighth top w v o p single
        have gain : g h=w.w_star/8 := by simp [g,hD,small6]
        rw [gain,hD]
        omega
      have large : 8≤c.D := by omega
      have saved := single_high_rows top w v o p single large fin
      have e : g h=(if h=c.D then w.w_star/4-1 else w.w_star/8-1) := by dsimp [g]; rcases fin with f|f <;> simp [f,small6]
      rw [e]
      change layerW c.F h+(if h=c.D then w.w_star/4-1 else w.w_star/8-1) ≤ c.Δ+min q (τ h) at saved
      have le := min_le_right q (τ h)
      omega
    · push Not at fin
      have no : ¬(10≤c.D ∧ h=c.D-1) := fun pair => fin.2 pair.1 pair.2
      rw [show g h=0 by simp [g,fin.1,no]]
      have dc : lowDeficit c h=layerW c.F h-(c.Δ+τ h) := rfl
      by_cases is2 : h=2
      · subst h; simp only [ite_true,eq_self,lost]; omega
      · have cap := fitBdry_signed_cap top w v o p single (by have := (mem_Icc.mp hi).1; omega : 3≤h)
        change _ ≤ c.Δ+q at cap
        rw [if_neg is2]; omega
  have sum := sum_le_sum point
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum] at sum
  have lostSum : (∑ h ∈ I, if h=2 then lost else 0)=lost := by
    rw [sum_eq_single 2]
    · simp
    · intro h _ ne; simp [ne]
    · intro no; exact (no (show 2∈I from mem_Icc.mpr ⟨le_rfl,by omega⟩)).elim
  rw [lostSum] at sum
  have fee : (∑ h ∈ I, lowDeficit c h)=∑ h ∈ Icc 2 5, lowDeficit c h := by
    symm
    apply sum_subset (Icc_subset_Icc_right (show 5≤c.D by omega))
    intro h hi out
    by_contra! nz
    have bad : c.Δ+tauAB c.H 0 (h-1)<layerW c.F h := by change _-_ ≠ 0 at nz; omega
    have bound := fitBdry_open_opposite_nonZO_cutoff top w v o p single hi (fitBdry_hits_not_zo bad)
    have := mem_Icc.mp hi; simp only [mem_Icc] at out; omega
  have set5 : Icc 2 5 = {2,3,4,5} := by decide
  rw [fee,set5] at sum
  simp only [sum_insert (by decide : 2∉({3,4,5} : Finset ℕ)),sum_insert (by decide : 3∉({4,5} : Finset ℕ)),sum_insert (by decide : 4∉({5} : Finset ℕ)),sum_singleton] at sum
  let G := ∑ h ∈ I, g h
  have eval (hD : c.D=6 ∨ c.D=8 ∨ c.D=10) : G=if c.D=6 then w.w_star/8 else if c.D=8 then w.w_star/4-1 else w.w_star/4-1+(w.w_star/8-1) := by
    rcases hD with e|e|e
    · change (∑ h ∈ Icc 2 c.D, g h)=_
      rw [show Icc 2 c.D=({2,3,4,5,6}:Finset ℕ) by rw [e]; decide]
      simp [g,e]
    · change (∑ h ∈ Icc 2 c.D, g h)=_
      rw [show Icc 2 c.D=({2,3,4,5,6,7,8}:Finset ℕ) by rw [e]; decide]
      simp [g,e]
    · change (∑ h ∈ Icc 2 c.D, g h)=_
      rw [show Icc 2 c.D=({2,3,4,5,6,7,8,9,10}:Finset ℕ) by rw [e]; decide]
      simp [g,e,Nat.add_comm]
  have zero (h) (lo : 2≤h) (hi : h≤c.D) (above : c.D<2*h) : lowDeficit c h=0 := by
    by_contra! no
    have bad : c.Δ+tauAB c.H 0 (h-1)<layerW c.F h := by unfold lowDeficit at no; omega
    have cb := fitBdry_open_opposite_nonZO_cutoff top w v o p single (mem_Icc.mpr ⟨lo,hi⟩) (fitBdry_hits_not_zo bad)
    omega
  obtain ⟨K,eq⟩ := List.length_eq_one_iff.mp single
  have bk : bdryDef c.G c.D K=0 := by
    have ident : w.K_star=K := List.mem_singleton.mp (eq ▸ w.hK)
    rw [←ident]; exact fitBdry_single_boundary_zero top w single
  have e : c.E_const=c.D/2 := by simp [CaseIICtx.E_const,eq,bk]
  have need := c.hneed_bdry
  simp only [eq,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,bk,Nat.max_zero,Nat.add_zero] at need
  have bon : c.Bonus+c.need=c.E_const := Nat.sub_add_cancel ((Nat.le_add_right ..).trans c.hneed)
  have b2 := bounds 2 le_rfl
  have b3 := bounds 3 (by decide)
  have b4 := bounds 4 (by decide)
  have b5 := bounds 5 (by decide)
  have ar := small_arith w.w_star (excessSum w.b) c.X.card lost (lowDeficit c 2) (lowDeficit c 3) (lowDeficit c 4) (lowDeficit c 5) c.Bonus c.D G small
    (fun h => ⟨by simp [eval small,h],zero 4 (by decide) (by omega) (by omega),zero 5 (by decide) (by omega) (by omega)⟩)
    (fun h => ⟨by simp [eval small,h],zero 5 (by decide) (by omega) (by omega)⟩) (fun h => by simp [eval small,h]) (by omega) b2.1 b3.1 b4.1 b5.1 b2.2.1 b3.2.1 b4.2.1 b5.2.1 hole
  have one : Icc 1 c.D=insert 1 I := by ext h; simp only [I,mem_Icc,mem_insert]; omega
  change (∑ h ∈ Icc 1 c.D, layerW c.F h)+c.need ≤ c.G.edgeSet.ncard
  rw [one,sum_insert (by simp [I])]
  have card : I.card=c.D-1 := by dsimp [I]; rw [Nat.card_Icc]; omega
  have mul : I.card*(2*c.Δ)+2*c.Δ=2*(c.D*c.Δ) := by
    rw [←Nat.succ_mul,show I.card.succ=c.D by omega]; ring
  have vol := fitBdry_single_source_volume top w o single
  change 2*layerW c.F 1+excessSum w.b+(∑ h ∈ I,τ h)+(∑ h ∈ I,min q (τ h))≤2*(c.Δ+c.H.edgeSet.ncard)+1 at vol
  have he : c.D*c.Δ+c.E_const+c.H.edgeSet.ncard ≤ c.G.edgeSet.ncard := c.he_tot
  dsimp only [G] at ar
  linarith only [sum,ar,mul,vol,he,bon]

private theorem low_degree {c : CaseIICtx} {j k : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v) (single : c.Ks.length=1)
    (small : c.D=6 ∨ c.D=8 ∨ c.D=10) : c.Goal := by
  by_cases big : excessSum v.b≤excessSum w.b
  · exact low_oriented top w v o p single small big
  · obtain ⟨sw,ww,eq⟩ : ∃ z : TrappedWitness c.swap.swap j, FitBdryOneFitOverflow z ∧ excessSum z.b=excessSum w.b := by
      rw [swap_swap_eq]; exact ⟨w,o,rfl⟩
    apply c.swap_goal_iff.mp (low_oriented top.swap v sw p ww single small ?_)
    omega

/-- Every double-overflow configuration on a single extracted component satisfies
its edge bound. The component is closed and has even degree. -/
theorem fitBdry_double_single_close {c : CaseIICtx} {j k : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v) (single : c.Ks.length=1) : c.Goal := by
  by_cases large : 12≤c.D
  · exact fitBdry_double_single_twelve top w v o p single large
  have par := (c.hK_bounds w.hK).2.1
  change (c.D-w.b_star)%2=0 at par
  rw [fitBdry_single_boundary_zero top w single,Nat.sub_zero] at par
  exact low_degree top w v o p single (by have := c.hD5; omega)

end Erdos561
