module
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenSignedCaps
@[expose] public section
open Finset SimpleGraph
open scoped Classical
namespace Erdos561

/-- The excess of the orientation achieving the second layer pays its own
endpoints. Only opposite endpoints with positive pure hitting deficit need credit. -/
theorem fitBdry_signed_volume_close {c : CaseIICtx} {j k : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v) (single : c.Ks.length=1)
    (two : layerW c.F 2 ≤ c.Δ ∨ fitBdry_source_end c 2)
    (gain : ℕ → ℕ) (saved : ∀ h ∈ Icc 2 c.D, 0<gain h →
      layerW c.F h+gain h ≤ c.Δ+min (w.a.length-c.X.card-1) (tauAB c.H 0 (h-1)))
    (budget : w.w_star ≤ 2*c.Bonus + 2*(∑ h ∈ Icc 2 c.D, gain h) + (v.w_star+1-v.a'.length)) : c.Goal := by
  classical
  let I := Icc 2 c.D
  let τ h := tauAB c.H 0 (h-1)
  let q := w.a.length-c.X.card-1
  let P := I.filter fun h => ¬fitBdry_source_end c h ∧ c.Δ+τ h<layerW c.F h
  let debit h := layerW c.F h-(c.Δ+τ h)
  let cost h := if h∈P then debit h else 0
  have same : v.w_star=w.w_star := congrArg (fun n : ℕ => n/2) (le_antisymm (o.hK_max _ v.hK) (p.hK_max _ w.hK))
  have orig := fitBdry_match_opposite_original top w v o p single
  have fees := fitBdry_orientation_debit_bound v p P (fun h hP => by
    obtain ⟨hi,notLeft,gt⟩ := mem_filter.mp hP
    have low := (mem_Icc.mp hi).1
    have gt' : c.swap.Δ+tauAB c.swap.H 0 (h-1)<layerW c.swap.F h := by rwa [swap_layerW_F]
    refine ⟨low,fitBdry_hits_not_zo gt',?_⟩
    rcases fitBdry_signed_endpoints top ((by decide : 1≤2).trans low) (by omega : 0<layerW c.F h) with left|right|⟨u,b,lu,lb,_,raw⟩
    · exact (notLeft left).elim
    · apply (fitBdry_source_end_pay top.swap v p single right ?_).1
      omega
    · have un := countGe_antitone_nat c.n lu
      have bm := countGe_antitone_nat c.m lb
      omega)
  simp only [swap_layerW_F,same,fitBdry_single_boundary_zero top.swap v single,Nat.mul_zero,Nat.zero_sub,Nat.max_zero] at fees
  change 2*(∑ h ∈ P, debit h) + (w.w_star+1-v.a'.length)+1 ≤ w.w_star at fees
  have sumfee : (∑ h ∈ I, cost h)=∑ h ∈ P, debit h := by
    change (∑ h ∈ I, if h∈P then debit h else 0)=_
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (filter_subset ..)]
  have point (h) (hi : h∈I) : 2*layerW c.F h+2*gain h ≤
      2*c.Δ+τ h+min q (τ h)+ countGe w.b h+2*cost h := by
    have low := (mem_Icc.mp hi).1
    by_cases g : gain h =0
    swap
    · have lower := saved h hi (Nat.pos_of_ne_zero g)
      change layerW c.F h+gain h ≤ c.Δ+min q (τ h) at lower
      have a := min_le_right q (τ h)
      omega
    rw [g,mul_zero,add_zero]
    by_cases base : layerW c.F h≤c.Δ
    · omega
    by_cases own : fitBdry_source_end c h
    · have paid := fitBdry_source_end_cost top w o single low own
      change 2*layerW c.F h≤2*c.Δ+τ h+countGe w.b h at paid
      omega
    have three : 3≤h := by
      by_contra! small
      have eq : h=2 := by omega
      subst h
      exact two.elim base own
    have cap := fitBdry_signed_cap top w v o p single three
    change layerW c.F h≤c.Δ+q at cap
    by_cases gt : c.Δ+τ h<layerW c.F h
    · have mem : h∈P := mem_filter.mpr ⟨hi,own,gt⟩
      simp only [cost,if_pos mem,debit]
      omega
    · omega
  have charges := sum_le_sum point
  simp only [sum_add_distrib,sum_const,←mul_sum,nsmul_eq_mul] at charges
  have one : Icc 1 c.D=insert 1 I := by ext h; simp only [I,mem_Icc,mem_insert]; have := c.hD5; omega
  change (∑ h ∈ Icc 1 c.D, layerW c.F h)+c.need ≤ c.G.edgeSet.ncard
  rw [one,sum_insert (by simp [I])]
  have card : I.card=c.D-1 := by dsimp [I]; rw [Nat.card_Icc]; omega
  have mul : I.card*(2*c.Δ)+2*c.Δ=2*(c.D*c.Δ) := by
    rw [←Nat.succ_mul,show I.card.succ=c.D by have := c.hD5; omega]; ring
  have vol := fitBdry_single_source_volume top w o single
  change 2*layerW c.F 1+excessSum w.b+(∑ h ∈ I, τ h)+(∑ h ∈ I,min q (τ h))≤2*(c.Δ+c.H.edgeSet.ncard)+1 at vol
  have src := fitBdry_source_charge_area w.b c.D
  change (∑ h ∈ I,countGe w.b h) ≤ excessSum w.b at src
  have he : c.D*c.Δ+c.E_const+c.H.edgeSet.ncard ≤ c.G.edgeSet.ncard := c.he_tot
  have bon : c.Bonus+c.need=c.E_const := Nat.sub_add_cancel ((Nat.le_add_right ..).trans c.hneed)
  rw [same] at budget
  change w.w_star ≤ 2*c.Bonus+2*(∑ h ∈ I,gain h)+(w.w_star+1-v.a'.length) at budget
  rw [sumfee] at charges
  linarith only [charges,fees,mul,vol,src,he,bon,budget]

private theorem last_two {c : CaseIICtx} {j k h : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v) (single : c.Ks.length=1)
    (large : 12≤c.D) (hh : h∈Icc (c.D-1) c.D) :
    layerW c.F h+(w.w_star/4-1) ≤ c.Δ+min (w.a.length-c.X.card-1) (tauAB c.H 0 (h-1)) := by
  obtain ⟨lo,up⟩ := mem_Icc.mp hh
  have h8 : 8≤h := by omega
  have cap := fitBdry_signed_cap_high top w v o p single h8
  obtain ⟨_,_,mass,_,_⟩ := fitBdry_single_anchor_facts top w o single
  rcases fitBdry_width_endpoint_or_interior top (by omega : 2≤h) with endpoint|⟨A,B,U,V,_,u,v2,eq,_,_,width,_⟩
  · have zero := fitBdry_single_boundary_zero top w single
    change (∑ x ∈ w.K_star, (c.D-degIn c.G w.K_star x))=0 at zero
    have full (x) (hx : x∈w.K_star) : c.D ≤degIn c.G w.K_star x := by
      have l := sum_eq_zero_iff.mp zero x hx
      omega
    obtain ⟨Q,_,size,cover⟩ := fitBdry_two_neighbor_set c.G w.K_star large full
    have pay := fitBdry_single_pure_tau w single Q cover (show c.D≤h-1+2 by omega)
    rw [tauAB_comm c.H (h-1) 0] at pay
    rw [w.hK_card] at size
    have wge := (c.hK_bounds w.hK).2.2.1
    change 3≤w.w_star at wge
    omega
  · have bound := fitBdry_double_high_interior top w v o p single h8 u v2 eq width
    omega

private theorem oriented {c : CaseIICtx} {j k : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v) (single : c.Ks.length=1)
    (large : 12≤c.D) (two : layerW c.F 2 ≤ c.Δ ∨ fitBdry_source_end c 2) : c.Goal := by
  let J := Icc (c.D-1) c.D
  let g h := if h∈J then w.w_star/4-1 else 0
  apply fitBdry_signed_volume_close top w v o p single two g
  · intro h _ pos
    by_cases inJ : h∈J
    · simpa only [g,if_pos inJ] using last_two top w v o p single large inJ
    · simp [g,inJ] at pos
  · have sub : J⊆Icc 2 c.D := Icc_subset_Icc_left (by omega)
    have total : (∑ h ∈ Icc 2 c.D, g h) =2*(w.w_star/4-1) := by
      change (∑ h ∈ Icc 2 c.D, if h∈J then w.w_star/4-1 else 0)=_
      rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub,sum_const,nsmul_eq_mul]
      congr 1
      dsimp [J]; rw [Nat.card_Icc]; omega
    rw [total]
    obtain ⟨K,eq⟩ := List.length_eq_one_iff.mp single
    have bk : bdryDef c.G c.D K=0 := by
      have ident : w.K_star=K := List.mem_singleton.mp (eq ▸ w.hK)
      rw [←ident]; exact fitBdry_single_boundary_zero top w single
    have e : c.E_const=c.D/2 := by simp [CaseIICtx.E_const,eq,bk]
    have need := c.hneed_bdry
    simp only [eq,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,bk,Nat.max_zero,Nat.add_zero] at need
    change w.w_star ≤ 2*(c.E_const-c.need)+_+_
    omega

/-- For a single component at degree twelve or above, the two highest layers
pay every endpoint deficit left after using the forced forest's vertex count. -/
theorem fitBdry_double_single_twelve {c : CaseIICtx} {j k : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v) (single : c.Ks.length=1)
    (large : 12≤c.D) : c.Goal := by
  by_cases low : layerW c.F 2≤c.Δ
  · exact oriented top w v o p single large (.inl low)
  rcases fitBdry_signed_endpoints top (by decide : 1≤2) (by omega : 0<layerW c.F 2) with left|right|⟨_,_,_,_,eq,_⟩
  · exact oriented top w v o p single large (.inr left)
  · obtain ⟨sw,ww⟩ : ∃ z : TrappedWitness c.swap.swap j, FitBdryOneFitOverflow z := by
      rw [swap_swap_eq]; exact ⟨w,o⟩
    exact c.swap_goal_iff.mp (oriented top.swap v sw p ww single large (.inr right))
  · omega

end Erdos561
