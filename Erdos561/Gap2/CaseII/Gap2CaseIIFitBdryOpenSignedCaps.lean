module
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenSourceVolume
@[expose] public section
open Finset SimpleGraph
open scoped Classical
namespace Erdos561

def fitBdry_source_end (c : CaseIICtx) (h : ℕ) := layerW c.F h+c.d+1 ≤ c.n.length+countGe c.m h

lemma fitBdry_signed_endpoints {c : CaseIICtx} (top : CaseIITopData c) {h : ℕ} (lo : 1≤h)
    (pos : 0 < layerW c.F h) : fitBdry_source_end c h ∨ fitBdry_source_end c.swap h ∨
    ∃ U V, 2≤U ∧ 2≤V ∧ U+V=h+1 ∧ layerW c.F h=countGe c.n U+countGe c.m V-c.d-1 := by
  obtain ⟨t,ht,U,V,u,v,eq,red,blue,width⟩ := layerW_shiftFam_achieved_UV c.hn c.hm c.hS lo pos
  rw [top.hk0,Nat.add_zero] at eq
  change layerW c.F h=_ at width
  by_cases a : U=1
  · left
    have b : V=h := by omega
    rw [a,b,countGe_one_eq_length c.hn] at width
    unfold fitBdry_source_end; omega
  by_cases b : V=1
  · right; left
    have a : U=h := by omega
    rw [a,b,countGe_one_eq_length c.hm] at width
    unfold fitBdry_source_end; rw [swap_layerW_F]
    change layerW c.F h+c.d+1 ≤ c.m.length+countGe c.n h
    omega
  exact .inr (.inr ⟨U,V,by omega,by omega,eq,width⟩)

lemma fitBdry_raw_end_upper {c : CaseIICtx} {j h : ℕ} (top : CaseIITopData c) (w : TrappedWitness c j)
    (raw : fitBdry_source_end c h) : layerW c.F h+1 ≤ w.a.length+countGe w.b h := by
  obtain ⟨i,hi,aa,bb⟩ := fitBdry_k0_witness_shift w top.hk0
  rw [aa,bb,List.length_drop,ns_countGe_drop_antitone c.hm.2.2]
  have bound := c.hS i hi
  unfold fitBdry_source_end at raw
  omega

lemma fitBdry_single_anchor_facts {c : CaseIICtx} {j : ℕ} (top : CaseIITopData c) (w : TrappedWitness c j)
    (o : FitBdryOneFitOverflow w) (single : c.Ks.length=1) :
    w.a'=w.a ∧ w.b'=w.b.drop c.X.card ∧ c.Δ=w.w_star+c.X.card ∧
      w.a.length≤w.w_star ∧ w.w_star+2≤2*w.a.length := by
  obtain ⟨z1,z2⟩ := fitBdry_single_rest_zero w single
  have A : w.a'=w.a := by change w.a.drop w.W₁=w.a; rw [z1,List.drop_zero]
  have B : w.b'=w.b.drop c.X.card := by change w.b.drop (w.W₂+c.X.card)=_; rw [z2,zero_add]
  have mass := w.hsumΔ
  change w.W₁+w.w_star+w.W₂+c.X.card=c.Δ at mass
  simp only [z1,z2,zero_add,add_zero] at mass
  have len : w.a'.length ≤ w.w_star := by have f := o.hfitA; rw [w.hK_card] at f; omega
  have bound := fitBdry_open_multi_compare_witness w w top.hk0
  have v : w.v=j := by have := w.huv; have := o.hu1; omega
  rw [o.hu1,v,countGe_one_eq_length w.ha'] at bound
  have pack := fitBdry_open_budget_reserve w len w.hh_bounds.1 o.hnotZO bound
  rw [fitBdry_single_boundary_zero top w single,Nat.zero_sub,Nat.add_zero] at pack
  have mult := (Nat.mul_le_mul_right (countGe w.b' j) w.hh_bounds.1).trans (fitBdry_open_filtered_mul ..)
  have gt : c.Δ < layerW c.F j := lt_of_not_ge (fun le => o.hnotZO ⟨0,j-1,by omega,Or.inl rfl,le.trans (Nat.le_add_right ..)⟩)
  refine ⟨A,B,mass.symm,A ▸ len,?_⟩
  rw [A] at bound
  change layerW c.F j+w.w_star ≤ c.Δ+(w.a.length+countGe w.b' j-1) at bound
  omega

lemma fitBdry_hits_not_zo {c : CaseIICtx} {h : ℕ} (gt : c.Δ+tauAB c.H 0 (h-1)<layerW c.F h) : ¬IsZOCovered c h := by
  rintro ⟨a,b,eq,hp,le⟩
  rcases hp with zero|zero|⟨⟨u,au⟩,⟨v,bv⟩⟩
  · subst a; simp only [zero_add] at eq; subst b; omega
  · subst b; simp only [add_zero] at eq; subst a; rw [tauAB_comm] at le; omega
  · have up := tauAB_even_even_le_tauK c.H u v
    change tauAB c.H (2*u) (2*v) ≤ tauAB c.H (2*u+2*v) 0 at up
    rw [tauAB_comm c.H (2*u+2*v) 0,show 2*u+2*v=h-1 by omega,←show a=2*u by omega,←show b=2*v by omega] at up
    omega

lemma fitBdry_source_end_pay {c : CaseIICtx} {j h : ℕ} (top : CaseIITopData c) (w : TrappedWitness c j)
    (o : FitBdryOneFitOverflow w) (single : c.Ks.length=1) (raw : fitBdry_source_end c h)
    (gt : c.Δ < layerW c.F h) :
    layerW c.F h ≤ c.Δ + (countGe w.b' h-(w.w_star+1-w.a'.length)) ∧
    layerW c.F h+(w.w_star+1-w.a'.length) ≤ c.Δ+countGe w.b' h := by
  have ⟨A,B,mass,len,_⟩ := fitBdry_single_anchor_facts top w o single
  have endpt := fitBdry_raw_end_upper top w raw
  rw [B,ns_countGe_drop_antitone w.hb.2.2,A]
  omega

lemma fitBdry_source_end_cost {c : CaseIICtx} {j h : ℕ} (top : CaseIITopData c) (w : TrappedWitness c j)
    (o : FitBdryOneFitOverflow w) (single : c.Ks.length=1) (low : 2≤h) (raw : fitBdry_source_end c h) :
    2*layerW c.F h ≤ 2*c.Δ+tauAB c.H 0 (h-1)+countGe w.b h := by
  by_cases gt : c.Δ<layerW c.F h
  · have pays := (fitBdry_source_end_pay top w o single raw gt).2
    have cap := fitBdry_U_bound w o.hfitA low
    have ⟨_,B,_,_,_⟩ := fitBdry_single_anchor_facts top w o single
    have below : countGe w.b' h≤countGe w.b h := by rw [B,ns_countGe_drop_antitone w.hb.2.2]; omega
    change countGe w.b' h ≤ 2*(w.w_star+1-w.a'.length)-excessSum w.a' +tauAB c.H 0 (h-1) at cap
    omega
  · omega

lemma fitBdry_endpoint_three {c : CaseIICtx} {j h : ℕ} (top : CaseIITopData c) (w : TrappedWitness c j)
    (o : FitBdryOneFitOverflow w) (single : c.Ks.length=1) (raw : fitBdry_source_end c h) (hh : 3≤h) :
    2*layerW c.F h+4 ≤ 3*w.w_star := by
  have ⟨_,_,_,len,_⟩ := fitBdry_single_anchor_facts top w o single
  have raw := fitBdry_raw_end_upper top w raw
  have count := fitBdry_source_parity_count top w.hmem 3
  change 2+2*countGe w.b 3 ≤ w.a.length at count
  have smaller := countGe_antitone_nat w.b hh
  omega

lemma fitBdry_endpoint_five {c : CaseIICtx} {j h : ℕ} (top : CaseIITopData c) (w : TrappedWitness c j)
    (o : FitBdryOneFitOverflow w) (single : c.Ks.length=1) (raw : fitBdry_source_end c h) (hh : 5≤h) :
    4*layerW c.F h+4 ≤ 5*w.w_star := by
  have ⟨_,_,_,len,_⟩ := fitBdry_single_anchor_facts top w o single
  have raw := fitBdry_raw_end_upper top w raw
  have count := fitBdry_source_parity_count top w.hmem 5
  change 2+4*countGe w.b 5 ≤ w.a.length at count
  have smaller := countGe_antitone_nat w.b hh
  omega

/-- A pure candidate after layer two fits the red peeling allowance. The
opposite fit also bounds the degree-two counts of an interior candidate. -/
theorem fitBdry_signed_cap {c : CaseIICtx} {j k h : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v) (single : c.Ks.length=1) (hh : 3≤h) :
    layerW c.F h ≤ c.Δ+(w.a.length-c.X.card-1) := by
  obtain ⟨_,_,mass,_,half⟩ := fitBdry_single_anchor_facts top w o single
  have same : v.w_star=w.w_star := congrArg (fun n : ℕ => n/2) (le_antisymm (o.hK_max _ v.hK) (p.hK_max _ w.hK))
  by_cases zero : layerW c.F h=0
  · omega
  rcases fitBdry_signed_endpoints top (by omega : 1≤h) (Nat.pos_of_ne_zero zero) with left|right|⟨u,b,lu,lb,_,raw⟩
  · have a := fitBdry_endpoint_three top w o single left hh
    omega
  · have a := fitBdry_endpoint_three top.swap v p single right hh
    rw [swap_layerW_F,same] at a; omega
  · have orig := fitBdry_match_opposite_original top w v o p single
    have un := countGe_antitone_nat c.n lu
    have bm := countGe_antitone_nat c.m lb
    omega

/-- Above height seven, even the capped hitting-number budget leaves a quarter
of the distinguished component's half-size in reserve. -/
theorem fitBdry_signed_cap_high {c : CaseIICtx} {j k h : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v) (single : c.Ks.length=1) (hh : 8≤h) :
    4*layerW c.F h+w.w_star ≤ 4*(c.Δ+(w.a.length-c.X.card-1)) := by
  obtain ⟨_,_,mass,_,half⟩ := fitBdry_single_anchor_facts top w o single
  have same : v.w_star=w.w_star := congrArg (fun n : ℕ => n/2) (le_antisymm (o.hK_max _ v.hK) (p.hK_max _ w.hK))
  by_cases zero : layerW c.F h=0
  · omega
  rcases fitBdry_signed_endpoints top (by omega : 1≤h) (Nat.pos_of_ne_zero zero) with left|right|⟨u,b,lu,lb,uv,raw⟩
  · have a := fitBdry_endpoint_five top w o single left (by omega)
    omega
  · have a := fitBdry_endpoint_five top.swap v p single right (by omega)
    rw [swap_layerW_F,same] at a; omega
  · have a := fitBdry_double_high_interior top w v o p single hh lu lb uv raw
    omega

theorem fitBdry_source_charge_area (B : List ℕ) (D : ℕ) : (∑ h ∈ Icc 2 D, countGe B h) ≤ excessSum B := by
  let M := max D B.sum
  have bound : ∀ d ∈ B, d ≤ M := by
    intro d hd
    exact (List.le_sum_of_mem hd).trans (le_max_right ..)
  have all := excessAbove_eq_sum_countGe B 1 M bound
  have sub : Icc 2 D ⊆ Icc 2 M := Icc_subset_Icc_right (le_max_left ..)
  have le := sum_le_sum_of_subset_of_nonneg (f:=countGe B) sub (fun _ _ _ => Nat.zero_le _)
  rw [← all] at le
  apply le.trans (le_of_eq ?_)
  unfold excessAbove excessSum
  rw [← List.sum_ofFn]
  congr 1
  apply List.ext_getElem <;> simp

end Erdos561
