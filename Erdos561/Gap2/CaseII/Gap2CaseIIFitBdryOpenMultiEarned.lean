module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenMultiDonor

public section

open Finset

namespace Erdos561

private lemma paying {cap t E w a b : ℕ} (h : cap+t+E ≤ w) : E ≤ w+a+b-cap-t := by omega

private lemma bounded_interior {c : CaseIICtx} {h : ℕ} (top : CaseIITopData c)
    (r : TrappedWitness c h) (nt : IsNoTrigBounded r) (hb : r.b_star≤1) :
    layerW c.F h+(layerW c.F h-c.Δ) ≤ c.Δ+tauAB c.H (r.u-1) (r.v-1) := by
  obtain ⟨G_R,G_B,_,_,red,blue,_,_⟩ := witness_multi_smart_full top r nt.1 nt.2.1
  have e := r.hWh_sub_Δ.1
  have yp : r.y_v ≤ r.w_star := le_trans r.hyv_hi (Nat.sub_le ..)
  have hp := r.hWh_sub_Δ.2
  have ew : 1 ≤ layerW c.F h-c.Δ := hp.trans (Nat.sub_le_sub_left (Nat.le_add_right ..) _)
  have xy : r.w_star+2 ≤ r.x_u+r.y_v := by omega
  have trig := noTrig_trigger_bstar_le_1 (c.hK_bounds r.hK).2.2.1 hb nt.1 nt.2.1 r.hxu_hi yp xy nt.2.2.1 nt.2.2.2
  rcases trig with ⟨t,ht,htK,htrig,hplus⟩ | ⟨t,ht,htK,htrig,hplus⟩
  · apply le_trans _ (red t htK (ht.trans_le (Nat.le_add_right ..)) (htrig.trans_le (Nat.le_add_right ..)))
    exact Nat.add_le_add_left (e ▸ paying hplus) _
  · apply le_trans _ (blue t htK (ht.trans_le (Nat.le_add_right ..)) (htrig.trans_le (Nat.le_add_right ..)))
    exact Nat.add_le_add_left (e ▸ paying hplus) _

private lemma smart_cap {w b u v d : ℕ} (hd : 2 ≤ d) :
    (2*w+1+noTrigBCap b u v)/(d+1) ≤ gap2Q w b 2 := by
  have hb : noTrigBCap b u v ≤ b := by unfold noTrigBCap; split_ifs <;> omega
  exact le_trans (Nat.div_le_div_right (Nat.add_le_add_left hb _)) (gap2Q_anti w b hd)

/-- A mixed third or higher layer in a component of boundary at most one earns
its excess, capped by the two-star packing surplus. From height five on this
holds for arbitrary component boundary. -/
theorem fitBdry_open_multi_earned {c : CaseIICtx} {j h : ℕ} (w : TrappedWitness c j)
    (top : CaseIITopData c) (o : FitBdryOneFitOverflow w)
    (hno : ∀ i ∈ c.T, ¬ IsZOCovered c i → ∀ r : TrappedWitness c i, r.v ≠ 1)
    (hh : h ∈ Icc 2 c.D) (hn : ¬ IsZOCovered c h)
    (hm : ¬ layerW c.F h+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' h-1)) (hb : w.b_star ≤ 1 ∨ 5 ≤ h) :
    ∃ a b, a+b=h-1 ∧ 1≤a ∧ 1≤b ∧ layerW c.F h+min (layerW c.F h-c.Δ) (w.w_star-gap2Q w.w_star w.b_star 2) ≤ c.Δ+tauAB c.H a b := by
  have hd : c.Δ ≤ layerW c.F h := Nat.le_of_lt (Nat.lt_of_not_ge (fun he =>
    hn ⟨0,h-1,Nat.zero_add _,Or.inl rfl,he.trans (Nat.le_add_right ..)⟩))
  by_cases ht : h ∈ c.T
  · let r₀ := c.witness_of_mem_T ht
    obtain ⟨r,hK,_,_,_,_,_⟩ := trappedWitness_transfer_to_larger_K r₀ w.hK (o.hK_max _ r₀.hK)
    have hw : r.w_star=w.w_star := congrArg (fun K : Finset (Fin c.N) => K.card/2) hK
    have heq : r.b_star=w.b_star := congrArg (bdryDef c.G c.D) hK
    have hu : 2 ≤ r.u := by
      by_contra! hg
      have eq : r.u=1 := le_antisymm (Nat.le_of_lt_succ hg) r.hu1
      have ev : r.v=h := by linarith only [r.huv,eq]
      have t := fitBdry_open_multi_compare_witness w r top.hk0
      rw [eq,ev,countGe_one_eq_length w.ha'] at t
      exact hm t
    have hv : 2 ≤ r.v := by have := hno h ht hn r; have := r.hv1; omega
    refine ⟨r.u-1,r.v-1,by have := r.huv; omega,by omega,by omega,?_⟩
    rw [←hw,←heq]
    let p := r.w_star-gap2Q r.w_star r.b_star 2
    have cap {d : ℕ} (dd : 2 ≤ d) := smart_cap (w := r.w_star) (b := r.b_star) (u := r.u) (v := r.v) dd
    have mini := min_le_right (layerW c.F h-c.Δ) p
    by_cases x : gap2Q r.w_star r.b_star r.u < r.x_u
    · have hx : (2*r.w_star+1+noTrigBCap r.b_star r.u r.v)/(r.u+1) ≤ gap2Q r.w_star r.b_star r.u := by
        apply Nat.div_le_div_right; apply Nat.add_le_add_left; unfold noTrigBCap; split_ifs <;> omega
      have earn := (witness_multi_triggered_red r hu hv (hx.trans_lt x)).1
      change min _ (r.w_star-gap2Q r.w_star r.b_star 2) ≤ _ at mini
      linarith only [earn,Nat.sub_add_cancel hd,mini,Nat.sub_le_sub_left (cap hu) r.w_star]
    by_cases y : gap2Q r.w_star r.b_star r.v < r.y_v
    · have hy : (2*r.w_star+1+noTrigBCap r.b_star r.u r.v)/(r.v+1) ≤ gap2Q r.w_star r.b_star r.v := by
        apply Nat.div_le_div_right; apply Nat.add_le_add_left; unfold noTrigBCap; split_ifs <;> omega
      have earn := (witness_multi_triggered_blue r hu hv (hy.trans_lt y)).1
      change min _ (r.w_star-gap2Q r.w_star r.b_star 2) ≤ _ at mini
      linarith only [earn,Nat.sub_add_cancel hd,mini,Nat.sub_le_sub_left (cap hv) r.w_star]
    have nt : IsNoTrigBounded r := ⟨hu,hv,Nat.le_of_not_gt x,Nat.le_of_not_gt y⟩
    apply le_trans (Nat.add_le_add_left (min_le_left ..) _)
    rcases hb with small | high
    · exact bounded_interior top r nt (heq ▸ small)
    · exact noTrig_ge5_surp_ge_E top high r nt
  · obtain ⟨u,v,hu,hv,uv,_,left | right⟩ := untrapped_bad_pack_obstruction c hh ht hn w.hK
    all_goals
      refine ⟨u-1,v-1,by omega,by omega,by omega,?_⟩
      have cap {d : ℕ} (dd : 2 ≤ d) := Nat.sub_le_sub_left (gap2Q_anti w.w_star w.b_star dd) w.w_star
      have mini := min_le_right (layerW c.F h-c.Δ) (w.w_star-gap2Q w.w_star w.b_star 2)
    · change (layerW c.F h-c.Δ)+(w.w_star-gap2Q w.w_star w.b_star u) ≤ tauAB c.H (u-1) (v-1) at left
      linarith only [left,cap hu,mini,Nat.sub_add_cancel hd]
    · change (layerW c.F h-c.Δ)+(w.w_star-gap2Q w.w_star w.b_star v) ≤ tauAB c.H (u-1) (v-1) at right
      linarith only [right,cap hv,mini,Nat.sub_add_cancel hd]

/-- When the first non-covered high layer is pure at four, its width fits
inside the realized mixed-layer credit at three. The remaining high layers may
be arbitrary when their total pure charge is covered by the available slack. -/
theorem fitBdry_open_multi_earned_four_close {c : CaseIICtx} {j : ℕ} (w : TrappedWitness c j)
    (top : CaseIITopData c) (o : FitBdryOneFitOverflow w)
    (hno : ∀ i ∈ c.T, ¬ IsZOCovered c i → ∀ r : TrappedWitness c i, r.v ≠ 1)
    (hb : w.b_star ≤ 1) (hn3 : ¬ IsZOCovered c 3)
    (hm3 : ¬ layerW c.F 3+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' 3-1))
    (hn4 : ¬ IsZOCovered c 4) (hp4 : layerW c.F 4+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' 4-1))
    {S₂ : ℕ} (h2 : layerW c.F 2+S₂ ≤ c.Δ+tauAB c.H 0 1)
    (paid : (∑ h ∈ Icc 5 c.D, fitBdryMultiTailCost w h)+1 ≤ c.Bonus+S₂+∑ h ∈ Icc 5 c.D, (c.Δ-layerW c.F h)) : c.Goal := by
  obtain ⟨a,b,hab,ha,hb',h3⟩ := fitBdry_open_multi_earned w top o hno
    (mem_Icc.mpr ⟨by decide,le_trans (by decide) c.hD5⟩) hn3 hm3 (Or.inl hb)
  have ea : a=1 := by omega
  have eb : b=1 := by omega
  subst a b
  have hs : w.a'.length ≤ w.w_star := by linarith only [o.hfitA,w.hK_card]
  have ⟨bound,hy⟩ := fitBdry_open_multi_anchor_bound w hs hn4 hp4
  have hpack := (fitBdry_open_filtered_mul w.b' 4).trans (fitBdry_open_budget_pack_three top w hs (by decide) hn4 hp4)
  have hq := gap2Q_mul_le w.w_star w.b_star 2
  have qw : gap2Q w.w_star w.b_star 2 ≤ w.w_star := by linarith only [hq,hb,hy,hpack]
  have hcap : layerW c.F 4 ≤ c.Δ+(w.w_star-gap2Q w.w_star w.b_star 2) := by
    linarith only [bound,hpack,hq,hb,Nat.sub_add_cancel qw,hy,Nat.zero_le (w.w_star+1-w.a'.length)]
  have h43 : layerW c.F 4 ≤ layerW c.F 3 := layerW_shiftFam_antitone c.hn c.hm c.hS (by decide : 1 ≤ 3) (by decide : 3 ≤ 4)
  have hd : c.Δ ≤ layerW c.F 3 := Nat.le_of_lt (Nat.lt_of_not_ge (fun q =>
    hn3 ⟨0,2,rfl,Or.inl rfl,q.trans (Nat.le_add_right ..)⟩))
  have hcover : layerW c.F 4 ≤ c.Δ+min (layerW c.F 3-c.Δ) (w.w_star-gap2Q w.w_star w.b_star 2) := by
    rw [← Nat.add_min_add_left]
    exact le_min (by linarith only [h43,Nat.sub_add_cancel hd]) hcap
  apply fitBdry_open_multi_four_paid w top o hno h2 h3
  linarith only [paid,hcover]

/-- In particular this closes the one-component case with a mixed third layer,
a pure non-covered fourth layer, and no additional pure non-covered layers.
The short count at two is unrestricted in both colors. -/
theorem fitBdry_open_multi_unique_four_close {c : CaseIICtx} {j : ℕ} (w : TrappedWitness c j)
    (top : CaseIITopData c) (o : FitBdryOneFitOverflow w)
    (hno : ∀ i ∈ c.T, ¬ IsZOCovered c i → ∀ r : TrappedWitness c i, r.v ≠ 1)
    (hb : w.b_star ≤ 1) (hit : gap2Q w.w_star w.b_star 2 < countGe w.b' 2)
    (hn3 : ¬ IsZOCovered c 3) (hm3 : ¬ layerW c.F 3+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' 3-1))
    (hn4 : ¬ IsZOCovered c 4) (hp4 : layerW c.F 4+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' 4-1))
    (later : ∀ h ∈ Icc 5 c.D, h ∈ c.T → ¬ IsZOCovered c h →
      ¬ layerW c.F h+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' h-1)) : c.Goal := by
  have hzero : (∑ h ∈ Icc 5 c.D, fitBdryMultiTailCost w h)=0 := sum_eq_zero (fun h hh => by
    unfold fitBdryMultiTailCost
    exact if_neg (fun hyp => later h hh hyp.1 hyp.2.1 hyp.2.2))
  apply fitBdry_open_multi_earned_four_close w top o hno hb hn3 hm3 hn4 hp4 (S₂ := 0)
    (fitBdry_open_multi_two_bound (fitBdry_y2_gt_q2_ZO2 top w hno hit))
  linarith only [hzero,c.hBonus_pos,Nat.zero_le (∑ h ∈ Icc 5 c.D, (c.Δ-layerW c.F h))]

end Erdos561
