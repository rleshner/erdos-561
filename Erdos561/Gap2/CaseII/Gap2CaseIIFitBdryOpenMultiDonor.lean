module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenMultiFour

public section

open Finset

namespace Erdos561

private lemma mixed_three_data {c : CaseIICtx} {j : ℕ} (w : TrappedWitness c j)
    (top : CaseIITopData c) (o : FitBdryOneFitOverflow w)
    (hno : ∀ h ∈ c.T, ¬ IsZOCovered c h → ∀ r : TrappedWitness c h, r.v ≠ 1)
    (ht : 3 ∈ c.T) (hn : ¬ IsZOCovered c 3)
    (hm : ¬ layerW c.F 3+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' 3-1)) :
    ∃ r : TrappedWitness c 3, r.K_star=w.K_star ∧ r.u=2 ∧ r.v=2 := by
  let r₀ := c.witness_of_mem_T ht
  obtain ⟨r,hK,_,_,_,_,_⟩ := trappedWitness_transfer_to_larger_K r₀ w.hK (o.hK_max _ r₀.hK)
  have hu : r.u ≠ 1 := by
    intro he
    have hv : r.v=3 := by linarith only [r.huv,he]
    have width := fitBdry_open_multi_compare_witness w r top.hk0
    rw [he,hv,countGe_one_eq_length w.ha'] at width
    exact hm width
  have hv := hno 3 ht hn r
  have h₁ := r.hu1
  have h₂ := r.hv1
  have h₃ := r.huv
  exact ⟨r,hK,by omega,by omega⟩

/-- At a mixed, non-covered third layer, a sufficiently large width forces a `(2,2)`
pack obstruction at a realizing shift. This works even when the original short red
sequence has no star of size two. -/
theorem fitBdry_open_multi_three_donor {c : CaseIICtx} {j : ℕ} (w : TrappedWitness c j)
    (top : CaseIITopData c) (o : FitBdryOneFitOverflow w)
    (hno : ∀ h ∈ c.T, ¬ IsZOCovered c h → ∀ r : TrappedWitness c h, r.v ≠ 1)
    (hn : ¬ IsZOCovered c 3)
    (hm : ¬ layerW c.F 3+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' 3-1))
    (hwide : c.Δ+2*((w.K_star.card+w.b_star/2)/3) ≤ layerW c.F 3+w.w_star) :
    layerW c.F 3+(w.w_star-gap2Q w.w_star w.b_star 2) ≤ c.Δ+tauAB c.H 1 1 := by
  have hd : c.Δ ≤ layerW c.F 3 := Nat.le_of_lt (Nat.lt_of_not_ge (fun he =>
    hn ⟨0,2,rfl,Or.inl rfl,he.trans (Nat.le_add_right ..)⟩))
  by_cases ht : 3 ∈ c.T
  · obtain ⟨r,hK,hu,hv⟩ := mixed_three_data w top o hno ht hn hm
    have hw : r.w_star=w.w_star := congrArg (fun K : Finset (Fin c.N) => K.card/2) hK
    have hb : r.b_star=w.b_star := congrArg (bdryDef c.G c.D) hK
    let p := (w.K_star.card+w.b_star/2)/3
    have hp : p ≤ gap2Q w.w_star w.b_star 2 := by
      change (w.K_star.card+w.b_star/2)/3 ≤ (2*w.w_star+1+w.b_star)/3
      rw [w.hK_card]
      exact Nat.div_le_div_right (Nat.add_le_add_left (Nat.div_le_self ..) _)
    have eqp : (2*r.w_star+1+noTrigBCap r.b_star r.u r.v)/(r.u+1)=p := by
      simp only [hu,hv,hw,hb,noTrigBCap,if_true,Nat.reduceAdd,p,w.hK_card]
    have eqp' : (2*r.w_star+1+noTrigBCap r.b_star r.u r.v)/(r.v+1)=p := by simpa only [hu,hv] using eqp
    have wh := r.hWh
    change layerW c.F 3 = (r.W₁+r.W₂+c.X.card)+(r.x_u+r.y_v-1) at wh
    have ds : r.W₁+r.w_star+r.W₂+c.X.card=c.Δ := r.hsumΔ
    have hxpos : 1 ≤ r.x_u := le_trans (by omega : 1 ≤ c.X.card+2) r.hxu_lo
    have xy : 1 ≤ r.x_u+r.y_v := le_trans hxpos (Nat.le_add_right ..)
    change c.Δ+2*p ≤ layerW c.F 3+w.w_star at hwide
    have hit : p < r.x_u ∨ p < r.y_v := by
      by_contra! hle
      linarith only [hwide,wh,ds,hw,Nat.sub_add_cancel xy,hle.1,hle.2]
    have hτ : (layerW c.F 3-c.Δ)+(w.w_star-p) ≤ tauAB c.H 1 1 := by
      rcases hit with a | b
      · have t := (witness_multi_triggered_red r (hu ▸ le_rfl) (hv ▸ le_rfl) (eqp ▸ a)).1
        rw [eqp] at t
        simpa only [hu,hv,Nat.reduceSub,hw] using t
      · have t := (witness_multi_triggered_blue r (hu ▸ le_rfl) (hv ▸ le_rfl) (eqp' ▸ b)).1
        rw [eqp'] at t
        simpa only [hu,hv,Nat.reduceSub,hw] using t
    linarith only [hτ,Nat.sub_add_cancel hd,Nat.sub_le_sub_left hp w.w_star]
  · obtain ⟨u,v,hu,hv,hfull,_,left | right⟩ := untrapped_bad_pack_obstruction c
      (mem_Icc.mpr ⟨by decide,le_trans (by decide) c.hD5⟩) ht hn w.hK
    all_goals
      have eu : u=2 := by omega
      have ev : v=2 := by omega
      subst u v
    · change (layerW c.F 3-c.Δ)+(w.w_star-gap2Q w.w_star w.b_star 2) ≤ tauAB c.H 1 1 at left
      linarith only [left,Nat.sub_add_cancel hd]
    · change (layerW c.F 3-c.Δ)+(w.w_star-gap2Q w.w_star w.b_star 2) ≤ tauAB c.H 1 1 at right
      linarith only [right,Nat.sub_add_cancel hd]

end Erdos561
