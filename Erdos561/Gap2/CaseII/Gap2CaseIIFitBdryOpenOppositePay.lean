module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenMultiFour

public section

open Finset
open scoped Classical

namespace Erdos561

/-- At the first charged height, the blue degree sum pays twice the cost of
every charge, with at least four units reserved below that height. -/
theorem fitBdry_open_half_tail {c : CaseIICtx} (top : CaseIITopData c) {j : ℕ}
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (I : Finset ℕ)
    (low : ∀ h ∈ I, 3 ≤ h) :
    2*(∑ h ∈ I, fitBdryMultiTailCost w h)+3 ≤ w.w_star := by
  classical
  let P := I.filter (fun h => h ∈ c.T ∧ ¬IsZOCovered c h ∧
    layerW c.F h+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' h-1))
  have sub : P ⊆ I := filter_subset ..
  have eq : (∑ h ∈ P, fitBdryMultiTailCost w h) = ∑ h ∈ I, fitBdryMultiTailCost w h := by
    apply sum_subset sub
    intro h hi hn
    exact if_neg (fun hp => hn (mem_filter.mpr ⟨hi,hp⟩))
  rw [← eq]
  by_cases ne : P.Nonempty
  · let r := P.min' ne
    have hr : r ∈ P := P.min'_mem ne
    obtain ⟨hi,_,hn,hsingle⟩ := mem_filter.mp hr
    have h3 := low r hi
    have hs : w.a'.length ≤ w.w_star := by linarith only [w.hK_card,o.hfitA,Nat.zero_le (excessSum w.a')]
    have pack := fitBdry_open_budget_pack_three top w hs h3 hn hsingle
    have yy := (fitBdry_open_multi_anchor_bound w hs hn hsingle).2
    have two : 2 ≤ r-1 := by omega
    have reserve := Nat.mul_le_mul two yy
    have deg := fitBdry_open_tail_degrees (le_trans (by decide : 1 ≤ 3) h3) P
      (fun h hh => P.min'_le h hh) w.b'
    have costs := sum_le_sum (fun h (_ : h ∈ P) => fitBdry_open_multi_twice_cost (h := h) w hs)
    rw [← Finset.mul_sum] at costs
    linarith only [costs,deg,pack,reserve]
  · rw [not_nonempty_iff_eq_empty.mp ne,sum_empty,Nat.mul_zero,Nat.zero_add]
    exact (c.hK_bounds w.hK).2.2.1

private lemma pure_bound {c : CaseIICtx} {j h : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (z : TrappedWitness c h)
    (hz : ¬IsZOCovered c h) (hu : z.u=1) :
    layerW c.F h ≤ c.Δ+tauAB c.H 0 (h-1)+fitBdryMultiTailCost w h := by
  have hv : z.v=h := by linarith only [z.huv,hu]
  have dom := fitBdry_open_multi_compare_witness w z top.hk0
  rw [hu,hv,countGe_one_eq_length w.ha'] at dom
  have hs : w.a'.length ≤ w.w_star := by linarith only [w.hK_card,o.hfitA,Nat.zero_le (excessSum w.a')]
  let a := w.w_star+1-w.a'.length
  have E : excessSum w.a' ≤ a := Nat.le_of_lt (fitBdry_Ea_lt_c w o.hu1 o.hfitA o.hnotZO)
  have E2 : excessSum w.a' ≤ 2*a := E.trans (by linarith only [Nat.zero_le a])
  have bound := fitBdry_U_bound w o.hfitA z.hh_bounds.1
  have pos : c.Δ ≤ layerW c.F h :=
    Nat.le_of_lt (Nat.lt_of_not_ge (fun le => hz ⟨0,h-1,Nat.zero_add _,Or.inl rfl,le.trans (Nat.le_add_right ..)⟩))
  have hw := (fitBdry_open_multi_anchor_bound w hs hz dom).1
  rw [fitBdryMultiTailCost,if_pos ⟨z.hhT,hz,dom⟩,← Nat.add_min_add_left]
  apply le_min
  · change layerW c.F h ≤ c.Δ+tauAB c.H 0 (h-1)+(a-excessSum w.a')
    change countGe w.b' h ≤ 2*a-excessSum w.a'+_ at bound
    change layerW c.F h+a ≤ _ at hw
    linarith only [hw,bound,Nat.sub_add_cancel E,Nat.sub_add_cancel E2]
  · linarith only [Nat.sub_add_cancel pos,Nat.zero_le (tauAB c.H 0 (h-1))]

private lemma opposite_at {c : CaseIICtx} (top : CaseIITopData c) {j k h : ℕ}
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v) (hh : h ∈ Icc 2 c.D) :
    ∃ α β, α+β=h-1 ∧ layerW c.F h ≤ c.Δ+tauAB c.H α β+
      max (fitBdryMultiTailCost w h) (fitBdryMultiTailCost v h) := by
  have covered (ht : HasTauBound c h) : ∃ α β, α+β=h-1 ∧ layerW c.F h ≤
      c.Δ+tauAB c.H α β+max (fitBdryMultiTailCost w h) (fitBdryMultiTailCost v h) := by
    obtain ⟨α,β,hab,hle⟩ := ht
    exact Exists.intro α (Exists.intro β (And.intro hab
      (hle.trans (Nat.le_add_right _ (max (fitBdryMultiTailCost w h) (fitBdryMultiTailCost v h))))))
  by_cases hz : IsZOCovered c h
  · exact covered hz.toHasTauBound
  by_cases ht : h ∈ c.T
  swap
  · exact covered (untrapped_hasTauBound c hh ht)
  let z := c.witness_of_mem_T ht
  by_cases hu : z.u=1
  · exact ⟨0,h-1,Nat.zero_add _,(pure_bound top w o z hz hu).trans (Nat.add_le_add_left (le_max_left ..) _)⟩
  by_cases hv : z.v=1
  · obtain ⟨s,hs,_,hn⟩ := trappedWitness_swap_blue z hv hz
    have H := pure_bound top.swap v p s hn hs
    have F : c.swap.F=c.F.image Prod.swap := shiftFam_swap c.hS
    rw [F,layerW_image_swap] at H
    change layerW c.F h ≤ c.Δ+tauAB c.H 0 (h-1)+fitBdryMultiTailCost v h at H
    exact ⟨0,h-1,Nat.zero_add _,H.trans (Nat.add_le_add_left (le_max_right ..) _)⟩
  have hu2 : 2 ≤ z.u := lt_of_le_of_ne z.hu1 (Ne.symm hu)
  have hv2 : 2 ≤ z.v := lt_of_le_of_ne z.hv1 (Ne.symm hv)
  exact covered ⟨z.u-1,z.v-1,by have := z.huv; omega,noTrig_layerW_le_add_tauAB c ht z hu2 hv2⟩

/-- Either color can supply the pure-slice charge. At an interior dominating
slice the degree split at its own shift pays the entire layer. -/
theorem fitBdry_open_opposite_close {c : CaseIICtx} (top : CaseIITopData c) {j k : ℕ}
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v)
    (pay : let m := c.T.min' c.hT_ne
      layerW c.F m+(∑ h ∈ Icc (m+1) c.D, max (fitBdryMultiTailCost w h) (fitBdryMultiTailCost v h)) ≤
        c.Δ+c.Bonus+(∑ h ∈ Icc (m+1) c.D, (c.Δ-layerW c.F h))) : c.Goal := by
  classical
  let m := c.T.min' c.hT_ne
  have hm : m ∈ c.T := c.T.min'_mem c.hT_ne
  obtain ⟨hm2,hmD⟩ := mem_Icc.mp (mem_trappedLayers_iff.mp hm).1
  have hm1 : m-1+1=m := Nat.sub_add_cancel (le_trans (by decide) hm2)
  have eq : m-1+2=m+1 := by omega
  let I := Icc (m-1+2) c.D
  have hi (h : ℕ) (hh : h ∈ I) : h ∈ Icc 2 c.D :=
    mem_Icc.mpr ⟨le_trans (by omega : 2 ≤ m-1+2) (mem_Icc.mp hh).1,(mem_Icc.mp hh).2⟩
  have spec (h : ℕ) (hh : h ∈ I) := opposite_at top w v o p (hi h hh)
  let α := fun h => if mem : h ∈ I then (spec h mem).choose else 0
  let β := fun h => if mem : h ∈ I then (spec h mem).choose_spec.choose else 0
  have useSpec (h : ℕ) (hh : h ∈ I) : α h+β h=h-1 ∧ layerW c.F h ≤
      c.Δ+tauAB c.H (α h) (β h)+max (fitBdryMultiTailCost w h) (fitBdryMultiTailCost v h) := by
    simpa only [α,β,dif_pos hh] using (spec h hh).choose_spec.choose_spec
  apply trig_close_C4_dpAB c (M := m-1) (by omega) (hm1 ▸ hmD) α β (fun h hh => (useSpec h hh).1)
  · intro h hh
    obtain ⟨h1,hlt⟩ := mem_Icc.mp hh
    exact untrapped_below_min_T c h1 (show h<m by omega)
  · have shifted (h : ℕ) (hh : h ∈ I) :
        layerW c.F h+(c.Δ-layerW c.F h) ≤
          c.Δ+tauAB c.H (α h) (β h)+max (fitBdryMultiTailCost w h) (fitBdryMultiTailCost v h) := by
      by_cases small : layerW c.F h ≤ c.Δ
      · rw [Nat.add_sub_of_le small]
        exact (Nat.le_add_right ..).trans (Nat.le_add_right ..)
      · rw [Nat.sub_eq_zero_of_le (le_of_not_ge small),Nat.add_zero]
        exact (useSpec h hh).2
    have H := sum_le_sum (s := I) shifted
    dsimp only [I] at H
    simp only [sum_add_distrib,sum_const,smul_eq_mul,Nat.card_Icc] at H
    have hc : c.D+1-(m-1+2)+1=c.D-(m-1) := by omega
    have mult := congrArg (fun x => x*c.Δ) hc
    simp only [Nat.add_mul,Nat.one_mul] at mult
    have hb : c.need+c.Bonus=c.E_const := Nat.add_sub_of_le (le_trans (Nat.le_add_right ..) c.hneed)
    change layerW c.F m + _ ≤ c.Δ+c.Bonus+(∑ h ∈ Icc (m+1) c.D, (c.Δ-layerW c.F h)) at pay
    rw [← eq] at pay
    rw [hm1]
    linarith only [pay,H,mult,hb]

/-- A global bonus bound for opposite overflows, valid for all source shift sets. -/
theorem fitBdry_open_opposite_bonus {c : CaseIICtx} (top : CaseIITopData c) {j k : ℕ}
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v)
    (hb : let m := c.T.min' c.hT_ne
      2*w.w_star ≤ c.Bonus+4+(∑ h ∈ Icc (m+1) c.D, (c.Δ-layerW c.F h))) : c.Goal := by
  apply fitBdry_open_opposite_close top w v o p
  let m := c.T.min' c.hT_ne
  have hm : m ∈ c.T := c.T.min'_mem c.hT_ne
  have hm2 := (mem_Icc.mp (mem_trappedLayers_iff.mp hm).1).1
  let I := Icc (m+1) c.D
  have low (h : ℕ) (hh : h ∈ I) : 3 ≤ h := le_trans (by omega : 3 ≤ m+1) (mem_Icc.mp hh).1
  have hw := fitBdry_open_half_tail top w o I low
  have hv := fitBdry_open_half_tail top.swap v p I low
  have maxeq : w.w_star=v.w_star := congrArg (fun n : ℕ => n/2)
    (le_antisymm (p.hK_max _ w.hK) (o.hK_max _ v.hK))
  let z := c.witness_of_mem_T hm
  have size : z.w_star ≤ w.w_star := Nat.div_le_div_right (o.hK_max z.K_star z.hK)
  have width : layerW c.F m ≤ c.Δ+z.w_star-1 := z.hWh_hi
  have pos : 1 ≤ c.Δ+z.w_star := (le_trans (by decide : 1 ≤ 3)
    (c.hK_bounds z.hK).2.2.1).trans (Nat.le_add_left ..)
  have together := sum_le_sum (s := I) (fun h _ =>
    max_le (Nat.le_add_right (fitBdryMultiTailCost w h) (fitBdryMultiTailCost v h))
      (Nat.le_add_left (fitBdryMultiTailCost v h) (fitBdryMultiTailCost w h)))
  rw [sum_add_distrib] at together
  change layerW c.F m + (∑ h ∈ I, max (fitBdryMultiTailCost w h) (fitBdryMultiTailCost v h)) ≤ _
  change 2*w.w_star ≤ c.Bonus+4+(∑ h ∈ I, (c.Δ-layerW c.F h)) at hb
  linarith only [width,Nat.sub_add_cancel pos,size,maxeq,hw,hv,hb,together]

/-- A single blue orientation needs to pay only one of the two tails. -/
theorem fitBdry_open_blue_half_bonus {c : CaseIICtx} (top : CaseIITopData c) {j : ℕ}
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w)
    (hno : ∀ h ∈ c.T, ¬IsZOCovered c h → ∀ z : TrappedWitness c h, z.v ≠ 1)
    (hb : let m := c.T.min' c.hT_ne
      3*w.w_star ≤ 2*(c.Bonus+(∑ h ∈ Icc (m+1) c.D, (c.Δ-layerW c.F h)))+5) : c.Goal := by
  let m := c.T.min' c.hT_ne
  have hm : m ∈ c.T := c.T.min'_mem c.hT_ne
  obtain ⟨hm2,hmD⟩ := mem_Icc.mp (mem_trappedLayers_iff.mp hm).1
  have hm1 : m-1+1=m := Nat.sub_add_cancel (le_trans (by decide) hm2)
  have eq : m-1+2=m+1 := by omega
  apply fitBdry_open_multi_tail_close w o top.hk0 hno (M := m-1) (by omega) (hm1 ▸ hmD)
  · intro h hh
    obtain ⟨h1,hlt⟩ := mem_Icc.mp hh
    exact untrapped_below_min_T c h1 (show h<m by omega)
  · rw [hm1,eq]
    let I := Icc (m+1) c.D
    have half := fitBdry_open_half_tail top w o I (fun h hh =>
      le_trans (by omega : 3 ≤ m+1) (mem_Icc.mp hh).1)
    let z := c.witness_of_mem_T hm
    have size : z.w_star ≤ w.w_star := Nat.div_le_div_right (o.hK_max z.K_star z.hK)
    have width : layerW c.F m ≤ c.Δ+z.w_star-1 := z.hWh_hi
    have pos : 1 ≤ c.Δ+z.w_star := (le_trans (by decide : 1 ≤ 3)
      (c.hK_bounds z.hK).2.2.1).trans (Nat.le_add_left ..)
    change 3*w.w_star ≤ 2*(c.Bonus+(∑ h ∈ I, (c.Δ-layerW c.F h)))+5 at hb
    change layerW c.F m+(∑ h ∈ I, fitBdryMultiTailCost w h) ≤ c.Δ+c.Bonus+(∑ h ∈ I, (c.Δ-layerW c.F h))
    linarith only [half,width,size,Nat.sub_add_cancel pos,hb]

end Erdos561
