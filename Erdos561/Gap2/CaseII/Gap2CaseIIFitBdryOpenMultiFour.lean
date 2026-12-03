module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenMultiTail

public section

open SimpleGraph Finset
open scoped Classical

namespace Erdos561

private lemma tau02_le_11 {N : ℕ} (G : SimpleGraph (Fin N)) : tauAB G 0 2 ≤ tauAB G 1 1 := by
  classical
  obtain ⟨U, ⟨R, hr, hred, hblue⟩, hU⟩ := exists_min_tauAB G 1 1
  rw [← hU]
  apply tauAB_le_of_coloring
  apply hasABColoring_zero_left
  let H := deleteVertsEdges G U
  intro v
  have hsub : H.neighborFinset v ⊆ R.neighborFinset v ∪ (H \ R).neighborFinset v := by
    intro u hu
    have ha := (H.mem_neighborFinset _ _).mp hu
    by_cases hx : R.Adj v u
    · exact mem_union_left _ ((R.mem_neighborFinset _ _).mpr hx)
    · exact mem_union_right _ (((H \ R).mem_neighborFinset _ _).mpr ⟨ha, hx⟩)
  have hcard := (card_le_card hsub).trans (card_union_le ..)
  simp only [card_neighborFinset_eq_degree] at hcard
  exact hcard.trans (Nat.add_le_add (hred v) (hblue v))

private lemma tau3_le {N : ℕ} (G : SimpleGraph (Fin N)) {a b : ℕ} (hab : a + b = 2) :
    tauAB G a b ≤ tauAB G 1 1 := by
  rcases (show (a=0 ∧ b=2) ∨ (a=1 ∧ b=1) ∨ (a=2 ∧ b=0) by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact tau02_le_11 G
  · exact le_rfl
  · rw [tauAB_comm G 2 0]; exact tau02_le_11 G

theorem fitBdry_open_multi_two_bound {c : CaseIICtx} (hz : IsZOCovered c 2) : layerW c.F 2 ≤ c.Δ + tauAB c.H 0 1 := by
  obtain ⟨a,b,hab,_,hW⟩ := hz
  rcases (show (a=0 ∧ b=1) ∨ (a=1 ∧ b=0) by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact hW
  · rwa [tauAB_comm c.H 1 0] at hW

theorem fitBdry_open_multi_skip_account {c : CaseIICtx} {j : ℕ} (w : TrappedWitness c j)
    (top : CaseIITopData c) (o : FitBdryOneFitOverflow w)
    (hno : ∀ h ∈ c.T, ¬ IsZOCovered c h → ∀ v : TrappedWitness c h, v.v ≠ 1)
    {s : ℕ} (hs4 : 4 ≤ s) (hsD : s ≤ c.D) (hmid : ∀ h ∈ Icc 4 (s-1), IsZOCovered c h)
    {S₂ S₃ C₃ : ℕ} (h2 : layerW c.F 2 + S₂ ≤ c.Δ + tauAB c.H 0 1)
    (h3 : layerW c.F 3 + S₃ ≤ c.Δ + tauAB c.H 1 1 + C₃)
    (hpay : layerW c.F s + C₃ + (∑ h ∈ Icc (s+1) c.D, fitBdryMultiTailCost w h) + 1 ≤
      c.Δ + c.Bonus + S₂ + S₃ + (∑ h ∈ Icc (s+1) c.D, (c.Δ - layerW c.F h))) : c.Goal := by
  classical
  have hp (h : ℕ) (hh : h ∈ Icc (s+1) c.D) := fitBdry_open_multi_tail_at w o top.hk0 hno
    (mem_Icc.mpr ⟨le_trans (by omega : 2 ≤ s+1) (mem_Icc.mp hh).1, (mem_Icc.mp hh).2⟩)
  let α := fun h => if hh : h ∈ Icc (s+1) c.D then (hp h hh).choose
    else if hh : h ∈ Icc 4 (s-1) then (hmid h hh).choose else 0
  let β := fun h => if hh : h ∈ Icc (s+1) c.D then (hp h hh).choose_spec.choose
    else if hh : h ∈ Icc 4 (s-1) then (hmid h hh).choose_spec.choose else h - 1
  have hi (h : ℕ) (hh : h ∈ Icc (s+1) c.D) : α h + β h = h-1 ∧
      layerW c.F h + (c.Δ - layerW c.F h) ≤ c.Δ + tauAB c.H (α h) (β h) + fitBdryMultiTailCost w h := by
    simpa only [α,β,dif_pos hh] using (hp h hh).choose_spec.choose_spec
  have mid (h : ℕ) (hh : h ∈ Icc 4 (s-1)) : α h + β h = h-1 ∧
      (α h=0 ∨ β h=0 ∨ (Even (α h) ∧ Even (β h))) ∧ layerW c.F h ≤ c.Δ + tauAB c.H (α h) (β h) := by
    have hn : h ∉ Icc (s+1) c.D := fun hm => by
      have h1 := (mem_Icc.mp hh).2
      have h2 := (mem_Icc.mp hm).1
      omega
    simpa only [α,β,dif_neg hn,dif_pos hh] using (hmid h hh).choose_spec.choose_spec
  have hdp := degree_peel_sum_M1_plus_tau11_skip (D := c.D) (α₂ := 0) (β₂ := 1) hs4 hsD rfl
    c.hn c.hm c.hS' c.hH_arr α β (fun h hh => ⟨(mid h hh).1,(mid h hh).2.1⟩) (fun h hh => (hi h hh).1)
  change layerW c.F' 1 + tauAB c.H 0 1 + tauAB c.H 1 1 + (∑ h ∈ Icc 4 (s-1), tauAB c.H (α h) (β h)) +
    (∑ h ∈ Icc (s+1) c.D, tauAB c.H (α h) (β h)) ≤ c.H.edgeSet.ncard + 1 at hdp
  have hsum := sum_le_sum (fun h hh => (hi h hh).2)
  have hsum_mid := sum_le_sum (fun h hh => (mid h hh).2.2)
  simp only [sum_add_distrib,sum_const,smul_eq_mul,Nat.card_Icc] at hsum hsum_mid
  have hcard : (c.D+1-(s+1))+(s-1+1-4)+4 = c.D := by omega
  have hmul := congrArg (fun n => n*c.Δ) hcard
  simp only [Nat.add_mul] at hmul
  have hsplit := sum_Icc_split_skip (layerW c.F) (M := 3) (by decide) hs4 hsD
  have hI : Icc 1 3 = ({1,2,3} : Finset ℕ) := by decide
  rw [hI, sum_insert (by decide), sum_insert (by decide), sum_singleton] at hsplit
  have he : c.need + c.Bonus = c.E_const := Nat.add_sub_of_le (le_trans (Nat.le_add_right _ _) c.hneed)
  have h1 : layerW c.F 1 ≤ c.Δ + layerW c.F' 1 := c.h1_untrapped
  have htotal : c.D*c.Δ + c.E_const + c.H.edgeSet.ncard ≤ c.G.edgeSet.ncard := c.he_tot
  change (∑ h ∈ Icc 1 c.D, layerW c.F h) + c.need ≤ c.G.edgeSet.ncard
  rw [hsplit]
  linarith only [h2,h3,hpay,hdp,hsum,hsum_mid,hmul,he,htotal,h1]

private lemma empty_four {c : CaseIICtx} : ∀ h ∈ Icc 4 (4-1), IsZOCovered c h := by
  intro h hh
  obtain ⟨h1,h2⟩ := mem_Icc.mp hh
  omega

/-- Skip layer four and carry the available surpluses at layers two and three. -/
theorem fitBdry_open_multi_four_paid {c : CaseIICtx} {j : ℕ} (w : TrappedWitness c j)
    (top : CaseIITopData c) (o : FitBdryOneFitOverflow w)
    (hno : ∀ h ∈ c.T, ¬ IsZOCovered c h → ∀ v : TrappedWitness c h, v.v ≠ 1)
    {S₂ S₃ : ℕ} (h2 : layerW c.F 2 + S₂ ≤ c.Δ + tauAB c.H 0 1)
    (h3 : layerW c.F 3 + S₃ ≤ c.Δ + tauAB c.H 1 1)
    (hpay : layerW c.F 4 + (∑ h ∈ Icc 5 c.D, fitBdryMultiTailCost w h) + 1 ≤
      c.Δ + c.Bonus + S₂ + S₃ + (∑ h ∈ Icc 5 c.D, (c.Δ - layerW c.F h))) : c.Goal :=
  fitBdry_open_multi_skip_account w top o hno (s := 4) le_rfl (le_trans (by decide) c.hD5) empty_four (C₃ := 0) h2 h3 hpay

theorem fitBdry_open_multi_three_cost {c : CaseIICtx} {j : ℕ} (w : TrappedWitness c j)
    (top : CaseIITopData c) (o : FitBdryOneFitOverflow w)
    (hno : ∀ h ∈ c.T, ¬ IsZOCovered c h → ∀ v : TrappedWitness c h, v.v ≠ 1) :
    layerW c.F 3 ≤ c.Δ + tauAB c.H 1 1 + fitBdryMultiTailCost w 3 := by
  obtain ⟨a,b,hab,hle⟩ := fitBdry_open_multi_tail_at w o top.hk0 hno
    (mem_Icc.mpr ⟨(by decide : 2 ≤ 3), le_trans (by decide) c.hD5⟩)
  have h3 := tau3_le c.H (by simpa only [Nat.reduceSub] using hab)
  linarith only [hle,h3,Nat.zero_le (c.Δ-layerW c.F 3)]

/-- With the third-layer split paid at (1,1), skip layer four, retaining
arbitrary splits throughout the higher layers. -/
theorem fitBdry_open_multi_four_close {c : CaseIICtx} {j : ℕ} (w : TrappedWitness c j)
    (top : CaseIITopData c) (o : FitBdryOneFitOverflow w)
    (hno : ∀ h ∈ c.T, ¬ IsZOCovered c h → ∀ v : TrappedWitness c h, v.v ≠ 1)
    {credit : ℕ} (h2 : layerW c.F 2 + credit ≤ c.Δ + tauAB c.H 0 1)
    (hpay : layerW c.F 4 + fitBdryMultiTailCost w 3 + (∑ h ∈ Icc 5 c.D, fitBdryMultiTailCost w h) + 1 ≤
      c.Δ + c.Bonus + credit + (∑ h ∈ Icc 5 c.D, (c.Δ - layerW c.F h))) : c.Goal :=
  fitBdry_open_multi_skip_account w top o hno (s := 4) le_rfl (le_trans (by decide) c.hD5) empty_four
    (S₃ := 0) h2 (fitBdry_open_multi_three_cost w top o hno) hpay

theorem fitBdry_open_multi_twice_cost {c : CaseIICtx} {j h : ℕ} (w : TrappedWitness c j)
    (hs : w.a'.length ≤ w.w_star) :
    2 * fitBdryMultiTailCost w h ≤ countGe w.b' h := by
  unfold fitBdryMultiTailCost
  split_ifs with hp
  · let a := w.w_star+1-w.a'.length
    have ha : a+w.a'.length=w.w_star+1 := Nat.sub_add_cancel (Nat.le_succ_of_le hs)
    have h1 : 1 ≤ w.a'.length+countGe w.b' h := le_trans (isValidSeq_length_pos w.ha') (Nat.le_add_right ..)
    have hW : c.Δ < layerW c.F h := Nat.lt_of_not_ge (fun hle =>
      hp.2.1 ⟨0,h-1,Nat.zero_add _,Or.inl rfl,hle.trans (Nat.le_add_right ..)⟩)
    let cost := min (a-excessSum w.a') (layerW c.F h-c.Δ)
    have hc1 : cost ≤ a := (min_le_left ..).trans (Nat.sub_le ..)
    have hc2 : cost ≤ layerW c.F h-c.Δ := min_le_right ..
    change 2*cost ≤ countGe w.b' h
    linarith only [hc1,hc2,ha,Nat.sub_add_cancel (Nat.le_of_lt hW),hp.2.2,Nat.sub_add_cancel h1]
  · exact Nat.zero_le _

theorem fitBdry_open_multi_anchor_bound {c : CaseIICtx} {j h : ℕ} (w : TrappedWitness c j)
    (hs : w.a'.length ≤ w.w_star) (hn : ¬ IsZOCovered c h)
    (hss : layerW c.F h+w.w_star ≤ c.Δ + (w.a'.length + countGe w.b' h - 1)) :
    layerW c.F h + (w.w_star+1-w.a'.length) ≤ c.Δ + countGe w.b' h ∧ 2 ≤ countGe w.b' h := by
  have hc := Nat.sub_add_cancel (Nat.le_succ_of_le hs)
  have hpos : 1 ≤ w.a'.length + countGe w.b' h := le_trans (isValidSeq_length_pos w.ha') (Nat.le_add_right ..)
  have hW : c.Δ < layerW c.F h := Nat.lt_of_not_ge (fun hle =>
    hn ⟨0,h-1,Nat.zero_add _,Or.inl rfl,hle.trans (Nat.le_add_right ..)⟩)
  constructor <;> linarith only [hss,hc,Nat.sub_add_cancel hpos,hW,hs]

/-- A pure trapped boundary at three or four limits the cost of skipping four
and of all higher layers. The available credit at layer two may be added to the bonus. -/
theorem fitBdry_open_multi_low_anchor_credit {c : CaseIICtx} {j : ℕ} (w : TrappedWitness c j)
    (top : CaseIITopData c) (o : FitBdryOneFitOverflow w)
    (hno : ∀ h ∈ c.T, ¬ IsZOCovered c h → ∀ v : TrappedWitness c h, v.v ≠ 1)
    (hj : j=3 ∨ j=4) {credit : ℕ} (h2 : layerW c.F 2 + credit ≤ c.Δ + tauAB c.H 0 1)
    (hhalf : w.w_star ≤ 2*(c.Bonus+credit)) : c.Goal := by
  classical
  have hs : w.a'.length ≤ w.w_star := by linarith only [o.hfitA,w.hK_card,Nat.zero_le (excessSum w.a')]
  have hb := fitBdry_open_multi_compare_witness w w top.hk0
  have hv : w.v = j := by linarith only [w.huv,o.hu1]
  rw [o.hu1,hv,countGe_one_eq_length w.ha'] at hb
  have hc : fitBdryMultiTailCost w 3 ≤ w.w_star+1-w.a'.length := by
    unfold fitBdryMultiTailCost
    split_ifs
    · exact (min_le_left ..).trans (Nat.sub_le ..)
    · exact Nat.zero_le _
  have hmono : layerW c.F 4 ≤ layerW c.F 3 :=
    layerW_shiftFam_antitone c.hn c.hm c.hS (by decide) (by decide)
  have anch : ∃ k, 3 ≤ k ∧ k ≤ 4 ∧ 2 ≤ countGe w.b' k ∧
      layerW c.F 4 + fitBdryMultiTailCost w 3 ≤ c.Δ + countGe w.b' k ∧
      (w.b'.filter (fun x => decide (k ≤ x))).sum ≤ w.w_star := by
    have use_three (hn : ¬ IsZOCovered c 3)
        (hss : layerW c.F 3+w.w_star ≤ c.Δ + (w.a'.length+countGe w.b' 3-1)) :
        2 ≤ countGe w.b' 3 ∧ layerW c.F 4+fitBdryMultiTailCost w 3 ≤ c.Δ+countGe w.b' 3 ∧
        (w.b'.filter (fun x => decide (3 ≤ x))).sum ≤ w.w_star := by
      have ⟨hle,hy⟩ := fitBdry_open_multi_anchor_bound w hs hn hss
      exact ⟨hy, by linarith only [hmono,hc,hle], fitBdry_open_budget_pack_three top w hs le_rfl hn hss⟩
    rcases hj with rfl | rfl
    · exact ⟨3,le_rfl,by decide,use_three o.hnotZO hb⟩
    · by_cases hpaid : 3 ∈ c.T ∧ ¬ IsZOCovered c 3 ∧
          layerW c.F 3+w.w_star ≤ c.Δ + (w.a'.length+countGe w.b' 3-1)
      · exact ⟨3,le_rfl,by decide,use_three hpaid.2.1 hpaid.2.2⟩
      have hc0 : fitBdryMultiTailCost w 3 = 0 := by unfold fitBdryMultiTailCost; rw [if_neg hpaid]
      obtain ⟨hle,hy⟩ := fitBdry_open_multi_anchor_bound w hs o.hnotZO hb
      refine ⟨4,by decide,le_rfl,hy,?_,fitBdry_open_budget_pack_three top w hs (by decide) o.hnotZO hb⟩
      linarith only [hc0,hle,Nat.zero_le (w.w_star+1-w.a'.length)]
  obtain ⟨k,hk3,hk4,hy,hW,hpack⟩ := anch
  have hnk : k ∉ Icc 5 c.D := fun hh => by have := (mem_Icc.mp hh).1; omega
  have hsum := fitBdry_open_tail_degrees (le_trans (by decide : 1 ≤ 3) hk3) (insert k (Icc 5 c.D))
    (fun h hh => by
      rcases mem_insert.mp hh with rfl | hhi
      · exact le_rfl
      · exact le_trans (le_trans hk4 (by decide : 4 ≤ 5)) (mem_Icc.mp hhi).1) w.b'
  rw [sum_insert hnk] at hsum
  have hkmul := Nat.mul_le_mul_right (countGe w.b' k) (show 2 ≤ k-1 by omega)
  have hcost := sum_le_sum (fun h (_ : h ∈ Icc 5 c.D) => fitBdry_open_multi_twice_cost (h := h) w hs)
  rw [← Finset.mul_sum] at hcost
  apply fitBdry_open_multi_four_close w top o hno h2
  linarith only [hW,hkmul,hsum,hpack,hy,hhalf,hcost,
    Nat.zero_le (∑ h ∈ Icc 5 c.D, (c.Δ - layerW c.F h))]

/-- With a trigger at two there is always a zero-credit endpoint at two. -/
theorem fitBdry_open_multi_low_anchor_close {c : CaseIICtx} {j : ℕ} (w : TrappedWitness c j)
    (top : CaseIITopData c) (o : FitBdryOneFitOverflow w)
    (hno : ∀ h ∈ c.T, ¬ IsZOCovered c h → ∀ v : TrappedWitness c h, v.v ≠ 1)
    (hj : j=3 ∨ j=4) (hy : gap2Q w.w_star w.b_star 2 < countGe w.b' 2)
    (hhalf : w.w_star ≤ 2*c.Bonus) : c.Goal :=
  fitBdry_open_multi_low_anchor_credit w top o hno hj (credit := 0)
    (fitBdry_open_multi_two_bound (fitBdry_y2_gt_q2_ZO2 top w hno hy)) hhalf

end Erdos561
