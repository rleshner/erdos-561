module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenMultiFour

public section

open SimpleGraph Finset
open scoped Classical

namespace Erdos561

private lemma bound_from_anchor {c : CaseIICtx} {j k s : ℕ} (w : TrappedWitness c j)
    (hs : w.a'.length ≤ w.w_star) (hk : 3 ≤ k) (hks : k ≤ s)
    (hy : 2 ≤ countGe w.b' k) (hW : layerW c.F s + fitBdryMultiTailCost w 3 ≤ c.Δ + countGe w.b' k)
    (hpack : (w.b'.filter (fun x => decide (k ≤ x))).sum ≤ w.w_star) :
    2*(layerW c.F s + fitBdryMultiTailCost w 3 + (∑ h ∈ Icc (s+1) c.D, fitBdryMultiTailCost w h) + 1) ≤
      2*c.Δ + w.w_star := by
  have hnk : k ∉ Icc (s+1) c.D := fun hh => by have := (mem_Icc.mp hh).1; omega
  have hsum := fitBdry_open_tail_degrees (le_trans (by decide : 1 ≤ 3) hk) (insert k (Icc (s+1) c.D))
    (fun h hh => by
      rcases mem_insert.mp hh with rfl | hhi
      · exact le_rfl
      · exact le_trans hks (le_trans (Nat.le_succ s) (mem_Icc.mp hhi).1)) w.b'
  rw [sum_insert hnk] at hsum
  have hkmul := Nat.mul_le_mul_right (countGe w.b' k) (show 2 ≤ k-1 by omega)
  have hcost := sum_le_sum (fun h (_ : h ∈ Icc (s+1) c.D) => fitBdry_open_multi_twice_cost (h := h) w hs)
  rw [← Finset.mul_sum] at hcost
  linarith only [hW,hkmul,hsum,hpack,hy,hcost]

private lemma bound_after_mixed {c : CaseIICtx} {j s : ℕ} (w : TrappedWitness c j)
    (top : CaseIITopData c) (o : FitBdryOneFitOverflow w) (hs : w.a'.length ≤ w.w_star)
    (hs4 : 4 ≤ s) (hsj : s < j) (hzero : fitBdryMultiTailCost w 3=0)
    (hW : layerW c.F s + 1 ≤ c.Δ + 2*countGe w.b' j)
    (hss : layerW c.F j + w.w_star ≤ c.Δ + (w.a'.length + countGe w.b' j - 1)) :
    2*(layerW c.F s + fitBdryMultiTailCost w 3 + (∑ h ∈ Icc (s+1) c.D, fitBdryMultiTailCost w h) + 1) ≤
      2*c.Δ + w.w_star := by
  let I := Icc (s+1) c.D
  let P := I.filter (fun h => ¬ IsZOCovered c h ∧
    layerW c.F h+w.w_star ≤ c.Δ + (w.a'.length + countGe w.b' h - 1))
  have hjP : j ∈ P := mem_filter.mpr ⟨mem_Icc.mpr ⟨hsj,w.hh_bounds.2⟩,o.hnotZO,hss⟩
  have hne : P.Nonempty := ⟨j,hjP⟩
  let k := P.min' hne
  have hk := P.min'_mem hne
  have hsub (h : ℕ) (hh : h ∈ P) : h ∈ Icc 4 c.D :=
    mem_Icc.mpr ⟨le_trans hs4 (le_trans (Nat.le_succ s) (mem_Icc.mp (mem_filter.mp hh).1).1),
      (mem_Icc.mp (mem_filter.mp hh).1).2⟩
  have hy := countGe_antitone_nat w.b' (P.min'_le j hjP)
  have hpack := fitBdry_open_budget_sum top w hs P hsub hne (fun h hh => (mem_filter.mp hh).2.1)
    (fun h hh => (mem_filter.mp hh).2.2)
  have hk5 := (mem_Icc.mp (mem_filter.mp hk).1).1
  have hg : 4 ≤ k-1 := by change s+1 ≤ k at hk5; omega
  have hmul := Nat.mul_le_mul_right (countGe w.b' k) hg
  have hsum : (∑ h ∈ I, fitBdryMultiTailCost w h) = ∑ h ∈ P, fitBdryMultiTailCost w h := by
    apply (sum_subset (filter_subset ..) ?_).symm
    intro h hh hn
    have hbad : ¬(h∈c.T ∧ ¬IsZOCovered c h ∧
        layerW c.F h+w.w_star ≤ c.Δ + (w.a'.length + countGe w.b' h - 1)) :=
      fun H => hn (mem_filter.mpr ⟨hh,H.2⟩)
    unfold fitBdryMultiTailCost
    rw [if_neg hbad]
  have hcost := sum_le_sum (fun h (_ : h∈P) => fitBdry_open_multi_twice_cost (h := h) w hs)
  rw [← Finset.mul_sum] at hcost
  change 2*(layerW c.F s + fitBdryMultiTailCost w 3 + (∑ h ∈ I, fitBdryMultiTailCost w h) + 1) ≤ _
  rw [hzero,hsum]
  change (k-1)*countGe w.b' k + _ ≤ w.w_star at hpack
  linarith only [hW,hy,hmul,hcost,hpack]

/-- For a trigger at two, the first non-ZO layer from four onward is affordable
when the red and blue counts at two fit within twice the original blue anchor
count above the half-size. Credit from the second layer can supplement the bonus. -/
theorem fitBdry_open_multi_window_credit {c : CaseIICtx} {j : ℕ} (w : TrappedWitness c j)
    (top : CaseIITopData c) (o : FitBdryOneFitOverflow w)
    (hno : ∀ h ∈ c.T, ¬ IsZOCovered c h → ∀ v : TrappedWitness c h, v.v ≠ 1)
    (hy2 : gap2Q w.w_star w.b_star 2 < countGe w.b' 2)
    (hwindow : countGe w.a' 2 + countGe w.b' 2 ≤ w.w_star + 2*countGe w.b' j)
    {S₂ : ℕ} (h2 : layerW c.F 2 + S₂ ≤ c.Δ + tauAB c.H 0 1)
    (hhalf : w.w_star ≤ 2*(c.Bonus+S₂)) : c.Goal := by
  classical
  have hs : w.a'.length ≤ w.w_star := by linarith only [o.hfitA,w.hK_card,Nat.zero_le (excessSum w.a')]
  have hj3 : 3 ≤ j := by
    have hn : j ≠ 2 := fun hj => o.hnotZO (hj ▸ fitBdry_y2_gt_q2_ZO2 top w hno hy2)
    have h := w.hh_bounds.1
    omega
  by_cases hj4 : j ≤ 4
  · exact fitBdry_open_multi_low_anchor_credit w top o hno (by omega) h2 hhalf
  have h4j : 4 ≤ j := Nat.le_of_lt (Nat.lt_of_not_ge hj4)
  let T := (Icc 4 c.D).filter (fun h => ¬IsZOCovered c h)
  have hjT : j ∈ T := mem_filter.mpr ⟨mem_Icc.mpr ⟨h4j,w.hh_bounds.2⟩,o.hnotZO⟩
  have hne : T.Nonempty := ⟨j,hjT⟩
  let s := T.min' hne
  have hsT : s ∈ T := T.min'_mem hne
  obtain ⟨hsI,hsn⟩ := mem_filter.mp hsT
  obtain ⟨hs4,hsD⟩ := mem_Icc.mp hsI
  have hsj : s ≤ j := T.min'_le j hjT
  have hmid (h : ℕ) (hh : h ∈ Icc 4 (s-1)) : IsZOCovered c h := by
    by_contra hn
    obtain ⟨h4,hh'⟩ := mem_Icc.mp hh
    have hm : h ∈ T := mem_filter.mpr ⟨mem_Icc.mpr ⟨h4,le_trans (le_trans hh' (Nat.sub_le ..)) hsD⟩,hn⟩
    have hlow : s ≤ h := T.min'_le h hm
    omega
  have hss := fitBdry_open_multi_compare_witness w w top.hk0
  have hv : w.v=j := by linarith only [w.huv,o.hu1]
  rw [o.hu1,hv,countGe_one_eq_length w.ha'] at hss
  have hpay : 2*(layerW c.F s + fitBdryMultiTailCost w 3 + (∑ h ∈ Icc (s+1) c.D, fitBdryMultiTailCost w h)+1) ≤
      2*c.Δ+w.w_star := by
    by_cases h3 : ¬IsZOCovered c 3 ∧
        layerW c.F 3+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' 3-1)
    · obtain ⟨hW,hy⟩ := fitBdry_open_multi_anchor_bound w hs h3.1 h3.2
      have hmono : layerW c.F s ≤ layerW c.F 3 :=
        layerW_shiftFam_antitone c.hn c.hm c.hS (by decide) (le_trans (by decide) hs4)
      have hcost : fitBdryMultiTailCost w 3 ≤ w.w_star+1-w.a'.length := by
        unfold fitBdryMultiTailCost
        split_ifs
        · exact (min_le_left ..).trans (Nat.sub_le ..)
        · exact Nat.zero_le _
      apply bound_from_anchor w hs (k := 3) le_rfl (le_trans (by decide) hs4) hy
        (by linarith only [hmono,hcost,hW])
      exact fitBdry_open_budget_pack_three top w hs le_rfl h3.1 h3.2
    have hc0 : fitBdryMultiTailCost w 3=0 := by
      unfold fitBdryMultiTailCost
      rw [if_neg (fun ht => h3 ht.2)]
    by_cases hsingle : layerW c.F s+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' s-1)
    · obtain ⟨hW,hy⟩ := fitBdry_open_multi_anchor_bound w hs hsn hsingle
      apply bound_from_anchor w hs (k := s) (le_trans (by decide) hs4) le_rfl hy
        (by linarith only [hc0,hW,Nat.zero_le (w.w_star+1-w.a'.length)])
      exact fitBdry_open_budget_pack_three top w hs (le_trans (by decide) hs4) hsn hsingle
    have hne_sj : s ≠ j := fun he => hsingle (he ▸ hss)
    apply bound_after_mixed w top o hs hs4 (lt_of_le_of_ne hsj hne_sj) hc0 _ hss
    obtain ⟨u,v,hu,hv',huv,hW⟩ := fitBdry_nonZO_uv_of_noRedFB top.hk0 w hno
      (mem_Icc.mpr ⟨le_trans (by decide : 2 ≤ 4) hs4,hsD⟩) hsn
    have hu2 : 2 ≤ u := by
      by_contra! hlt
      have hu1 : u=1 := le_antisymm (Nat.le_of_lt_succ hlt) hu
      have hv1 : v=s := by linarith only [huv,hu1]
      rw [hu1,hv1,countGe_one_eq_length w.ha'] at hW
      exact hsingle hW
    have hcnt : 1 ≤ countGe w.a' u + countGe w.b' v := by
      by_contra! hzero
      have hz : countGe w.a' u + countGe w.b' v = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hzero)
      rw [hz,Nat.zero_sub,Nat.add_zero] at hW
      exact hsn ⟨0,s-1,Nat.zero_add _,Or.inl rfl,le_trans ((Nat.le_add_right ..).trans hW) (Nat.le_add_right ..)⟩
    linarith only [hW,Nat.sub_add_cancel hcnt,hwindow,countGe_antitone_nat w.a' hu2,countGe_antitone_nat w.b' hv']
  apply fitBdry_open_multi_skip_account w top o hno hs4 hsD hmid (S₃ := 0) h2 (fitBdry_open_multi_three_cost w top o hno)
  linarith only [hpay,hhalf,Nat.zero_le (∑ h ∈ Icc (s+1) c.D, (c.Δ-layerW c.F h))]

theorem fitBdry_open_multi_window_close {c : CaseIICtx} {j : ℕ} (w : TrappedWitness c j)
    (top : CaseIITopData c) (o : FitBdryOneFitOverflow w)
    (hno : ∀ h ∈ c.T, ¬ IsZOCovered c h → ∀ v : TrappedWitness c h, v.v ≠ 1)
    (hy2 : gap2Q w.w_star w.b_star 2 < countGe w.b' 2)
    (hwindow : countGe w.a' 2 + countGe w.b' 2 ≤ w.w_star + 2*countGe w.b' j)
    (hhalf : w.w_star ≤ 2*c.Bonus) : c.Goal :=
  fitBdry_open_multi_window_credit w top o hno hy2 hwindow (S₂ := 0)
    (fitBdry_open_multi_two_bound (fitBdry_y2_gt_q2_ZO2 top w hno hy2)) hhalf

end Erdos561
