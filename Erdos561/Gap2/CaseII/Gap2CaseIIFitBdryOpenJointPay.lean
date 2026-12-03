module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenBudgetBlue
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenBudgetRedClose
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenJointBound
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenContext

public section

open Finset

namespace Erdos561

open scoped Classical

/-- The height-three surplus pays all positive higher-layer deficits when the joint
star-packing bound is applied to their support. -/
theorem fitBdry_open_joint_close_of_bound {ctx : CaseIICtx} (top : CaseIITopData ctx)
    {h₀ : ℕ} (w : TrappedWitness ctx h₀) (o : FitBdryOneFitOverflow w)
    (hs : w.a'.length ≤ w.w_star)
    (hy : gap2Q w.w_star w.b_star 2 < countGe w.b' 2) (hx : 1 ≤ countGe w.a' 2)
    (hsmall : 2*w.b_star < w.w_star)
    (hf3 : layerW ctx.F 3+w.w_star ≤ ctx.Δ+(countGe w.a' 2+countGe w.b' 2-1))
    (hf4 : ∀ h ∈ Icc 4 ctx.D, ¬ IsZOCovered ctx h →
      layerW ctx.F h+w.w_star ≤ ctx.Δ+(w.a'.length+countGe w.b' h-1))
    {S₂ : ℕ} (hf2 : layerW ctx.F 2+S₂ ≤ ctx.Δ+tauAB ctx.H 0 1)
    (joint : ∀ T : Finset ℕ, T ⊆ Icc 4 ctx.D →
      3*(countGe w.a' 2+countGe w.b' 2)+(∑ h ∈ T, countGe w.b' h) ≤
      w.K_star.card+w.b_star+3*(tauAB ctx.H 1 1+1)+(∑ h ∈ T, tauAB ctx.H 0 (h-1))) :
    ctx.Goal := by
  classical
  let A := (Icc 4 ctx.D).filter (fun h => ¬ IsZOCovered ctx h)
  let base := fun h => ctx.Δ+tauAB ctx.H 0 (h-1)
  let debit := fun h => layerW ctx.F h-base h
  let T := A.filter (fun h => base h < layerW ctx.F h)
  let c := w.w_star+1-w.a'.length
  let S₃ := ctx.Δ+tauAB ctx.H 1 1-layerW ctx.F 3
  have hTA : T ⊆ A := Finset.filter_subset ..
  have hsub : T ⊆ Icc 4 ctx.D := hTA.trans (Finset.filter_subset ..)
  have hn (h : ℕ) (ht : h ∈ T) : ¬ IsZOCovered ctx h := (Finset.mem_filter.mp (hTA ht)).2
  have hss (h : ℕ) (ht : h ∈ T) := hf4 h (hsub ht) (hn h ht)
  have hc : c+w.a'.length = w.w_star+1 := Nat.sub_add_cancel (Nat.le_succ_of_le hs)
  have hper (h : ℕ) (ht : h ∈ T) : c+debit h+tauAB ctx.H 0 (h-1) ≤ countGe w.b' h := by
    have hpos := (Finset.mem_filter.mp ht).2
    have hdiff : debit h+(ctx.Δ+tauAB ctx.H 0 (h-1)) = layerW ctx.F h :=
      Nat.sub_add_cancel (Nat.le_of_lt hpos)
    have hs1 := isValidSeq_length_pos w.ha'
    have hsy := Nat.sub_add_cancel (le_trans hs1 (Nat.le_add_right w.a'.length (countGe w.b' h)))
    linarith only [hc,hdiff,hsy,hss h ht]
  have hsum := Finset.sum_le_sum hper
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at hsum
  have hcost (h : ℕ) (ht : h ∈ T) : debit h ≤ fitBdry_open_budget_cost w h :=
    Nat.sub_le_of_le_add ((fitBdry_open_budget_layer_cost top w hs o.hfitA (hsub ht)
      (hn h ht) (hss h ht)).trans_eq (Nat.add_comm ..))
  have hcap := Finset.sum_le_sum (s := T) (g := fun _ => c) (fun h ht =>
    (hcost h ht).trans ((min_le_left ..).trans (Nat.sub_le c (excessSum w.a'))))
  simp only [Finset.sum_const,nsmul_eq_mul] at hcap
  have hhalf : 2*(∑ h ∈ T, debit h) ≤ w.w_star := by
    by_cases he : T.Nonempty
    · have total := fitBdry_open_budget_total_cost top w hs
        (Nat.le_of_lt (fitBdry_Ea_lt_c w o.hu1 o.hfitA o.hnotZO)) T hsub he hn hss
      linarith only [Finset.sum_le_sum hcost,total,
        Nat.zero_le ((T.min' he-1)*countGe w.b' (T.min' he)),Nat.zero_le (T.card*excessSum w.a')]
    · rw [Finset.not_nonempty_iff_eq_empty.mp he]
      simp only [Finset.sum_empty,Nat.mul_zero,Nat.zero_le]
  have h3base := (Nat.le_add_right ..).trans (fitBdry_budget_component_surplus top w hy hx hf3)
  have h3 : layerW ctx.F 3+S₃ = ctx.Δ+tauAB ctx.H 1 1 := Nat.add_sub_of_le h3base
  have hf3' := Nat.sub_add_cancel (le_trans hx (Nat.le_add_right (countGe w.a' 2) (countGe w.b' 2)))
  have hpay : (∑ h ∈ T, debit h) ≤ S₃ := by
    by_contra! less
    linarith only [Nat.succ_le_of_lt less,hsum,hcap,hhalf,hsmall,hf3,hf3',h3,
      joint T hsub,w.hK_card]
  have hsums : (∑ h ∈ T, debit h) = ∑ h ∈ A, debit h := by
    apply Finset.sum_subset hTA
    intro h ha hnot
    exact Nat.sub_eq_zero_of_le (le_of_not_gt (fun lt => hnot (Finset.mem_filter.mpr ⟨ha,lt⟩)))
  apply fitBdry_open_budget_dp_cost top w h3.le hf2 debit
  · intro h _ _
    change layerW ctx.F h ≤ base h+(layerW ctx.F h-base h)
    by_cases le : base h ≤ layerW ctx.F h
    · exact (Nat.add_sub_of_le le).ge
    · exact (le_of_not_ge le).trans (Nat.le_add_right ..)
  · change (∑ h ∈ A, debit h)+1 ≤ S₂+S₃+ctx.Bonus
    rw [← hsums]
    linarith only [hpay,ctx.hBonus_pos,Nat.zero_le S₂]

/-- A height-two trigger pays a mixed third layer and a pure blue tail. For a
large boundary there is another component. A red component pays directly,
and a blue component forces a dimension incompatible with the large boundary. -/
theorem fitBdry_open_joint_close {c : CaseIICtx} (top : CaseIITopData c) {j : ℕ}
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w)
    (hy : gap2Q w.w_star w.b_star 2 < countGe w.b' 2) (hx : 1 ≤ countGe w.a' 2)
    (h2 : layerW c.F 2 ≤ c.Δ + tauAB c.H 0 1)
    (h3 : layerW c.F 3 + w.w_star ≤ c.Δ + (countGe w.a' 2 + countGe w.b' 2 - 1))
    (pure : ∀ h ∈ Icc 4 c.D, ¬ IsZOCovered c h →
      layerW c.F h + w.w_star ≤ c.Δ + (w.a'.length + countGe w.b' h - 1)) : c.Goal := by
  have hs : w.a'.length ≤ w.w_star := by
    linarith only [o.hfitA, w.hK_card, Nat.zero_le (excessSum w.a')]
  by_cases small : 2 * w.b_star < w.w_star
  · exact fitBdry_open_joint_close_of_bound top w o hs hy hx small h3 pure (S₂ := 0) h2
      (fitBdry_open_joint_bound w hx hy)
  have credit := fitBdry_budget_component_surplus top w hy hx h3
  by_cases allCovered : ∀ h ∈ Icc 4 c.D, IsZOCovered c h
  · apply fitBdry_open_budget_dp_cost top w credit (S₂ := 0) h2 (fun _ => 0)
      (fun h hh hn => (hn (allCovered h hh)).elim)
    simpa only [sum_const_zero, Nat.zero_add] using
      c.hBonus_pos.trans (Nat.le_add_left c.Bonus (fitBdry_budget_component_credit w))
  push Not at allCovered
  obtain ⟨h, hh, hn⟩ := allCovered
  have wb : 1 ≤ w.b_star := by
    have size : 3 ≤ w.w_star := (c.hK_bounds w.hK).2.2.1
    omega
  have mem : w.b_star ∈ c.Ks.map (bdryDef c.G c.D) := List.mem_map.mpr ⟨_, w.hK, rfl⟩
  have two := top.hb_pos_Ks2 (wb.trans (List.le_sum_of_mem mem))
  have card := card_erase_add_one (List.mem_toFinset.mpr w.hK)
  rw [List.toFinset_card_of_nodup c.hnd] at card
  obtain ⟨K, hK⟩ := card_pos.mp (show 0 < (c.Ks.toFinset.erase w.K_star).card by omega)
  by_cases red : K ∈ w.Ks₁
  · exact fitBdry_budget_red_close top w hs red hx
      (by linarith only [Nat.le_of_not_gt small, fitBdry_budget_red_gain w red]) credit (S₂ := 0) h2 pure
  have dim := fitBdry_budget_blue_dimension top w hs (mem_Icc.mp hh).1 hn (pure h hh hn)
    (mem_sdiff.mpr ⟨hK, red⟩)
  have boundary : 3 * w.b_star < c.D := (c.hK_bounds w.hK).1
  exfalso
  linarith only [dim, boundary, Nat.le_of_not_gt small, Nat.zero_le (w.w_star+1-w.a'.length)]

end Erdos561
