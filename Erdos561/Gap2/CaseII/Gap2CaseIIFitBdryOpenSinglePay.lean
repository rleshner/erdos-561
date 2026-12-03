module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenMatchCounts

public section

open Finset
open scoped Classical

namespace Erdos561

private theorem pure_cost {c : CaseIICtx} {j h : ℕ} (w : TrappedWitness c j)
    (o : FitBdryOneFitOverflow w) (hh : 2 ≤ h) (hn : ¬IsZOCovered c h)
    (dom : layerW c.F h ≤ c.Δ+(countGe w.b' h-(w.w_star+1-w.a'.length))) :
    2*h ≤ c.D+w.b_star ∧ layerW c.F h ≤ c.Δ+tauAB c.H 0 (h-1)+
      (w.w_star+1-w.a'.length-excessSum w.a') := by
  let C := w.w_star+1-w.a'.length
  let y := countGe w.b' h
  have width : c.Δ < layerW c.F h := Nat.lt_of_not_ge (fun le =>
    hn ⟨0,h-1,Nat.zero_add _,Or.inl rfl,le.trans (Nat.le_add_right ..)⟩)
  have yc : C ≤ y := by
    by_contra! lt
    change layerW c.F h ≤ c.Δ+(y-C) at dom
    rw [Nat.sub_eq_zero_of_le lt.le,Nat.add_zero] at dom
    exact (Nat.not_lt_of_ge dom) width
  have H : layerW c.F h+C ≤ c.Δ+y := by
    change layerW c.F h ≤ c.Δ+(y-C) at dom
    linarith only [dom,Nat.sub_add_cancel yc]
  have hs : w.a'.length ≤ w.w_star := by linarith only [w.hK_card,o.hfitA,Nat.zero_le (excessSum w.a')]
  have es : excessSum w.a' ≤ C := (fitBdry_Ea_lt_c w o.hu1 o.hfitA o.hnotZO).le
  refine ⟨?_,?_⟩
  · apply fitBdry_open_pure_cutoff w hs hh hn
    have id : C+w.a'.length=w.w_star+1 := Nat.sub_add_cancel (hs.trans (Nat.le_succ _))
    have one : 1 ≤ w.a'.length+y := (isValidSeq_length_pos w.ha').trans (Nat.le_add_right ..)
    change layerW c.F h+w.w_star ≤ c.Δ+(w.a'.length+y-1)
    linarith only [H,id,Nat.sub_add_cancel one]
  · have u := fitBdry_U_bound w o.hfitA hh
    change y ≤ 2*C-excessSum w.a'+_ at u
    have es' : excessSum w.a' ≤ 2*C := es.trans (by linarith only [Nat.zero_le C])
    change layerW c.F h ≤ c.Δ+tauAB c.H 0 (h-1)+(C-excessSum w.a')
    linarith only [H,u,Nat.sub_add_cancel es,Nat.sub_add_cancel es']

theorem fitBdry_open_opposite_nonZO_cutoff {c : CaseIICtx} {j k h : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v) (single : c.Ks.length=1)
    (hh : h ∈ Icc 2 c.D) (hn : ¬IsZOCovered c h) : 2*h ≤ c.D := by
  rcases fitBdry_match_opposite_cover top w v o p single hh hn with blue | red
  · simpa only [fitBdry_single_boundary_zero top w single,Nat.add_zero] using
      (pure_cost w o (mem_Icc.mp hh).1 hn blue).1
  · rw [← swap_layerW_F] at red
    have nz : ¬IsZOCovered c.swap h := fun hz => hn ((isZOCovered_swap_iff c h).mp hz)
    change 2*h ≤ c.swap.D
    simpa only [fitBdry_single_boundary_zero top.swap v single,Nat.add_zero] using
      (pure_cost v p (mem_Icc.mp hh).1 nz red).1

/-- The heights requiring a payment use the pure split. All other heights keep
their own zero-offset degree split, including the first trapped height. -/
theorem fitBdry_open_zero_debits {c : CaseIICtx} (cost : ℕ → ℕ)
    (bound : ∀ h ∈ Icc 2 c.D, ¬IsZOCovered c h →
      layerW c.F h ≤ c.Δ+tauAB c.H 0 (h-1)+cost h)
    (paid : (∑ h ∈ Icc 2 c.D, cost h) ≤ c.Bonus+∑ h ∈ Icc 2 c.D, (c.Δ-layerW c.F h)) : c.Goal := by
  let I := Icc 2 c.D
  have spec (h : ℕ) (hi : h ∈ I) : ∃ α β, α+β=h-1 ∧
      (α=0 ∨ β=0 ∨ (Even α ∧ Even β)) ∧ layerW c.F h ≤ c.Δ+tauAB c.H α β+cost h := by
    by_cases zo : IsZOCovered c h
    · obtain ⟨a,b,eq,ok,le⟩ := zo
      exact ⟨a,b,eq,ok,le.trans (Nat.le_add_right ..)⟩
    · exact ⟨0,h-1,Nat.zero_add _,Or.inl rfl,bound h hi zo⟩
  let α := fun h => if hi : h ∈ I then (spec h hi).choose else 0
  let β := fun h => if hi : h ∈ I then (spec h hi).choose_spec.choose else 0
  have rule (h : ℕ) (hi : h ∈ I) : α h+β h=h-1 ∧
      (α h=0 ∨ β h=0 ∨ (Even (α h) ∧ Even (β h))) ∧
      layerW c.F h ≤ c.Δ+tauAB c.H (α h) (β h)+cost h := by
    simpa only [α,β,dif_pos hi] using (spec h hi).choose_spec.choose_spec
  have D : 1 ≤ c.D := (by decide : 1 ≤ 5).trans c.hD5
  have dp := degree_peel_sum_zeroOffset (M := 1) le_rfl D c.hn c.hm c.hS' c.hH_arr c.hIH c.hF'_lt
    α β (fun h hi => ⟨(rule h hi).1,(rule h hi).2.1⟩)
  have low (h : ℕ) (hi : h ∈ Icc 1 1) : layerW c.F h ≤ c.Δ+layerW c.F' h := by
    have eq : h=1 := by simpa only [Icc_self,mem_singleton] using hi
    exact eq ▸ c.h1_untrapped
  apply (fitBdry_dpZ_sum_close D (layerW c.F) (layerW c.F') (fun h => tauAB c.H (α h) (β h))
    dp low ?_).trans c.he_tot
  have adjusted (h : ℕ) (hi : h ∈ I) : layerW c.F h + (c.Δ-layerW c.F h) ≤
      c.Δ+tauAB c.H (α h) (β h)+cost h := by
    by_cases low : layerW c.F h ≤ c.Δ
    · rw [Nat.add_sub_of_le low]
      exact (Nat.le_add_right ..).trans (Nat.le_add_right ..)
    · rw [Nat.sub_eq_zero_of_le (le_of_not_ge low),Nat.add_zero]
      exact (rule h hi).2.2
  have sum := sum_le_sum (s := I) adjusted
  dsimp only [I] at sum
  have card : (Icc 2 c.D).card=c.D-1 := by rw [Nat.card_Icc]; omega
  simp only [sum_add_distrib,sum_const,smul_eq_mul,card] at sum
  have eb : c.need+c.Bonus=c.E_const := Nat.add_sub_of_le ((Nat.le_add_right ..).trans c.hneed)
  change (∑ h ∈ Icc 2 c.D, layerW c.F h)+c.need ≤ (c.D-1)*c.Δ+c.E_const+
    ∑ h ∈ Icc 2 c.D, tauAB c.H (α h) (β h)
  linarith only [sum,paid,eb]

/-- If each fitting list leaves at most one unit of unpaid cost per layer,
one component suffices. Its bonus covers every potentially charged height. -/
theorem fitBdry_open_opposite_unit_close {c : CaseIICtx} {j k : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v) (single : c.Ks.length=1)
    (cw : w.w_star+1-w.a'.length-excessSum w.a' ≤ 1)
    (cv : v.w_star+1-v.a'.length-excessSum v.a' ≤ 1) : c.Goal := by
  obtain ⟨K,hK⟩ := List.length_eq_one_iff.mp single
  have eq : w.K_star=K := by simpa only [hK,List.mem_singleton] using w.hK
  have b := fitBdry_single_boundary_zero top w single
  have b' := fitBdry_single_boundary_zero top.swap v single
  have bd : bdryDef c.G c.D K=0 := eq ▸ b
  have e : c.E_const=c.D/2 := by
    simp only [CaseIICtx.E_const,hK,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,bd,
      Nat.sub_zero,Nat.add_zero]
  have n := c.hneed_bdry
  simp only [hK,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,bd,Nat.add_zero,Nat.max_zero] at n
  let I := Icc 2 (c.D/2)
  let cost := fun h => if h ∈ I then 1 else 0
  apply fitBdry_open_zero_debits cost
  · intro h hh hn
    have useBound (H : 2*h ≤ c.D ∧ layerW c.F h ≤ c.Δ+tauAB c.H 0 (h-1)+1) :
        layerW c.F h ≤ c.Δ+tauAB c.H 0 (h-1)+cost h := by
      have le := (Nat.le_div_iff_mul_le (by decide : 0<2)).mpr ((Nat.mul_comm ..) ▸ H.1)
      have hi : h ∈ I := mem_Icc.mpr ⟨(mem_Icc.mp hh).1,le⟩
      simpa only [cost,if_pos hi] using H.2
    rcases fitBdry_match_opposite_cover top w v o p single hh hn with blue | red
    · obtain ⟨cut,le⟩ := pure_cost w o (mem_Icc.mp hh).1 hn blue
      rw [b,Nat.add_zero] at cut
      exact useBound ⟨cut,le.trans (Nat.add_le_add_left cw _)⟩
    · rw [← swap_layerW_F] at red
      have nz : ¬IsZOCovered c.swap h := fun hz => hn ((isZOCovered_swap_iff c h).mp hz)
      obtain ⟨cut,le⟩ := pure_cost v p (mem_Icc.mp hh).1 nz red
      rw [b',Nat.add_zero] at cut
      rw [swap_layerW_F] at le
      exact useBound ⟨cut,le.trans (Nat.add_le_add_left cv _)⟩
  · apply le_trans _ (Nat.le_add_right c.Bonus _)
    have sub : I ⊆ Icc 2 c.D := fun h hh =>
      mem_Icc.mpr ⟨(mem_Icc.mp hh).1,(mem_Icc.mp hh).2.trans (Nat.div_le_self ..)⟩
    have same : (∑ h ∈ I, cost h)=∑ h ∈ Icc 2 c.D, cost h :=
      sum_subset sub (fun h _ hn => if_neg hn)
    rw [← same]
    have id : (∑ h ∈ I, cost h)=I.card := by
      calc
        _ = ∑ _ ∈ I, 1 := sum_congr rfl (fun h hi => if_pos hi)
        _ = _ := by simp only [sum_const,smul_eq_mul,Nat.mul_one]
    rw [id]
    change (Icc 2 (c.D/2)).card ≤ c.E_const-c.need
    rw [Nat.card_Icc,e]
    generalize c.D/2=t
    omega

end Erdos561
