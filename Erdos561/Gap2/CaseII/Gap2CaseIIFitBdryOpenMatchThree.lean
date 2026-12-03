module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenJointBound
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenBudget
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenMatchSkip
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenMixedWindowThree

public section

open Finset

namespace Erdos561

open scoped Classical

/-- The degree-zero/degree-one obstruction pays an omitted pure third layer
and every later pure deficit together, including when all remaining red stars
are single edges. Mixed higher layers use their own degree splits. -/
theorem fitBdry_open_match_three_gap_close {c : CaseIICtx} (top : CaseIITopData c)
    {j : ℕ} (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w)
    (hno : ∀ h ∈ c.T, ¬ IsZOCovered c h → ∀ r : TrappedWitness c h,r.v ≠ 1)
    (hit : gap2Q w.w_star w.b_star 2 < countGe w.b' 2)
    {g : ℕ} (h2 : layerW c.F 2+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' 2-1)+g)
    (hn3 : ¬ IsZOCovered c 3)
    (h3 : layerW c.F 3+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' 3-1))
    (hb : w.b_star+1+3*g ≤ 3*(w.w_star+1-w.a'.length)+3*c.Bonus) : c.Goal := by
  let I := Icc 4 c.D
  let pure := fun h => h ∈ c.T ∧ ¬ IsZOCovered c h ∧
    layerW c.F h+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' h-1)
  let base := fun h => c.Δ+tauAB c.H 0 (h-1)
  let T := I.filter (fun h => pure h ∧ base h < layerW c.F h)
  let debit := fun h => layerW c.F h-base h
  let lim := w.w_star+1-w.a'.length
  have sub : T ⊆ Icc 4 c.D := Finset.filter_subset ..
  have hs1 := isValidSeq_length_pos w.ha'
  have hs : w.a'.length ≤ w.w_star := by linarith only [o.hfitA,w.hK_card,Nat.zero_le (excessSum w.a')]
  have hlim : lim+w.a'.length=w.w_star+1 := Nat.sub_add_cancel (Nat.le_succ_of_le hs)
  have hp (h) (ht : h ∈ T) : pure h ∧ base h < layerW c.F h := (mem_filter.mp ht).2
  have hper (h) (ht : h ∈ T) : lim+debit h+tauAB c.H 0 (h-1) ≤ countGe w.b' h := by
    have hh := hp h ht
    have hd : debit h+base h=layerW c.F h := Nat.sub_add_cancel hh.2.le
    change debit h+(c.Δ+tauAB c.H 0 (h-1))=_ at hd
    linarith only [hlim,hd,hh.1.2.2,Nat.sub_add_cancel (hs1.trans (Nat.le_add_right w.a'.length (countGe w.b' h)))]
  have caps (h) (ht : h ∈ T) : debit h ≤ lim := by
    have hh := (hp h ht).1
    have hh' := fitBdry_open_budget_layer_cost top w hs o.hfitA (sub ht) hh.2.1 hh.2.2
    have hd : debit h ≤ fitBdry_open_budget_cost w h := Nat.sub_le_of_le_add (hh'.trans_eq (Nat.add_comm ..))
    exact hd.trans ((min_le_left ..).trans (Nat.sub_le lim (excessSum w.a')))
  have cap := Finset.sum_le_sum (s := T) caps
  have per := Finset.sum_le_sum (s := T) hper
  simp only [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul] at cap per
  have hn3T : 3 ∉ T := fun ht => (by decide : ¬ (4 ≤ 3)) (mem_Icc.mp (sub ht)).1
  have tail := fitBdry_open_tail_degrees (by decide : 1 ≤ 3) (insert 3 T) (fun h hh => by
    rcases mem_insert.mp hh with rfl | hh
    · exact le_rfl
    · exact (by decide : 3 ≤ 4).trans (mem_Icc.mp (sub hh)).1) w.b'
  rw [sum_insert hn3T] at tail
  have pack := fitBdry_open_budget_pack_three top w hs le_rfl hn3 h3
  have joint := fitBdry_open_joint_bound_at w (U := 1) le_rfl ((countGe_one_eq_length w.ha') ▸ hs1) hit T sub
  rw [countGe_one_eq_length w.ha'] at joint
  have hsum : (∑ h ∈ I,if h ∈ T then debit h else 0) = ∑ h ∈ T,debit h := by
    rw [← Finset.sum_filter]
    congr 1
    ext h
    exact ⟨fun hh => (mem_filter.mp hh).2,fun ht => mem_filter.mpr ⟨sub ht,ht⟩⟩
  apply fitBdry_match_skip (fun h => if h ∈ T then debit h else 0)
  · intro h hh
    by_cases ht : h ∈ T
    · refine ⟨0,h-1,Nat.zero_add _,?_⟩
      rw [if_pos ht]
      exact (Nat.add_sub_of_le (hp h ht).2.le).ge
    simp only [if_neg ht,Nat.add_zero]
    by_cases hq : pure h
    · exact ⟨0,h-1,Nat.zero_add _,le_of_not_gt (fun lt => ht (mem_filter.mpr ⟨hh,hq,lt⟩))⟩
    obtain ⟨α,β,hsum',hle⟩ := fitBdry_open_multi_tail_at w o top.hk0 hno
      (mem_Icc.mpr ⟨(by decide : 2 ≤ 4).trans (mem_Icc.mp hh).1,(mem_Icc.mp hh).2⟩)
    have zero : fitBdryMultiTailCost w h=0 := if_neg hq
    rw [zero,Nat.add_zero] at hle
    exact ⟨α,β,hsum',(Nat.le_add_right ..).trans hle⟩
  · change layerW c.F 2+layerW c.F 3+(∑ h ∈ I,if h ∈ T then debit h else 0) ≤ _
    rw [hsum]
    change w.b_star+1+3*g ≤ 3*lim+3*c.Bonus at hb
    have req2 := Nat.sub_add_cancel (hs1.trans (Nat.le_add_right w.a'.length (countGe w.b' 2)))
    have req3 := Nat.sub_add_cancel (hs1.trans (Nat.le_add_right w.a'.length (countGe w.b' 3)))
    change 3*(w.a'.length+countGe w.b' 2)+(∑ h ∈ T,countGe w.b' h) ≤
      w.K_star.card+w.b_star+3*(tauAB c.H 0 1+1)+(∑ h ∈ T,tauAB c.H 0 (h-1)) at joint
    simp only [Nat.reduceSub] at tail
    linarith only [joint,per,cap,tail,pack,hlim,w.hK_card,h2,h3,req2,req3,hb,
      Nat.zero_le (T.card*lim),Nat.zero_le (∑ h ∈ T,debit h),Nat.zero_le (∑ h ∈ T,tauAB c.H 0 (h-1))]

/-- Exact pure domination at two gives zero gap. -/
theorem fitBdry_open_match_three_close {c : CaseIICtx} (top : CaseIITopData c)
    {j : ℕ} (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w)
    (hno : ∀ h ∈ c.T, ¬ IsZOCovered c h → ∀ r : TrappedWitness c h,r.v ≠ 1)
    (hit : gap2Q w.w_star w.b_star 2 < countGe w.b' 2)
    (h2 : layerW c.F 2+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' 2-1))
    (hn3 : ¬ IsZOCovered c 3)
    (h3 : layerW c.F 3+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' 3-1))
    (hb : w.b_star+1 ≤ 3*(w.w_star+1-w.a'.length)+3*c.Bonus) : c.Goal :=
  fitBdry_open_match_three_gap_close top w o hno hit (g := 0) (h2.trans_eq (Nat.add_zero _).symm)
    hn3 h3 ((Nat.add_zero _).trans_le hb)

/-- At a height-three anchor, the matching case closes whenever blue
singletons fit in the red list and the boundary is covered by the stated
count. The hypotheses impose no restriction on higher mixed layers. -/
theorem fitBdry_open_match_anchor_gap_close {c : CaseIICtx} (top : CaseIITopData c)
    (w : TrappedWitness c 3) (o : FitBdryOneFitOverflow w)
    (hno : ∀ h ∈ c.T, ¬ IsZOCovered c h → ∀ r : TrappedWitness c h,r.v ≠ 1)
    (hit : gap2Q w.w_star w.b_star 2 < countGe w.b' 2)
    (hz : countGe w.a' 2=0) {g : ℕ} (hones : w.b'.length ≤ w.a'.length+countGe w.b' 2+g)
    (hb : w.b_star+1+3*g ≤ 3*(w.w_star+1-w.a'.length)+3*c.Bonus) : c.Goal := by
  apply fitBdry_open_match_three_gap_close (g := g) top w o hno hit _ o.hnotZO
    (fitBdry_open_mixed_anchor_eq w o.hu1).le hb
  by_cases hpos : 1 ≤ layerW c.F 2
  · obtain ⟨U,V,hu,hv,hs,hdom⟩ := fitBdry_k0_UV_le w top.hk0 (by decide : 1 ≤ 2) hpos
    rcases (show U=1 ∧ V=2 ∨ U=2 ∧ V=1 by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rw [countGe_one_eq_length w.ha'] at hdom
      exact hdom.trans (Nat.le_add_right ..)
    · rw [hz,Nat.zero_add,countGe_one_eq_length w.hb'] at hdom
      have hs1 := isValidSeq_length_pos w.ha'
      have hb1 := isValidSeq_length_pos w.hb'
      linarith only [hdom,hones,Nat.sub_add_cancel hb1,
        Nat.sub_add_cancel (hs1.trans (Nat.le_add_right w.a'.length (countGe w.b' 2)))]
  · have hΔ : w.W₁+w.w_star+w.W₂+c.X.card=c.Δ := w.hsumΔ
    rw [Nat.eq_zero_of_not_pos hpos,Nat.zero_add]
    linarith only [hΔ,Nat.zero_le w.W₁,Nat.zero_le w.W₂,Nat.zero_le c.X.card,
      Nat.zero_le (w.a'.length+countGe w.b' 2-1),Nat.zero_le g]

/-- When the blue singleton count is at most the red length, the width gap vanishes. -/
theorem fitBdry_open_match_anchor_close {c : CaseIICtx} (top : CaseIITopData c)
    (w : TrappedWitness c 3) (o : FitBdryOneFitOverflow w)
    (hno : ∀ h ∈ c.T, ¬ IsZOCovered c h → ∀ r : TrappedWitness c h,r.v ≠ 1)
    (hit : gap2Q w.w_star w.b_star 2 < countGe w.b' 2)
    (hz : countGe w.a' 2=0) (hones : w.b'.length ≤ w.a'.length+countGe w.b' 2)
    (hb : w.b_star+1 ≤ 3*(w.w_star+1-w.a'.length)+3*c.Bonus) : c.Goal :=
  fitBdry_open_match_anchor_gap_close top w o hno hit hz (g := 0) (hones.trans_eq (Nat.add_zero _).symm)
    ((Nat.add_zero _).trans_le hb)

end Erdos561
