module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenOppositePay

public section

open Finset
open scoped Classical

namespace Erdos561

/-- A pure non-covered layer must occur below the maximum-cut threshold. -/
theorem fitBdry_open_pure_cutoff {c : CaseIICtx} {j h : ℕ} (w : TrappedWitness c j)
    (hs : w.a'.length ≤ w.w_star) (hh : 2 ≤ h) (hn : ¬ IsZOCovered c h)
    (pure : layerW c.F h+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' h-1)) :
    2*h ≤ c.D+w.b_star := by
  by_contra! high
  have cap := fitBdry_maxcut_bound w hs hh high
  have width := (fitBdry_open_multi_anchor_bound w hs hn pure).1
  exact hn ⟨0,h-1,Nat.zero_add _,Or.inl rfl,by linarith only [width,cap]⟩

theorem fitBdry_open_anchor_cutoff {c : CaseIICtx} {j : ℕ} (w : TrappedWitness c j)
    (top : CaseIITopData c) (o : FitBdryOneFitOverflow w) : 2*j ≤ c.D+w.b_star := by
  have hs : w.a'.length ≤ w.w_star := by linarith only [o.hfitA,w.hK_card,Nat.zero_le (excessSum w.a')]
  have hf := fitBdry_open_multi_compare_witness w w top.hk0
  have hv : w.v=j := by linarith only [w.huv,o.hu1]
  rw [o.hu1,hv,countGe_one_eq_length w.ha'] at hf
  exact fitBdry_open_pure_cutoff w hs w.hh_bounds.1 o.hnotZO hf

private lemma tail_cost_upper {c : CaseIICtx} {j h : ℕ} (w : TrappedWitness c j) :
    fitBdryMultiTailCost w h ≤ w.w_star+1-w.a'.length-excessSum w.a' := by
  unfold fitBdryMultiTailCost
  split_ifs
  · exact min_le_left ..
  · exact Nat.zero_le _

private lemma tail_cost_zero {c : CaseIICtx} {j h : ℕ} (w : TrappedWitness c j)
    (o : FitBdryOneFitOverflow w) (hh : 2 ≤ h) (high : c.D+w.b_star < 2*h) :
    fitBdryMultiTailCost w h=0 := by
  unfold fitBdryMultiTailCost
  apply if_neg
  rintro ⟨_,hn,pure⟩
  have hs : w.a'.length ≤ w.w_star := by linarith only [o.hfitA,w.hK_card,Nat.zero_le (excessSum w.a')]
  exact (Nat.not_le_of_lt high) (fitBdry_open_pure_cutoff w hs hh hn pure)

/-- Only heights up to the larger maximum-cut threshold can contribute to the
combined deficit, and at each height at most one color needs to be paid. -/
theorem fitBdry_open_opposite_cutoff_close {c : CaseIICtx} (top : CaseIITopData c) {j k : ℕ}
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v)
    (pay : let m := c.T.min' c.hT_ne
      let upper := (c.D+max w.b_star v.b_star)/2
      let cap := max (w.w_star+1-w.a'.length-excessSum w.a') (v.w_star+1-v.a'.length-excessSum v.a')
      layerW c.F m+(upper-m)*cap ≤ c.Δ+c.Bonus+(∑ h ∈ Icc (m+1) c.D, (c.Δ-layerW c.F h))) : c.Goal := by
  apply fitBdry_open_opposite_close top w v o p
  let m := c.T.min' c.hT_ne
  let upper := (c.D+max w.b_star v.b_star)/2
  let cap := max (w.w_star+1-w.a'.length-excessSum w.a') (v.w_star+1-v.a'.length-excessSum v.a')
  let cost := fun h => max (fitBdryMultiTailCost w h) (fitBdryMultiTailCost v h)
  let I := Icc (m+1) c.D
  let P := I.filter (fun h => h ≤ upper)
  have hm2 : 2 ≤ m := (mem_Icc.mp (mem_trappedLayers_iff.mp (c.T.min'_mem c.hT_ne)).1).1
  have eq : (∑ h ∈ P, cost h) = ∑ h ∈ I, cost h := by
    apply sum_subset (filter_subset ..)
    intro h hh hn
    have above : upper<h := Nat.lt_of_not_ge (fun lo => hn (mem_filter.mpr ⟨hh,lo⟩))
    have gt : c.D+max w.b_star v.b_star < 2*h :=
      (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mp above |>.trans_eq (Nat.mul_comm ..)
    have hh2 : 2 ≤ h := hm2.trans ((Nat.le_succ _).trans (mem_Icc.mp hh).1)
    have a := tail_cost_zero w o hh2 ((Nat.add_le_add_left (le_max_left ..) c.D).trans_lt gt)
    have b := tail_cost_zero v p hh2 ((Nat.add_le_add_left (le_max_right ..) c.D).trans_lt gt)
    simp only [cost,a,b,max_self]
  have card : P.card ≤ upper-m := by
    have sub : P ⊆ Icc (m+1) upper := fun h hh =>
      mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hh).1).1,(mem_filter.mp hh).2⟩
    simpa only [Nat.card_Icc,Nat.add_sub_add_right] using card_le_card sub
  have hsum : (∑ h ∈ I, cost h) ≤ (upper-m)*cap := by
    rw [← eq]
    calc
      _ ≤ ∑ _ ∈ P, cap := sum_le_sum (fun h _ => max_le_max (tail_cost_upper w) (tail_cost_upper v))
      _ = P.card*cap := by simp only [sum_const,smul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right cap card
  change layerW c.F m+(∑ h ∈ I, cost h) ≤ _
  exact (Nat.add_le_add_left hsum _).trans pay

end Erdos561
