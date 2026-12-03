module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenMultiTail
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenBudgetComponents
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenAnchor

public section

open Finset
open scoped Classical

namespace Erdos561

/-- With layer four at most `Δ + Eₐ`, one third of the component pays both the
layer and the losses from all the pure blue layers above it. -/
theorem fitBdry_open_mixed_tail_third {c : CaseIICtx} (top : CaseIITopData c) {h₀ : ℕ}
    (w : TrappedWitness c h₀) (o : FitBdryOneFitOverflow w)
    (big : 2*w.w_star+4 < 3*countGe w.b' 2)
    (h4 : layerW c.F 4 ≤ c.Δ+excessSum w.a') :
    layerW c.F 4 + (∑ h ∈ Icc 5 c.D, fitBdryMultiTailCost w h) ≤ c.Δ + fitBdry_budget_component_credit w := by
  classical
  let e := excessSum w.a'
  let k := w.w_star+1-w.a'.length
  have hs : w.a'.length ≤ w.w_star := by linarith only [o.hfitA,w.hK_card]
  have hk : k+w.a'.length=w.w_star+1 := Nat.sub_add_cancel (Nat.le_succ_of_le hs)
  have he : e < k := fitBdry_Ea_lt_c w o.hu1 o.hfitA o.hnotZO
  have hs1 := isValidSeq_length_pos w.ha'
  have cred := fitBdry_budget_third top w
  let I := Icc 5 c.D
  let T := I.filter (fun h => 0 < fitBdryMultiTailCost w h)
  have hsub : T ⊆ I := filter_subset ..
  have hsub4 : T ⊆ Icc 4 c.D := fun h hh =>
    mem_Icc.mpr ⟨le_trans (by decide) (mem_Icc.mp (hsub hh)).1,(mem_Icc.mp (hsub hh)).2⟩
  have sumEq : (∑ h ∈ I, fitBdryMultiTailCost w h) = ∑ h ∈ T, fitBdryMultiTailCost w h :=
    (sum_subset hsub (fun h hi hn => Nat.eq_zero_of_not_pos (fun hp => hn (mem_filter.mpr ⟨hi,hp⟩)))).symm
  change layerW c.F 4 + (∑ h ∈ I, fitBdryMultiTailCost w h) ≤ _
  rw [sumEq]
  by_cases hne : T.Nonempty
  · have should (h : ℕ) (hh : h ∈ T) : h ∈ c.T ∧ ¬IsZOCovered c h ∧
        layerW c.F h+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' h-1) := by
      have hp := (mem_filter.mp hh).2
      by_contra hbad
      simp only [fitBdryMultiTailCost, if_neg hbad,Nat.lt_irrefl] at hp
    have hW (h : ℕ) (hh : h ∈ T) : c.Δ < layerW c.F h := Nat.lt_of_not_ge (fun hbase =>
      (should h hh).2.1 ⟨0,h-1,Nat.zero_add _,Or.inl rfl,hbase.trans (Nat.le_add_right ..)⟩)
    have low (h : ℕ) (hh : h ∈ T) : e+2*fitBdryMultiTailCost w h ≤ countGe w.b' h := by
      have hp := should h hh
      have hsum := Nat.sub_add_cancel (le_trans hs1 (Nat.le_add_right w.a'.length (countGe w.b' h)))
      have h₁ : fitBdryMultiTailCost w h ≤ k-e := by rw [fitBdryMultiTailCost,if_pos hp]; exact min_le_left ..
      have h₂ : fitBdryMultiTailCost w h ≤ layerW c.F h-c.Δ := by rw [fitBdryMultiTailCost,if_pos hp]; exact min_le_right ..
      linarith only [h₁,h₂,hk,Nat.sub_add_cancel he.le,Nat.sub_add_cancel (hW h hh).le,hsum,hp.2.2]
    have up (h : ℕ) (hh : h ∈ T) : fitBdryMultiTailCost w h ≤ e := by
      have hm : layerW c.F h ≤ layerW c.F 4 := layerW_shiftFam_antitone c.hn c.hm c.hS (by decide : 1 ≤ 4) (mem_Icc.mp (hsub4 hh)).1
      have h₂ : fitBdryMultiTailCost w h ≤ layerW c.F h-c.Δ := by
        rw [fitBdryMultiTailCost,if_pos (should h hh)]; exact min_le_right ..
      change layerW c.F 4 ≤ c.Δ+e at h4
      linarith only [h₂,Nat.sub_add_cancel (hW h hh).le,hm,h4]
    have sumL := sum_le_sum low
    simp only [sum_add_distrib,sum_const,smul_eq_mul,← Finset.mul_sum] at sumL
    have sumE := sum_le_sum up
    simp only [sum_const,smul_eq_mul] at sumE
    let r := T.min' hne
    have hr : r ∈ T := T.min'_mem hne
    have hr4 := (mem_Icc.mp (hsub4 hr)).1
    have hy : e+1 ≤ countGe w.b' r := by linarith only [low r hr,(mem_filter.mp hr).2]
    have hr3 : 3 ≤ r-1 := by omega
    have hreserve := Nat.mul_le_mul hr3 hy
    have hsum := fitBdry_open_budget_sum top w hs T hsub4 hne (fun h hh => (should h hh).2.1)
      (fun h hh => (should h hh).2.2)
    change (r-1)*countGe w.b' r + _ ≤ _ at hsum
    change layerW c.F 4 ≤ c.Δ+e at h4
    linarith only [h4,hreserve,hsum,sumL,sumE,cred]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne,Finset.sum_empty,Nat.add_zero]
    obtain ⟨h3,hpack,_,_⟩ := fitBdry_open_anchor_large top w o big
    have hv : w.v=h₀ := by linarith only [w.huv,o.hu1]
    have hA : layerW c.F' h₀+w.w_star < countGe w.a' w.u+countGe w.b' w.v-1 := w.hW'_lt
    rw [o.hu1,hv,countGe_one_eq_length w.ha'] at hA
    have hE : e+1 ≤ countGe w.b' h₀ := by
      linarith only [hA,Nat.sub_le (w.a'.length+countGe w.b' h₀) 1,hk,he,Nat.zero_le (layerW c.F' h₀)]
    have hthree := (Nat.mul_le_mul_right (countGe w.b' h₀) h3).trans hpack
    change layerW c.F 4 ≤ c.Δ+e at h4
    linarith only [hE,hthree,h4,cred]

end Erdos561
