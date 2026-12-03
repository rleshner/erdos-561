module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenMixedWindowTail
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenMultiFour

public section

open Finset

namespace Erdos561

/-- The `(2,2)` slice at height three pays every high mixed and pure blue layer
whenever the blue count at two is at most `w*+1`. -/
theorem fitBdry_open_mixed_three_donor {c : CaseIICtx} (top : CaseIITopData c) {h₀ : ℕ}
    (w : TrappedWitness c h₀) (o : FitBdryOneFitOverflow w)
    (hno : ∀ h ∈ c.T, ¬ IsZOCovered c h → ∀ r : TrappedWitness c h, r.v ≠ 1)
    (big : 2*w.w_star+4 < 3*countGe w.b' 2) (hit : gap2Q w.w_star w.b_star 2 < countGe w.b' 2)
    (hx : 1 ≤ countGe w.a' 2) (hy : countGe w.b' 2 ≤ w.w_star+1)
    (h3 : layerW c.F 3+w.w_star ≤ c.Δ+(countGe w.a' 2+countGe w.b' 2-1)) : c.Goal := by
  have hE : countGe w.a' 2 ≤ excessSum w.a' := by
    simpa only [Nat.reduceSub,Nat.one_mul] using mul_countGe_le_excessSum w.ha' (by decide : 2 ≤ 2)
  have h43 : layerW c.F 4 ≤ layerW c.F 3 := layerW_shiftFam_antitone c.hn c.hm c.hS (by decide) (by decide)
  have h4 : layerW c.F 4 ≤ c.Δ+excessSum w.a' := by
    linarith only [h43,h3,hE,hy,Nat.sub_add_cancel (le_trans hx (Nat.le_add_right _ (countGe w.b' 2)))]
  have pay := fitBdry_open_mixed_tail_third top w o big h4
  have hz := fitBdry_y2_gt_q2_ZO2 top w hno hit
  obtain ⟨a,b,hab,_,hcov⟩ := hz
  have h2 : layerW c.F 2 ≤ c.Δ+tauAB c.H 0 1 := by
    rcases (show a=0 ∧ b=1 ∨ a=1 ∧ b=0 by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hcov
    · rwa [tauAB_comm c.H 1 0] at hcov
  apply fitBdry_open_multi_four_paid w top o hno (S₂ := 0) h2 (fitBdry_budget_component_surplus top w hit hx h3)
  linarith only [pay,c.hBonus_pos,Nat.zero_le (∑ h ∈ Icc 5 c.D, (c.Δ-layerW c.F h))]

end Erdos561
