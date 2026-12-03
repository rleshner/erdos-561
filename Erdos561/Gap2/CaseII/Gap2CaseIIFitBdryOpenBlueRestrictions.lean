module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenMatchThree
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenMatchCounts
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenWideFirst
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenRobustCopy

public section

open Finset SimpleGraph

namespace Erdos561

structure FitBdryOpenBlueRestrictions {c : CaseIICtx} {j : ℕ} (w : TrappedWitness c j) : Prop where
  cutoff : 2*j ≤ c.D+w.b_star
  copy : ∀ A : Finset (Fin c.N), A.card ≤ w.w_star+1-w.a'.length →
    (starForestL w.a').IsContained (inducedOn c.G (w.K_star \ A))
  ones : w.W₁ ≤ (j-1)*(w.W₂+c.X.card)+4 →
    w.w_star+8+countGe w.a' 2+3*(w.W₂+c.X.card) ≤ w.b'.length-countGe w.b' 2
  third : ¬IsZOCovered c 3 →
    layerW c.F 3+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' 3-1) →
    let g := layerW c.F 2+w.w_star-(c.Δ+(w.a'.length+countGe w.b' 2-1))
    3*(w.w_star+1-w.a'.length)+3*c.Bonus < w.b_star+1+3*g
  firstMixed : countGe w.b' 2 ≤ w.w_star+1 → ∀ s ∈ Icc 4 c.D, ¬IsZOCovered c s →
    (∀ h ∈ Icc 4 (s-1), IsZOCovered c h) →
    c.Δ+(w.a'.length+countGe w.b' s-1) < layerW c.F s+w.w_star

theorem fitBdry_open_blue_restrict {c : CaseIICtx} (top : CaseIITopData c) {j : ℕ}
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w)
    (hno : ∀ h ∈ c.T, ¬IsZOCovered c h → ∀ r : TrappedWitness c h, r.v ≠ 1)
    (hit : gap2Q w.w_star w.b_star 2 < countGe w.b' 2)
    (big : 2*w.w_star+4 < 3*countGe w.b' 2) (hj : 3 ≤ j)
    (dom : w.w_star+2 ≤ countGe w.a' 3+countGe w.b' 2) (packs : countGe w.a' 2+2 ≤ countGe w.b' j)
    (wide : countGe w.b' 2 ≤ w.w_star+1 → FitBdryMixedWide w) :
    c.Goal ∨ FitBdryOpenBlueRestrictions w := by
  classical
  by_cases done : c.Goal
  · exact Or.inl done
  right
  refine ⟨fitBdry_open_anchor_cutoff w top o,fitBdry_open_robust_copy top w o,
    fitBdry_match_counts_many_ones top w o hj dom packs,?_,?_⟩
  · intro hn pure
    apply Nat.lt_of_not_ge
    intro paid
    apply done (fitBdry_open_match_three_gap_close top w o hno hit ?_ hn pure paid)
    let x := layerW c.F 2+w.w_star
    let y := c.Δ+(w.a'.length+countGe w.b' 2-1)
    change x ≤ y+(x-y)
    by_cases le : y ≤ x
    · exact (Nat.add_sub_of_le le).ge
    · exact (le_of_not_ge le).trans (Nat.le_add_right ..)
  · intro hw s hs hn hmid
    exact Nat.lt_of_not_ge (fun pure => done (fitBdry_open_wide_first_pure_close top w o hno big hit hw
      (wide hw) (mem_Icc.mp hs).1 (mem_Icc.mp hs).2 hn hmid pure))

end Erdos561
