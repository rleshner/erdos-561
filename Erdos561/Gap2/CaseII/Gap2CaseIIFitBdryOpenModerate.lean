module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenRedVolume
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenWideExtract
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenWideEndpoint

public section

namespace Erdos561

/-- The fitting list's surviving three-stars limit the total weight of the
components assigned to red, independently of the number of those components. -/
theorem fitBdry_open_red_three_mass {c : CaseIICtx} {j : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (x : 1 ≤ countGe w.a' 3) :
    w.W₁+4*countGe w.a' 3+2 ≤ 2*(w.w_star+1-w.a'.length) := by
  obtain ⟨G,A,ha,arr,del,len,retained⟩ := fitBdry_open_wide_red_extraction top w x
  have excess := fitBdry_open_retained_excess w o ha arr del len
  have tall : 2*countGe A 3 ≤ excessSum A := mul_countGe_le_excessSum ha (by decide : 2 ≤ 3)
  linarith only [retained,tall,excess]

/-- For a moderate height-two count, a genuine surviving wide split forces
more red weight than the original anchor can accommodate. -/
theorem fitBdry_open_moderate_close {c : CaseIICtx} (top : CaseIITopData c) {j : ℕ}
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w)
    (hno : ∀ h ∈ c.T, ¬IsZOCovered c h → ∀ r : TrappedWitness c h, r.v ≠ 1)
    (big : 2*w.w_star+4 < 3*countGe w.b' 2) (hit : gap2Q w.w_star w.b_star 2 < countGe w.b' 2)
    (hw : countGe w.b' 2 ≤ w.w_star+1) (dom : w.w_star+2 ≤ countGe w.a' 3+countGe w.b' 2)
    (wide : FitBdryMixedWide w) : c.Goal := by
  obtain done | residual := fitBdry_open_wide_endpoint_or top w o hno big hit hw dom wide
  · exact done
  let r := Classical.choice residual
  have x : 1 ≤ countGe w.a' 3 := by linarith only [dom,hw]
  have mass := fitBdry_open_red_three_mass top w o x
  have short := fitBdry_open_mass_shortfall top w o big
    (by linarith only [mass,Nat.zero_le (countGe w.a' 3)])
  have large := r.only.components r.blueHigh
  exfalso
  linarith only [short,large,Nat.zero_le (w.W₂+c.X.card)]

end Erdos561
