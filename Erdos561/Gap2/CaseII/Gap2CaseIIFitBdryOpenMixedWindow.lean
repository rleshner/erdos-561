module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenMixedWindowUnique

public section

open Finset

namespace Erdos561

/-- Below the uniform ninths bound, a trigger at height three or higher closes
the branch even when height two also triggers. -/
theorem fitBdry_open_mixed_higher_close_of_cap {c : CaseIICtx} (top : CaseIITopData c) {h₀ h₁ : ℕ}
    (w : TrappedWitness c h₀) (o : FitBdryOneFitOverflow w) (v : FitBdryViolatingSlice w h₁)
    (hno : ∀ h ∈ c.T, ¬ IsZOCovered c h → ∀ r : TrappedWitness c h, r.v ≠ 1)
    (cap : 9*countGe w.b' 2 ≤ 8*w.w_star+2)
    (trigger : ∃ j ∈ Icc 3 c.D, gap2Q w.w_star w.b_star j < countGe w.b' j) : c.Goal := by
  by_cases small : 3*countGe w.b' 2 ≤ 2*w.w_star+4
  · exact fitBdry_open_small_close top w o v hno small
  have big := Nat.lt_of_not_ge small
  obtain ⟨J,u,_⟩ := fitBdry_open_higher_unique_of_cap top w o hno cap big trigger v.hh v.hnotZO v.hgt
  exact fitBdry_open_mixed_unique_close top w o big (by linarith only [cap]) u

end Erdos561
