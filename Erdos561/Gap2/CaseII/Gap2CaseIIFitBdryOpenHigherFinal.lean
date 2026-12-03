module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenMixedWindow

public section

open Finset

namespace Erdos561

/-- A blue trigger strictly above height two suffices when height two does not trigger. -/
theorem fitBdry_open_higher_close {c : CaseIICtx} (top : CaseIITopData c) {h₀ h₁ : ℕ}
    (w : TrappedWitness c h₀) (o : FitBdryOneFitOverflow w) (v : FitBdryViolatingSlice w h₁)
    (hno : ∀ h ∈ c.T, ¬ IsZOCovered c h → ∀ r : TrappedWitness c h, r.v ≠ 1)
    (hy2 : countGe w.b' 2 ≤ gap2Q w.w_star w.b_star 2)
    (trigger : ∃ j ∈ Icc 2 c.D, gap2Q w.w_star w.b_star j < countGe w.b' j) : c.Goal := by
  obtain ⟨j,hj,hit⟩ := trigger
  have hne : 2 ≠ j := fun eq => (Nat.not_lt.mpr hy2) (eq.symm ▸ hit)
  exact fitBdry_open_mixed_higher_close_of_cap top w o v hno (fitBdry_open_nine_le top w hy2)
    ⟨j,mem_Icc.mpr ⟨lt_of_le_of_ne (mem_Icc.mp hj).1 hne,(mem_Icc.mp hj).2⟩,hit⟩

end Erdos561
