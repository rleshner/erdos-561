module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenMatchCounts

public section

open Finset
open scoped Classical

namespace Erdos561

private theorem pure_cutoff {c : CaseIICtx} {j h : ℕ} (w : TrappedWitness c j)
    (o : FitBdryOneFitOverflow w) (hh : 2 ≤ h) (hn : ¬IsZOCovered c h)
    (dom : layerW c.F h ≤ c.Δ+(countGe w.b' h-(w.w_star+1-w.a'.length))) :
    2*h ≤ c.D+w.b_star := by
  have short : w.a'.length ≤ w.w_star := by have := w.hK_card; have := o.hfitA; omega
  apply fitBdry_open_pure_cutoff w short hh hn
  have wide : c.Δ < layerW c.F h := Nat.lt_of_not_ge (fun le =>
    hn ⟨0,h-1,Nat.zero_add _,Or.inl rfl,le.trans (Nat.le_add_right ..)⟩)
  omega

theorem fitBdry_open_opposite_nonZO_cutoff {c : CaseIICtx} {j k h : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v) (single : c.Ks.length=1)
    (hh : h ∈ Icc 2 c.D) (hn : ¬IsZOCovered c h) : 2*h ≤ c.D := by
  rcases fitBdry_match_opposite_cover top w v o p single hh hn with blue | red
  · simpa only [fitBdry_single_boundary_zero top w single,Nat.add_zero] using
      pure_cutoff w o (mem_Icc.mp hh).1 hn blue
  · rw [← swap_layerW_F] at red
    have nz : ¬IsZOCovered c.swap h := fun hz => hn ((isZOCovered_swap_iff c h).mp hz)
    change 2*h ≤ c.swap.D
    simpa only [fitBdry_single_boundary_zero top.swap v single,Nat.add_zero] using
      pure_cutoff v p (mem_Icc.mp hh).1 nz red

end Erdos561
