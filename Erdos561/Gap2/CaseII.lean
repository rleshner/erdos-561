module

public import Erdos561.Gap2.CaseII.FitBdry
public import Erdos561.Gap2.CaseII.NoTrig
public import Erdos561.Gap2.CaseII.Triggered

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-- **Gap 2 Case II Master Closure (`gap2_caseII_close`)**:
Closes `ctx.Goal` (`(∑ h ∈ Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤ ctx.G.edgeSet.ncard`)
by checking the total extraction cost and a degree cut before the trapped-layer branches. -/
theorem gap2_caseII_close (ctx : CaseIICtx) (htop : CaseIITopData ctx) : ctx.Goal := by
  by_cases reserve : HasComponentReserve ctx.G ctx.D ctx.need ctx.Ks
  · exact htop.goal_iff.mpr (shiftFam_close_of_reserved_components (by have := ctx.hD5; omega)
      ctx.hdegG ctx.hn ctx.hm ctx.hS ctx.hG htop.hell (htop.hL_eq ▸ ctx.hIH) ctx.hnd ctx.hdisj
      (fun K hK => (ctx.hcomp K hK).toOddDegDComp) (htop.hneed_eq ▸ reserve))
  by_cases paid : targetLFam ctx.F ≤ ctx.D * ctx.Δ + ctx.E_const + targetLFam ctx.F'
  · exact caseII_close_of_extraction_cost ctx htop paid
  by_cases sub : ctx.HasComponentCut
  · exact caseII_close_of_component_cut ctx htop sub
  by_cases cut : ctx.HasDegreeCut
  · exact caseII_close_of_degree_cut ctx htop cut
  by_cases fit : ctx.HasFittingWitness ∨ ctx.swap.HasFittingWitness
  · exact fit.elim (caseII_close_of_fitting_witness htop)
      (fun other => ctx.swap_goal_iff.mp (caseII_close_of_fitting_witness htop.swap other))
  by_cases hFB : HasFitBdry ctx
  · exact caseII_fitBdry_close ctx htop hFB
  · set h_min := ctx.T.min' ctx.hT_ne
    have hh_min_mem : h_min ∈ ctx.T := Finset.min'_mem ctx.T ctx.hT_ne
    have hh_min_Icc : h_min ∈ Finset.Icc 2 ctx.D := (mem_trappedLayers_iff.mp hh_min_mem).1
    have hh_min2 : 2 ≤ h_min := (Finset.mem_Icc.mp hh_min_Icc).1
    have hh_minD : h_min ≤ ctx.D := (Finset.mem_Icc.mp hh_min_Icc).2
    set M := h_min - 1
    have hM1 : 1 ≤ M := by omega
    have hMD : M ≤ ctx.D := by omega
    have hM_add1 : M + 1 = h_min := by omega
    have hlow : ∀ h ∈ Finset.Icc 1 M, layerW ctx.F h ≤ ctx.Δ + layerW ctx.F' h := fun h hh =>
      untrapped_below_min_T ctx (Finset.mem_Icc.mp hh).1
        (by have := (Finset.mem_Icc.mp hh).2; omega)
    by_cases hC1 : ∀ h ∈ Finset.Icc h_min ctx.D, IsZOCovered ctx h
    · exact trig_close_C1 ctx hM1 hMD hlow (by rwa [hM_add1])
    · by_cases hallNT : ∀ h ∈ ctx.T, ¬ IsZOCovered ctx h → ∃ w : TrappedWitness ctx h, IsNoTrigBounded w
      · exact caseII_noTrig_close ctx htop hFB hC1 hallNT
      · push Not at hallNT
        exact caseII_triggered_close ctx htop hFB hC1 hallNT

end Erdos561
