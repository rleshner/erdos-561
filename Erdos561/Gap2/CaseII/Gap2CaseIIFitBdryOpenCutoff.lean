module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenMultiFour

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

end Erdos561
