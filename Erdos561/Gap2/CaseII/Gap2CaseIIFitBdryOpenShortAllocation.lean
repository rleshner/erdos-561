module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenSignedCaps

public section
open Finset SimpleGraph
open scoped Classical
namespace Erdos561

lemma fitBdry_raw_end_residual {c : CaseIICtx} {j h : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (raw : fitBdry_source_end c h) :
    layerW c.F h+w.w_star≤c.Δ+(w.a'.length+countGe w.b' h-1) := by
  have endp := fitBdry_raw_end_upper top w raw
  have mass := w.hsumΔ
  change w.W₁+w.w_star+w.W₂+c.X.card=c.Δ at mass
  have a : w.a.length≤w.W₁+w.a'.length := by change _≤w.W₁+(w.a.drop w.W₁).length; rw [List.length_drop]; omega
  have b : countGe w.b h≤w.W₂+c.X.card+countGe w.b' h := by
    change _≤w.W₂+c.X.card+countGe (w.b.drop (w.W₂+c.X.card)) h
    rw [ns_countGe_drop_antitone w.hb.2.2]; omega
  omega


end Erdos561
