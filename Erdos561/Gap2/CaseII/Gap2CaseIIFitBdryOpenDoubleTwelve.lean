module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenTerminalTwelve
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenTerminalThirteen
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenTerminalFourteen
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenSixTerminal

/-! # Opposite overflows in degrees twelve and higher -/

public section

open Finset SimpleGraph
open scoped Classical

set_option maxHeartbeats 2000000

namespace Erdos561

/-- Opposite fitting-boundary overflows close whenever two components are present
and the maximum degree is at least twelve. -/
theorem fitBdry_double_twelve {c : CaseIICtx} {j k : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v)
    (two : 2 ≤ c.Ks.length) (large : 12 ≤ c.D) : c.Goal := by
  by_cases high : 19 ≤ c.D
  · exact FitBdryDegreeBounds.double_nineteen top w v o p two high
  by_cases mid : 14 ≤ c.D
  · exact FitBdryDegreeBounds.multi_fourteen top w v o p two mid (by omega)
  by_cases twelve : c.D = 12
  · exact FitBdryDegreeBounds.multi_12 top w v o p two twelve
  exact FitBdryDegreeBounds.multi_13 top w v o p two (by omega)

end Erdos561
