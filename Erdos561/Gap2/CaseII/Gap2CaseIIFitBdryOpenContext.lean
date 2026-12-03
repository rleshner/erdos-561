module

public import Erdos561.Gap2.CaseII.Gap2CaseIITrigCore

public section

open Finset

namespace Erdos561

structure FitBdryOneFitOverflow {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀) : Prop where
  hu1 : w.u = 1
  hfitA : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card
  hnotZO : ¬ IsZOCovered ctx h₀
  hK_max : ∀ K ∈ ctx.Ks, K.card ≤ w.K_star.card
  hb_notfit : w.K_star.card < 2 * w.b'.length + excessSum w.b'
  ht_gt : w.w_star + 1 ≤ w.b'.length

/-- A non-ZO layer which exceeds the single-slice bound, with a slice that dominates it. -/
structure FitBdryViolatingSlice {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀) (h : ℕ) where
  U : ℕ
  V : ℕ
  hh : h ∈ Icc 2 ctx.D
  hnotZO : ¬ IsZOCovered ctx h
  hgt : ctx.Δ + (countGe w.b' h - (w.w_star + 1 - w.a'.length)) < layerW ctx.F h
  hU : 2 ≤ U
  hV : 1 ≤ V
  hsum : U + V = h + 1
  hbound : layerW ctx.F h + w.w_star ≤ ctx.Δ + (countGe w.a' U + countGe w.b' V - 1)
  hend : V = 1 → countGe w.a' h = 0

end Erdos561
