module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenD1

public section

namespace Erdos561

/-- The callback form of the large-boundary, untriggered one-fit theorem. -/
theorem fitBdry_sub1_close (S : Sub1Ctx) {h₁ : ℕ}
    (hh₁ : h₁ ∈ Finset.Icc 3 S.ctx.D) (hnotZO₁ : ¬ IsZOCovered S.ctx h₁)
    (hgt₁ : S.ctx.Δ + (countGe S.w.b' h₁ - (S.w.w_star + 1 - S.w.a'.length)) < layerW S.ctx.F h₁)
    (hzo23_open : IsZOCovered S.ctx 2 → IsZOCovered S.ctx 3 →
      S.w.b_star < 2 * (S.w.a'.length - 1) → S.ctx.Goal) :
    S.ctx.Goal :=
  Function.const _ (fitBdry_sub1_close_open S hh₁ hnotZO₁ hgt₁) hzo23_open

end Erdos561
