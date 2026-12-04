module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenHigherAnchor
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenBluePrefix

public section

open Finset

namespace Erdos561

/-- Strict failure of the pure width bound at a non-covered layer is equivalent
to strict failure after subtracting the component reserve. -/
theorem fitBdry_open_mixed_strict {c : CaseIICtx} {h₀ h : ℕ} (w : TrappedWitness c h₀)
    (o : FitBdryOneFitOverflow w) (hn : ¬ IsZOCovered c h)
    (bad : ¬ layerW c.F h+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' h-1)) :
    c.Δ+(countGe w.b' h-(w.w_star+1-w.a'.length)) < layerW c.F h := by
  have hs : w.a'.length ≤ w.w_star := by linarith only [o.hfitA,w.hK_card]
  have hc := Nat.sub_add_cancel (Nat.le_succ_of_le hs)
  have hy := Nat.sub_add_cancel (le_trans (isValidSeq_length_pos w.ha') (Nat.le_add_right w.a'.length (countGe w.b' h)))
  have hW : c.Δ < layerW c.F h := Nat.lt_of_not_ge (fun he =>
    hn ⟨0,h-1,Nat.zero_add _,Or.inl rfl,he.trans (Nat.le_add_right ..)⟩)
  by_cases hp : w.w_star+1-w.a'.length ≤ countGe w.b' h
  · linarith only [Nat.lt_of_not_ge bad,hc,hy,Nat.sub_add_cancel hp]
  · simpa only [Nat.sub_eq_zero_of_le (Nat.le_of_lt (Nat.lt_of_not_ge hp)),Nat.add_zero] using hW

theorem fitBdry_open_mixed_anchor_eq {c : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness c h₀)
    (hu : w.u=1) : layerW c.F h₀+w.w_star=c.Δ+(w.a'.length+countGe w.b' h₀-1) := by
  have hv : w.v=h₀ := by linarith only [w.huv,hu]
  have hW := w.hWh
  change layerW c.F h₀=w.W₁+w.W₂+c.X.card+(countGe w.a' w.u+countGe w.b' w.v-1) at hW
  rw [hu,hv,countGe_one_eq_length w.ha'] at hW
  have hΔ : w.W₁+w.w_star+w.W₂+c.X.card=c.Δ := w.hsumΔ
  linarith only [hW,hΔ]

end Erdos561
