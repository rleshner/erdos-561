module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOneFitU2GtRem

public section

open Finset

namespace Erdos561

private lemma higher_single_bound {f d w s y : ℕ} (hs : s ≤ w) (hp : 1 ≤ s)
    (hle : f + w ≤ d + (s + y - 1)) : f ≤ d + (y - (w + 1 - s)) := by
  let c := w + 1 - s
  have hcs : c + s = w + 1 := Nat.sub_add_cancel (by linarith only [hs])
  have hy : 1 ≤ s + y := by linarith only [hp]
  have hlin : f + c ≤ d + y := by linarith only [hle, hcs, Nat.sub_add_cancel hy]
  change f ≤ d + (y - c)
  by_cases hc : c ≤ y
  · linarith only [hlin, Nat.sub_add_cancel hc]
  · linarith only [hlin, Nat.lt_of_not_ge hc, Nat.zero_le (y - c)]

private lemma higher_multi_pos {f d w x y : ℕ}
    (hpos : d < f) (hle : f + w ≤ d + (x + y - 1)) : w + 2 ≤ x + y := by omega

lemma fitBdry_open_higher_counts {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hu : w.u = 1) (hfit : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card)
    (hzo : ¬ IsZOCovered ctx h₀) :
    w.a'.length + countGe w.a' 2 ≤ w.w_star ∧ 2 * countGe w.a' 2 ≤ w.w_star ∧
      3 * countGe w.a' 3 ≤ w.w_star := by
  have hs : w.a'.length ≤ w.w_star := by linarith only [hfit, w.hK_card]
  have hEa := fitBdry_Ea_lt_c w hu hfit hzo
  have hsc := Nat.sub_add_cancel (show w.a'.length ≤ w.w_star + 1 by linarith only [hs])
  have hbudget : w.a'.length + excessSum w.a' ≤ w.w_star := by linarith only [hEa, hsc]
  have hc (i : ℕ) (hi : 1 ≤ i) : countGe w.a' i ≤ w.a'.length := by
    rw [← countGe_one_eq_length w.ha']
    exact countGe_antitone_nat _ hi
  have he2 := mul_countGe_le_excessSum w.ha' (by decide : 2 ≤ 2)
  have he3 := mul_countGe_le_excessSum w.ha' (by decide : 2 ≤ 3)
  change 1 * countGe w.a' 2 ≤ excessSum w.a' at he2
  change 2 * countGe w.a' 3 ≤ excessSum w.a' at he3
  exact ⟨by linarith only [he2, hbudget], by linarith only [he2, hc 2 (by decide), hbudget],
    by linarith only [he3, hc 3 (by decide), hbudget]⟩

/-- A ZO predecessor of a non-ZO violating successor, with the forced blue count at the predecessor. -/
abbrev FitBdryHigherPred {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀) : Prop :=
  ∃ V ∈ Icc 3 ctx.D, V + 1 ≤ ctx.D ∧ IsZOCovered ctx V ∧ ¬ IsZOCovered ctx (V + 1) ∧
    ctx.Δ + (countGe w.b' (V + 1) - (w.w_star + 1 - w.a'.length)) < layerW ctx.F (V + 1) ∧
    w.w_star + 2 ≤ countGe w.a' 2 + countGe w.b' V ∧
    w.a'.length + countGe w.b' (V + 1) < countGe w.a' 2 + countGe w.b' V ∧
    layerW ctx.F (V + 1) + w.w_star ≤ ctx.Δ + (countGe w.a' 2 + countGe w.b' V - 1) ∧
    (gap2Q w.w_star w.b_star V < countGe w.b' V ∨ V ≤ 4 ∧ 7 ≤ w.b_star)

private lemma higher_pred_trigger {w b V x y : ℕ} (hw : b + 1 ≤ w) (hV : 3 ≤ V)
    (hx : 2 * x ≤ w) (hxy : w + 2 ≤ x + y) :
    gap2Q w b V < y ∨ V ≤ 4 ∧ 7 ≤ b := by
  by_cases hq : gap2Q w b V < y
  · exact Or.inl hq
  have hmul := Nat.le_trans (Nat.mul_le_mul_left (V + 1) (Nat.le_of_not_gt hq)) (gap2Q_mul_le w b V)
  have h4 := Nat.mul_le_mul_right y (show 4 ≤ V + 1 by linarith only [hV])
  have hb : 7 ≤ b := by linarith only [hmul, h4, hx, hxy]
  refine Or.inr ⟨?_, hb⟩
  by_contra hn
  have h6 := Nat.mul_le_mul_right y (show 6 ≤ V + 1 by linarith only [Nat.lt_of_not_ge hn])
  linarith only [h6, hmul, hw, hx, hxy]

/-- Unless a violating successor with a large blue count occurs, the small-layer-two peel closes. -/
theorem fitBdry_open_higher_small_or {ctx : CaseIICtx} (htop : CaseIITopData ctx)
    {h₀ : ℕ} (w : TrappedWitness ctx h₀) (hu : w.u = 1)
    (hfit : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card)
    (hzo : ¬ IsZOCovered ctx h₀) (hnf : w.K_star.card < 2 * w.b'.length + excessSum w.b')
    (ht : w.w_star + 1 ≤ w.b'.length)
    {h₁ : ℕ} (hh₁ : h₁ ∈ Icc 2 ctx.D) (hn₁ : ¬ IsZOCovered ctx h₁)
    (hgt₁ : ctx.Δ + (countGe w.b' h₁ - (w.w_star + 1 - w.a'.length)) < layerW ctx.F h₁)
    (hno : ∀ h ∈ ctx.T, ¬ IsZOCovered ctx h → ∀ w_R : TrappedWitness ctx h, w_R.v ≠ 1)
    (hy : 3 * countGe w.b' 2 ≤ 2 * w.w_star + 4) : ctx.Goal ∨ FitBdryHigherPred w := by
  classical
  by_cases hp : FitBdryHigherPred w
  · exact Or.inr hp
  apply Or.inl
  apply fitBdry_t_gt_w_y2_small_close ctx htop w hu hfit hzo hnf ht hh₁ hn₁ hgt₁ hno hy
  intro V hV hzoV hV1 hnV1
  by_contra hle
  have hgt := Nat.lt_of_not_ge hle
  have hD := (Finset.mem_Icc.mp hV1).2
  have hV3 := (Finset.mem_Icc.mp hV).1
  have hh2 : V + 1 ∈ Icc 2 ctx.D := Finset.mem_Icc.mpr ⟨by linarith only [hV3], hD⟩
  obtain ⟨U, T, hU, hT, hUT, hW⟩ := fitBdry_nonZO_uv_of_noRedFB htop.hk0 w hno hh2 hnV1
  obtain ⟨hsx, hx2, hx3⟩ := fitBdry_open_higher_counts w hu hfit hzo
  have hs : w.a'.length ≤ w.w_star := by linarith only [hsx]
  have hpos : ctx.Δ < layerW ctx.F (V + 1) := by
    linarith only [hgt, Nat.zero_le (countGe w.b' (V + 1) - (w.w_star + 1 - w.a'.length))]
  by_cases h1 : U = 1
  · have he : T = V + 1 := by linarith only [h1, hUT]
    rw [h1, he, countGe_one_eq_length w.ha'] at hW
    exact hle (higher_single_bound hs (isValidSeq_length_pos w.ha') hW)
  have hxy := higher_multi_pos hpos hW
  by_cases h2 : U = 2
  · have he : T = V := by linarith only [h2, hUT]
    rw [h2, he] at hxy
    rw [h2, he] at hW
    have hdrop : w.a'.length + countGe w.b' (V + 1) < countGe w.a' 2 + countGe w.b' V := by
      by_contra hn
      have hscore := Nat.sub_le_sub_right (Nat.le_of_not_gt hn) 1
      exact hle (higher_single_bound hs (isValidSeq_length_pos w.ha')
        (le_trans hW (Nat.add_le_add_left hscore ctx.Δ)))
    exact hp ⟨V, hV, hD, hzoV, hnV1, hgt, hxy, hdrop, hW,
      higher_pred_trigger (fitBdry_bstar_lt_wstar htop w) hV3 hx2 hxy⟩
  · have h3 : 3 ≤ U := by omega
    have hxu := countGe_antitone_nat w.a' h3
    have hyt := countGe_antitone_nat w.b' hT
    linarith only [hxy, hxu, hyt, hx3, hy]

theorem fitBdry_open_higher_small_close {ctx : CaseIICtx} (htop : CaseIITopData ctx)
    {h₀ : ℕ} (w : TrappedWitness ctx h₀) (hu : w.u = 1)
    (hfit : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card)
    (hzo : ¬ IsZOCovered ctx h₀) (hnf : w.K_star.card < 2 * w.b'.length + excessSum w.b')
    (ht : w.w_star + 1 ≤ w.b'.length)
    {h₁ : ℕ} (hh₁ : h₁ ∈ Icc 2 ctx.D) (hn₁ : ¬ IsZOCovered ctx h₁)
    (hgt₁ : ctx.Δ + (countGe w.b' h₁ - (w.w_star + 1 - w.a'.length)) < layerW ctx.F h₁)
    (hno : ∀ h ∈ ctx.T, ¬ IsZOCovered ctx h → ∀ w_R : TrappedWitness ctx h, w_R.v ≠ 1)
    (hy : 3 * countGe w.b' 2 ≤ 2 * w.w_star + 4)
    (hxy : countGe w.a' 2 + countGe w.b' 3 ≤ w.w_star + 1) : ctx.Goal := by
  rcases fitBdry_open_higher_small_or htop w hu hfit hzo hnf ht hh₁ hn₁ hgt₁ hno hy with hg | hp
  · exact hg
  · obtain ⟨V, hV, _, _, _, _, hx, _⟩ := hp
    have hanti := countGe_antitone_nat w.b' (Finset.mem_Icc.mp hV).1
    linarith only [hxy, hx, hanti]

end Erdos561
