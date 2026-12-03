module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenBudgetPack
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenHigher
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenContext

public section

open Finset

namespace Erdos561

private lemma anchor_slice {c : CaseIICtx} {h : ℕ} (w : TrappedWitness c h)
    (hu : w.u = 1) : layerW c.F h + w.w_star = c.Δ + (w.a'.length + countGe w.b' h - 1) := by
  have hv : w.v = h := by linarith only [w.huv, hu]
  have hW := w.hWh
  change layerW c.F h = (w.W₁ + w.W₂ + c.X.card) + (countGe w.a' w.u + countGe w.b' w.v - 1) at hW
  rw [hu, hv, countGe_one_eq_length w.ha'] at hW
  have hD := w.hsumΔ
  change w.W₁ + w.w_star + w.W₂ + c.X.card = c.Δ at hD
  linarith only [hW, hD]

private lemma anchor_pos {c : CaseIICtx} {h : ℕ} (w : TrappedWitness c h) (hu : w.u = 1) :
    w.w_star + 2 ≤ w.a'.length + countGe w.b' h := by
  have hW := (mem_trappedLayers_iff.mp w.hhT).2
  have hsum := anchor_slice w hu
  have hs := isValidSeq_length_pos w.ha'
  have hp : 1 ≤ w.a'.length + countGe w.b' h := le_trans hs (Nat.le_add_right ..)
  linarith only [hW, hsum, Nat.sub_add_cancel hp, Nat.zero_le (layerW c.F' h)]

private lemma two_counts_in_pack (l : List ℕ) {j : ℕ} (hj : 3 ≤ j) :
    countGe l 2 + 2 * countGe l j ≤ (l.filter (fun x => decide (2 ≤ x))).sum := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons x l ih =>
    by_cases hx : j ≤ x
    · have hx2 : 2 ≤ x := le_trans (by decide : 2 ≤ 3) (le_trans hj hx)
      simp only [countGe, List.filter_cons, hx, hx2, decide_true, if_true, List.length_cons,
        List.sum_cons, Nat.mul_add, Nat.mul_one] at ih ⊢
      linarith only [ih, hx, hj]
    · by_cases hx2 : 2 ≤ x
      · simp only [countGe, List.filter_cons, hx, hx2, decide_true, decide_false, if_true,
          if_false, Bool.false_eq_true, List.length_cons, List.sum_cons] at ih ⊢
        linarith only [ih, hx2]
      · simpa only [countGe, List.filter_cons, hx, hx2, decide_false, Bool.false_eq_true, if_false] using ih

private lemma two_thirds {c : CaseIICtx} (top : CaseIITopData c) {h : ℕ} (w : TrappedWitness c h) :
    3*w.b_star+1 ≤ 2*w.w_star := by
  have h := top.hbdry3 w.K_star w.hK
  change 3*w.b_star ≤ c.D-1 at h
  linarith only [h, Nat.sub_add_cancel (le_trans (by decide : 1 ≤ 5) c.hD5),
    (c.hcomp w.K_star w.hK).hge, w.hK_card]

/-- A non-ZO boundary at height two cannot support the blue count of a
violating predecessor at height three or higher. -/
private lemma anchor_two_no_predecessor {c : CaseIICtx} (top : CaseIITopData c)
    (w : TrappedWitness c 2) (o : FitBdryOneFitOverflow w) {j : ℕ} (hj : 3 ≤ j) :
    2 * countGe w.b' j ≤ w.w_star := by
  have hs : w.a'.length ≤ w.w_star := by linarith only [o.hfitA, w.hK_card]
  have hpack := fitBdry_open_budget_reserve w hs le_rfl o.hnotZO (anchor_slice w o.hu1).le
  have h := (two_counts_in_pack w.b' hj).trans hpack
  have hy2 : countGe w.b' 2 ≤ w.w_star := by
    have hv : w.v = 2 := by linarith only [o.hu1, w.huv]
    exact le_trans (le_of_eq (congrArg (countGe w.b') hv.symm)) (le_trans w.hyv_hi (Nat.sub_le ..))
  let t := w.w_star + 1 - countGe w.b' 2
  change countGe w.b' 2 + 2 * countGe w.b' j ≤ w.w_star + (w.b_star - t) at h
  have ht : t + countGe w.b' 2 = w.w_star + 1 := Nat.sub_add_cancel (Nat.le_succ_of_le hy2)
  by_cases hb : w.b_star ≤ t
  · rw [Nat.sub_eq_zero_of_le hb, Nat.add_zero] at h
    linarith only [h, Nat.zero_le (countGe w.b' 2)]
  · have htb := Nat.le_of_lt (Nat.lt_of_not_ge hb)
    linarith only [h, ht, Nat.sub_add_cancel htb, fitBdry_bstar_lt_wstar top w]

/-- The original trapped boundary rules out the predecessor required by the small-y₂ peel. -/
theorem fitBdry_open_small_close {c : CaseIICtx} (top : CaseIITopData c)
    {h₀ h₁ : ℕ} (w : TrappedWitness c h₀) (o : FitBdryOneFitOverflow w)
    (v : FitBdryViolatingSlice w h₁)
    (hno : ∀ h ∈ c.T, ¬ IsZOCovered c h → ∀ u : TrappedWitness c h, u.v ≠ 1)
    (hsmall : 3*countGe w.b' 2 ≤ 2*w.w_star+4) : c.Goal := by
  obtain done | ⟨j, hj, _, _, _, _, hbig, _⟩ := fitBdry_open_higher_small_or top w o.hu1 o.hfitA
    o.hnotZO o.hb_notfit o.ht_gt v.hh v.hnotZO v.hgt hno hsmall
  · exact done
  obtain ⟨hsx, hx, _⟩ := fitBdry_open_higher_counts w o.hu1 o.hfitA o.hnotZO
  have hj3 := (mem_Icc.mp hj).1
  by_cases he : h₀ = 2
  · subst h₀
    exfalso
    linarith only [anchor_two_no_predecessor top w o hj3, hx, hbig]
  · have hh : 3 ≤ h₀ := lt_of_le_of_ne w.hh_bounds.1 (Ne.symm he)
    have hp := fitBdry_open_budget_pack_three top w (by linarith only [hsx]) hh o.hnotZO (anchor_slice w o.hu1).le
    have h3 := (Nat.mul_le_mul_right (countGe w.b' h₀) hh).trans ((fitBdry_open_filtered_mul ..).trans hp)
    have hmono := countGe_antitone_nat w.b' (le_trans (by decide : 2 ≤ 3) hj3)
    exfalso
    linarith only [h3, anchor_pos w o.hu1, hsx, hbig, hmono, hsmall]

private lemma tail_sum_mono (l : List ℕ) {h j : ℕ} (hhj : h ≤ j) :
    (l.filter (fun x => decide (j ≤ x))).sum ≤ (l.filter (fun x => decide (h ≤ x))).sum := by
  induction l with
  | nil => exact le_rfl
  | cons x l ih =>
    by_cases hj : j ≤ x
    · simpa only [List.filter_cons, hj, le_trans hhj hj, decide_true, if_true, List.sum_cons,
        Nat.add_le_add_iff_left] using ih
    · by_cases hh : h ≤ x
      · simpa only [List.filter_cons, hj, hh, decide_false, decide_true, Bool.false_eq_true,
          if_false, if_true, List.sum_cons] using le_trans ih (Nat.le_add_left _ x)
      · simpa only [List.filter_cons, hj, hh, decide_false, Bool.false_eq_true, if_false] using ih

/-- Above the small-y₂ threshold the original boundary is at least three.
Its blue tail fits in half the component, and every blue trigger lies strictly below it. -/
theorem fitBdry_open_anchor_large {c : CaseIICtx} (top : CaseIITopData c) {h : ℕ}
    (w : TrappedWitness c h) (o : FitBdryOneFitOverflow w)
    (hlarge : 2*w.w_star+4 < 3*countGe w.b' 2) :
    3 ≤ h ∧ h*countGe w.b' h ≤ w.w_star ∧
    countGe w.a' 2 + 2 ≤ countGe w.b' h ∧
    ∀ j, h ≤ j → countGe w.b' j ≤ gap2Q w.w_star w.b_star j := by
  obtain ⟨hsx, _, _⟩ := fitBdry_open_higher_counts w o.hu1 o.hfitA o.hnotZO
  have hs : w.a'.length ≤ w.w_star := by linarith only [hsx]
  have hh : 3 ≤ h := by
    by_contra! hle
    have he : h = 2 := le_antisymm (Nat.le_of_lt_succ hle) w.hh_bounds.1
    subst h
    rcases fitBdry_open_budget_two w hs o.hnotZO (anchor_slice w o.hu1).le with h | h
    · linarith only [h, hlarge, Nat.zero_le w.w_star]
    · linarith only [h, hlarge, two_thirds top w]
  have hpack := fitBdry_open_budget_pack_three top w hs hh o.hnotZO (anchor_slice w o.hu1).le
  refine ⟨hh, (fitBdry_open_filtered_mul ..).trans hpack, by linarith only [hsx, anchor_pos w o.hu1], ?_⟩
  intro j hj
  apply (Nat.le_div_iff_mul_le (Nat.succ_pos j)).mpr
  have hJ := (fitBdry_open_filtered_mul w.b' j).trans ((tail_sum_mono w.b' hj).trans hpack)
  have h1 : 1 ≤ j := le_trans (by decide : 1 ≤ 3) (le_trans hh hj)
  have hY := (Nat.mul_le_mul_right (countGe w.b' j) h1).trans hJ
  rw [Nat.one_mul] at hY
  rw [Nat.mul_comm, Nat.succ_mul]
  linarith only [hY, hJ, Nat.zero_le w.b_star]

end Erdos561
