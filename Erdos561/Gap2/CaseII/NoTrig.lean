module

public import Erdos561.Gap2.CaseII.Gap2CaseIINoTrigRem
public import Erdos561.Gap2.CaseII.Gap2CaseIINoTrigB2
import Erdos561.Gap2.CaseII.Gap2CaseIINoTrigBoundary
import Erdos561.Gap2.CaseII.Gap2CaseIINoTrigLow
import Erdos561.Gap2.CaseII.Gap2CaseIINoTrigMixed

public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-- Close the covered prefix when the first trapped height has no bounded witness.
For an uncovered trapped row, the component reserve restricts the expensive cases
to heights three through five. An untrapped row supplies a second packing credit. -/
private theorem noTrig_close_zo_prefix_noNT {c : CaseIICtx} (top : CaseIITopData c)
    (hall : ∀ h ∈ c.T, ¬ IsZOCovered c h → ∃ z : TrappedWitness c h, IsNoTrigBounded z)
    {m s : ℕ} (w : TrappedWitness c m) (notBounded : ¬ IsNoTrigBounded w)
    (maximal : ∀ K ∈ c.Ks, K.card ≤ w.K_star.card) (ms : m < s) (sd : s ≤ c.D)
    (low : ∀ h ∈ Icc 1 (m-1), layerW c.F h ≤ c.Δ + layerW c.F' h)
    (mid : ∀ h ∈ Icc m (s-1), IsZOCovered c h) (bad : ¬ IsZOCovered c s) : c.Goal := by
  have hm := w.hh_bounds.1
  have allTau (h : ℕ) (hh : h ∈ Icc 2 c.D) : HasTauBound c h := noTrig_any_layer_covered c hall hh
  by_cases trapped : s ∈ c.T
  · obtain ⟨z,nt⟩ := hall s trapped bad
    by_cases cheap : layerW c.F s ≤ c.Δ + c.Bonus
    · refine trig_close_skip_one_prefix_surplus c (M := m-1) (s := s) (by omega) (by omega)
        sd low (fun _ => 0) (fun _ => 0) ?_ ?_ ?_
      · simpa only [Nat.sub_add_cancel (by omega : 1 ≤ m), IsZOCovered, add_zero] using mid
      · intro h hh
        simpa only [HasTauBound, add_zero] using allTau h
          (mem_Icc.mpr ⟨by have := (mem_Icc.mp hh).1; omega, (mem_Icc.mp hh).2⟩)
      · simpa only [sum_const_zero,add_zero] using cheap
    have costly := Nat.lt_of_not_ge cheap
    have s5 : s ≤ 5 := by
      by_contra! high
      have defect := (noTrig_unpaid_ge6 top (by omega) z nt costly).2.2
      have reserved : z.b_star ≤ c.Bonus := top.hbdry_bonus _ z.hK
      omega
    by_cases three : s = 3
    · subst s
      exact noTrig_three_close top z nt allTau
    by_cases unit : w.u = 1 ∨ w.v = 1
    · exact noTrig_trapped_unit_close top w unit ms (by omega) s5 low mid allTau
        z nt (maximal _ z.hK) bad costly
    have hu : 2 ≤ w.u := by have := w.hu1; omega
    have hv : 2 ≤ w.v := by have := w.hv1; omega
    refine noTrig_low_trapped_after_trigger top hall w z nt (Nat.div_le_div_right (maximal _ z.hK))
      ms s5 low mid costly hu hv ?_
    by_contra! bounds
    exact notBounded ⟨hu,hv,bounds.1,bounds.2⟩
  · by_cases unit : w.u = 1 ∨ w.v = 1
    · exact noTrig_untrapped_unit_close top w unit ms sd low allTau trapped bad
    exact noTrig_untrapped_interior_close top w (by have := w.hu1; omega)
      (by have := w.hv1; omega) maximal ms sd low allTau trapped bad

/-- The same witness analysis applies whether the minimum trapped layer is covered or uncovered. -/
private theorem noTrig_close_next_uncovered (ctx : CaseIICtx) (htop : CaseIITopData ctx)
    (hnoFB : ¬ HasFitBdry ctx)
    (hallNT : ∀ h ∈ ctx.T, ¬ IsZOCovered ctx h → ∃ w : TrappedWitness ctx h, IsNoTrigBounded w)
    {h_min s₁ : ℕ} (hh_min_T : h_min ∈ ctx.T) (hh_min_lo : 2 ≤ h_min)
    (hs₁_gt : h_min < s₁) (hs₁_D : s₁ ≤ ctx.D)
    (hlow : ∀ h ∈ Finset.Icc 1 (h_min - 1), layerW ctx.F h ≤ ctx.Δ + layerW ctx.F' h)
    (hzo_mid : ∀ h ∈ Finset.Icc (h_min + 1) (s₁ - 1), IsZOCovered ctx h)
    (hs₁_notZO : ¬ IsZOCovered ctx s₁) : ctx.Goal := by
  have hM : h_min - 1 + 1 = h_min := Nat.sub_add_cancel (by omega)
  have coveredPrefix (hc : IsZOCovered ctx h_min) :
      ∀ h ∈ Finset.Icc h_min (s₁ - 1), IsZOCovered ctx h := by
    intro h hh
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hh
    obtain rfl | hgt := Nat.eq_or_lt_of_le hlo
    · exact hc
    · exact hzo_mid h (Finset.mem_Icc.mpr ⟨hgt, hhi⟩)
  by_cases hexNT : ∃ w₀ : TrappedWitness ctx h_min, IsNoTrigBounded w₀
  · obtain ⟨w₀, hNT₀⟩ := hexNT
    by_cases hEE : Even (w₀.u - 1) ∧ Even (w₀.v - 1)
    · have hu3 : 3 ≤ w₀.u := by have := hNT₀.1; rcases hEE.1 with ⟨k, hk⟩; omega
      have hv3 : 3 ≤ w₀.v := by have := hNT₀.2.1; rcases hEE.2 with ⟨k, hk⟩; omega
      have hsum : (w₀.u - 1) + (w₀.v - 1) = h_min - 1 := by have := w₀.huv; omega
      have hsurp := noTrig_ge5_surp_ge_E htop (by have := w₀.huv; omega) w₀ hNT₀
      have hc : IsZOCovered ctx h_min := ⟨_, _, hsum, Or.inr (Or.inr hEE), by omega⟩
      refine trig_close_skip_one_single_lo ctx hallNT (M := h_min - 1) (s := s₁) (h_s := h_min)
        (by omega) (by omega) hs₁_D hlow (by simpa only [hM] using coveredPrefix hc)
        (by omega) (by omega) hsum (Or.inr (Or.inr hEE)) hsurp ?_
      have hanti := layerW_shiftFam_antitone ctx.hn ctx.hm ctx.hS
        (k := ctx.k) (by omega : 1 ≤ h_min) (Nat.le_of_lt hs₁_gt)
      change layerW ctx.F s₁ ≤ layerW ctx.F h_min at hanti
      omega
    exact noTrig_close_zo_prefix_interior_NT ctx htop hnoFB hallNT hs₁_gt hs₁_D hlow hzo_mid
      hs₁_notZO w₀ hNT₀ hEE
      (fun _ _ _ w nt _ _ _ =>
        noTrig_three_close htop w nt (fun _ hh => noTrig_any_layer_covered ctx hallNT hh))
      (fun _ _ _ _ w nt _ _ _ =>
        noTrig_three_close htop w nt (fun _ hh => noTrig_any_layer_covered ctx hallNT hh))
      (fun hmin4 hs15 hs1_notT hlow' hzo_mid' w₁' hNT₁' hb1 hhi => by
        subst hmin4
        exact noTrig_close_s1_4_untrapped_s2_bpos_two_bad_rem ctx htop hallNT hlow' w₁' hNT₁'
          hb1 hs15 hs₁_D hzo_mid' hs1_notT hs₁_notZO hhi)
  · have hc : IsZOCovered ctx h_min := by
      by_contra hn
      exact hexNT (hallNT h_min hh_min_T hn)
    have hzo_pref := coveredPrefix hc
    have hKs_ne : ctx.Ks.toFinset.Nonempty :=
      ⟨ctx.Ks.head ctx.hne, List.mem_toFinset.mpr (List.head_mem ctx.hne)⟩
    obtain ⟨K_max, hK_max_fin, hK_max_fin_ge⟩ := Finset.exists_max_image ctx.Ks.toFinset Finset.card hKs_ne
    have hK_max : K_max ∈ ctx.Ks := List.mem_toFinset.mp hK_max_fin
    have hK_max_ge : ∀ K ∈ ctx.Ks, K.card ≤ K_max.card := fun K hK =>
      hK_max_fin_ge K (List.mem_toFinset.mpr hK)
    let w_raw := ctx.witness_of_mem_T hh_min_T
    obtain ⟨w₀, hK_eq, _, _, _, _, _⟩ :=
      trappedWitness_transfer_to_larger_K w_raw hK_max (hK_max_ge w_raw.K_star w_raw.hK)
    have hK_max_w₀ : ∀ K ∈ ctx.Ks, K.card ≤ w₀.K_star.card := fun K hK => hK_eq ▸ hK_max_ge K hK
    exact noTrig_close_zo_prefix_noNT htop hallNT w₀ (fun h => hexNT ⟨w₀,h⟩)
      hK_max_w₀ hs₁_gt hs₁_D hlow hzo_pref hs₁_notZO

/-- **Case II Branch B (`NoTrig`) Closure**:
Every non-`IsZOCovered` trapped layer `h ∈ ctx.T` has an interior `IsNoTrigBounded` witness, and at
least one layer in `Icc (ctx.T.min' ctx.hT_ne) ctx.D` is not `IsZOCovered`. -/
theorem caseII_noTrig_close (ctx : CaseIICtx) (htop : CaseIITopData ctx)
    (hnoFB : ¬ HasFitBdry ctx)
    (hnotC1 : ¬ ∀ h ∈ Finset.Icc (ctx.T.min' ctx.hT_ne) ctx.D, IsZOCovered ctx h)
    (hallNT : ∀ h ∈ ctx.T, ¬ IsZOCovered ctx h → ∃ w : TrappedWitness ctx h, IsNoTrigBounded w) :
    ctx.Goal := by
  set h_min := ctx.T.min' ctx.hT_ne
  have hh_min_T : h_min ∈ ctx.T := Finset.min'_mem ctx.T ctx.hT_ne
  have hh_min_Icc : h_min ∈ Finset.Icc 2 ctx.D := (mem_trappedLayers_iff.mp hh_min_T).1
  have hh_min_lo : 2 ≤ h_min := (Finset.mem_Icc.mp hh_min_Icc).1
  have hh_min_D : h_min ≤ ctx.D := (Finset.mem_Icc.mp hh_min_Icc).2
  have hlow_min : ∀ h ∈ Finset.Icc 1 (h_min - 1), layerW ctx.F h ≤ ctx.Δ + layerW ctx.F' h :=
    untrapped_low_le ctx (fun h hh => fun hhT => by
      have hle := Finset.min'_le ctx.T h hhT
      have := (Finset.mem_Icc.mp hh).2; omega)
  by_cases hall_hi : ∀ h ∈ Finset.Icc (h_min + 1) ctx.D, IsZOCovered ctx h
  · have hn : ¬ IsZOCovered ctx h_min := by
      intro hc
      apply hnotC1
      intro h hh
      obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hh
      rcases Nat.eq_or_lt_of_le hlo with rfl | hgt
      · exact hc
      · exact hall_hi h (Finset.mem_Icc.mpr ⟨hgt, hhi⟩)
    have hex := hallNT h_min hh_min_T hn
    have hh3 : 3 ≤ h_min := by
      obtain ⟨w, hw⟩ := hex
      have := w.huv
      have := hw.1
      have := hw.2.1
      omega
    obtain ⟨M, hM⟩ : ∃ M, h_min = M + 1 := ⟨h_min - 1, by omega⟩
    rw [hM] at hex hn hall_hi hlow_min
    obtain ⟨w, hw⟩ := hex
    exact noTrig_close_single_M1 ctx htop (by omega) (by omega) hlow_min hall_hi w hw hn
  · obtain ⟨s, hs, hn, hmid⟩ := first_not_isZOCovered (by omega) hall_hi
    obtain ⟨hgt, hD⟩ := Finset.mem_Icc.mp hs
    exact noTrig_close_next_uncovered ctx htop hnoFB hallNT hh_min_T hh_min_lo hgt hD hlow_min hmid hn

end Erdos561
