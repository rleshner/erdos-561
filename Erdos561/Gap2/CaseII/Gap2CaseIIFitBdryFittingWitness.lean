module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenContext
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOneFitU2Close
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryRem

public section
open SimpleGraph Finset
namespace Erdos561
open scoped Classical

/-- A fitting red list reduces the edge bound to a violating slice at a noncovered height. -/
theorem fitBdry_oneFit_reduce_to_slice (c : CaseIICtx) (htop : CaseIITopData c)
    {h₀ : ℕ} (w : TrappedWitness c h₀)
    (hfitA : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card)
    (hb_notfit : w.K_star.card < 2 * w.b'.length + excessSum w.b')
    (close : ∀ {h₁ : ℕ}, FitBdryViolatingSlice w h₁ → c.Goal) :
    c.Goal := by
  have hk0 : c.k = 0 := htop.hk0
  have hKcard := w.hK_card
  have hs_le : w.a'.length ≤ w.w_star := by omega
  have hW1 := fitBdry_k0_W1_le w hk0
  by_cases hall_fb : ∀ h ∈ Finset.Icc 2 c.D, ¬ IsZOCovered c h →
      layerW c.F h ≤ c.Δ + (countGe w.b' h - (w.w_star + 1 - w.a'.length))
  · let T_fb := (Finset.Icc 2 c.D).filter (fun h => ¬ IsZOCovered c h)
    have hT_sub : T_fb ⊆ Finset.Icc 2 c.D := Finset.filter_subset ..
    have hT_fb : ∀ h ∈ T_fb,
        layerW c.F h ≤ c.Δ + (countGe w.b' h - (w.w_star + 1 - w.a'.length)) ∧
        countGe w.b' h ≤ w.w_star := fun h hh => by
      rcases Finset.mem_filter.mp hh with ⟨hhI, hnotZO⟩
      have hWh := hall_fb h hhI hnotZO
      exact ⟨hWh, fitBdry_countGe_le_wstar_of_not_ZO w (Finset.mem_Icc.mp hhI).1 hnotZO hWh⟩
    have hU_fb : ∀ h ∈ Finset.Icc 2 c.D \ T_fb, IsZOCovered c h := fun h hh => by
      rcases Finset.mem_sdiff.mp hh with ⟨hhI, hnotT⟩
      by_contra hnotZO
      exact hnotT (Finset.mem_filter.mpr ⟨hhI, hnotZO⟩)
    exact fitBdry_master_oneFit_close w hfitA hb_notfit hW1 T_fb hT_sub hT_fb hU_fb
  · push Not at hall_fb
    obtain ⟨h₁, hh₁, hnotZO₁, hgt₁⟩ := hall_fb
    have hh₁2 : 2 ≤ h₁ := (Finset.mem_Icc.mp hh₁).1
    have hpos₁ : 1 ≤ layerW c.F h₁ := by omega
    obtain ⟨U₁, V₁, hU₁_ge1, hV₁_ge1, hUV₁, hle₁⟩ := fitBdry_k0_UV_le w hk0 (by omega) hpos₁
    have hU₁_ge2 : 2 ≤ U₁ := by
      by_contra hlt; have hU1 : U₁ = 1 := by omega
      have hV1 : V₁ = h₁ := by omega
      rw [hU1, hV1, ns_countGe_one_eq_length w.ha'] at hle₁; omega
    have hV₁_eq1 : V₁ = 1 → countGe w.a' h₁ = 0 := fun hV1 => by
      by_contra hne
      have ha_pos : 1 ≤ countGe w.a' h₁ := by omega
      have hU_eq : U₁ = h₁ := by omega
      have hnotfitB : w.K_star.card < excessSum w.b' + 2 * w.b'.length := by omega
      have hu43 := u43_m_obstruction_right w.ha w.hb w.hArr w.hK w.hKs₁ hh₁2 ha_pos hnotfitB
      change countGe w.a' h₁ + w.b'.length ≤ starPackCap w.b' w.K_star.card + 1 + tauAB c.H (h₁ - 1) 0 at hu43
      rw [hKcard] at hu43
      have hcap : starPackCap w.b' (2 * w.w_star + 1) ≤ w.w_star := starPackCap_le_half w.hb' w.w_star
      rw [hU_eq, hV1, ns_countGe_one_eq_length w.hb'] at hle₁
      exact hnotZO₁ ⟨h₁ - 1, 0, by omega, Or.inr (Or.inl rfl), by omega⟩
    exact close ⟨U₁, V₁, hh₁, hnotZO₁, hgt₁, hU₁_ge2, hV₁_ge1, hUV₁, hle₁, hV₁_eq1⟩

/-- Generic `oneFit` (`k = 0`) single-side reducer: closes single-slice dominated `T_fb` via
`fitBdry_master_oneFit_close` and `b'.length ≤ w_star` via `fitBdry_k0_oneFit_t_le_w_close`,
passing only `w_star + 1 ≤ b'.length` to `hgt_close`. -/
theorem fitBdry_oneFit_reduce_to_gt (c : CaseIICtx) (htop : CaseIITopData c)
    {h₀ : ℕ} (w : TrappedWitness c h₀)
    (hu1 : w.u = 1)
    (hfitA : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card)
    (hnotZO₀ : ¬ IsZOCovered c h₀)
    (hb_notfit : w.K_star.card < 2 * w.b'.length + excessSum w.b')
    (hgt_close : w.w_star + 1 ≤ w.b'.length →
      ∀ {h₁ : ℕ}, FitBdryViolatingSlice w h₁ → c.Goal) :
    c.Goal := by
  apply fitBdry_oneFit_reduce_to_slice c htop w hfitA hb_notfit
  intro h z
  by_cases ht : w.b'.length ≤ w.w_star
  · exact fitBdry_k0_oneFit_t_le_w_close c htop w hu1 hfitA hnotZO₀ hb_notfit ht
      z.hh z.hnotZO z.hgt z.hU z.hV z.hsum z.hbound z.hend
  · exact hgt_close (by omega) z

/-- Both residual lists fit in the witness component, or the red list fits at a
boundary and the short blue list satisfies the degree-peeling bound. -/
def CaseIICtx.HasFittingWitness (c : CaseIICtx) : Prop :=
  ∃ h, ∃ w : TrappedWitness c h, excessSum w.a' + 2*w.a'.length ≤ w.K_star.card ∧
    (excessSum w.b' + 2*w.b'.length ≤ w.K_star.card ∨
      (w.u=1 ∧ w.b'.length ≤ w.w_star ∧ (w.w_star ≤ c.D ∨
        w.b'.length+3 ≤ w.a'.length+c.D+c.Bonus ∨
        (3 ≤ h ∧ w.a'.length + w.b'.length + countGe w.a' 2 + 1 ≤ 2*w.w_star + c.D + c.Bonus) ∨
        excessSum w.a'+2 ≤ 3*w.b_star ∨
        (w.a'.length+excessSum w.a' ≤ w.w_star ∧ countGe w.b' 2 ≤ gap2Q w.w_star w.b_star 2))))

/-- A fitting witness pays the entire edge target. It may occur at any trapped
height and the corresponding layer may already have a zero-offset certificate. -/
theorem caseII_close_of_fitting_witness {c : CaseIICtx} (top : CaseIITopData c)
    (fits : c.HasFittingWitness) : c.Goal := by
  obtain ⟨h,w,red,blue | ⟨one,short,regime⟩⟩ := fits
  · exact caseII_close_of_fitting_lists c top w red blue
  by_cases blue : excessSum w.b'+2*w.b'.length ≤ w.K_star.card
  · exact caseII_close_of_fitting_lists c top w red blue
  have large : w.K_star.card < 2*w.b'.length+excessSum w.b' := by omega
  apply fitBdry_oneFit_reduce_to_slice c top w red large
  intro j z
  have cap : countGe w.a' 2 ≤ excessSum w.a' := by
    simpa using mul_countGe_le_excessSum w.ha' (by decide : 2 ≤ 2)
  have geom := w.hK_card
  have degree : 3*w.b_star < c.D := (c.hK_bounds w.hK).1
  exact fitBdry_k0_oneFit_short c top w one red (fun hw => by
      rcases regime.resolve_left hw.not_ge with order|q|small|q <;> omega)
    (fun eq hw long full => by
      rcases regime.resolve_left hw.not_ge with order|q|small|q
      · omega
      · omega
      · omega
      · exact ⟨Or.inr q.2,q.1⟩)
    large short z.hh z.hnotZO z.hgt z.hU z.hV z.hsum z.hbound z.hend

end Erdos561
