module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenD1
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryFittingWitness
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenJointPivot
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenHigherFinal
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenMany
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenSingleDouble
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenModerate
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenFiveBudget
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenLowDegree
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenEleven
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenNarrowPair
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenDoubleTwelve

public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-- Opposite boundary overflows satisfy the edge bound in every degree. -/
theorem fitBdry_double_overflow_close {c : CaseIICtx} {j k : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v) : c.Goal := by
  by_cases single : c.Ks.length=1
  · exact fitBdry_double_single_close top w v o p single
  have two : 2≤c.Ks.length := by have := c.hKs_pos; omega
  by_cases high : 12≤c.D
  · exact fitBdry_double_twelve top w v o p two high
  by_cases low : c.D≤6
  · apply fitBdry_oneFit_reduce_to_slice c top w o.hfitA o.hb_notfit
    intro h z
    refine c.swap_goal_iff.mp (fitBdry_oneFit_reduce_to_slice c.swap top.swap v p.hfitA p.hb_notfit ?_)
    intro r y
    exact c.swap_goal_iff.mpr (fitBdry_double_low_degree top w v o p z y low)
  by_cases pair : c.Ks.length=2
  · exact fitBdry_double_pair_middle top w v o p pair (by omega) (by omega)
  have many : 3≤c.Ks.length := by omega
  by_cases short : c.D≤9
  · exact fitBdry_double_selective_funded top w v o p many (.inr (.inr (.inr
      (fun _ h => fitBdry_omit_two_small_degree top w.hK h short many (by omega)))))
  by_cases ten : c.D=10
  · exact fitBdry_double_ten_many top w v o p many ten
  exact fitBdry_double_eleven_many top w v o p many (by omega)

/-- A one-sided overflow pays all layers, including the degree-five top row. -/
theorem fitBdry_k0_oneFit_t_gt_w_hnoRedFB (ctx : CaseIICtx) (htop : CaseIITopData ctx)
    {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (overflow : FitBdryOneFitOverflow w) {h₁ : ℕ} (slice : FitBdryViolatingSlice w h₁)
    (hnoRedFB : ∀ h ∈ ctx.T, ¬ IsZOCovered ctx h → ∀ w_R : TrappedWitness ctx h, w_R.v ≠ 1) : ctx.Goal := by
  have ⟨hu1, hfitA, hnotZO₀, _, hb_notfit, ht_gt⟩ := overflow
  have hh₁ := slice.hh
  have hnotZO₁ := slice.hnotZO
  have hgt₁ := slice.hgt
  have hKcard := w.hK_card
  have hs_le : w.a'.length ≤ w.w_star := by omega
  by_cases hy_le_q : ∀ V ∈ Finset.Icc 2 ctx.D, countGe w.b' V ≤ gap2Q w.w_star w.b_star V
  · by_cases hb3 : w.b_star ≤ 3
    · exact fitBdry_t_gt_w_bstar_le3_noTrig_close ctx htop w hu1 hfitA hnotZO₀ hb_notfit ht_gt
        hh₁ hnotZO₁ hgt₁ hnoRedFB hb3 hy_le_q
    · have hb4 : 4 ≤ w.b_star := by omega
      have hh₁_3 : h₁ ∈ Finset.Icc 3 ctx.D := by
        rcases Finset.mem_Icc.mp hh₁ with ⟨hh2, hhD⟩
        by_contra hnot3
        have hh1_eq2 : h₁ = 2 := by simp only [Finset.mem_Icc] at hnot3; omega
        subst hh1_eq2
        obtain ⟨U2, V2, hU2, hV2, hUV2, hle2⟩ :=
          fitBdry_nonZO_uv_of_noRedFB htop.hk0 w hnoRedFB hh₁ hnotZO₁
        have hU1 : U2 = 1 := by omega
        have hV2' : V2 = 2 := by omega
        rw [hU1, hV2', countGe_one_eq_length w.ha'] at hle2; omega
      let S : Sub1Ctx :=
        { ctx := ctx, htop := htop, h₀ := h₀, w := w, hu1 := hu1, hnotZO₀ := hnotZO₀,
          hfitA := hfitA, hb_notfit := hb_notfit, ht_gt := ht_gt, hb4 := hb4,
          hnoRedFB := hnoRedFB, hy_le_q := hy_le_q }
      exact fitBdry_sub1_close_open S hh₁_3 hnotZO₁ hgt₁
  · push Not at hy_le_q
    obtain ⟨j, hj, htrig⟩ := hy_le_q
    by_cases hy2_gt : gap2Q w.w_star w.b_star 2 < countGe w.b' 2
    swap
    · exact fitBdry_open_higher_close htop w overflow slice hnoRedFB (Nat.le_of_not_gt hy2_gt) ⟨j,hj,htrig⟩
    by_cases hsmall : 3 * countGe w.b' 2 ≤ 2 * w.w_star + 4
    · exact fitBdry_open_small_close htop w overflow slice hnoRedFB hsmall
    have hlarge := Nat.lt_of_not_ge hsmall
    obtain ⟨h₀ge, hpack, hx₂, htail⟩ := fitBdry_open_anchor_large htop w overflow hlarge
    have hZO2 := fitBdry_y2_gt_q2_ZO2 htop w hnoRedFB hy2_gt
    have h₂ := fitBdry_open_multi_two_bound hZO2
    by_cases hy2_ss : 1 ≤ countGe w.a' 2 ∧
        (∀ h ∈ Finset.Icc 4 ctx.D, ¬ IsZOCovered ctx h →
          layerW ctx.F h + w.w_star ≤ ctx.Δ + (w.a'.length + countGe w.b' h - 1))
    · rcases hy2_ss with ⟨hx2_pos, h4_ss⟩
      have hh₁_eq3 : h₁ = 3 := by
        rcases Finset.mem_Icc.mp hh₁ with ⟨_, hhD⟩
        by_contra hne3
        by_cases h2 : h₁ = 2
        · exact hnotZO₁ (h2 ▸ hZO2)
        · have hh4 : h₁ ∈ Finset.Icc 4 ctx.D := Finset.mem_Icc.mpr ⟨by omega, hhD⟩
          have := h4_ss h₁ hh4 hnotZO₁; omega
      subst hh₁_eq3
      have hf3_le : layerW ctx.F 3 + w.w_star ≤ ctx.Δ + (countGe w.a' 2 + countGe w.b' 2 - 1) := by
        obtain ⟨U3, V3, hU3, hV3, hUV3, hle3⟩ :=
          fitBdry_nonZO_uv_of_noRedFB htop.hk0 w hnoRedFB hh₁ hnotZO₁
        by_cases hU1 : U3 = 1
        · have hV3' : V3 = 3 := by omega
          rw [hU1, hV3', countGe_one_eq_length w.ha'] at hle3; omega
        · have hU2 : U3 = 2 := by omega
          have hV2 : V3 = 2 := by omega
          rw [hU2, hV2] at hle3; exact hle3
      exact fitBdry_open_joint_close htop w overflow hy2_gt hx2_pos h₂ hf3_le h4_ss
    · by_cases moderate : countGe w.b' 2 ≤ w.w_star + 1
      · have red : 1 ≤ countGe w.a' 2 := by
          obtain ⟨U,V,hu,hv,eq,width⟩ :=
            fitBdry_nonZO_uv_of_noRedFB htop.hk0 w hnoRedFB hh₁ hnotZO₁
          by_cases first : U=1
          · rw [first,show V=h₁ by omega,countGe_one_eq_length w.ha'] at width
            omega
          have := countGe_antitone_nat w.a' (show 2≤U by omega)
          have := countGe_antitone_nat w.b' hv
          omega
        have missing : ¬ ∀ h ∈ Icc 4 ctx.D, ¬ IsZOCovered ctx h →
            layerW ctx.F h + w.w_star ≤ ctx.Δ + (w.a'.length + countGe w.b' h - 1) :=
          fun good => hy2_ss ⟨red,good⟩
        push Not at missing
        obtain ⟨h,hh,hn,bad⟩ := missing
        by_cases short : countGe w.a' 3 + countGe w.b' 2 ≤ w.w_star + 1
        · exact fitBdry_open_mixed_red_three_close htop w overflow hnoRedFB hlarge short hh hn
            (Nat.not_le_of_lt bad)
        obtain done | wide := fitBdry_open_mixed_wide_or htop w overflow hnoRedFB hlarge
          moderate hy2_gt hh hn (Nat.not_le_of_lt bad)
        · exact done
        exact fitBdry_open_moderate_close htop w overflow hnoRedFB hlarge hy2_gt moderate
          (Nat.lt_of_not_ge short) wide
      have extreme : w.w_star + 2 ≤ countGe w.b' 2 := Nat.lt_of_not_ge moderate
      by_cases single : ctx.Ks.length=1
      · exact fitBdry_extreme_single_close htop w overflow single h₀ge extreme hx₂ hpack hnoRedFB slice
      by_cases regime : ctx.D≠5 ∨ ctx.Ks.length≠3 ∨ ctx.need≤2
      · have pos := ctx.hKs_pos
        exact fitBdry_blue_many_close htop w overflow slice hnoRedFB h₀ge extreme hpack hx₂ hy2_gt (by omega) regime
      push Not at regime
      have limit := ctx.hneed_bdry
      have charges : ctx.Ks.map (fun K => max 1 (bdryDef ctx.G ctx.D K))=ctx.Ks.map (fun _ => 1) :=
        List.map_congr_left fun K mem => by have := htop.hbdry7 K mem (by omega);omega
      simp only [charges,List.map_const',List.sum_replicate,smul_eq_mul,mul_one] at limit
      exact fitBdry_blue_five_finish htop w overflow slice hnoRedFB h₀ge extreme hpack hy2_gt
        regime.1 regime.2.1 (by omega)

private theorem fitBdry_goal_or_overflow {c : CaseIICtx} {j : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (one : w.u=1) (uncovered : ¬IsZOCovered c j) :
    c.Goal ∨ ∃ v : TrappedWitness c j, FitBdryOneFitOverflow v := by
  obtain ⟨v,unit,red,maximal⟩ := fitBdry_transfer_to_Kmax w one uncovered
  by_cases blue : excessSum v.b' + 2*v.b'.length ≤ v.K_star.card
  · exact .inl (caseII_close_of_fitting_lists c top v red blue)
  have large : v.K_star.card < 2*v.b'.length + excessSum v.b' := by omega
  by_cases long : v.w_star+1 ≤ v.b'.length
  · exact .inr ⟨v,unit,red,uncovered,maximal,large,long⟩
  left
  exact fitBdry_oneFit_reduce_to_gt c top v unit red uncovered large (fun h => (long h).elim)

private theorem fitBdry_blue_close {c : CaseIICtx} {j : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (one : w.u=1) (uncovered : ¬IsZOCovered c j) : c.Goal := by
  obtain done | ⟨w,o⟩ := fitBdry_goal_or_overflow top w one uncovered
  · exact done
  by_cases noRed : ∀ h ∈ c.T, ¬ IsZOCovered c h → ∀ v : TrappedWitness c h, v.v ≠ 1
  · exact fitBdry_oneFit_reduce_to_slice c top w o.hfitA o.hb_notfit
      (fun z => fitBdry_k0_oneFit_t_gt_w_hnoRedFB c top w o z noRed)
  push Not at noRed
  obtain ⟨k,_,unc,v,red⟩ := noRed
  obtain ⟨v,unit,_,unc⟩ := trappedWitness_swap_blue v red unc
  obtain done | ⟨v,p⟩ := fitBdry_goal_or_overflow top.swap v unit unc
  · exact c.swap_goal_iff.mp done
  exact fitBdry_double_overflow_close top w v o p

/-- A fitting boundary witness in either orientation pays the edge target. -/
theorem caseII_fitBdry_close (ctx : CaseIICtx) (htop : CaseIITopData ctx)
    (hFB : HasFitBdry ctx) : ctx.Goal := by
  rcases hFB with ⟨h,_,unc,w,⟨blue,_⟩ | ⟨red,_⟩⟩
  · exact fitBdry_blue_close htop w blue unc
  · obtain ⟨v,unit,_,unc⟩ := trappedWitness_swap_blue w red unc
    exact ctx.swap_goal_iff.mp (fitBdry_blue_close htop.swap v unit unc)

end Erdos561
