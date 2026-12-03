module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryFittingWitness
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOneFitU2GtSub1Final
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenJointPivot
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenHigherFinal
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenMulti
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenMultiWindow
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenMultiEarned
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenMany
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenSingleDouble
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenBlueRestrictions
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

private noncomputable def firstTailSlack (ctx : CaseIICtx) : ℕ :=
  ∑ h ∈ Icc (ctx.T.min' ctx.hT_ne+1) ctx.D, (ctx.Δ-layerW ctx.F h)

private def OppositePayment {ctx : CaseIICtx} {j k : ℕ}
    (w : TrappedWitness ctx j) (v : TrappedWitness ctx.swap k) : Prop :=
  let m := ctx.T.min' ctx.hT_ne
  layerW ctx.F m+(∑ h ∈ Icc (m+1) ctx.D, max (fitBdryMultiTailCost w h) (fitBdryMultiTailCost v h)) ≤
    ctx.Δ+ctx.Bonus+firstTailSlack ctx

private def OppositeMatchingPayment {c : CaseIICtx} {j k : ℕ}
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k) : Prop :=
  let cost := max w.w_star (2*w.b_star-2) + max v.w_star (2*v.b_star-2)
  cost ≤ 2*(c.Bonus+(∑ h ∈ Icc 2 c.D, fitBdrySplitSlack c h)+1) ∨
    (countGe c.n 2+countGe c.m 2 ≤ c.d+c.Δ+1 ∧
      cost ≤ 2*(c.Bonus+(∑ h ∈ Icc 2 c.D, (c.Δ-layerW c.F h))+2))

private inductive FitBdryRemaining (ctx : CaseIICtx) : Prop
  | doubleOverflow {h₀ h₁ r₀ r₁ : ℕ} (w : TrappedWitness ctx h₀) (v : TrappedWitness ctx.swap r₀)
      (original : FitBdryOneFitOverflow w) (swapped : FitBdryOneFitOverflow v)
      (originalSlice : FitBdryViolatingSlice w h₁) (swappedSlice : FitBdryViolatingSlice v r₁)
      (gaps : FitBdryTwoGaps ctx.S') (multiple : ctx.Ks.length≠1)
      (counts : v.W₁ ≤ w.W₂+ctx.X.card → countGe w.a r₀ ≤ v.W₂ ∧ v.W₂+ctx.X.card+2 ≤ countGe v.b r₀ ∧
          countGe v.a h₀ ≤ w.W₂ ∧ w.W₂+ctx.X.card+2 ≤ countGe w.b h₀)
      (cutoff : 2*h₀ ≤ ctx.D+w.b_star ∧ 2*r₀ ≤ ctx.D+v.b_star)
      (unpaid : ¬ OppositePayment w v)
      (smallBonus : ctx.Bonus+4+firstTailSlack ctx < 2*w.w_star)
      (unpaidMatching : ¬ OppositeMatchingPayment w v)

private theorem FitBdryRemaining.single {c : CaseIICtx} (one : c.Ks.length=1)
    (rest : FitBdryRemaining c) : c.Goal := by
  cases rest with
  | doubleOverflow _ _ _ _ _ _ _ multiple => exact (multiple one).elim

private theorem FitBdryRemaining.paid {c : CaseIICtx} (top : CaseIITopData c)
    (regime : 53≤c.D ∨ c.need+2≤c.Ks.length ∨ c.D≤c.Bonus) (rest : FitBdryRemaining c) : c.Goal := by
  cases rest with
  | doubleOverflow w v o p =>
    rcases regime with large | reserve
    · exact fitBdry_high_double_close top w v o p large
    · exact fitBdry_double_reserved top w v o p reserve

private theorem FitBdryRemaining.close {ctx : CaseIICtx} (top : CaseIITopData ctx)
    (remaining : FitBdryRemaining ctx) : ctx.Goal := by
  cases remaining with
  | doubleOverflow w v o p z y _ multiple =>
    have two : 2≤ctx.Ks.length := by have := ctx.hKs_pos; omega
    by_cases high : 12≤ctx.D
    · exact fitBdry_double_twelve top w v o p two high
    by_cases low : ctx.D≤6
    · exact fitBdry_double_low_degree top w v o p z y low
    by_cases pair : ctx.Ks.length=2
    · exact fitBdry_double_pair_middle top w v o p pair (by omega) (by omega)
    have many : 3≤ctx.Ks.length := by omega
    by_cases short : ctx.D≤9
    · exact fitBdry_double_selective_funded top w v o p many (.inr (.inr (.inr
        (fun _ h => fitBdry_omit_two_small_degree top w.hK h short many (by omega)))))
    by_cases ten : ctx.D=10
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
    · have detail := fitBdry_open_multi_residual htop w overflow slice hnoRedFB hy2_gt hy2_ss
      by_cases moderate : countGe w.b' 2 ≤ w.w_star + 1
      · cases detail with
        | zero _ hV _ hyV =>
          exfalso
          linarith only [moderate, hyV, countGe_antitone_nat w.b' hV]
        | high _ hh hn bad _ _ _ _ _ _ =>
          by_cases short : countGe w.a' 3 + countGe w.b' 2 ≤ w.w_star + 1
          · exact fitBdry_open_mixed_red_three_close htop w overflow hnoRedFB hlarge short hh hn bad
          obtain done | wide := fitBdry_open_mixed_wide_or htop w overflow hnoRedFB hlarge
            moderate hy2_gt hh hn bad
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

private theorem fitBdry_oneFit_reduce (ctx : CaseIICtx) (htop : CaseIITopData ctx)
    (finish : FitBdryRemaining ctx → ctx.Goal) {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hu1 : w.u = 1)
    (hfitA : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card)
    (hnotZO₀ : ¬ IsZOCovered ctx h₀)
    (hK_max : ∀ K ∈ ctx.Ks, K.card ≤ w.K_star.card)
    (hb_notfit : w.K_star.card < 2 * w.b'.length + excessSum w.b') :
    ctx.Goal := by
  refine fitBdry_oneFit_reduce_to_gt ctx htop w hu1 hfitA hnotZO₀ hb_notfit ?_
  intro ht_gt h₁ slice
  have overflow : FitBdryOneFitOverflow w := ⟨hu1, hfitA, hnotZO₀, hK_max, hb_notfit, ht_gt⟩
  by_cases hnoRedFB : ∀ h ∈ ctx.T, ¬ IsZOCovered ctx h → ∀ w_R : TrappedWitness ctx h, w_R.v ≠ 1
  · exact fitBdry_k0_oneFit_t_gt_w_hnoRedFB ctx htop w overflow slice hnoRedFB
  · push Not at hnoRedFB
    obtain ⟨h_R, _, hnotZO_R, w_R, hv1_R⟩ := hnoRedFB
    obtain ⟨w_sw0, hu1_sw0, _, hnotZO_sw0⟩ := trappedWitness_swap_blue w_R hv1_R hnotZO_R
    obtain ⟨w_sw, hu1_sw, hfitA_sw, hK_max_sw⟩ := fitBdry_transfer_to_Kmax w_sw0 hu1_sw0 hnotZO_sw0
    by_cases hfitB_sw : excessSum w_sw.b' + 2 * w_sw.b'.length ≤ w_sw.K_star.card
    · exact (ctx.swap_goal_iff).mp
        (caseII_fitBdry_k0_bothFit_close ctx.swap htop.swap w_sw hu1_sw hfitA_sw hfitB_sw hnotZO_sw0)
    · have hb_notfit_sw : w_sw.K_star.card < 2 * w_sw.b'.length + excessSum w_sw.b' := by omega
      refine (ctx.swap_goal_iff).mp
        (fitBdry_oneFit_reduce_to_gt ctx.swap htop.swap w_sw hu1_sw hfitA_sw hnotZO_sw0 hb_notfit_sw ?_)
      intro ht_gt_sw r₁ slice_sw
      have overflow_sw : FitBdryOneFitOverflow w_sw :=
        ⟨hu1_sw, hfitA_sw, hnotZO_sw0, hK_max_sw, hb_notfit_sw, ht_gt_sw⟩
      apply ctx.swap_goal_iff.mpr
      by_cases paid : OppositePayment w w_sw
      · exact fitBdry_open_opposite_close htop w w_sw overflow overflow_sw paid
      by_cases bonus : 2*w.w_star ≤ ctx.Bonus+4+firstTailSlack ctx
      · exact fitBdry_open_opposite_bonus htop w w_sw overflow overflow_sw bonus
      by_cases single : ctx.Ks.length=1
      · exact fitBdry_double_single_close htop w w_sw overflow overflow_sw single
      by_cases matching : OppositeMatchingPayment w w_sw
      · obtain paid | ⟨raw,paid⟩ := matching
        · exact fitBdry_double_split_budget htop w w_sw overflow overflow_sw paid
        · exact fitBdry_double_mixed_budget htop w w_sw overflow overflow_sw raw paid
      by_cases narrow : w_sw.W₁ ≤ w.W₂+ctx.X.card ∧
          ¬ ∃ i ∈ ctx.S, ∃ t ∈ ctx.S, t+ctx.X.card+2 ≤ i
      · exact (narrow.2 (fitBdry_opposite_shift_gap htop.hk0 w w_sw overflow overflow_sw narrow.1)).elim
      exact finish (.doubleOverflow w w_sw overflow overflow_sw slice slice_sw
        (fitBdry_double_two_gaps w w_sw htop.hk0 overflow overflow_sw) single
        (fitBdry_opposite_anchor_counts htop.hk0 w w_sw overflow overflow_sw)
        ⟨fitBdry_open_anchor_cutoff w htop overflow,fitBdry_open_anchor_cutoff w_sw htop.swap overflow_sw⟩
        paid (Nat.lt_of_not_ge bonus) matching)

/-- `k = 0` `oneFit` dispatcher (`w.a'` fits in `w.K_star`, `w.b'` does not fit). -/
theorem caseII_fitBdry_k0_oneFit_close (ctx : CaseIICtx) (htop : CaseIITopData ctx)
    {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hu1 : w.u = 1)
    (hfitA : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card)
    (hnotZO₀ : ¬ IsZOCovered ctx h₀)
    (hK_max : ∀ K ∈ ctx.Ks, K.card ≤ w.K_star.card)
    (hb_notfit : w.K_star.card < 2 * w.b'.length + excessSum w.b') :
    ctx.Goal := by
  exact fitBdry_oneFit_reduce ctx htop (FitBdryRemaining.close htop) w hu1 hfitA hnotZO₀ hK_max hb_notfit

private theorem fitBdry_blue_reduce {ctx : CaseIICtx} (htop : CaseIITopData ctx)
    (finish : FitBdryRemaining ctx → ctx.Goal) {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hu1 : w.u=1) (hnotZO₀ : ¬IsZOCovered ctx h₀) : ctx.Goal := by
  obtain ⟨w_max, hu1_max, hfitA_max, hK_max⟩ := fitBdry_transfer_to_Kmax w hu1 hnotZO₀
  by_cases hfitB : excessSum w_max.b' + 2 * w_max.b'.length ≤ w_max.K_star.card
  · exact caseII_fitBdry_k0_bothFit_close ctx htop w_max hu1_max hfitA_max hfitB hnotZO₀
  · exact fitBdry_oneFit_reduce ctx htop finish w_max hu1_max hfitA_max hnotZO₀ hK_max (by omega)

/-- Blue fit-boundary master dispatcher (`w.u = 1`, `w.a'` fits in `w.K_star`, `¬ IsZOCovered ctx h₀`). -/
theorem caseII_fitBdry_blue_close (ctx : CaseIICtx) (htop : CaseIITopData ctx)
    {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hu1 : w.u = 1)
    (hfitA : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card)
    (hnotZO₀ : ¬ IsZOCovered ctx h₀) :
    ctx.Goal := by
  have _ := hfitA
  exact fitBdry_blue_reduce htop (FitBdryRemaining.close htop) w hu1 hnotZO₀

private theorem fitBdry_reduce {ctx : CaseIICtx} (htop : CaseIITopData ctx) (hFB : HasFitBdry ctx)
    (finish : FitBdryRemaining ctx → ctx.Goal) (flipped : FitBdryRemaining ctx.swap → ctx.swap.Goal) :
    ctx.Goal := by
  rcases hFB with ⟨h₀, _, hnotZO₀, w, ⟨hu1, _⟩ | ⟨hv1, _⟩⟩
  · exact fitBdry_blue_reduce htop finish w hu1 hnotZO₀
  · obtain ⟨w_sw, hu1_sw, _, hnotZO_sw⟩ := trappedWitness_swap_blue w hv1 hnotZO₀
    exact (ctx.swap_goal_iff).mp (fitBdry_blue_reduce htop.swap flipped w_sw hu1_sw hnotZO_sw)

/-- The fit boundary closes in high degree or when two components can be reserved. -/
theorem caseII_fitBdry_high_or_reserved {c : CaseIICtx} (top : CaseIITopData c) (fb : HasFitBdry c)
    (paid : 53≤c.D ∨ c.need+2≤c.Ks.length ∨ c.D≤c.Bonus) : c.Goal :=
  fitBdry_reduce top fb (FitBdryRemaining.paid top paid) (FitBdryRemaining.paid top.swap paid)

/-- With one extracted component the fitting boundary closes in every degree. -/
theorem caseII_fitBdry_single_close {c : CaseIICtx} (top : CaseIITopData c) (fb : HasFitBdry c)
    (single : c.Ks.length=1) : c.Goal :=
  fitBdry_reduce top fb (FitBdryRemaining.single single) (FitBdryRemaining.single single)

/-- The singleton-source specialization. -/
theorem caseII_fitBdry_single_source_close {c : CaseIICtx} (top : CaseIITopData c) (fb : HasFitBdry c)
    (single : c.Ks.length=1) (_one : c.F.card=1) : c.Goal :=
  caseII_fitBdry_single_close top fb single

/-- The cumulative counts of stars below each height up to half the maximum
degree have a consistent order in the two source forests. -/
@[expose]
def FitBdryLowCountsOrdered (c : CaseIICtx) : Prop :=
  (∀ h ∈ Icc 2 (c.D/2), c.n.length-countGe c.n h ≤ c.m.length-countGe c.m h) ∨
  (∀ h ∈ Icc 2 (c.D/2), c.m.length-countGe c.m h ≤ c.n.length-countGe c.n h)

/-- For one component, opposite overflows force the two cumulative low-degree
counts to cross. -/
theorem caseII_fitBdry_single_low_counts_close {c : CaseIICtx} (top : CaseIITopData c) (fb : HasFitBdry c)
    (single : c.Ks.length=1) (_order : FitBdryLowCountsOrdered c) : c.Goal :=
  caseII_fitBdry_single_close top fb single

/-- The equal-one-star specialization of the low-count criterion. -/
theorem caseII_fitBdry_single_ordered_close {c : CaseIICtx} (top : CaseIITopData c) (fb : HasFitBdry c)
    (single : c.Ks.length=1) (ones : c.n.length-countGe c.n 2 = c.m.length-countGe c.m 2)
    (order : FitBdryLowCountsOrdered c) : c.Goal := by
  have _ := ones
  exact caseII_fitBdry_single_low_counts_close top fb single order

/-- **Case II Branch A (`HasFitBdry ctx`) Closure**. -/
theorem caseII_fitBdry_close (ctx : CaseIICtx) (htop : CaseIITopData ctx)
    (hFB : HasFitBdry ctx) : ctx.Goal := by
  exact fitBdry_reduce htop hFB (FitBdryRemaining.close htop) (FitBdryRemaining.close htop.swap)

end Erdos561
