module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOneFitU2GtClose

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-! ### 1. Blue-Triggered Single-Slice `q`-Obstruction (`u = 1, v = V ≥ 2`) -/

/-- If `gap2Q w.w_star w.b_star V < countGe w.b' V` for `V ≥ 2`, then
`w.a'.length + countGe w.b' V ≤ gap2Q w.w_star w.b_star V + 1 + tauAB ctx.H 0 (V - 1)`. -/
lemma fitBdry_q_obstruction_blue_v {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    {V : ℕ} (hV2 : 2 ≤ V) (hyV_gt : gap2Q w.w_star w.b_star V < countGe w.b' V) :
    w.a'.length + countGe w.b' V ≤ gap2Q w.w_star w.b_star V + 1 + tauAB ctx.H 0 (V - 1) := by
  have ha'_def : w.a.drop (∑ K ∈ w.Ks₁, K.card / 2) = w.a' := rfl
  have hb'_def : w.b.drop ((∑ K ∈ (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁, K.card / 2) + ctx.X.card) = w.b' := rfl
  have hs_pos : 1 ≤ w.a'.length := isValidSeq_length_pos w.ha'
  have ha1_pos : 1 ≤ countGe (w.a.drop (∑ K ∈ w.Ks₁, K.card / 2)) 1 := by
    rw [ha'_def, countGe_one_eq_length w.ha']; exact hs_pos
  have hl43 := caseII_lemma43_q_obstruction_symm w.ha w.hb w.hArr w.hK w.hKs₁ (X := ctx.X)
    w.hbstar_deg le_rfl hV2 ha1_pos (by rw [hb'_def]; exact hyV_gt)
  dsimp only at hl43
  rw [ha'_def, hb'_def, countGe_one_eq_length w.ha'] at hl43
  exact hl43

/-- If `V ∈ Icc 2 ctx.D` is Blue-triggered (`gap2Q w.w_star w.b_star V < countGe w.b' V`) and
single-slice dominated (`layerW ctx.F V + w.w_star ≤ ctx.Δ + (w.a'.length + countGe w.b' V - 1)`),
then `layerW ctx.F V + (w.w_star - gap2Q w.w_star w.b_star V) ≤ ctx.Δ + tauAB ctx.H 0 (V - 1)`
and `IsZOCovered ctx V`. -/
lemma fitBdry_blue_trig_single_slice_ZO {ctx : CaseIICtx} (htop : CaseIITopData ctx)
    {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    {V : ℕ} (hV2 : 2 ≤ V) (hyV_gt : gap2Q w.w_star w.b_star V < countGe w.b' V)
    (hss : layerW ctx.F V + w.w_star ≤ ctx.Δ + (w.a'.length + countGe w.b' V - 1)) :
    layerW ctx.F V + (w.w_star - gap2Q w.w_star w.b_star V) ≤ ctx.Δ + tauAB ctx.H 0 (V - 1) ∧
    IsZOCovered ctx V := by
  have hq := fitBdry_q_obstruction_blue_v w hV2 hyV_gt
  have hq_le_w : gap2Q w.w_star w.b_star V ≤ w.w_star := by
    have hb_lt : w.b_star + 1 ≤ w.w_star := fitBdry_bstar_lt_wstar htop w
    have hmul := gap2Q_mul_le w.w_star w.b_star V
    have h3 : 3 * gap2Q w.w_star w.b_star V ≤ (V + 1) * gap2Q w.w_star w.b_star V :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  refine ⟨by omega, ⟨0, V - 1, by omega, Or.inl rfl, by omega⟩⟩

/-- In particular, under `hnoRedFB`, if `gap2Q w.w_star w.b_star 2 < countGe w.b' 2` then
`IsZOCovered ctx 2`. -/
lemma fitBdry_y2_gt_q2_ZO2 {ctx : CaseIICtx} (htop : CaseIITopData ctx)
    {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hnoRedFB : ∀ h ∈ ctx.T, ¬ IsZOCovered ctx h → ∀ w_R : TrappedWitness ctx h, w_R.v ≠ 1)
    (hy2_gt : gap2Q w.w_star w.b_star 2 < countGe w.b' 2) :
    IsZOCovered ctx 2 := by
  by_contra hnotZO2
  have h2I : 2 ∈ Finset.Icc 2 ctx.D := Finset.mem_Icc.mpr ⟨le_rfl, by have := ctx.hD5; omega⟩
  obtain ⟨U, V, hU1, hV2, hUV, hle⟩ := fitBdry_nonZO_uv_of_noRedFB htop.hk0 w hnoRedFB h2I hnotZO2
  have hU_eq : U = 1 := by omega
  have hV_eq : V = 2 := by omega
  rw [hU_eq, hV_eq, countGe_one_eq_length w.ha'] at hle
  exact hnotZO2 (fitBdry_blue_trig_single_slice_ZO htop w le_rfl hy2_gt hle).2

/-! ### 2. Split-Pack `tauAB ctx.H (U - 1) (V - 1)` Bounds for `U ≥ 2, V ≥ 2` -/

/-- General split-pack obstruction for `2 ≤ U, 2 ≤ V` with `1 ≤ countGe w.a' U`:
`countGe w.b' V ≤ (2 * w.w_star + 1 - (countGe w.a' U - 1) + (w.b_star - (countGe w.a' U - 1))) / (V + 1) + tauAB ctx.H (U - 1) (V - 1)`. -/
lemma fitBdry_tau_uv_cap_ge {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hs_le : w.a'.length ≤ w.w_star)
    {U V : ℕ} (hU2 : 2 ≤ U) (hV2 : 2 ≤ V) (hxU_pos : 1 ≤ countGe w.a' U) :
    countGe w.b' V ≤
      (2 * w.w_star + 1 - (countGe w.a' U - 1) + (w.b_star - (countGe w.a' U - 1))) / (V + 1) +
      tauAB ctx.H (U - 1) (V - 1) := by
  have hKcard := w.hK_card
  have hxU_s : countGe w.a' U ≤ w.a'.length := by
    rw [← countGe_one_eq_length w.ha']; exact countGe_antitone_nat w.a' (by omega)
  set t₀ := countGe w.a' U - 1
  have ht₀_le : t₀ ≤ w.K_star.card := by dsimp only [t₀]; omega
  set Cap := (2 * w.w_star + 1 - t₀ + (w.b_star - t₀)) / (V + 1)
  by_cases hcy : Cap + 1 ≤ countGe w.b' V
  · have hbcap_le : noTrigBCap w.b_star U V ≤ w.b_star := by
      unfold noTrigBCap; split_ifs <;> omega
    set Cap0 := starPackCapGe w.b' V (w.K_star.card - t₀ + (noTrigBCap w.b_star U V - t₀))
    have hCap0_le : Cap0 ≤ Cap := by
      refine le_trans (starPackCapGe_le_div w.b' V _) ?_
      exact Nat.div_le_div_right (by omega)
    have hl43 := lemma43_split_pack_obstruction_smart_symm w.ha w.hb w.hArr w.hK w.hKs₁
      (X := ctx.X) w.hbstar_deg (by omega : 1 ≤ U) hV2 ht₀_le
      (lt_of_le_of_lt hCap0_le hcy) (by change t₀ < countGe w.a' U; omega)
    change countGe w.a' U + countGe w.b' V ≤ Cap0 + t₀ + 1 + tauAB ctx.H (U - 1) (V - 1) at hl43
    dsimp only [t₀, Cap] at hCap0_le hl43 ⊢; omega
  · dsimp only [t₀, Cap] at hcy ⊢; omega

/-- Whenever `2 ≤ U`, `2 ≤ V`, `5 ≤ U + V`, `1 ≤ countGe w.a' U`, and `w.a'.length + excessSum w.a' ≤ w.w_star`,
we unconditionally have `countGe w.a' U + countGe w.b' V - 1 - w.w_star ≤ tauAB ctx.H (U - 1) (V - 1)`. -/
lemma fitBdry_tau_uv_dominates_ge5 {ctx : CaseIICtx} (htop : CaseIITopData ctx)
    {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hsEa_le : w.a'.length + excessSum w.a' ≤ w.w_star)
    {U V : ℕ} (hU2 : 2 ≤ U) (hV2 : 2 ≤ V) (hUV5 : 5 ≤ U + V)
    (hxU_pos : 1 ≤ countGe w.a' U) :
    countGe w.a' U + countGe w.b' V - 1 - w.w_star ≤ tauAB ctx.H (U - 1) (V - 1) := by
  have hs_le : w.a'.length ≤ w.w_star := by omega
  have hcap := fitBdry_tau_uv_cap_ge w hs_le hU2 hV2 hxU_pos
  have hb3 : 3 * w.b_star ≤ 2 * w.w_star - 1 := by
    have h1 := htop.hbdry3 w.K_star w.hK
    have h2 := (ctx.hcomp w.K_star w.hK).hge
    have h3 := w.hK_card
    dsimp only [TrappedWitness.b_star, TrappedWitness.w_star] at h1 ⊢; omega
  have hUxU : U * countGe w.a' U ≤ w.w_star := by
    have hxU_s : countGe w.a' U ≤ w.a'.length := by
      rw [← countGe_one_eq_length w.ha']; exact countGe_antitone_nat w.a' (by omega)
    have hmul : (U - 1) * countGe w.a' U ≤ excessSum w.a' := mul_countGe_le_excessSum w.ha' hU2
    have h1 : U * countGe w.a' U = (U - 1) * countGe w.a' U + countGe w.a' U := by
      calc U * countGe w.a' U = ((U - 1) + 1) * countGe w.a' U := by rw [Nat.sub_add_cancel (by omega)]
        _ = (U - 1) * countGe w.a' U + countGe w.a' U := by rw [Nat.add_mul, one_mul]
    omega
  set t₀ := countGe w.a' U - 1
  set q := (2 * w.w_star + 1 - t₀ + (w.b_star - t₀)) / (V + 1)
  have hq_mul : (V + 1) * q ≤ 2 * w.w_star + 1 - t₀ + (w.b_star - t₀) := Nat.mul_div_le ..
  have h3x2 : 2 * countGe w.a' U ≤ w.w_star := by
    have : 2 * countGe w.a' U ≤ U * countGe w.a' U := Nat.mul_le_mul_right _ hU2
    omega
  -- We prove `(V + 1) * q ≤ (V + 1) * (w.w_star - t₀)`, whence `q ≤ w.w_star - t₀`.
  have hq_le : q ≤ w.w_star - t₀ := by
    suffices h : (V + 1) * q ≤ (V + 1) * (w.w_star - t₀) by
      exact Nat.le_of_mul_le_mul_left h (by omega)
    by_cases hV3 : 3 ≤ V
    · have hmul_sub : (V + 1) * (w.w_star - t₀) = (V + 1) * w.w_star - (V + 1) * t₀ :=
        Nat.mul_sub_left_distrib ..
      have ht0_le_w : t₀ ≤ w.w_star := by dsimp only [t₀]; omega
      have h2t0 : 2 * t₀ + 2 ≤ w.w_star := by dsimp only [t₀]; omega
      have hVt0 : (V + 1) * t₀ ≤ (V + 1) * (w.w_star / 2) :=
        Nat.mul_le_mul_left _ (by omega)
      have hV_lin : (V + 1) * (w.w_star - t₀) ≥ 2 * (w.w_star - t₀) + 2 * (w.w_star - t₀) := by
        have h4 : 4 ≤ V + 1 := by omega
        calc 2 * (w.w_star - t₀) + 2 * (w.w_star - t₀) = 4 * (w.w_star - t₀) := by ring
          _ ≤ (V + 1) * (w.w_star - t₀) := Nat.mul_le_mul_right _ h4
      omega
    · have hV_eq : V = 2 := by omega
      have hU3 : 3 ≤ U := by omega
      have h3xU : 3 * countGe w.a' U ≤ w.w_star := by
        have : 3 * countGe w.a' U ≤ U * countGe w.a' U := Nat.mul_le_mul_right _ hU3
        omega
      subst hV_eq
      dsimp only [t₀] at hq_mul ⊢
      omega
  dsimp only [t₀, q] at hcap hq_le
  omega

/-! ### 3. Closure of `b* ≤ 3` when Not Blue-Triggered (`∀ V ∈ Icc 2 D, y_V ≤ q_V`) -/

/-- Under `hnoRedFB`, if `w.b_star ≤ 3` and no `V ∈ Icc 2 ctx.D` is Blue-triggered
(`∀ V ∈ Icc 2 ctx.D, countGe w.b' V ≤ gap2Q w.w_star w.b_star V`), then `ctx.Goal` holds. -/
lemma fitBdry_t_gt_w_bstar_le3_noTrig_close (ctx : CaseIICtx) (htop : CaseIITopData ctx)
    {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hu1 : w.u = 1)
    (hfitA : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card)
    (hnotZO₀ : ¬ IsZOCovered ctx h₀)
    (hb_notfit : w.K_star.card < 2 * w.b'.length + excessSum w.b')
    (ht_gt : w.w_star + 1 ≤ w.b'.length)
    {h₁ : ℕ} (hh₁ : h₁ ∈ Finset.Icc 2 ctx.D) (hnotZO₁ : ¬ IsZOCovered ctx h₁)
    (hgt₁ : ctx.Δ + (countGe w.b' h₁ - (w.w_star + 1 - w.a'.length)) < layerW ctx.F h₁)
    (hnoRedFB : ∀ h ∈ ctx.T, ¬ IsZOCovered ctx h → ∀ w_R : TrappedWitness ctx h, w_R.v ≠ 1)
    (hb3 : w.b_star ≤ 3)
    (hnoBlueTrig : ∀ V ∈ Finset.Icc 2 ctx.D, countGe w.b' V ≤ gap2Q w.w_star w.b_star V) :
    ctx.Goal := by
  have hD5 := ctx.hD5
  have hk0 : ctx.k = 0 := htop.hk0
  have hEa_lt_c := fitBdry_Ea_lt_c w hu1 hfitA hnotZO₀
  have hx2_Ea : countGe w.a' 2 ≤ excessSum w.a' := by
    simpa using mul_countGe_le_excessSum w.ha' (by decide : 2 ≤ 2)
  have hx2_s : countGe w.a' 2 ≤ w.a'.length := by
    rw [← countGe_one_eq_length w.ha']; exact countGe_antitone_nat w.a' (by decide)
  have h2x2_le : 2 * countGe w.a' 2 ≤ w.w_star := by omega
  have hy2_small : 3 * countGe w.b' 2 ≤ 2 * w.w_star + 4 := by
    have hq := hnoBlueTrig 2 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    have hmul := gap2Q_mul_le w.w_star w.b_star 2
    have h3 : 3 * countGe w.b' 2 ≤ 3 * gap2Q w.w_star w.b_star 2 := Nat.mul_le_mul_left 3 hq
    omega
  have hno_V3_ZO : ∀ V ∈ Finset.Icc 3 ctx.D, IsZOCovered ctx V → V + 1 ∈ Finset.Icc 3 ctx.D →
      ¬ IsZOCovered ctx (V + 1) →
      layerW ctx.F (V + 1) ≤ ctx.Δ + (countGe w.b' (V + 1) - (w.w_star + 1 - w.a'.length)) := by
    intro V hV _ hV1 hnotZO_V1
    have hV3 := (Finset.mem_Icc.mp hV).1
    have hVD := (Finset.mem_Icc.mp hV).2
    have hV_I2 : V ∈ Finset.Icc 2 ctx.D := Finset.mem_Icc.mpr ⟨by omega, hVD⟩
    have hV1_I2 : V + 1 ∈ Finset.Icc 2 ctx.D := Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hV1).2⟩
    obtain ⟨U, V', hU1, hV'2, hUV, hle⟩ := fitBdry_nonZO_uv_of_noRedFB hk0 w hnoRedFB hV1_I2 hnotZO_V1
    by_cases hU_eq1 : U = 1
    · have hV'_eq : V' = V + 1 := by omega
      rw [hU_eq1, hV'_eq, countGe_one_eq_length w.ha'] at hle; omega
    · have hU2 : 2 ≤ U := by omega
      have hWh_gt : ctx.Δ < layerW ctx.F (V + 1) := by
        by_contra hleΔ; push Not at hleΔ
        exact hnotZO_V1 ⟨0, V, by omega, Or.inl rfl, by omega⟩
      have hxU_le2 : countGe w.a' U ≤ countGe w.a' 2 := countGe_antitone_nat w.a' hU2
      by_cases hU_eq2 : U = 2
      · have hV'_eq : V' = V := by omega
        have hq := hnoBlueTrig V hV_I2
        have hmul := gap2Q_mul_le w.w_star w.b_star V
        have h4 : 4 * countGe w.b' V ≤ (V + 1) * gap2Q w.w_star w.b_star V :=
          le_trans (Nat.mul_le_mul_right _ (by omega : 4 ≤ V + 1)) (Nat.mul_le_mul_left _ hq)
        rw [hU_eq2, hV'_eq] at hle; omega
      · have hU3 : 3 ≤ U := by omega
        have h3xU : 3 * countGe w.a' U ≤ w.w_star := by
          have hmul : (U - 1) * countGe w.a' U ≤ excessSum w.a' := mul_countGe_le_excessSum w.ha' hU2
          have h2x : 2 * countGe w.a' U ≤ (U - 1) * countGe w.a' U := Nat.mul_le_mul_right _ (by omega)
          have hx_s : countGe w.a' U ≤ w.a'.length := by
            rw [← countGe_one_eq_length w.ha']; exact countGe_antitone_nat w.a' (by omega)
          omega
        have hy_le2 : countGe w.b' V' ≤ countGe w.b' 2 := countGe_antitone_nat w.b' hV'2
        omega
  exact fitBdry_t_gt_w_y2_small_close ctx htop w hu1 hfitA hnotZO₀ hb_notfit ht_gt
    hh₁ hnotZO₁ hgt₁ hnoRedFB hy2_small hno_V3_ZO

end Erdos561
