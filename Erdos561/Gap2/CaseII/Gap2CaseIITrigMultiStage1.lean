module

public import Erdos561.Gap2.CaseII.Gap2CaseIITrigMultiStage1Mid

public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

noncomputable section

private lemma stage1_layer2_split (c : CaseIICtx) (hk0 : c.k = 0)
    {K_max : Finset (Fin c.N)} (hK_max : K_max ∈ c.Ks) (hK_max_ge : ∀ K ∈ c.Ks, K.card ≤ K_max.card)
    {h_rem : ℕ} (hF'2_ge : layerW c.F h_rem - c.Δ ≤ layerW c.F' 2) :
    (layerW c.F 2 ≤ c.Δ + layerW c.F' 2 + ((8 * (K_max.card / 2) + 1) / 9 - 1 - (layerW c.F h_rem - c.Δ))) ∨
      (∃ α₂ β₂, α₂ + β₂ = 1 ∧ layerW c.F 2 + (bdryDef c.G c.D K_max + 4) / 6 ≤ c.Δ + tauAB c.H α₂ β₂) := by
  have hKb := c.hK_bounds hK_max
  by_cases h2T : 2 ∈ c.T
  · let w₂ := c.witness_of_mem_T h2T
    have hKb2 := c.hK_bounds w₂.hK
    have h3b2' : 3 * w₂.b_star + 2 ≤ 2 * w₂.w_star := (hK_bounds_3b_add2_le c w₂.hK).1
    have hw2_le : w₂.w_star ≤ K_max.card / 2 := Nat.div_le_div_right (hK_max_ge w₂.K_star w₂.hK)
    have hwb := (w_sub_q2_of_b c.hD5 hKb.1 hKb2.2.2.2 hKb2.1).2
    have ⟨hW2_sub, _⟩ := w₂.hWh_sub_Δ
    have ⟨hx2, hy2⟩ := trappedWitness_xy_le_wstar hk0 w₂
    rcases (show (w₂.u = 1 ∧ w₂.v = 2) ∨ (w₂.u = 2 ∧ w₂.v = 1) by
      have := w₂.hu1; have := w₂.hv1; have := w₂.huv; omega) with ⟨hu1, _⟩ | ⟨_, hv1⟩
    · by_cases hgt : (2 * w₂.w_star + 1 + w₂.b_star) / 3 < w₂.y_v
      · right; refine ⟨0, 1, rfl, ?_⟩
        have h1 := bdry_y_gt_q_zo_surp w₂ hu1 hgt
        norm_num at h1; dsimp only [TrappedWitness.w_star, TrappedWitness.b_star] at h1; omega
      · left
        have h3q2 : 3 * ((2 * w₂.w_star + 1 + w₂.b_star) / 3) ≤ 2 * w₂.w_star + 1 + w₂.b_star := Nat.mul_div_le _ 3
        have h9 : 9 * ((8 * (K_max.card / 2) + 1) / 9) + 8 ≥ 8 * (K_max.card / 2) + 1 := by omega
        omega
    · by_cases hgt : (2 * w₂.w_star + 1 + w₂.b_star) / 3 < w₂.x_u
      · right; refine ⟨1, 0, rfl, ?_⟩
        have h1 := bdry_x_gt_q_zo_surp w₂ hv1 hgt
        norm_num at h1; dsimp only [TrappedWitness.w_star, TrappedWitness.b_star] at h1; omega
      · left
        have h3q2 : 3 * ((2 * w₂.w_star + 1 + w₂.b_star) / 3) ≤ 2 * w₂.w_star + 1 + w₂.b_star := Nat.mul_div_le _ 3
        have h9 : 9 * ((8 * (K_max.card / 2) + 1) / 9) + 8 ≥ 8 * (K_max.card / 2) + 1 := by omega
        omega
  · left
    have hle2 : layerW c.F 2 ≤ c.Δ + layerW c.F' 2 := by
      by_contra hgt; push Not at hgt
      exact h2T (mem_trappedLayers_iff.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by have := c.hD5; omega⟩, hgt⟩)
    omega

private lemma stage1_close_opt1_s1 (c : CaseIICtx) (hnoFB : ¬ HasFitBdry c)
    {h_rem s₀ s₁ S3 S1 tgt : ℕ} (hhrem4 : 4 ≤ h_rem) (hhrem_lt_s0 : h_rem < s₀) (hs0_lt_s1 : s₀ < s₁) (hs₁D : s₁ ≤ c.D)
    (hzo_mid : ∀ h ∈ Finset.Icc 4 (s₀ - 1), IsZOCovered c h)
    (hS3 : layerW c.F 3 + S3 ≤ c.Δ + tauAB c.H 1 1)
    (w₀ : TrappedWitness c s₀) (hu₀ : 2 ≤ w₀.u) (hv₀ : 2 ≤ w₀.v)
    (hS₀ : layerW c.F s₀ + tgt ≤ c.Δ + tauAB c.H (w₀.u - 1) (w₀.v - 1))
    (w₁ : TrappedWitness c s₁) (hu₁ : 2 ≤ w₁.u) (hv₁ : 2 ≤ w₁.v)
    (hS₁ : layerW c.F s₁ + S1 ≤ c.Δ + tauAB c.H (w₁.u - 1) (w₁.v - 1))
    (hpay : layerW c.F h_rem + 1 ≤ c.Δ + S3 + tgt + S1 + c.Bonus) : c.Goal := by
  have htau_hi : ∀ h ∈ Finset.Icc (h_rem + 1) c.D, HasTauBound c h := fun h hh =>
    trig_all_hasTauBound c hnoFB (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩)
  refine trig_close_M1_tau11_skip c hhrem4 (by omega) (isZOCovered_two_of_noFB c hnoFB)
    (fun h hh => hzo_mid h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; omega⟩))
    (fun h => if h = s₀ then tgt else if h = s₁ then S1 else 0)
    (fun h hh => by
      by_cases h1 : h = s₀
      · subst h1; simp only [↓reduceIte]; exact ⟨w₀.u - 1, w₀.v - 1, by have := w₀.huv; omega, hS₀⟩
      · by_cases h2 : h = s₁
        · subst h2; simp only [h1, ↓reduceIte]; exact ⟨w₁.u - 1, w₁.v - 1, by have := w₁.huv; omega, hS₁⟩
        · simp only [h1, h2, ↓reduceIte, add_zero]; exact htau_hi h hh) ?_
  have hs₀_m : s₀ ∈ Finset.Icc (h_rem + 1) c.D := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hs₁_m : s₁ ∈ (Finset.Icc (h_rem + 1) c.D).erase s₀ :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, hs₁D⟩⟩
  have hsum_ge : tgt + S1 ≤ ∑ h ∈ Finset.Icc (h_rem + 1) c.D, (if h = s₀ then tgt else if h = s₁ then S1 else 0) := by
    rw [← Finset.add_sum_erase _ _ hs₀_m, if_pos rfl]
    rw [← Finset.add_sum_erase _ _ hs₁_m, if_neg (by omega), if_pos rfl]; omega
  linarith only [hS3, hsum_ge, hpay]

private lemma sum_Icc_two_ite {M a b : ℕ} (hM3 : 3 ≤ M) :
    ∑ h ∈ Finset.Icc 1 M, (if h = 2 then a else if h = 3 then b else 0) = a + b := by
  have h2_m : 2 ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have h3_m : 3 ∈ (Finset.Icc 1 M).erase 2 := Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, hM3⟩⟩
  rw [← Finset.add_sum_erase _ _ h2_m, if_pos rfl]
  rw [← Finset.add_sum_erase _ _ h3_m, if_neg (by omega), if_pos rfl]
  have h0 : ∑ x ∈ ((Finset.Icc 1 M).erase 2).erase 3, (if x = 2 then a else if x = 3 then b else 0) = 0 :=
    Finset.sum_eq_zero (fun x hx => by
      have h3ne := (Finset.mem_erase.mp hx).1
      have h2ne := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      simp only [h2ne, h3ne, ↓reduceIte])
  rw [h0, add_zero]

private lemma stage1_close_duel (c : CaseIICtx) (hnoFB : ¬ HasFitBdry c)
    {h_rem s₀ S3 E2m E3m : ℕ} (hhrem4 : 4 ≤ h_rem) (hhrem_lt_s0 : h_rem < s₀) (hs₀D : s₀ ≤ c.D)
    (hzo_mid : ∀ h ∈ Finset.Icc 4 (s₀ - 1), IsZOCovered c h)
    (hmid_notT : ∀ h ∈ Finset.Icc 4 (s₀ - 1), h ∉ c.T)
    (hzo_above : ∀ h ∈ Finset.Icc (s₀ + 1) c.D, IsZOCovered c h)
    (hS3 : layerW c.F 3 + S3 ≤ c.Δ + tauAB c.H 1 1)
    (hE3_ub : layerW c.F 3 - c.Δ ≤ E3m)
    (hF'3_ge : layerW c.F h_rem - c.Δ ≤ layerW c.F' 3)
    (hdef2 : layerW c.F 2 ≤ c.Δ + layerW c.F' 2 + (E2m - (layerW c.F h_rem - c.Δ)))
    (w₀ : TrappedWitness c s₀) (hu₀ : 2 ≤ w₀.u) (hv₀ : 2 ≤ w₀.v) (h2_s₀ : w₀.u = 2 ∨ w₀.v = 2)
    (hS₀ : let sl := Nat.log 2 (s₀ - 1) + 1
      let tgt := max (max (sl - c.Bonus) ((E2m + sl - S3 - 2 * c.Bonus + 1) / 2))
        (max ((E3m + sl - S3 - 2 * c.Bonus + 1) / 2) ((E2m + E3m + sl - 2 * S3 - 3 * c.Bonus + 2) / 3))
      layerW c.F s₀ + tgt ≤ c.Δ + tauAB c.H (w₀.u - 1) (w₀.v - 1)) : c.Goal := by
  set sl := Nat.log 2 (s₀ - 1) + 1
  set t1 := sl - c.Bonus
  set t2 := (E2m + sl - S3 - 2 * c.Bonus + 1) / 2
  set t3 := (E3m + sl - S3 - 2 * c.Bonus + 1) / 2
  set t4 := (E2m + E3m + sl - 2 * S3 - 3 * c.Bonus + 2) / 3
  set tgt := max (max t1 t2) (max t3 t4)
  have hS₀' : layerW c.F s₀ + tgt ≤ c.Δ + tauAB c.H (w₀.u - 1) (w₀.v - 1) := hS₀
  by_cases hOpt1 : layerW c.F h_rem + 1 ≤ c.Δ + S3 + tgt + c.Bonus
  · have htau_hi : ∀ h ∈ Finset.Icc (h_rem + 1) c.D, HasTauBound c h := fun h hh =>
      trig_all_hasTauBound c hnoFB (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩)
    refine trig_close_M1_tau11_skip c hhrem4 (by omega) (isZOCovered_two_of_noFB c hnoFB)
      (fun h hh => hzo_mid h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; omega⟩))
      (fun h => if h = s₀ then tgt else 0)
      (fun h hh => by
        by_cases h1 : h = s₀
        · subst h1; simp only [↓reduceIte]; exact ⟨w₀.u - 1, w₀.v - 1, by have := w₀.huv; omega, hS₀'⟩
        · simp only [h1, ↓reduceIte, add_zero]; exact htau_hi h hh) ?_
    have hs₀_m : s₀ ∈ Finset.Icc (h_rem + 1) c.D := Finset.mem_Icc.mpr ⟨by omega, hs₀D⟩
    simp only [Finset.sum_ite_eq', hs₀_m, ↓reduceIte]
    linarith only [hS3, hOpt1]
  · set d2 := E2m - (layerW c.F h_rem - c.Δ)
    set d3 := E3m - (layerW c.F h_rem - c.Δ)
    refine trig_close_topTau_zero_allM_exp_def c (M := s₀ - 1) (α₀ := w₀.u - 1) (β₀ := w₀.v - 1)
      (by omega) (by omega) (by omega) (by omega) (by have := w₀.huv; omega)
      (fun h => if h = 2 then d2 else if h = 3 then d3 else 0)
      (fun h hh => by
        by_cases h2 : h = 2
        · subst h2; simp only [↓reduceIte]; exact hdef2
        · by_cases h3 : h = 3
          · subst h3; simp only [h2, ↓reduceIte]
            have h3le := (le_tsub_add (a := c.Δ) (b := layerW c.F 3)).trans_eq (add_comm _ _)
            have hd3 : E3m ≤ (layerW c.F h_rem - c.Δ) + d3 :=
              (le_tsub_add (a := layerW c.F h_rem - c.Δ) (b := E3m)).trans_eq (add_comm _ _)
            linarith only [h3le, hE3_ub, hd3, hF'3_ge]
          · simp only [h2, h3, ↓reduceIte, add_zero]
            by_cases h1 : h = 1
            · subst h1; exact c.h1_untrapped
            · have hnotT := hmid_notT h (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩)
              by_contra hgt; push Not at hgt
              exact hnotT (mem_trappedLayers_iff.mpr ⟨Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, by have := (Finset.mem_Icc.mp hh).2; omega⟩, hgt⟩))
      (fun h hh => hzo_above h (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩)) ?_
    rw [sum_Icc_two_ite (by omega : 3 ≤ s₀ - 1), show s₀ - 1 + 1 = s₀ by omega,
      if_pos (by rcases h2_s₀ with h | h <;> omega), add_zero]
    have ht1 : t1 ≤ tgt := le_trans (le_max_left ..) (le_max_left ..)
    have ht2 : t2 ≤ tgt := le_trans (le_max_right ..) (le_max_left ..)
    have ht3 : t3 ≤ tgt := le_trans (le_max_left ..) (le_max_right ..)
    have ht4 : t4 ≤ tgt := le_trans (le_max_right ..) (le_max_right ..)
    have hEhr_gt : S3 + tgt + c.Bonus ≤ layerW c.F h_rem - c.Δ := by
      push Not at hOpt1; omega
    have hpay_duel : d2 + d3 + sl ≤ tgt + c.Bonus := by
      clear hzo_mid hmid_notT hzo_above hS3 hE3_ub hF'3_ge hdef2 hS₀ hS₀' hOpt1 h2_s₀
      dsimp only [d2, d3, t1, t2, t3, t4] at ht1 ht2 ht3 ht4 ⊢; omega
    change layerW c.F s₀ + (d2 + d3) + sl ≤ _
    linarith only [hS₀', hpay_duel]

private lemma stage1_half_S2_arith {w b Gt : ℕ}
    (_hw3 : 3 ≤ w) (h3b2 : 3 * b + 2 ≤ 2 * w) (_hb1 : 1 ≤ b) (hGt : b ≤ 6 * Gt + 1) :
    ((2 * w + 1 + b) / 3 + (2 * w + 1 + b) / 5 - 1 - w) + 1 ≤
      (w + Gt - (2 * w + 1 + b / 2) / 3) + (b + 4) / 6 + 2 := by
  have h3q := Nat.mul_div_le (2 * w + 1 + b) 3
  have h5q := Nat.mul_div_le (2 * w + 1 + b) 5
  have hqh := Nat.mul_div_le (2 * w + 1 + b / 2) 3
  have h2b := Nat.mul_div_le b 2
  have h6b : b + 4 ≤ 6 * ((b + 4) / 6) + 5 := by omega
  omega

private lemma stage1_branch1 (c : CaseIICtx) (htop : CaseIITopData c) (hnoFB : ¬ HasFitBdry c)
    {K_max : Finset (Fin c.N)} (hK_max : K_max ∈ c.Ks)
    (hnt : 1 ≤ exactRemQKCount c.n (K_max.card / 2) (bdryDef c.G c.D K_max) c.k 1)
    (hrem_surp' : layerW c.F 3 + (K_max.card / 2 - (2 * (K_max.card / 2) + 1 + bdryDef c.G c.D K_max) / 3) ≤
      c.Δ + layerW (c.F_red K_max) 3)
    {h_rem s₀ Gt : ℕ} (hs₀_lo : 4 ≤ s₀) (hs₀_hi : s₀ ≤ c.D) (hs₀_le : s₀ ≤ h_rem)
    (hlow_rem : ∀ h ∈ Finset.Icc 1 (h_rem - 1), layerW c.F h ≤ c.Δ + layerW (c.F_red K_max) h)
    (hbad_to_w : ∀ s, 4 ≤ s → s ≤ c.D → ¬ IsZOCovered c s →
      ∃ ws : TrappedWitness c s, ws.K_star = K_max ∧ IsNoTrigBounded ws)
    (hbGt_or : bdryDef c.G c.D K_max = 0 ∨ bdryDef c.G c.D K_max ≤ 6 * Gt + 1)
    (w₀ : TrappedWitness c s₀) (hK₀ : w₀.K_star = K_max) (hNT₀ : IsNoTrigBounded w₀) (hs₀_notZ : ¬ IsZOCovered c s₀)
    (hE₀_gt_xy : (K_max.card / 2 + Gt - (2 * (K_max.card / 2) + 1 + bdryDef c.G c.D K_max) / 3) + c.Bonus <
      (w₀.x_u + w₀.y_v - 1 - K_max.card / 2) + 1) : c.Goal := by
  set w := K_max.card / 2
  set b := bdryDef c.G c.D K_max
  have hKb := c.hK_bounds hK_max
  have hw3 : 3 ≤ w := hKb.2.2.1
  have h3b2 : 3 * b + 2 ≤ 2 * w := (hK_bounds_3b_add2_le c hK_max).1
  have hbon1 := c.hBonus_pos
  have hbon2 : 1 ≤ b → 2 ≤ c.Bonus := fun hb => bonus_ge2_of_bdry_pos c htop hK_max hb
  have hw₀_eq : w₀.w_star = w := by simp [TrappedWitness.w_star, hK₀, w]
  have hb₀_eq : w₀.b_star = b := by simp [TrappedWitness.b_star, hK₀, b]
  have hu₀ := hNT₀.1; have hv₀ := hNT₀.2.1; have huv₀ := w₀.huv
  have ⟨hW0_sub, _⟩ := w₀.hWh_sub_Δ
  have hW0_eq : layerW c.F s₀ - c.Δ = w₀.x_u + w₀.y_v - 1 - w := by rw [← hw₀_eq]; exact hW0_sub
  have hnotEE₀ : ¬ (Even (w₀.u - 1) ∧ Even (w₀.v - 1)) := fun hEE =>
    hs₀_notZ ⟨w₀.u - 1, w₀.v - 1, by omega, Or.inr (Or.inr hEE), noTrig_layerW_le_add_tauAB c w₀.hhT w₀ hu₀ hv₀⟩
  have hx₀_lo : 2 ≤ w₀.x_u := by have := w₀.hxu_lo; dsimp only [TrappedWitness.x_u, TrappedWitness.a', TrappedWitness.W₁]; omega
  have hy₀_lo : 2 ≤ w₀.y_v := w₀.hyv_lo
  have hx₀_hi : w₀.x_u ≤ (2 * w + 1 + b) / (w₀.u + 1) := by simpa only [hw₀_eq, hb₀_eq] using hNT₀.2.2.1
  have hy₀_hi : w₀.y_v ≤ (2 * w + 1 + b) / (w₀.v + 1) := by simpa only [hw₀_eq, hb₀_eq] using hNT₀.2.2.2
  have hlow_s₀ : ∀ h ∈ Finset.Icc 1 (s₀ - 1), layerW c.F h ≤ c.Δ + layerW (c.F_red K_max) h := fun h hh =>
    hlow_rem h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; omega⟩)
  set BadHi := (Finset.Icc (s₀ + 1) c.D).filter (fun h => ¬ IsZOCovered c h)
  by_cases hs₀4 : s₀ = 4
  · by_cases hE4_gt : (w - (2 * w + 1 + b) / 3) + c.Bonus < w₀.x_u + w₀.y_v - 1 - w
    · obtain ⟨GR, GB, bR, bB, hbRB, hbG, _, hRed, hBlue⟩ := witness_multi_smart_bRB_full htop w₀ hu₀ hv₀
      rw [hb₀_eq] at hbRB hbG
      set tgt := (w₀.x_u + w₀.y_v - 1 - w) + 1 - (w - (2 * w + 1 + b) / 3) - c.Bonus
      have hS4 : layerW c.F s₀ + tgt ≤ c.Δ + tauAB c.H (w₀.u - 1) (w₀.v - 1) := by
        rcases (show (w₀.u = 3 ∧ w₀.v = 2) ∨ (w₀.u = 2 ∧ w₀.v = 3) by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have har := trig_A1a_M3_arith hw3 (by omega) hbRB hbG hbon1 hbon2 hx₀_lo hy₀_lo
            (by simpa [h1] using hx₀_hi) (by simpa [h2] using hy₀_hi) hE4_gt
          exact apply_bRB_choice w₀ hRed hBlue (by dsimp only [tgt]; simpa only [hw₀_eq, h1, h2] using har)
        · have har := trig_A1a_M3_arith hw3 (by omega) (bR := bB) (bB := bR) (by omega)
            (GR := GB) (GB := GR) (by rcases hbG with h | h; exact Or.inl h; exact Or.inr (by omega))
            hbon1 hbon2 hy₀_lo hx₀_lo (by simpa [h2] using hy₀_hi) (by simpa [h1] using hx₀_hi)
            (by simpa only [add_comm w₀.y_v w₀.x_u] using hE4_gt)
          exact apply_bRB_choice_symm w₀ hRed hBlue
            (by dsimp only [tgt]; simpa only [hw₀_eq, h1, h2, add_comm w₀.y_v w₀.x_u] using har)
      by_cases hBadHi_ne : BadHi.Nonempty
      · set s₁ := BadHi.min' hBadHi_ne
        have ⟨hs₁_I, _⟩ := Finset.mem_filter.mp (Finset.min'_mem BadHi hBadHi_ne)
        have ⟨hs₁_lo, hs₁_hi⟩ := Finset.mem_Icc.mp hs₁_I
        have hzo_hi : ∀ h ∈ Finset.Icc 5 (s₁ - 1), IsZOCovered c h := fun h hh => by
          by_contra hnz
          have hm : h ∈ BadHi := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, by have := (Finset.mem_Icc.mp hh).2; omega⟩, hnz⟩
          have hle : s₁ ≤ h := Finset.min'_le BadHi h hm
          have hlt := (Finset.mem_Icc.mp hh).2; omega
        have hWs₁_le : layerW c.F s₁ ≤ layerW c.F s₀ := layerW_shiftFam_antitone c.hn c.hm c.hS (by omega) (by omega)
        refine remRed_close_topTau_skip_alpha1 c hK_max hnt (M := 3) (s := s₁) (α₀ := w₀.u - 1) (β₀ := w₀.v - 1)
          (h_t := 3) (S_rem := w - (2 * w + 1 + b) / 3) le_rfl (by omega) hs₁_hi (by omega) (by omega) (by omega) le_rfl
          (fun h hh => hlow_s₀ h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; omega⟩))
          hrem_surp' hzo_hi (fun _ => 0) (fun h hh => by
            simp only [add_zero]
            exact trig_all_hasTauBound c hnoFB (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩)) ?_
        simp only [Finset.sum_const_zero, add_zero, ↓reduceIte]
        rw [show (3 + 1 : ℕ) = s₀ by omega]
        have h1 : (layerW c.F s₀ - c.Δ) + 1 ≤ (w - (2 * w + 1 + b) / 3) + tgt + c.Bonus := by
          rw [hW0_eq]; dsimp only [tgt]; omega
        linarith only [hS4, hWs₁_le, h1, (le_tsub_add (a := c.Δ) (b := layerW c.F s₀)).trans_eq (add_comm _ _)]
      · have hzo_all : ∀ h ∈ Finset.Icc 5 c.D, IsZOCovered c h := fun h hh => by
          by_contra hnz
          exact hBadHi_ne ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩, hnz⟩⟩
        refine remRed_close_topTau_zero_alpha1 c hK_max hnt (M := 3) (α₀ := w₀.u - 1) (β₀ := w₀.v - 1)
          (h_t := 3) (S_rem := w - (2 * w + 1 + b) / 3) le_rfl (by omega) (by omega) (by omega) (by omega) le_rfl
          (fun h hh => hlow_s₀ h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; omega⟩))
          hrem_surp' hzo_all ?_
        simp only [↓reduceIte]; rw [show (3 + 1 : ℕ) = s₀ by omega]
        have htau0 := noTrig_layerW_le_add_tauAB c w₀.hhT w₀ hu₀ hv₀
        linarith only [htau0, hbon1]
    · have hGt0 : Gt = 0 := by
        push Not at hE4_gt
        have h3q := Nat.mul_div_le (2 * w + 1 + b) 3
        have hq3_le : (2 * w + 1 + b) / 3 ≤ w := by linarith only [h3q, h3b2, hw3]
        have hadd : w + Gt - (2 * w + 1 + b) / 3 = (w - (2 * w + 1 + b) / 3) + Gt := by omega
        linarith only [hE₀_gt_xy, hE4_gt, hadd]
      have hb_le1 : b ≤ 1 := by rcases hbGt_or with h | h <;> omega
      have htau0 := noTrig_layerW_le_add_tauAB c w₀.hhT w₀ hu₀ hv₀
      by_cases hBadHi_ne : BadHi.Nonempty
      · set s₁ := BadHi.min' hBadHi_ne
        have ⟨hs₁_I, hs₁_notZ⟩ := Finset.mem_filter.mp (Finset.min'_mem BadHi hBadHi_ne)
        have ⟨hs₁_lo, hs₁_hi⟩ := Finset.mem_Icc.mp hs₁_I
        have hzo_hi : ∀ h ∈ Finset.Icc 5 (s₁ - 1), IsZOCovered c h := fun h hh => by
          by_contra hnz
          have hm : h ∈ BadHi := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, by have := (Finset.mem_Icc.mp hh).2; omega⟩, hnz⟩
          have hle : s₁ ≤ h := Finset.min'_le BadHi h hm
          have hlt := (Finset.mem_Icc.mp hh).2; omega
        obtain ⟨w₁, hK₁, hNT₁⟩ := hbad_to_w s₁ (by omega) hs₁_hi hs₁_notZ
        have hEs₁_pay : (layerW c.F s₁ - c.Δ) + 1 ≤ (w - (2 * w + 1 + b) / 3) + c.Bonus := by
          have hw₁_eq : w₁.w_star = w := by simp [TrappedWitness.w_star, hK₁, w]
          have hb₁_eq : w₁.b_star = b := by simp [TrappedWitness.b_star, hK₁, b]
          have ⟨hW1_sub, _⟩ := w₁.hWh_sub_Δ
          have hu1 := hNT₁.1; have hv1 := hNT₁.2.1; have huv1 := w₁.huv
          have hnotEE1 : ¬ (Even (w₁.u - 1) ∧ Even (w₁.v - 1)) := fun hEE =>
            hs₁_notZ ⟨w₁.u - 1, w₁.v - 1, by omega, Or.inr (Or.inr hEE), noTrig_layerW_le_add_tauAB c w₁.hhT w₁ hu1 hv1⟩
          have hx1 : w₁.x_u ≤ (2 * w + 1 + b) / (w₁.u + 1) := by simpa only [hw₁_eq, hb₁_eq] using hNT₁.2.2.1
          have hy1 : w₁.y_v ≤ (2 * w + 1 + b) / (w₁.v + 1) := by simpa only [hw₁_eq, hb₁_eq] using hNT₁.2.2.2
          have h3q := Nat.mul_div_le (2 * w + 1 + b) 3
          have h4q := Nat.mul_div_le (2 * w + 1 + b) 4
          have h5q := Nat.mul_div_le (2 * w + 1 + b) 5
          have hxy : w₁.x_u + w₁.y_v ≤ (2 * w + 1 + b) / 3 + (2 * w + 1 + b) / 5 := by
            by_cases h1 : w₁.u = 2
            · have := le_trans hy1 (Nat.div_le_div_left (by omega : 5 ≤ w₁.v + 1) (by omega)); rw [h1] at hx1; omega
            · by_cases h2 : w₁.v = 2
              · have := le_trans hx1 (Nat.div_le_div_left (by omega : 5 ≤ w₁.u + 1) (by omega)); rw [h2] at hy1; omega
              · have h4 : 4 ≤ w₁.u ∨ 4 ≤ w₁.v := by
                  by_contra hlt; push Not at hlt
                  exact hnotEE1 ⟨by rw [show w₁.u = 3 by omega]; decide, by rw [show w₁.v = 3 by omega]; decide⟩
                rcases h4 with h4 | h4
                · have := le_trans hx1 (Nat.div_le_div_left (by omega : 5 ≤ w₁.u + 1) (by omega))
                  have := le_trans hy1 (Nat.div_le_div_left (by omega : 4 ≤ w₁.v + 1) (by omega))
                  have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 3 ≤ 4) (by omega); omega
                · have := le_trans hx1 (Nat.div_le_div_left (by omega : 4 ≤ w₁.u + 1) (by omega))
                  have := le_trans hy1 (Nat.div_le_div_left (by omega : 5 ≤ w₁.v + 1) (by omega))
                  have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 3 ≤ 4) (by omega); omega
          have hW1_eq : layerW c.F s₁ - c.Δ = w₁.x_u + w₁.y_v - 1 - w := by rw [← hw₁_eq]; exact hW1_sub
          have hq3_le : (2 * w + 1 + b) / 3 ≤ w := by linarith only [h3q, h3b2, hw3]
          rw [hW1_eq]; zify [hq3_le] at h3q h4q h5q ⊢; omega
        refine remRed_close_topTau_skip_alpha1 c hK_max hnt (M := 3) (s := s₁) (α₀ := w₀.u - 1) (β₀ := w₀.v - 1)
          (h_t := 3) (S_rem := w - (2 * w + 1 + b) / 3) le_rfl (by omega) hs₁_hi (by omega) (by omega) (by omega) le_rfl
          (fun h hh => hlow_s₀ h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; omega⟩))
          hrem_surp' hzo_hi (fun _ => 0) (fun h hh => by
            simp only [add_zero]
            exact trig_all_hasTauBound c hnoFB (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩)) ?_
        simp only [Finset.sum_const_zero, add_zero, ↓reduceIte]
        rw [show (3 + 1 : ℕ) = s₀ by omega]
        linarith only [htau0, hEs₁_pay, (le_tsub_add (a := c.Δ) (b := layerW c.F s₁)).trans_eq (add_comm _ _)]
      · have hzo_all : ∀ h ∈ Finset.Icc 5 c.D, IsZOCovered c h := fun h hh => by
          by_contra hnz
          exact hBadHi_ne ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩, hnz⟩⟩
        refine remRed_close_topTau_zero_alpha1 c hK_max hnt (M := 3) (α₀ := w₀.u - 1) (β₀ := w₀.v - 1)
          (h_t := 3) (S_rem := w - (2 * w + 1 + b) / 3) le_rfl (by omega) (by omega) (by omega) (by omega) le_rfl
          (fun h hh => hlow_s₀ h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; omega⟩))
          hrem_surp' hzo_all ?_
        simp only [↓reduceIte]; rw [show (3 + 1 : ℕ) = s₀ by omega]
        linarith only [htau0, hbon1]
  · have hs₀5 : 5 ≤ s₀ := by omega
    have hM_eq : s₀ - 1 + 1 = s₀ := by omega
    have h2 := stage1_s0_has_two h3b2 hbGt_or hbon1 hbon2 hu₀ hv₀ (by omega) hnotEE₀ hx₀_hi hy₀_hi hE₀_gt_xy
    have hGt_pos : 1 ≤ Gt := by
      by_contra h0; push Not at h0; have hGt0 : Gt = 0 := by omega
      have hb_le1 : b ≤ 1 := by rcases hbGt_or with h | h <;> omega
      have h3q : 3 * ((2 * w + 1 + b) / 3) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 3
      have h5q : 5 * ((2 * w + 1 + b) / 5) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 5
      have hxy : w₀.x_u + w₀.y_v ≤ (2 * w + 1 + b) / 3 + (2 * w + 1 + b) / 5 := by
        rcases h2 with h1 | h1
        · have := le_trans hy₀_hi (Nat.div_le_div_left (by omega : 5 ≤ w₀.v + 1) (by omega)); rw [h1] at hx₀_hi; omega
        · have := le_trans hx₀_hi (Nat.div_le_div_left (by omega : 5 ≤ w₀.u + 1) (by omega)); rw [h1] at hy₀_hi; omega
      have hq3_le : (2 * w + 1 + b) / 3 ≤ w := by linarith only [h3q, h3b2, hw3]
      have hE0 := hE₀_gt_xy; rw [hGt0, add_zero] at hE0
      zify [hq3_le] at h3q h5q hxy hE0; omega
    have hE_gt_strict : (w - (2 * w + 1 + b) / 3) + c.Bonus <
        (2 * w + 1 + b) / (w₀.u + 1) + (2 * w + 1 + b) / (w₀.v + 1) - 1 - w := by
      have h3q : 3 * ((2 * w + 1 + b) / 3) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 3
      have hq3_le : (2 * w + 1 + b) / 3 ≤ w := by linarith only [h3q, h3b2, hw3]
      have hadd : (w - (2 * w + 1 + b) / 3) + 1 ≤ w + Gt - (2 * w + 1 + b) / 3 := by omega
      have hxy_le : w₀.x_u + w₀.y_v - 1 - w ≤ (2 * w + 1 + b) / (w₀.u + 1) + (2 * w + 1 + b) / (w₀.v + 1) - 1 - w :=
        Nat.sub_le_sub_right (Nat.sub_le_sub_right (Nat.add_le_add hx₀_hi hy₀_hi) 1) w
      linarith only [hE₀_gt_xy, hadd, hxy_le]
    have har_slack := trig_A1a_Mge4_arith (u_t := 2) (u₁ := w₀.u) (v₁ := w₀.v) hw3 (by omega)
      le_rfl hu₀ hv₀ (by omega) hnotEE₀ hbon1 hbon2 hE_gt_strict
    have hMeq2 : w₀.u + w₀.v - 2 = s₀ - 1 := by omega
    rw [hMeq2] at har_slack
    have hiff : (3 ≤ s₀ - 1 ∧ (w₀.u - 1 = 1 ∨ w₀.v - 1 = 1)) ↔ (w₀.u = 2 ∨ w₀.v = 2) := by omega
    by_cases hBadHi_ne : BadHi.Nonempty
    · set s₁ := BadHi.min' hBadHi_ne
      have ⟨hs₁_I, hs₁_notZ⟩ := Finset.mem_filter.mp (Finset.min'_mem BadHi hBadHi_ne)
      have ⟨hs₁_lo, hs₁_hi⟩ := Finset.mem_Icc.mp hs₁_I
      have hzo_hi : ∀ h ∈ Finset.Icc (s₀ + 1) (s₁ - 1), IsZOCovered c h := fun h hh => by
        by_contra hnz
        have hm : h ∈ BadHi := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; omega⟩, hnz⟩
        have hle : s₁ ≤ h := Finset.min'_le BadHi h hm
        have hlt := (Finset.mem_Icc.mp hh).2; omega
      obtain ⟨w₁, hK₁, hNT₁⟩ := hbad_to_w s₁ (by omega) hs₁_hi hs₁_notZ
      have ⟨hEs₁_le, _⟩ := stage1_noTrig_ge6_E_le_halfb (by omega : 6 ≤ s₁) w₁ hK₁ hNT₁
      obtain ⟨GR, GB, bR, bB, hbRB, hbG, _, hRed, hBlue⟩ := witness_multi_smart_bRB_full htop w₀ hu₀ hv₀
      rw [hb₀_eq] at hbRB hbG
      have hS₀_hb : layerW c.F s₀ + (b - 1) / 2 ≤ c.Δ + tauAB c.H (w₀.u - 1) (w₀.v - 1) := by
        rcases h2 with hu2eq | hv2eq
        · have har := trig_s1_s0_ge5_halfb_arith hw3 h3b2 hbRB (dB := w₀.v + 1) (by omega)
            hbGt_or hbG hbon1 hbon2 hx₀_lo hy₀_lo (by simpa [hu2eq] using hx₀_hi) hy₀_hi hE₀_gt_xy
          rcases har with ht0 | hch
          · rw [ht0, add_zero]; exact noTrig_layerW_le_add_tauAB c w₀.hhT w₀ hu₀ hv₀
          · exact apply_bRB_choice w₀ hRed hBlue (by simpa only [hw₀_eq, hu2eq] using hch)
        · have har := trig_s1_s0_ge5_halfb_arith hw3 h3b2 (bR := bB) (bB := bR) (by omega)
            (dB := w₀.u + 1) (by omega) hbGt_or (GR := GB) (GB := GR)
            (by rcases hbG with h | h; exact Or.inl h; exact Or.inr (by omega))
            hbon1 hbon2 hy₀_lo hx₀_lo (by simpa [hv2eq] using hy₀_hi) hx₀_hi
            (by simpa only [add_comm w₀.y_v w₀.x_u] using hE₀_gt_xy)
          rcases har with ht0 | hch
          · rw [ht0, add_zero]; exact noTrig_layerW_le_add_tauAB c w₀.hhT w₀ hu₀ hv₀
          · exact apply_bRB_choice_symm w₀ hRed hBlue (by simpa only [hw₀_eq, hv2eq] using hch)
      refine remRed_close_topTau_skip_allM_exp c hK_max hnt (M := s₀ - 1) (s := s₁)
        (α₀ := w₀.u - 1) (β₀ := w₀.v - 1) (by omega) (by omega) hs₁_hi (by omega) (by omega) (by omega)
        (fun h => if h = 3 then w - (2 * w + 1 + b) / 3 else 0)
        (fun h hh => by
          by_cases h3 : h = 3
          · subst h3; simp only [↓reduceIte]; exact hrem_surp'
          · simp only [h3, ↓reduceIte, add_zero]; exact hlow_s₀ h hh)
        (fun h hh => hzo_hi h (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩))
        (fun _ => 0) (fun h hh => by
          simp only [add_zero]
          exact trig_all_hasTauBound c hnoFB (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩)) ?_
      have h3_mem : 3 ∈ Finset.Icc 1 (s₀ - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      simp only [Finset.sum_ite_eq', h3_mem, ↓reduceIte, Finset.sum_const_zero, add_zero, hM_eq, hiff]
      have hEs₁_le' : layerW c.F s₁ - c.Δ ≤ (b - 1) / 2 := hEs₁_le
      linarith only [har_slack, hS₀_hb, hEs₁_le', (le_tsub_add (a := c.Δ) (b := layerW c.F s₁)).trans_eq (add_comm _ _)]
    · have hzo_all : ∀ h ∈ Finset.Icc (s₀ + 1) c.D, IsZOCovered c h := fun h hh => by
        by_contra hnz; exact hBadHi_ne ⟨h, Finset.mem_filter.mpr ⟨hh, hnz⟩⟩
      refine remRed_close_topTau_zero_allM_exp c hK_max hnt (M := s₀ - 1)
        (α₀ := w₀.u - 1) (β₀ := w₀.v - 1) (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun h => if h = 3 then w - (2 * w + 1 + b) / 3 else 0)
        (fun h hh => by
          by_cases h3 : h = 3
          · subst h3; simp only [↓reduceIte]; exact hrem_surp'
          · simp only [h3, ↓reduceIte, add_zero]; exact hlow_s₀ h hh)
        (fun h hh => hzo_all h (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩)) ?_
      have h3_mem : 3 ∈ Finset.Icc 1 (s₀ - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      simp only [Finset.sum_ite_eq', h3_mem, ↓reduceIte, hM_eq, hiff]
      have htau0 := noTrig_layerW_le_add_tauAB c w₀.hhT w₀ hu₀ hv₀
      linarith only [har_slack, htau0]

set_option maxHeartbeats 400000 in
/-- Complete closure of Stage 1 (`h_trig = 3, w_trig = (2, 2), 4 ≤ h_rem`) for `caseII_triggered_multi_bad_open`. -/
theorem caseII_triggered_stage1_close (c : CaseIICtx) (htop : CaseIITopData c)
    (hnoFB : ¬ HasFitBdry c)
    {K_max : Finset (Fin c.N)} (hK_max : K_max ∈ c.Ks)
    (hK_max_ge : ∀ K ∈ c.Ks, K.card ≤ K_max.card)
    (hmax_trig : ∀ h ∈ c.T, 3 < h →
      IsZOCovered c h ∨ ∃ w : TrappedWitness c h, w.K_star = K_max ∧ IsNoTrigBounded w)
    (w_trig : TrappedWitness c 3) (hK_eq : w_trig.K_star = K_max)
    (hu2 : 2 ≤ w_trig.u) (hv2 : 2 ≤ w_trig.v)
    (htrig_red : gap2Q w_trig.w_star w_trig.b_star w_trig.u < w_trig.x_u)
    (hnt : 1 ≤ exactRemQKCount c.n (K_max.card / 2) (bdryDef c.G c.D K_max) c.k 1)
    (hrem_surp : layerW c.F 3 + (w_trig.w_star - gap2Q w_trig.w_star w_trig.b_star w_trig.u) ≤
      c.Δ + layerW (c.F_red K_max) 3)
    {h_rem : ℕ} (hhrem_lo : min w_trig.u w_trig.v + 1 ≤ h_rem) (hhrem_hi : h_rem ≤ c.D)
    (hhrem_ne : h_rem ≠ 3)
    (hhrem_lt : c.Δ + layerW (c.F_red K_max) h_rem < layerW c.F h_rem)
    (hlow_rem : ∀ h ∈ Finset.Icc 1 (h_rem - 1), layerW c.F h ≤ c.Δ + layerW (c.F_red K_max) h)
    (hbad_rem : ∃ h_bad ∈ Finset.Icc h_rem c.D, ¬ IsZOCovered c h_bad) :
    c.Goal := by
  have hk0 := htop.hk0
  have hu_t : w_trig.u = 2 := by have := w_trig.huv; omega
  have hv_t : w_trig.v = 2 := by have := w_trig.huv; omega
  have hhrem4 : 4 ≤ h_rem := by omega
  set w := K_max.card / 2
  set b := bdryDef c.G c.D K_max
  have hwt_eq : w_trig.w_star = w := by simp [TrappedWitness.w_star, hK_eq, w]
  have hbt_eq : w_trig.b_star = b := by simp [TrappedWitness.b_star, hK_eq, b]
  have hKb := c.hK_bounds hK_max
  have hw3 : 3 ≤ w := hKb.2.2.1
  have hD_le : c.D ≤ 2 * w := hKb.2.2.2
  have h3b2 : 3 * b + 2 ≤ 2 * w := (hK_bounds_3b_add2_le c hK_max).1
  have hbon1 := c.hBonus_pos
  have hbon2 : 1 ≤ b → 2 ≤ c.Bonus := fun hb => bonus_ge2_of_bdry_pos c htop hK_max hb
  have hrem_surp' : layerW c.F 3 + (w - (2 * w + 1 + b) / 3) ≤ c.Δ + layerW (c.F_red K_max) 3 := by
    rw [hwt_eq, hbt_eq, hu_t] at hrem_surp; unfold gap2Q at hrem_surp; exact hrem_surp
  have hq3_lt_xt : (2 * w + 1 + b) / 3 < w_trig.x_u := by
    rw [hwt_eq, hbt_eq, hu_t] at htrig_red; unfold gap2Q at htrig_red; exact htrig_red
  obtain ⟨GtR, GtB, bRt, bBt, hbRtBt, hbGt_or, _, htRed, htBlue⟩ :=
    witness_multi_smart_bRB_full htop w_trig hu2 hv2
  rw [hbt_eq] at hbRtBt hbGt_or
  set Gt := GtR + GtB
  have hS3_bRt : layerW c.F 3 + (w + Gt - (2 * w + 1 + bRt) / 3) ≤ c.Δ + tauAB c.H 1 1 := by
    have hdiv := Nat.div_le_div_right (c := 3) (by omega : 2 * w + 1 + bRt ≤ 2 * w + 1 + b)
    have hyt_lo : 2 ≤ w_trig.y_v := w_trig.hyv_lo
    have h1 := htRed 0 (by omega) (by omega)
      (by rw [hwt_eq, hu_t]; simp only [Nat.sub_zero]; norm_num; linarith only [hdiv, hq3_lt_xt])
    rw [hwt_eq, hu_t, hv_t, add_assoc] at h1; simp only [Nat.sub_zero] at h1; norm_num at h1; exact h1
  have hS3_base : layerW c.F 3 + (w + Gt - (2 * w + 1 + b) / 3) ≤ c.Δ + tauAB c.H 1 1 := by
    have hdiv := Nat.div_le_div_right (c := 3) (by omega : 2 * w + 1 + bRt ≤ 2 * w + 1 + b)
    exact le_trans (Nat.add_le_add_left (Nat.sub_le_sub_left hdiv _) _) hS3_bRt
  have hbad_to_w : ∀ s, 4 ≤ s → s ≤ c.D → ¬ IsZOCovered c s →
      ∃ ws : TrappedWitness c s, ws.K_star = K_max ∧ IsNoTrigBounded ws := fun s hs4 hsD hnz => by
    have hsT := stage1_bad_mem_T hk0 w_trig hu_t hv_t hs4 hsD hnz
    exact (hmax_trig s hsT (by omega)).resolve_left hnz
  set Bad4 := (Finset.Icc 4 c.D).filter (fun h => ¬ IsZOCovered c h)
  have hBad4_ne : Bad4.Nonempty := by
    rcases hbad_rem with ⟨hb, hhb, hnz⟩
    exact ⟨hb, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hhb).1; omega, (Finset.mem_Icc.mp hhb).2⟩, hnz⟩⟩
  set s₀ := Bad4.min' hBad4_ne
  have ⟨hs₀_I, hs₀_notZ⟩ := Finset.mem_filter.mp (Finset.min'_mem Bad4 hBad4_ne)
  have ⟨hs₀_lo, hs₀_hi⟩ := Finset.mem_Icc.mp hs₀_I
  have hzo_mid : ∀ h ∈ Finset.Icc 4 (s₀ - 1), IsZOCovered c h := fun h hh => by
    by_contra hnz
    have hm : h ∈ Bad4 := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; omega⟩, hnz⟩
    have hle : s₀ ≤ h := Finset.min'_le Bad4 h hm
    have hlt := (Finset.mem_Icc.mp hh).2; omega
  obtain ⟨w₀, hK₀, hNT₀⟩ := hbad_to_w s₀ hs₀_lo hs₀_hi hs₀_notZ
  have hw₀_eq : w₀.w_star = w := by simp [TrappedWitness.w_star, hK₀, w]
  have hb₀_eq : w₀.b_star = b := by simp [TrappedWitness.b_star, hK₀, b]
  have hu₀ := hNT₀.1; have hv₀ := hNT₀.2.1; have huv₀ := w₀.huv
  have ⟨hW0_sub, _⟩ := w₀.hWh_sub_Δ
  have hW0_eq : layerW c.F s₀ - c.Δ = w₀.x_u + w₀.y_v - 1 - w := by rw [← hw₀_eq]; exact hW0_sub
  have hnotEE₀ : ¬ (Even (w₀.u - 1) ∧ Even (w₀.v - 1)) := fun hEE =>
    hs₀_notZ ⟨w₀.u - 1, w₀.v - 1, by omega, Or.inr (Or.inr hEE), noTrig_layerW_le_add_tauAB c w₀.hhT w₀ hu₀ hv₀⟩
  have hx₀_lo : 2 ≤ w₀.x_u := by have := w₀.hxu_lo; dsimp only [TrappedWitness.x_u, TrappedWitness.a', TrappedWitness.W₁]; omega
  have hy₀_lo : 2 ≤ w₀.y_v := w₀.hyv_lo
  have hx₀_hi : w₀.x_u ≤ (2 * w + 1 + b) / (w₀.u + 1) := by simpa only [hw₀_eq, hb₀_eq] using hNT₀.2.2.1
  have hy₀_hi : w₀.y_v ≤ (2 * w + 1 + b) / (w₀.v + 1) := by simpa only [hw₀_eq, hb₀_eq] using hNT₀.2.2.2
  by_cases hskip_s₀ : layerW c.F s₀ + 1 ≤ c.Δ + (w + Gt - (2 * w + 1 + bRt) / 3) + c.Bonus
  · refine trig_close_M1_tau11_skip c hs₀_lo hs₀_hi (isZOCovered_two_of_noFB c hnoFB) hzo_mid
      (fun _ => 0) (fun h hh => by
        simp only [add_zero]
        exact trig_all_hasTauBound c hnoFB (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩)) ?_
    simp only [Finset.sum_const_zero, add_zero]; linarith only [hS3_bRt, hskip_s₀]
  push Not at hskip_s₀
  have hE₀_gt_base : c.Δ + (w + Gt - (2 * w + 1 + b) / 3) + c.Bonus < layerW c.F s₀ + 1 := by
    have := Nat.div_le_div_right (c := 3) (by omega : 2 * w + 1 + bRt ≤ 2 * w + 1 + b); omega
  have hE₀_gt_xy : (w + Gt - (2 * w + 1 + b) / 3) + c.Bonus < (w₀.x_u + w₀.y_v - 1 - w) + 1 := by
    have h1 : (w + Gt - (2 * w + 1 + b) / 3) + c.Bonus < (layerW c.F s₀ - c.Δ) + 1 := by
      linarith only [hE₀_gt_base, (le_tsub_add (a := c.Δ) (b := layerW c.F s₀)).trans_eq (add_comm _ _)]
    rw [hW0_eq] at h1; exact h1
  set BadHi := (Finset.Icc (s₀ + 1) c.D).filter (fun h => ¬ IsZOCovered c h)
  -- Branch 1: `s₀ ≤ h_rem`
  by_cases hs₀_le : s₀ ≤ h_rem
  · exact stage1_branch1 c htop hnoFB hK_max hnt hrem_surp' hs₀_lo hs₀_hi hs₀_le hlow_rem hbad_to_w
      hbGt_or w₀ hK₀ hNT₀ hs₀_notZ hE₀_gt_xy
  -- Branch 2: `h_rem < s₀` (`4 ≤ h_rem < s₀`, so `5 ≤ s₀`)
  push Not at hs₀_le
  set MidT := (Finset.Icc 4 (s₀ - 1)).filter (fun h => h ∈ c.T)
  by_cases hMidT_ne : MidT.Nonempty
  · set h' := MidT.min' hMidT_ne
    have ⟨hh'_I, hh'T⟩ := Finset.mem_filter.mp (Finset.min'_mem MidT hMidT_ne)
    have ⟨hh'4, hh'hi⟩ := Finset.mem_Icc.mp hh'_I
    have hnotT_below : ∀ h ∈ Finset.Icc 4 (h' - 1), h ∉ c.T := fun h hh hT => by
      have hm : h ∈ MidT := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; omega⟩, hT⟩
      have hle : h' ≤ h := Finset.min'_le MidT h hm
      have hlt := (Finset.mem_Icc.mp hh).2; omega
    exact stage1_close_mid_mem_T c htop hnoFB hK_max hK_max_ge hnt w_trig hK_eq hu_t hv_t hq3_lt_xt hrem_surp'
      hhrem4 hhrem_lt hlow_rem hh'4 (by omega) hs₀_hi hh'T hnotT_below hzo_mid hbGt_or hS3_base
      w₀ hK₀ hNT₀ hs₀_notZ hE₀_gt_base
  -- Branch 2b: `Icc 4 (s₀ - 1) ∩ c.T = ∅`
  have hmid_notT : ∀ h ∈ Finset.Icc 4 (s₀ - 1), h ∉ c.T := fun h hh hT =>
    hMidT_ne ⟨h, Finset.mem_filter.mpr ⟨hh, hT⟩⟩
  have hhrem_notT : h_rem ∉ c.T := hmid_notT h_rem (Finset.mem_Icc.mpr ⟨hhrem4, by omega⟩)
  obtain ⟨z₀, U, V, hz0, hU1, hV1, hUV, hAn, hBm, hWh_le, _, _, _⟩ :=
    fred_trapped_notT_blue_dom c hk0 hK_max (Finset.mem_Icc.mpr ⟨by omega, hhrem_hi⟩) hhrem_notT hhrem_lt
  have hz0_S' := s_rest_mem_S' hz0
  by_cases hUeq1 : U = 1
  · have hVeq : V = h_rem := by omega
    rw [hUeq1] at hAn hWh_le; rw [hVeq] at hBm hWh_le
    have hShr : layerW c.F h_rem + (w - (2 * w + 1 + b) / (h_rem + 1)) ≤ c.Δ + tauAB c.H 0 (h_rem - 1) :=
      fred_notT_U1_zo_surp hk0 hK_max hhrem4 hz0 hAn hBm hWh_le
    have hE₀_ub : layerW c.F s₀ - c.Δ ≤ (2 * w + 1 + b) / (w₀.u + 1) + (2 * w + 1 + b) / (w₀.v + 1) - 1 - w := by omega
    by_cases hh4 : h_rem = 4
    · subst hh4
      have har := trig_htrig3_S4_wsubq5_arith hw3 h3b2 hbGt_or hu₀ hv₀ (by omega) hnotEE₀ hbon1 hbon2
      exact stage1_close_skip_s0_with_mid c hnoFB (by omega) hs₀_hi le_rfl hs₀_le hzo_mid hS3_base
        ⟨0, 3, rfl, Or.inl rfl, hShr⟩
        (by linarith only [hE₀_ub, har, (le_tsub_add (a := c.Δ) (b := layerW c.F s₀)).trans_eq (add_comm _ _)])
    · have hdiv : (2 * w + 1 + b) / (h_rem + 1) ≤ (2 * w + 1 + b) / 6 := Nat.div_le_div_left (by omega) (by omega)
      have hShr6 : layerW c.F h_rem + (w - (2 * w + 1 + b) / 6) ≤ c.Δ + tauAB c.H 0 (h_rem - 1) :=
        le_trans (Nat.add_le_add_left (Nat.sub_le_sub_left hdiv w) _) hShr
      have har := trig_htrig3_s0_ge6_Shr_arith hw3 h3b2 hbGt_or hu₀ hv₀ (by omega) hbon1 hbon2
      exact stage1_close_skip_s0_with_mid c hnoFB (by omega) hs₀_hi hhrem4 hs₀_le hzo_mid hS3_base
        ⟨0, h_rem - 1, by omega, Or.inl rfl, hShr6⟩
        (by linarith only [hE₀_ub, har, (le_tsub_add (a := c.Δ) (b := layerW c.F s₀)).trans_eq (add_comm _ _)])
  have hVeq1 : V = 1 := by
    by_contra hV2; push Not at hV2
    exact not_both_ge_of_trapped hk0 w_trig hz0_S'
      (by rw [hu_t]; exact lt_of_lt_of_le hAn (countGe_antitone_val c.n (by omega)))
      (by rw [hv_t]; exact lt_of_lt_of_le hBm (countGe_antitone_val c.m (by omega)))
  have hUeq : U = h_rem := by omega
  rw [hUeq] at hAn hWh_le; rw [hVeq1] at hBm hWh_le
  have hF'3_ge : layerW c.F h_rem - c.Δ ≤ layerW c.F' 3 := by
    have hge := layerW_shiftFam_ge_of_UV (k := c.k) c.hn c.hm c.hS' hz0_S' (h := 3) (by omega) (U := 3) (V := 1)
      (by omega) le_rfl (by omega) (lt_of_lt_of_le hAn (countGe_antitone_val c.n (by omega))) hBm
    have hcn : countGe c.n h_rem ≤ countGe c.n 3 := countGe_antitone_val c.n (by omega)
    change _ ≤ layerW c.F' 3 at hge; omega
  have hF'2_ge : layerW c.F h_rem - c.Δ ≤ layerW c.F' 2 := by
    have hge := layerW_shiftFam_ge_of_UV (k := c.k) c.hn c.hm c.hS' hz0_S' (h := 2) (by omega) (U := 2) (V := 1)
      (by omega) le_rfl (by omega) (lt_of_lt_of_le hAn (countGe_antitone_val c.n (by omega))) hBm
    have hcn : countGe c.n h_rem ≤ countGe c.n 2 := countGe_antitone_val c.n (by omega)
    change _ ≤ layerW c.F' 2 at hge; omega
  have hlt3 := (mem_trappedLayers_iff.mp w_trig.hhT).2
  have ⟨hx_t_le, hy_t_le⟩ := trappedWitness_xy_le_wstar hk0 w_trig
  have ⟨hW3_sub, _⟩ := w_trig.hWh_sub_Δ
  have hEhr_lt_E3 : layerW c.F h_rem - c.Δ < layerW c.F 3 - c.Δ := by omega
  have h2_s₀ := stage1_s0_has_two h3b2 hbGt_or hbon1 hbon2 hu₀ hv₀ (by omega) hnotEE₀ hx₀_hi hy₀_hi (by omega)
  have hb1 : 1 ≤ b := by
    by_contra h0; push Not at h0; have hb0 : b = 0 := by omega
    have hxy0 : w₀.x_u + w₀.y_v ≤ (2 * w + 1) / 3 + (2 * w + 1) / 5 := by
      rcases h2_s₀ with h1 | h1
      · have h5 := le_trans hy₀_hi (Nat.div_le_div_left (by omega : 5 ≤ w₀.v + 1) (by omega))
        rw [h1, hb0, add_zero] at hx₀_hi; rw [hb0, add_zero] at h5; omega
      · have h5 := le_trans hx₀_hi (Nat.div_le_div_left (by omega : 5 ≤ w₀.u + 1) (by omega))
        rw [h1, hb0, add_zero] at hy₀_hi; rw [hb0, add_zero] at h5; omega
    have hE0 := hE₀_gt_xy
    rw [hb0, add_zero] at hE0
    have h3q : 3 * ((2 * w + 1) / 3) ≤ 2 * w + 1 := Nat.mul_div_le _ 3
    have h5q : 5 * ((2 * w + 1) / 5) ≤ 2 * w + 1 := Nat.mul_div_le _ 5
    have hq3_le : (2 * w + 1) / 3 ≤ w := by linarith only [h3q, hw3]
    zify [hq3_le] at h3q h5q hxy0 hE0
    omega
  have hGt1 : b ≤ 6 * Gt + 1 := hbGt_or.resolve_left (by omega)
  have hbon := hbon2 hb1
  obtain ⟨G0R, G0B, b0R, b0B, hb0RB, hb0G, _, h0Red, h0Blue⟩ := witness_multi_smart_bRB_full htop w₀ hu₀ hv₀
  rw [hb₀_eq] at hb0RB hb0G
  have hG0 : b ≤ 6 * (G0R + G0B) + 1 := hb0G.resolve_left (by omega)
  -- Case Half vs Case bRB on `w_trig = (2, 2)`
  by_cases hhalf : bRt ≤ b / 2 ∨ (2 * w + 1 + bBt) / 3 < w_trig.y_v
  · have hS3_half : layerW c.F 3 + (w + Gt - (2 * w + 1 + b / 2) / 3) ≤ c.Δ + tauAB c.H 1 1 := by
      rcases hhalf with hbR_le | hy_gt
      · have hdiv := Nat.div_le_div_right (c := 3) (by omega : 2 * w + 1 + bRt ≤ 2 * w + 1 + b / 2)
        exact le_trans (Nat.add_le_add_left (Nat.sub_le_sub_left hdiv _) _) hS3_bRt
      · by_cases hbR_le : bRt ≤ b / 2
        · have hdiv := Nat.div_le_div_right (c := 3) (by omega : 2 * w + 1 + bRt ≤ 2 * w + 1 + b / 2)
          exact le_trans (Nat.add_le_add_left (Nat.sub_le_sub_left hdiv _) _) hS3_bRt
        · have h1 := htBlue 0 (by omega)
            (by have := w_trig.hxu_lo; dsimp only [TrappedWitness.x_u, TrappedWitness.a', TrappedWitness.W₁]; omega)
            (by rw [hwt_eq, hv_t]; simp only [Nat.sub_zero]; norm_num; linarith only [hy_gt])
          rw [hwt_eq, hu_t, hv_t, add_assoc] at h1; simp only [Nat.sub_zero] at h1; norm_num at h1
          have hdiv := Nat.div_le_div_right (c := 3) (by omega : 2 * w + 1 + bBt ≤ 2 * w + 1 + b / 2)
          exact le_trans (Nat.add_le_add_left (Nat.sub_le_sub_left hdiv _) _) h1
    by_cases hskip_half : layerW c.F s₀ + 1 ≤ c.Δ + (w + Gt - (2 * w + 1 + b / 2) / 3) + c.Bonus
    · refine trig_close_M1_tau11_skip c hs₀_lo hs₀_hi (isZOCovered_two_of_noFB c hnoFB) hzo_mid
        (fun _ => 0) (fun h hh => by
          simp only [add_zero]
          exact trig_all_hasTauBound c hnoFB (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩)) ?_
      simp only [Finset.sum_const_zero, add_zero]; linarith only [hS3_half, hskip_half]
    push Not at hskip_half
    have hE₀_gt_half : (w + Gt - (2 * w + 1 + b / 2) / 3) + c.Bonus < (w₀.x_u + w₀.y_v - 1 - w) + 1 := by
      have h1 : (w + Gt - (2 * w + 1 + b / 2) / 3) + c.Bonus < (layerW c.F s₀ - c.Δ) + 1 := by
        linarith only [hskip_half, (le_tsub_add (a := c.Δ) (b := layerW c.F s₀)).trans_eq (add_comm _ _)]
      rw [hW0_eq] at h1; exact h1
    have hE3_le_wm1 : layerW c.F 3 - c.Δ ≤ w - 1 := by
      have hW3_eq : layerW c.F 3 - c.Δ = w_trig.x_u + w_trig.y_v - 1 - w := by rw [← hwt_eq]; exact hW3_sub
      have hxt_le : w_trig.x_u ≤ w := by rw [← hwt_eq]; exact hx_t_le
      have hyt_le : w_trig.y_v ≤ w := by rw [← hwt_eq]; exact hy_t_le
      rw [hW3_eq]; omega
    by_cases hBadHi_ne : BadHi.Nonempty
    · set s₁ := BadHi.min' hBadHi_ne
      have ⟨hs₁_I, hs₁_notZ⟩ := Finset.mem_filter.mp (Finset.min'_mem BadHi hBadHi_ne)
      have ⟨hs₁_lo, hs₁_hi⟩ := Finset.mem_Icc.mp hs₁_I
      obtain ⟨w₁, hK₁, hNT₁⟩ := hbad_to_w s₁ (by omega) hs₁_hi hs₁_notZ
      have hS₁ := stage1_s1_ge6_surp htop hK_max hb1 (by omega : 6 ≤ s₁) hs₁_hi w₁ hK₁ hNT₁ hs₁_notZ
      set S3 := w + Gt - (2 * w + 1 + b / 2) / 3
      set S1 := w + (b + 4) / 6 - (2 * w + 1 + b) / 3
      set tgt := (w - 1) - S3 - S1 - c.Bonus
      have hS₀ : layerW c.F s₀ + tgt ≤ c.Δ + tauAB c.H (w₀.u - 1) (w₀.v - 1) := by
        rcases h2_s₀ with hu2eq | hv2eq
        · have har := trig_s1_opt1_s1_half_arith hw3 h3b2 hb1 hb0RB (dB := w₀.v + 1) (by omega)
            hGt1 hG0 hbon hx₀_lo hy₀_lo (by simpa [hu2eq] using hx₀_hi) hy₀_hi hE₀_gt_half
          rcases har with ht0 | hch
          · dsimp only [tgt, S3, S1]; rw [ht0, add_zero]; exact noTrig_layerW_le_add_tauAB c w₀.hhT w₀ hu₀ hv₀
          · exact apply_bRB_choice w₀ h0Red h0Blue (by dsimp only [tgt, S3, S1]; simpa only [hw₀_eq, hu2eq] using hch)
        · have har := trig_s1_opt1_s1_half_arith hw3 h3b2 hb1 (bR := b0B) (bB := b0R) (by omega)
            (dB := w₀.u + 1) (by omega) hGt1 (GR := G0B) (GB := G0R) (by omega) hbon hy₀_lo hx₀_lo
            (by simpa [hv2eq] using hy₀_hi) hx₀_hi (by simpa only [add_comm w₀.y_v w₀.x_u] using hE₀_gt_half)
          rcases har with ht0 | hch
          · dsimp only [tgt, S3, S1]; rw [ht0, add_zero]; exact noTrig_layerW_le_add_tauAB c w₀.hhT w₀ hu₀ hv₀
          · exact apply_bRB_choice_symm w₀ h0Red h0Blue (by dsimp only [tgt, S3, S1]; simpa only [hw₀_eq, hv2eq] using hch)
      have hpay1 : layerW c.F h_rem + 1 ≤ c.Δ + S3 + tgt + S1 + c.Bonus := by
        have hEhr_le : (layerW c.F h_rem - c.Δ) + 1 ≤ w - 1 := le_trans hEhr_lt_E3 hE3_le_wm1
        have h1 : w - 1 ≤ S3 + tgt + S1 + c.Bonus := by dsimp only [tgt]; omega
        linarith only [hEhr_le, h1, (le_tsub_add (a := c.Δ) (b := layerW c.F h_rem)).trans_eq (add_comm _ _)]
      exact stage1_close_opt1_s1 c hnoFB hhrem4 hs₀_le (by omega) hs₁_hi hzo_mid hS3_half w₀ hu₀ hv₀ hS₀ w₁ hNT₁.1 hNT₁.2.1 hS₁ hpay1
    have hzo_above : ∀ h ∈ Finset.Icc (s₀ + 1) c.D, IsZOCovered c h := fun h hh => by
      by_contra hnz; exact hBadHi_ne ⟨h, Finset.mem_filter.mpr ⟨hh, hnz⟩⟩
    rcases stage1_layer2_split c hk0 hK_max hK_max_ge hF'2_ge with hdef2 | ⟨α₂, β₂, hsum2, hS2⟩
    · refine stage1_close_duel c hnoFB hhrem4 hs₀_le hs₀_hi hzo_mid hmid_notT hzo_above hS3_half hE3_le_wm1 hF'3_ge hdef2 w₀ hu₀ hv₀ h2_s₀ ?_
      dsimp only
      rcases h2_s₀ with hu2eq | hv2eq
      · have hv_eq : w₀.v + 1 = s₀ := by omega
        have har := trig_s1_opt2_duel_half_arith hw3 h3b2 hb1 hb0RB (dB := w₀.v + 1) (by omega)
          hGt1 hG0 hbon hx₀_lo hy₀_lo (by simpa [hu2eq] using hx₀_hi) hy₀_hi hE₀_gt_half
        rw [hv_eq] at har
        exact apply_bRB_choice w₀ h0Red h0Blue (by simpa only [hw₀_eq, hu2eq, hv_eq] using har)
      · have hu_eq : w₀.u + 1 = s₀ := by omega
        have har := trig_s1_opt2_duel_half_arith hw3 h3b2 hb1 (bR := b0B) (bB := b0R) (by omega)
          (dB := w₀.u + 1) (by omega) hGt1 (GR := G0B) (GB := G0R) (by omega) hbon hy₀_lo hx₀_lo
          (by simpa [hv2eq] using hy₀_hi) hx₀_hi (by simpa only [add_comm w₀.y_v w₀.x_u] using hE₀_gt_half)
        rw [hu_eq] at har
        exact apply_bRB_choice_symm w₀ h0Red h0Blue (by simpa only [hw₀_eq, hv2eq, hu_eq] using har)
    · refine trig_close_M1_tau11_skip_all c hs₀_lo hs₀_hi hsum2 hS2 (fun _ => 0) (fun _ => 0)
        (fun h hh => by rcases hzo_mid h hh with ⟨α, β, h1, h2, h3⟩; exact ⟨α, β, h1, h2, by simpa only [add_zero] using h3⟩)
        (fun h hh => by
          rcases trig_all_hasTauBound c hnoFB (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩) with ⟨α, β, h1, h2⟩
          exact ⟨α, β, h1, by simpa only [add_zero] using h2⟩) ?_
      simp only [Finset.sum_const_zero, add_zero]
      have hxy : w₀.x_u + w₀.y_v ≤ (2 * w + 1 + b) / 3 + (2 * w + 1 + b) / 5 := by
        rcases h2_s₀ with h1 | h1
        · have h5 := le_trans hy₀_hi (Nat.div_le_div_left (by omega : 5 ≤ w₀.v + 1) (by omega))
          rw [h1] at hx₀_hi; norm_num at hx₀_hi; exact Nat.add_le_add hx₀_hi h5
        · have h5 := le_trans hx₀_hi (Nat.div_le_div_left (by omega : 5 ≤ w₀.u + 1) (by omega))
          rw [h1] at hy₀_hi; norm_num at hy₀_hi; linarith only [h5, hy₀_hi]
      have hE₀_ub : layerW c.F s₀ - c.Δ ≤ (2 * w + 1 + b) / 3 + (2 * w + 1 + b) / 5 - 1 - w := by
        rw [hW0_eq]; exact Nat.sub_le_sub_right (Nat.sub_le_sub_right hxy 1) w
      have hkey := stage1_half_S2_arith hw3 h3b2 hb1 hGt1
      linarith only [hS3_half, hE₀_ub, hkey, hbon, (le_tsub_add (a := c.Δ) (b := layerW c.F s₀)).trans_eq (add_comm _ _)]
  -- Case bRB (`¬ hhalf`)
  push Not at hhalf
  have hE3_ub : layerW c.F 3 - c.Δ ≤ (2 * w + 1 + bBt) / 3 - 1 := by
    have hW3_eq : layerW c.F 3 - c.Δ = w_trig.x_u + w_trig.y_v - 1 - w := by rw [← hwt_eq]; exact hW3_sub
    have hxt_le : w_trig.x_u ≤ w := by rw [← hwt_eq]; exact hx_t_le
    rw [hW3_eq]; omega
  have hE₀_gt_bRt : (w + Gt - (2 * w + 1 + bRt) / 3) + c.Bonus < (w₀.x_u + w₀.y_v - 1 - w) + 1 := by
    have h1 : (w + Gt - (2 * w + 1 + bRt) / 3) + c.Bonus < (layerW c.F s₀ - c.Δ) + 1 := by
      linarith only [hskip_s₀, (le_tsub_add (a := c.Δ) (b := layerW c.F s₀)).trans_eq (add_comm _ _)]
    rw [hW0_eq] at h1; exact h1
  by_cases hBadHi_ne : BadHi.Nonempty
  · set s₁ := BadHi.min' hBadHi_ne
    have ⟨hs₁_I, hs₁_notZ⟩ := Finset.mem_filter.mp (Finset.min'_mem BadHi hBadHi_ne)
    have ⟨hs₁_lo, hs₁_hi⟩ := Finset.mem_Icc.mp hs₁_I
    obtain ⟨w₁, hK₁, hNT₁⟩ := hbad_to_w s₁ (by omega) hs₁_hi hs₁_notZ
    have hS₁ := stage1_s1_ge6_surp htop hK_max hb1 (by omega : 6 ≤ s₁) hs₁_hi w₁ hK₁ hNT₁ hs₁_notZ
    set S3 := w + Gt - (2 * w + 1 + bRt) / 3
    set E3m := (2 * w + 1 + bBt) / 3 - 1
    set S1 := w + (b + 4) / 6 - (2 * w + 1 + b) / 3
    set tgt := E3m - S3 - S1 - c.Bonus
    have hS₀ : layerW c.F s₀ + tgt ≤ c.Δ + tauAB c.H (w₀.u - 1) (w₀.v - 1) := by
      rcases h2_s₀ with hu2eq | hv2eq
      · have har := trig_s1_opt1_s1_arith hw3 h3b2 hb1 hbRtBt hb0RB (dB := w₀.v + 1) (by omega)
          hGt1 hG0 hbon hx₀_lo hy₀_lo (by simpa [hu2eq] using hx₀_hi) hy₀_hi hE₀_gt_bRt
        rcases har with ht0 | hch
        · dsimp only [tgt, E3m, S3, S1]; rw [ht0, add_zero]; exact noTrig_layerW_le_add_tauAB c w₀.hhT w₀ hu₀ hv₀
        · exact apply_bRB_choice w₀ h0Red h0Blue (by dsimp only [tgt, E3m, S3, S1]; simpa only [hw₀_eq, hu2eq] using hch)
      · have har := trig_s1_opt1_s1_arith hw3 h3b2 hb1 hbRtBt (bR := b0B) (bB := b0R) (by omega)
          (dB := w₀.u + 1) (by omega) hGt1 (GR := G0B) (GB := G0R) (by omega) hbon hy₀_lo hx₀_lo
          (by simpa [hv2eq] using hy₀_hi) hx₀_hi (by simpa only [add_comm w₀.y_v w₀.x_u] using hE₀_gt_bRt)
        rcases har with ht0 | hch
        · dsimp only [tgt, E3m, S3, S1]; rw [ht0, add_zero]; exact noTrig_layerW_le_add_tauAB c w₀.hhT w₀ hu₀ hv₀
        · exact apply_bRB_choice_symm w₀ h0Red h0Blue (by dsimp only [tgt, E3m, S3, S1]; simpa only [hw₀_eq, hv2eq] using hch)
    have hpay2 : layerW c.F h_rem + 1 ≤ c.Δ + S3 + tgt + S1 + c.Bonus := by
      have hEhr_le : (layerW c.F h_rem - c.Δ) + 1 ≤ E3m := le_trans hEhr_lt_E3 hE3_ub
      have h1 : E3m ≤ S3 + tgt + S1 + c.Bonus := by dsimp only [tgt]; omega
      linarith only [hEhr_le, h1, (le_tsub_add (a := c.Δ) (b := layerW c.F h_rem)).trans_eq (add_comm _ _)]
    exact stage1_close_opt1_s1 c hnoFB hhrem4 hs₀_le (by omega) hs₁_hi hzo_mid hS3_bRt w₀ hu₀ hv₀ hS₀ w₁ hNT₁.1 hNT₁.2.1 hS₁ hpay2
  have hzo_above : ∀ h ∈ Finset.Icc (s₀ + 1) c.D, IsZOCovered c h := fun h hh => by
    by_contra hnz; exact hBadHi_ne ⟨h, Finset.mem_filter.mpr ⟨hh, hnz⟩⟩
  rcases stage1_layer2_split c hk0 hK_max hK_max_ge hF'2_ge with hdef2 | ⟨α₂, β₂, hsum2, hS2⟩
  · refine stage1_close_duel c hnoFB hhrem4 hs₀_le hs₀_hi hzo_mid hmid_notT hzo_above hS3_bRt hE3_ub hF'3_ge hdef2 w₀ hu₀ hv₀ h2_s₀ ?_
    dsimp only
    rcases h2_s₀ with hu2eq | hv2eq
    · have hv_eq : w₀.v + 1 = s₀ := by omega
      have hM_le : (w₀.v + 1) - 1 ≤ 2 * w - 2 := by
        have hm1 : 2 * (w₀.v + 1) ≤ (w₀.v + 1) * w₀.y_v := by nlinarith only [hy₀_lo]
        have hm2 : (w₀.v + 1) * w₀.y_v ≤ (w₀.v + 1) * ((2 * w + 1 + b) / (w₀.v + 1)) := Nat.mul_le_mul_left _ hy₀_hi
        have hm3 : (w₀.v + 1) * ((2 * w + 1 + b) / (w₀.v + 1)) ≤ 2 * w + 1 + b := Nat.mul_div_le _ _
        omega
      have har := trig_s1_opt2_duel_bRB_arith hw3 h3b2 hb1 hbRtBt hb0RB (dB := w₀.v + 1) (by omega)
        hM_le hGt1 hG0 hbon hx₀_lo hy₀_lo (by simpa [hu2eq] using hx₀_hi) hy₀_hi hE₀_gt_bRt
      rw [hv_eq] at har
      exact apply_bRB_choice w₀ h0Red h0Blue (by simpa only [hw₀_eq, hu2eq, hv_eq] using har)
    · have hu_eq : w₀.u + 1 = s₀ := by omega
      have hM_le : (w₀.u + 1) - 1 ≤ 2 * w - 2 := by
        have hm1 : 2 * (w₀.u + 1) ≤ (w₀.u + 1) * w₀.x_u := by nlinarith only [hx₀_lo]
        have hm2 : (w₀.u + 1) * w₀.x_u ≤ (w₀.u + 1) * ((2 * w + 1 + b) / (w₀.u + 1)) := Nat.mul_le_mul_left _ hx₀_hi
        have hm3 : (w₀.u + 1) * ((2 * w + 1 + b) / (w₀.u + 1)) ≤ 2 * w + 1 + b := Nat.mul_div_le _ _
        omega
      have har := trig_s1_opt2_duel_bRB_arith hw3 h3b2 hb1 hbRtBt (bR := b0B) (bB := b0R) (by omega)
        (dB := w₀.u + 1) (by omega) hM_le hGt1 (GR := G0B) (GB := G0R) (by omega) hbon hy₀_lo hx₀_lo
        (by simpa [hv2eq] using hy₀_hi) hx₀_hi (by simpa only [add_comm w₀.y_v w₀.x_u] using hE₀_gt_bRt)
      rw [hu_eq] at har
      exact apply_bRB_choice_symm w₀ h0Red h0Blue (by simpa only [hw₀_eq, hv2eq, hu_eq] using har)
  · set S3 := w + Gt - (2 * w + 1 + bRt) / 3
    by_cases hskip_S2 : layerW c.F s₀ + 1 ≤ c.Δ + S3 + (b + 4) / 6 + c.Bonus
    · refine trig_close_M1_tau11_skip_all c hs₀_lo hs₀_hi hsum2 hS2 (fun _ => 0) (fun _ => 0)
        (fun h hh => by rcases hzo_mid h hh with ⟨α, β, h1, h2, h3⟩; exact ⟨α, β, h1, h2, by simpa only [add_zero] using h3⟩)
        (fun h hh => by
          rcases trig_all_hasTauBound c hnoFB (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩) with ⟨α, β, h1, h2⟩
          exact ⟨α, β, h1, by simpa only [add_zero] using h2⟩) ?_
      simp only [Finset.sum_const_zero, add_zero]; linarith only [hS3_bRt, hskip_S2]
    push Not at hskip_S2
    have hE₀_gt_S2 : S3 + (b + 4) / 6 + c.Bonus < (w₀.x_u + w₀.y_v - 1 - w) + 1 := by
      have h1 : S3 + (b + 4) / 6 + c.Bonus < (layerW c.F s₀ - c.Δ) + 1 := by
        linarith only [hskip_S2, (le_tsub_add (a := c.Δ) (b := layerW c.F s₀)).trans_eq (add_comm _ _)]
      rw [hW0_eq] at h1; exact h1
    set E3m := (2 * w + 1 + bBt) / 3 - 1
    set tgt := E3m - S3 - (b + 4) / 6 - c.Bonus
    have hS₀ : layerW c.F s₀ + tgt ≤ c.Δ + tauAB c.H (w₀.u - 1) (w₀.v - 1) := by
      rcases h2_s₀ with hu2eq | hv2eq
      · have har := trig_s1_opt1_S2_arith hw3 h3b2 hb1 hbRtBt hb0RB (dB := w₀.v + 1) (by omega)
          hGt1 hG0 hbon hx₀_lo hy₀_lo (by simpa [hu2eq] using hx₀_hi) hy₀_hi le_rfl hE₀_gt_S2
        rcases har with ht0 | hch
        · dsimp only [tgt, E3m, S3]; rw [ht0, add_zero]; exact noTrig_layerW_le_add_tauAB c w₀.hhT w₀ hu₀ hv₀
        · exact apply_bRB_choice w₀ h0Red h0Blue (by dsimp only [tgt, E3m, S3]; simpa only [hw₀_eq, hu2eq] using hch)
      · have har := trig_s1_opt1_S2_arith hw3 h3b2 hb1 hbRtBt (bR := b0B) (bB := b0R) (by omega)
          (dB := w₀.u + 1) (by omega) hGt1 (GR := G0B) (GB := G0R) (by omega) hbon hy₀_lo hx₀_lo
          (by simpa [hv2eq] using hy₀_hi) hx₀_hi le_rfl (by simpa only [add_comm w₀.y_v w₀.x_u] using hE₀_gt_S2)
        rcases har with ht0 | hch
        · dsimp only [tgt, E3m, S3]; rw [ht0, add_zero]; exact noTrig_layerW_le_add_tauAB c w₀.hhT w₀ hu₀ hv₀
        · exact apply_bRB_choice_symm w₀ h0Red h0Blue (by dsimp only [tgt, E3m, S3]; simpa only [hw₀_eq, hv2eq] using hch)
    have htau_hi_hr : ∀ h ∈ Finset.Icc (h_rem + 1) c.D, HasTauBound c h := fun h hh =>
      trig_all_hasTauBound c hnoFB (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩)
    refine trig_close_M1_tau11_skip_all c hhrem4 hhrem_hi hsum2 hS2 (fun _ => 0)
      (fun h => if h = s₀ then tgt else 0)
      (fun h hh => by
        rcases hzo_mid h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; omega⟩) with ⟨α, β, h1, h2, h3⟩
        exact ⟨α, β, h1, h2, by simpa only [add_zero] using h3⟩)
      (fun h hh => by
        by_cases h1 : h = s₀
        · subst h1; simp only [↓reduceIte]; exact ⟨w₀.u - 1, w₀.v - 1, by omega, hS₀⟩
        · simp only [h1, ↓reduceIte]
          rcases htau_hi_hr h hh with ⟨α, β, ha, hb⟩
          exact ⟨α, β, ha, by simpa only [add_zero] using hb⟩) ?_
    have hs₀_m : s₀ ∈ Finset.Icc (h_rem + 1) c.D := Finset.mem_Icc.mpr ⟨by omega, hs₀_hi⟩
    simp only [Finset.sum_const_zero, add_zero, Finset.sum_ite_eq', hs₀_m, ↓reduceIte]
    have hEhr_le : (layerW c.F h_rem - c.Δ) + 1 ≤ E3m := le_trans hEhr_lt_E3 hE3_ub
    have h1 : E3m ≤ S3 + tgt + (b + 4) / 6 + c.Bonus := by
      dsimp only [tgt]; omega
    linarith only [hS3_bRt, hEhr_le, h1, (le_tsub_add (a := c.Δ) (b := layerW c.F h_rem)).trans_eq (add_comm _ _)]

end

end Erdos561
