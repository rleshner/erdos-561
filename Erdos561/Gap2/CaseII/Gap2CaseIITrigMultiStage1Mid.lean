module

public import Erdos561.Gap2.CaseII.Gap2CaseIITrigMultiStage1Core

public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

noncomputable section

private lemma w4_23_t0_arith {w w2 b2 bR bB x y : ℕ}
    (hw2_3 : 3 ≤ w2) (hw2_le : w2 ≤ w) (h3b2 : 3 * b2 + 2 ≤ 2 * w2) (hbRB : bR + bB ≤ b2)
    (hx_le : x ≤ w2) (_hy_le : y ≤ w2) (hE4 : (7 * w + 3) / 12 ≤ x + y - 1 - w2) :
    ((2 * w2 + 1 + bB) / 4 < y ∧ (2 * w2 + 1 + bB) / 4 ≤ (2 * w2 + 1 + b2 / 2) / 3) ∨
    ((2 * w2 + 1 + bR) / 3 < x ∧ (2 * w2 + 1 + bR) / 3 ≤ (2 * w2 + 1 + b2 / 2) / 3) := by
  have hq4B : 4 * ((2 * w2 + 1 + bB) / 4) ≤ 2 * w2 + 1 + bB := Nat.mul_div_le _ 4
  have hq3h : 3 * ((2 * w2 + 1 + b2 / 2) / 3) + 2 ≥ 2 * w2 + 1 + b2 / 2 := by omega
  by_cases hy : (2 * w2 + 1 + bB) / 4 < y
  · exact Or.inl ⟨hy, by omega⟩
  · right
    have hbR_le : bR ≤ b2 / 2 := by omega
    have hq3R : 3 * ((2 * w2 + 1 + bR) / 3) ≤ 2 * w2 + 1 + bR := Nat.mul_div_le _ 3
    exact ⟨by omega, Nat.div_le_div_right (by omega)⟩

private lemma stage1_close_mid_h4_interior (c : CaseIICtx) (htop : CaseIITopData c) (hnoFB : ¬ HasFitBdry c)
    {K_max : Finset (Fin c.N)} (hK_max : K_max ∈ c.Ks) (hK_max_ge : ∀ K ∈ c.Ks, K.card ≤ K_max.card)
    (hnt : 1 ≤ exactRemQKCount c.n (K_max.card / 2) (bdryDef c.G c.D K_max) c.k 1)
    (hrem_surp : layerW c.F 3 + (K_max.card / 2 - (2 * (K_max.card / 2) + 1 + bdryDef c.G c.D K_max) / 3) ≤
      c.Δ + layerW (c.F_red K_max) 3)
    {h_rem s₀ Gt : ℕ} (hhrem4 : 4 ≤ h_rem)
    (hlow_rem : ∀ h ∈ Finset.Icc 1 (h_rem - 1), layerW c.F h ≤ c.Δ + layerW (c.F_red K_max) h)
    (hs₀5 : 5 ≤ s₀) (hs₀D : s₀ ≤ c.D)
    (hzo_mid : ∀ h ∈ Finset.Icc 4 (s₀ - 1), IsZOCovered c h)
    (hbGt : bdryDef c.G c.D K_max = 0 ∨ bdryDef c.G c.D K_max ≤ 6 * Gt + 1)
    (hS3 : layerW c.F 3 + (K_max.card / 2 + Gt - (2 * (K_max.card / 2) + 1 + bdryDef c.G c.D K_max) / 3) ≤
      c.Δ + tauAB c.H 1 1)
    (w₀ : TrappedWitness c s₀) (hK₀ : w₀.K_star = K_max) (hNT₀ : IsNoTrigBounded w₀) (hnotZO₀ : ¬ IsZOCovered c s₀)
    (hE₀_gt : c.Δ + (K_max.card / 2 + Gt - (2 * (K_max.card / 2) + 1 + bdryDef c.G c.D K_max) / 3) + c.Bonus <
      layerW c.F s₀ + 1)
    (w' : TrappedWitness c 4) (hu'2 : 2 ≤ w'.u) (hv'2 : 2 ≤ w'.v) : c.Goal := by
  have hk0 := htop.hk0
  set w := K_max.card / 2
  set b := bdryDef c.G c.D K_max
  have hKb := c.hK_bounds hK_max
  have h3b2 : 3 * b + 2 ≤ 2 * w := (hK_bounds_3b_add2_le c hK_max).1
  have hbon1 := c.hBonus_pos
  have hbon2 : 1 ≤ b → 2 ≤ c.Bonus := fun hb => bonus_ge2_of_bdry_pos c htop hK_max hb
  by_cases hE4_sm : layerW c.F 4 - c.Δ + 1 ≤ (7 * w + 3) / 12
  · exact stage1_close_skip_small_h' c htop hnoFB hK_max le_rfl (by omega) hs₀D hzo_mid hbGt hS3 w₀ hK₀ hNT₀ hnotZO₀ hE₀_gt
      (Or.inl ⟨rfl, hE4_sm⟩)
  · have hKb2 := c.hK_bounds w'.hK
    have hw2_3 : 3 ≤ w'.w_star := hKb2.2.2.1
    have h3b2' : 3 * w'.b_star + 2 ≤ 2 * w'.w_star := (hK_bounds_3b_add2_le c w'.hK).1
    have hw2_le : w'.w_star ≤ w := Nat.div_le_div_right (hK_max_ge w'.K_star w'.hK)
    have hw2_lo : 3 * b < 2 * w'.w_star := by
      change 3 * bdryDef c.G c.D K_max < 2 * (w'.K_star.card / 2); omega
    have ⟨hW'_sub, _⟩ := w'.hWh_sub_Δ
    have ⟨hx'_w2, hy'_w2⟩ := trappedWitness_xy_le_wstar hk0 w'
    have hx'_lo : 2 ≤ w'.x_u := by have := w'.hxu_lo; dsimp only [TrappedWitness.x_u, TrappedWitness.a', TrappedWitness.W₁]; omega
    obtain ⟨G4R, G4B, b4R, b4B, hb4RB, _, hK2gap, h4Red, h4Blue⟩ := witness_multi_smart_bRB_full htop w' hu'2 hv'2
    have hG4_b := stage1_gap_Kmax_of_witness htop hK_max w' hK2gap
    have huv' : w'.u + w'.v = 5 := by have := w'.huv; omega
    have hE4_ge : (7 * w + 3) / 12 ≤ w'.x_u + w'.y_v - 1 - w'.w_star := by omega
    have hS4 : layerW c.F 4 + (w'.w_star + (G4R + G4B) - (2 * w'.w_star + 1 + w'.b_star / 2) / 3) ≤
        c.Δ + tauAB c.H (w'.u - 1) (w'.v - 1) := by
      rcases (show (w'.u = 2 ∧ w'.v = 3) ∨ (w'.u = 3 ∧ w'.v = 2) by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases w4_23_t0_arith hw2_3 hw2_le h3b2' hb4RB hx'_w2 hy'_w2 hE4_ge with ⟨hy, hle⟩ | ⟨hx, hle⟩
        · have hB := h4Blue 0 (by omega) (by omega) (by rw [h2]; simp only [Nat.sub_zero]; norm_num; omega)
          rw [h2] at hB ⊢; simp only [Nat.sub_zero] at hB; norm_num at hB ⊢; omega
        · have hR := h4Red 0 (by omega) (by have := w'.hyv_lo; omega) (by rw [h1]; simp only [Nat.sub_zero]; norm_num; omega)
          rw [h1] at hR ⊢; simp only [Nat.sub_zero] at hR; norm_num at hR ⊢; omega
      · rcases w4_23_t0_arith hw2_3 hw2_le h3b2' (bR := b4B) (bB := b4R) (by omega) hy'_w2 hx'_w2 (by omega) with ⟨hx, hle⟩ | ⟨hy, hle⟩
        · have hR := h4Red 0 (by omega) (by have := w'.hyv_lo; omega) (by rw [h1]; simp only [Nat.sub_zero]; norm_num; omega)
          rw [h1] at hR ⊢; simp only [Nat.sub_zero] at hR; norm_num at hR ⊢; omega
        · have hB := h4Blue 0 (by omega) (by omega) (by rw [h2]; simp only [Nat.sub_zero]; norm_num; omega)
          rw [h2] at hB ⊢; simp only [Nat.sub_zero] at hB; norm_num at hB ⊢; omega
    have hw₀_eq : w₀.w_star = w := by simp [TrappedWitness.w_star, hK₀, w]
    have hb₀_eq : w₀.b_star = b := by simp [TrappedWitness.b_star, hK₀, b]
    have hu₀ := hNT₀.1; have hv₀ := hNT₀.2.1; have huv₀ := w₀.huv
    have ⟨hW0_sub, _⟩ := w₀.hWh_sub_Δ
    have hx₀_hi : w₀.x_u ≤ (2 * w + 1 + b) / (w₀.u + 1) := by simpa only [hw₀_eq, hb₀_eq] using hNT₀.2.2.1
    have hy₀_hi : w₀.y_v ≤ (2 * w + 1 + b) / (w₀.v + 1) := by simpa only [hw₀_eq, hb₀_eq] using hNT₀.2.2.2
    have hnotEE₀ : ¬ (Even (w₀.u - 1) ∧ Even (w₀.v - 1)) := fun hEE =>
      hnotZO₀ ⟨w₀.u - 1, w₀.v - 1, by omega, Or.inr (Or.inr hEE), noTrig_layerW_le_add_tauAB c w₀.hhT w₀ hu₀ hv₀⟩
    have hw3 : 3 ≤ w := hKb.2.2.1
    have har := trig_s1_w4_trig_M3_arith hw3 h3b2 hw2_lo h3b2' hG4_b hu₀ hv₀ (by omega) hnotEE₀ hbon1 hbon2
    have htau_hi : ∀ h ∈ Finset.Icc (s₀ + 1) c.D, HasTauBound c h := fun h hh =>
      trig_all_hasTauBound c hnoFB (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩)
    refine remRed_close_topTau_skip_alpha1 c hK_max hnt (M := 3) (s := s₀) (α₀ := w'.u - 1) (β₀ := w'.v - 1)
      (h_t := 3) (S_rem := w - (2 * w + 1 + b) / 3) le_rfl (by omega) hs₀D (by omega) (by omega) (by omega) le_rfl
      (fun h hh => hlow_rem h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; omega⟩))
      hrem_surp
      (fun h hh => hzo_mid h (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩))
      (fun _ => 0) (fun h hh => by simp only [add_zero]; exact htau_hi h hh) ?_
    simp only [Finset.sum_const_zero, add_zero, ↓reduceIte]
    change layerW c.F 4 + layerW c.F s₀ + 1 ≤ _
    have hE₀_ub : layerW c.F s₀ - c.Δ ≤ (2 * w + 1 + b) / (w₀.u + 1) + (2 * w + 1 + b) / (w₀.v + 1) - 1 - w := by omega
    have hS4' := hS4
    clear hrem_surp hS3 hE₀_gt h4Red h4Blue hK2gap htau_hi hzo_mid hlow_rem hKb hKb2 hNT₀ hnotZO₀ hnotEE₀ hbon1 hbon2 hbGt hG4_b hS4
    linarith only [hS4', hE₀_ub, har, (le_tsub_add (a := c.Δ) (b := layerW c.F s₀)).trans_eq (add_comm _ _)]

private lemma mid_hrem_bRB_arith {w b w2 b2 bRt bBt Gt G' : ℕ}
    (_hw3 : 3 ≤ w) (hw2_3 : 3 ≤ w2) (h3b2 : 3 * b + 2 ≤ 2 * w)
    (hw2_lo : 3 * b < 2 * w2) (h3b2' : 3 * b2 + 2 ≤ 2 * w2)
    (_hb1 : 1 ≤ b) (hbRtBt : bRt + bBt ≤ b) (hGt : b ≤ 6 * Gt + 1) (_hG' : b ≤ 6 * G' + 1) :
    (2 * w + 1 + bBt) / 3 ≤
      (w + Gt - (2 * w + 1 + bRt) / 3) + (w2 + G' - (2 * w2 + 1 + b2 / 2) / 4) +
        (w + (b + 4) / 6 - (2 * w + 1 + b) / 3) + 2 := by
  have h3q := Nat.mul_div_le (2 * w + 1 + b) 3
  have h3qR := Nat.mul_div_le (2 * w + 1 + bRt) 3
  have h3qB := Nat.mul_div_le (2 * w + 1 + bBt) 3
  have h4q2 := Nat.mul_div_le (2 * w2 + 1 + b2 / 2) 4
  have h6b : b + 4 ≤ 6 * ((b + 4) / 6) + 5 := by omega
  have h2b2 : 2 * (b2 / 2) ≤ b2 := Nat.mul_div_le b2 2
  have hq3_le : (2 * w + 1 + b) / 3 ≤ w + (b + 4) / 6 := by omega
  have hq3R_le : (2 * w + 1 + bRt) / 3 ≤ w + Gt := by omega
  have hq4_le : (2 * w2 + 1 + b2 / 2) / 4 ≤ w2 + G' := by omega
  zify [hq3_le, hq3R_le, hq4_le]
  linarith

private lemma stage1_close_mid_hrem_lt_h' (c : CaseIICtx) (htop : CaseIITopData c) (hnoFB : ¬ HasFitBdry c)
    {K_max : Finset (Fin c.N)} (hK_max : K_max ∈ c.Ks)
    (w_trig : TrappedWitness c 3) (hK_eq : w_trig.K_star = K_max) (hu_t : w_trig.u = 2) (hv_t : w_trig.v = 2)
    (hq3_lt_xt : (2 * (K_max.card / 2) + 1 + bdryDef c.G c.D K_max) / 3 < w_trig.x_u)
    {h_rem s₀ h' Gt G'R G'B : ℕ} (hhrem4 : 4 ≤ h_rem) (hhrem_lt_h' : h_rem < h') (hh'lt : h' < s₀) (hs₀D : s₀ ≤ c.D)
    (hhrem_notT : h_rem ∉ c.T) (hhrem_lt : c.Δ + layerW (c.F_red K_max) h_rem < layerW c.F h_rem)
    (hzo_mid : ∀ h ∈ Finset.Icc 4 (s₀ - 1), IsZOCovered c h)
    (hbGt : bdryDef c.G c.D K_max = 0 ∨ bdryDef c.G c.D K_max ≤ 6 * Gt + 1)
    (hS3 : layerW c.F 3 + (K_max.card / 2 + Gt - (2 * (K_max.card / 2) + 1 + bdryDef c.G c.D K_max) / 3) ≤
      c.Δ + tauAB c.H 1 1)
    (w' : TrappedWitness c h') (hG'_b : bdryDef c.G c.D K_max = 0 ∨ bdryDef c.G c.D K_max ≤ 6 * (G'R + G'B) + 1)
    (hSh' : layerW c.F h' + (w'.w_star + (G'R + G'B) - (2 * w'.w_star + 1 + w'.b_star / 2) / 4) ≤
      c.Δ + tauAB c.H (w'.u - 1) (w'.v - 1))
    (w₀ : TrappedWitness c s₀) (hK₀ : w₀.K_star = K_max) (hNT₀ : IsNoTrigBounded w₀) (hnotZO₀ : ¬ IsZOCovered c s₀)
    (hE₀_gt : c.Δ + (K_max.card / 2 + Gt - (2 * (K_max.card / 2) + 1 + bdryDef c.G c.D K_max) / 3) + c.Bonus <
      layerW c.F s₀ + 1) : c.Goal := by
  have hk0 := htop.hk0
  set w := K_max.card / 2
  set b := bdryDef c.G c.D K_max
  have hKb := c.hK_bounds hK_max
  have hw3 : 3 ≤ w := hKb.2.2.1
  have h3b2 : 3 * b + 2 ≤ 2 * w := (hK_bounds_3b_add2_le c hK_max).1
  have hbGt' : b = 0 ∨ b ≤ 6 * Gt + 1 := hbGt
  have h3b2' : 3 * w'.b_star + 2 ≤ 2 * w'.w_star := (hK_bounds_3b_add2_le c w'.hK).1
  have hKb2 := c.hK_bounds w'.hK
  have hw2_lo : 3 * b < 2 * w'.w_star := by
    change 3 * bdryDef c.G c.D K_max < 2 * (w'.K_star.card / 2); omega
  have hbon1 := c.hBonus_pos
  have hbon2 : 1 ≤ b → 2 ≤ c.Bonus := fun hb => bonus_ge2_of_bdry_pos c htop hK_max hb
  have hw₀_eq : w₀.w_star = w := by simp [TrappedWitness.w_star, hK₀, w]
  have hb₀_eq : w₀.b_star = b := by simp [TrappedWitness.b_star, hK₀, b]
  have hu₀ := hNT₀.1; have hv₀ := hNT₀.2.1; have huv₀ := w₀.huv
  have ⟨hW0_sub, _⟩ := w₀.hWh_sub_Δ
  have hx₀_hi : w₀.x_u ≤ (2 * w + 1 + b) / (w₀.u + 1) := by simpa only [hw₀_eq, hb₀_eq] using hNT₀.2.2.1
  have hy₀_hi : w₀.y_v ≤ (2 * w + 1 + b) / (w₀.v + 1) := by simpa only [hw₀_eq, hb₀_eq] using hNT₀.2.2.2
  have hE₀_ub : layerW c.F s₀ - c.Δ ≤ (2 * w + 1 + b) / (w₀.u + 1) + (2 * w + 1 + b) / (w₀.v + 1) - 1 - w := by omega
  obtain ⟨z₀, U, V, hz0, hU1, hV1, hUV, hAn, hBm, hWh_le, _, _, _⟩ :=
    fred_trapped_notT_blue_dom c hk0 hK_max (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hhrem_notT hhrem_lt
  have hz0_S' := s_rest_mem_S' hz0
  by_cases hUeq1 : U = 1
  · have hVeq : V = h_rem := by omega
    rw [hUeq1] at hAn hWh_le; rw [hVeq] at hBm hWh_le
    have hShr : layerW c.F h_rem + (w - (2 * w + 1 + b) / (h_rem + 1)) ≤ c.Δ + tauAB c.H 0 (h_rem - 1) :=
      fred_notT_U1_zo_surp hk0 hK_max hhrem4 hz0 hAn hBm hWh_le
    have hdiv : (2 * w + 1 + b) / (h_rem + 1) ≤ (2 * w + 1 + b) / 4 := Nat.div_le_div_left (by omega) (by omega)
    have hShr4 : layerW c.F h_rem + (w - (2 * w + 1 + b) / 4) ≤ c.Δ + tauAB c.H 0 (h_rem - 1) :=
      le_trans (Nat.add_le_add_left (Nat.sub_le_sub_left hdiv w) _) hShr
    have har := trig_s1_K2_bdry5_arith hw3 h3b2 (by omega) h3b2 hbGt' hu₀ hv₀ (by omega) hbon1 hbon2
    have hS3' : layerW c.F 3 + (w + Gt - (2 * w + 1 + b) / 3) ≤ c.Δ + tauAB c.H 1 1 := hS3
    exact stage1_close_skip_s0_with_mid c hnoFB (by omega) hs₀D hhrem4 (by omega) hzo_mid hS3'
      ⟨0, h_rem - 1, by omega, Or.inl rfl, hShr4⟩
      (by linarith only [hE₀_ub, har, (le_tsub_add (a := c.Δ) (b := layerW c.F s₀)).trans_eq (add_comm _ _)])
  · have hVeq1 : V = 1 := by
      by_contra hV2; push Not at hV2
      exact not_both_ge_of_trapped hk0 w_trig hz0_S'
        (by rw [hu_t]; exact lt_of_lt_of_le hAn (countGe_antitone_val c.n (by omega)))
        (by rw [hv_t]; exact lt_of_lt_of_le hBm (countGe_antitone_val c.m (by omega)))
    have hUeq : U = h_rem := by omega
    rw [hUeq] at hAn hWh_le; rw [hVeq1] at hBm hWh_le
    have hge3 := layerW_shiftFam_ge_of_UV (k := c.k) c.hn c.hm c.hS' hz0_S' (h := 3) (by omega) (U := 3) (V := 1)
      (by omega) le_rfl (by omega) (lt_of_lt_of_le hAn (countGe_antitone_val c.n (by omega))) hBm
    change _ ≤ layerW c.F' 3 at hge3
    have hlt3 := (mem_trappedLayers_iff.mp w_trig.hhT).2
    have ⟨hx_t, hy_t⟩ := trappedWitness_xy_le_wstar hk0 w_trig
    have ⟨hW3_sub, _⟩ := w_trig.hWh_sub_Δ
    have hwt_eq : w_trig.w_star = w := by simp [TrappedWitness.w_star, hK_eq, w]
    have hbt_eq : w_trig.b_star = b := by simp [TrappedWitness.b_star, hK_eq, b]
    have hEhr_lt_E3 : layerW c.F h_rem - c.Δ < layerW c.F 3 - c.Δ := by
      have : countGe c.n h_rem ≤ countGe c.n 3 := countGe_antitone_val c.n (by omega)
      omega
    have ⟨hEs₀_le, hEs₀_b0⟩ := stage1_noTrig_ge6_E_le_halfb (by omega : 6 ≤ s₀) w₀ hK₀ hNT₀
    have hb1 : 1 ≤ b := by
      by_contra h0; push Not at h0; have := hEs₀_b0 (by omega); omega
    have hbon := hbon2 hb1
    obtain ⟨GtR, GtB, bRt, bBt, hbRtBt, hbGt2, _, htRed, htBlue⟩ :=
      witness_multi_smart_bRB_full htop w_trig (by omega) (by omega)
    rw [hbt_eq] at hbRtBt hbGt2
    have hGt2 : b ≤ 6 * (GtR + GtB) + 1 := hbGt2.resolve_left (by omega)
    have hS3_bRt : layerW c.F 3 + (w + (GtR + GtB) - (2 * w + 1 + bRt) / 3) ≤ c.Δ + tauAB c.H 1 1 := by
      have hdiv := Nat.div_le_div_right (c := 3) (by omega : 2 * w + 1 + bRt ≤ 2 * w + 1 + b)
      have h1 := htRed 0 (by omega) (by have := w_trig.hyv_lo; omega)
        (by rw [hwt_eq, hu_t]; simp only [Nat.sub_zero]; norm_num; linarith only [hdiv, hq3_lt_xt])
      rw [hwt_eq, hu_t, hv_t, add_assoc] at h1; simp only [Nat.sub_zero] at h1; norm_num at h1; exact h1
    by_cases hhalf : bRt ≤ b / 2 ∨ (2 * w + 1 + bBt) / 3 < w_trig.y_v
    · have hS3_half : layerW c.F 3 + (w + (GtR + GtB) - (2 * w + 1 + b / 2) / 3) ≤ c.Δ + tauAB c.H 1 1 := by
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
      refine trig_close_M1_tau11_skip c (s := s₀) (by omega) hs₀D (isZOCovered_two_of_noFB c hnoFB) hzo_mid
        (fun _ => 0) (fun h hh => by
          simp only [add_zero]
          exact trig_all_hasTauBound c hnoFB (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩)) ?_
      simp only [Finset.sum_const_zero, add_zero]
      have h3qh : 3 * ((2 * w + 1 + b / 2) / 3) ≤ 2 * w + 1 + b / 2 := Nat.mul_div_le _ 3
      have h2b : 2 * ((b - 1) / 2) ≤ b - 1 := Nat.mul_div_le _ 2
      have h2b' : 2 * (b / 2) ≤ b := Nat.mul_div_le b 2
      have hq_le : (2 * w + 1 + b / 2) / 3 ≤ w + (GtR + GtB) := by linarith only [h3qh, h2b', h3b2, hw3]
      have hEs₀_le' : layerW c.F s₀ - c.Δ ≤ (b - 1) / 2 := hEs₀_le
      have hkey : (b - 1) / 2 + 1 ≤ (w + (GtR + GtB) - (2 * w + 1 + b / 2) / 3) + 2 := by
        zify [hq_le, hb1] at h2b ⊢; linarith only [h3qh, h2b, h2b', h3b2, hGt2, hb1, hw3]
      linarith only [hkey, hS3_half, hEs₀_le', hbon, (le_tsub_add (a := c.Δ) (b := layerW c.F s₀)).trans_eq (add_comm _ _)]
    push Not at hhalf
    have hE3_ub : layerW c.F 3 - c.Δ ≤ (2 * w + 1 + bBt) / 3 - 1 := by omega
    have hS₀_ge6 := stage1_s1_ge6_surp htop hK_max hb1 (by omega : 6 ≤ s₀) hs₀D w₀ hK₀ hNT₀ hnotZO₀
    have htau_hi : ∀ h ∈ Finset.Icc (h_rem + 1) c.D, HasTauBound c h := fun h hh =>
      trig_all_hasTauBound c hnoFB (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩)
    set Sh'v := w'.w_star + (G'R + G'B) - (2 * w'.w_star + 1 + w'.b_star / 2) / 4
    set S0v := w + (b + 4) / 6 - (2 * w + 1 + b) / 3
    refine trig_close_M1_tau11_skip c (s := h_rem) hhrem4 (by omega) (isZOCovered_two_of_noFB c hnoFB)
      (fun h hh => hzo_mid h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; omega⟩))
      (fun h => if h = h' then Sh'v else if h = s₀ then S0v else 0)
      (fun h hh => by
        by_cases h1 : h = h'
        · subst h1; simp only [↓reduceIte]; exact ⟨w'.u - 1, w'.v - 1, by have := w'.hu1; have := w'.hv1; have := w'.huv; omega, hSh'⟩
        · by_cases h2 : h = s₀
          · subst h2; simp only [h1, ↓reduceIte]; exact ⟨w₀.u - 1, w₀.v - 1, by omega, hS₀_ge6⟩
          · simp only [h1, h2, ↓reduceIte, add_zero]; exact htau_hi h hh) ?_
    have hh'_m : h' ∈ Finset.Icc (h_rem + 1) c.D := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hs₀_m : s₀ ∈ (Finset.Icc (h_rem + 1) c.D).erase h' :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, hs₀D⟩⟩
    have hsum_ge : Sh'v + S0v ≤
        ∑ h ∈ Finset.Icc (h_rem + 1) c.D, (if h = h' then Sh'v else if h = s₀ then S0v else 0) := by
      rw [← Finset.add_sum_erase _ _ hh'_m, if_pos rfl]
      rw [← Finset.add_sum_erase _ _ hs₀_m, if_neg (by omega), if_pos rfl]; omega
    have hG' : b ≤ 6 * (G'R + G'B) + 1 := hG'_b.resolve_left (by omega)
    have hw2_3 : 3 ≤ w'.w_star := hKb2.2.2.1
    have hw3 : 3 ≤ w := hKb.2.2.1
    have har := mid_hrem_bRB_arith hw3 hw2_3 h3b2 hw2_lo h3b2' hb1 hbRtBt hGt2 hG'
    dsimp only [Sh'v, S0v] at hsum_ge
    have hEhr_ub : (layerW c.F h_rem - c.Δ) + 1 ≤ (2 * w + 1 + bBt) / 3 :=
      le_trans hEhr_lt_E3 (le_trans hE3_ub (Nat.sub_le _ 1))
    linarith only [hS3_bRt, hEhr_ub, hsum_ge, har, hbon,
      (le_tsub_add (a := c.Δ) (b := layerW c.F h_rem)).trans_eq (add_comm _ _)]

private lemma stage1_mid_ge5_surp {c : CaseIICtx} (htop : CaseIITopData c)
    {w h' G'R G'B b'R b'B : ℕ} (hh'5 : 5 ≤ h')
    (w' : TrappedWitness c h') (hu'2 : 2 ≤ w'.u) (hv'2 : 2 ≤ w'.v)
    (hw2_le : w'.w_star ≤ w) (h3b2' : 3 * w'.b_star + 2 ≤ 2 * w'.w_star)
    (hb'RB : b'R + b'B ≤ w'.b_star)
    (hEh'_gt : (8 * w + 3) / 12 < layerW c.F h' - c.Δ + 1)
    (h'Red : ∀ t, t ≤ 2 * w'.w_star + 1 → t < w'.y_v + G'B →
      (2 * w'.w_star + 1 - t + (b'R - t)) / (w'.u + 1) < w'.x_u + G'R →
      layerW c.F h' + (w'.w_star + G'R + G'B - (2 * w'.w_star + 1 - t + (b'R - t)) / (w'.u + 1) - t) ≤
        c.Δ + tauAB c.H (w'.u - 1) (w'.v - 1))
    (h'Blue : ∀ t, t ≤ 2 * w'.w_star + 1 → t < w'.x_u + G'R →
      (2 * w'.w_star + 1 - t + (b'B - t)) / (w'.v + 1) < w'.y_v + G'B →
      layerW c.F h' + (w'.w_star + G'R + G'B - (2 * w'.w_star + 1 - t + (b'B - t)) / (w'.v + 1) - t) ≤
        c.Δ + tauAB c.H (w'.u - 1) (w'.v - 1)) :
    layerW c.F h' + (w'.w_star + (G'R + G'B) - (2 * w'.w_star + 1 + w'.b_star / 2) / 4) ≤
      c.Δ + tauAB c.H (w'.u - 1) (w'.v - 1) := by
  have ⟨hW'_sub, _⟩ := w'.hWh_sub_Δ
  have ⟨hx'_w2, hy'_w2⟩ := trappedWitness_xy_le_wstar htop.hk0 w'
  have hx'_lo : 2 ≤ w'.x_u := by have := w'.hxu_lo; dsimp only [TrappedWitness.x_u, TrappedWitness.a', TrappedWitness.W₁]; omega
  have hy'_lo : 2 ≤ w'.y_v := w'.hyv_lo
  have huv' : w'.u + w'.v = h' + 1 := w'.huv
  have h12 : 8 * w + 3 ≤ 12 * ((8 * w + 3) / 12) + 11 := by omega
  have h4q2 : 4 * ((2 * w'.w_star + 1 + w'.b_star) / 4) ≤ 2 * w'.w_star + 1 + w'.b_star := Nat.mul_div_le _ 4
  have h5q2 : 5 * ((2 * w'.w_star + 1 + w'.b_star) / 5) ≤ 2 * w'.w_star + 1 + w'.b_star := Nat.mul_div_le _ 5
  have h4h : 2 * w'.w_star + 1 + w'.b_star / 2 ≤ 4 * ((2 * w'.w_star + 1 + w'.b_star / 2) / 4) + 3 := by omega
  have hx'_gt : (2 * w'.w_star + 1 + w'.b_star) / 4 < w'.x_u := by omega
  have hy'_gt : (2 * w'.w_star + 1 + w'.b_star) / 4 < w'.y_v := by omega
  have hq5_le : (2 * w'.w_star + 1 + w'.b_star) / 5 ≤ (2 * w'.w_star + 1 + w'.b_star / 2) / 4 := by omega
  have hq_mon : (2 * w'.w_star + 1 + w'.b_star / 2) / 4 ≤ (2 * w'.w_star + 1 + w'.b_star) / 4 :=
    Nat.div_le_div_right (by omega)
  by_cases hu'3 : 3 ≤ w'.u
  · by_cases hv'3 : 3 ≤ w'.v
    · by_cases hbR : b'R ≤ w'.b_star / 2
      · have hdiv : (2 * w'.w_star + 1 - 0 + (b'R - 0)) / (w'.u + 1) ≤ (2 * w'.w_star + 1 + w'.b_star / 2) / 4 :=
          le_trans (Nat.div_le_div_left (by omega : 4 ≤ w'.u + 1) (by omega)) (Nat.div_le_div_right (by omega))
        have h1 := h'Red 0 (by omega) (by omega) (by omega)
        simp only [Nat.sub_zero] at h1 hdiv; omega
      · have hbB : b'B ≤ w'.b_star / 2 := by omega
        have hdiv : (2 * w'.w_star + 1 - 0 + (b'B - 0)) / (w'.v + 1) ≤ (2 * w'.w_star + 1 + w'.b_star / 2) / 4 :=
          le_trans (Nat.div_le_div_left (by omega : 4 ≤ w'.v + 1) (by omega)) (Nat.div_le_div_right (by omega))
        have h1 := h'Blue 0 (by omega) (by omega) (by omega)
        simp only [Nat.sub_zero] at h1 hdiv; omega
    · have hdiv : (2 * w'.w_star + 1 - 0 + (b'R - 0)) / (w'.u + 1) ≤ (2 * w'.w_star + 1 + w'.b_star) / 5 :=
        le_trans (Nat.div_le_div_left (by omega : 5 ≤ w'.u + 1) (by omega)) (Nat.div_le_div_right (by omega))
      have h1 := h'Red 0 (by omega) (by omega) (by omega)
      simp only [Nat.sub_zero] at h1 hdiv; omega
  · have hdiv : (2 * w'.w_star + 1 - 0 + (b'B - 0)) / (w'.v + 1) ≤ (2 * w'.w_star + 1 + w'.b_star) / 5 :=
      le_trans (Nat.div_le_div_left (by omega : 5 ≤ w'.v + 1) (by omega)) (Nat.div_le_div_right (by omega))
    have h1 := h'Blue 0 (by omega) (by omega) (by omega)
    simp only [Nat.sub_zero] at h1 hdiv; omega

/-- Closes any `h' ∈ Icc 4 (s₀ - 1) ∩ c.T` (minimum such `h'`) in Stage 1 (`h_rem < s₀`). -/
theorem stage1_close_mid_mem_T (c : CaseIICtx) (htop : CaseIITopData c) (hnoFB : ¬ HasFitBdry c)
    {K_max : Finset (Fin c.N)} (hK_max : K_max ∈ c.Ks)
    (hK_max_ge : ∀ K ∈ c.Ks, K.card ≤ K_max.card)
    (hnt : 1 ≤ exactRemQKCount c.n (K_max.card / 2) (bdryDef c.G c.D K_max) c.k 1)
    (w_trig : TrappedWitness c 3) (hK_eq : w_trig.K_star = K_max) (hu_t : w_trig.u = 2) (hv_t : w_trig.v = 2)
    (hq3_lt_xt : (2 * (K_max.card / 2) + 1 + bdryDef c.G c.D K_max) / 3 < w_trig.x_u)
    (hrem_surp : layerW c.F 3 + (K_max.card / 2 - (2 * (K_max.card / 2) + 1 + bdryDef c.G c.D K_max) / 3) ≤
      c.Δ + layerW (c.F_red K_max) 3)
    {h_rem s₀ h' Gt : ℕ} (hhrem4 : 4 ≤ h_rem) (hhrem_lt : c.Δ + layerW (c.F_red K_max) h_rem < layerW c.F h_rem)
    (hlow_rem : ∀ h ∈ Finset.Icc 1 (h_rem - 1), layerW c.F h ≤ c.Δ + layerW (c.F_red K_max) h)
    (hh'4 : 4 ≤ h') (hh'lt : h' < s₀) (hs₀D : s₀ ≤ c.D)
    (hh'T : h' ∈ c.T) (hnotT_below : ∀ h ∈ Finset.Icc 4 (h' - 1), h ∉ c.T)
    (hzo_mid : ∀ h ∈ Finset.Icc 4 (s₀ - 1), IsZOCovered c h)
    (hbGt : bdryDef c.G c.D K_max = 0 ∨ bdryDef c.G c.D K_max ≤ 6 * Gt + 1)
    (hS3 : layerW c.F 3 + (K_max.card / 2 + Gt - (2 * (K_max.card / 2) + 1 + bdryDef c.G c.D K_max) / 3) ≤
      c.Δ + tauAB c.H 1 1)
    (w₀ : TrappedWitness c s₀) (hK₀ : w₀.K_star = K_max) (hNT₀ : IsNoTrigBounded w₀) (hnotZO₀ : ¬ IsZOCovered c s₀)
    (hE₀_gt : c.Δ + (K_max.card / 2 + Gt - (2 * (K_max.card / 2) + 1 + bdryDef c.G c.D K_max) / 3) + c.Bonus <
      layerW c.F s₀ + 1) : c.Goal := by
  have hk0 := htop.hk0
  set w := K_max.card / 2
  set b := bdryDef c.G c.D K_max
  have hKb := c.hK_bounds hK_max
  have hw3 : 3 ≤ w := hKb.2.2.1
  have h3b2 : 3 * b + 2 ≤ 2 * w := (hK_bounds_3b_add2_le c hK_max).1
  have hbGt' : b = 0 ∨ b ≤ 6 * Gt + 1 := hbGt
  have hbon1 := c.hBonus_pos
  have hbon2 : 1 ≤ b → 2 ≤ c.Bonus := fun hb => bonus_ge2_of_bdry_pos c htop hK_max hb
  have hw₀_eq : w₀.w_star = w := by simp [TrappedWitness.w_star, hK₀, w]
  have hb₀_eq : w₀.b_star = b := by simp [TrappedWitness.b_star, hK₀, b]
  have hu₀ := hNT₀.1; have hv₀ := hNT₀.2.1; have huv₀ := w₀.huv
  have ⟨hW0_sub, _⟩ := w₀.hWh_sub_Δ
  have hnotEE₀ : ¬ (Even (w₀.u - 1) ∧ Even (w₀.v - 1)) := fun hEE =>
    hnotZO₀ ⟨w₀.u - 1, w₀.v - 1, by omega, Or.inr (Or.inr hEE), noTrig_layerW_le_add_tauAB c w₀.hhT w₀ hu₀ hv₀⟩
  have hx₀_hi : w₀.x_u ≤ (2 * w + 1 + b) / (w₀.u + 1) := by simpa only [hw₀_eq, hb₀_eq] using hNT₀.2.2.1
  have hy₀_hi : w₀.y_v ≤ (2 * w + 1 + b) / (w₀.v + 1) := by simpa only [hw₀_eq, hb₀_eq] using hNT₀.2.2.2
  have hE₀_ub : layerW c.F s₀ - c.Δ ≤ (2 * w + 1 + b) / (w₀.u + 1) + (2 * w + 1 + b) / (w₀.v + 1) - 1 - w := by omega
  by_cases hh4 : h' = 4
  · subst hh4
    let w' := c.witness_of_mem_T hh'T
    have hKb2 := c.hK_bounds w'.hK
    have h3b2' : 3 * w'.b_star + 2 ≤ 2 * w'.w_star := (hK_bounds_3b_add2_le c w'.hK).1
    have hw2_le : w'.w_star ≤ w := Nat.div_le_div_right (hK_max_ge w'.K_star w'.hK)
    have hw2_lo : 3 * b < 2 * w'.w_star := by
      change 3 * bdryDef c.G c.D K_max < 2 * (w'.K_star.card / 2); omega
    have ⟨hW'_sub, _⟩ := w'.hWh_sub_Δ
    have ⟨hx'_w2, hy'_w2⟩ := trappedWitness_xy_le_wstar hk0 w'
    by_cases hbdry : w'.u = 1 ∨ w'.v = 1
    · have hq_or_S : (layerW c.F 4 - c.Δ + 1 ≤ (2 * w'.w_star + 1 + w'.b_star) / 5) ∨
          (∃ α β, α + β = 3 ∧ (α = 0 ∨ β = 0 ∨ (Even α ∧ Even β)) ∧
            layerW c.F 4 + (w'.w_star - (2 * w'.w_star + 1 + w'.b_star) / 5) ≤ c.Δ + tauAB c.H α β) := by
        rcases hbdry with hu1 | hv1
        · by_cases hgt : (2 * w'.w_star + 1 + w'.b_star) / 5 < w'.y_v
          · exact Or.inr ⟨0, 3, rfl, Or.inl rfl, bdry_y_gt_q_zo_surp w' hu1 hgt⟩
          · exact Or.inl (by omega)
        · by_cases hgt : (2 * w'.w_star + 1 + w'.b_star) / 5 < w'.x_u
          · exact Or.inr ⟨3, 0, rfl, Or.inr (Or.inl rfl), bdry_x_gt_q_zo_surp w' hv1 hgt⟩
          · exact Or.inl (by omega)
      rcases hq_or_S with hsmall | hS_zo
      · refine stage1_close_skip_small_h' c htop hnoFB hK_max le_rfl hh'lt hs₀D hzo_mid hbGt hS3 w₀ hK₀ hNT₀ hnotZO₀ hE₀_gt
          (Or.inl ⟨rfl, ?_⟩)
        have h12 : 12 * ((7 * w + 3) / 12) + 11 ≥ 7 * w + 3 := by omega
        omega
      · have har := trig_s1_K2_bdry4_arith hw3 h3b2 hw2_lo h3b2' hbGt' hu₀ hv₀ (by omega) hnotEE₀ hbon1 hbon2
        have hS3' : layerW c.F 3 + (w + Gt - (2 * w + 1 + b) / 3) ≤ c.Δ + tauAB c.H 1 1 := hS3
        exact stage1_close_skip_s0_with_mid c hnoFB (by omega) hs₀D le_rfl hh'lt hzo_mid hS3' hS_zo
          (by linarith only [hE₀_ub, har, (le_tsub_add (a := c.Δ) (b := layerW c.F s₀)).trans_eq (add_comm _ _)])
    · exact stage1_close_mid_h4_interior c htop hnoFB hK_max hK_max_ge hnt hrem_surp hhrem4 hlow_rem
        (by omega) hs₀D hzo_mid hbGt hS3 w₀ hK₀ hNT₀ hnotZO₀ hE₀_gt w' (by have := w'.hu1; omega) (by have := w'.hv1; omega)
  -- `5 ≤ h' < s₀` (`6 ≤ s₀`)
  let w' := c.witness_of_mem_T hh'T
  have hKb2 := c.hK_bounds w'.hK
  have hw2_3 : 3 ≤ w'.w_star := hKb2.2.2.1
  have h3b2' : 3 * w'.b_star + 2 ≤ 2 * w'.w_star := (hK_bounds_3b_add2_le c w'.hK).1
  have hw2_le : w'.w_star ≤ w := Nat.div_le_div_right (hK_max_ge w'.K_star w'.hK)
  have hw2_lo : 3 * b < 2 * w'.w_star := by
    change 3 * bdryDef c.G c.D K_max < 2 * (w'.K_star.card / 2); omega
  have ⟨hW'_sub, _⟩ := w'.hWh_sub_Δ
  have ⟨hx'_w2, hy'_w2⟩ := trappedWitness_xy_le_wstar hk0 w'
  by_cases hbdry : w'.u = 1 ∨ w'.v = 1
  · have hq_or_S : (layerW c.F h' - c.Δ + 1 ≤ (2 * w'.w_star + 1 + w'.b_star) / (h' + 1)) ∨
        (∃ α β, α + β = h' - 1 ∧ (α = 0 ∨ β = 0 ∨ (Even α ∧ Even β)) ∧
          layerW c.F h' + (w'.w_star - (2 * w'.w_star + 1 + w'.b_star) / 4) ≤ c.Δ + tauAB c.H α β) := by
      have hdiv : (2 * w'.w_star + 1 + w'.b_star) / (h' + 1) ≤ (2 * w'.w_star + 1 + w'.b_star) / 4 :=
        Nat.div_le_div_left (by omega) (by omega)
      rcases hbdry with hu1 | hv1
      · by_cases hgt : (2 * w'.w_star + 1 + w'.b_star) / (h' + 1) < w'.y_v
        · have h1 := bdry_y_gt_q_zo_surp w' hu1 hgt
          exact Or.inr ⟨0, h' - 1, by omega, Or.inl rfl, by omega⟩
        · exact Or.inl (by omega)
      · by_cases hgt : (2 * w'.w_star + 1 + w'.b_star) / (h' + 1) < w'.x_u
        · have h1 := bdry_x_gt_q_zo_surp w' hv1 hgt
          exact Or.inr ⟨h' - 1, 0, by omega, Or.inr (Or.inl rfl), by omega⟩
        · exact Or.inl (by omega)
    rcases hq_or_S with hsmall | hS_zo
    · refine stage1_close_skip_small_h' c htop hnoFB hK_max hh'4 hh'lt hs₀D hzo_mid hbGt hS3 w₀ hK₀ hNT₀ hnotZO₀ hE₀_gt
        (Or.inr ⟨by omega, ?_⟩)
      have hdiv := Nat.div_le_div_left (a := 2 * w'.w_star + 1 + w'.b_star) (by omega : 6 ≤ h' + 1) (by omega)
      have h6 : 6 * ((2 * w'.w_star + 1 + w'.b_star) / 6) ≤ 2 * w'.w_star + 1 + w'.b_star := Nat.mul_div_le _ 6
      have h12 : 12 * ((8 * w + 3) / 12) + 11 ≥ 8 * w + 3 := by omega
      omega
    · have har := trig_s1_K2_bdry5_arith hw3 h3b2 hw2_lo h3b2' hbGt' hu₀ hv₀ (by omega) hbon1 hbon2
      have hS3' : layerW c.F 3 + (w + Gt - (2 * w + 1 + b) / 3) ≤ c.Δ + tauAB c.H 1 1 := hS3
      exact stage1_close_skip_s0_with_mid c hnoFB (by omega) hs₀D hh'4 hh'lt hzo_mid hS3' hS_zo
        (by linarith only [hE₀_ub, har, (le_tsub_add (a := c.Δ) (b := layerW c.F s₀)).trans_eq (add_comm _ _)])
  have hu'2 : 2 ≤ w'.u := by have := w'.hu1; omega
  have hv'2 : 2 ≤ w'.v := by have := w'.hv1; omega
  have huv' := w'.huv
  by_cases hEh'_sm : layerW c.F h' - c.Δ + 1 ≤ (8 * w + 3) / 12
  · exact stage1_close_skip_small_h' c htop hnoFB hK_max hh'4 hh'lt hs₀D hzo_mid hbGt hS3 w₀ hK₀ hNT₀ hnotZO₀ hE₀_gt
      (Or.inr ⟨by omega, hEh'_sm⟩)
  push Not at hEh'_sm
  by_cases hEE' : Even (w'.u - 1) ∧ Even (w'.v - 1)
  · have hu'3 : 3 ≤ w'.u := by rcases hEE'.1 with ⟨k, hk⟩; omega
    have h12 : 12 * ((8 * w + 3) / 12) + 11 ≥ 8 * w + 3 := by omega
    have h4q2 : 4 * ((2 * w'.w_star + 1 + w'.b_star) / 4) ≤ 2 * w'.w_star + 1 + w'.b_star := Nat.mul_div_le _ 4
    have hcap_le : noTrigBCap w'.b_star w'.u w'.v ≤ w'.b_star := by unfold noTrigBCap; split_ifs <;> omega
    have hdU : (2 * w'.w_star + 1 + noTrigBCap w'.b_star w'.u w'.v) / (w'.u + 1) ≤ (2 * w'.w_star + 1 + w'.b_star) / 4 :=
      le_trans (Nat.div_le_div_left (by omega : 4 ≤ w'.u + 1) (by omega)) (Nat.div_le_div_right (by omega))
    have hSh' : layerW c.F h' + (w'.w_star - (2 * w'.w_star + 1 + w'.b_star) / 4) ≤ c.Δ + tauAB c.H (w'.u - 1) (w'.v - 1) := by
      have h1 := (witness_multi_triggered_red w' hu'2 hv'2 (by omega)).1; omega
    have har := trig_s1_K2_bdry5_arith hw3 h3b2 hw2_lo h3b2' hbGt' hu₀ hv₀ (by omega) hbon1 hbon2
    have hS3' : layerW c.F 3 + (w + Gt - (2 * w + 1 + b) / 3) ≤ c.Δ + tauAB c.H 1 1 := hS3
    exact stage1_close_skip_s0_with_mid c hnoFB (by omega) hs₀D hh'4 hh'lt hzo_mid hS3'
      ⟨w'.u - 1, w'.v - 1, by omega, Or.inr (Or.inr hEE'), hSh'⟩
      (by linarith only [hE₀_ub, har, (le_tsub_add (a := c.Δ) (b := layerW c.F s₀)).trans_eq (add_comm _ _)])
  obtain ⟨G'R, G'B, b'R, b'B, hb'RB, _, hK2gap, h'Red, h'Blue⟩ := witness_multi_smart_bRB_full htop w' hu'2 hv'2
  have hG'_b := stage1_gap_Kmax_of_witness htop hK_max w' hK2gap
  have hSh' := stage1_mid_ge5_surp htop (by omega) w' hu'2 hv'2 hw2_le h3b2' hb'RB hEh'_sm h'Red h'Blue
  by_cases hle_rem : h' ≤ h_rem
  · have ⟨hEs₀_le, _⟩ := stage1_noTrig_ge6_E_le_halfb (by omega : 6 ≤ s₀) w₀ hK₀ hNT₀
    have har := trig_s1_h5_trig_Mge4_arith hw3 hw2_3 h3b2 hw2_lo h3b2'
      (M := h' - 1) (by omega) (by omega) hG'_b hbon1 hbon2
    have htau_hi : ∀ h ∈ Finset.Icc (s₀ + 1) c.D, HasTauBound c h := fun h hh =>
      trig_all_hasTauBound c hnoFB (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩)
    refine remRed_close_topTau_skip_allM_exp c hK_max hnt (M := h' - 1) (s := s₀)
      (α₀ := w'.u - 1) (β₀ := w'.v - 1) (by omega) (by omega) hs₀D (by omega) (by omega) (by omega)
      (fun h => if h = 3 then w - (2 * w + 1 + b) / 3 else 0)
      (fun h hh => by
        by_cases h3 : h = 3
        · subst h3; simp only [↓reduceIte]; exact hrem_surp
        · simp only [h3, ↓reduceIte, add_zero]
          exact hlow_rem h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; omega⟩))
      (fun h hh => hzo_mid h (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩))
      (fun _ => 0) (fun h hh => by simp only [add_zero]; exact htau_hi h hh) ?_
    have h3_mem : 3 ∈ Finset.Icc 1 (h' - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    simp only [Finset.sum_ite_eq', h3_mem, ↓reduceIte, Finset.sum_const_zero, add_zero]
    rw [show h' - 1 + 1 = h' by omega]
    have hEs₀_le' : layerW c.F s₀ - c.Δ ≤ (b - 1) / 2 := hEs₀_le
    clear hrem_surp hS3 hE₀_gt hE₀_ub hW0_sub hW'_sub hx'_w2 hy'_w2 h'Red h'Blue hK2gap htau_hi hzo_mid hlow_rem hKb hKb2 hNT₀ hnotZO₀ hnotEE₀ hbon1 hbon2 hbGt hG'_b hEs₀_le
    split_ifs <;> omega
  · exact stage1_close_mid_hrem_lt_h' c htop hnoFB hK_max w_trig hK_eq hu_t hv_t hq3_lt_xt hhrem4 (by omega) hh'lt hs₀D
      (hnotT_below h_rem (Finset.mem_Icc.mpr ⟨hhrem4, by omega⟩)) hhrem_lt hzo_mid hbGt hS3 w' hG'_b hSh'
      w₀ hK₀ hNT₀ hnotZO₀ hE₀_gt

end

end Erdos561
