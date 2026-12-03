module

public import Erdos561.Gap2.Arith.Gap2CaseIINoTrigPairArith
public import Erdos561.Gap2.CaseII.Gap2CaseIIMultiSmartBRB

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-! ### 1. Universal Layer Coverage & `h ≥ 5` Surplus Helpers -/

/-- Every layer `h ∈ Icc 2 D` in a `NoTrig` context satisfies `layerW F h ≤ Δ + tauAB H α β`
for some `α + β = h - 1`. -/
lemma noTrig_any_layer_covered (ctx : CaseIICtx)
    (hallNT : ∀ h ∈ ctx.T, ¬ IsZOCovered ctx h → ∃ w : TrappedWitness ctx h, IsNoTrigBounded w)
    {h : ℕ} (hh : h ∈ Finset.Icc 2 ctx.D) :
    ∃ α β, α + β = h - 1 ∧ layerW ctx.F h ≤ ctx.Δ + tauAB ctx.H α β := by
  by_cases hzo : IsZOCovered ctx h
  · obtain ⟨α, β, hs, _, hle⟩ := hzo; exact ⟨α, β, hs, hle⟩
  · by_cases hhT : h ∈ ctx.T
    · obtain ⟨w, hNT⟩ := hallNT h hhT hzo
      exact ⟨w.u - 1, w.v - 1, by have := w.huv; have := hNT.1; have := hNT.2.1; omega,
        noTrig_layerW_le_add_tauAB ctx hhT w hNT.1 hNT.2.1⟩
    · have w₀ := ctx.witness_of_mem_T (Finset.min'_mem ctx.T ctx.hT_ne)
      obtain ⟨u, v, hu2, hv2, huv, _, hobs⟩ := untrapped_bad_pack_obstruction ctx hh hhT hzo w₀.hK
      exact ⟨u - 1, v - 1, by omega, by rcases hobs with h1 | h1 <;> omega⟩

/-- Helper: `ctx.Bonus ≥ 2` whenever any `K ∈ ctx.Ks` has `1 ≤ bdryDef K`. -/
lemma bonus_ge2_of_bdry_pos (ctx : CaseIICtx) (htop : CaseIITopData ctx)
    {K : Finset (Fin ctx.N)} (hK : K ∈ ctx.Ks) (hb : 1 ≤ bdryDef ctx.G ctx.D K) :
    2 ≤ ctx.Bonus :=
  le_trans (htop.hb_pos_Ks2 (le_trans hb (List.le_sum_of_mem (List.mem_map_of_mem hK)))) ctx.hBonus_ge

/-- Helper: if `K₁ ∈ ctx.Ks`, then any `G` satisfying `b(w.K_star) = 0 ∨ b(w.K_star) ≤ 6 * G + 1`
and `∀ K₂ ∈ ctx.Ks, K₂ ≠ w.K_star → w(K₂) - q₂(K₂) ≤ G` ALSO satisfies `b(K₁) = 0 ∨ b(K₁) ≤ 6 * G + 1`! -/
lemma bdry_le_six_G_of_mem {ctx : CaseIICtx} {K_star K₁ : Finset (Fin ctx.N)} (hK₁ : K₁ ∈ ctx.Ks)
    {G : ℕ} (hGb : bdryDef ctx.G ctx.D K_star = 0 ∨ bdryDef ctx.G ctx.D K_star ≤ 6 * G + 1)
    (hgap : ∀ K₂ ∈ ctx.Ks, K₂ ≠ K_star →
      K₂.card / 2 - (2 * (K₂.card / 2) + 1 + bdryDef ctx.G ctx.D K₂) / 3 ≤ G) :
    bdryDef ctx.G ctx.D K₁ = 0 ∨ bdryDef ctx.G ctx.D K₁ ≤ 6 * G + 1 := by
  by_cases heq : K₁ = K_star
  · subst heq; exact hGb
  · right
    have hKb1 := ctx.hK_bounds hK₁
    have hwb := (w_sub_q2_of_b ctx.hD5 hKb1.1 hKb1.2.2.2 hKb1.1).2
    have hg := hgap K₁ hK₁ heq
    omega

/-- Every `IsNoTrigBounded` witness `w` at `h ≥ 5` gives `surp ≥ G + 1`, with `b(K₁) = 0 ∨ b(K₁) ≤ 6 * G + 1`! -/
lemma noTrig_ge5_surp_ge_G_add_1 {ctx : CaseIICtx} (htop : CaseIITopData ctx) {h : ℕ}
    (hh5 : 5 ≤ h) (w : TrappedWitness ctx h) (hNT : IsNoTrigBounded w)
    {K₁ : Finset (Fin ctx.N)} (hK₁ : K₁ ∈ ctx.Ks) :
    ∃ G : ℕ, (bdryDef ctx.G ctx.D K₁ = 0 ∨ bdryDef ctx.G ctx.D K₁ ≤ 6 * G + 1) ∧
      layerW ctx.F h + (G + 1) ≤ ctx.Δ + tauAB ctx.H (w.u - 1) (w.v - 1) := by
  have hKb := ctx.hK_bounds w.hK
  have ⟨hWh_sub, hWh_pos⟩ := w.hWh_sub_Δ
  have hsum_xy : w.w_star + 2 ≤ w.x_u + w.y_v := by omega
  have hu2 := hNT.1; have hv2 := hNT.2.1; have huv := w.huv
  have hb_lt : 3 * w.b_star < 2 * w.w_star := by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega
  obtain ⟨G_R, G_B, bR, bB, hbRB, hG, hgap, hRed, hBlue⟩ := witness_multi_smart_bRB_full htop w hu2 hv2
  refine ⟨G_R + G_B, bdry_le_six_G_of_mem hK₁ hG hgap, ?_⟩
  by_cases h33 : 3 ≤ w.u ∧ 3 ≤ w.v
  · have hx4 : w.x_u ≤ (2 * w.w_star + 1 + w.b_star) / 4 :=
      le_trans hNT.2.2.1 (Nat.div_le_div_left (by omega) (by omega))
    have hy4 : w.y_v ≤ (2 * w.w_star + 1 + w.b_star) / 4 :=
      le_trans hNT.2.2.2 (Nat.div_le_div_left (by omega) (by omega))
    have hEhi : 2 * (w.w_star + 1 + (w.x_u + w.y_v - 1 - w.w_star)) ≤ 2 * w.w_star + 1 + w.b_star := by
      have h1 := Nat.mul_div_le (2 * w.w_star + 1 + w.b_star) 4; omega
    rcases smart_pair33_or_fail (w := w.w_star) (b := w.b_star) (x := w.x_u) (y := w.y_v)
      (G_R := G_R) (G_B := G_B) (tgt := (w.x_u + w.y_v - 1 - w.w_star) + (G_R + G_B))
      (by omega) (by omega) (by omega) hsum_xy with ⟨t, ht1, ht2, ht3, ht4⟩ | ⟨t, ht1, ht2, ht3, ht4⟩ | hfail
    · have hdiv_le : (2 * w.w_star + 1 - t + (bR - t)) / (w.u + 1) ≤ (2 * w.w_star + 1 - t + (w.b_star - t)) / 4 :=
        le_trans (Nat.div_le_div_right (by omega)) (Nat.div_le_div_left (by omega) (by omega))
      have hs := hRed t ht1 ht2 (lt_of_le_of_lt hdiv_le ht3)
      have : G_R + G_B + 1 ≤ w.w_star + G_R + G_B - (2 * w.w_star + 1 - t + (bR - t)) / (w.u + 1) - t := by omega
      exact le_trans (Nat.add_le_add_left this _) hs
    · have hdiv_le : (2 * w.w_star + 1 - t + (bB - t)) / (w.v + 1) ≤ (2 * w.w_star + 1 - t + (w.b_star - t)) / 4 :=
        le_trans (Nat.div_le_div_right (by omega)) (Nat.div_le_div_left (by omega) (by omega))
      have hs := hBlue t ht1 ht2 (lt_of_le_of_lt hdiv_le ht3)
      have : G_R + G_B + 1 ≤ w.w_star + G_R + G_B - (2 * w.w_star + 1 - t + (bB - t)) / (w.v + 1) - t := by omega
      exact le_trans (Nat.add_le_add_left this _) hs
    · exact absurd hfail (noTrig_ge5_ge3_surp_ge_E_add_G_false hb_lt hEhi)
  · by_cases hu2eq : w.u = 2
    · have hx3 : 3 * w.x_u ≤ 2 * w.w_star + 1 + w.b_star := by
        have h1 : w.x_u ≤ (2 * w.w_star + 1 + w.b_star) / 3 := by simpa [hu2eq] using hNT.2.2.1
        exact le_trans (Nat.mul_le_mul_left 3 h1) (Nat.mul_div_le _ 3)
      have hy5 : 5 * w.y_v ≤ 2 * w.w_star + 1 + w.b_star := by
        have h1 : w.y_v ≤ (2 * w.w_star + 1 + w.b_star) / 5 :=
          le_trans hNT.2.2.2 (Nat.div_le_div_left (by omega) (by omega))
        exact le_trans (Nat.mul_le_mul_left 5 h1) (Nat.mul_div_le _ 5)
      have hEhi : 15 * (w.w_star + 1 + (w.x_u + w.y_v - 1 - w.w_star)) ≤ 8 * (2 * w.w_star + 1 + w.b_star) := by omega
      rcases smart_pair24_or_fail (w := w.w_star) (b := w.b_star) (bR := bR) (bB := bB)
        (x := w.x_u) (y := w.y_v) (G_R := G_R) (G_B := G_B) (tgt := G_R + G_B + 1)
        (by omega) (by omega) (by omega) (by omega) hx3 hy5 hsum_xy with
        ⟨t, ht1, ht2, ht3, ht4⟩ | ⟨t, ht1, ht2, ht3, ht4⟩ | hfail
      · have hs := hRed t ht1 ht2 (by rw [hu2eq]; exact ht3)
        have hd : (2 * w.w_star + 1 - t + (bR - t)) / (w.u + 1) = (2 * w.w_star + 1 - t + (bR - t)) / 3 := by rw [hu2eq]
        rw [hd] at hs; exact le_trans (Nat.add_le_add_left ht4 _) hs
      · have hdiv_le : (2 * w.w_star + 1 - t + (bB - t)) / (w.v + 1) ≤ (2 * w.w_star + 1 - t + (bB - t)) / 5 :=
          Nat.div_le_div_left (by omega) (by omega)
        have hs := hBlue t ht1 ht2 (lt_of_le_of_lt hdiv_le ht3)
        exact le_trans (Nat.add_le_add_left (by omega) _) hs
      · exact absurd hfail (noTrig_ge5_u2_surp_ge_G_add_1_false hb_lt hbRB (by omega) hEhi)
    · have hv2eq : w.v = 2 := by omega
      have hu4 : 4 ≤ w.u := by omega
      have hy3 : 3 * w.y_v ≤ 2 * w.w_star + 1 + w.b_star := by
        have h1 : w.y_v ≤ (2 * w.w_star + 1 + w.b_star) / 3 := by simpa [hv2eq] using hNT.2.2.2
        exact le_trans (Nat.mul_le_mul_left 3 h1) (Nat.mul_div_le _ 3)
      have hx5 : 5 * w.x_u ≤ 2 * w.w_star + 1 + w.b_star := by
        have h1 : w.x_u ≤ (2 * w.w_star + 1 + w.b_star) / 5 :=
          le_trans hNT.2.2.1 (Nat.div_le_div_left (by omega) (by omega))
        exact le_trans (Nat.mul_le_mul_left 5 h1) (Nat.mul_div_le _ 5)
      have hEhi : 15 * (w.w_star + 1 + (w.y_v + w.x_u - 1 - w.w_star)) ≤ 8 * (2 * w.w_star + 1 + w.b_star) := by omega
      rcases smart_pair24_or_fail (w := w.w_star) (b := w.b_star) (bR := bB) (bB := bR)
        (x := w.y_v) (y := w.x_u) (G_R := G_B) (G_B := G_R) (tgt := G_B + G_R + 1)
        (by omega) (by omega) (by omega) (by omega) hy3 hx5 (by omega) with
        ⟨t, ht1, ht2, ht3, ht4⟩ | ⟨t, ht1, ht2, ht3, ht4⟩ | hfail
      · have hs := hBlue t ht1 ht2 (by rw [hv2eq]; exact ht3)
        have hd : (2 * w.w_star + 1 - t + (bB - t)) / (w.v + 1) = (2 * w.w_star + 1 - t + (bB - t)) / 3 := by rw [hv2eq]
        rw [hd] at hs; exact le_trans (Nat.add_le_add_left (by omega) _) hs
      · have hdiv_le : (2 * w.w_star + 1 - t + (bR - t)) / (w.u + 1) ≤ (2 * w.w_star + 1 - t + (bR - t)) / 5 :=
          Nat.div_le_div_left (by omega) (by omega)
        have hs := hRed t ht1 ht2 (lt_of_le_of_lt hdiv_le ht3)
        exact le_trans (Nat.add_le_add_left (by omega) _) hs
      · exact absurd hfail (noTrig_ge5_u2_surp_ge_G_add_1_false hb_lt (by omega) (by omega) hEhi)

/-- For any `s ≥ 6` with `IsNoTrigBounded w_s` and `w_s.K_star = K_max`, `layerW c.F s - c.Δ ≤ (b - 1) / 2`
(and in particular `b = 0` gives `layerW c.F s ≤ c.Δ`). -/
lemma stage1_noTrig_ge6_E_le_halfb {c : CaseIICtx} {K_max : Finset (Fin c.N)}
    {s : ℕ} (hs6 : 6 ≤ s) (ws : TrappedWitness c s) (hK : ws.K_star = K_max) (hNT : IsNoTrigBounded ws) :
    layerW c.F s - c.Δ ≤ (bdryDef c.G c.D K_max - 1) / 2 ∧
      (bdryDef c.G c.D K_max = 0 → layerW c.F s ≤ c.Δ) := by
  set w := K_max.card / 2
  set b := bdryDef c.G c.D K_max
  have hw_eq : ws.w_star = w := by simp [TrappedWitness.w_star, hK, w]
  have hb_eq : ws.b_star = b := by simp [TrappedWitness.b_star, hK, b]
  have ⟨hW_sub, _⟩ := ws.hWh_sub_Δ
  have hu := hNT.1; have hv := hNT.2.1; have huv := ws.huv
  have hx : ws.x_u ≤ (2 * w + 1 + b) / (ws.u + 1) := by simpa only [hw_eq, hb_eq] using hNT.2.2.1
  have hy : ws.y_v ≤ (2 * w + 1 + b) / (ws.v + 1) := by simpa only [hw_eq, hb_eq] using hNT.2.2.2
  have h3q : 3 * ((2 * w + 1 + b) / 3) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 3
  have h4q : 4 * ((2 * w + 1 + b) / 4) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 4
  have h5q : 5 * ((2 * w + 1 + b) / 5) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 5
  have h6q : 6 * ((2 * w + 1 + b) / 6) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 6
  have hsum : ws.x_u + ws.y_v ≤
      max ((2 * w + 1 + b) / 3 + (2 * w + 1 + b) / 6) ((2 * w + 1 + b) / 4 + (2 * w + 1 + b) / 5) := by
    by_cases h1 : ws.u = 2
    · have := le_trans hy (Nat.div_le_div_left (by omega : 6 ≤ ws.v + 1) (by omega))
      rw [h1] at hx; exact le_trans (by omega) (le_max_left ..)
    · by_cases h2 : ws.v = 2
      · have := le_trans hx (Nat.div_le_div_left (by omega : 6 ≤ ws.u + 1) (by omega))
        rw [h2] at hy; exact le_trans (by omega) (le_max_left ..)
      · rcases (show 4 ≤ ws.u ∨ 4 ≤ ws.v by omega) with h4 | h4
        · have := le_trans hx (Nat.div_le_div_left (by omega : 5 ≤ ws.u + 1) (by omega))
          have := le_trans hy (Nat.div_le_div_left (by omega : 4 ≤ ws.v + 1) (by omega))
          exact le_trans (by omega) (le_max_right ..)
        · have := le_trans hx (Nat.div_le_div_left (by omega : 4 ≤ ws.u + 1) (by omega))
          have := le_trans hy (Nat.div_le_div_left (by omega : 5 ≤ ws.v + 1) (by omega))
          exact le_trans (by omega) (le_max_right ..)
  rcases max_choice ((2 * w + 1 + b) / 3 + (2 * w + 1 + b) / 6)
    ((2 * w + 1 + b) / 4 + (2 * w + 1 + b) / 5) with hm | hm <;> rw [hm] at hsum
  · exact ⟨by omega, fun hb0 => by omega⟩
  · exact ⟨by omega, fun hb0 => by omega⟩

/-- A component whose defect exceeds twice the bonus restricts the extraction and ambient degrees. -/
lemma caseII_degrees_of_large_defect {c : CaseIICtx} (top : CaseIITopData c) {s : ℕ}
    (z : TrappedWitness c s) (needed : 2 * c.Bonus + 3 ≤ z.b_star) : c.α = 3 ∧ 23 ≤ c.D := by
  have degree : c.α = 3 := by
    by_contra neq
    have ha : 1+3 ≤ c.α := by have := c.hα3; omega
    have total := c.defect_mul_le_twice_bonus ha
    rw [one_mul] at total
    have mem : z.b_star ≤ (c.Ks.map (bdryDef c.G c.D)).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem z.hK)
    omega
  have bon := bonus_ge2_of_bdry_pos c top z.hK (by change 1 ≤ z.b_star; omega)
  have b := c.hK_bounds z.hK
  change 3*z.b_star<c.D ∧ (c.D-z.b_star)%2=0 ∧ _ at b
  exact ⟨degree, by omega⟩

/-- High bounded witnesses which exceed the bonus require the smallest
extraction degree, a large ambient degree, and a large component defect. -/
lemma noTrig_unpaid_ge6 {c : CaseIICtx} (top : CaseIITopData c) {s : ℕ} (hs : 6 ≤ s)
    (z : TrappedWitness c s) (nz : IsNoTrigBounded z)
    (unpaid : c.Δ + c.Bonus < layerW c.F s) :
    c.α = 3 ∧ 23 ≤ c.D ∧ 2*c.Bonus+3 ≤ z.b_star := by
  have half := (stage1_noTrig_ge6_E_le_halfb hs z rfl nz).1
  change layerW c.F s-c.Δ ≤ (z.b_star-1)/2 at half
  have needed : 2*c.Bonus+3 ≤ z.b_star := by omega
  exact ⟨(caseII_degrees_of_large_defect top z needed).1,
    (caseII_degrees_of_large_defect top z needed).2, needed⟩

/-! ### 2. Universal `s₁ = 5 (M = 4)` Multi-Bad Closure -/

/-- The height-five payment for either red or blue residual families. -/
lemma bounded_skip_payment_five {ctx : CaseIICtx} (htop : CaseIITopData ctx)
    (w₁ : TrappedWitness ctx 5) (hNT₁ : IsNoTrigBounded w₁)
    (hnotEE : ¬ (Even (w₁.u - 1) ∧ Even (w₁.v - 1))) :
    (w₁.u = 2 ∨ w₁.v = 2) ∧ 2 * layerW ctx.F 5 + 3 ≤
      2 * ctx.Δ + tauAB ctx.H (w₁.u - 1) (w₁.v - 1) + ctx.Bonus := by
  have hKb := ctx.hK_bounds w₁.hK
  have ⟨hW5_sub, hW5_pos⟩ := w₁.hWh_sub_Δ
  have hsum_xy : w₁.w_star + 2 ≤ w₁.x_u + w₁.y_v := by omega
  have hu2 := hNT₁.1; have hv2 := hNT₁.2.1; have huv := w₁.huv
  have huv_cases : (w₁.u = 2 ∧ w₁.v = 4) ∨ (w₁.u = 4 ∧ w₁.v = 2) := by
    by_cases h3 : w₁.u = 3
    · exfalso
      have hv3 : w₁.v = 3 := by omega
      exact hnotEE ⟨by rw [h3]; decide, by rw [hv3]; decide⟩
    · omega
  have hbon1 := ctx.hBonus_pos
  have hbon2 : 1 ≤ w₁.b_star → 2 ≤ ctx.Bonus := fun hb => bonus_ge2_of_bdry_pos ctx htop w₁.hK hb
  have hcap_eq : noTrigBCap w₁.b_star w₁.u w₁.v = w₁.b_star := by
    unfold noTrigBCap; rw [if_neg (by omega)]
  have hw3 : 3 ≤ w₁.w_star := hKb.2.2.1
  obtain ⟨G_R, G_B, hG, _, hRed, hBlue, _, _⟩ := witness_multi_smart_full htop w₁ hu2 hv2
  have hsurp5 : layerW ctx.F 5 + (layerW ctx.F 5 - ctx.Δ) + 3 ≤
      ctx.Δ + tauAB ctx.H (w₁.u - 1) (w₁.v - 1) + ctx.Bonus := by
    by_cases hb0 : w₁.b_star = 0
    · rcases huv_cases with ⟨hu2e, hv4e⟩ | ⟨hu4e, hv2e⟩
      · have hx : w₁.x_u ≤ (2 * w₁.w_star + 1) / 3 := by simpa [hu2e, hb0] using hNT₁.2.2.1
        have hy : w₁.y_v ≤ (2 * w₁.w_star + 1) / 5 := by simpa [hv4e, hb0] using hNT₁.2.2.2
        rcases noTrig_s1_5_b0_surp hw3 hx hy hsum_xy with ⟨t, ht1, ht2, ht3, ht4⟩ | ⟨t, ht1, ht2, ht3, ht4⟩
        · have hd : (2 * w₁.w_star + 1 - t + (noTrigBCap w₁.b_star w₁.u w₁.v - t)) / (w₁.u + 1) =
              (2 * w₁.w_star + 1 - t) / 3 := by rw [hcap_eq, hb0, hu2e]; simp
          have hs := hRed t ht1 (by omega) (by rw [hd]; omega)
          rw [hd] at hs; omega
        · have hd : (2 * w₁.w_star + 1 - t + (noTrigBCap w₁.b_star w₁.u w₁.v - t)) / (w₁.v + 1) =
              (2 * w₁.w_star + 1 - t) / 5 := by rw [hcap_eq, hb0, hv4e]; simp
          have hs := hBlue t ht1 (by omega) (by rw [hd]; omega)
          rw [hd] at hs; omega
      · have hy : w₁.y_v ≤ (2 * w₁.w_star + 1) / 3 := by simpa [hv2e, hb0] using hNT₁.2.2.2
        have hx : w₁.x_u ≤ (2 * w₁.w_star + 1) / 5 := by simpa [hu4e, hb0] using hNT₁.2.2.1
        rcases noTrig_s1_5_b0_surp hw3 hy hx (by omega) with ⟨t, ht1, ht2, ht3, ht4⟩ | ⟨t, ht1, ht2, ht3, ht4⟩
        · have hd : (2 * w₁.w_star + 1 - t + (noTrigBCap w₁.b_star w₁.u w₁.v - t)) / (w₁.v + 1) =
              (2 * w₁.w_star + 1 - t) / 3 := by rw [hcap_eq, hb0, hv2e]; simp
          have hs := hBlue t ht1 (by omega) (by rw [hd]; omega)
          rw [hd] at hs; omega
        · have hd : (2 * w₁.w_star + 1 - t + (noTrigBCap w₁.b_star w₁.u w₁.v - t)) / (w₁.u + 1) =
              (2 * w₁.w_star + 1 - t) / 5 := by rw [hcap_eq, hb0, hu4e]; simp
          have hs := hRed t ht1 (by omega) (by rw [hd]; omega)
          rw [hd] at hs; omega
    · have hb1 : 1 ≤ w₁.b_star := by omega
      have hbon := hbon2 hb1
      have hG1 : w₁.b_star ≤ 6 * (G_R + G_B) + 1 := by rcases hG with h0 | h1; exact absurd h0 hb0; exact h1
      have hb_lt : 3 * w₁.b_star < 2 * w₁.w_star := by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega
      rcases huv_cases with ⟨hu2e, hv4e⟩ | ⟨hu4e, hv2e⟩
      · have hx : w₁.x_u ≤ (2 * w₁.w_star + 1 + w₁.b_star) / 3 := by simpa [hu2e] using hNT₁.2.2.1
        have hy : w₁.y_v ≤ (2 * w₁.w_star + 1 + w₁.b_star) / 5 := by simpa [hv4e] using hNT₁.2.2.2
        rcases noTrig_s1_5_multi_surp hw3 hb_lt hb1 hx hy hsum_xy hG1 with
          ⟨t, ht1, ht2, ht3, ht4⟩ | ⟨t, ht1, ht2, ht3, ht4⟩
        · have hd : (2 * w₁.w_star + 1 - t + (noTrigBCap w₁.b_star w₁.u w₁.v - t)) / (w₁.u + 1) =
              (2 * w₁.w_star + 1 - t + (w₁.b_star - t)) / 3 := by rw [hcap_eq, hu2e]
          have hs := hRed t ht1 ht2 (by rw [hd]; exact ht3)
          rw [hd] at hs; omega
        · have hd : (2 * w₁.w_star + 1 - t + (noTrigBCap w₁.b_star w₁.u w₁.v - t)) / (w₁.v + 1) =
              (2 * w₁.w_star + 1 - t + (w₁.b_star - t)) / 5 := by rw [hcap_eq, hv4e]
          have hs := hBlue t ht1 ht2 (by rw [hd]; exact ht3)
          rw [hd] at hs; omega
      · have hy : w₁.y_v ≤ (2 * w₁.w_star + 1 + w₁.b_star) / 3 := by simpa [hv2e] using hNT₁.2.2.2
        have hx : w₁.x_u ≤ (2 * w₁.w_star + 1 + w₁.b_star) / 5 := by simpa [hu4e] using hNT₁.2.2.1
        rcases noTrig_s1_5_multi_surp (G_R := G_B) (G_B := G_R) hw3 hb_lt hb1 hy hx (by omega)
            (by rwa [add_comm G_B G_R]) with ⟨t, ht1, ht2, ht3, ht4⟩ | ⟨t, ht1, ht2, ht3, ht4⟩
        · have hd : (2 * w₁.w_star + 1 - t + (noTrigBCap w₁.b_star w₁.u w₁.v - t)) / (w₁.v + 1) =
              (2 * w₁.w_star + 1 - t + (w₁.b_star - t)) / 3 := by rw [hcap_eq, hv2e]
          have hs := hBlue t ht1 ht2 (by rw [hd]; exact ht3)
          rw [hd] at hs; omega
        · have hd : (2 * w₁.w_star + 1 - t + (noTrigBCap w₁.b_star w₁.u w₁.v - t)) / (w₁.u + 1) =
              (2 * w₁.w_star + 1 - t + (w₁.b_star - t)) / 5 := by rw [hcap_eq, hu4e]
          have hs := hRed t ht1 ht2 (by rw [hd]; exact ht3)
          rw [hd] at hs; omega
  constructor
  · rcases huv_cases with ⟨h, _⟩ | ⟨_, h⟩ <;> omega
  · omega

/-- `noTrig_close_s1_5` taking `¬ (Even (w₁.u - 1) ∧ Even (w₁.v - 1))` directly instead of
`¬ IsZOCovered ctx 5`. -/
lemma noTrig_close_s1_5_noEE (ctx : CaseIICtx) (htop : CaseIITopData ctx)
    (hallNT : ∀ h ∈ ctx.T, ¬ IsZOCovered ctx h → ∃ w : TrappedWitness ctx h, IsNoTrigBounded w)
    (hlow : ∀ h ∈ Finset.Icc 1 4, layerW ctx.F h ≤ ctx.Δ + layerW ctx.F' h)
    (w₁ : TrappedWitness ctx 5) (hNT₁ : IsNoTrigBounded w₁)
    (hnotEE : ¬ (Even (w₁.u - 1) ∧ Even (w₁.v - 1)))
    {s₂ : ℕ} (hs₂_lo : 6 ≤ s₂) (hs₂_D : s₂ ≤ ctx.D)
    (hzo_mid : ∀ h ∈ Finset.Icc 6 (s₂ - 1), IsZOCovered ctx h) : ctx.Goal := by
  have hW_anti : layerW ctx.F s₂ ≤ layerW ctx.F 5 :=
    layerW_shiftFam_antitone ctx.hn ctx.hm ctx.hS (by omega) (by omega)
  have hu := hNT₁.1
  have hv := hNT₁.2.1
  have huv := w₁.huv
  obtain ⟨hone, hpay⟩ := bounded_skip_payment_five htop w₁ hNT₁ hnotEE
  refine trig_close_topTau_skip_alpha1 ctx (M := 4) (s := s₂) (α₀ := w₁.u - 1) (β₀ := w₁.v - 1)
    (by omega) hs₂_lo hs₂_D (by omega) (by rcases hone with h | h <;> omega)
    hlow hzo_mid (fun _ => 0)
    (fun h hh => by
      obtain ⟨α, β, hs, hle⟩ := noTrig_any_layer_covered ctx hallNT
        (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩)
      exact ⟨α, β, hs, by simpa using hle⟩) ?_
  simp only [Finset.sum_const_zero, add_zero]
  change layerW ctx.F 5 + layerW ctx.F s₂ + (if 4 = 3 then 1 else 4 / 2 + 1) ≤ _
  norm_num; omega

/-- Universal `s₁ = 5 (M = 4)` multi-bad closure (independent of `s₂`!). -/
theorem noTrig_close_s1_5 (ctx : CaseIICtx) (htop : CaseIITopData ctx)
    (hallNT : ∀ h ∈ ctx.T, ¬ IsZOCovered ctx h → ∃ w : TrappedWitness ctx h, IsNoTrigBounded w)
    (hlow : ∀ h ∈ Finset.Icc 1 4, layerW ctx.F h ≤ ctx.Δ + layerW ctx.F' h)
    (w₁ : TrappedWitness ctx 5) (hNT₁ : IsNoTrigBounded w₁) (hnotZO5 : ¬ IsZOCovered ctx 5)
    {s₂ : ℕ} (hs₂_lo : 6 ≤ s₂) (hs₂_D : s₂ ≤ ctx.D)
    (hzo_mid : ∀ h ∈ Finset.Icc 6 (s₂ - 1), IsZOCovered ctx h) : ctx.Goal := by
  refine noTrig_close_s1_5_noEE ctx htop hallNT hlow w₁ hNT₁ ?_ hs₂_lo hs₂_D hzo_mid
  intro hEE
  exact hnotZO5 ⟨_, _, by have := w₁.huv; have := hNT₁.1; have := hNT₁.2.1; omega,
    Or.inr (Or.inr hEE), noTrig_layerW_le_add_tauAB ctx w₁.hhT w₁ hNT₁.1 hNT₁.2.1⟩

/-! ### 3. Complete `s₁ = 4 (M = 3)` & `s₁ = 3 (M = 2)` Multi-Bad Helpers -/

/-- Single-surplus-at-`s₂` wrapper around `trig_close_skip_M1_surp` using `noTrig_any_layer_covered`
on all other layers in `Icc (M + 2) ctx.D`. -/
lemma trig_close_skip_M1_single_surp (ctx : CaseIICtx)
    (hallNT : ∀ h ∈ ctx.T, ¬ IsZOCovered ctx h → ∃ w : TrappedWitness ctx h, IsNoTrigBounded w)
    {M s₂ α₂ β₂ S : ℕ} (hM1 : 1 ≤ M) (hs₂_lo : M + 2 ≤ s₂) (hs₂_D : s₂ ≤ ctx.D)
    (hlow : ∀ h ∈ Finset.Icc 1 M, layerW ctx.F h ≤ ctx.Δ + layerW ctx.F' h)
    (hsum2 : α₂ + β₂ = s₂ - 1)
    (hsurp2 : layerW ctx.F s₂ + S ≤ ctx.Δ + tauAB ctx.H α₂ β₂)
    (hpay : layerW ctx.F (M + 1) ≤ ctx.Δ + S + ctx.Bonus) : ctx.Goal := by
  refine trig_close_skip_M1_surp ctx hM1 (by omega) hlow
    (fun h => if h = s₂ then S else 0)
    (fun h hh => by
      by_cases heq : h = s₂
      · subst heq; exact ⟨α₂, β₂, hsum2, by simp [hsurp2]⟩
      · obtain ⟨α, β, hs, hle⟩ := noTrig_any_layer_covered ctx hallNT
          (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩)
        exact ⟨α, β, hs, by simp [if_neg heq, hle]⟩) ?_
  have hs₂_mem : s₂ ∈ Finset.Icc (M + 2) ctx.D := Finset.mem_Icc.mpr ⟨hs₂_lo, hs₂_D⟩
  rw [Finset.sum_ite_eq' (Finset.Icc (M + 2) ctx.D) s₂ (fun _ => S), if_pos hs₂_mem]
  exact hpay

/-- Builds the `K₁ = K₂` vs `K₁ ≠ K₂` linear gap disjunction required by `Gap2CaseIINoTrigPairArith`. -/
lemma witness_pair_hK {ctx : CaseIICtx} {h₁ h₂ : ℕ}
    (w₁ : TrappedWitness ctx h₁) (w₂ : TrappedWitness ctx h₂) {G₁ G₂ : ℕ}
    (hG₁ : w₁.b_star = 0 ∨ w₁.b_star ≤ 6 * G₁ + 1)
    (hgap₁ : ∀ K₂ ∈ ctx.Ks, K₂ ≠ w₁.K_star →
      K₂.card / 2 - (2 * (K₂.card / 2) + 1 + bdryDef ctx.G ctx.D K₂) / 3 ≤ G₁)
    (hG₂ : w₂.b_star = 0 ∨ w₂.b_star ≤ 6 * G₂ + 1)
    (hgap₂ : ∀ K₂ ∈ ctx.Ks, K₂ ≠ w₂.K_star →
      K₂.card / 2 - (2 * (K₂.card / 2) + 1 + bdryDef ctx.G ctx.D K₂) / 3 ≤ G₂) :
    (w₁.w_star = w₂.w_star ∧ w₁.b_star = w₂.b_star ∧
      (w₁.b_star = 0 ∨ (w₁.b_star ≤ 6 * G₁ + 1 ∧ w₁.b_star ≤ 6 * G₂ + 1))) ∨
    (3 * G₁ + w₂.b_star + 1 ≥ w₂.w_star ∧ 3 * G₂ + w₁.b_star + 1 ≥ w₁.w_star ∧
      w₁.b_star ≤ 6 * G₁ + 1 ∧ w₂.b_star ≤ 6 * G₂ + 1) := by
  by_cases heq : w₁.K_star = w₂.K_star
  · left
    have hw : w₁.w_star = w₂.w_star := by dsimp only [TrappedWitness.w_star]; rw [heq]
    have hb : w₁.b_star = w₂.b_star := by dsimp only [TrappedWitness.b_star]; rw [heq]
    refine ⟨hw, hb, ?_⟩
    rcases hG₁ with h0 | h1
    · exact Or.inl h0
    · rcases hG₂ with h0 | h2
      · exact Or.inl (by omega)
      · exact Or.inr ⟨h1, by omega⟩
  · right
    have hg12 := hgap₁ w₂.K_star w₂.hK (Ne.symm heq)
    have hg21 := hgap₂ w₁.K_star w₁.hK heq
    have hKb1 := ctx.hK_bounds w₁.hK; have hKb2 := ctx.hK_bounds w₂.hK
    have h3_1 := Nat.mul_div_le (2 * w₁.w_star + 1 + w₁.b_star) 3
    have h3_2 := Nat.mul_div_le (2 * w₂.w_star + 1 + w₂.b_star) 3
    dsimp only [TrappedWitness.w_star, TrappedWitness.b_star] at *
    refine ⟨by omega, by omega, ?_, ?_⟩
    · rcases hG₁ with h | h <;> omega
    · rcases hG₂ with h | h <;> omega

/-- Symmetry-normalized `smart_pair23_or_fail` wrapper on `w₁ : TrappedWitness ctx 4` using `bR + bB ≤ b`. -/
lemma w4_smart_bRB_or_fail {ctx : CaseIICtx} (htop : CaseIITopData ctx)
    (w₁ : TrappedWitness ctx 4) (hNT₁ : IsNoTrigBounded w₁) (tgt : ℕ) :
    ∃ G₁ bR bB : ℕ, bR + bB ≤ w₁.b_star ∧
      (w₁.b_star = 0 ∨ w₁.b_star ≤ 6 * G₁ + 1) ∧
      (∀ K₂ ∈ ctx.Ks, K₂ ≠ w₁.K_star →
        K₂.card / 2 - (2 * (K₂.card / 2) + 1 + bdryDef ctx.G ctx.D K₂) / 3 ≤ G₁) ∧
      12 * (w₁.w_star + 1 + (layerW ctx.F 4 - ctx.Δ)) ≤ 7 * (2 * w₁.w_star + 1 + w₁.b_star) ∧
      (layerW ctx.F 4 + tgt ≤ ctx.Δ + tauAB ctx.H (w₁.u - 1) (w₁.v - 1) ∨
        PairFail23 w₁.w_star w₁.b_star bR bB (layerW ctx.F 4 - ctx.Δ) G₁ tgt) := by
  have hKb := ctx.hK_bounds w₁.hK
  have ⟨hW_sub, hW_pos⟩ := w₁.hWh_sub_Δ
  have hu2 := hNT₁.1; have hv2 := hNT₁.2.1; have huv := w₁.huv
  have hsum_xy : w₁.w_star + 2 ≤ w₁.x_u + w₁.y_v := by omega
  have hb_lt : 3 * w₁.b_star < 2 * w₁.w_star := by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega
  obtain ⟨G_R, G_B, bR, bB, hbRB, hG, hgap, hRed, hBlue⟩ := witness_multi_smart_bRB_full htop w₁ hu2 hv2
  by_cases hu2eq : w₁.u = 2
  · have hv3eq : w₁.v = 3 := by omega
    have hx3 : 3 * w₁.x_u ≤ 2 * w₁.w_star + 1 + w₁.b_star := by
      have h1 : w₁.x_u ≤ (2 * w₁.w_star + 1 + w₁.b_star) / 3 := by simpa [hu2eq] using hNT₁.2.2.1
      exact le_trans (Nat.mul_le_mul_left 3 h1) (Nat.mul_div_le _ 3)
    have hy4 : 4 * w₁.y_v ≤ 2 * w₁.w_star + 1 + w₁.b_star := by
      have h1 : w₁.y_v ≤ (2 * w₁.w_star + 1 + w₁.b_star) / 4 := by simpa [hv3eq] using hNT₁.2.2.2
      exact le_trans (Nat.mul_le_mul_left 4 h1) (Nat.mul_div_le _ 4)
    refine ⟨G_R + G_B, bR, bB, hbRB, hG, hgap, by omega, ?_⟩
    rcases smart_pair23_or_fail (w := w₁.w_star) (b := w₁.b_star) (bR := bR) (bB := bB)
      (x := w₁.x_u) (y := w₁.y_v) (G_R := G_R) (G_B := G_B) (tgt := tgt)
      (by omega) (by omega) (by omega) (by omega) hx3 hy4 hsum_xy with
      ⟨t, ht1, ht2, ht3, ht4⟩ | ⟨t, ht1, ht2, ht3, ht4⟩ | hf
    · left
      have hd : (2 * w₁.w_star + 1 - t + (bR - t)) / (w₁.u + 1) = (2 * w₁.w_star + 1 - t + (bR - t)) / 3 := by rw [hu2eq]
      have hs := hRed t ht1 ht2 (by rw [hd]; exact ht3)
      rw [hd] at hs; exact le_trans (Nat.add_le_add_left ht4 _) hs
    · left
      have hd : (2 * w₁.w_star + 1 - t + (bB - t)) / (w₁.v + 1) = (2 * w₁.w_star + 1 - t + (bB - t)) / 4 := by rw [hv3eq]
      have hs := hBlue t ht1 ht2 (by rw [hd]; exact ht3)
      rw [hd] at hs; exact le_trans (Nat.add_le_add_left ht4 _) hs
    · right; rwa [hW_sub]
  · have hu3eq : w₁.u = 3 := by omega
    have hv2eq : w₁.v = 2 := by omega
    have hy3 : 3 * w₁.y_v ≤ 2 * w₁.w_star + 1 + w₁.b_star := by
      have h1 : w₁.y_v ≤ (2 * w₁.w_star + 1 + w₁.b_star) / 3 := by simpa [hv2eq] using hNT₁.2.2.2
      exact le_trans (Nat.mul_le_mul_left 3 h1) (Nat.mul_div_le _ 3)
    have hx4 : 4 * w₁.x_u ≤ 2 * w₁.w_star + 1 + w₁.b_star := by
      have h1 : w₁.x_u ≤ (2 * w₁.w_star + 1 + w₁.b_star) / 4 := by simpa [hu3eq] using hNT₁.2.2.1
      exact le_trans (Nat.mul_le_mul_left 4 h1) (Nat.mul_div_le _ 4)
    refine ⟨G_R + G_B, bB, bR, by omega, hG, hgap, by omega, ?_⟩
    rcases smart_pair23_or_fail (w := w₁.w_star) (b := w₁.b_star) (bR := bB) (bB := bR)
      (x := w₁.y_v) (y := w₁.x_u) (G_R := G_B) (G_B := G_R) (tgt := tgt)
      (by omega) (by omega) (by omega) (by omega) hy3 hx4 (by omega) with
      ⟨t, ht1, ht2, ht3, ht4⟩ | ⟨t, ht1, ht2, ht3, ht4⟩ | hf
    · left
      have hd : (2 * w₁.w_star + 1 - t + (bB - t)) / (w₁.v + 1) = (2 * w₁.w_star + 1 - t + (bB - t)) / 3 := by rw [hv2eq]
      have hs := hBlue t ht1 ht2 (by rw [hd]; exact ht3)
      rw [hd] at hs; exact le_trans (Nat.add_le_add_left (by omega) _) hs
    · left
      have hd : (2 * w₁.w_star + 1 - t + (bR - t)) / (w₁.u + 1) = (2 * w₁.w_star + 1 - t + (bR - t)) / 4 := by rw [hu3eq]
      have hs := hRed t ht1 ht2 (by rw [hd]; exact ht3)
      rw [hd] at hs; exact le_trans (Nat.add_le_add_left (by omega) _) hs
    · right
      have hE : w₁.y_v + w₁.x_u - 1 - w₁.w_star = layerW ctx.F 4 - ctx.Δ := by omega
      have hGcomm : G_B + G_R = G_R + G_B := add_comm _ _
      rwa [hE, hGcomm] at hf

/-- Symmetry-normalized `smart_pair23_or_fail` wrapper on `w₁ : TrappedWitness ctx 4` with `bR = bB = b`. -/
private lemma w4_smart_full_or_fail {ctx : CaseIICtx} (htop : CaseIITopData ctx)
    (w₁ : TrappedWitness ctx 4) (hNT₁ : IsNoTrigBounded w₁) (tgt : ℕ) :
    ∃ G₁ : ℕ, (w₁.b_star = 0 ∨ w₁.b_star ≤ 6 * G₁ + 1) ∧
      (∀ K₂ ∈ ctx.Ks, K₂ ≠ w₁.K_star →
        K₂.card / 2 - (2 * (K₂.card / 2) + 1 + bdryDef ctx.G ctx.D K₂) / 3 ≤ G₁) ∧
      12 * (w₁.w_star + 1 + (layerW ctx.F 4 - ctx.Δ)) ≤ 7 * (2 * w₁.w_star + 1 + w₁.b_star) ∧
      (layerW ctx.F 4 + tgt ≤ ctx.Δ + tauAB ctx.H (w₁.u - 1) (w₁.v - 1) ∨
        PairFail23 w₁.w_star w₁.b_star w₁.b_star w₁.b_star (layerW ctx.F 4 - ctx.Δ) G₁ tgt) := by
  have hKb := ctx.hK_bounds w₁.hK
  have ⟨hW_sub, hW_pos⟩ := w₁.hWh_sub_Δ
  have hu2 := hNT₁.1; have hv2 := hNT₁.2.1; have huv := w₁.huv
  have hsum_xy : w₁.w_star + 2 ≤ w₁.x_u + w₁.y_v := by omega
  have hb_lt : 3 * w₁.b_star < 2 * w₁.w_star := by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega
  have hcap_eq : noTrigBCap w₁.b_star w₁.u w₁.v = w₁.b_star := by
    unfold noTrigBCap; rw [if_neg (by omega)]
  obtain ⟨G_R, G_B, hG, hgap, hRed, hBlue, _, _⟩ := witness_multi_smart_full htop w₁ hu2 hv2
  by_cases hu2eq : w₁.u = 2
  · have hv3eq : w₁.v = 3 := by omega
    have hx3 : 3 * w₁.x_u ≤ 2 * w₁.w_star + 1 + w₁.b_star := by
      have h1 : w₁.x_u ≤ (2 * w₁.w_star + 1 + w₁.b_star) / 3 := by simpa [hu2eq] using hNT₁.2.2.1
      exact le_trans (Nat.mul_le_mul_left 3 h1) (Nat.mul_div_le _ 3)
    have hy4 : 4 * w₁.y_v ≤ 2 * w₁.w_star + 1 + w₁.b_star := by
      have h1 : w₁.y_v ≤ (2 * w₁.w_star + 1 + w₁.b_star) / 4 := by simpa [hv3eq] using hNT₁.2.2.2
      exact le_trans (Nat.mul_le_mul_left 4 h1) (Nat.mul_div_le _ 4)
    refine ⟨G_R + G_B, hG, hgap, by omega, ?_⟩
    rcases smart_pair23_or_fail (w := w₁.w_star) (b := w₁.b_star) (bR := w₁.b_star) (bB := w₁.b_star)
      (x := w₁.x_u) (y := w₁.y_v) (G_R := G_R) (G_B := G_B) (tgt := tgt)
      (by omega) (by omega) (by omega) (by omega) hx3 hy4 hsum_xy with
      ⟨t, ht1, ht2, ht3, ht4⟩ | ⟨t, ht1, ht2, ht3, ht4⟩ | hf
    · left
      have hd : (2 * w₁.w_star + 1 - t + (noTrigBCap w₁.b_star w₁.u w₁.v - t)) / (w₁.u + 1) =
          (2 * w₁.w_star + 1 - t + (w₁.b_star - t)) / 3 := by rw [hcap_eq, hu2eq]
      have hs := hRed t ht1 ht2 (by rw [hd]; exact ht3)
      rw [hd] at hs; exact le_trans (Nat.add_le_add_left ht4 _) hs
    · left
      have hd : (2 * w₁.w_star + 1 - t + (noTrigBCap w₁.b_star w₁.u w₁.v - t)) / (w₁.v + 1) =
          (2 * w₁.w_star + 1 - t + (w₁.b_star - t)) / 4 := by rw [hcap_eq, hv3eq]
      have hs := hBlue t ht1 ht2 (by rw [hd]; exact ht3)
      rw [hd] at hs; exact le_trans (Nat.add_le_add_left ht4 _) hs
    · right; rwa [hW_sub]
  · have hu3eq : w₁.u = 3 := by omega
    have hv2eq : w₁.v = 2 := by omega
    have hy3 : 3 * w₁.y_v ≤ 2 * w₁.w_star + 1 + w₁.b_star := by
      have h1 : w₁.y_v ≤ (2 * w₁.w_star + 1 + w₁.b_star) / 3 := by simpa [hv2eq] using hNT₁.2.2.2
      exact le_trans (Nat.mul_le_mul_left 3 h1) (Nat.mul_div_le _ 3)
    have hx4 : 4 * w₁.x_u ≤ 2 * w₁.w_star + 1 + w₁.b_star := by
      have h1 : w₁.x_u ≤ (2 * w₁.w_star + 1 + w₁.b_star) / 4 := by simpa [hu3eq] using hNT₁.2.2.1
      exact le_trans (Nat.mul_le_mul_left 4 h1) (Nat.mul_div_le _ 4)
    refine ⟨G_R + G_B, hG, hgap, by omega, ?_⟩
    rcases smart_pair23_or_fail (w := w₁.w_star) (b := w₁.b_star) (bR := w₁.b_star) (bB := w₁.b_star)
      (x := w₁.y_v) (y := w₁.x_u) (G_R := G_B) (G_B := G_R) (tgt := tgt)
      (by omega) (by omega) (by omega) (by omega) hy3 hx4 (by omega) with
      ⟨t, ht1, ht2, ht3, ht4⟩ | ⟨t, ht1, ht2, ht3, ht4⟩ | hf
    · left
      have hd : (2 * w₁.w_star + 1 - t + (noTrigBCap w₁.b_star w₁.u w₁.v - t)) / (w₁.v + 1) =
          (2 * w₁.w_star + 1 - t + (w₁.b_star - t)) / 3 := by rw [hcap_eq, hv2eq]
      have hs := hBlue t ht1 ht2 (by rw [hd]; exact ht3)
      rw [hd] at hs; exact le_trans (Nat.add_le_add_left (by omega) _) hs
    · left
      have hd : (2 * w₁.w_star + 1 - t + (noTrigBCap w₁.b_star w₁.u w₁.v - t)) / (w₁.u + 1) =
          (2 * w₁.w_star + 1 - t + (w₁.b_star - t)) / 4 := by rw [hcap_eq, hu3eq]
      have hs := hRed t ht1 ht2 (by rw [hd]; exact ht3)
      rw [hd] at hs; exact le_trans (Nat.add_le_add_left (by omega) _) hs
    · right
      have hE : w₁.y_v + w₁.x_u - 1 - w₁.w_star = layerW ctx.F 4 - ctx.Δ := by omega
      have hGcomm : G_B + G_R = G_R + G_B := add_comm _ _
      rwa [hE, hGcomm] at hf

/-- Closes `s₁ = 4 (M = 3)` when `s₂ ≥ 5` is trapped (`s₂ ∈ ctx.T`) with `IsNoTrigBounded w₂`.
Works uniformly for ALL `(u₂, v₂)` (`(2, ≥ 4)`, `(≥ 4, 2)`, `(≥ 3, ≥ 3)`), BOTH `K₁ = K₂` and `K₁ ≠ K₂`! -/
theorem noTrig_close_s1_4_trapped_s2 (ctx : CaseIICtx) (htop : CaseIITopData ctx)
    (hallNT : ∀ h ∈ ctx.T, ¬ IsZOCovered ctx h → ∃ w : TrappedWitness ctx h, IsNoTrigBounded w)
    (hlow : ∀ h ∈ Finset.Icc 1 3, layerW ctx.F h ≤ ctx.Δ + layerW ctx.F' h)
    (w₁ : TrappedWitness ctx 4) (hNT₁ : IsNoTrigBounded w₁)
    {s₂ : ℕ} (hs₂_lo : 5 ≤ s₂) (hs₂_D : s₂ ≤ ctx.D)
    (hzo_mid : ∀ h ∈ Finset.Icc 5 (s₂ - 1), IsZOCovered ctx h)
    (w₂ : TrappedWitness ctx s₂) (hNT₂ : IsNoTrigBounded w₂) : ctx.Goal := by
  have hKb₁ := ctx.hK_bounds w₁.hK; have hKb₂ := ctx.hK_bounds w₂.hK
  have ⟨hW1_sub, hW1_pos⟩ := w₁.hWh_sub_Δ; have ⟨hW2_sub, hW2_pos⟩ := w₂.hWh_sub_Δ
  have hu1_2 := hNT₁.1; have hv1_2 := hNT₁.2.1; have huv1 := w₁.huv
  have hu2_2 := hNT₂.1; have hv2_2 := hNT₂.2.1; have huv2 := w₂.huv
  have hone1 : w₁.u - 1 = 1 ∨ w₁.v - 1 = 1 := by omega
  have hE21 : layerW ctx.F s₂ - ctx.Δ ≤ layerW ctx.F 4 - ctx.Δ := by
    have hW_anti : layerW ctx.F s₂ ≤ layerW ctx.F 4 :=
      layerW_shiftFam_antitone ctx.hn ctx.hm ctx.hS (by omega) (by omega)
    omega
  have hbon1 := ctx.hBonus_pos
  have hbon2 : 1 ≤ w₁.b_star ∨ 1 ≤ w₂.b_star → 2 ≤ ctx.Bonus := fun h => by
    rcases h with h1 | h2
    · exact bonus_ge2_of_bdry_pos ctx htop w₁.hK h1
    · exact bonus_ge2_of_bdry_pos ctx htop w₂.hK h2
  have hhi_zero : ∀ h ∈ Finset.Icc (s₂ + 1) ctx.D,
      ∃ α β, α + β = h - 1 ∧ layerW ctx.F h + 0 ≤ ctx.Δ + tauAB ctx.H α β := fun h hh => by
    obtain ⟨α, β, hs, hle⟩ := noTrig_any_layer_covered ctx hallNT
      (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩)
    exact ⟨α, β, hs, by simpa using hle⟩
  by_cases hE1_bon : layerW ctx.F 4 ≤ ctx.Δ + ctx.Bonus
  · refine trig_close_skip_one ctx (M := 3) (s := 4) (by omega) le_rfl (by omega) hlow
      (fun h => if hh : h ∈ Finset.Icc 5 ctx.D then (noTrig_any_layer_covered ctx hallNT (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩)).choose else 0)
      (fun h => if hh : h ∈ Finset.Icc 5 ctx.D then (noTrig_any_layer_covered ctx hallNT (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩)).choose_spec.choose else 0)
      (fun _ => 0) (fun h hh => by simp at hh)
      (fun h hh => by
        simp only [dif_pos hh, add_zero]
        exact (noTrig_any_layer_covered ctx hallNT (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩)).choose_spec.choose_spec) ?_
    simp only [Finset.sum_const_zero, add_zero]; exact hE1_bon
  by_cases hE2_lt_bon : layerW ctx.F s₂ < ctx.Δ + ctx.Bonus
  · have htau4 := noTrig_layerW_le_add_tauAB ctx w₁.hhT w₁ hu1_2 hv1_2
    refine trig_close_topTau_skip_alpha1 ctx (M := 3) (s := s₂) (α₀ := w₁.u - 1) (β₀ := w₁.v - 1)
      le_rfl hs₂_lo hs₂_D (by omega) hone1 hlow hzo_mid (fun _ => 0) hhi_zero ?_
    change layerW ctx.F 4 + layerW ctx.F s₂ + (if 3 = 3 then 1 else _) ≤ _
    simp only [↓reduceIte, Finset.sum_const_zero, add_zero]; omega
  set E₁ := layerW ctx.F 4 - ctx.Δ
  set E₂ := layerW ctx.F s₂ - ctx.Δ
  have ht1 : ctx.Bonus ≤ E₂ := by dsimp only [E₂]; omega
  have ht2 : ctx.Bonus + 1 ≤ E₁ := by dsimp only [E₁]; omega
  have hb₁_lt : 3 * w₁.b_star < 2 * w₁.w_star := by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega
  have hb₁₂_lt : 3 * w₁.b_star < 2 * w₂.w_star := by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega
  have hb₂₁_lt : 3 * w₂.b_star < 2 * w₁.w_star := by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega
  have hb₂_lt : 3 * w₂.b_star < 2 * w₂.w_star := by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega
  have hsum_xy₂ : w₂.w_star + 2 ≤ w₂.x_u + w₂.y_v := by omega
  obtain ⟨G_R₂, G_B₂, bR₂, bB₂, hbRB₂, hG₂, hgap₂, hRed₂, hBlue₂⟩ :=
    witness_multi_smart_bRB_full htop w₂ hu2_2 hv2_2
  by_cases h33 : 3 ≤ w₂.u ∧ 3 ≤ w₂.v
  · obtain ⟨G₁, hG₁, hgap₁, hE₁_hi, hres₁⟩ := w4_smart_full_or_fail htop w₁ hNT₁ (E₂ + 1 - ctx.Bonus)
    rcases hres₁ with hok₁ | hf₁
    · refine trig_close_topTau_skip_alpha1 ctx (M := 3) (s := s₂) (α₀ := w₁.u - 1) (β₀ := w₁.v - 1)
        le_rfl hs₂_lo hs₂_D (by omega) hone1 hlow hzo_mid (fun _ => 0) hhi_zero ?_
      change layerW ctx.F 4 + layerW ctx.F s₂ + (if 3 = 3 then 1 else _) ≤ _
      simp only [↓reduceIte, Finset.sum_const_zero, add_zero]; dsimp only [E₂] at hok₁ ht1; omega
    · have hx4 : w₂.x_u ≤ (2 * w₂.w_star + 1 + w₂.b_star) / 4 :=
        le_trans hNT₂.2.2.1 (Nat.div_le_div_left (by omega) (by omega))
      have hy4 : w₂.y_v ≤ (2 * w₂.w_star + 1 + w₂.b_star) / 4 :=
        le_trans hNT₂.2.2.2 (Nat.div_le_div_left (by omega) (by omega))
      have hE₂_hi : 2 * (w₂.w_star + 1 + E₂) ≤ 2 * w₂.w_star + 1 + w₂.b_star := by
        have h1 := Nat.mul_div_le (2 * w₂.w_star + 1 + w₂.b_star) 4; dsimp only [E₂]; omega
      rcases smart_pair33_or_fail (w := w₂.w_star) (b := w₂.b_star) (x := w₂.x_u) (y := w₂.y_v)
        (G_R := G_R₂) (G_B := G_B₂) (tgt := E₁ - ctx.Bonus)
        (by omega) (by omega) (by omega) hsum_xy₂ with ⟨t, ht_1, ht_2, ht_3, ht_4⟩ | ⟨t, ht_1, ht_2, ht_3, ht_4⟩ | hf₂
      · have hdiv_le : (2 * w₂.w_star + 1 - t + (bR₂ - t)) / (w₂.u + 1) ≤ (2 * w₂.w_star + 1 - t + (w₂.b_star - t)) / 4 :=
          le_trans (Nat.div_le_div_right (by omega)) (Nat.div_le_div_left (by omega) (by omega))
        have hs := hRed₂ t ht_1 ht_2 (lt_of_le_of_lt hdiv_le ht_3)
        exact trig_close_skip_M1_single_surp ctx hallNT (M := 3) (s₂ := s₂)
          (α₂ := w₂.u - 1) (β₂ := w₂.v - 1) (S := E₁ - ctx.Bonus)
          (by omega) hs₂_lo hs₂_D hlow (by omega)
          (le_trans (Nat.add_le_add_left (by omega) _) hs)
          (by change layerW ctx.F 4 ≤ _; dsimp only [E₁] at ht2 ⊢; omega)
      · have hdiv_le : (2 * w₂.w_star + 1 - t + (bB₂ - t)) / (w₂.v + 1) ≤ (2 * w₂.w_star + 1 - t + (w₂.b_star - t)) / 4 :=
          le_trans (Nat.div_le_div_right (by omega)) (Nat.div_le_div_left (by omega) (by omega))
        have hs := hBlue₂ t ht_1 ht_2 (lt_of_le_of_lt hdiv_le ht_3)
        exact trig_close_skip_M1_single_surp ctx hallNT (M := 3) (s₂ := s₂)
          (α₂ := w₂.u - 1) (β₂ := w₂.v - 1) (S := E₁ - ctx.Bonus)
          (by omega) hs₂_lo hs₂_D hlow (by omega)
          (le_trans (Nat.add_le_add_left (by omega) _) hs)
          (by change layerW ctx.F 4 ≤ _; dsimp only [E₁] at ht2 ⊢; omega)
      · have hK := witness_pair_hK w₁ w₂ hG₁ hgap₁ hG₂ hgap₂
        have hf₂' : PairFail33 w₂.w_star w₂.b_star E₂ (G_R₂ + G_B₂) (E₁ - ctx.Bonus) := by
          dsimp only [E₂]; rwa [← hW2_sub] at hf₂
        exact False.elim (noTrig_pair_4_5_ge3_false hKb₁.2.2.1 hKb₂.2.2.1
          hb₁_lt hb₁₂_lt hb₂₁_lt hb₂_lt (by dsimp only [E₁]; omega) (by dsimp only [E₂]; omega) hE21
          hE₁_hi hE₂_hi hbon1 hbon2 hK ht1 ht2 hf₁ hf₂')
  · obtain ⟨G₁, bR₁, bB₁, hbRB₁, hG₁, hgap₁, hE₁_hi, hres₁⟩ := w4_smart_bRB_or_fail htop w₁ hNT₁ (E₂ + 1 - ctx.Bonus)
    rcases hres₁ with hok₁ | hf₁
    · refine trig_close_topTau_skip_alpha1 ctx (M := 3) (s := s₂) (α₀ := w₁.u - 1) (β₀ := w₁.v - 1)
        le_rfl hs₂_lo hs₂_D (by omega) hone1 hlow hzo_mid (fun _ => 0) hhi_zero ?_
      change layerW ctx.F 4 + layerW ctx.F s₂ + (if 3 = 3 then 1 else _) ≤ _
      simp only [↓reduceIte, Finset.sum_const_zero, add_zero]; dsimp only [E₂] at hok₁ ht1; omega
    · have hK := witness_pair_hK w₁ w₂ hG₁ hgap₁ hG₂ hgap₂
      by_cases hu2eq : w₂.u = 2
      · have hx3 : 3 * w₂.x_u ≤ 2 * w₂.w_star + 1 + w₂.b_star := by
          have h1 : w₂.x_u ≤ (2 * w₂.w_star + 1 + w₂.b_star) / 3 := by simpa [hu2eq] using hNT₂.2.2.1
          exact le_trans (Nat.mul_le_mul_left 3 h1) (Nat.mul_div_le _ 3)
        have hy5 : 5 * w₂.y_v ≤ 2 * w₂.w_star + 1 + w₂.b_star := by
          have h1 : w₂.y_v ≤ (2 * w₂.w_star + 1 + w₂.b_star) / 5 :=
            le_trans hNT₂.2.2.2 (Nat.div_le_div_left (by omega) (by omega))
          exact le_trans (Nat.mul_le_mul_left 5 h1) (Nat.mul_div_le _ 5)
        have hE₂_hi : 15 * (w₂.w_star + 1 + E₂) ≤ 8 * (2 * w₂.w_star + 1 + w₂.b_star) := by
          dsimp only [E₂]; omega
        rcases smart_pair24_or_fail (w := w₂.w_star) (b := w₂.b_star) (bR := bR₂) (bB := bB₂)
          (x := w₂.x_u) (y := w₂.y_v) (G_R := G_R₂) (G_B := G_B₂) (tgt := E₁ - ctx.Bonus)
          (by omega) (by omega) (by omega) (by omega) hx3 hy5 hsum_xy₂ with
          ⟨t, ht_1, ht_2, ht_3, ht_4⟩ | ⟨t, ht_1, ht_2, ht_3, ht_4⟩ | hf₂
        · have hd : (2 * w₂.w_star + 1 - t + (bR₂ - t)) / (w₂.u + 1) = (2 * w₂.w_star + 1 - t + (bR₂ - t)) / 3 := by rw [hu2eq]
          have hs := hRed₂ t ht_1 ht_2 (by rw [hd]; exact ht_3)
          rw [hd] at hs
          exact trig_close_skip_M1_single_surp ctx hallNT (M := 3) (s₂ := s₂)
            (α₂ := w₂.u - 1) (β₂ := w₂.v - 1) (S := E₁ - ctx.Bonus)
            (by omega) hs₂_lo hs₂_D hlow (by omega)
            (le_trans (Nat.add_le_add_left ht_4 _) hs)
            (by change layerW ctx.F 4 ≤ _; dsimp only [E₁] at ht2 ⊢; omega)
        · have hdiv_le : (2 * w₂.w_star + 1 - t + (bB₂ - t)) / (w₂.v + 1) ≤ (2 * w₂.w_star + 1 - t + (bB₂ - t)) / 5 :=
            Nat.div_le_div_left (by omega) (by omega)
          have hs := hBlue₂ t ht_1 ht_2 (lt_of_le_of_lt hdiv_le ht_3)
          exact trig_close_skip_M1_single_surp ctx hallNT (M := 3) (s₂ := s₂)
            (α₂ := w₂.u - 1) (β₂ := w₂.v - 1) (S := E₁ - ctx.Bonus)
            (by omega) hs₂_lo hs₂_D hlow (by omega)
            (le_trans (Nat.add_le_add_left (by omega) _) hs)
            (by change layerW ctx.F 4 ≤ _; dsimp only [E₁] at ht2 ⊢; omega)
        · have hf₂' : PairFail24 w₂.w_star w₂.b_star bR₂ bB₂ E₂ (G_R₂ + G_B₂) (E₁ - ctx.Bonus) := by
            dsimp only [E₂]; rwa [← hW2_sub] at hf₂
          exact False.elim (noTrig_pair_4_5_u2_false hKb₁.2.2.1 hKb₂.2.2.1
            hb₁_lt hb₁₂_lt hb₂₁_lt hb₂_lt hbRB₁ hbRB₂
            (by dsimp only [E₁]; omega) (by dsimp only [E₂]; omega) hE21
            hE₁_hi hE₂_hi hbon1 hbon2 hK ht1 ht2 hf₁ hf₂')
      · have hv2eq : w₂.v = 2 := by omega
        have hu4 : 4 ≤ w₂.u := by omega
        have hy3 : 3 * w₂.y_v ≤ 2 * w₂.w_star + 1 + w₂.b_star := by
          have h1 : w₂.y_v ≤ (2 * w₂.w_star + 1 + w₂.b_star) / 3 := by simpa [hv2eq] using hNT₂.2.2.2
          exact le_trans (Nat.mul_le_mul_left 3 h1) (Nat.mul_div_le _ 3)
        have hx5 : 5 * w₂.x_u ≤ 2 * w₂.w_star + 1 + w₂.b_star := by
          have h1 : w₂.x_u ≤ (2 * w₂.w_star + 1 + w₂.b_star) / 5 :=
            le_trans hNT₂.2.2.1 (Nat.div_le_div_left (by omega) (by omega))
          exact le_trans (Nat.mul_le_mul_left 5 h1) (Nat.mul_div_le _ 5)
        have hE₂_hi : 15 * (w₂.w_star + 1 + E₂) ≤ 8 * (2 * w₂.w_star + 1 + w₂.b_star) := by
          dsimp only [E₂]; omega
        rcases smart_pair24_or_fail (w := w₂.w_star) (b := w₂.b_star) (bR := bB₂) (bB := bR₂)
          (x := w₂.y_v) (y := w₂.x_u) (G_R := G_B₂) (G_B := G_R₂) (tgt := E₁ - ctx.Bonus)
          (by omega) (by omega) (by omega) (by omega) hy3 hx5 (by omega) with
          ⟨t, ht_1, ht_2, ht_3, ht_4⟩ | ⟨t, ht_1, ht_2, ht_3, ht_4⟩ | hf₂
        · have hd : (2 * w₂.w_star + 1 - t + (bB₂ - t)) / (w₂.v + 1) = (2 * w₂.w_star + 1 - t + (bB₂ - t)) / 3 := by rw [hv2eq]
          have hs := hBlue₂ t ht_1 ht_2 (by rw [hd]; exact ht_3)
          rw [hd] at hs
          exact trig_close_skip_M1_single_surp ctx hallNT (M := 3) (s₂ := s₂)
            (α₂ := w₂.u - 1) (β₂ := w₂.v - 1) (S := E₁ - ctx.Bonus)
            (by omega) hs₂_lo hs₂_D hlow (by omega)
            (le_trans (Nat.add_le_add_left (by omega) _) hs)
            (by change layerW ctx.F 4 ≤ _; dsimp only [E₁] at ht2 ⊢; omega)
        · have hdiv_le : (2 * w₂.w_star + 1 - t + (bR₂ - t)) / (w₂.u + 1) ≤ (2 * w₂.w_star + 1 - t + (bR₂ - t)) / 5 :=
            Nat.div_le_div_left (by omega) (by omega)
          have hs := hRed₂ t ht_1 ht_2 (lt_of_le_of_lt hdiv_le ht_3)
          exact trig_close_skip_M1_single_surp ctx hallNT (M := 3) (s₂ := s₂)
            (α₂ := w₂.u - 1) (β₂ := w₂.v - 1) (S := E₁ - ctx.Bonus)
            (by omega) hs₂_lo hs₂_D hlow (by omega)
            (le_trans (Nat.add_le_add_left (by omega) _) hs)
            (by change layerW ctx.F 4 ≤ _; dsimp only [E₁] at ht2 ⊢; omega)
        · have hE2_comm : w₂.y_v + w₂.x_u - 1 - w₂.w_star = E₂ := by dsimp only [E₂]; omega
          have hG2_comm : G_B₂ + G_R₂ = G_R₂ + G_B₂ := add_comm _ _
          have hf₂' : PairFail24 w₂.w_star w₂.b_star bB₂ bR₂ E₂ (G_R₂ + G_B₂) (E₁ - ctx.Bonus) := by
            rwa [hE2_comm, hG2_comm] at hf₂
          exact False.elim (noTrig_pair_4_5_u2_false hKb₁.2.2.1 hKb₂.2.2.1
            hb₁_lt hb₁₂_lt hb₂₁_lt hb₂_lt hbRB₁ (by omega)
            (by dsimp only [E₁]; omega) (by dsimp only [E₂]; omega) hE21
            hE₁_hi hE₂_hi hbon1 hbon2 hK ht1 ht2 hf₁ hf₂')

/-! ### 4. `ctx.k = 0` Untrapped Non-Dominance & `s₁ ∈ {3, 4}` Untrapped-`s₂` / Pair Reductions -/

/-- At `ctx.k = 0`, any untrapped non-`IsZOCovered` layer `h' ∈ Icc 2 D \ T` has an `F'`-achiever
`(U', V')` with `2 ≤ U'`, `2 ≤ V'`, `U' + V' = h' + 1`, and `¬ (w₁.u ≤ U' ∧ w₁.v ≤ V')` for every
trapped witness `w₁` at any `h₁ ∈ ctx.T`. -/
lemma untrapped_bad_not_dom_k0 {ctx : CaseIICtx} (hk0 : ctx.k = 0) {h₁ h' : ℕ}
    (w₁ : TrappedWitness ctx h₁) (hh' : h' ∈ Finset.Icc 2 ctx.D)
    (hnotT : h' ∉ ctx.T) (hnotZO : ¬ IsZOCovered ctx h') :
    ∃ U' V' : ℕ, 2 ≤ U' ∧ 2 ≤ V' ∧ U' + V' = h' + 1 ∧ ¬ (w₁.u ≤ U' ∧ w₁.v ≤ V') := by
  have hh'2 : 2 ≤ h' := (Finset.mem_Icc.mp hh').1
  have hWh_le : layerW ctx.F h' ≤ ctx.Δ + layerW ctx.F' h' := by
    by_contra hgt; push Not at hgt
    exact hnotT (mem_trappedLayers_iff.mpr ⟨hh', hgt⟩)
  have hpos : 1 ≤ layerW ctx.F' h' := by
    by_contra h0; push Not at h0
    exact hnotZO ⟨0, h' - 1, by omega, Or.inl rfl, by omega⟩
  obtain ⟨z', hz', U', V', hU'1, hV'1, hUV', hAn, hBm, hEq⟩ :=
    layerW_shiftFam_achieved_UV ctx.hn ctx.hm ctx.hS' (by omega) hpos
  change layerW ctx.F' h' = countGe ctx.n U' + countGe ctx.m V' - (ctx.d + ctx.Δ) - 1 at hEq
  have hz'_le := ctx.hS' z' hz'
  have hU'2 : 2 ≤ U' := by
    by_contra hlt; push Not at hlt
    have hU1 : U' = 1 := by omega
    have hVh : V' = h' := by omega
    let a0 := dropSeqIter (ctx.n.drop z') 0
    let b0 := dropSeqIter (ctx.m.drop (ctx.d + ctx.Δ - z')) 0
    have hca : countGe a0 1 = countGe ctx.n 1 - z' := by
      dsimp only [a0]; rw [caseII_countGe_dropSeqIter _ 0 1 le_rfl, Nat.add_zero, ns_countGe_drop_antitone ctx.hn.2.2]
    have hcb : countGe b0 h' = countGe ctx.m h' - (ctx.d + ctx.Δ - z') := by
      dsimp only [b0]; rw [caseII_countGe_dropSeqIter _ 0 h' (by omega), Nat.add_zero, ns_countGe_drop_antitone ctx.hm.2.2]
    have ha0_ne : a0 ≠ [] := fun hn0 => by
      have h0 : countGe a0 1 = 0 := by rw [hn0]; simp [countGe]
      rw [hU1] at hAn; omega
    have hb0_ne : b0 ≠ [] := fun hn0 => by
      have h0 : countGe b0 h' = 0 := by rw [hn0]; simp [countGe]
      rw [hVh] at hBm; omega
    have hmem : (a0, b0) ∈ ctx.F' := by
      rw [CaseIICtx.F', mem_shiftFam_iff]
      exact ⟨⟨ha0_ne, hb0_ne⟩, z', hz', 0, by omega, rfl, by simp [b0, hk0]⟩
    have htau := tauAB_ge_of_arrows (a := a0) (b := b0) (ctx.hH_arr _ hmem) (u := 1) (v := h')
      le_rfl (by omega) (by rw [hU1] at hAn; omega) (by rw [hVh] at hBm; omega)
    simp only [Nat.sub_self] at htau
    exact hnotZO ⟨0, h' - 1, by omega, Or.inl rfl, by rw [hU1, hVh] at hEq; omega⟩
  have hV'2 : 2 ≤ V' := by
    by_contra hlt; push Not at hlt
    have hV1 : V' = 1 := by omega
    have hUh : U' = h' := by omega
    let a0 := dropSeqIter (ctx.n.drop z') 0
    let b0 := dropSeqIter (ctx.m.drop (ctx.d + ctx.Δ - z')) 0
    have hca : countGe a0 h' = countGe ctx.n h' - z' := by
      dsimp only [a0]; rw [caseII_countGe_dropSeqIter _ 0 h' (by omega), Nat.add_zero, ns_countGe_drop_antitone ctx.hn.2.2]
    have hcb : countGe b0 1 = countGe ctx.m 1 - (ctx.d + ctx.Δ - z') := by
      dsimp only [b0]; rw [caseII_countGe_dropSeqIter _ 0 1 le_rfl, Nat.add_zero, ns_countGe_drop_antitone ctx.hm.2.2]
    have ha0_ne : a0 ≠ [] := fun hn0 => by
      have h0 : countGe a0 h' = 0 := by rw [hn0]; simp [countGe]
      rw [hUh] at hAn; omega
    have hb0_ne : b0 ≠ [] := fun hn0 => by
      have h0 : countGe b0 1 = 0 := by rw [hn0]; simp [countGe]
      rw [hV1] at hBm; omega
    have hmem : (a0, b0) ∈ ctx.F' := by
      rw [CaseIICtx.F', mem_shiftFam_iff]
      exact ⟨⟨ha0_ne, hb0_ne⟩, z', hz', 0, by omega, rfl, by simp [b0, hk0]⟩
    have htau := tauAB_ge_of_arrows (a := a0) (b := b0) (ctx.hH_arr _ hmem) (u := h') (v := 1)
      (by omega) le_rfl (by rw [hUh] at hAn; omega) (by rw [hV1] at hBm; omega)
    simp only [Nat.sub_self] at htau
    exact hnotZO ⟨h' - 1, 0, by omega, Or.inr (Or.inl rfl), by rw [hUh, hV1] at hEq; omega⟩
  obtain ⟨x₁, hx₁S, c₁, hc₁, ha₁, hb₁, _⟩ := trappedWitness_to_UV w₁
  have hndom := untrapped_no_dom w₁ hx₁S hc₁ ha₁ hb₁ hz' hAn hBm
  exact ⟨U', V', hU'2, hV'2, by omega, fun ⟨hu, hv⟩ => hndom ⟨by omega, by omega⟩⟩

/-- Key `ctx.k = 0` Structural Simplification: whenever `ctx.T` contains a witness `w₁` with
`w₁.u ≤ 2` and `w₁.v ≤ 2` (in particular, ANY witness at `h = 2` or `h = 3 (2, 2)`!), **every**
non-`IsZOCovered` layer `h' ∈ Icc 2 D` is **trapped** (`h' ∈ ctx.T`)! -/
lemma u_le2_v_le2_all_bad_trapped {ctx : CaseIICtx} (hk0 : ctx.k = 0) {h₁ : ℕ}
    (w₁ : TrappedWitness ctx h₁) (hu2 : w₁.u ≤ 2) (hv2 : w₁.v ≤ 2)
    {h' : ℕ} (hh' : h' ∈ Finset.Icc 2 ctx.D) (hnotZO : ¬ IsZOCovered ctx h') :
    h' ∈ ctx.T := by
  by_contra hnotT
  obtain ⟨U', V', hU'2, hV'2, _, hndom⟩ := untrapped_bad_not_dom_k0 hk0 w₁ hh' hnotT hnotZO
  exact hndom ⟨le_trans hu2 hU'2, le_trans hv2 hV'2⟩

/-- Closes `s₁ = 4 (M = 3)` when `s₂ ∉ ctx.T`: proves `w₁.b_star = 0` (`noTrig_b0_E4_le_w_sub_q2` +
`untrapped_bad_pack_obstruction`) and `∃ s₃ > s₂` (`noTrig_h4_multi_bRB_add_G_false`) completely,
and passes the residual `1 ≤ b_star, Bad = {4, s₂}` case to `hbpos_two_bad`. -/
theorem noTrig_close_s1_4_untrapped_s2 (ctx : CaseIICtx) (htop : CaseIITopData ctx)
    (hallNT : ∀ h ∈ ctx.T, ¬ IsZOCovered ctx h → ∃ w : TrappedWitness ctx h, IsNoTrigBounded w)
    (hlow : ∀ h ∈ Finset.Icc 1 3, layerW ctx.F h ≤ ctx.Δ + layerW ctx.F' h)
    (w₁ : TrappedWitness ctx 4) (hNT₁ : IsNoTrigBounded w₁)
    {s₂ : ℕ} (hs₂_lo : 5 ≤ s₂) (hs₂_D : s₂ ≤ ctx.D)
    (hzo_mid : ∀ h ∈ Finset.Icc 5 (s₂ - 1), IsZOCovered ctx h)
    (hs₂_notT : s₂ ∉ ctx.T) (hs₂_notZO : ¬ IsZOCovered ctx s₂)
    (hbpos_two_bad : 1 ≤ w₁.b_star → (∀ h ∈ Finset.Icc (s₂ + 1) ctx.D, IsZOCovered ctx h) → ctx.Goal) :
    ctx.Goal := by
  have hKb₁ := ctx.hK_bounds w₁.hK
  have ⟨hW1_sub, hW1_pos⟩ := w₁.hWh_sub_Δ
  have hu1_2 := hNT₁.1; have hv1_2 := hNT₁.2.1; have huv1 := w₁.huv
  have hone1 : w₁.u - 1 = 1 ∨ w₁.v - 1 = 1 := by omega
  by_cases hb0 : w₁.b_star = 0
  · obtain ⟨u₂, v₂, hu₂, hv₂, huv₂, _, hobs⟩ :=
      untrapped_bad_pack_obstruction ctx (Finset.mem_Icc.mpr ⟨by omega, hs₂_D⟩) hs₂_notT hs₂_notZO w₁.hK
    have hsurp2 : layerW ctx.F s₂ + (w₁.w_star - (2 * w₁.w_star + 1) / 3) ≤
        ctx.Δ + tauAB ctx.H (u₂ - 1) (v₂ - 1) := by
      have hw_eq : w₁.K_star.card / 2 = w₁.w_star := rfl
      have hb_eq : bdryDef ctx.G ctx.D w₁.K_star = w₁.b_star := rfl
      rw [hw_eq, hb_eq] at hobs
      have h1 : gap2Q w₁.w_star w₁.b_star u₂ ≤ (2 * w₁.w_star + 1) / 3 := by
        unfold gap2Q; rw [hb0, add_zero]; exact Nat.div_le_div_left (by omega) (by omega)
      have h2 : gap2Q w₁.w_star w₁.b_star v₂ ≤ (2 * w₁.w_star + 1) / 3 := by
        unfold gap2Q; rw [hb0, add_zero]; exact Nat.div_le_div_left (by omega) (by omega)
      rcases hobs with h | h <;> omega
    have hE4_hi : layerW ctx.F 4 - ctx.Δ ≤ (2 * w₁.w_star + 1) / 3 + (2 * w₁.w_star + 1) / 4 - 1 - w₁.w_star := by
      by_cases hu2eq : w₁.u = 2
      · have hv3eq : w₁.v = 3 := by omega
        have hx : w₁.x_u ≤ (2 * w₁.w_star + 1) / 3 := by simpa [hu2eq, hb0] using hNT₁.2.2.1
        have hy : w₁.y_v ≤ (2 * w₁.w_star + 1) / 4 := by simpa [hv3eq, hb0] using hNT₁.2.2.2
        omega
      · have hu3eq : w₁.u = 3 := by omega
        have hv2eq : w₁.v = 2 := by omega
        have hx : w₁.x_u ≤ (2 * w₁.w_star + 1) / 4 := by simpa [hu3eq, hb0] using hNT₁.2.2.1
        have hy : w₁.y_v ≤ (2 * w₁.w_star + 1) / 3 := by simpa [hv2eq, hb0] using hNT₁.2.2.2
        omega
    have har := noTrig_b0_E4_le_w_sub_q2 (w := w₁.w_star) hKb₁.2.2.1
    have hbon1 := ctx.hBonus_pos
    exact trig_close_skip_M1_single_surp ctx hallNT (M := 3) (s₂ := s₂)
      (α₂ := u₂ - 1) (β₂ := v₂ - 1) (S := w₁.w_star - (2 * w₁.w_star + 1) / 3)
      (by omega) hs₂_lo hs₂_D hlow (by omega) hsurp2
      (by change layerW ctx.F 4 ≤ _; omega)
  · have hb1 : 1 ≤ w₁.b_star := by omega
    by_cases hall_hi : ∀ h ∈ Finset.Icc (s₂ + 1) ctx.D, IsZOCovered ctx h
    · exact hbpos_two_bad hb1 hall_hi
    · push Not at hall_hi
      obtain ⟨s₃, hs₃_Icc, hs₃_notZO⟩ := hall_hi
      have hs₃_lo : s₂ + 1 ≤ s₃ := (Finset.mem_Icc.mp hs₃_Icc).1
      have hs₃_D : s₃ ≤ ctx.D := (Finset.mem_Icc.mp hs₃_Icc).2
      have hbon2 : 2 ≤ ctx.Bonus := bonus_ge2_of_bdry_pos ctx htop w₁.hK hb1
      have hKs2 : 2 ≤ ctx.Ks.length :=
        htop.hb_pos_Ks2 (le_trans hb1 (List.le_sum_of_mem (List.mem_map_of_mem w₁.hK)))
      have hs₃_surp : ∃ α₃ β₃ G₃ : ℕ, α₃ + β₃ = s₃ - 1 ∧ w₁.b_star ≤ 6 * G₃ + 1 ∧
          layerW ctx.F s₃ + (G₃ + 1) ≤ ctx.Δ + tauAB ctx.H α₃ β₃ := by
        by_cases hs₃_T : s₃ ∈ ctx.T
        · obtain ⟨w₃, hNT₃⟩ := hallNT s₃ hs₃_T hs₃_notZO
          obtain ⟨G₃, hG₃, hsurp₃⟩ := noTrig_ge5_surp_ge_G_add_1 htop (by omega) w₃ hNT₃ w₁.hK
          refine ⟨w₃.u - 1, w₃.v - 1, G₃, ?_, ?_, hsurp₃⟩
          · have := w₃.huv; have := hNT₃.1; have := hNT₃.2.1; omega
          · rcases hG₃ with h0 | hle
            · exact absurd h0 hb0
            · exact hle
        · obtain ⟨u₃, v₃, G₃, hu₃, hv₃, huv₃, _, hG₃, hobs₃⟩ :=
            untrapped_bad_multi_obstruction ctx (Finset.mem_Icc.mpr ⟨by omega, hs₃_D⟩) hs₃_T hs₃_notZO w₁.hK hKs2
          have hw_eq : w₁.K_star.card / 2 = w₁.w_star := rfl
          have hb_eq : bdryDef ctx.G ctx.D w₁.K_star = w₁.b_star := rfl
          rw [hw_eq, hb_eq] at hobs₃
          have hb_lt : 3 * w₁.b_star < 2 * w₁.w_star := by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega
          have h3 := Nat.mul_div_le (2 * w₁.w_star + 1 + w₁.b_star) 3
          have hq_u : gap2Q w₁.w_star w₁.b_star u₃ + 1 ≤ w₁.w_star := by
            unfold gap2Q
            have hdiv : (2 * w₁.w_star + 1 + w₁.b_star) / (u₃ + 1) ≤ (2 * w₁.w_star + 1 + w₁.b_star) / 3 :=
              Nat.div_le_div_left (by omega) (by omega)
            omega
          have hq_v : gap2Q w₁.w_star w₁.b_star v₃ + 1 ≤ w₁.w_star := by
            unfold gap2Q
            have hdiv : (2 * w₁.w_star + 1 + w₁.b_star) / (v₃ + 1) ≤ (2 * w₁.w_star + 1 + w₁.b_star) / 3 :=
              Nat.div_le_div_left (by omega) (by omega)
            omega
          refine ⟨u₃ - 1, v₃ - 1, G₃, by omega, hG₃, ?_⟩
          rcases hobs₃ with h | h <;> omega
      obtain ⟨α₃, β₃, G₃, hsum₃, hG₃, hsurp₃⟩ := hs₃_surp
      set E₁ := layerW ctx.F 4 - ctx.Δ
      have hE2_le : layerW ctx.F s₂ ≤ ctx.Δ + E₁ := by
        have hW_anti : layerW ctx.F s₂ ≤ layerW ctx.F 4 :=
          layerW_shiftFam_antitone ctx.hn ctx.hm ctx.hS (by omega) (by omega)
        dsimp only [E₁]; omega
      have hhi_s3 : ∀ h ∈ Finset.Icc (s₂ + 1) ctx.D,
          ∃ α β, α + β = h - 1 ∧ layerW ctx.F h + (if h = s₃ then G₃ + 1 else 0) ≤ ctx.Δ + tauAB ctx.H α β := by
        intro h hh
        by_cases heq : h = s₃
        · subst heq; exact ⟨α₃, β₃, hsum₃, by simp [hsurp₃]⟩
        · obtain ⟨α, β, hs, hle⟩ := noTrig_any_layer_covered ctx hallNT
            (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩)
          exact ⟨α, β, hs, by simp [if_neg heq, hle]⟩
      by_cases ht_triv : E₁ < G₃ + 2
      · have htau4 := noTrig_layerW_le_add_tauAB ctx w₁.hhT w₁ hu1_2 hv1_2
        refine trig_close_topTau_skip_alpha1 ctx (M := 3) (s := s₂) (α₀ := w₁.u - 1) (β₀ := w₁.v - 1)
          le_rfl hs₂_lo hs₂_D (by omega) hone1 hlow hzo_mid (fun h => if h = s₃ then G₃ + 1 else 0) hhi_s3 ?_
        rw [Finset.sum_ite_eq' (Finset.Icc (s₂ + 1) ctx.D) s₃ (fun _ => G₃ + 1), if_pos hs₃_Icc]
        change layerW ctx.F 4 + layerW ctx.F s₂ + (if 3 = 3 then 1 else _) ≤ _
        simp only [↓reduceIte]; omega
      · have ht_ge : G₃ + 2 ≤ E₁ := by omega
        obtain ⟨G₁, bR₁, bB₁, hbRB₁, hG₁, _, hE₁_hi, hres₁⟩ := w4_smart_bRB_or_fail htop w₁ hNT₁ (E₁ - (G₃ + 2))
        rcases hres₁ with hok₁ | hf₁
        · refine trig_close_topTau_skip_alpha1 ctx (M := 3) (s := s₂) (α₀ := w₁.u - 1) (β₀ := w₁.v - 1)
            le_rfl hs₂_lo hs₂_D (by omega) hone1 hlow hzo_mid (fun h => if h = s₃ then G₃ + 1 else 0) hhi_s3 ?_
          rw [Finset.sum_ite_eq' (Finset.Icc (s₂ + 1) ctx.D) s₃ (fun _ => G₃ + 1), if_pos hs₃_Icc]
          change layerW ctx.F 4 + layerW ctx.F s₂ + (if 3 = 3 then 1 else _) ≤ _
          simp only [↓reduceIte]; omega
        · have hb_lt : 3 * w₁.b_star < 2 * w₁.w_star := by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega
          have hG₁_le : w₁.b_star ≤ 6 * G₁ + 1 := by rcases hG₁ with h0 | hle; exact absurd h0 hb0; exact hle
          exact False.elim (noTrig_h4_multi_bRB_add_G_false hb_lt hbRB₁ hE₁_hi hG₁_le hG₃ ht_ge hf₁)

end Erdos561
