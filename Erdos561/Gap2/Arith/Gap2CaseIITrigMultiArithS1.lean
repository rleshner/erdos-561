module

public import Erdos561.Gap2.Arith.Gap2CaseIITrigMultiArith2

public section

namespace Erdos561

private lemma bRB_35_7w12_core {w b bR bB GR GB x y T : ℕ}
    (h3b2 : 3 * b + 2 ≤ 2 * w) (hbRB : bR + bB ≤ b) (hG : b ≤ 6 * (GR + GB) + 1)
    (hx : 3 * x ≤ 2 * w + 1 + b) (hy : 5 * y ≤ 2 * w + 1 + b)
    (hE : 8 * w + 15 ≤ 6 * (x + y) + b)
    (hT : 12 * T + 15 ≤ 3 * w + 2 * b)
    (hR : BRBFailLin w bR 3 x y GR GB T)
    (hB : BRBFailLin w bB 5 y x GB GR T) : False := by
  rcases hR with ⟨hR1, hR2⟩ | ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2⟩ | ⟨hR1, hR2⟩ <;>
  rcases hB with ⟨hB1, hB2⟩ | ⟨hB1, hB2, hB3⟩ | ⟨hB1, hB2, hB3⟩ | ⟨hB1, hB2⟩ | ⟨hB1, hB2⟩ <;>
  linarith

/-- Stage 1 `h = 4`, `E_4 ≤ (7 * w + 3) / 12 - 1`, `s₀ ≥ 5` (`dR = 3, 5 ≤ dB`):
`w₀` achieves `tgt := (7 * w + 3) / 12 - (w + Gt - q_3) - bonus`. -/
lemma trig_s1_E_le_7w12_arith {w b bR bB dB GR GB Gt x y bonus : ℕ}
    (_hw3 : 3 ≤ w) (h3b2 : 3 * b + 2 ≤ 2 * w) (hbRB : bR + bB ≤ b) (hdB5 : 5 ≤ dB)
    (hbGt : b = 0 ∨ b ≤ 6 * Gt + 1) (hbG : b = 0 ∨ b ≤ 6 * (GR + GB) + 1)
    (hbon1 : 1 ≤ bonus) (hbon2 : 1 ≤ b → 2 ≤ bonus)
    (hx_lo : 2 ≤ x) (hy_lo : 2 ≤ y)
    (hx_hi : x ≤ (2 * w + 1 + b) / 3) (hy_hi : y ≤ (2 * w + 1 + b) / dB)
    (hE_gt : (w + Gt - (2 * w + 1 + b) / 3) + bonus < (x + y - 1 - w) + 1) :
    let tgt := (7 * w + 3) / 12 - (w + Gt - (2 * w + 1 + b) / 3) - bonus
    tgt = 0 ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < y + GB ∧ (2 * w + 1 - t + (bR - t)) / 3 < x + GR ∧
        tgt ≤ w + GR + GB - (2 * w + 1 - t + (bR - t)) / 3 - t) ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < x + GR ∧ (2 * w + 1 - t + (bB - t)) / dB < y + GB ∧
        tgt ≤ w + GR + GB - (2 * w + 1 - t + (bB - t)) / dB - t) := by
  intro tgt
  by_cases ht0 : tgt = 0
  · exact Or.inl ht0
  right
  set q3 := (2 * w + 1 + b) / 3
  set q5 := (2 * w + 1 + b) / 5
  have hy5 : y ≤ q5 := le_trans hy_hi (Nat.div_le_div_left hdB5 (by omega))
  have h3q_hi : 3 * q3 ≤ 2 * w + 1 + b := Nat.mul_div_le _ 3
  have h5q_hi : 5 * q5 ≤ 2 * w + 1 + b := Nat.mul_div_le _ 5
  have hb1 : 1 ≤ b := by
    by_contra h0; push Not at h0
    have hb0 : b = 0 := by omega
    subst hb0; simp only [add_zero] at hx_hi hy5 hE_gt h3q_hi h5q_hi; omega
  have hbon := hbon2 hb1
  have hGt : b ≤ 6 * Gt + 1 := hbGt.resolve_left (by omega)
  have hG : b ≤ 6 * (GR + GB) + 1 := hbG.resolve_left (by omega)
  have hE : 8 * w + 15 ≤ 6 * (x + y) + b := by dsimp only [q3] at hE_gt ⊢; omega
  have h12 : 12 * ((7 * w + 3) / 12) ≤ 7 * w + 3 := Nat.mul_div_le _ 12
  have hT : 12 * tgt + 15 ≤ 3 * w + 2 * b := by dsimp only [tgt, q3] at *; omega
  refine lift_bRB_div (by norm_num) (by norm_num) le_rfl hdB5 ?_
  refine smart_div_bRB_choice (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega) ?_
  intro hR hB
  exact bRB_35_7w12_core h3b2 hbRB hG (by omega) (by omega) hE hT
    (brbFail_to_lin (Nat.mul_div_le _ 3) hR) (brbFail_to_lin (Nat.mul_div_le _ 5) hB)

private lemma bRB_36_8w12_core {w b bR bB GR GB x y T : ℕ}
    (h3b2 : 3 * b + 2 ≤ 2 * w) (hbRB : bR + bB ≤ b) (hG : b ≤ 6 * (GR + GB) + 1)
    (hx : 3 * x ≤ 2 * w + 1 + b) (hy : 6 * y ≤ 2 * w + 1 + b)
    (hE : 8 * w + 15 ≤ 6 * (x + y) + b)
    (hT : 12 * T + 15 ≤ 4 * w + 2 * b)
    (hR : BRBFailLin w bR 3 x y GR GB T)
    (hB : BRBFailLin w bB 6 y x GB GR T) : False := by
  rcases hR with ⟨hR1, hR2⟩ | ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2⟩ | ⟨hR1, hR2⟩ <;>
  rcases hB with ⟨hB1, hB2⟩ | ⟨hB1, hB2, hB3⟩ | ⟨hB1, hB2, hB3⟩ | ⟨hB1, hB2⟩ | ⟨hB1, hB2⟩ <;>
  linarith

/-- Stage 1 `h' ≥ 5`, `E_{h'} ≤ (8 * w + 3) / 12 - 1`, `s₀ ≥ 6` (`dR + dB ≥ 9`):
`w₀` achieves `tgt := (8 * w + 3) / 12 - (w + Gt - q_3) - bonus`. -/
lemma trig_s1_E_le_8w12_arith {w b bR bB dR dB GR GB Gt x y bonus : ℕ}
    (_hw3 : 3 ≤ w) (h3b2 : 3 * b + 2 ≤ 2 * w) (hbRB : bR + bB ≤ b)
    (hdR3 : 3 ≤ dR) (hdB3 : 3 ≤ dB) (hd_sum : 9 ≤ dR + dB)
    (hbGt : b = 0 ∨ b ≤ 6 * Gt + 1) (hbG : b = 0 ∨ b ≤ 6 * (GR + GB) + 1)
    (hbon1 : 1 ≤ bonus) (hbon2 : 1 ≤ b → 2 ≤ bonus)
    (hx_lo : 2 ≤ x) (hy_lo : 2 ≤ y)
    (hx_hi : x ≤ (2 * w + 1 + b) / dR) (hy_hi : y ≤ (2 * w + 1 + b) / dB)
    (hE_gt : (w + Gt - (2 * w + 1 + b) / 3) + bonus < (x + y - 1 - w) + 1) :
    let tgt := (8 * w + 3) / 12 - (w + Gt - (2 * w + 1 + b) / 3) - bonus
    tgt = 0 ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < y + GB ∧ (2 * w + 1 - t + (bR - t)) / dR < x + GR ∧
        tgt ≤ w + GR + GB - (2 * w + 1 - t + (bR - t)) / dR - t) ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < x + GR ∧ (2 * w + 1 - t + (bB - t)) / dB < y + GB ∧
        tgt ≤ w + GR + GB - (2 * w + 1 - t + (bB - t)) / dB - t) := by
  intro tgt
  by_cases ht0 : tgt = 0
  · exact Or.inl ht0
  right
  set q3 := (2 * w + 1 + b) / 3
  have h3q_hi : 3 * q3 ≤ 2 * w + 1 + b := Nat.mul_div_le _ 3
  have hb1 : 1 ≤ b := by
    by_contra h0; push Not at h0
    have hb0 : b = 0 := by omega
    subst hb0; simp only [add_zero] at hx_hi hy_hi hE_gt h3q_hi
    have h4q : 4 * ((2 * w + 1) / 4) ≤ 2 * w + 1 := Nat.mul_div_le _ 4
    have h5q : 5 * ((2 * w + 1) / 5) ≤ 2 * w + 1 := Nat.mul_div_le _ 5
    have h6q : 6 * ((2 * w + 1) / 6) ≤ 2 * w + 1 := Nat.mul_div_le _ 6
    by_cases h1 : dR = 3
    · have := Nat.div_le_div_left (a := 2 * w + 1) (by omega : 6 ≤ dB) (by omega); rw [h1] at hx_hi; omega
    · by_cases h2 : dB = 3
      · have := Nat.div_le_div_left (a := 2 * w + 1) (by omega : 6 ≤ dR) (by omega); rw [h2] at hy_hi; omega
      · rcases (show 5 ≤ dR ∨ 5 ≤ dB by omega) with h5 | h5
        · have := Nat.div_le_div_left (a := 2 * w + 1) h5 (by omega)
          have := Nat.div_le_div_left (a := 2 * w + 1) (by omega : 4 ≤ dB) (by omega); omega
        · have := Nat.div_le_div_left (a := 2 * w + 1) (by omega : 4 ≤ dR) (by omega)
          have := Nat.div_le_div_left (a := 2 * w + 1) h5 (by omega); omega
  have hbon := hbon2 hb1
  have hGt : b ≤ 6 * Gt + 1 := hbGt.resolve_left (by omega)
  have hG : b ≤ 6 * (GR + GB) + 1 := hbG.resolve_left (by omega)
  have hE : 8 * w + 15 ≤ 6 * (x + y) + b := by dsimp only [q3] at hE_gt ⊢; omega
  have h12 : 12 * ((8 * w + 3) / 12) ≤ 8 * w + 3 := Nat.mul_div_le _ 12
  have hT : 12 * tgt + 15 ≤ 4 * w + 2 * b := by dsimp only [tgt, q3] at *; omega
  by_cases h1 : dR = 3
  · refine lift_bRB_div (by norm_num) (by norm_num) hdR3 (by omega : 6 ≤ dB) ?_
    refine smart_div_bRB_choice (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega) ?_
    intro hR hB
    have h6y : 6 * y ≤ 2 * w + 1 + b := by
      have := le_trans hy_hi (Nat.div_le_div_left (by omega : 6 ≤ dB) (by omega))
      have := Nat.mul_div_le (2 * w + 1 + b) 6; omega
    exact bRB_36_8w12_core h3b2 hbRB hG (by rw [h1] at hx_hi; omega) h6y hE hT
      (brbFail_to_lin (Nat.mul_div_le _ 3) hR) (brbFail_to_lin (Nat.mul_div_le _ 6) hB)
  · by_cases h2 : dB = 3
    · refine lift_bRB_div (by norm_num) (by norm_num) (by omega : 6 ≤ dR) hdB3 ?_
      have h6x : 6 * x ≤ 2 * w + 1 + b := by
        have := le_trans hx_hi (Nat.div_le_div_left (by omega : 6 ≤ dR) (by omega))
        have := Nat.mul_div_le (2 * w + 1 + b) 6; omega
      have hsw := smart_div_bRB_choice (w := w) (bR := bB) (bB := bR) (dR := 3) (dB := 6)
        (x := y) (y := x) (GR := GB) (GB := GR) (tgt := tgt)
        (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega) (fun hR hB =>
          bRB_36_8w12_core h3b2 (by omega) (by omega) (by rw [h2] at hy_hi; omega) h6x (by omega) hT
            (brbFail_to_lin (Nat.mul_div_le _ 3) hR) (brbFail_to_lin (Nat.mul_div_le _ 6) hB))
      rcases hsw with ⟨t, a1, a2, a3, a4⟩ | ⟨t, a1, a2, a3, a4⟩
      · exact Or.inr ⟨t, a1, a2, a3, by omega⟩
      · exact Or.inl ⟨t, a1, a2, a3, by omega⟩
    · exfalso
      rcases (show 5 ≤ dB ∨ 5 ≤ dR by omega) with h5 | h5
      · have h4x : 4 * x ≤ 2 * w + 1 + b := by
          have := le_trans hx_hi (Nat.div_le_div_left (by omega : 4 ≤ dR) (by omega))
          have := Nat.mul_div_le (2 * w + 1 + b) 4; omega
        have h5y : 5 * y ≤ 2 * w + 1 + b := by
          have := le_trans hy_hi (Nat.div_le_div_left h5 (by omega))
          have := Nat.mul_div_le (2 * w + 1 + b) 5; omega
        linarith only [h3b2, h4x, h5y, hE]
      · have h4y : 4 * y ≤ 2 * w + 1 + b := by
          have := le_trans hy_hi (Nat.div_le_div_left (by omega : 4 ≤ dB) (by omega))
          have := Nat.mul_div_le (2 * w + 1 + b) 4; omega
        have h5x : 5 * x ≤ 2 * w + 1 + b := by
          have := le_trans hx_hi (Nat.div_le_div_left h5 (by omega))
          have := Nat.mul_div_le (2 * w + 1 + b) 5; omega
        linarith only [h3b2, h4y, h5x, hE]

/-- Stage 1 `K₂ ≠ K_max` boundary & ZO surplus arithmetic (`3 * b < 2 * w₂`, `3 * b₂ + 2 ≤ 2 * w₂`). -/
lemma trig_s1_K2_bdry4_arith {w b w2 b2 Gt u v bonus : ℕ}
    (hw3 : 3 ≤ w) (h3b2 : 3 * b + 2 ≤ 2 * w) (hw2_lo : 3 * b < 2 * w2) (h3b2' : 3 * b2 + 2 ≤ 2 * w2)
    (hbGt : b = 0 ∨ b ≤ 6 * Gt + 1) (hu2 : 2 ≤ u) (hv2 : 2 ≤ v) (hs5 : 6 ≤ u + v)
    (hnotEE : ¬ (Even (u - 1) ∧ Even (v - 1)))
    (hbon1 : 1 ≤ bonus) (hbon2 : 1 ≤ b → 2 ≤ bonus) :
    ((2 * w + 1 + b) / (u + 1) + (2 * w + 1 + b) / (v + 1) - 1 - w) + 1 ≤
      (w + Gt - (2 * w + 1 + b) / 3) + (w2 - (2 * w2 + 1 + b2) / 5) + bonus := by
  have h3q : 3 * ((2 * w + 1 + b) / 3) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 3
  have h4q : 4 * ((2 * w + 1 + b) / 4) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 4
  have h5q : 5 * ((2 * w + 1 + b) / 5) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 5
  have h5q2 : 5 * ((2 * w2 + 1 + b2) / 5) ≤ 2 * w2 + 1 + b2 := Nat.mul_div_le _ 5
  have hsum : (2 * w + 1 + b) / (u + 1) + (2 * w + 1 + b) / (v + 1) ≤
      (2 * w + 1 + b) / 3 + (2 * w + 1 + b) / 5 := by
    by_cases h1 : u = 2
    · have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 5 ≤ v + 1) (by omega); rw [h1]; omega
    · by_cases h2 : v = 2
      · have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 5 ≤ u + 1) (by omega); rw [h2]; omega
      · have h4 : 4 ≤ u ∨ 4 ≤ v := by
          by_contra hno; push Not at hno
          exact hnotEE ⟨by rw [show u = 3 by omega]; decide, by rw [show v = 3 by omega]; decide⟩
        rcases h4 with h4 | h4
        · have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 5 ≤ u + 1) (by omega)
          have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 4 ≤ v + 1) (by omega); omega
        · have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 4 ≤ u + 1) (by omega)
          have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 5 ≤ v + 1) (by omega); omega
  rcases hbGt with rfl | hG
  · omega
  · by_cases hb0 : b = 0
    · subst hb0; omega
    · have := hbon2 (by omega); omega

lemma trig_s1_K2_bdry5_arith {w b w2 b2 Gt u v bonus : ℕ}
    (hw3 : 3 ≤ w) (h3b2 : 3 * b + 2 ≤ 2 * w) (hw2_lo : 3 * b < 2 * w2) (h3b2' : 3 * b2 + 2 ≤ 2 * w2)
    (hbGt : b = 0 ∨ b ≤ 6 * Gt + 1) (hu2 : 2 ≤ u) (hv2 : 2 ≤ v) (hs6 : 7 ≤ u + v)
    (hbon1 : 1 ≤ bonus) (hbon2 : 1 ≤ b → 2 ≤ bonus) :
    ((2 * w + 1 + b) / (u + 1) + (2 * w + 1 + b) / (v + 1) - 1 - w) + 1 ≤
      (w + Gt - (2 * w + 1 + b) / 3) + (w2 - (2 * w2 + 1 + b2) / 4) + bonus := by
  have h3q : 3 * ((2 * w + 1 + b) / 3) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 3
  have h4q : 4 * ((2 * w + 1 + b) / 4) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 4
  have h5q : 5 * ((2 * w + 1 + b) / 5) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 5
  have h6q : 6 * ((2 * w + 1 + b) / 6) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 6
  have h4q2 : 4 * ((2 * w2 + 1 + b2) / 4) ≤ 2 * w2 + 1 + b2 := Nat.mul_div_le _ 4
  have hsum : (2 * w + 1 + b) / (u + 1) + (2 * w + 1 + b) / (v + 1) ≤
      max ((2 * w + 1 + b) / 3 + (2 * w + 1 + b) / 6) ((2 * w + 1 + b) / 4 + (2 * w + 1 + b) / 5) := by
    by_cases h1 : u = 2
    · have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 6 ≤ v + 1) (by omega)
      rw [h1]; exact le_trans (by omega) (le_max_left ..)
    · by_cases h2 : v = 2
      · have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 6 ≤ u + 1) (by omega)
        rw [h2]; exact le_trans (by omega) (le_max_left ..)
      · rcases (show 4 ≤ u ∨ 4 ≤ v by omega) with h4 | h4
        · have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 5 ≤ u + 1) (by omega)
          have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 4 ≤ v + 1) (by omega)
          exact le_trans (by omega) (le_max_right ..)
        · have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 4 ≤ u + 1) (by omega)
          have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 5 ≤ v + 1) (by omega)
          exact le_trans (by omega) (le_max_right ..)
  rcases hbGt with rfl | hG
  · omega
  · by_cases hb0 : b = 0
    · subst hb0; omega
    · have := hbon2 (by omega); omega

lemma trig_s1_w4_trig_M3_arith {w b w2 b2 G4 u v bonus : ℕ}
    (hw3 : 3 ≤ w) (h3b2 : 3 * b + 2 ≤ 2 * w) (hw2_lo : 3 * b < 2 * w2) (h3b2' : 3 * b2 + 2 ≤ 2 * w2)
    (hbG4 : b = 0 ∨ b ≤ 6 * G4 + 1) (hu2 : 2 ≤ u) (hv2 : 2 ≤ v) (hs5 : 6 ≤ u + v)
    (hnotEE : ¬ (Even (u - 1) ∧ Even (v - 1)))
    (hbon1 : 1 ≤ bonus) (hbon2 : 1 ≤ b → 2 ≤ bonus) :
    ((2 * w + 1 + b) / (u + 1) + (2 * w + 1 + b) / (v + 1) - 1 - w) + 1 ≤
      (w - (2 * w + 1 + b) / 3) + (w2 + G4 - (2 * w2 + 1 + b2 / 2) / 3) + bonus := by
  have h3q : 3 * ((2 * w + 1 + b) / 3) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 3
  have h4q : 4 * ((2 * w + 1 + b) / 4) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 4
  have h5q : 5 * ((2 * w + 1 + b) / 5) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 5
  have h3q2 : 3 * ((2 * w2 + 1 + b2 / 2) / 3) ≤ 2 * w2 + 1 + b2 / 2 := Nat.mul_div_le _ 3
  have hsum : (2 * w + 1 + b) / (u + 1) + (2 * w + 1 + b) / (v + 1) ≤
      (2 * w + 1 + b) / 3 + (2 * w + 1 + b) / 5 := by
    by_cases h1 : u = 2
    · have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 5 ≤ v + 1) (by omega); rw [h1]; omega
    · by_cases h2 : v = 2
      · have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 5 ≤ u + 1) (by omega); rw [h2]; omega
      · have h4 : 4 ≤ u ∨ 4 ≤ v := by
          by_contra hno; push Not at hno
          exact hnotEE ⟨by rw [show u = 3 by omega]; decide, by rw [show v = 3 by omega]; decide⟩
        rcases h4 with h4 | h4
        · have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 5 ≤ u + 1) (by omega)
          have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 4 ≤ v + 1) (by omega); omega
        · have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 4 ≤ u + 1) (by omega)
          have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 5 ≤ v + 1) (by omega); omega
  rcases hbG4 with rfl | hG
  · omega
  · by_cases hb0 : b = 0
    · subst hb0; omega
    · have := hbon2 (by omega); omega

lemma trig_s1_h5_trig_Mge4_arith {w b w2 b2 G' M bonus : ℕ}
    (hw3 : 3 ≤ w) (hw2_3 : 3 ≤ w2) (h3b2 : 3 * b + 2 ≤ 2 * w) (hw2_lo : 3 * b < 2 * w2)
    (h3b2' : 3 * b2 + 2 ≤ 2 * w2) (hM1 : 1 ≤ M) (hM : M ≤ 2 * w - 2)
    (hbG' : b = 0 ∨ b ≤ 6 * G' + 1)
    (hbon1 : 1 ≤ bonus) (hbon2 : 1 ≤ b → 2 ≤ bonus) :
    (b - 1) / 2 + (Nat.log 2 M + 2) ≤
      (w - (2 * w + 1 + b) / 3) + (w2 + G' - (2 * w2 + 1 + b2 / 2) / 4) + bonus := by
  have hlog := nat_log2_add2_lin hw3 hM
  have h3q : 3 * ((2 * w + 1 + b) / 3) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 3
  have h4q2 : 4 * ((2 * w2 + 1 + b2 / 2) / 4) ≤ 2 * w2 + 1 + b2 / 2 := Nat.mul_div_le _ 4
  have hlog_sm : ∀ k, M < 2 ^ k → Nat.log 2 M + 1 ≤ k := fun k hk =>
    nat_log2_add_one_le (M := M) (k := k) hM1 hk
  have hb_bon : b = 0 ∨ (1 ≤ b ∧ b ≤ 6 * G' + 1 ∧ 2 ≤ bonus) := by
    rcases hbG' with rfl | hG
    · exact Or.inl rfl
    · by_cases hb0 : b = 0
      · exact Or.inl hb0
      · exact Or.inr ⟨by omega, hG, hbon2 (by omega)⟩
  rcases hb_bon with rfl | ⟨hb1, hG, hbon⟩
  · by_cases hw16 : 16 ≤ w
    · omega
    · by_cases hw9 : 9 ≤ w
      · have := hlog_sm 5 (by norm_num; omega); omega
      · by_cases hw5 : 5 ≤ w
        · have := hlog_sm 4 (by norm_num; omega); omega
        · have := hlog_sm 3 (by norm_num; omega); omega
  · by_cases hw16 : 16 ≤ w
    · omega
    · by_cases hw9 : 9 ≤ w
      · have := hlog_sm 5 (by norm_num; omega); omega
      · by_cases hw5 : 5 ≤ w
        · have := hlog_sm 4 (by norm_num; omega); omega
        · have := hlog_sm 3 (by norm_num; omega); omega

private lemma bRB_s1_gt_b5_c36 {w b bR bB GR GB Gmin x y T : ℕ}
    (h3b2 : 3 * b + 2 ≤ 2 * w) (hbRB : bR + bB ≤ b) (hG : b ≤ 6 * (GR + GB) + 1)
    (hGmin : Gmin ≤ GR + GB)
    (hx : 3 * x ≤ 2 * w + 1 + b) (hy : 6 * y ≤ 2 * w + 1 + b)
    (hE : w + 2 ≤ x + y)
    (hT : 3 * T + b ≤ w + 3 * Gmin + 1)
    (hR : BRBFailLin w bR 3 x y GR GB T)
    (hB : BRBFailLin w bB 6 y x GB GR T) : False := by
  rcases hR with ⟨hR1, hR2⟩ | ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2⟩ | ⟨hR1, hR2⟩ <;>
  rcases hB with ⟨hB1, hB2⟩ | ⟨hB1, hB2, hB3⟩ | ⟨hB1, hB2, hB3⟩ | ⟨hB1, hB2⟩ | ⟨hB1, hB2⟩ <;>
  linarith

private lemma bRB_s1_gt_b5_c45 {w b bR bB GR GB Gmin x y T : ℕ}
    (h3b2 : 3 * b + 2 ≤ 2 * w) (hbRB : bR + bB ≤ b) (hG : b ≤ 6 * (GR + GB) + 1)
    (hGmin : Gmin ≤ GR + GB)
    (hx : 4 * x ≤ 2 * w + 1 + b) (hy : 5 * y ≤ 2 * w + 1 + b)
    (hE : w + 2 ≤ x + y)
    (hT : 3 * T + b ≤ w + 3 * Gmin + 1)
    (hR : BRBFailLin w bR 4 x y GR GB T)
    (hB : BRBFailLin w bB 5 y x GB GR T) : False := by
  rcases hR with ⟨hR1, hR2⟩ | ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2⟩ | ⟨hR1, hR2⟩ <;>
  rcases hB with ⟨hB1, hB2⟩ | ⟨hB1, hB2, hB3⟩ | ⟨hB1, hB2, hB3⟩ | ⟨hB1, hB2⟩ | ⟨hB1, hB2⟩ <;>
  linarith

/-- For ANY bad layer `s₁ ≥ 6` (`dR + dB ≥ 9`, `w + 2 ≤ x + y`), `w₁` achieves `tgt := w + (b + 4) / 6 - q_3`! -/
lemma trig_s1_s1_ge6_surp_arith {w b bR bB dR dB GR GB x y : ℕ}
    (_hw3 : 3 ≤ w) (h3b2 : 3 * b + 2 ≤ 2 * w) (_hb1 : 1 ≤ b) (hbRB : bR + bB ≤ b)
    (hdR3 : 3 ≤ dR) (hdB3 : 3 ≤ dB) (hd_sum : 9 ≤ dR + dB)
    (hG : b ≤ 6 * (GR + GB) + 1)
    (hx_lo : 2 ≤ x) (hy_lo : 2 ≤ y)
    (hx_hi : x ≤ (2 * w + 1 + b) / dR) (hy_hi : y ≤ (2 * w + 1 + b) / dB)
    (hE : w + 2 ≤ x + y) :
    let tgt := w + (b + 4) / 6 - (2 * w + 1 + b) / 3
    (∃ t, t ≤ 2 * w + 1 ∧ t < y + GB ∧ (2 * w + 1 - t + (bR - t)) / dR < x + GR ∧
        tgt ≤ w + GR + GB - (2 * w + 1 - t + (bR - t)) / dR - t) ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < x + GR ∧ (2 * w + 1 - t + (bB - t)) / dB < y + GB ∧
        tgt ≤ w + GR + GB - (2 * w + 1 - t + (bB - t)) / dB - t) := by
  intro tgt
  set q3 := (2 * w + 1 + b) / 3
  set Gmin := (b + 4) / 6
  have h3q_lo : 2 * w + 1 + b ≤ 3 * q3 + 2 := by dsimp only [q3]; omega
  have hGmin : Gmin ≤ GR + GB := by dsimp only [Gmin]; omega
  have hT : 3 * tgt + b ≤ w + 3 * Gmin + 1 := by dsimp only [tgt, q3, Gmin] at *; omega
  by_cases h1 : dR = 3
  · refine lift_bRB_div (by norm_num) (by norm_num) hdR3 (by omega : 6 ≤ dB) ?_
    refine smart_div_bRB_choice (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega) ?_
    intro hR hB
    have h6y : 6 * y ≤ 2 * w + 1 + b := by
      have := le_trans hy_hi (Nat.div_le_div_left (by omega : 6 ≤ dB) (by omega))
      have := Nat.mul_div_le (2 * w + 1 + b) 6; omega
    exact bRB_s1_gt_b5_c36 h3b2 hbRB hG hGmin (by rw [h1] at hx_hi; omega) h6y hE hT
      (brbFail_to_lin (Nat.mul_div_le _ 3) hR) (brbFail_to_lin (Nat.mul_div_le _ 6) hB)
  · by_cases h2 : dB = 3
    · refine lift_bRB_div (by norm_num) (by norm_num) (by omega : 6 ≤ dR) hdB3 ?_
      have h6x : 6 * x ≤ 2 * w + 1 + b := by
        have := le_trans hx_hi (Nat.div_le_div_left (by omega : 6 ≤ dR) (by omega))
        have := Nat.mul_div_le (2 * w + 1 + b) 6; omega
      have hsw := smart_div_bRB_choice (w := w) (bR := bB) (bB := bR) (dR := 3) (dB := 6)
        (x := y) (y := x) (GR := GB) (GB := GR) (tgt := tgt)
        (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega) (fun hR hB =>
          bRB_s1_gt_b5_c36 h3b2 (by omega) (by omega) (by omega) (by rw [h2] at hy_hi; omega) h6x (by omega) hT
            (brbFail_to_lin (Nat.mul_div_le _ 3) hR) (brbFail_to_lin (Nat.mul_div_le _ 6) hB))
      rcases hsw with ⟨t, a1, a2, a3, a4⟩ | ⟨t, a1, a2, a3, a4⟩
      · exact Or.inr ⟨t, a1, a2, a3, by omega⟩
      · exact Or.inl ⟨t, a1, a2, a3, by omega⟩
    · rcases (show 5 ≤ dB ∨ 5 ≤ dR by omega) with h5 | h5
      · refine lift_bRB_div (by norm_num) (by norm_num) (by omega : 4 ≤ dR) h5 ?_
        refine smart_div_bRB_choice (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega) ?_
        intro hR hB
        have h4x : 4 * x ≤ 2 * w + 1 + b := by
          have := le_trans hx_hi (Nat.div_le_div_left (by omega : 4 ≤ dR) (by omega))
          have := Nat.mul_div_le (2 * w + 1 + b) 4; omega
        have h5y : 5 * y ≤ 2 * w + 1 + b := by
          have := le_trans hy_hi (Nat.div_le_div_left h5 (by omega))
          have := Nat.mul_div_le (2 * w + 1 + b) 5; omega
        exact bRB_s1_gt_b5_c45 h3b2 hbRB hG hGmin h4x h5y hE hT
          (brbFail_to_lin (Nat.mul_div_le _ 4) hR) (brbFail_to_lin (Nat.mul_div_le _ 5) hB)
      · refine lift_bRB_div (by norm_num) (by norm_num) h5 (by omega : 4 ≤ dB) ?_
        have h4y : 4 * y ≤ 2 * w + 1 + b := by
          have := le_trans hy_hi (Nat.div_le_div_left (by omega : 4 ≤ dB) (by omega))
          have := Nat.mul_div_le (2 * w + 1 + b) 4; omega
        have h5x : 5 * x ≤ 2 * w + 1 + b := by
          have := le_trans hx_hi (Nat.div_le_div_left h5 (by omega))
          have := Nat.mul_div_le (2 * w + 1 + b) 5; omega
        have hsw := smart_div_bRB_choice (w := w) (bR := bB) (bB := bR) (dR := 4) (dB := 5)
          (x := y) (y := x) (GR := GB) (GB := GR) (tgt := tgt)
          (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega) (fun hR hB =>
            bRB_s1_gt_b5_c45 h3b2 (by omega) (by omega) (by omega) h4y h5x (by omega) hT
              (brbFail_to_lin (Nat.mul_div_le _ 4) hR) (brbFail_to_lin (Nat.mul_div_le _ 5) hB))
        rcases hsw with ⟨t, a1, a2, a3, a4⟩ | ⟨t, a1, a2, a3, a4⟩
        · exact Or.inr ⟨t, a1, a2, a3, by omega⟩
        · exact Or.inl ⟨t, a1, a2, a3, by omega⟩

private lemma bRB_35_opt1_core {w b bR bB GR GB x y T : ℕ}
    (h3b2 : 3 * b + 2 ≤ 2 * w) (hbRB : bR + bB ≤ b) (hG : b ≤ 6 * (GR + GB) + 1)
    (hx : 3 * x ≤ 2 * w + 1 + b) (hy : 5 * y ≤ 2 * w + 1 + b)
    (hE : 8 * w + 14 ≤ 6 * (x + y))
    (hT : 3 * T + 6 ≤ w)
    (hR : BRBFailLin w bR 3 x y GR GB T)
    (hB : BRBFailLin w bB 5 y x GB GR T) : False := by
  rcases hR with ⟨hR1, hR2⟩ | ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2⟩ | ⟨hR1, hR2⟩ <;>
  rcases hB with ⟨hB1, hB2⟩ | ⟨hB1, hB2, hB3⟩ | ⟨hB1, hB2, hB3⟩ | ⟨hB1, hB2⟩ | ⟨hB1, hB2⟩ <;>
  linarith

/-- Stage 1 Option 1 closure (`M = 1, tau_{1,1}` skip `h_rem`) when `2 ∈ c.T` gives `S_2 ≥ (b + 4) / 6`,
`bRt + bBt ≤ b`, `S_3 = w + Gt - q_{3, bRt}`, `E_3 ≤ q_{3, bBt} - 1`,
and `M = 1, tau_{1,1}` skipping `s₀` failed (`S_3 + S_2 + bon < E_{s₀} + 1`). -/
lemma trig_s1_opt1_S2_arith {w b bRt bBt bR bB dB GR GB Gt x y bonus S_ex : ℕ}
    (_hw3 : 3 ≤ w) (h3b2 : 3 * b + 2 ≤ 2 * w) (_hb1 : 1 ≤ b)
    (hbRtBt : bRt + bBt ≤ b) (hbRB : bR + bB ≤ b) (hdB5 : 5 ≤ dB)
    (hGt : b ≤ 6 * Gt + 1) (hG : b ≤ 6 * (GR + GB) + 1) (hbon : 2 ≤ bonus)
    (hx_lo : 2 ≤ x) (hy_lo : 2 ≤ y)
    (hx_hi : x ≤ (2 * w + 1 + b) / 3) (hy_hi : y ≤ (2 * w + 1 + b) / dB)
    (hSex : (b + 4) / 6 ≤ S_ex)
    (hE_gt : (w + Gt - (2 * w + 1 + bRt) / 3) + S_ex + bonus < (x + y - 1 - w) + 1) :
    let S3 := w + Gt - (2 * w + 1 + bRt) / 3
    let E3m := (2 * w + 1 + bBt) / 3 - 1
    let tgt := E3m - S3 - S_ex - bonus
    tgt = 0 ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < y + GB ∧ (2 * w + 1 - t + (bR - t)) / 3 < x + GR ∧
        tgt ≤ w + GR + GB - (2 * w + 1 - t + (bR - t)) / 3 - t) ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < x + GR ∧ (2 * w + 1 - t + (bB - t)) / dB < y + GB ∧
        tgt ≤ w + GR + GB - (2 * w + 1 - t + (bB - t)) / dB - t) := by
  intro S3 E3m tgt
  by_cases ht0 : tgt = 0
  · exact Or.inl ht0
  right
  set q3 := (2 * w + 1 + b) / 3
  set q5 := (2 * w + 1 + b) / 5
  set qRt := (2 * w + 1 + bRt) / 3
  set qBt := (2 * w + 1 + bBt) / 3
  have hy5 : y ≤ q5 := le_trans hy_hi (Nat.div_le_div_left hdB5 (by omega))
  have h3q : 3 * q3 ≤ 2 * w + 1 + b := Nat.mul_div_le _ 3
  have h5q : 5 * q5 ≤ 2 * w + 1 + b := Nat.mul_div_le _ 5
  have hqRt : 3 * qRt ≤ 2 * w + 1 + bRt := Nat.mul_div_le _ 3
  have hqBt : 3 * qBt ≤ 2 * w + 1 + bBt := Nat.mul_div_le _ 3
  have hSex6 : b ≤ 6 * S_ex + 1 := by omega
  have hE : 8 * w + 14 ≤ 6 * (x + y) := by
    have hq_le : qRt ≤ q3 := Nat.div_le_div_right (by omega)
    have h1 : (w + Gt - q3) + S_ex + bonus < (x + y - 1 - w) + 1 :=
      lt_of_le_of_lt (by have := Nat.sub_le_sub_left hq_le (w + Gt); omega) hE_gt
    have hq3_le : q3 ≤ w + Gt := by omega
    have h1' : 2 * w + Gt + S_ex + bonus + 1 ≤ x + y + q3 := by omega
    linarith only [h1', h3q, hGt, hSex6, hbon]
  have hT : 3 * tgt + 6 ≤ w := by
    have hS3_eq : S3 = w + Gt - qRt := rfl
    have hE3_eq : E3m = qBt - 1 := rfl
    have hT_eq : tgt = E3m - S3 - S_ex - bonus := rfl
    clear hE_gt hSex hy_hi hx_hi hy5 h5q h3q
    omega
  refine lift_bRB_div (by norm_num) (by norm_num) le_rfl hdB5 ?_
  refine smart_div_bRB_choice (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega) ?_
  intro hR hB
  exact bRB_35_opt1_core h3b2 hbRB hG (by omega) (by omega) hE hT
    (brbFail_to_lin (Nat.mul_div_le _ 3) hR) (brbFail_to_lin (Nat.mul_div_le _ 5) hB)

private lemma bRB_35_opt1_s1_core {w b bR bB GR GB x y T : ℕ}
    (h3b2 : 3 * b + 2 ≤ 2 * w) (hbRB : bR + bB ≤ b) (hG : b ≤ 6 * (GR + GB) + 1)
    (hx : 3 * x ≤ 2 * w + 1 + b) (hy : 5 * y ≤ 2 * w + 1 + b)
    (hE : 8 * w + 15 ≤ 6 * (x + y) + b)
    (hT : 3 * T + 5 ≤ b)
    (hR : BRBFailLin w bR 3 x y GR GB T)
    (hB : BRBFailLin w bB 5 y x GB GR T) : False := by
  rcases hR with ⟨hR1, hR2⟩ | ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2⟩ | ⟨hR1, hR2⟩ <;>
  rcases hB with ⟨hB1, hB2⟩ | ⟨hB1, hB2, hB3⟩ | ⟨hB1, hB2, hB3⟩ | ⟨hB1, hB2⟩ | ⟨hB1, hB2⟩ <;>
  linarith

/-- Stage 1 Option 1 closure (`M = 1, tau_{1,1}` skip `h_rem`) when `s₁ ≥ 6` gives
`S_{s₁} ≥ w + (b + 4) / 6 - q_3`, for `bRt + bBt ≤ b`, `S_3 = w + Gt - q_{3, bRt}`, `E_3 ≤ q_{3, bBt} - 1`. -/
lemma trig_s1_opt1_s1_arith {w b bRt bBt bR bB dB GR GB Gt x y bonus : ℕ}
    (_hw3 : 3 ≤ w) (h3b2 : 3 * b + 2 ≤ 2 * w) (_hb1 : 1 ≤ b)
    (hbRtBt : bRt + bBt ≤ b) (hbRB : bR + bB ≤ b) (hdB5 : 5 ≤ dB)
    (hGt : b ≤ 6 * Gt + 1) (hG : b ≤ 6 * (GR + GB) + 1) (hbon : 2 ≤ bonus)
    (hx_lo : 2 ≤ x) (hy_lo : 2 ≤ y)
    (hx_hi : x ≤ (2 * w + 1 + b) / 3) (hy_hi : y ≤ (2 * w + 1 + b) / dB)
    (hE_gt : (w + Gt - (2 * w + 1 + bRt) / 3) + bonus < (x + y - 1 - w) + 1) :
    let S3 := w + Gt - (2 * w + 1 + bRt) / 3
    let E3m := (2 * w + 1 + bBt) / 3 - 1
    let S1 := w + (b + 4) / 6 - (2 * w + 1 + b) / 3
    let tgt := E3m - S3 - S1 - bonus
    tgt = 0 ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < y + GB ∧ (2 * w + 1 - t + (bR - t)) / 3 < x + GR ∧
        tgt ≤ w + GR + GB - (2 * w + 1 - t + (bR - t)) / 3 - t) ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < x + GR ∧ (2 * w + 1 - t + (bB - t)) / dB < y + GB ∧
        tgt ≤ w + GR + GB - (2 * w + 1 - t + (bB - t)) / dB - t) := by
  intro S3 E3m S1 tgt
  by_cases ht0 : tgt = 0
  · exact Or.inl ht0
  right
  set q3 := (2 * w + 1 + b) / 3
  set q5 := (2 * w + 1 + b) / 5
  set qRt := (2 * w + 1 + bRt) / 3
  set qBt := (2 * w + 1 + bBt) / 3
  have hy5 : y ≤ q5 := le_trans hy_hi (Nat.div_le_div_left hdB5 (by omega))
  have h3q : 3 * q3 ≤ 2 * w + 1 + b := Nat.mul_div_le _ 3
  have h5q : 5 * q5 ≤ 2 * w + 1 + b := Nat.mul_div_le _ 5
  have hqRt : 3 * qRt ≤ 2 * w + 1 + bRt := Nat.mul_div_le _ 3
  have hqBt : 3 * qBt ≤ 2 * w + 1 + bBt := Nat.mul_div_le _ 3
  have hE : 8 * w + 15 ≤ 6 * (x + y) + b := by
    have hq_le : qRt ≤ q3 := Nat.div_le_div_right (by omega)
    have h1 : (w + Gt - q3) + bonus < (x + y - 1 - w) + 1 :=
      lt_of_le_of_lt (by have := Nat.sub_le_sub_left hq_le (w + Gt); omega) hE_gt
    have hq3_le : q3 ≤ w + Gt := by omega
    have h1' : 2 * w + Gt + bonus + 1 ≤ x + y + q3 := by omega
    linarith only [h1', h3q, hGt, hbon]
  have hT : 3 * tgt + 5 ≤ b := by
    have hS3_eq : S3 = w + Gt - qRt := rfl
    have hE3_eq : E3m = qBt - 1 := rfl
    have hS1_eq : S1 = w + (b + 4) / 6 - q3 := rfl
    have hT_eq : tgt = E3m - S3 - S1 - bonus := rfl
    clear hE_gt hy_hi hx_hi hy5 h5q
    omega
  refine lift_bRB_div (by norm_num) (by norm_num) le_rfl hdB5 ?_
  refine smart_div_bRB_choice (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega) ?_
  intro hR hB
  exact bRB_35_opt1_s1_core h3b2 hbRB hG (by omega) (by omega) hE hT
    (brbFail_to_lin (Nat.mul_div_le _ 3) hR) (brbFail_to_lin (Nat.mul_div_le _ 5) hB)

private lemma bRB_35_opt1_half_core {w b bR bB GR GB x y T : ℕ}
    (h3b2 : 3 * b + 2 ≤ 2 * w) (hbRB : bR + bB ≤ b) (hG : b ≤ 6 * (GR + GB) + 1)
    (hx : 3 * x ≤ 2 * w + 1 + b) (hy : 5 * y ≤ 2 * w + 1 + b)
    (hE : 8 * w + 15 ≤ 6 * (x + y))
    (hT : 6 * T + 12 ≤ 2 * w + b)
    (hR : BRBFailLin w bR 3 x y GR GB T)
    (hB : BRBFailLin w bB 5 y x GB GR T) : False := by
  rcases hR with ⟨hR1, hR2⟩ | ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2⟩ | ⟨hR1, hR2⟩ <;>
  rcases hB with ⟨hB1, hB2⟩ | ⟨hB1, hB2, hB3⟩ | ⟨hB1, hB2, hB3⟩ | ⟨hB1, hB2⟩ | ⟨hB1, hB2⟩ <;>
  linarith

/-- Stage 1 Option 1 closure (`M = 1, tau_{1,1}` skip `h_rem`) when `s₁ ≥ 6` gives
`S_{s₁} ≥ w + (b + 4) / 6 - q_3` and `S_3 = w + Gt - q_{3, b/2}`, `E_3 ≤ w - 1`. -/
lemma trig_s1_opt1_s1_half_arith {w b bR bB dB GR GB Gt x y bonus : ℕ}
    (_hw3 : 3 ≤ w) (h3b2 : 3 * b + 2 ≤ 2 * w) (_hb1 : 1 ≤ b) (hbRB : bR + bB ≤ b) (hdB5 : 5 ≤ dB)
    (hGt : b ≤ 6 * Gt + 1) (hG : b ≤ 6 * (GR + GB) + 1) (hbon : 2 ≤ bonus)
    (hx_lo : 2 ≤ x) (hy_lo : 2 ≤ y)
    (hx_hi : x ≤ (2 * w + 1 + b) / 3) (hy_hi : y ≤ (2 * w + 1 + b) / dB)
    (hE_gt : (w + Gt - (2 * w + 1 + b / 2) / 3) + bonus < (x + y - 1 - w) + 1) :
    let S3 := w + Gt - (2 * w + 1 + b / 2) / 3
    let S1 := w + (b + 4) / 6 - (2 * w + 1 + b) / 3
    let tgt := (w - 1) - S3 - S1 - bonus
    tgt = 0 ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < y + GB ∧ (2 * w + 1 - t + (bR - t)) / 3 < x + GR ∧
        tgt ≤ w + GR + GB - (2 * w + 1 - t + (bR - t)) / 3 - t) ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < x + GR ∧ (2 * w + 1 - t + (bB - t)) / dB < y + GB ∧
        tgt ≤ w + GR + GB - (2 * w + 1 - t + (bB - t)) / dB - t) := by
  intro S3 S1 tgt
  by_cases ht0 : tgt = 0
  · exact Or.inl ht0
  right
  set q3 := (2 * w + 1 + b) / 3
  set q5 := (2 * w + 1 + b) / 5
  set qh := (2 * w + 1 + b / 2) / 3
  have hy5 : y ≤ q5 := le_trans hy_hi (Nat.div_le_div_left hdB5 (by omega))
  have h3q : 3 * q3 ≤ 2 * w + 1 + b := Nat.mul_div_le _ 3
  have h5q : 5 * q5 ≤ 2 * w + 1 + b := Nat.mul_div_le _ 5
  have hqh : 3 * qh ≤ 2 * w + 1 + b / 2 := Nat.mul_div_le _ 3
  have hE : 8 * w + 15 ≤ 6 * (x + y) := by
    have h2 : qh ≤ w + Gt := by omega
    have h3 : 2 * w + Gt + bonus + 1 ≤ x + y + qh := by omega
    have hb2 : 2 * (b / 2) ≤ b := Nat.mul_div_le _ 2
    linarith only [h3, hqh, hGt, hbon, hb2]
  have hT : 6 * tgt + 12 ≤ 2 * w + b := by
    have hS3_eq : S3 = w + Gt - qh := rfl
    have hS1_eq : S1 = w + (b + 4) / 6 - q3 := rfl
    have hT_eq : tgt = (w - 1) - S3 - S1 - bonus := rfl
    clear hE_gt hy_hi hx_hi hy5 h5q
    omega
  refine lift_bRB_div (by norm_num) (by norm_num) le_rfl hdB5 ?_
  refine smart_div_bRB_choice (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega) ?_
  intro hR hB
  exact bRB_35_opt1_half_core h3b2 hbRB hG (by omega) (by omega) hE hT
    (brbFail_to_lin (Nat.mul_div_le _ 3) hR) (brbFail_to_lin (Nat.mul_div_le _ 5) hB)

private lemma nat_log2_add1_lin16 {M w : ℕ} (hw3 : 3 ≤ w) (hM : M ≤ 2 * w - 2) :
    16 * (Nat.log 2 M + 1) ≤ w + 80 := by
  by_cases hM0 : M = 0
  · subst hM0; simp
  by_cases h8 : 8 ≤ Nat.log 2 M
  · have hpow := Nat.pow_log_le_self 2 hM0
    have haux : ∀ k, 8 ≤ k → 32 * (k + 1) ≤ 2 ^ k + 158 := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => norm_num
      | succ n hn ih =>
        have h2n : 256 ≤ 2 ^ n := by
          calc 256 = 2 ^ 8 := by norm_num
            _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
        rw [Nat.pow_succ]; omega
    have := haux (Nat.log 2 M) h8; omega
  · by_cases h3 : Nat.log 2 M ≤ 3
    · omega
    · have hpow := Nat.pow_log_le_self 2 hM0
      have hcases : Nat.log 2 M = 4 ∨ Nat.log 2 M = 5 ∨ Nat.log 2 M = 6 ∨ Nat.log 2 M = 7 := by omega
      rcases hcases with h | h | h | h <;> (rw [h] at hpow ⊢; norm_num at hpow; omega)

private lemma bRB_35_duelBC_core {w b bRt bR bB GR GB x y T : ℕ}
    (h3b2 : 3 * b + 2 ≤ 2 * w) (hbRt : bRt ≤ b) (hbRB : bR + bB ≤ b) (hG : b ≤ 6 * (GR + GB) + 1)
    (hx : 3 * x ≤ 2 * w + 1 + b) (hy : 5 * y ≤ 2 * w + 1 + b)
    (hE : 8 * w + 15 + b ≤ 6 * (x + y) + 2 * bRt)
    (hT : 54 * T ≤ 16 * w + 6 * bRt + 24)
    (hR : BRBFailLin w bR 3 x y GR GB T)
    (hB : BRBFailLin w bB 5 y x GB GR T) : False := by
  rcases hR with ⟨hR1, hR2⟩ | ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2⟩ | ⟨hR1, hR2⟩ <;>
  rcases hB with ⟨hB1, hB2⟩ | ⟨hB1, hB2, hB3⟩ | ⟨hB1, hB2, hB3⟩ | ⟨hB1, hB2⟩ | ⟨hB1, hB2⟩ <;>
  linarith

private lemma bRB_36_duelBC_core {w b bRt bR bB GR GB x y T : ℕ}
    (h3b2 : 3 * b + 2 ≤ 2 * w) (hbRt : bRt ≤ b) (hbRB : bR + bB ≤ b) (hG : b ≤ 6 * (GR + GB) + 1)
    (hx : 3 * x ≤ 2 * w + 1 + b) (hy : 6 * y ≤ 2 * w + 1 + b)
    (hE : 8 * w + 15 + b ≤ 6 * (x + y) + 2 * bRt)
    (hT : 864 * T ≤ 274 * w + 96 * bRt + 1440)
    (hR : BRBFailLin w bR 3 x y GR GB T)
    (hB : BRBFailLin w bB 6 y x GB GR T) : False := by
  rcases hR with ⟨hR1, hR2⟩ | ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2⟩ | ⟨hR1, hR2⟩ <;>
  rcases hB with ⟨hB1, hB2⟩ | ⟨hB1, hB2, hB3⟩ | ⟨hB1, hB2, hB3⟩ | ⟨hB1, hB2⟩ | ⟨hB1, hB2⟩ <;>
  linarith

private lemma bRB_35_duelY_core {w b bR bB GR GB x y T : ℕ}
    (h3b2 : 3 * b + 2 ≤ 2 * w) (hbRB : bR + bB ≤ b) (hG : b ≤ 6 * (GR + GB) + 1)
    (hx : 3 * x ≤ 2 * w + 1 + b) (hy : 5 * y ≤ 2 * w + 1 + b)
    (hE : 8 * w + 15 ≤ 6 * (x + y))
    (hT : 27 * T ≤ 11 * w + 12)
    (hR : BRBFailLin w bR 3 x y GR GB T)
    (hB : BRBFailLin w bB 5 y x GB GR T) : False := by
  rcases hR with ⟨hR1, hR2⟩ | ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2⟩ | ⟨hR1, hR2⟩ <;>
  rcases hB with ⟨hB1, hB2⟩ | ⟨hB1, hB2, hB3⟩ | ⟨hB1, hB2, hB3⟩ | ⟨hB1, hB2⟩ | ⟨hB1, hB2⟩ <;>
  linarith

private lemma duel_mul_max_le {k a b c d M : ℕ}
    (ha : k * a ≤ M) (hb : k * b ≤ M) (hc : k * c ≤ M) (hd : k * d ≤ M) :
    k * max (max a b) (max c d) ≤ M := by
  rcases max_choice (max a b) (max c d) with h | h <;> rw [h]
  · rcases max_choice a b with h2 | h2 <;> rw [h2] <;> assumption
  · rcases max_choice c d with h2 | h2 <;> rw [h2] <;> assumption

/-- Stage 1 2-way duel (`h_rem ∉ c.T, U = h_rem, V = 1`, zero `s₁`), Case 1:
`S_3 = w + Gt - (2*w + 1 + b/2)/3`, `E_3 ≤ w - 1` (covers `b_Rt ≤ b/2` OR `yt > q_{3, b_Bt}`). -/
lemma trig_s1_opt2_duel_half_arith {w b bR bB dB GR GB Gt x y bonus : ℕ}
    (_hw3 : 3 ≤ w) (h3b2 : 3 * b + 2 ≤ 2 * w) (_hb1 : 1 ≤ b) (hbRB : bR + bB ≤ b)
    (hdB5 : 5 ≤ dB) (hGt : b ≤ 6 * Gt + 1) (hG : b ≤ 6 * (GR + GB) + 1) (hbon : 2 ≤ bonus)
    (hx_lo : 2 ≤ x) (hy_lo : 2 ≤ y)
    (hx_hi : x ≤ (2 * w + 1 + b) / 3) (hy_hi : y ≤ (2 * w + 1 + b) / dB)
    (hE_gt : (w + Gt - (2 * w + 1 + b / 2) / 3) + bonus < (x + y - 1 - w) + 1) :
    let S3 := w + Gt - (2 * w + 1 + b / 2) / 3
    let E2m := (8 * w + 1) / 9 - 1
    let E3m := w - 1
    let sl := Nat.log 2 (dB - 1) + 1
    let t1 := sl - bonus
    let t2 := (E2m + sl - S3 - 2 * bonus + 1) / 2
    let t3 := (E3m + sl - S3 - 2 * bonus + 1) / 2
    let t4 := (E2m + E3m + sl - 2 * S3 - 3 * bonus + 2) / 3
    let tgt := max (max t1 t2) (max t3 t4)
    (∃ t, t ≤ 2 * w + 1 ∧ t < y + GB ∧ (2 * w + 1 - t + (bR - t)) / 3 < x + GR ∧
        tgt ≤ w + GR + GB - (2 * w + 1 - t + (bR - t)) / 3 - t) ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < x + GR ∧ (2 * w + 1 - t + (bB - t)) / dB < y + GB ∧
        tgt ≤ w + GR + GB - (2 * w + 1 - t + (bB - t)) / dB - t) := by
  intro S3 E2m E3m sl t1 t2 t3 t4 tgt
  set q3 := (2 * w + 1 + b) / 3
  set q5 := (2 * w + 1 + b) / 5
  set qh := (2 * w + 1 + b / 2) / 3
  have hy5 : y ≤ q5 := le_trans hy_hi (Nat.div_le_div_left hdB5 (by omega))
  have h3q : 3 * q3 ≤ 2 * w + 1 + b := Nat.mul_div_le _ 3
  have h5q : 5 * q5 ≤ 2 * w + 1 + b := Nat.mul_div_le _ 5
  have hqh : 3 * qh ≤ 2 * w + 1 + b / 2 := Nat.mul_div_le _ 3
  have hE : 8 * w + 15 ≤ 6 * (x + y) := by
    have h1 : (w + Gt - qh) + bonus < (x + y - 1 - w) + 1 := hE_gt
    have h2 : qh ≤ w + Gt := by omega
    have h3 : 2 * w + Gt + bonus < x + y + qh := by omega
    have hb2 : 2 * (b / 2) ≤ b := Nat.mul_div_le _ 2
    linarith only [h3, hqh, hGt, hbon, hb2]
  have hd5 : dB = 5 := by
    by_contra hne
    have h6y : 6 * y ≤ 2 * w + 1 + b := by
      have := le_trans hy_hi (Nat.div_le_div_left (by omega : 6 ≤ dB) (by omega))
      have := Nat.mul_div_le (2 * w + 1 + b) 6; omega
    linarith only [h3b2, hx_hi, h3q, h6y, hE]
  have hsl3 : sl = 3 := by dsimp only [sl]; rw [hd5]; decide
  have hE2 : 9 * E2m + 8 ≤ 8 * w := by
    have : 9 * ((8 * w + 1) / 9) ≤ 8 * w + 1 := Nat.mul_div_le _ 9
    dsimp only [E2m]; omega
  have hS3 : 6 * S3 + 6 ≥ 2 * w := by
    have h1 : S3 + qh = w + Gt := by dsimp only [S3]; omega
    have hb2 : 2 * (b / 2) ≤ b := Nat.mul_div_le _ 2
    omega
  have hbw : 4 * w + 30 ≤ 8 * b := by
    have h3x : 3 * x ≤ 2 * w + 1 + b := by linarith only [hx_hi, h3q]
    have h5y : 5 * y ≤ 2 * w + 1 + b := by linarith only [hy5, h5q]
    linarith only [h3x, h5y, hE]
  have ht1 : 27 * t1 ≤ 11 * w + 12 := by
    have : t1 = 3 - bonus := by dsimp only [t1]; rw [hsl3]
    omega
  have ht2 : 27 * t2 ≤ 11 * w + 12 := by
    have h2 : 2 * t2 ≤ E2m + sl - S3 - 2 * bonus + 1 := Nat.mul_div_le _ 2
    rw [hsl3] at h2; omega
  have ht3 : 27 * t3 ≤ 11 * w + 12 := by
    have h2 : 2 * t3 ≤ E3m + sl - S3 - 2 * bonus + 1 := Nat.mul_div_le _ 2
    rw [hsl3] at h2
    have hE3 : E3m = w - 1 := rfl
    omega
  have ht4 : 27 * t4 ≤ 11 * w + 12 := by
    have h3 : 3 * t4 ≤ E2m + E3m + sl - 2 * S3 - 3 * bonus + 2 := Nat.mul_div_le _ 3
    rw [hsl3] at h3
    have hE3 : E3m = w - 1 := rfl
    omega
  have hT : 27 * tgt ≤ 11 * w + 12 := duel_mul_max_le ht1 ht2 ht3 ht4
  rw [hd5]
  refine smart_div_bRB_choice (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega) ?_
  intro hR hB
  exact bRB_35_duelY_core h3b2 hbRB hG (by omega) (by omega) hE hT
    (brbFail_to_lin (Nat.mul_div_le _ 3) hR) (brbFail_to_lin (Nat.mul_div_le _ 5) hB)

/-- Stage 1 2-way duel (`h_rem ∉ c.T, U = h_rem, V = 1`, zero `s₁`), Case 2:
`bRt + bBt ≤ b`, `S_3 = w + Gt - (2*w + 1 + bRt)/3`, `E_3 ≤ (2*w + 1 + bBt)/3 - 1`. -/
lemma trig_s1_opt2_duel_bRB_arith {w b bRt bBt bR bB dB GR GB Gt x y bonus : ℕ}
    (hw3 : 3 ≤ w) (h3b2 : 3 * b + 2 ≤ 2 * w) (_hb1 : 1 ≤ b)
    (hbRtBt : bRt + bBt ≤ b) (hbRB : bR + bB ≤ b)
    (hdB5 : 5 ≤ dB) (hM : dB - 1 ≤ 2 * w - 2)
    (hGt : b ≤ 6 * Gt + 1) (hG : b ≤ 6 * (GR + GB) + 1) (hbon : 2 ≤ bonus)
    (hx_lo : 2 ≤ x) (hy_lo : 2 ≤ y)
    (hx_hi : x ≤ (2 * w + 1 + b) / 3) (hy_hi : y ≤ (2 * w + 1 + b) / dB)
    (hE_gt : (w + Gt - (2 * w + 1 + bRt) / 3) + bonus < (x + y - 1 - w) + 1) :
    let S3 := w + Gt - (2 * w + 1 + bRt) / 3
    let E2m := (8 * w + 1) / 9 - 1
    let E3m := (2 * w + 1 + bBt) / 3 - 1
    let sl := Nat.log 2 (dB - 1) + 1
    let t1 := sl - bonus
    let t2 := (E2m + sl - S3 - 2 * bonus + 1) / 2
    let t3 := (E3m + sl - S3 - 2 * bonus + 1) / 2
    let t4 := (E2m + E3m + sl - 2 * S3 - 3 * bonus + 2) / 3
    let tgt := max (max t1 t2) (max t3 t4)
    (∃ t, t ≤ 2 * w + 1 ∧ t < y + GB ∧ (2 * w + 1 - t + (bR - t)) / 3 < x + GR ∧
        tgt ≤ w + GR + GB - (2 * w + 1 - t + (bR - t)) / 3 - t) ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < x + GR ∧ (2 * w + 1 - t + (bB - t)) / dB < y + GB ∧
        tgt ≤ w + GR + GB - (2 * w + 1 - t + (bB - t)) / dB - t) := by
  intro S3 E2m E3m sl t1 t2 t3 t4 tgt
  set q3 := (2 * w + 1 + b) / 3
  set q5 := (2 * w + 1 + b) / 5
  set qRt := (2 * w + 1 + bRt) / 3
  set qBt := (2 * w + 1 + bBt) / 3
  have hy5 : y ≤ q5 := le_trans hy_hi (Nat.div_le_div_left hdB5 (by omega))
  have h3q : 3 * q3 ≤ 2 * w + 1 + b := Nat.mul_div_le _ 3
  have h5q : 5 * q5 ≤ 2 * w + 1 + b := Nat.mul_div_le _ 5
  have hqRt : 3 * qRt ≤ 2 * w + 1 + bRt := Nat.mul_div_le _ 3
  have hqBt : 3 * qBt ≤ 2 * w + 1 + bBt := Nat.mul_div_le _ 3
  have hsl16 : 16 * sl ≤ w + 80 := nat_log2_add1_lin16 hw3 hM
  have hE : 8 * w + 15 + b ≤ 6 * (x + y) + 2 * bRt := by
    have h1 : (w + Gt - qRt) + bonus < (x + y - 1 - w) + 1 := hE_gt
    have h2 : qRt ≤ w + Gt := by omega
    have h3 : 2 * w + Gt + bonus < x + y + qRt := by omega
    linarith only [h3, hqRt, hGt, hbon]
  have hE2 : 9 * E2m + 8 ≤ 8 * w := by
    have : 9 * ((8 * w + 1) / 9) ≤ 8 * w + 1 := Nat.mul_div_le _ 9
    dsimp only [E2m]; omega
  have hE3 : 3 * E3m + 2 ≤ 2 * w + bBt := by dsimp only [E3m]; omega
  have hS3 : 6 * S3 + 2 * bRt + 3 ≥ 2 * w + b := by
    have h1 : S3 + qRt = w + Gt := by dsimp only [S3]; omega
    omega
  have hbw : 8 * w + 59 ≤ 21 * b := by
    have h3x : 3 * x ≤ 2 * w + 1 + b := by linarith only [hx_hi, h3q]
    have h5y : 5 * y ≤ 2 * w + 1 + b := by linarith only [hy5, h5q]
    linarith only [h3x, h5y, hE, hbRtBt]
  by_cases hd5 : dB = 5
  · have hsl3 : sl = 3 := by dsimp only [sl]; rw [hd5]; decide
    have ht1 : 54 * t1 ≤ 16 * w + 6 * bRt + 24 := by
      have : t1 = 3 - bonus := by dsimp only [t1]; rw [hsl3]
      omega
    have ht2 : 54 * t2 ≤ 16 * w + 6 * bRt + 24 := by
      have h2 : 2 * t2 ≤ E2m + sl - S3 - 2 * bonus + 1 := Nat.mul_div_le _ 2
      rw [hsl3] at h2; omega
    have ht3 : 54 * t3 ≤ 16 * w + 6 * bRt + 24 := by
      have h2 : 2 * t3 ≤ E3m + sl - S3 - 2 * bonus + 1 := Nat.mul_div_le _ 2
      rw [hsl3] at h2; omega
    have ht4 : 54 * t4 ≤ 16 * w + 6 * bRt + 24 := by
      have h3 : 3 * t4 ≤ E2m + E3m + sl - 2 * S3 - 3 * bonus + 2 := Nat.mul_div_le _ 3
      rw [hsl3] at h3; omega
    have hT : 54 * tgt ≤ 16 * w + 6 * bRt + 24 := duel_mul_max_le ht1 ht2 ht3 ht4
    rw [hd5]
    refine smart_div_bRB_choice (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega) ?_
    intro hR hB
    exact bRB_35_duelBC_core h3b2 (by omega) hbRB hG (by omega) (by omega) hE hT
      (brbFail_to_lin (Nat.mul_div_le _ 3) hR) (brbFail_to_lin (Nat.mul_div_le _ 5) hB)
  · have hd6 : 6 ≤ dB := by omega
    have h6y : 6 * y ≤ 2 * w + 1 + b := by
      have := le_trans hy_hi (Nat.div_le_div_left hd6 (by omega))
      have := Nat.mul_div_le (2 * w + 1 + b) 6; omega
    have ht1 : 864 * t1 ≤ 274 * w + 96 * bRt + 1440 := by
      have : t1 ≤ sl - bonus := le_rfl
      omega
    have ht2 : 864 * t2 ≤ 274 * w + 96 * bRt + 1440 := by
      have h2 : 2 * t2 ≤ E2m + sl - S3 - 2 * bonus + 1 := Nat.mul_div_le _ 2
      omega
    have ht3 : 864 * t3 ≤ 274 * w + 96 * bRt + 1440 := by
      have h2 : 2 * t3 ≤ E3m + sl - S3 - 2 * bonus + 1 := Nat.mul_div_le _ 2
      omega
    have ht4 : 864 * t4 ≤ 274 * w + 96 * bRt + 1440 := by
      have h3 : 3 * t4 ≤ E2m + E3m + sl - 2 * S3 - 3 * bonus + 2 := Nat.mul_div_le _ 3
      omega
    have hT : 864 * tgt ≤ 274 * w + 96 * bRt + 1440 := duel_mul_max_le ht1 ht2 ht3 ht4
    refine lift_bRB_div (by norm_num) (by norm_num) le_rfl hd6 ?_
    refine smart_div_bRB_choice (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega) ?_
    intro hR hB
    exact bRB_36_duelBC_core h3b2 (by omega) hbRB hG (by omega) h6y hE hT
      (brbFail_to_lin (Nat.mul_div_le _ 3) hR) (brbFail_to_lin (Nat.mul_div_le _ 6) hB)

private lemma bRB_35_halfb_core {w b bR bB GR GB x y T : ℕ}
    (h3b2 : 3 * b + 2 ≤ 2 * w) (hbRB : bR + bB ≤ b) (hG : b ≤ 6 * (GR + GB) + 1)
    (hx : 3 * x ≤ 2 * w + 1 + b) (hy : 5 * y ≤ 2 * w + 1 + b)
    (hE : 8 * w + 15 ≤ 6 * (x + y) + b)
    (hT : 2 * T ≤ b)
    (hR : BRBFailLin w bR 3 x y GR GB T)
    (hB : BRBFailLin w bB 5 y x GB GR T) : False := by
  rcases hR with ⟨hR1, hR2⟩ | ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2⟩ | ⟨hR1, hR2⟩ <;>
  rcases hB with ⟨hB1, hB2⟩ | ⟨hB1, hB2, hB3⟩ | ⟨hB1, hB2, hB3⟩ | ⟨hB1, hB2⟩ | ⟨hB1, hB2⟩ <;>
  linarith

/-- For `s₀ ≥ 5` (`dR = 3, 5 ≤ dB`), if `w + Gt - q_3 + bonus < E_{s₀} + 1`, then `w₀` achieves `tgt := (b - 1) / 2`. -/
lemma trig_s1_s0_ge5_halfb_arith {w b bR bB dB GR GB Gt x y bonus : ℕ}
    (_hw3 : 3 ≤ w) (h3b2 : 3 * b + 2 ≤ 2 * w) (hbRB : bR + bB ≤ b) (hdB5 : 5 ≤ dB)
    (hbGt : b = 0 ∨ b ≤ 6 * Gt + 1) (hbG : b = 0 ∨ b ≤ 6 * (GR + GB) + 1)
    (hbon1 : 1 ≤ bonus) (hbon2 : 1 ≤ b → 2 ≤ bonus)
    (hx_lo : 2 ≤ x) (hy_lo : 2 ≤ y)
    (hx_hi : x ≤ (2 * w + 1 + b) / 3) (hy_hi : y ≤ (2 * w + 1 + b) / dB)
    (hE_gt : (w + Gt - (2 * w + 1 + b) / 3) + bonus < (x + y - 1 - w) + 1) :
    let tgt := (b - 1) / 2
    tgt = 0 ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < y + GB ∧ (2 * w + 1 - t + (bR - t)) / 3 < x + GR ∧
        tgt ≤ w + GR + GB - (2 * w + 1 - t + (bR - t)) / 3 - t) ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < x + GR ∧ (2 * w + 1 - t + (bB - t)) / dB < y + GB ∧
        tgt ≤ w + GR + GB - (2 * w + 1 - t + (bB - t)) / dB - t) := by
  intro tgt
  by_cases ht0 : tgt = 0
  · exact Or.inl ht0
  right
  set q3 := (2 * w + 1 + b) / 3
  set q5 := (2 * w + 1 + b) / 5
  have hy5 : y ≤ q5 := le_trans hy_hi (Nat.div_le_div_left hdB5 (by omega))
  have h3q : 3 * q3 ≤ 2 * w + 1 + b := Nat.mul_div_le _ 3
  have h5q : 5 * q5 ≤ 2 * w + 1 + b := Nat.mul_div_le _ 5
  have hb1 : 1 ≤ b := by
    by_contra h0; push Not at h0; have hb0 : b = 0 := by omega
    subst hb0; simp only [add_zero] at hx_hi hy5 hE_gt h3q h5q; omega
  have hbon := hbon2 hb1
  have hGt : b ≤ 6 * Gt + 1 := hbGt.resolve_left (by omega)
  have hG : b ≤ 6 * (GR + GB) + 1 := hbG.resolve_left (by omega)
  have hE : 8 * w + 15 ≤ 6 * (x + y) + b := by dsimp only [q3] at hE_gt ⊢; omega
  have hT : 2 * tgt ≤ b := by dsimp only [tgt]; omega
  refine lift_bRB_div (by norm_num) (by norm_num) le_rfl hdB5 ?_
  refine smart_div_bRB_choice (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega) ?_
  intro hR hB
  exact bRB_35_halfb_core h3b2 hbRB hG (by omega) (by omega) hE hT
    (brbFail_to_lin (Nat.mul_div_le _ 3) hR) (brbFail_to_lin (Nat.mul_div_le _ 5) hB)

end Erdos561
