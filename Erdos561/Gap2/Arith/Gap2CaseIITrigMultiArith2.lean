module

public import Erdos561.Gap2.Arith.Gap2CaseIITrigMultiArith

public section

namespace Erdos561

/-- Lift a `smart_div_bRB_choice` witness from `(dR, dB)` to any larger `(dR', dB')`. -/
lemma lift_bRB_div {w bR bB dR dB dR' dB' x y GR GB tgt : ℕ}
    (hdR : 3 ≤ dR) (hdB : 3 ≤ dB) (hR : dR ≤ dR') (hB : dB ≤ dB')
    (h : (∃ t, t ≤ 2 * w + 1 ∧ t < y + GB ∧ (2 * w + 1 - t + (bR - t)) / dR < x + GR ∧
          tgt ≤ w + GR + GB - (2 * w + 1 - t + (bR - t)) / dR - t) ∨
        (∃ t, t ≤ 2 * w + 1 ∧ t < x + GR ∧ (2 * w + 1 - t + (bB - t)) / dB < y + GB ∧
          tgt ≤ w + GR + GB - (2 * w + 1 - t + (bB - t)) / dB - t)) :
    (∃ t, t ≤ 2 * w + 1 ∧ t < y + GB ∧ (2 * w + 1 - t + (bR - t)) / dR' < x + GR ∧
        tgt ≤ w + GR + GB - (2 * w + 1 - t + (bR - t)) / dR' - t) ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < x + GR ∧ (2 * w + 1 - t + (bB - t)) / dB' < y + GB ∧
        tgt ≤ w + GR + GB - (2 * w + 1 - t + (bB - t)) / dB' - t) := by
  rcases h with ⟨t, h1, h2, h3, h4⟩ | ⟨t, h1, h2, h3, h4⟩
  · left
    have hdiv := Nat.div_le_div_left (a := 2 * w + 1 - t + (bR - t)) hR (by omega)
    exact ⟨t, h1, h2, by omega, by omega⟩
  · right
    have hdiv := Nat.div_le_div_left (a := 2 * w + 1 - t + (bB - t)) hB (by omega)
    exact ⟨t, h1, h2, by omega, by omega⟩

/-- Eliminate the quotient `q` from `BRBFail`, emitting 5 pure linear branches. -/
@[expose] def BRBFailLin (w b d x y Gx Gy T : ℕ) : Prop :=
  (2 * w + 1 + b < d * (x + Gx) ∧ d * (w + Gx + Gy + 1) ≤ d * T + 2 * w + 1 + b) ∨
  (2 * w + 1 < b + d * (x + Gx) ∧ d * (x + Gx) ≤ 2 * w + 1 + b ∧
    d * (x + Gx) + 2 * Gy < 2 * T + b + 1 + 2 * x) ∨
  (2 * w + 1 < b + d * (x + Gx) ∧ d * (x + Gx) ≤ 2 * w + 1 + b ∧
    d * (x + Gx) + 2 * (y + Gy) ≤ 2 * w + 3 + b) ∨
  (b + d * (x + Gx) ≤ 2 * w + 1 ∧ d * (x + Gx) + (y + Gy) ≤ 2 * w + 2) ∨
  (b + d * (x + Gx) ≤ 2 * w + 1 ∧ d * (x + Gx) + Gy < T + w + 1 + x)

lemma brbFail_to_lin {w b d x y Gx Gy T q : ℕ}
    (hdq : d * q ≤ 2 * w + 1 + b) (h : BRBFail w b d x y Gx Gy T q) :
    BRBFailLin w b d x y Gx Gy T := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3 | h3⟩ | ⟨h1, h2 | h2⟩
  · left; refine ⟨h1, ?_⟩
    have hmul : d * (w + Gx + Gy + 1) ≤ d * (T + q) := Nat.mul_le_mul_left d h2
    linarith only [hmul, hdq]
  · exact Or.inr (Or.inl ⟨h1, h2, h3⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2⟩)))

/-- Linear upper bound on `Nat.log 2 M + 2` for `M ≤ 2 * w - 2`: `8 * (Nat.log 2 M + 2) ≤ w + 39`. -/
lemma nat_log2_add2_lin {M w : ℕ} (hw3 : 3 ≤ w) (hM : M ≤ 2 * w - 2) :
    8 * (Nat.log 2 M + 2) ≤ w + 39 := by
  by_cases hM0 : M = 0
  · subst hM0; simp
  by_cases h7 : 7 ≤ Nat.log 2 M
  · have hpow := Nat.pow_log_le_self 2 hM0
    have haux : ∀ k, 7 ≤ k → 16 * (k + 2) ≤ 2 ^ k + 76 := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => norm_num
      | succ n hn ih =>
        have h2n : 128 ≤ 2 ^ n := by
          calc 128 = 2 ^ 7 := by norm_num
            _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
        rw [Nat.pow_succ]; omega
    have := haux (Nat.log 2 M) h7; omega
  · by_cases h5 : Nat.log 2 M ≤ 2
    · omega
    · have hpow := Nat.pow_log_le_self 2 hM0
      have hcases : Nat.log 2 M = 3 ∨ Nat.log 2 M = 4 ∨ Nat.log 2 M = 5 ∨ Nat.log 2 M = 6 := by omega
      rcases hcases with h | h | h | h <;> (rw [h] at hpow ⊢; norm_num at hpow; omega)

/-! ### Stage 1 (`h_trig = 3`, `w_trig = (2, 2)`) Arithmetic -/

/-- Stage 1 `6 ≤ s₀, q_3 < yt`: `E_{s₀} + 1 ≤ (w + G - q_{3,half}) + bonus`. -/
lemma trig_htrig3_s0_ge6_ytgt_arith {w b G u v bonus : ℕ}
    (hw3 : 3 ≤ w) (h3b2 : 3 * b + 2 ≤ 2 * w) (h3b3 : b % 2 = 1 → 3 * b + 3 ≤ 2 * w)
    (hbG : b = 0 ∨ b ≤ 6 * G + 1) (hu2 : 2 ≤ u) (hv2 : 2 ≤ v) (hs6 : 7 ≤ u + v)
    (hbon1 : 1 ≤ bonus) (hbon2 : 1 ≤ b → 2 ≤ bonus) :
    ((2 * w + 1 + b) / (u + 1) + (2 * w + 1 + b) / (v + 1) - 1 - w) + 1 ≤
      (w + G - (2 * w + 1 + b / 2) / 3) + bonus := by
  have h3q : 3 * ((2 * w + 1 + b) / 3) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 3
  have h3h : 3 * ((2 * w + 1 + b / 2) / 3) ≤ 2 * w + 1 + b / 2 := Nat.mul_div_le _ 3
  have h4q : 4 * ((2 * w + 1 + b) / 4) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 4
  have h5q : 5 * ((2 * w + 1 + b) / 5) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 5
  have h6q : 6 * ((2 * w + 1 + b) / 6) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 6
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
  rcases hbG with rfl | hG
  · omega
  · by_cases hb0 : b = 0
    · subst hb0; omega
    · have hbon := hbon2 (by omega)
      by_cases hodd : b % 2 = 1
      · have := h3b3 hodd; omega
      · omega

/-- Stage 1 `s₀ = 5, h_rem = 4`: `E_5 + 1 ≤ (w + G - q_3) + (w - q_5) + bonus`. -/
lemma trig_htrig3_S4_wsubq5_arith {w b G u v bonus : ℕ}
    (hw3 : 3 ≤ w) (h3b2 : 3 * b + 2 ≤ 2 * w)
    (hbG : b = 0 ∨ b ≤ 6 * G + 1) (hu2 : 2 ≤ u) (hv2 : 2 ≤ v) (hs5 : 6 ≤ u + v)
    (hnotEE : ¬ (Even (u - 1) ∧ Even (v - 1)))
    (hbon1 : 1 ≤ bonus) (hbon2 : 1 ≤ b → 2 ≤ bonus) :
    ((2 * w + 1 + b) / (u + 1) + (2 * w + 1 + b) / (v + 1) - 1 - w) + 1 ≤
      (w + G - (2 * w + 1 + b) / 3) + (w - (2 * w + 1 + b) / 5) + bonus := by
  have h3q : 3 * ((2 * w + 1 + b) / 3) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 3
  have h4q : 4 * ((2 * w + 1 + b) / 4) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 4
  have h5q : 5 * ((2 * w + 1 + b) / 5) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 5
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
  rcases hbG with rfl | hG
  · omega
  · by_cases hb0 : b = 0
    · subst hb0; omega
    · have hbon := hbon2 (by omega); omega

/-- Stage 1 `h_rem ≥ 5, s₀ ≥ 6`: `E_{s₀} + 1 ≤ (w + G - q_3) + (w - q_6) + bonus`. -/
lemma trig_htrig3_s0_ge6_Shr_arith {w b G u v bonus : ℕ}
    (hw3 : 3 ≤ w) (h3b2 : 3 * b + 2 ≤ 2 * w)
    (hbG : b = 0 ∨ b ≤ 6 * G + 1) (hu2 : 2 ≤ u) (hv2 : 2 ≤ v) (hs6 : 7 ≤ u + v)
    (hbon1 : 1 ≤ bonus) (hbon2 : 1 ≤ b → 2 ≤ bonus) :
    ((2 * w + 1 + b) / (u + 1) + (2 * w + 1 + b) / (v + 1) - 1 - w) + 1 ≤
      (w + G - (2 * w + 1 + b) / 3) + (w - (2 * w + 1 + b) / 6) + bonus := by
  have h3q : 3 * ((2 * w + 1 + b) / 3) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 3
  have h4q : 4 * ((2 * w + 1 + b) / 4) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 4
  have h5q : 5 * ((2 * w + 1 + b) / 5) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 5
  have h6q : 6 * ((2 * w + 1 + b) / 6) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 6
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
  rcases hbG with rfl | hG
  · omega
  · by_cases hb0 : b = 0
    · subst hb0; omega
    · have hbon := hbon2 (by omega); omega

private lemma bRB_35_q5_core {w b bR bB GR GB x y T : ℕ}
    (h3b2 : 3 * b + 2 ≤ 2 * w) (hbRB : bR + bB ≤ b) (hG : b ≤ 6 * (GR + GB) + 1)
    (hx : 3 * x ≤ 2 * w + 1 + b) (hy : 5 * y ≤ 2 * w + 1 + b)
    (hE : 8 * w + 15 ≤ 6 * (x + y) + b)
    (hT : 30 * T + 39 ≤ 2 * w + 11 * b)
    (hR : BRBFailLin w bR 3 x y GR GB T)
    (hB : BRBFailLin w bB 5 y x GB GR T) : False := by
  rcases hR with ⟨hR1, hR2⟩ | ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2⟩ | ⟨hR1, hR2⟩ <;>
  rcases hB with ⟨hB1, hB2⟩ | ⟨hB1, hB2, hB3⟩ | ⟨hB1, hB2, hB3⟩ | ⟨hB1, hB2⟩ | ⟨hB1, hB2⟩ <;>
  linarith

/-- Stage 1 `h_rem = 4, E_4 ≤ q_5 - 1, s₀ ≥ 5`: `w₀` (`dR = 3, 5 ≤ dB`, or swapped) achieves
`tgt := q_5 - (w + Gt - q_3) - bonus` whenever `(w + Gt - q_3) + bonus < E_{s₀} + 1`. -/
lemma trig_htrig3_E4_le_q5_arith {w b bR bB dB GR GB Gt x y bonus : ℕ}
    (_hw3 : 3 ≤ w) (h3b2 : 3 * b + 2 ≤ 2 * w) (hbRB : bR + bB ≤ b) (hdB5 : 5 ≤ dB)
    (hbGt : b = 0 ∨ b ≤ 6 * Gt + 1) (hbG : b = 0 ∨ b ≤ 6 * (GR + GB) + 1)
    (hbon1 : 1 ≤ bonus) (hbon2 : 1 ≤ b → 2 ≤ bonus)
    (hx_lo : 2 ≤ x) (hy_lo : 2 ≤ y)
    (hx_hi : x ≤ (2 * w + 1 + b) / 3) (hy_hi : y ≤ (2 * w + 1 + b) / dB)
    (hE_gt : (w + Gt - (2 * w + 1 + b) / 3) + bonus < (x + y - 1 - w) + 1) :
    let tgt := (2 * w + 1 + b) / 5 - (w + Gt - (2 * w + 1 + b) / 3) - bonus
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
  have hT : 30 * tgt + 39 ≤ 2 * w + 11 * b := by dsimp only [tgt, q3, q5] at *; omega
  refine lift_bRB_div (by norm_num) (by norm_num) le_rfl hdB5 ?_
  refine smart_div_bRB_choice (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega) ?_
  intro hR hB
  exact bRB_35_q5_core h3b2 hbRB hG (by omega) (by omega) hE hT
    (brbFail_to_lin (Nat.mul_div_le _ 3) hR) (brbFail_to_lin (Nat.mul_div_le _ 5) hB)

private lemma bRB_s0ge5_c35 {w b bR bB GR GB x y T : ℕ}
    (h3b2 : 3 * b + 2 ≤ 2 * w) (hbRB : bR + bB ≤ b) (hG : b ≤ 6 * (GR + GB) + 1)
    (hx : 3 * x ≤ 2 * w + 1 + b) (hy : 5 * y ≤ 2 * w + 1 + b)
    (hE : 8 * w + 15 ≤ 6 * (x + y) + b)
    (hbw : 2 * w + 15 ≤ 5 * b)
    (hT : 24 * T + 5 * w ≤ 20 * b + 65)
    (hR : BRBFailLin w bR 3 x y GR GB T)
    (hB : BRBFailLin w bB 5 y x GB GR T) : False := by
  rcases hR with ⟨hR1, hR2⟩ | ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2⟩ | ⟨hR1, hR2⟩ <;>
  rcases hB with ⟨hB1, hB2⟩ | ⟨hB1, hB2, hB3⟩ | ⟨hB1, hB2, hB3⟩ | ⟨hB1, hB2⟩ | ⟨hB1, hB2⟩ <;>
  linarith

private lemma bRB_s0ge5_c45 {w b x y : ℕ}
    (h3b2 : 3 * b + 2 ≤ 2 * w)
    (hx : 4 * x ≤ 2 * w + 1 + b) (hy : 5 * y ≤ 2 * w + 1 + b)
    (hE : 8 * w + 15 ≤ 6 * (x + y) + b) : False := by
  linarith

/-- Stage 1 `5 ≤ s₀ < h_rem, s₁ ≥ 6`: `M = s₀ - 1`, `topTau = s₀`, skip `s = s₁` (`E_{s₁} ≤ (b - 1) / 2`).
Achieves `tgt := (b - 1) / 2 + (Nat.log 2 M + 2) - (w - q_3) - bonus` via `smart_div_bRB_choice` on `w_{s₀}`. -/
lemma trig_htrig3_s0_ge5_skip_s1_arith {w b bR bB dR dB M GR GB Gt x y bonus : ℕ}
    (hw3 : 3 ≤ w) (h3b2 : 3 * b + 2 ≤ 2 * w) (hbRB : bR + bB ≤ b)
    (hdR3 : 3 ≤ dR) (hdB3 : 3 ≤ dB) (hd_sum : 8 ≤ dR + dB)
    (_hnot44 : ¬ (dR = 4 ∧ dB = 4)) (hM : M ≤ 2 * w - 2)
    (hbGt : b = 0 ∨ b ≤ 6 * Gt + 1) (hbG : b = 0 ∨ b ≤ 6 * (GR + GB) + 1)
    (hbon1 : 1 ≤ bonus) (hbon2 : 1 ≤ b → 2 ≤ bonus)
    (hx_lo : 2 ≤ x) (hy_lo : 2 ≤ y)
    (hx_hi : x ≤ (2 * w + 1 + b) / dR) (hy_hi : y ≤ (2 * w + 1 + b) / dB)
    (hE_gt : (w + Gt - (2 * w + 1 + b) / 3) + bonus < (x + y - 1 - w) + 1)
    (hb_gt : (w - (2 * w + 1 + b) / 3) + bonus < (b - 1) / 2) :
    let tgt := (b - 1) / 2 + (Nat.log 2 M + 2) - (w - (2 * w + 1 + b) / 3) - bonus
    (∃ t, t ≤ 2 * w + 1 ∧ t < y + GB ∧ (2 * w + 1 - t + (bR - t)) / dR < x + GR ∧
        tgt ≤ w + GR + GB - (2 * w + 1 - t + (bR - t)) / dR - t) ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < x + GR ∧ (2 * w + 1 - t + (bB - t)) / dB < y + GB ∧
        tgt ≤ w + GR + GB - (2 * w + 1 - t + (bB - t)) / dB - t) := by
  intro tgt
  set q3 := (2 * w + 1 + b) / 3
  have h3q_hi : 3 * q3 ≤ 2 * w + 1 + b := Nat.mul_div_le _ 3
  have hb1 : 1 ≤ b := by omega
  have hbon := hbon2 hb1
  have hGt : b ≤ 6 * Gt + 1 := hbGt.resolve_left (by omega)
  have hG : b ≤ 6 * (GR + GB) + 1 := hbG.resolve_left (by omega)
  have hlog := nat_log2_add2_lin hw3 hM
  have hE : 8 * w + 15 ≤ 6 * (x + y) + b := by dsimp only [q3] at hE_gt ⊢; omega
  have hbw : 2 * w + 15 ≤ 5 * b := by dsimp only [q3] at hb_gt ⊢; omega
  have hT : 24 * tgt + 5 * w ≤ 20 * b + 65 := by dsimp only [tgt, q3] at *; omega
  by_cases h1 : dR = 3
  · refine lift_bRB_div (by norm_num) (by norm_num) hdR3 (by omega : 5 ≤ dB) ?_
    refine smart_div_bRB_choice (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega) ?_
    intro hR hB
    have h5y : 5 * y ≤ 2 * w + 1 + b := by
      have := le_trans hy_hi (Nat.div_le_div_left (by omega : 5 ≤ dB) (by omega))
      have := Nat.mul_div_le (2 * w + 1 + b) 5; omega
    exact bRB_s0ge5_c35 h3b2 hbRB hG (by rw [h1] at hx_hi; omega) h5y hE hbw hT
      (brbFail_to_lin (Nat.mul_div_le _ 3) hR) (brbFail_to_lin (Nat.mul_div_le _ 5) hB)
  · by_cases h2 : dB = 3
    · refine lift_bRB_div (by norm_num) (by norm_num) (by omega : 5 ≤ dR) hdB3 ?_
      have h5x : 5 * x ≤ 2 * w + 1 + b := by
        have := le_trans hx_hi (Nat.div_le_div_left (by omega : 5 ≤ dR) (by omega))
        have := Nat.mul_div_le (2 * w + 1 + b) 5; omega
      have hsw := smart_div_bRB_choice (w := w) (bR := bB) (bB := bR) (dR := 3) (dB := 5)
        (x := y) (y := x) (GR := GB) (GB := GR) (tgt := tgt)
        (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega) (fun hR hB =>
          bRB_s0ge5_c35 h3b2 (by omega) (by omega) (by rw [h2] at hy_hi; omega) h5x (by omega) hbw hT
            (brbFail_to_lin (Nat.mul_div_le _ 3) hR) (brbFail_to_lin (Nat.mul_div_le _ 5) hB))
      rcases hsw with ⟨t, a1, a2, a3, a4⟩ | ⟨t, a1, a2, a3, a4⟩
      · exact Or.inr ⟨t, a1, a2, a3, by omega⟩
      · exact Or.inl ⟨t, a1, a2, a3, by omega⟩
    · rcases (show 5 ≤ dB ∨ 5 ≤ dR by omega) with h5 | h5
      · refine lift_bRB_div (by norm_num) (by norm_num) (by omega : 4 ≤ dR) h5 ?_
        refine smart_div_bRB_choice (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega) ?_
        intro _ _
        have h4x : 4 * x ≤ 2 * w + 1 + b := by
          have := le_trans hx_hi (Nat.div_le_div_left (by omega : 4 ≤ dR) (by omega))
          have := Nat.mul_div_le (2 * w + 1 + b) 4; omega
        have h5y : 5 * y ≤ 2 * w + 1 + b := by
          have := le_trans hy_hi (Nat.div_le_div_left h5 (by omega))
          have := Nat.mul_div_le (2 * w + 1 + b) 5; omega
        exact bRB_s0ge5_c45 h3b2 h4x h5y hE
      · refine lift_bRB_div (by norm_num) (by norm_num) h5 (by omega : 4 ≤ dB) ?_
        have h4y : 4 * y ≤ 2 * w + 1 + b := by
          have := le_trans hy_hi (Nat.div_le_div_left (by omega : 4 ≤ dB) (by omega))
          have := Nat.mul_div_le (2 * w + 1 + b) 4; omega
        have h5x : 5 * x ≤ 2 * w + 1 + b := by
          have := le_trans hx_hi (Nat.div_le_div_left h5 (by omega))
          have := Nat.mul_div_le (2 * w + 1 + b) 5; omega
        exact False.elim (bRB_s0ge5_c45 h3b2 h4y h5x (by omega))

private lemma bRB_s6_q4_c36 {w b bR bB GR GB x y T : ℕ}
    (h3b2 : 3 * b + 2 ≤ 2 * w) (hbRB : bR + bB ≤ b) (hG : b ≤ 6 * (GR + GB) + 1)
    (hx : 3 * x ≤ 2 * w + 1 + b) (hy : 6 * y ≤ 2 * w + 1 + b)
    (hE : 8 * w + 15 ≤ 6 * (x + y) + b)
    (hT : 12 * T + 15 ≤ 2 * w + 5 * b)
    (hR : BRBFailLin w bR 3 x y GR GB T)
    (hB : BRBFailLin w bB 6 y x GB GR T) : False := by
  rcases hR with ⟨hR1, hR2⟩ | ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2⟩ | ⟨hR1, hR2⟩ <;>
  rcases hB with ⟨hB1, hB2⟩ | ⟨hB1, hB2, hB3⟩ | ⟨hB1, hB2, hB3⟩ | ⟨hB1, hB2⟩ | ⟨hB1, hB2⟩ <;>
  linarith

/-- Stage 1 `h_rem ≥ 5, s₀ ≥ 6, E_{h_rem} ≤ q_4 - 1`: `trig_close_M1_tau11_skip` at `s = h_rem`,
carrying `S_3 = w + Gt - q_3` and `S_{s₀}(bRB)`. Achieves `tgt := q_4 - (w + Gt - q_3) - bonus`. -/
lemma trig_htrig3_hremge5_q4_arith {w b bR bB dR dB GR GB Gt x y bonus : ℕ}
    (_hw3 : 3 ≤ w) (h3b2 : 3 * b + 2 ≤ 2 * w) (hbRB : bR + bB ≤ b)
    (hdR3 : 3 ≤ dR) (hdB3 : 3 ≤ dB) (hd_sum : 9 ≤ dR + dB)
    (hbGt : b = 0 ∨ b ≤ 6 * Gt + 1) (hbG : b = 0 ∨ b ≤ 6 * (GR + GB) + 1)
    (hbon1 : 1 ≤ bonus) (hbon2 : 1 ≤ b → 2 ≤ bonus)
    (hx_lo : 2 ≤ x) (hy_lo : 2 ≤ y)
    (hx_hi : x ≤ (2 * w + 1 + b) / dR) (hy_hi : y ≤ (2 * w + 1 + b) / dB)
    (hE_gt : (w + Gt - (2 * w + 1 + b) / 3) + bonus < (x + y - 1 - w) + 1) :
    let tgt := (2 * w + 1 + b) / 4 - (w + Gt - (2 * w + 1 + b) / 3) - bonus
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
  set q4 := (2 * w + 1 + b) / 4
  have h3q_hi : 3 * q3 ≤ 2 * w + 1 + b := Nat.mul_div_le _ 3
  have h4q_hi : 4 * q4 ≤ 2 * w + 1 + b := Nat.mul_div_le _ 4
  have hb1 : 1 ≤ b := by
    by_contra h0; push Not at h0
    have hb0 : b = 0 := by omega
    subst hb0; simp only [add_zero] at hx_hi hy_hi hE_gt h3q_hi h4q_hi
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
  have hT : 12 * tgt + 15 ≤ 2 * w + 5 * b := by dsimp only [tgt, q3, q4] at *; omega
  by_cases h1 : dR = 3
  · refine lift_bRB_div (by norm_num) (by norm_num) hdR3 (by omega : 6 ≤ dB) ?_
    refine smart_div_bRB_choice (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega) ?_
    intro hR hB
    have h6y : 6 * y ≤ 2 * w + 1 + b := by
      have := le_trans hy_hi (Nat.div_le_div_left (by omega : 6 ≤ dB) (by omega))
      have := Nat.mul_div_le (2 * w + 1 + b) 6; omega
    exact bRB_s6_q4_c36 h3b2 hbRB hG (by rw [h1] at hx_hi; omega) h6y hE hT
      (brbFail_to_lin (Nat.mul_div_le _ 3) hR) (brbFail_to_lin (Nat.mul_div_le _ 6) hB)
  · by_cases h2 : dB = 3
    · refine lift_bRB_div (by norm_num) (by norm_num) (by omega : 6 ≤ dR) hdB3 ?_
      have h6x : 6 * x ≤ 2 * w + 1 + b := by
        have := le_trans hx_hi (Nat.div_le_div_left (by omega : 6 ≤ dR) (by omega))
        have := Nat.mul_div_le (2 * w + 1 + b) 6; omega
      have hsw := smart_div_bRB_choice (w := w) (bR := bB) (bB := bR) (dR := 3) (dB := 6)
        (x := y) (y := x) (GR := GB) (GB := GR) (tgt := tgt)
        (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega) (fun hR hB =>
          bRB_s6_q4_c36 h3b2 (by omega) (by omega) (by rw [h2] at hy_hi; omega) h6x (by omega) hT
            (brbFail_to_lin (Nat.mul_div_le _ 3) hR) (brbFail_to_lin (Nat.mul_div_le _ 6) hB))
      rcases hsw with ⟨t, a1, a2, a3, a4⟩ | ⟨t, a1, a2, a3, a4⟩
      · exact Or.inr ⟨t, a1, a2, a3, by omega⟩
      · exact Or.inl ⟨t, a1, a2, a3, by omega⟩
    · rcases (show 5 ≤ dB ∨ 5 ≤ dR by omega) with h5 | h5
      · have h4x : 4 * x ≤ 2 * w + 1 + b := by
          have := le_trans hx_hi (Nat.div_le_div_left (by omega : 4 ≤ dR) (by omega))
          have := Nat.mul_div_le (2 * w + 1 + b) 4; omega
        have h5y : 5 * y ≤ 2 * w + 1 + b := by
          have := le_trans hy_hi (Nat.div_le_div_left h5 (by omega))
          have := Nat.mul_div_le (2 * w + 1 + b) 5; omega
        exact False.elim (bRB_s0ge5_c45 h3b2 h4x h5y hE)
      · have h4y : 4 * y ≤ 2 * w + 1 + b := by
          have := le_trans hy_hi (Nat.div_le_div_left (by omega : 4 ≤ dB) (by omega))
          have := Nat.mul_div_le (2 * w + 1 + b) 4; omega
        have h5x : 5 * x ≤ 2 * w + 1 + b := by
          have := le_trans hx_hi (Nat.div_le_div_left h5 (by omega))
          have := Nat.mul_div_le (2 * w + 1 + b) 5; omega
        exact False.elim (bRB_s0ge5_c45 h3b2 h4y h5x (by omega))

end Erdos561
