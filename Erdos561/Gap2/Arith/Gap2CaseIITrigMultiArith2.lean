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

end Erdos561
