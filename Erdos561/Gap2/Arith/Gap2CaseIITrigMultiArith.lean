module

public import Mathlib.Data.Nat.Log
public import Erdos561.Gap2.Arith.Gap2CaseIITrigC4Arith

public section

namespace Erdos561

/-- Pure `Nat.log 2 M` bound: `Nat.log 2 M + 1 ≤ k` whenever `1 ≤ M < 2 ^ k`. -/
lemma nat_log2_add_one_le {M k : ℕ} (hM1 : 1 ≤ M) (hM : M < 2 ^ k) : Nat.log 2 M + 1 ≤ k := by
  have hlt : Nat.log 2 M < k := (Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr hM
  omega

/-- Exponential growth bound: for all `n ≥ 7`, `9 * (n + 2) ≤ 2 ^ n`. -/
private lemma nine_mul_add2_le_pow (n : ℕ) (hn : 7 ≤ n) : 9 * (n + 2) ≤ 2 ^ n := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 6
    · subst hk; norm_num
    · have hk7 : 7 ≤ k := by omega
      have hih := ih hk7
      have h128 : 128 ≤ 2 ^ k := by
        have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hk7
        norm_num at this; exact this
      rw [Nat.pow_succ]; omega

private lemma trig_allM_exp_zero_uv2 {w b G u v bonus : ℕ}
    (hw3 : 3 ≤ w) (hw31 : w ≤ 31) (h3b : 3 * b < 2 * w) (hbG : b = 0 ∨ b ≤ 6 * G + 1)
    (hu2 : 2 ≤ u) (hv2 : 2 ≤ v) (huv2 : u = 2 ∨ v = 2)
    (hM4 : 4 ≤ u + v - 2) (hM_le : u + v - 2 ≤ 2 * w - 1)
    (hbon1 : 1 ≤ bonus) (hbon2 : 1 ≤ b → 2 ≤ bonus) :
    let M := u + v - 2
    let q_u := (2 * w + 1 + b) / (u + 1)
    let q_v := (2 * w + 1 + b) / (v + 1)
    Nat.log 2 M + 1 ≤ max (w + G - q_u) (if q_v < 2 then w + G - q_v else 0) + bonus := by
  intro M q_u q_v
  set mRB := max (w + G - q_u) (if q_v < 2 then w + G - q_v else 0)
  have hmaxL : w + G - q_u ≤ mRB := le_max_left ..
  have hmaxR : q_v < 2 → w + G - q_v ≤ mRB := fun h => by
    dsimp only [mRB]; rw [if_pos h]; exact le_max_right ..
  have hqu_le3 : q_u ≤ (2 * w + 1 + b) / 3 := Nat.div_le_div_left (by omega) (by omega)
  have h3q : 3 * ((2 * w + 1 + b) / 3) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 3
  have h5q : 5 * ((2 * w + 1 + b) / 5) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 5
  by_cases hM7 : M ≤ 7
  · have hl2 := nat_log2_add_one_le (M := M) (k := 3) (by omega) (by norm_num; omega)
    by_cases hb0 : b = 0
    · by_cases hw5 : 5 ≤ w
      · omega
      · by_cases hu2e : u = 2
        · have hqv_le : q_v ≤ (2 * w + 1 + b) / 5 := Nat.div_le_div_left (by omega) (by omega)
          have := hmaxR (by omega); omega
        · have hqu_le : q_u ≤ (2 * w + 1 + b) / 5 := Nat.div_le_div_left (by omega) (by omega)
          omega
    · have hbon := hbon2 (by omega); rcases hbG with rfl | hG <;> omega
  · by_cases hM15 : M ≤ 15
    · have hl3 := nat_log2_add_one_le (M := M) (k := 4) (by omega) (by norm_num; omega)
      by_cases hw10 : 10 ≤ w
      · by_cases hb0 : b = 0
        · omega
        · have hbon := hbon2 (by omega); rcases hbG with rfl | hG <;> omega
      · by_cases hu2e : u = 2
        · have hqv_le : q_v ≤ (2 * w + 1 + b) / 9 := Nat.div_le_div_left (by omega) (by omega)
          have h9q : 9 * ((2 * w + 1 + b) / 9) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 9
          by_cases hqv2 : q_v < 2
          · have := hmaxR hqv2; omega
          · by_cases hb0 : b = 0
            · omega
            · have hbon := hbon2 (by omega); rcases hbG with rfl | hG <;> omega
        · have hqu_le : q_u ≤ (2 * w + 1 + b) / 9 := Nat.div_le_div_left (by omega) (by omega)
          have h9q : 9 * ((2 * w + 1 + b) / 9) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 9
          omega
    · by_cases hM31 : M ≤ 31
      · have hl4 := nat_log2_add_one_le (M := M) (k := 5) (by omega) (by norm_num; omega)
        by_cases hw15 : 15 ≤ w
        · by_cases hb0 : b = 0
          · omega
          · have hbon := hbon2 (by omega); rcases hbG with rfl | hG <;> omega
        · by_cases hu2e : u = 2
          · have hqv_le : q_v ≤ (2 * w + 1 + b) / 17 := Nat.div_le_div_left (by omega) (by omega)
            have h17q : 17 * ((2 * w + 1 + b) / 17) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 17
            by_cases hqv2 : q_v < 2
            · have := hmaxR hqv2; omega
            · have hbon := hbon2 (by omega); rcases hbG with rfl | hG <;> omega
          · have hqu_le : q_u ≤ (2 * w + 1 + b) / 17 := Nat.div_le_div_left (by omega) (by omega)
            have h17q : 17 * ((2 * w + 1 + b) / 17) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 17
            omega
      · have hl5 := nat_log2_add_one_le (M := M) (k := 6) (by omega) (by norm_num; omega)
        by_cases hb0 : b = 0
        · omega
        · have hbon := hbon2 (by omega); rcases hbG with rfl | hG <;> omega

private lemma trig_allM_exp_zero_ge3 {w b G u v D bonus : ℕ}
    (hw3 : 3 ≤ w) (hw31 : w ≤ 31) (h3b : 3 * b < 2 * w) (hbG : b = 0 ∨ b ≤ 6 * G + 1)
    (hu3 : 3 ≤ u) (hv3 : 3 ≤ v) (hhtD : u + v - 1 ≤ D) (hD2w : D ≤ 2 * w)
    (hnotEE : ¬ (Even (u - 1) ∧ Even (v - 1)))
    (hbon1 : 1 ≤ bonus) (hbon2 : 1 ≤ b → 2 ≤ bonus) (hbonD6 : D = 6 → 2 ≤ bonus) :
    let M := u + v - 2
    let q_u := (2 * w + 1 + b) / (u + 1)
    let q_v := (2 * w + 1 + b) / (v + 1)
    Nat.log 2 M + 1 + 1 ≤ max (w + G - q_u) (if q_v < 2 then w + G - q_v else 0) + bonus := by
  intro M q_u q_v
  set mRB := max (w + G - q_u) (if q_v < 2 then w + G - q_v else 0)
  have hmaxL : w + G - q_u ≤ mRB := le_max_left ..
  have hmaxR : q_v < 2 → w + G - q_v ≤ mRB := fun h => by
    dsimp only [mRB]; rw [if_pos h]; exact le_max_right ..
  have hM5 : 5 ≤ M := by
    by_contra hlt; push Not at hlt
    exact hnotEE ⟨by rw [show u = 3 by omega]; decide, by rw [show v = 3 by omega]; decide⟩
  have hqu_le4 : q_u ≤ (2 * w + 1 + b) / 4 := Nat.div_le_div_left (by omega) (by omega)
  have h4q : 4 * ((2 * w + 1 + b) / 4) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 4
  have h5q : 5 * ((2 * w + 1 + b) / 5) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 5
  by_cases hM7 : M ≤ 7
  · have hl2 := nat_log2_add_one_le (M := M) (k := 3) (by omega) (by norm_num; omega)
    by_cases hw3e : w = 3
    · have hbon := hbonD6 (by omega)
      rcases (show 4 ≤ u ∨ 4 ≤ v by omega) with h4 | h4
      · have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 5 ≤ u + 1) (by omega); omega
      · have hqv_le := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 5 ≤ v + 1) (by omega)
        have := hmaxR (by omega); omega
    · by_cases hb0 : b = 0
      · by_cases hw5 : 5 ≤ w
        · omega
        · rcases (show 4 ≤ u ∨ 4 ≤ v by omega) with h4 | h4
          · have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 5 ≤ u + 1) (by omega); omega
          · have hqv_le := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 5 ≤ v + 1) (by omega)
            have := hmaxR (by omega); omega
      · have hbon := hbon2 (by omega); rcases hbG with rfl | hG <;> omega
  · by_cases hM15 : M ≤ 15
    · have hl3 := nat_log2_add_one_le (M := M) (k := 4) (by omega) (by norm_num; omega)
      by_cases hw8 : 8 ≤ w
      · by_cases hb0 : b = 0
        · omega
        · have hbon := hbon2 (by omega); rcases hbG with rfl | hG <;> omega
      · have h6 : 6 ≤ u ∨ 6 ≤ v := by
          by_contra hno; push Not at hno
          exact hnotEE ⟨by rw [show u = 5 by omega]; decide, by rw [show v = 5 by omega]; decide⟩
        have h7q : 7 * ((2 * w + 1 + b) / 7) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 7
        rcases h6 with h6 | h6
        · have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 7 ≤ u + 1) (by omega)
          by_cases hb0 : b = 0
          · omega
          · have hbon := hbon2 (by omega); rcases hbG with rfl | hG <;> omega
        · have hqv_le := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 7 ≤ v + 1) (by omega)
          by_cases hqv2 : q_v < 2
          · have := hmaxR hqv2; omega
          · by_cases hb0 : b = 0
            · omega
            · have hbon := hbon2 (by omega); rcases hbG with rfl | hG <;> omega
    · by_cases hM31 : M ≤ 31
      · have hl4 := nat_log2_add_one_le (M := M) (k := 5) (by omega) (by norm_num; omega)
        by_cases hw11 : 11 ≤ w
        · by_cases hb0 : b = 0
          · omega
          · have hbon := hbon2 (by omega); rcases hbG with rfl | hG <;> omega
        · have h10 : 10 ≤ u ∨ 10 ≤ v := by
            by_contra hno; push Not at hno
            exact hnotEE ⟨by rw [show u = 9 by omega]; decide, by rw [show v = 9 by omega]; decide⟩
          have h11q : 11 * ((2 * w + 1 + b) / 11) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 11
          rcases h10 with h10 | h10
          · have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 11 ≤ u + 1) (by omega); omega
          · have hqv_le := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 11 ≤ v + 1) (by omega)
            by_cases hqv2 : q_v < 2
            · have := hmaxR hqv2; omega
            · have hbon := hbon2 (by omega); rcases hbG with rfl | hG <;> omega
      · have hl5 := nat_log2_add_one_le (M := M) (k := 6) (by omega) (by norm_num; omega)
        by_cases hb0 : b = 0
        · omega
        · have hbon := hbon2 (by omega); rcases hbG with rfl | hG <;> omega

/-- Master zero-skip `allM_exp` arithmetic for `4 ≤ h_trig ≤ 2 * w` (`M = h_trig - 1`). -/
lemma trig_allM_exp_zero_arith {w b G u v D bonus : ℕ}
    (hw3 : 3 ≤ w) (h3b : 3 * b < 2 * w) (hbG : b = 0 ∨ b ≤ 6 * G + 1)
    (hu2 : 2 ≤ u) (hv2 : 2 ≤ v) (hht4 : 4 ≤ u + v - 1) (hhtD : u + v - 1 ≤ D)
    (hD2w : D ≤ 2 * w) (hnotEE : ¬ (Even (u - 1) ∧ Even (v - 1)))
    (hbon1 : 1 ≤ bonus) (hbon2 : 1 ≤ b → 2 ≤ bonus) (hbonD6 : D = 6 → 2 ≤ bonus) :
    let M := u + v - 2
    let slack := if M = 3 ∧ (u = 2 ∨ v = 2) then 1 else Nat.log 2 M + 1 + if u = 2 ∨ v = 2 then 0 else 1
    let q_u := (2 * w + 1 + b) / (u + 1)
    let q_v := (2 * w + 1 + b) / (v + 1)
    slack ≤ max (w + G - q_u) (if q_v < 2 then w + G - q_v else 0) + bonus := by
  intro M slack q_u q_v
  have hqu_le3 : q_u ≤ (2 * w + 1 + b) / 3 := Nat.div_le_div_left (by omega) (by omega)
  have h3q : 3 * ((2 * w + 1 + b) / 3) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 3
  have hSr : 2 * w ≤ 9 * (w + G - q_u) + 7 := by rcases hbG with rfl | hG <;> omega
  have hmaxL : w + G - q_u ≤ max (w + G - q_u) (if q_v < 2 then w + G - q_v else 0) := le_max_left ..
  by_cases hM3_1 : M = 3 ∧ (u = 2 ∨ v = 2)
  · rw [show slack = 1 from if_pos hM3_1]; omega
  · rw [show slack = Nat.log 2 M + 1 + if u = 2 ∨ v = 2 then 0 else 1 from if_neg hM3_1]
    by_cases hlog7 : 7 ≤ Nat.log 2 M
    · have hpow := Nat.pow_log_le_self 2 (by omega : M ≠ 0)
      have h9 := nine_mul_add2_le_pow (Nat.log 2 M) hlog7
      split_ifs <;> omega
    · by_cases hw32 : 32 ≤ w
      · split_ifs <;> omega
      · by_cases hu2v2 : u = 2 ∨ v = 2
        · rw [if_pos hu2v2, add_zero]
          exact trig_allM_exp_zero_uv2 hw3 (by omega) h3b hbG hu2 hv2 hu2v2 (by omega) (by omega) hbon1 hbon2
        · rw [if_neg hu2v2]
          exact trig_allM_exp_zero_ge3 hw3 (by omega) h3b hbG (by omega) (by omega) hhtD hD2w hnotEE hbon1 hbon2 hbonD6

/-- Clean subtraction-free disjunction capturing when a single color side `(b, d, x, Gx)`
fails all three `smart_div` regimes (`t = 0`, `0 < t ≤ b`, `t > b`). -/
@[expose] def BRBFail (w b d x y Gx Gy tgt q : ℕ) : Prop :=
  (2 * w + 1 + b < d * (x + Gx) ∧ w + Gx + Gy < tgt + q) ∨
  (2 * w + 1 < b + d * (x + Gx) ∧ d * (x + Gx) ≤ 2 * w + 1 + b ∧
    (d * (x + Gx) + 2 * Gy < 2 * tgt + b + 1 + 2 * x ∨ d * (x + Gx) + 2 * (y + Gy) ≤ 2 * w + 3 + b)) ∨
  (b + d * (x + Gx) ≤ 2 * w + 1 ∧
    (d * (x + Gx) + (y + Gy) ≤ 2 * w + 2 ∨ d * (x + Gx) + Gy < tgt + w + 1 + x))

private lemma smart_div_one_side {w b d x y Gx Gy tgt : ℕ}
    (hd : 3 ≤ d) (hbw : b ≤ 2 * w + 1) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    (∃ t, t ≤ 2 * w + 1 ∧ t < y + Gy ∧ (2 * w + 1 - t + (b - t)) / d < x + Gx ∧
        tgt ≤ w + Gx + Gy - (2 * w + 1 - t + (b - t)) / d - t) ∨
    BRBFail w b d x y Gx Gy tgt ((2 * w + 1 + b) / d) := by
  by_cases h0 : 2 * w + 1 + b < d * (x + Gx)
  · by_cases hs : tgt + (2 * w + 1 + b) / d ≤ w + Gx + Gy
    · left
      have hdiv : (2 * w + 1 + b) / d < x + Gx := by
        rw [Nat.div_lt_iff_lt_mul (by omega), Nat.mul_comm (x + Gx) d]; exact h0
      exact ⟨0, by omega, by omega, by simpa only [Nat.sub_zero] using hdiv, by simp only [Nat.sub_zero]; omega⟩
    · exact Or.inr (Or.inl ⟨h0, by omega⟩)
  · by_cases h1 : 2 * w + 1 < b + d * (x + Gx)
    · by_cases hs : 2 * tgt + b + 1 + 2 * x ≤ d * (x + Gx) + 2 * Gy ∧ 2 * w + 3 + b < d * (x + Gx) + 2 * (y + Gy)
      · exact Or.inl (smart_div_target hd hbw hx hy (fun h => absurd h (by omega))
          (fun _ _ => hs) (fun h => absurd h (by omega)))
      · refine Or.inr (Or.inr (Or.inl ⟨h1, by omega, ?_⟩))
        by_contra hc; push Not at hc; exact hs ⟨by omega, by omega⟩
    · by_cases hs : 2 * w + 2 < d * (x + Gx) + (y + Gy) ∧ tgt + w + 1 + x ≤ d * (x + Gx) + Gy
      · left
        have hmul : 3 ≤ d * (x + Gx) := by
          have := Nat.mul_le_mul hd (show 1 ≤ x + Gx by omega); omega
        refine ⟨2 * w + 2 - d * (x + Gx), by omega, by omega, ?_, ?_⟩
        · have hsub : 2 * w + 1 - (2 * w + 2 - d * (x + Gx)) + (b - (2 * w + 2 - d * (x + Gx))) =
              d * (x + Gx) - 1 := by omega
          rw [hsub, Nat.div_lt_iff_lt_mul (by omega), Nat.mul_comm (x + Gx) d]; omega
        · have hsub : 2 * w + 1 - (2 * w + 2 - d * (x + Gx)) + (b - (2 * w + 2 - d * (x + Gx))) =
              d * (x + Gx) - 1 := by omega
          rw [hsub]
          have hdiv : (d * (x + Gx) - 1) / d < x + Gx := by
            rw [Nat.div_lt_iff_lt_mul (by omega), Nat.mul_comm (x + Gx) d]; omega
          omega
      · refine Or.inr (Or.inr (Or.inr ⟨by omega, ?_⟩))
        by_contra hc; push Not at hc; exact hs ⟨by omega, by omega⟩

/-- Universal `bRB` `smart_div_target` wrapper for two divisors `dR, dB ≥ 3`
emitting clean subtraction-free `BRBFail` disjunctions. -/
lemma smart_div_bRB_choice {w bR bB dR dB x y GR GB tgt : ℕ}
    (hdR : 3 ≤ dR) (hdB : 3 ≤ dB) (hbRw : bR ≤ 2 * w + 1) (hbBw : bB ≤ 2 * w + 1)
    (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hfail : BRBFail w bR dR x y GR GB tgt ((2 * w + 1 + bR) / dR) →
      BRBFail w bB dB y x GB GR tgt ((2 * w + 1 + bB) / dB) → False) :
    (∃ t, t ≤ 2 * w + 1 ∧ t < y + GB ∧ (2 * w + 1 - t + (bR - t)) / dR < x + GR ∧
        tgt ≤ w + GR + GB - (2 * w + 1 - t + (bR - t)) / dR - t) ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < x + GR ∧ (2 * w + 1 - t + (bB - t)) / dB < y + GB ∧
        tgt ≤ w + GR + GB - (2 * w + 1 - t + (bB - t)) / dB - t) := by
  rcases smart_div_one_side hdR hbRw hx hy (Gx := GR) (Gy := GB) (tgt := tgt) with hR | hRf
  · exact Or.inl hR
  · rcases smart_div_one_side hdB hbBw hy hx (Gx := GB) (Gy := GR) (tgt := tgt) with ⟨t, h1, h2, h3, h4⟩ | hBf
    · exact Or.inr ⟨t, h1, h2, h3, by omega⟩
    · exact False.elim (hfail hRf hBf)

private lemma trig_A1a_M3_core {w b bR bB GR GB x y bonus q3 q4 q4R q3B T : ℕ}
    (h3b : 3 * b < 2 * w) (hbRB : bR + bB ≤ b)
    (hG : b ≤ 6 * (GR + GB) + 1) (hbon : 2 ≤ bonus)
    (hx : x ≤ q4) (hy : y ≤ q3)
    (h3q : 3 * q3 ≤ 2 * w + 1 + b) (h4q : 4 * q4 ≤ 2 * w + 1 + b)
    (h4R : 4 * q4R ≤ 2 * w + 1 + bR) (h3B : 3 * q3B ≤ 2 * w + 1 + bB)
    (hT : T + 2 * w + bonus = x + y + q3)
    (hR : BRBFail w bR 4 x y GR GB T q4R)
    (hB : BRBFail w bB 3 y x GB GR T q3B) :
    False := by
  rcases hR with ⟨hR1, hR2⟩ | ⟨hR1, hR2, hR3 | hR3⟩ | ⟨hR1, hR2 | hR2⟩ <;>
  rcases hB with ⟨hB1, hB2⟩ | ⟨hB1, hB2, hB3 | hB3⟩ | ⟨hB1, hB2 | hB2⟩ <;>
  linarith

/-- Case A1a `M = 3` (`h_trig = 3, h_rem = 4, w₁ = (3, 2)`): closes `E_4 + 1 ≤ S_rem + S_4(bRB) + bonus`. -/
lemma trig_A1a_M3_arith {w b bR bB GR GB x y bonus : ℕ}
    (_hw3 : 3 ≤ w) (h3b : 3 * b < 2 * w) (hbRB : bR + bB ≤ b)
    (hbG : b = 0 ∨ b ≤ 6 * (GR + GB) + 1)
    (hbon1 : 1 ≤ bonus) (hbon2 : 1 ≤ b → 2 ≤ bonus)
    (hx_lo : 2 ≤ x) (hy_lo : 2 ≤ y)
    (hx_hi : x ≤ (2 * w + 1 + b) / 4) (hy_hi : y ≤ (2 * w + 1 + b) / 3)
    (hE_gt : (w - (2 * w + 1 + b) / 3) + bonus < x + y - 1 - w) :
    let tgt := (x + y - 1 - w) + 1 - (w - (2 * w + 1 + b) / 3) - bonus
    (∃ t, t ≤ 2 * w + 1 ∧ t < y + GB ∧ (2 * w + 1 - t + (bR - t)) / 4 < x + GR ∧
        tgt ≤ w + GR + GB - (2 * w + 1 - t + (bR - t)) / 4 - t) ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < x + GR ∧ (2 * w + 1 - t + (bB - t)) / 3 < y + GB ∧
        tgt ≤ w + GR + GB - (2 * w + 1 - t + (bB - t)) / 3 - t) := by
  intro tgt
  set q3 := (2 * w + 1 + b) / 3
  set q4 := (2 * w + 1 + b) / 4
  have h3q : 3 * q3 ≤ 2 * w + 1 + b := Nat.mul_div_le _ 3
  have h4q : 4 * q4 ≤ 2 * w + 1 + b := Nat.mul_div_le _ 4
  have hb1 : 1 ≤ b := by
    by_contra h0; push Not at h0
    have hb0 : b = 0 := by omega
    subst hb0; omega
  have hbon := hbon2 hb1
  have hG : b ≤ 6 * (GR + GB) + 1 := hbG.resolve_left (by omega)
  have hT : tgt + 2 * w + bonus = x + y + q3 := by omega
  refine smart_div_bRB_choice (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega) ?_
  intro hR hB
  exact trig_A1a_M3_core h3b hbRB hG hbon hx_hi hy_hi h3q h4q (Nat.mul_div_le _ 4) (Nat.mul_div_le _ 3) hT hR hB

/-- Case A1a `M ≥ 4` (`h_trig < h_rem, h_rem ≥ 5, s₁ = h_rem ∈ c.T`). -/
lemma trig_A1a_Mge4_arith {w b u_t u₁ v₁ bonus : ℕ}
    (hw3 : 3 ≤ w) (h3b : 3 * b < 2 * w)
    (hut2 : 2 ≤ u_t) (hu1 : 2 ≤ u₁) (hv1 : 2 ≤ v₁) (hM4 : 4 ≤ u₁ + v₁ - 2)
    (hnotEE : ¬ (Even (u₁ - 1) ∧ Even (v₁ - 1)))
    (hbon1 : 1 ≤ bonus) (hbon2 : 1 ≤ b → 2 ≤ bonus)
    (hE_gt : (w - (2 * w + 1 + b) / (u_t + 1)) + bonus <
      (2 * w + 1 + b) / (u₁ + 1) + (2 * w + 1 + b) / (v₁ + 1) - 1 - w) :
    let M := u₁ + v₁ - 2
    Nat.log 2 M + 1 + (if u₁ = 2 ∨ v₁ = 2 then 0 else 1) ≤
      (w - (2 * w + 1 + b) / (u_t + 1)) + bonus := by
  intro M
  have hqu : (2 * w + 1 + b) / (u_t + 1) ≤ (2 * w + 1 + b) / 3 := Nat.div_le_div_left (by omega) (by omega)
  have h3q : 3 * ((2 * w + 1 + b) / 3) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 3
  have h4q : 4 * ((2 * w + 1 + b) / 4) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 4
  have h5q : 5 * ((2 * w + 1 + b) / 5) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 5
  have hsum_q : (2 * w + 1 + b) / (u₁ + 1) + (2 * w + 1 + b) / (v₁ + 1) ≤
      (2 * w + 1 + b) / 3 + (2 * w + 1 + b) / 5 := by
    by_cases h1 : u₁ = 2
    · have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 5 ≤ v₁ + 1) (by omega)
      rw [h1]; omega
    · by_cases h2 : v₁ = 2
      · have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 5 ≤ u₁ + 1) (by omega)
        rw [h2]; omega
      · have h5 : 4 ≤ u₁ ∨ 4 ≤ v₁ := by
          by_contra hno; push Not at hno
          exact hnotEE ⟨by rw [show u₁ = 3 by omega]; decide, by rw [show v₁ = 3 by omega]; decide⟩
        rcases h5 with h5 | h5
        · have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 5 ≤ u₁ + 1) (by omega)
          have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 4 ≤ v₁ + 1) (by omega); omega
        · have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 4 ≤ u₁ + 1) (by omega)
          have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 5 ≤ v₁ + 1) (by omega); omega
  have hb1 : 1 ≤ b := by
    by_contra h0; push Not at h0
    have hb0 : b = 0 := by omega
    subst hb0; omega
  have hbon := hbon2 hb1
  have hSrem1 : 1 ≤ w - (2 * w + 1 + b) / (u_t + 1) := by omega
  by_cases hu2v2 : u₁ = 2 ∨ v₁ = 2
  · rw [if_pos hu2v2, add_zero]
    by_cases hM7 : M ≤ 7
    · have hl := nat_log2_add_one_le (M := M) (k := 3) (by omega) (by norm_num; omega); omega
    · have hM15 : M ≤ 15 := by
        by_contra hgt; push Not at hgt
        rcases hu2v2 with h1 | h1
        · have hvq := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 17 ≤ v₁ + 1) (by omega)
          have h17q : 17 * ((2 * w + 1 + b) / 17) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 17
          rw [h1] at hE_gt; omega
        · have huq := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 17 ≤ u₁ + 1) (by omega)
          have h17q : 17 * ((2 * w + 1 + b) / 17) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 17
          rw [h1] at hE_gt; omega
      have hl := nat_log2_add_one_le (M := M) (k := 4) (by omega) (by norm_num; omega)
      have hSrem2 : 2 ≤ w - (2 * w + 1 + b) / (u_t + 1) := by
        by_contra hlt; push Not at hlt
        rcases hu2v2 with h1 | h1
        · have hvq := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 9 ≤ v₁ + 1) (by omega)
          have h9q : 9 * ((2 * w + 1 + b) / 9) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 9
          rw [h1] at hE_gt; omega
        · have huq := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 9 ≤ u₁ + 1) (by omega)
          have h9q : 9 * ((2 * w + 1 + b) / 9) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 9
          rw [h1] at hE_gt; omega
      omega
  · rw [if_neg hu2v2]
    have hM7 : M ≤ 7 := by
      by_contra hgt; push Not at hgt
      have h7q : 7 * ((2 * w + 1 + b) / 7) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 7
      have h6 : 6 ≤ u₁ ∨ 6 ≤ v₁ := by
        by_contra hno; push Not at hno
        exact hnotEE ⟨by rw [show u₁ = 5 by omega]; decide, by rw [show v₁ = 5 by omega]; decide⟩
      rcases h6 with h6 | h6
      · have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 7 ≤ u₁ + 1) (by omega)
        have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 4 ≤ v₁ + 1) (by omega); omega
      · have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 4 ≤ u₁ + 1) (by omega)
        have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 7 ≤ v₁ + 1) (by omega); omega
    have hl := nat_log2_add_one_le (M := M) (k := 3) (by omega) (by norm_num; omega)
    have hSrem2 : 2 ≤ w - (2 * w + 1 + b) / (u_t + 1) := by
      by_contra hlt; push Not at hlt
      have h5 : 4 ≤ u₁ ∨ 4 ≤ v₁ := by
        by_contra hno; push Not at hno
        exact hnotEE ⟨by rw [show u₁ = 3 by omega]; decide, by rw [show v₁ = 3 by omega]; decide⟩
      rcases h5 with h5 | h5
      · have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 5 ≤ u₁ + 1) (by omega)
        have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 4 ≤ v₁ + 1) (by omega); omega
      · have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 4 ≤ u₁ + 1) (by omega)
        have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 5 ≤ v₁ + 1) (by omega); omega
    omega

/-- For `s₁ ≥ 6` (`IsNoTrigBounded` `(u₁, v₁)`) and `u_t ≥ 3`, `E_{s₁} ≤ (w - q_{u_t}) + bonus`. -/
lemma trig_A1b_u3_le {w b u_t u₁ v₁ bonus : ℕ}
    (hw3 : 3 ≤ w) (h3b : 3 * b < 2 * w)
    (hut3 : 3 ≤ u_t) (hu1 : 2 ≤ u₁) (hv1 : 2 ≤ v₁) (hs6 : 7 ≤ u₁ + v₁)
    (hbon1 : 1 ≤ bonus) :
    (2 * w + 1 + b) / (u₁ + 1) + (2 * w + 1 + b) / (v₁ + 1) - 1 - w ≤
      (w - (2 * w + 1 + b) / (u_t + 1)) + bonus := by
  have hqu := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 4 ≤ u_t + 1) (by omega)
  have h3q : 3 * ((2 * w + 1 + b) / 3) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 3
  have h4q : 4 * ((2 * w + 1 + b) / 4) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 4
  have h5q : 5 * ((2 * w + 1 + b) / 5) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 5
  have h6q : 6 * ((2 * w + 1 + b) / 6) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 6
  by_cases h1 : u₁ = 2
  · have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 6 ≤ v₁ + 1) (by omega)
    rw [h1]; omega
  · by_cases h2 : v₁ = 2
    · have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 6 ≤ u₁ + 1) (by omega)
      rw [h2]; omega
    · rcases (show 4 ≤ u₁ ∨ 4 ≤ v₁ by omega) with h5 | h5
      · have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 5 ≤ u₁ + 1) (by omega)
        have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 4 ≤ v₁ + 1) (by omega); omega
      · have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 4 ≤ u₁ + 1) (by omega)
        have := Nat.div_le_div_left (a := 2 * w + 1 + b) (by omega : 5 ≤ v₁ + 1) (by omega); omega

end Erdos561
