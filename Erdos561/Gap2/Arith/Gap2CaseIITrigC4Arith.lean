module

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.FinCases

@[expose] public section

open Finset

namespace Erdos561

/-! ### 1. Per-Component `gap2Q` Gain Bounds -/

lemma w_sub_q2_ge {D w b : ℕ} (hb : 3 * b < D) (hw : D ≤ 2 * w) :
    w - (2 * w + 1 + b) / 3 ≥ (w + 1) / 9 ∧ 3 * (w - (2 * w + 1 + b) / 3) + b + 1 ≥ w := by
  have h1 : 3 * ((2 * w + 1 + b) / 3) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 3
  omega

lemma w_sub_q3_ge {D w b : ℕ} (hb : 3 * b < D) (hw : D ≤ 2 * w) :
    w - (2 * w + 1 + b) / 4 ≥ (w + 1) / 3 ∧ 4 * (w - (2 * w + 1 + b) / 4) + b + 1 ≥ 2 * w := by
  have h1 : 4 * ((2 * w + 1 + b) / 4) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 4
  omega

lemma w_sub_q_ge_of_ge2 {w b u : ℕ} (hu : 2 ≤ u) :
    (u + 1) * (w - (2 * w + 1 + b) / (u + 1)) + b + 1 ≥ (u - 1) * w := by
  have h1 : (u + 1) * ((2 * w + 1 + b) / (u + 1)) ≤ 2 * w + 1 + b := Nat.mul_div_le _ (u + 1)
  have h2 : (u + 1) * ((2 * w + 1 + b) / (u + 1)) +
      (u + 1) * (w - (2 * w + 1 + b) / (u + 1)) ≥ (u + 1) * w := by
    by_cases hle : (2 * w + 1 + b) / (u + 1) ≤ w
    · rw [← Nat.mul_add, Nat.add_sub_of_le hle]
    · have : (u + 1) * w ≤ (u + 1) * ((2 * w + 1 + b) / (u + 1)) := Nat.mul_le_mul_left _ (by omega)
      omega
  have h3 : (u + 1) * w = (u - 1) * w + 2 * w := by
    have : u + 1 = (u - 1) + 2 := by omega
    rw [this, Nat.add_mul]
  omega

lemma w_sub_q2_of_b {D b w₂ b₂ : ℕ} (hD5 : 5 ≤ D) (hb : 3 * b < D)
    (hw₂ : D ≤ 2 * w₂) (hb₂ : 3 * b₂ < D) :
    1 ≤ w₂ - (2 * w₂ + 1 + b₂) / 3 ∧ b ≤ 6 * (w₂ - (2 * w₂ + 1 + b₂) / 3) + 1 := by
  have h1 : 3 * ((2 * w₂ + 1 + b₂) / 3) ≤ 2 * w₂ + 1 + b₂ := Nat.mul_div_le _ 3
  omega

/-! ### 2. Fast Zero-`Nat.sub` Smart-`U_K` Builders -/

/-- General single-tier smart-`U_K` builder for divisor `d ≥ 3` (`P = d * (z + G_s)`). -/
lemma smart_div_target {w B d z opp G_s G_o tgt : ℕ}
    (hd : 3 ≤ d) (hBw : B ≤ 2 * w + 1) (hz : 1 ≤ z) (hopp : 1 ≤ opp)
    (h0_ok : 2 * w + 1 + B < d * (z + G_s) → tgt + (2 * w + 1 + B) / d ≤ w + G_s + G_o)
    (h1_ok : 2 * w + 1 < B + d * (z + G_s) → d * (z + G_s) ≤ 2 * w + 1 + B →
      2 * tgt + B + 1 + 2 * z ≤ d * (z + G_s) + 2 * G_o ∧
      2 * w + 3 + B < d * (z + G_s) + 2 * (opp + G_o))
    (h2_ok : B + d * (z + G_s) ≤ 2 * w + 1 →
      tgt + w + 1 + z ≤ d * (z + G_s) + G_o ∧
      2 * w + 2 < d * (z + G_s) + (opp + G_o)) :
    ∃ t, t ≤ 2 * w + 1 ∧ t < opp + G_o ∧
      (2 * w + 1 - t + (B - t)) / d < z + G_s ∧
      tgt ≤ w + G_s + G_o - (2 * w + 1 - t + (B - t)) / d - t := by
  set P := d * (z + G_s)
  have hP_pos : 3 ≤ P := by
    have : 3 * 1 ≤ d * (z + G_s) := Nat.mul_le_mul hd (by omega)
    omega
  by_cases h0 : 2 * w + 1 + B < P
  · have hdiv : (2 * w + 1 + B) / d < z + G_s := by
      rw [Nat.div_lt_iff_lt_mul (by omega), Nat.mul_comm (z + G_s) d]; exact h0
    have hok := h0_ok h0
    refine ⟨0, by omega, by omega, by simpa only [Nat.sub_zero] using hdiv, ?_⟩
    simp only [Nat.sub_zero]; omega
  · by_cases h1 : 2 * w + 1 < B + P
    · have ⟨ha, hb⟩ := h1_ok h1 (by omega)
      set t := (2 * w + 1 + B - P) / 2 + 1
      have h2t_hi : 2 * t ≤ 2 * w + 3 + B - P := by omega
      have h2t_lo : 2 * w + 2 + B - P ≤ 2 * t := by omega
      have ht_le_B : t ≤ B := by omega
      have hdiv : (2 * w + 1 - t + (B - t)) / d < z + G_s := by
        rw [Nat.div_lt_iff_lt_mul (by omega), Nat.mul_comm (z + G_s) d]; omega
      have hdiv_le : (2 * w + 1 - t + (B - t)) / d ≤ z + G_s - 1 := by omega
      exact ⟨t, by omega, by omega, hdiv, by omega⟩
    · have ⟨ha, hb⟩ := h2_ok (by omega)
      set t := 2 * w + 2 - P
      have hBt : B < t := by omega
      have hB0 : B - t = 0 := by omega
      have hdiv : (2 * w + 1 - t + (B - t)) / d < z + G_s := by
        rw [hB0, add_zero, Nat.div_lt_iff_lt_mul (by omega), Nat.mul_comm (z + G_s) d]; omega
      have hdiv_le : (2 * w + 1 - t + (B - t)) / d ≤ z + G_s - 1 := by omega
      exact ⟨t, by omega, by omega, hdiv, by omega⟩

/-- General two-tier smart-`U_K` builder (`d * cap ≤ V + c_diff`, `S + c_diff = d * (z + G_s)`). -/
lemma smart_two_tier_target {w B d z opp G_s G_o c_diff S tgt : ℕ}
    (hd : 3 ≤ d) (hBw : B ≤ 2 * w + 1) (_hz : 1 ≤ z) (hopp : 1 ≤ opp)
    (hS : S + c_diff = d * (z + G_s)) (hS_pos : 1 ≤ S)
    (h0_ok : 2 * w + 1 + B < S → tgt + (2 * w + 1 + B + c_diff) / d ≤ w + G_s + G_o)
    (h1_ok : 2 * w + 1 < B + S → S ≤ 2 * w + 1 + B →
      2 * tgt + B + 1 + 2 * z ≤ S + 2 * G_o ∧
      2 * w + 3 + B < S + 2 * (opp + G_o))
    (h2_ok : B + S ≤ 2 * w + 1 →
      tgt + w + 1 + z ≤ S + G_o ∧
      2 * w + 2 < S + (opp + G_o)) :
    ∃ t, t ≤ 2 * w + 1 ∧ t < opp + G_o ∧
      2 * w + 1 - t + (B - t) + c_diff < d * (z + G_s) ∧
      tgt ≤ w + G_s + G_o - (2 * w + 1 - t + (B - t) + c_diff) / d - t := by
  by_cases h0 : 2 * w + 1 + B < S
  · have hok := h0_ok h0
    refine ⟨0, by omega, by omega, by simp only [Nat.sub_zero]; omega, ?_⟩
    simp only [Nat.sub_zero]; omega
  · by_cases h1 : 2 * w + 1 < B + S
    · have ⟨ha, hb⟩ := h1_ok h1 (by omega)
      set t := (2 * w + 1 + B - S) / 2 + 1
      have h2t_hi : 2 * t ≤ 2 * w + 3 + B - S := by omega
      have h2t_lo : 2 * w + 2 + B - S ≤ 2 * t := by omega
      have ht_le_B : t ≤ B := by omega
      have hVlt : 2 * w + 1 - t + (B - t) + c_diff < d * (z + G_s) := by omega
      have hdiv_lt : (2 * w + 1 - t + (B - t) + c_diff) / d < z + G_s := by
        rw [Nat.div_lt_iff_lt_mul (by omega), Nat.mul_comm (z + G_s) d]; exact hVlt
      exact ⟨t, by omega, by omega, hVlt, by omega⟩
    · have ⟨ha, hb⟩ := h2_ok (by omega)
      set t := 2 * w + 2 - S
      have hBt : B < t := by omega
      have hB0 : B - t = 0 := by omega
      have hVlt : 2 * w + 1 - t + (B - t) + c_diff < d * (z + G_s) := by omega
      have hdiv_lt : (2 * w + 1 - t + (B - t) + c_diff) / d < z + G_s := by
        rw [Nat.div_lt_iff_lt_mul (by omega), Nat.mul_comm (z + G_s) d]; exact hVlt
      exact ⟨t, by omega, by omega, hVlt, by omega⟩

/-! ### 3. Multi-Component Smart-`U_K` `s_h ≥ E_h` for All `noTrig` `h ≥ 5` -/

lemma multi_smart_exists_t_ge_E_u2_vge5 {w b v x y G_R G_B : ℕ}
    (hw : 3 ≤ w) (hb : 3 * b < 2 * w) (hv : 5 ≤ v)
    (hx : x ≤ (2 * w + 1 + b) / 3) (hy : y ≤ (2 * w + 1 + b) / (v + 1))
    (hsum : w + 2 ≤ x + y) :
    (∃ t, t ≤ 2 * w + 1 ∧ t < y + G_B ∧
      (2 * w + 1 - t + (b - t)) / 3 < x + G_R ∧
      (x + y - 1 - w) ≤ w + G_R + G_B - (2 * w + 1 - t + (b - t)) / 3 - t) ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < x + G_R ∧
      (2 * w + 1 - t + (b - t)) / (v + 1) < y + G_B ∧
      (x + y - 1 - w) ≤ w + G_R + G_B - (2 * w + 1 - t + (b - t)) / (v + 1) - t) := by
  have hx3 : 3 * x ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_left 3 hx) (Nat.mul_div_le _ 3)
  have hyv : (v + 1) * y ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_left (v + 1) hy) (Nat.mul_div_le _ (v + 1))
  have hy6 : 6 * y ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_right y (by omega : 6 ≤ v + 1)) hyv
  have h6P : 6 * (y + G_B) ≤ (v + 1) * (y + G_B) := Nat.mul_le_mul_right _ (by omega)
  have hE : (x + y - 1 - w) + w + 1 = x + y := by omega
  generalize x + y - 1 - w = E at hE ⊢
  clear hx hy hyv
  by_cases hB : (2 * w + 1 < b + (v + 1) * (y + G_B) → (v + 1) * (y + G_B) ≤ 2 * w + 1 + b →
      2 * E + b + 1 + 2 * y ≤ (v + 1) * (y + G_B) + 2 * G_R) ∧
      (b + (v + 1) * (y + G_B) ≤ 2 * w + 1 → E + w + 1 + y ≤ (v + 1) * (y + G_B) + G_R)
  · right
    have hres := smart_div_target (w := w) (B := b) (d := v + 1) (z := y) (opp := x)
      (G_s := G_B) (G_o := G_R) (tgt := E) (by omega) (by omega) (by omega) (by omega)
      (fun _ => by
        have hdiv : (2 * w + 1 + b) / (v + 1) ≤ (2 * w + 1 + b) / 6 := Nat.div_le_div_left (by omega) (by omega)
        have h6 := Nat.mul_div_le (2 * w + 1 + b) 6; linarith)
      (fun h1 h2 => ⟨hB.1 h1 h2, by have := hB.1 h1 h2; linarith⟩)
      (fun h2 => ⟨hB.2 h2, by have := hB.2 h2; linarith⟩)
    rcases hres with ⟨t, h1, h2, h3, h4⟩
    exact ⟨t, h1, h2, h3, by rw [add_right_comm w G_R G_B]; exact h4⟩
  · left
    have hfail : (2 * w + 1 < b + (v + 1) * (y + G_B) ∧ (v + 1) * (y + G_B) ≤ 2 * w + 1 + b ∧
        (v + 1) * (y + G_B) + 2 * G_R < 2 * E + b + 1 + 2 * y) ∨
        (b + (v + 1) * (y + G_B) ≤ 2 * w + 1 ∧ (v + 1) * (y + G_B) + G_R < E + w + 1 + y) := by
      by_contra hn; push Not at hn; exact hB ⟨fun h1 h2 => hn.1 h1 h2, fun h2 => hn.2 h2⟩
    clear hB
    rcases hfail with ⟨hf1, hf2, hf3⟩ | ⟨hf1, hf2⟩
    · exact smart_div_target (w := w) (B := b) (d := 3) (z := x) (opp := y)
        (G_s := G_R) (G_o := G_B) (tgt := E) le_rfl (by omega) (by omega) (by omega)
        (fun _ => by have h3 := Nat.mul_div_le (2 * w + 1 + b) 3; linarith)
        (fun _ _ => ⟨by linarith, by linarith⟩) (fun _ => ⟨by linarith, by linarith⟩)
    · exact smart_div_target (w := w) (B := b) (d := 3) (z := x) (opp := y)
        (G_s := G_R) (G_o := G_B) (tgt := E) le_rfl (by omega) (by omega) (by omega)
        (fun _ => by have h3 := Nat.mul_div_le (2 * w + 1 + b) 3; linarith)
        (fun _ _ => ⟨by linarith, by linarith⟩) (fun _ => ⟨by linarith, by linarith⟩)

lemma multi_smart_exists_t_ge_E_u2_v4 {w b x y G_R G_B : ℕ}
    (hw : 3 ≤ w) (hb : 3 * b < 2 * w)
    (hx : x ≤ (2 * w + 1 + b) / 3) (hy : y ≤ (2 * w + 1 + b) / 5)
    (hsum : w + 2 ≤ x + y)
    (hG : b ≤ 1 ∨ b ≤ 6 * (G_R + G_B) + 1) :
    (∃ t, t ≤ 2 * w + 1 ∧ t < y + G_B ∧
      (2 * w + 1 - t + (b - t)) / 3 < x + G_R ∧
      (x + y - 1 - w) ≤ w + G_R + G_B - (2 * w + 1 - t + (b - t)) / 3 - t) ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < x + G_R ∧
      (2 * w + 1 - t + (b - t)) / 5 < y + G_B ∧
      (x + y - 1 - w) ≤ w + G_R + G_B - (2 * w + 1 - t + (b - t)) / 5 - t) := by
  have hx3 : 3 * x ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_left 3 hx) (Nat.mul_div_le _ 3)
  have hy5 : 5 * y ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_left 5 hy) (Nat.mul_div_le _ 5)
  have hE : (x + y - 1 - w) + w + 1 = x + y := by omega
  generalize x + y - 1 - w = E at hE ⊢
  clear hx hy
  by_cases hB : (2 * w + 1 < b + 5 * (y + G_B) → 5 * (y + G_B) ≤ 2 * w + 1 + b →
      2 * E + b + 1 + 2 * y ≤ 5 * (y + G_B) + 2 * G_R) ∧
      (b + 5 * (y + G_B) ≤ 2 * w + 1 → E + w + 1 + y ≤ 5 * (y + G_B) + G_R)
  · right
    have hres := smart_div_target (w := w) (B := b) (d := 5) (z := y) (opp := x)
      (G_s := G_B) (G_o := G_R) (tgt := E) (by omega) (by omega) (by omega) (by omega)
      (fun _ => by have h5 := Nat.mul_div_le (2 * w + 1 + b) 5; linarith)
      (fun h1 h2 => ⟨hB.1 h1 h2, by have := hB.1 h1 h2; linarith⟩)
      (fun h2 => ⟨hB.2 h2, by have := hB.2 h2; linarith⟩)
    rcases hres with ⟨t, h1, h2, h3, h4⟩
    exact ⟨t, h1, h2, h3, by rw [add_right_comm w G_R G_B]; exact h4⟩
  · left
    have hfail : (2 * w + 1 < b + 5 * (y + G_B) ∧ 5 * (y + G_B) ≤ 2 * w + 1 + b ∧
        5 * (y + G_B) + 2 * G_R < 2 * E + b + 1 + 2 * y) ∨
        (b + 5 * (y + G_B) ≤ 2 * w + 1 ∧ 5 * (y + G_B) + G_R < E + w + 1 + y) := by
      by_contra hn; push Not at hn; exact hB ⟨fun h1 h2 => hn.1 h1 h2, fun h2 => hn.2 h2⟩
    clear hB
    rcases hfail with ⟨hf1, hf2, hf3⟩ | ⟨hf1, hf2⟩
    · exact smart_div_target (w := w) (B := b) (d := 3) (z := x) (opp := y)
        (G_s := G_R) (G_o := G_B) (tgt := E) le_rfl (by omega) (by omega) (by omega)
        (fun _ => by have h3 := Nat.mul_div_le (2 * w + 1 + b) 3; rcases hG with hG | hG <;> linarith)
        (fun _ _ => ⟨by rcases hG with hG | hG <;> linarith, by rcases hG with hG | hG <;> linarith⟩)
        (fun _ => ⟨by linarith, by linarith⟩)
    · exact smart_div_target (w := w) (B := b) (d := 3) (z := x) (opp := y)
        (G_s := G_R) (G_o := G_B) (tgt := E) le_rfl (by omega) (by omega) (by omega)
        (fun _ => by have h3 := Nat.mul_div_le (2 * w + 1 + b) 3; rcases hG with hG | hG <;> linarith)
        (fun _ _ => ⟨by rcases hG with hG | hG <;> linarith, by rcases hG with hG | hG <;> linarith⟩)
        (fun _ => ⟨by linarith, by linarith⟩)

lemma noTrigSurplus_ge_E_of_ge3 {w b u v x y : ℕ}
    (hb : 3 * b < 2 * w) (hu : 3 ≤ u) (hv : 3 ≤ v)
    (hx : x ≤ (2 * w + 1 + b) / (u + 1)) (hy : y ≤ (2 * w + 1 + b) / (v + 1)) :
    x + y - 1 - w ≤ (w + 3 * (x + y - 1 - w) + 2) / 6 := by
  have hx4 : 4 * x ≤ 2 * w + 1 + b :=
    le_trans (Nat.mul_le_mul_right x (by omega : 4 ≤ u + 1))
      (le_trans (Nat.mul_le_mul_left (u + 1) hx) (Nat.mul_div_le _ (u + 1)))
  have hy4 : 4 * y ≤ 2 * w + 1 + b :=
    le_trans (Nat.mul_le_mul_right y (by omega : 4 ≤ v + 1))
      (le_trans (Nat.mul_le_mul_left (v + 1) hy) (Nat.mul_div_le _ (v + 1)))
  omega

/-! ### 4. Coupled Two-Tier Surplus Bounds (`h = 4 + 5+` and `h = 3 + 4 (+ s₃)`) -/

lemma multi_smart_h4_h5_same_side {w b x y₃ y₄ G_R G_B : ℕ}
    (hw : 3 ≤ w) (hb : 3 * b < 2 * w)
    (hx : x ≤ (2 * w + 1 + b) / 3) (hy₃ : y₃ ≤ (2 * w + 1 + b) / 4)
    (hy₄ : y₄ ≤ (2 * w + 1 + b) / 5) (hy₄_le : y₄ ≤ y₃) (hsum : w + 2 ≤ x + y₄)
    (hG : b ≤ 1 ∨ b ≤ 6 * (G_R + G_B) + 1) :
    (∃ t, t ≤ 2 * w + 1 ∧ t < y₃ + G_B ∧
      (2 * w + 1 - t + (b - t)) / 3 < x + G_R ∧
      (x + y₄ - 1 - w) ≤ w + G_R + G_B - (2 * w + 1 - t + (b - t)) / 3 - t) ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < x + G_R ∧
      2 * w + 1 - t + (b - t) + (y₃ - y₄) < 5 * (y₃ + G_B) ∧
      (x + y₄ - 1 - w) ≤ w + G_R + G_B - (2 * w + 1 - t + (b - t) + (y₃ - y₄)) / 5 - t) := by
  have hx3 : 3 * x ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_left 3 hx) (Nat.mul_div_le _ 3)
  have hy34 : 4 * y₃ ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_left 4 hy₃) (Nat.mul_div_le _ 4)
  have hy45 : 5 * y₄ ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_left 5 hy₄) (Nat.mul_div_le _ 5)
  have hE : (x + y₄ - 1 - w) + w + 1 = x + y₄ := by omega
  have hdy : (y₃ - y₄) + y₄ = y₃ := by omega
  generalize x + y₄ - 1 - w = E at hE ⊢
  generalize y₃ - y₄ = d_y at hdy ⊢
  clear hx hy₃ hy₄
  by_cases hB : (2 * w + 1 < b + (4 * y₃ + y₄ + 5 * G_B) → 4 * y₃ + y₄ + 5 * G_B ≤ 2 * w + 1 + b →
      2 * E + b + 1 + 2 * y₃ ≤ 4 * y₃ + y₄ + 5 * G_B + 2 * G_R) ∧
      (b + (4 * y₃ + y₄ + 5 * G_B) ≤ 2 * w + 1 → E + w + 1 + y₃ ≤ 4 * y₃ + y₄ + 5 * G_B + G_R)
  · right
    have hres := smart_two_tier_target (w := w) (B := b) (d := 5) (z := y₃) (opp := x)
      (G_s := G_B) (G_o := G_R) (c_diff := d_y) (S := 4 * y₃ + y₄ + 5 * G_B) (tgt := E)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun _ => by have h5 := Nat.mul_div_le (2 * w + 1 + b + d_y) 5; linarith)
      (fun h1 h2 => ⟨hB.1 h1 h2, by have := hB.1 h1 h2; linarith⟩)
      (fun h2 => ⟨hB.2 h2, by have := hB.2 h2; linarith⟩)
    rcases hres with ⟨t, h1, h2, h3, h4⟩
    exact ⟨t, h1, h2, h3, by rw [add_right_comm w G_R G_B]; exact h4⟩
  · left
    have hfail : (2 * w + 1 < b + (4 * y₃ + y₄ + 5 * G_B) ∧ 4 * y₃ + y₄ + 5 * G_B ≤ 2 * w + 1 + b ∧
        4 * y₃ + y₄ + 5 * G_B + 2 * G_R < 2 * E + b + 1 + 2 * y₃) ∨
        (b + (4 * y₃ + y₄ + 5 * G_B) ≤ 2 * w + 1 ∧ 4 * y₃ + y₄ + 5 * G_B + G_R < E + w + 1 + y₃) := by
      by_contra hn; push Not at hn; exact hB ⟨fun h1 h2 => hn.1 h1 h2, fun h2 => hn.2 h2⟩
    clear hB
    rcases hfail with ⟨hf1, hf2, hf3⟩ | ⟨hf1, hf2⟩
    · exact smart_div_target (w := w) (B := b) (d := 3) (z := x) (opp := y₃)
        (G_s := G_R) (G_o := G_B) (tgt := E) le_rfl (by omega) (by omega) (by omega)
        (fun _ => by have h3 := Nat.mul_div_le (2 * w + 1 + b) 3; rcases hG with hG | hG <;> linarith)
        (fun _ _ => ⟨by rcases hG with hG | hG <;> linarith, by rcases hG with hG | hG <;> linarith⟩)
        (fun _ => ⟨by linarith, by linarith⟩)
    · exact smart_div_target (w := w) (B := b) (d := 3) (z := x) (opp := y₃)
        (G_s := G_R) (G_o := G_B) (tgt := E) le_rfl (by omega) (by omega) (by omega)
        (fun _ => by have h3 := Nat.mul_div_le (2 * w + 1 + b) 3; rcases hG with hG | hG <;> linarith)
        (fun _ _ => ⟨by rcases hG with hG | hG <;> linarith, by rcases hG with hG | hG <;> linarith⟩)
        (fun _ => ⟨by linarith, by linarith⟩)

lemma multi_smart_h3_h4_arith {w b x y₂ y₃ G_R G_B E_s3 : ℕ}
    (hw : 3 ≤ w) (hb : 3 * b < 2 * w)
    (hx : x ≤ (2 * w + 1 + b) / 3) (hy₂ : y₂ ≤ (2 * w + 1 + b) / 3)
    (hy₃ : y₃ ≤ (2 * w + 1 + b) / 4) (hy_le : y₃ ≤ y₂) (hsum₄ : w + 2 ≤ x + y₃)
    (hEs3 : E_s3 < x + y₃ - 1 - w)
    (hG : b ≤ 1 ∨ b ≤ 6 * (G_R + G_B) + 1) :
    (∃ t, t ≤ 2 * w + 1 ∧ t < x + G_R ∧
      2 * w + 1 - t + (b / 2 - t) + (y₂ - y₃) < 4 * (y₂ + G_B) ∧
      (x + y₃ - 1 - w) ≤ w + G_R + G_B - (2 * w + 1 - t + (b / 2 - t) + (y₂ - y₃)) / 4 - t + E_s3) ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < y₂ + G_B ∧
      (2 * w + 1 - t + (b / 2 - t)) / 3 < x + G_R ∧
      (x + y₃ - 1 - w) ≤ w + G_R + G_B - (2 * w + 1 - t + (b / 2 - t)) / 3 - t + E_s3) ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < x + G_R ∧
      (2 * w + 1 - t + (b - t)) / 4 < y₃ + G_B ∧
      (x + y₂ - 1 - w) + (x + y₃ - 1 - w) + E_s3 ≤
        2 * (x + y₃ + G_R + G_B - (2 * w + 1 - t + (b - t)) / 4 - t - 1)) := by
  have hx3 : 3 * x ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_left 3 hx) (Nat.mul_div_le _ 3)
  have hy23 : 3 * y₂ ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_left 3 hy₂) (Nat.mul_div_le _ 3)
  have hy34 : 4 * y₃ ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_left 4 hy₃) (Nat.mul_div_le _ 4)
  have hE₄ : (x + y₃ - 1 - w) + w + 1 = x + y₃ := by omega
  have hE₃ : (x + y₂ - 1 - w) + w + 1 = x + y₂ := by omega
  have hdy : (y₂ - y₃) + y₃ = y₂ := by omega
  have hbh1 : 2 * (b / 2) ≤ b := by omega
  have hbh2 : b ≤ 2 * (b / 2) + 1 := by omega
  generalize x + y₃ - 1 - w = E₄ at hE₄ hEs3 ⊢
  generalize x + y₂ - 1 - w = E₃ at hE₃ ⊢
  generalize y₂ - y₃ = d_y at hdy ⊢
  generalize b / 2 = bh at hbh1 hbh2 ⊢
  clear hx hy₂ hy₃
  -- Try Branch 3 (`h = 4` Blue: `2 * s₄ ≥ d_y + E_s3`)!
  by_cases hBr3 :
      (2 * w + 1 < b + 4 * (y₃ + G_B) → 4 * (y₃ + G_B) ≤ 2 * w + 1 + b →
        d_y + E_s3 + b + 1 + 2 * y₃ ≤ 4 * (y₃ + G_B) + 2 * G_R) ∧
      (b + 4 * (y₃ + G_B) ≤ 2 * w + 1 → d_y + E_s3 + 2 * w + 2 + 2 * y₃ ≤ 8 * (y₃ + G_B) + 2 * G_R)
  · right; right
    by_cases h0 : 2 * w + 1 + b < 4 * (y₃ + G_B)
    · have hdiv : (2 * w + 1 + b) / 4 < y₃ + G_B := by rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
      have h4 := Nat.mul_div_le (2 * w + 1 + b) 4
      have hok0 : d_y + E_s3 + 2 * ((2 * w + 1 + b) / 4) ≤ 2 * (w + G_R + G_B) := by
        rcases hG with hG | hG <;> linarith
      refine ⟨0, by omega, by omega, by simpa only [Nat.sub_zero] using hdiv, ?_⟩
      simp only [Nat.sub_zero]; omega
    · by_cases h1 : 2 * w + 1 < b + 4 * (y₃ + G_B)
      · have hok := hBr3.1 h1 (by omega)
        set t := (2 * w + 1 + b - 4 * (y₃ + G_B)) / 2 + 1
        have h2t_hi : 2 * t + 4 * (y₃ + G_B) ≤ 2 * w + 3 + b := by omega
        have ht_le_b : t ≤ b := by omega
        have hdiv : (2 * w + 1 - t + (b - t)) / 4 < y₃ + G_B := by rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
        refine ⟨t, by omega, by omega, hdiv, ?_⟩
        generalize (2 * w + 1 - t + (b - t)) / 4 = q at hdiv ⊢
        have hsub : q + t + 1 ≤ x + y₃ + G_R + G_B := by omega
        have hmul : 2 * (x + y₃ + G_R + G_B - q - t - 1) + 2 * q + 2 * t + 2 = 2 * (x + y₃ + G_R + G_B) := by omega
        linarith
      · have hok := hBr3.2 (by omega)
        set t := 2 * w + 2 - 4 * (y₃ + G_B)
        have hbt : b < t := by omega
        have hb0 : b - t = 0 := by omega
        have hdiv : (2 * w + 1 - t + (b - t)) / 4 < y₃ + G_B := by
          rw [hb0, add_zero, Nat.div_lt_iff_lt_mul (by omega)]; omega
        refine ⟨t, by omega, by omega, hdiv, ?_⟩
        generalize (2 * w + 1 - t + (b - t)) / 4 = q at hdiv ⊢
        have ht_eq : t + 4 * (y₃ + G_B) = 2 * w + 2 := by omega
        have hsub : q + t + 1 ≤ x + y₃ + G_R + G_B := by omega
        have hmul : 2 * (x + y₃ + G_R + G_B - q - t - 1) + 2 * q + 2 * t + 2 = 2 * (x + y₃ + G_R + G_B) := by omega
        linarith
  · -- Branch 3 failed: extract the exact linear failure bound!
    have hf3 : (2 * w + 1 < b + 4 * (y₃ + G_B) ∧ 4 * (y₃ + G_B) ≤ 2 * w + 1 + b ∧
        4 * (y₃ + G_B) + 2 * G_R < d_y + E_s3 + b + 1 + 2 * y₃) ∨
        (b + 4 * (y₃ + G_B) ≤ 2 * w + 1 ∧ 8 * (y₃ + G_B) + 2 * G_R < d_y + E_s3 + 2 * w + 2 + 2 * y₃) := by
      by_contra hn; push Not at hn; exact hBr3 ⟨fun h1 h2 => hn.1 h1 h2, fun h2 => hn.2 h2⟩
    clear hBr3
    -- Set `tgt1 := E₄ - E_s3 ≥ 1` (generalized to a free var so `omega` never unfolds `Nat.sub`)!
    have htgt1_eq : (E₄ - E_s3) + E_s3 = E₄ := by omega
    have htgt1_pos : 1 ≤ E₄ - E_s3 := by omega
    generalize E₄ - E_s3 = tgt1 at htgt1_eq htgt1_pos
    -- Try Branch 1 (`h = 3` Blue two-tier, `B_cap = bh`, `S = 3 * y₂ + y₃ + 4 * G_B`)!
    by_cases hBr1 :
        (2 * w + 1 < bh + (3 * y₂ + y₃ + 4 * G_B) → 3 * y₂ + y₃ + 4 * G_B ≤ 2 * w + 1 + bh →
          2 * tgt1 + bh + 1 + 2 * y₂ ≤ 3 * y₂ + y₃ + 4 * G_B + 2 * G_R) ∧
        (bh + (3 * y₂ + y₃ + 4 * G_B) ≤ 2 * w + 1 →
          tgt1 + w + 1 + y₂ ≤ 3 * y₂ + y₃ + 4 * G_B + G_R)
    · left
      have hres := smart_two_tier_target (w := w) (B := bh) (d := 4) (z := y₂) (opp := x)
        (G_s := G_B) (G_o := G_R) (c_diff := d_y) (S := 3 * y₂ + y₃ + 4 * G_B) (tgt := tgt1)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun _ => by
          have h4 := Nat.mul_div_le (2 * w + 1 + bh + d_y) 4
          rcases hf3 with ⟨_, _, hf⟩ | ⟨hf1, _⟩
          · rcases hG with hG | hG <;> linarith
          · linarith)
        (fun h1 h2 => ⟨hBr1.1 h1 h2, by have := hBr1.1 h1 h2; linarith⟩)
        (fun h2 => ⟨hBr1.2 h2, by have := hBr1.2 h2; linarith⟩)
      rcases hres with ⟨t, h1, h2, h3, h4⟩
      exact ⟨t, h1, h2, h3, by omega⟩
    · right; left
      have hf1 : (2 * w + 1 < bh + (3 * y₂ + y₃ + 4 * G_B) ∧ 3 * y₂ + y₃ + 4 * G_B ≤ 2 * w + 1 + bh ∧
          3 * y₂ + y₃ + 4 * G_B + 2 * G_R < 2 * tgt1 + bh + 1 + 2 * y₂) ∨
          (bh + (3 * y₂ + y₃ + 4 * G_B) ≤ 2 * w + 1 ∧ 3 * y₂ + y₃ + 4 * G_B + G_R < tgt1 + w + 1 + y₂) := by
        by_contra hn; push Not at hn; exact hBr1 ⟨fun h1 h2 => hn.1 h1 h2, fun h2 => hn.2 h2⟩
      clear hBr1
      rcases hf1 with ⟨_, _, ha⟩ | ⟨_, ha⟩
      · rcases hf3 with ⟨_, _, hc⟩ | ⟨hc1, _⟩
        · have hres := smart_div_target (w := w) (B := bh) (d := 3) (z := x) (opp := y₂)
            (G_s := G_R) (G_o := G_B) (tgt := tgt1) le_rfl (by omega) (by omega) (by omega)
            (fun _ => by have h3 := Nat.mul_div_le (2 * w + 1 + bh) 3; rcases hG with hG | hG <;> linarith)
            (fun _ _ => ⟨by linarith, by linarith⟩) (fun _ => ⟨by linarith, by linarith⟩)
          rcases hres with ⟨t, h1, h2, h3, h4⟩; exact ⟨t, h1, h2, h3, by omega⟩
        · have hres := smart_div_target (w := w) (B := bh) (d := 3) (z := x) (opp := y₂)
            (G_s := G_R) (G_o := G_B) (tgt := tgt1) le_rfl (by omega) (by omega) (by omega)
            (fun _ => by have h3 := Nat.mul_div_le (2 * w + 1 + bh) 3; rcases hG with hG | hG <;> linarith)
            (fun _ _ => ⟨by linarith, by linarith⟩) (fun _ => ⟨by linarith, by linarith⟩)
          rcases hres with ⟨t, h1, h2, h3, h4⟩; exact ⟨t, h1, h2, h3, by omega⟩
      · have hres := smart_div_target (w := w) (B := bh) (d := 3) (z := x) (opp := y₂)
          (G_s := G_R) (G_o := G_B) (tgt := tgt1) le_rfl (by omega) (by omega) (by omega)
          (fun _ => by have h3 := Nat.mul_div_le (2 * w + 1 + bh) 3; rcases hG with hG | hG <;> linarith)
          (fun _ _ => ⟨by rcases hG with hG | hG <;> linarith, by rcases hG with hG | hG <;> linarith⟩)
          (fun _ => ⟨by linarith, by linarith⟩)
        rcases hres with ⟨t, h1, h2, h3, h4⟩; exact ⟨t, h1, h2, h3, by omega⟩

end Erdos561
