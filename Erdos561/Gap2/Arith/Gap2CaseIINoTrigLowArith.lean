module

public import Erdos561.Gap2.Arith.Gap2CaseIINoTrigCloseArith

@[expose] public section

namespace Erdos561

private lemma add_le_sub_pos_l {a b c d : ℕ} (ha : 1 ≤ a) (h : a ≤ b - c - d) :
    a + c + d ≤ b := by omega

/-! ### 1. Universal `s₁ = 5 (2, 4)` Closure (`b = 0` and `1 ≤ b` Multi-Smart) -/

/-- When `b = 0`, `s₁ = 5 (2, 4)` satisfies `surp(5) ≥ E₅ + 2` (so `+ Bonus ≥ E₅ + 3`). -/
lemma noTrig_s1_5_b0_surp {w x y : ℕ} (hw : 3 ≤ w)
    (hx : x ≤ (2 * w + 1) / 3) (hy : y ≤ (2 * w + 1) / 5) (hsum : w + 2 ≤ x + y) :
    let E := x + y - 1 - w
    (∃ t, t ≤ 2 * w + 1 ∧ t < y ∧ (2 * w + 1 - t) / 3 < x ∧
      E + 2 ≤ w - (2 * w + 1 - t) / 3 - t) ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < x ∧ (2 * w + 1 - t) / 5 < y ∧
      E + 2 ≤ w - (2 * w + 1 - t) / 5 - t) := by
  intro E
  have hx3 : 3 * x ≤ 2 * w + 1 := le_trans (Nat.mul_le_mul_left 3 hx) (Nat.mul_div_le _ 3)
  have hy5 : 5 * y ≤ 2 * w + 1 := le_trans (Nat.mul_le_mul_left 5 hy) (Nat.mul_div_le _ 5)
  have hE_eq : E + w + 1 = x + y := by dsimp only [E]; omega
  right
  have hres := smart_div_target (w := w) (B := 0) (d := 5) (z := y) (opp := x)
    (G_s := 0) (G_o := 0) (tgt := E + 2) (by omega) (by omega) (by omega) (by omega)
    (fun h0 => by omega)
    (fun h1 h2 => by omega)
    (fun h2 => ⟨by linarith, by linarith⟩)
  rcases hres with ⟨t, h1, h2, h3, h4⟩
  simp only [Nat.zero_sub, add_zero] at h2 h3 h4
  exact ⟨t, h1, h2, h3, h4⟩

/-- When `1 ≤ b` and `b ≤ 6 * (G_R + G_B) + 1`, `s₁ = 5 (2, 4)` satisfies
`surp_multi(5) ≥ E₅ + 1` (so `+ Bonus ≥ E₅ + 3` since `Bonus ≥ 2`). -/
lemma noTrig_s1_5_multi_surp {w b x y G_R G_B : ℕ}
    (hw : 3 ≤ w) (hb : 3 * b < 2 * w) (hb1 : 1 ≤ b)
    (hx : x ≤ (2 * w + 1 + b) / 3) (hy : y ≤ (2 * w + 1 + b) / 5)
    (hsum : w + 2 ≤ x + y) (hG : b ≤ 6 * (G_R + G_B) + 1) :
    let E := x + y - 1 - w
    (∃ t, t ≤ 2 * w + 1 ∧ t < y + G_B ∧ (2 * w + 1 - t + (b - t)) / 3 < x + G_R ∧
      E + 1 ≤ w + G_R + G_B - (2 * w + 1 - t + (b - t)) / 3 - t) ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < x + G_R ∧ (2 * w + 1 - t + (b - t)) / 5 < y + G_B ∧
      E + 1 ≤ w + G_R + G_B - (2 * w + 1 - t + (b - t)) / 5 - t) := by
  intro E
  have hx3 : 3 * x ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_left 3 hx) (Nat.mul_div_le _ 3)
  have hy5 : 5 * y ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_left 5 hy) (Nat.mul_div_le _ 5)
  have hE_eq : E + w + 1 = x + y := by dsimp only [E]; omega
  clear hx hy
  by_cases hB :
      (2 * w + 1 + b < 5 * (y + G_B) → E + 1 + (2 * w + 1 + b) / 5 ≤ w + G_B + G_R) ∧
      (2 * w + 1 < b + 5 * (y + G_B) → 5 * (y + G_B) ≤ 2 * w + 1 + b →
        2 * (E + 1) + b + 1 + 2 * y ≤ 5 * (y + G_B) + 2 * G_R) ∧
      (b + 5 * (y + G_B) ≤ 2 * w + 1 → E + 1 + w + 1 + y ≤ 5 * (y + G_B) + G_R)
  · right
    have hres := smart_div_target (w := w) (B := b) (d := 5) (z := y) (opp := x)
      (G_s := G_B) (G_o := G_R) (tgt := E + 1) (by omega) (by omega) (by omega) (by omega)
      hB.1
      (fun h1 h2 => ⟨hB.2.1 h1 h2, by have := hB.2.1 h1 h2; linarith⟩)
      (fun h2 => ⟨hB.2.2 h2, by have := hB.2.2 h2; linarith⟩)
    rcases hres with ⟨t, h1, h2, h3, h4⟩
    exact ⟨t, h1, h2, h3, by rw [add_right_comm w G_R G_B]; exact h4⟩
  · left
    have hfB : (2 * w + 1 + b < 5 * (y + G_B) ∧ w + G_B + G_R < E + 1 + (2 * w + 1 + b) / 5) ∨
        (2 * w + 1 < b + 5 * (y + G_B) ∧ 5 * (y + G_B) ≤ 2 * w + 1 + b ∧
          5 * (y + G_B) + 2 * G_R < 2 * (E + 1) + b + 1 + 2 * y) ∨
        (b + 5 * (y + G_B) ≤ 2 * w + 1 ∧ 5 * (y + G_B) + G_R < E + 1 + w + 1 + y) := by
      by_contra hn; push Not at hn
      exact hB ⟨fun h0 => hn.1 h0, fun h1 h2 => hn.2.1 h1 h2, fun h2 => hn.2.2 h2⟩
    clear hB
    have hq5 := Nat.mul_div_le (2 * w + 1 + b) 5
    have hq3 := Nat.mul_div_le (2 * w + 1 + b) 3
    have h0R : 2 * w + 1 + b < 3 * (x + G_R) → E + 1 + (2 * w + 1 + b) / 3 ≤ w + G_R + G_B := by
      intro _; rcases hfB with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
    have h1R : 2 * w + 1 < b + 3 * (x + G_R) → 3 * (x + G_R) ≤ 2 * w + 1 + b →
        2 * (E + 1) + b + 1 + 2 * x ≤ 3 * (x + G_R) + 2 * G_B := by
      intro _ _; rcases hfB with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
    have h2R : b + 3 * (x + G_R) ≤ 2 * w + 1 → E + 1 + w + 1 + x ≤ 3 * (x + G_R) + G_B := by
      intro _; rcases hfB with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
    exact smart_div_target (w := w) (B := b) (d := 3) (z := x) (opp := y)
      (G_s := G_R) (G_o := G_B) (tgt := E + 1) le_rfl (by omega) (by omega) (by omega)
      h0R (fun h1 h2 => ⟨h1R h1 h2, by have := h1R h1 h2; linarith⟩)
      (fun h2 => ⟨h2R h2, by have := h2R h2; linarith⟩)

/-! ### 2. `s₁ = 3 (2, 2)` Triggered-on-`w₁` & Different-`K*` Arithmetic -/

/-- `s₁ = 3 (2, 2)` vs `s₂ = 4 (2, 3)` when `y₃ > q₃(K₁)`: `2 * (w + G - q₃) + bon ≥ E₃`. -/
lemma noTrig_s1_3_s2_4_trig_q3 {w b G bon : ℕ} (hw : 3 ≤ w) (hb : 3 * b < 2 * w)
    (hbon1 : 1 ≤ bon) (hbon2 : 1 ≤ b → 2 ≤ bon) (hG : b = 0 ∨ b ≤ 6 * G + 1) :
    2 * ((2 * w + 1 + b) / 3) - 1 - w ≤ 2 * (w + G - (2 * w + 1 + b) / 4) + bon := by
  have h3 := Nat.mul_div_le (2 * w + 1 + b) 3
  have h4 := Nat.mul_div_le (2 * w + 1 + b) 4
  rcases hG with rfl | hG
  · omega
  · by_cases hb0 : b = 0
    · subst hb0; omega
    · have := hbon2 (by omega); omega

set_option maxHeartbeats 600000 in
/-- `s₁ = 3 (2, 2)` vs `s₂ ≥ 5 (2, ≥ 4)` when `y₄ := countGe w₁.b' v₂ > q₄(K₁)` on `w₁`,
with `E₅ = x₂ + y₄ - 1 - w₁ ≤ (2*w₂+1+b₂)/3 + (2*w₂+1+b₂)/5 - 1 - w₂`:
either `w₁ + G - q₄(K₁) + bon ≥ E₃` (skip `3`) OR two-tier `h = 3` (`b₁ / 2`) pays `E₅`! -/
lemma noTrig_s1_3_s2_5_trig_q4 {w₁ b₁ x₂ y₂ y₄ w₂ b₂ G_R G_B bon : ℕ}
    (hw₁ : 3 ≤ w₁) (hw₂ : 3 ≤ w₂)
    (hb₁ : 3 * b₁ < 2 * w₁) (hb₁₂ : 3 * b₁ < 2 * w₂) (hb₂₁ : 3 * b₂ < 2 * w₁) (hb₂ : 3 * b₂ < 2 * w₂)
    (hbon1 : 1 ≤ bon) (hbon2 : 1 ≤ b₁ → 2 ≤ bon)
    (hx₂ : x₂ ≤ (2 * w₁ + 1 + b₁) / 3) (hy₂ : y₂ ≤ (2 * w₁ + 1 + b₁) / 3)
    (hy₄_gt : (2 * w₁ + 1 + b₁) / 5 < y₄) (hy₄_le : y₄ ≤ y₂)
    (hs₃ : w₁ + 2 ≤ x₂ + y₂) (hs₅ : w₁ + 2 ≤ x₂ + y₄)
    (hE₅_le : x₂ + y₄ - 1 - w₁ ≤ (2 * w₂ + 1 + b₂) / 3 + (2 * w₂ + 1 + b₂) / 5 - 1 - w₂)
    (hG : (b₁ = 0 ∧ w₁ = w₂ ∧ b₂ = 0) ∨
      (b₁ ≤ 6 * (G_R + G_B) + 1 ∧ (w₁ = w₂ ∧ b₁ = b₂ ∨ w₂ - (2 * w₂ + 1 + b₂) / 3 ≤ G_R + G_B))) :
    (x₂ + y₂ - 1 - w₁ ≤ (w₁ + G_R + G_B - (2 * w₁ + 1 + b₁) / 5) + bon) ∨
    (∃ t, t ≤ 2 * w₁ + 1 ∧ t < y₂ + G_B ∧
      (2 * w₁ + 1 - t + (b₁ / 2 - t)) / 3 < x₂ + G_R ∧
      x₂ + y₄ - 1 - w₁ ≤ w₁ + G_R + G_B - (2 * w₁ + 1 - t + (b₁ / 2 - t)) / 3 - t) ∨
    (∃ t, t ≤ 2 * w₁ + 1 ∧ t < x₂ + G_R ∧
      2 * w₁ + 1 - t + (b₁ / 2 - t) + 2 * (y₂ - y₄) < 5 * (y₂ + G_B) ∧
      x₂ + y₄ - 1 - w₁ ≤ w₁ + G_R + G_B - (2 * w₁ + 1 - t + (b₁ / 2 - t) + 2 * (y₂ - y₄)) / 5 - t) := by
  have hx23 : 3 * x₂ ≤ 2 * w₁ + 1 + b₁ := le_trans (Nat.mul_le_mul_left 3 hx₂) (Nat.mul_div_le _ 3)
  have hy23 : 3 * y₂ ≤ 2 * w₁ + 1 + b₁ := le_trans (Nat.mul_le_mul_left 3 hy₂) (Nat.mul_div_le _ 3)
  have hq5_1 := Nat.mul_div_le (2 * w₁ + 1 + b₁) 5
  have hq5_1u : 2 * w₁ + 1 + b₁ < 5 * y₄ := by omega
  have hq3_2 := Nat.mul_div_le (2 * w₂ + 1 + b₂) 3
  have hq5_2 := Nat.mul_div_le (2 * w₂ + 1 + b₂) 5
  have hE₃_eq : (x₂ + y₂ - 1 - w₁) + w₁ + 1 = x₂ + y₂ := by omega
  have hE₅_eq : (x₂ + y₄ - 1 - w₁) + w₁ + 1 = x₂ + y₄ := by omega
  have hdy : (y₂ - y₄) + y₄ = y₂ := by omega
  have hbh1 : 2 * (b₁ / 2) ≤ b₁ := by omega
  have hbh2 : b₁ ≤ 2 * (b₁ / 2) + 1 := by omega
  generalize x₂ + y₂ - 1 - w₁ = E₃ at hE₃_eq ⊢
  generalize x₂ + y₄ - 1 - w₁ = E₅ at hE₅_eq hE₅_le ⊢
  generalize y₂ - y₄ = d_y at hdy ⊢
  generalize b₁ / 2 = bh at hbh1 hbh2 ⊢
  clear hx₂ hy₂
  by_cases htriv : E₃ ≤ (w₁ + G_R + G_B - (2 * w₁ + 1 + b₁) / 5) + bon
  · exact Or.inl htriv
  right
  have htriv' : w₁ + G_R + G_B + bon < E₃ + (2 * w₁ + 1 + b₁) / 5 := by omega
  have hE₅_lin : 15 * E₅ + 7 ≤ w₂ + 8 * b₂ := by omega
  have hG' : (b₁ = 0 ∧ w₁ = w₂ ∧ b₂ = 0) ∨
      (b₁ ≤ 6 * (G_R + G_B) + 1 ∧ (w₁ = w₂ ∧ b₁ = b₂ ∨ w₂ ≤ (2 * w₂ + 1 + b₂) / 3 + G_R + G_B)) := by
    rcases hG with h | ⟨h1, h2 | h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨h1, Or.inl h2⟩
    · exact Or.inr ⟨h1, Or.inr (by omega)⟩
  clear hG htriv
  by_cases hB :
      (2 * w₁ + 1 < bh + (3 * y₂ + 2 * y₄ + 5 * G_B) → 3 * y₂ + 2 * y₄ + 5 * G_B ≤ 2 * w₁ + 1 + bh →
        2 * E₅ + bh + 1 + 2 * y₂ ≤ 3 * y₂ + 2 * y₄ + 5 * G_B + 2 * G_R) ∧
      (bh + (3 * y₂ + 2 * y₄ + 5 * G_B) ≤ 2 * w₁ + 1 →
        E₅ + w₁ + 1 + y₂ ≤ 3 * y₂ + 2 * y₄ + 5 * G_B + G_R)
  · right
    have h0B : E₅ + (2 * w₁ + 1 + bh + 2 * d_y) / 5 ≤ w₁ + G_B + G_R := by
      have h5 := Nat.mul_div_le (2 * w₁ + 1 + bh + 2 * d_y) 5
      rcases hG' with ⟨rfl, rfl, rfl⟩ | ⟨hG1, ⟨rfl, rfl⟩ | hG2⟩ <;> linarith
    have hres := smart_two_tier_target (w := w₁) (B := bh) (d := 5) (z := y₂) (opp := x₂)
      (G_s := G_B) (G_o := G_R) (c_diff := 2 * d_y) (S := 3 * y₂ + 2 * y₄ + 5 * G_B) (tgt := E₅)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun _ => h0B)
      (fun h1 h2 => ⟨hB.1 h1 h2, by have := hB.1 h1 h2; linarith⟩)
      (fun h2 => ⟨hB.2 h2, by have := hB.2 h2; linarith⟩)
    rcases hres with ⟨t, h1, h2, h3, h4⟩
    exact ⟨t, h1, h2, h3, by rw [add_right_comm w₁ G_R G_B]; exact h4⟩
  · left
    have hfB : (2 * w₁ + 1 < bh + (3 * y₂ + 2 * y₄ + 5 * G_B) ∧
          3 * y₂ + 2 * y₄ + 5 * G_B ≤ 2 * w₁ + 1 + bh ∧
          3 * y₂ + 2 * y₄ + 5 * G_B + 2 * G_R < 2 * E₅ + bh + 1 + 2 * y₂) ∨
        (bh + (3 * y₂ + 2 * y₄ + 5 * G_B) ≤ 2 * w₁ + 1 ∧
          3 * y₂ + 2 * y₄ + 5 * G_B + G_R < E₅ + w₁ + 1 + y₂) := by
      by_contra hn; push Not at hn; exact hB ⟨fun h1 h2 => hn.1 h1 h2, fun h2 => hn.2 h2⟩
    clear hB
    have h3R := Nat.mul_div_le (2 * w₁ + 1 + bh) 3
    have h0R : E₅ + (2 * w₁ + 1 + bh) / 3 ≤ w₁ + G_R + G_B := by
      rcases hfB with ⟨_, _, hf⟩ | ⟨_, hf⟩ <;>
        rcases hG' with ⟨rfl, rfl, rfl⟩ | ⟨hG1, ⟨rfl, rfl⟩ | hG2⟩ <;> linarith
    have h1R : 2 * w₁ + 1 < bh + 3 * (x₂ + G_R) → 3 * (x₂ + G_R) ≤ 2 * w₁ + 1 + bh →
        2 * E₅ + bh + 1 + 2 * x₂ ≤ 3 * (x₂ + G_R) + 2 * G_B := by
      intro _ _
      rcases hfB with ⟨_, _, hf⟩ | ⟨_, hf⟩ <;>
        rcases hG' with ⟨rfl, rfl, rfl⟩ | ⟨hG1, ⟨rfl, rfl⟩ | hG2⟩ <;> linarith
    have h2R : bh + 3 * (x₂ + G_R) ≤ 2 * w₁ + 1 → E₅ + w₁ + 1 + x₂ ≤ 3 * (x₂ + G_R) + G_B := by
      intro _
      rcases hfB with ⟨_, _, hf⟩ | ⟨_, hf⟩ <;>
        rcases hG' with ⟨rfl, rfl, rfl⟩ | ⟨hG1, ⟨rfl, rfl⟩ | hG2⟩ <;> linarith
    exact smart_div_target (w := w₁) (B := bh) (d := 3) (z := x₂) (opp := y₂)
      (G_s := G_R) (G_o := G_B) (tgt := E₅) le_rfl (by omega) (by omega) (by omega)
      (fun _ => h0R)
      (fun h1 h2 => ⟨h1R h1 h2, by have := h1R h1 h2; linarith⟩)
      (fun h2 => ⟨h2R h2, by have := h2R h2; linarith⟩)

set_option maxHeartbeats 600000 in
/-- `s₁ = 3 (2, 2)` vs `s₂ = 5 (3, 3)` when `x₃ > q₃(K₁)` on `w₁`:
either `w₁ + G - (2*w₁ + 1 + b₁/2)/4 + bon ≥ E₃` OR single-tier `h = 3` (`b₁/2`) pays `E₅`! -/
lemma noTrig_s1_3_s2_5_trig_33 {w₁ b₁ x₂ y₂ w₂ b₂ E₅ G_R G_B bon : ℕ}
    (hw₁ : 3 ≤ w₁) (hw₂ : 3 ≤ w₂)
    (hb₁ : 3 * b₁ < 2 * w₁) (hb₁₂ : 3 * b₁ < 2 * w₂) (hb₂₁ : 3 * b₂ < 2 * w₁) (hb₂ : 3 * b₂ < 2 * w₂)
    (hbon1 : 1 ≤ bon) (hbon2 : 1 ≤ b₁ → 2 ≤ bon)
    (hx₂ : x₂ ≤ (2 * w₁ + 1 + b₁) / 3) (hy₂ : y₂ ≤ (2 * w₁ + 1 + b₁) / 3)
    (hs₃ : w₁ + 2 ≤ x₂ + y₂)
    (hE₅_pos : 1 ≤ E₅) (hE₅_le : E₅ ≤ 2 * ((2 * w₂ + 1 + b₂) / 4) - 1 - w₂)
    (_hE₅_E₃ : E₅ ≤ x₂ + y₂ - 1 - w₁)
    (hG : (b₁ = 0 ∧ w₁ = w₂ ∧ b₂ = 0) ∨
      (b₁ ≤ 6 * (G_R + G_B) + 1 ∧ (w₁ = w₂ ∧ b₁ = b₂ ∨ w₂ - (2 * w₂ + 1 + b₂) / 3 ≤ G_R + G_B))) :
    (x₂ + y₂ - 1 - w₁ ≤ (w₁ + G_R + G_B - (2 * w₁ + 1 + b₁ / 2) / 4) + bon) ∨
    (E₅ + 1 ≤ bon) ∨
    (∃ t, t ≤ 2 * w₁ + 1 ∧ t < y₂ + G_B ∧
      (2 * w₁ + 1 - t + (b₁ / 2 - t)) / 3 < x₂ + G_R ∧
      E₅ + 1 ≤ (w₁ + G_R + G_B - (2 * w₁ + 1 - t + (b₁ / 2 - t)) / 3 - t) + bon) ∨
    (∃ t, t ≤ 2 * w₁ + 1 ∧ t < x₂ + G_R ∧
      (2 * w₁ + 1 - t + (b₁ / 2 - t)) / 3 < y₂ + G_B ∧
      E₅ + 1 ≤ (w₁ + G_R + G_B - (2 * w₁ + 1 - t + (b₁ / 2 - t)) / 3 - t) + bon) := by
  have hx23 : 3 * x₂ ≤ 2 * w₁ + 1 + b₁ := le_trans (Nat.mul_le_mul_left 3 hx₂) (Nat.mul_div_le _ 3)
  have hy23 : 3 * y₂ ≤ 2 * w₁ + 1 + b₁ := le_trans (Nat.mul_le_mul_left 3 hy₂) (Nat.mul_div_le _ 3)
  have hq4_1 := Nat.mul_div_le (2 * w₁ + 1 + b₁ / 2) 4
  have hq4_2 := Nat.mul_div_le (2 * w₂ + 1 + b₂) 4
  have hq3_2 := Nat.mul_div_le (2 * w₂ + 1 + b₂) 3
  have hE₃_eq : (x₂ + y₂ - 1 - w₁) + w₁ + 1 = x₂ + y₂ := by omega
  have hbh1 : 2 * (b₁ / 2) ≤ b₁ := by omega
  have hbh2 : b₁ ≤ 2 * (b₁ / 2) + 1 := by omega
  generalize x₂ + y₂ - 1 - w₁ = E₃ at hE₃_eq ⊢
  generalize b₁ / 2 = bh at hq4_1 hbh1 hbh2 ⊢
  clear hx₂ hy₂
  by_cases htriv1 : E₃ ≤ (w₁ + G_R + G_B - (2 * w₁ + 1 + bh) / 4) + bon
  · exact Or.inl htriv1
  right
  have htriv1' : w₁ + G_R + G_B + bon < E₃ + (2 * w₁ + 1 + bh) / 4 := by omega
  have hG' : (b₁ = 0 ∧ w₁ = w₂ ∧ b₂ = 0) ∨
      (b₁ ≤ 6 * (G_R + G_B) + 1 ∧ (w₁ = w₂ ∧ b₁ = b₂ ∨ w₂ ≤ (2 * w₂ + 1 + b₂) / 3 + G_R + G_B)) := by
    rcases hG with h | ⟨h1, h2 | h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨h1, Or.inl h2⟩
    · exact Or.inr ⟨h1, Or.inr (by omega)⟩
  clear hG htriv1
  by_cases htriv2 : E₅ + 1 ≤ bon
  · exact Or.inl htriv2
  right
  set tgt := E₅ + 1 - bon
  have ht_pos : 1 ≤ tgt := by dsimp only [tgt]; omega
  have ht_eq : tgt + bon = E₅ + 1 := by dsimp only [tgt]; omega
  clear_value tgt
  have hbon_b : b₁ = 0 ∧ 1 ≤ bon ∨ 1 ≤ b₁ ∧ 2 ≤ bon := by
    by_cases hb0 : b₁ = 0
    · exact Or.inl ⟨hb0, hbon1⟩
    · exact Or.inr ⟨by omega, hbon2 (by omega)⟩
  have hE₅_lin : 2 * E₅ + 1 ≤ b₂ := by omega
  by_cases hR :
      (2 * w₁ + 1 + bh < 3 * (x₂ + G_R) → tgt + (2 * w₁ + 1 + bh) / 3 ≤ w₁ + G_R + G_B) ∧
      (2 * w₁ + 1 < bh + 3 * (x₂ + G_R) → 3 * (x₂ + G_R) ≤ 2 * w₁ + 1 + bh →
        2 * tgt + bh + 1 + 2 * x₂ ≤ 3 * (x₂ + G_R) + 2 * G_B) ∧
      (bh + 3 * (x₂ + G_R) ≤ 2 * w₁ + 1 → tgt + w₁ + 1 + x₂ ≤ 3 * (x₂ + G_R) + G_B)
  · left
    have hres := smart_div_target (w := w₁) (B := bh) (d := 3) (z := x₂) (opp := y₂)
      (G_s := G_R) (G_o := G_B) (tgt := tgt) le_rfl (by omega) (by omega) (by omega)
      hR.1 (fun h1 h2 => ⟨hR.2.1 h1 h2, by have := hR.2.1 h1 h2; linarith⟩)
      (fun h2 => ⟨hR.2.2 h2, by have := hR.2.2 h2; linarith⟩)
    rcases hres with ⟨t, h1, h2, h3, h4⟩
    have h4' := add_le_sub_pos_l ht_pos h4
    refine ⟨t, h1, h2, h3, ?_⟩
    generalize (2 * w₁ + 1 - t + (bh - t)) / 3 = q at h4' ⊢; omega
  · right
    have hfR : (2 * w₁ + 1 + bh < 3 * (x₂ + G_R) ∧ w₁ + G_R + G_B < tgt + (2 * w₁ + 1 + bh) / 3) ∨
        (2 * w₁ + 1 < bh + 3 * (x₂ + G_R) ∧ 3 * (x₂ + G_R) ≤ 2 * w₁ + 1 + bh ∧
          3 * (x₂ + G_R) + 2 * G_B < 2 * tgt + bh + 1 + 2 * x₂) ∨
        (bh + 3 * (x₂ + G_R) ≤ 2 * w₁ + 1 ∧ 3 * (x₂ + G_R) + G_B < tgt + w₁ + 1 + x₂) := by
      by_contra hn; push Not at hn
      exact hR ⟨fun h0 => hn.1 h0, fun h1 h2 => hn.2.1 h1 h2, fun h2 => hn.2.2 h2⟩
    clear hR
    have hq3 := Nat.mul_div_le (2 * w₁ + 1 + bh) 3
    have h0B : 2 * w₁ + 1 + bh < 3 * (y₂ + G_B) → tgt + (2 * w₁ + 1 + bh) / 3 ≤ w₁ + G_B + G_R := by
      intro _
      rcases hbon_b with ⟨rfl, _⟩ | ⟨_, _⟩ <;>
        rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;>
        rcases hG' with ⟨_, rfl, rfl⟩ | ⟨hG1, ⟨rfl, rfl⟩ | hG2⟩ <;> linarith
    have h1B : 2 * w₁ + 1 < bh + 3 * (y₂ + G_B) → 3 * (y₂ + G_B) ≤ 2 * w₁ + 1 + bh →
        2 * tgt + bh + 1 + 2 * y₂ ≤ 3 * (y₂ + G_B) + 2 * G_R := by
      intro _ _
      rcases hbon_b with ⟨rfl, _⟩ | ⟨_, _⟩ <;>
        rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;>
        rcases hG' with ⟨_, rfl, rfl⟩ | ⟨hG1, ⟨rfl, rfl⟩ | hG2⟩ <;> linarith
    have h2B : bh + 3 * (y₂ + G_B) ≤ 2 * w₁ + 1 → tgt + w₁ + 1 + y₂ ≤ 3 * (y₂ + G_B) + G_R := by
      intro _
      rcases hbon_b with ⟨rfl, _⟩ | ⟨_, _⟩ <;>
        rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;>
        rcases hG' with ⟨_, rfl, rfl⟩ | ⟨hG1, ⟨rfl, rfl⟩ | hG2⟩ <;> linarith
    have hres := smart_div_target (w := w₁) (B := bh) (d := 3) (z := y₂) (opp := x₂)
      (G_s := G_B) (G_o := G_R) (tgt := tgt) le_rfl (by omega) (by omega) (by omega)
      h0B (fun h1 h2 => ⟨h1B h1 h2, by have := h1B h1 h2; linarith⟩)
      (fun h2 => ⟨h2B h2, by have := h2B h2; linarith⟩)
    rcases hres with ⟨t, h1, h2, h3, h4⟩
    have h4' := add_le_sub_pos_l ht_pos h4
    refine ⟨t, h1, h2, h3, ?_⟩
    generalize (2 * w₁ + 1 - t + (bh - t)) / 3 = q at h4' ⊢; omega

/-! ### 3. Case B2 (`M ≥ 2` Boundary Non-Fit) Arithmetic -/

/-- Case B2 (`M ≥ 3`, `y₀ > q_{M+1}`): `w + G - q_4 + bon ≥ E₅_max`. -/
lemma noTrig_caseB2_Mge3_ygt {w b G bon : ℕ} (_hw : 3 ≤ w) (hb : 3 * b < 2 * w)
    (hbon1 : 1 ≤ bon) (hbon2 : 1 ≤ b → 2 ≤ bon) (hG : b = 0 ∨ b ≤ 6 * G + 1) :
    (2 * w + 1 + b) / 3 + (2 * w + 1 + b) / 5 - 1 - w ≤
      (w + G - (2 * w + 1 + b) / 5) + bon := by
  have h3 := Nat.mul_div_le (2 * w + 1 + b) 3
  have h5 := Nat.mul_div_le (2 * w + 1 + b) 5
  rcases hG with rfl | hG
  · omega
  · by_cases hb0 : b = 0
    · subst hb0; omega
    · have := hbon2 (by omega); omega

set_option maxHeartbeats 600000 in
/-- Case B2 (`M = 2`, `y₀ > q₃`, `s₁ = 4 (2, 3)`): with ANY `E_s2 ≤ E₄`,
either `w + G - q₃ + E_s2 + bon ≥ E₄` (skip `4`) OR `w - 1 + E_s2 ≤ E₄ + 2 * surp_multi(4) + bon` (`double_tau_M2`)! -/
lemma noTrig_caseB2_M2_ygt {w b x₂ y₃ E_s2 G_R G_B bon : ℕ}
    (hw : 3 ≤ w) (hb : 3 * b < 2 * w)
    (hbon1 : 1 ≤ bon) (hbon2 : 1 ≤ b → 2 ≤ bon)
    (hx₂ : x₂ ≤ (2 * w + 1 + b) / 3) (hy₃ : y₃ ≤ (2 * w + 1 + b) / 4)
    (hs₄ : w + 2 ≤ x₂ + y₃) (_hEs2 : E_s2 ≤ x₂ + y₃ - 1 - w)
    (hG : b = 0 ∨ b ≤ 6 * (G_R + G_B) + 1) :
    let E₄ := x₂ + y₃ - 1 - w
    (E₄ ≤ (w + G_R + G_B - (2 * w + 1 + b) / 4) + E_s2 + bon) ∨
    (w - 1 + E_s2 ≤ E₄ + bon) ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < y₃ + G_B ∧ (2 * w + 1 - t + (b - t)) / 3 < x₂ + G_R ∧
      w - 1 + E_s2 ≤ E₄ + 2 * (w + G_R + G_B - (2 * w + 1 - t + (b - t)) / 3 - t) + bon) ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < x₂ + G_R ∧ (2 * w + 1 - t + (b - t)) / 4 < y₃ + G_B ∧
      w - 1 + E_s2 ≤ E₄ + 2 * (w + G_R + G_B - (2 * w + 1 - t + (b - t)) / 4 - t) + bon) := by
  intro E₄
  have hx23 : 3 * x₂ ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_left 3 hx₂) (Nat.mul_div_le _ 3)
  have hy34 : 4 * y₃ ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_left 4 hy₃) (Nat.mul_div_le _ 4)
  have hq4 := Nat.mul_div_le (2 * w + 1 + b) 4
  have hE₄_eq : E₄ + w + 1 = x₂ + y₃ := by dsimp only [E₄]; omega
  clear hx₂ hy₃
  by_cases h1 : E₄ ≤ (w + G_R + G_B - (2 * w + 1 + b) / 4) + E_s2 + bon
  · exact Or.inl h1
  right
  have h1' : w + G_R + G_B + E_s2 + bon < E₄ + (2 * w + 1 + b) / 4 := by omega
  by_cases h2 : w - 1 + E_s2 ≤ E₄ + bon
  · exact Or.inl h2
  right
  set need2 := w - 1 + E_s2 - E₄ - bon
  set tgt := (need2 + 1) / 2
  have ht_pos : 1 ≤ tgt := by dsimp only [tgt, need2]; omega
  have ht_hi : 2 * tgt ≤ need2 + 1 := by dsimp only [tgt]; omega
  have ht_lo : need2 ≤ 2 * tgt := by dsimp only [tgt]; omega
  have hnd_eq : need2 + E₄ + bon + 1 = w + E_s2 := by dsimp only [need2]; omega
  clear_value tgt need2
  clear h1 h2
  have hGbon : (b = 0 ∧ 1 ≤ bon) ∨ (1 ≤ b ∧ 2 ≤ bon ∧ b ≤ 6 * (G_R + G_B) + 1) := by
    by_cases hb0 : b = 0
    · exact Or.inl ⟨hb0, hbon1⟩
    · rcases hG with h0 | hG1
      · exact absurd h0 hb0
      · exact Or.inr ⟨by omega, hbon2 (by omega), hG1⟩
  clear hG hbon1 hbon2
  by_cases hR :
      (2 * w + 1 + b < 3 * (x₂ + G_R) → tgt + (2 * w + 1 + b) / 3 ≤ w + G_R + G_B) ∧
      (2 * w + 1 < b + 3 * (x₂ + G_R) → 3 * (x₂ + G_R) ≤ 2 * w + 1 + b →
        2 * tgt + b + 1 + 2 * x₂ ≤ 3 * (x₂ + G_R) + 2 * G_B) ∧
      (b + 3 * (x₂ + G_R) ≤ 2 * w + 1 → tgt + w + 1 + x₂ ≤ 3 * (x₂ + G_R) + G_B)
  · left
    have hres := smart_div_target (w := w) (B := b) (d := 3) (z := x₂) (opp := y₃)
      (G_s := G_R) (G_o := G_B) (tgt := tgt) le_rfl (by omega) (by omega) (by omega)
      hR.1 (fun ha hb' => ⟨hR.2.1 ha hb', by have := hR.2.1 ha hb'; linarith⟩)
      (fun ha => ⟨hR.2.2 ha, by have := hR.2.2 ha; linarith⟩)
    rcases hres with ⟨t, h1', h2', h3', h4'⟩
    have h4'' := add_le_sub_pos_l ht_pos h4'
    refine ⟨t, h1', h2', h3', ?_⟩
    generalize (2 * w + 1 - t + (b - t)) / 3 = q at h4'' ⊢; omega
  · right
    have hfR : (2 * w + 1 + b < 3 * (x₂ + G_R) ∧ w + G_R + G_B < tgt + (2 * w + 1 + b) / 3) ∨
        (2 * w + 1 < b + 3 * (x₂ + G_R) ∧ 3 * (x₂ + G_R) ≤ 2 * w + 1 + b ∧
          3 * (x₂ + G_R) + 2 * G_B < 2 * tgt + b + 1 + 2 * x₂) ∨
        (b + 3 * (x₂ + G_R) ≤ 2 * w + 1 ∧ 3 * (x₂ + G_R) + G_B < tgt + w + 1 + x₂) := by
      by_contra hn; push Not at hn
      exact hR ⟨fun h0 => hn.1 h0, fun ha hb' => hn.2.1 ha hb', fun ha => hn.2.2 ha⟩
    clear hR
    have hq3 := Nat.mul_div_le (2 * w + 1 + b) 3
    have h0B : 2 * w + 1 + b < 4 * (y₃ + G_B) → tgt + (2 * w + 1 + b) / 4 ≤ w + G_B + G_R := by
      intro _
      rcases hGbon with ⟨rfl, _⟩ | ⟨_, _, hG1⟩ <;>
        rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
    have h1B : 2 * w + 1 < b + 4 * (y₃ + G_B) → 4 * (y₃ + G_B) ≤ 2 * w + 1 + b →
        2 * tgt + b + 1 + 2 * y₃ ≤ 4 * (y₃ + G_B) + 2 * G_R := by
      intro _ _
      rcases hGbon with ⟨rfl, _⟩ | ⟨_, _, hG1⟩ <;>
        rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
    have h2B : b + 4 * (y₃ + G_B) ≤ 2 * w + 1 → tgt + w + 1 + y₃ ≤ 4 * (y₃ + G_B) + G_R := by
      intro _
      rcases hGbon with ⟨rfl, _⟩ | ⟨_, _, hG1⟩ <;>
        rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
    have hres := smart_div_target (w := w) (B := b) (d := 4) (z := y₃) (opp := x₂)
      (G_s := G_B) (G_o := G_R) (tgt := tgt) (by omega) (by omega) (by omega) (by omega)
      h0B (fun ha hb' => ⟨h1B ha hb', by have := h1B ha hb'; linarith⟩)
      (fun ha => ⟨h2B ha, by have := h2B ha; linarith⟩)
    rcases hres with ⟨t, h1', h2', h3', h4'⟩
    have h4'' := add_le_sub_pos_l ht_pos h4'
    refine ⟨t, h1', h2', h3', ?_⟩
    generalize (2 * w + 1 - t + (b - t)) / 4 = q at h4'' ⊢; omega

/-- Case B2 (`M ≥ 4`, `y₀ ≤ q_{M+1}`, `s₁ ≥ M + 2 ≥ 6`):
either `surp_Blue(w₀, d = M + 2) + bon ≥ E_{s₁}` OR `surp_multi(s₁) + bon ≥ y₀` OR `x₂ / 3 + bon ≥ E_{s₁}`! -/
lemma noTrig_caseB2_Mge4_yle {w b M x y y₀ G_R G_B s_red bon : ℕ}
    (hw : 3 ≤ w) (hb : 3 * b < 2 * w) (hM4 : 4 ≤ M)
    (hbon1 : 1 ≤ bon) (hbon2 : 1 ≤ b → 2 ≤ bon)
    (hx : x ≤ (2 * w + 1 + b) / 3) (hy : y ≤ (2 * w + 1 + b) / (M + 2))
    (hy₀ : y₀ ≤ (2 * w + 1 + b) / (M + 2))
    (hsum : w + 2 ≤ x + y) (hsr : x ≤ 3 * s_red + 1)
    (hG : b = 0 ∨ b ≤ 6 * (G_R + G_B) + 1) :
    let E := x + y - 1 - w
    (E ≤ s_red + bon) ∨
    (y₀ ≤ bon) ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < y + G_B ∧ (2 * w + 1 - t + (b - t)) / 3 < x + G_R ∧
      y₀ ≤ (w + G_R + G_B - (2 * w + 1 - t + (b - t)) / 3 - t) + bon) ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < x + G_R ∧ (2 * w + 1 - t + (b - t)) / (M + 2) < y + G_B ∧
      y₀ ≤ (w + G_R + G_B - (2 * w + 1 - t + (b - t)) / (M + 2) - t) + bon) := by
  intro E
  have hx3 : 3 * x ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_left 3 hx) (Nat.mul_div_le _ 3)
  have hyM : (M + 2) * y ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_left (M + 2) hy) (Nat.mul_div_le _ (M + 2))
  have hy6 : 6 * y ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_right y (by omega : 6 ≤ M + 2)) hyM
  have hy0M : (M + 2) * y₀ ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_left (M + 2) hy₀) (Nat.mul_div_le _ (M + 2))
  have hy06 : 6 * y₀ ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_right y₀ (by omega : 6 ≤ M + 2)) hy0M
  have hE_eq : E + w + 1 = x + y := by dsimp only [E]; omega
  clear hx hy hy₀
  by_cases h1 : E ≤ s_red + bon
  · exact Or.inl h1
  right
  by_cases h2 : y₀ ≤ bon
  · exact Or.inl h2
  right
  set tgt := y₀ - bon
  have ht_pos : 1 ≤ tgt := by dsimp only [tgt]; omega
  have ht_eq : tgt + bon = y₀ := by dsimp only [tgt]; omega
  clear_value tgt
  have hbon_b : b = 0 ∧ 1 ≤ bon ∨ 1 ≤ b ∧ 2 ≤ bon := by
    by_cases hb0 : b = 0
    · exact Or.inl ⟨hb0, hbon1⟩
    · exact Or.inr ⟨by omega, hbon2 (by omega)⟩
  by_cases hR :
      (2 * w + 1 + b < 3 * (x + G_R) → tgt + (2 * w + 1 + b) / 3 ≤ w + G_R + G_B) ∧
      (2 * w + 1 < b + 3 * (x + G_R) → 3 * (x + G_R) ≤ 2 * w + 1 + b →
        2 * tgt + b + 1 + 2 * x ≤ 3 * (x + G_R) + 2 * G_B) ∧
      (b + 3 * (x + G_R) ≤ 2 * w + 1 → tgt + w + 1 + x ≤ 3 * (x + G_R) + G_B)
  · left
    have hres := smart_div_target (w := w) (B := b) (d := 3) (z := x) (opp := y)
      (G_s := G_R) (G_o := G_B) (tgt := tgt) le_rfl (by omega) (by omega) (by omega)
      hR.1 (fun ha hb' => ⟨hR.2.1 ha hb', by have := hR.2.1 ha hb'; linarith⟩)
      (fun ha => ⟨hR.2.2 ha, by have := hR.2.2 ha; linarith⟩)
    rcases hres with ⟨t, h1', h2', h3', h4'⟩
    have h4'' := add_le_sub_pos_l ht_pos h4'
    refine ⟨t, h1', h2', h3', ?_⟩
    generalize (2 * w + 1 - t + (b - t)) / 3 = q at h4'' ⊢; omega
  · right
    have hfR : (2 * w + 1 + b < 3 * (x + G_R) ∧ w + G_R + G_B < tgt + (2 * w + 1 + b) / 3) ∨
        (2 * w + 1 < b + 3 * (x + G_R) ∧ 3 * (x + G_R) ≤ 2 * w + 1 + b ∧
          3 * (x + G_R) + 2 * G_B < 2 * tgt + b + 1 + 2 * x) ∨
        (b + 3 * (x + G_R) ≤ 2 * w + 1 ∧ 3 * (x + G_R) + G_B < tgt + w + 1 + x) := by
      by_contra hn; push Not at hn
      exact hR ⟨fun h0 => hn.1 h0, fun ha hb' => hn.2.1 ha hb', fun ha => hn.2.2 ha⟩
    clear hR
    have hq3 := Nat.mul_div_le (2 * w + 1 + b) 3
    have hqM := Nat.mul_div_le (2 * w + 1 + b) (M + 2)
    have hq6 : 6 * ((2 * w + 1 + b) / (M + 2)) ≤ 2 * w + 1 + b :=
      le_trans (Nat.mul_le_mul_right _ (by omega : 6 ≤ M + 2)) hqM
    have h6yM : 6 * (y + G_B) ≤ (M + 2) * (y + G_B) := Nat.mul_le_mul_right _ (by omega)
    have h0B : 2 * w + 1 + b < (M + 2) * (y + G_B) → tgt + (2 * w + 1 + b) / (M + 2) ≤ w + G_B + G_R := by
      intro _
      rcases hbon_b with ⟨rfl, _⟩ | ⟨_, _⟩ <;> rcases hG with hb0 | hG <;>
        rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
    have h1B : 2 * w + 1 < b + (M + 2) * (y + G_B) → (M + 2) * (y + G_B) ≤ 2 * w + 1 + b →
        2 * tgt + b + 1 + 2 * y ≤ (M + 2) * (y + G_B) + 2 * G_R := by
      intro _ _
      rcases hbon_b with ⟨rfl, _⟩ | ⟨_, _⟩ <;> rcases hG with hb0 | hG <;>
        rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
    have h2B : b + (M + 2) * (y + G_B) ≤ 2 * w + 1 → tgt + w + 1 + y ≤ (M + 2) * (y + G_B) + G_R := by
      intro _
      rcases hbon_b with ⟨rfl, _⟩ | ⟨_, _⟩ <;> rcases hG with hb0 | hG <;>
        rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
    have hres := smart_div_target (w := w) (B := b) (d := M + 2) (z := y) (opp := x)
      (G_s := G_B) (G_o := G_R) (tgt := tgt) (by omega) (by omega) (by omega) (by omega)
      h0B (fun ha hb' => ⟨h1B ha hb', by have := h1B ha hb'; linarith⟩)
      (fun ha => ⟨h2B ha, by have := h2B ha; linarith⟩)
    rcases hres with ⟨t, h1', h2', h3', h4'⟩
    have h4'' := add_le_sub_pos_l ht_pos h4'
    refine ⟨t, h1', h2', h3', ?_⟩
    generalize (2 * w + 1 - t + (b - t)) / (M + 2) = q at h4'' ⊢; omega

set_option maxHeartbeats 600000 in
/-- `s₁ = 4 (2, 3)` vs `s₂ = 5 (3, 3)` triggered at `b₁ / 2`:
either `w₁ + G - (2*w₁ + 1 + b₁/2)/4 + bon ≥ E₄` (skip `4`) OR `surp_multi(4) + bon ≥ E₅` (skip `5`)! -/
lemma noTrig_s1_4_s2_5_trig_33 {w₁ b₁ x₂ y₃ w₂ b₂ E₅ G_R G_B bon : ℕ}
    (hw₁ : 3 ≤ w₁) (hw₂ : 3 ≤ w₂)
    (hb₁ : 3 * b₁ < 2 * w₁) (hb₁₂ : 3 * b₁ < 2 * w₂) (hb₂₁ : 3 * b₂ < 2 * w₁) (hb₂ : 3 * b₂ < 2 * w₂)
    (hbon1 : 1 ≤ bon) (hbon2 : 1 ≤ b₁ → 2 ≤ bon)
    (hx₂ : x₂ ≤ (2 * w₁ + 1 + b₁) / 3) (hy₃ : y₃ ≤ (2 * w₁ + 1 + b₁) / 4)
    (hs₄ : w₁ + 2 ≤ x₂ + y₃)
    (hE₅_pos : 1 ≤ E₅) (hE₅_le : E₅ ≤ 2 * ((2 * w₂ + 1 + b₂) / 4) - 1 - w₂)
    (hG : (b₁ = 0 ∧ w₁ = w₂ ∧ b₂ = 0) ∨
      (b₁ ≤ 6 * (G_R + G_B) + 1 ∧ (w₁ = w₂ ∧ b₁ = b₂ ∨ w₂ - (2 * w₂ + 1 + b₂) / 3 ≤ G_R + G_B))) :
    (x₂ + y₃ - 1 - w₁ ≤ (w₁ + G_R + G_B - (2 * w₁ + 1 + b₁ / 2) / 4) + bon) ∨
    (E₅ ≤ bon) ∨
    (∃ t, t ≤ 2 * w₁ + 1 ∧ t < y₃ + G_B ∧
      (2 * w₁ + 1 - t + (b₁ - t)) / 3 < x₂ + G_R ∧
      E₅ ≤ (w₁ + G_R + G_B - (2 * w₁ + 1 - t + (b₁ - t)) / 3 - t) + bon) ∨
    (∃ t, t ≤ 2 * w₁ + 1 ∧ t < x₂ + G_R ∧
      (2 * w₁ + 1 - t + (b₁ - t)) / 4 < y₃ + G_B ∧
      E₅ ≤ (w₁ + G_R + G_B - (2 * w₁ + 1 - t + (b₁ - t)) / 4 - t) + bon) := by
  have hx23 : 3 * x₂ ≤ 2 * w₁ + 1 + b₁ := le_trans (Nat.mul_le_mul_left 3 hx₂) (Nat.mul_div_le _ 3)
  have hy34 : 4 * y₃ ≤ 2 * w₁ + 1 + b₁ := le_trans (Nat.mul_le_mul_left 4 hy₃) (Nat.mul_div_le _ 4)
  have hq4_1 := Nat.mul_div_le (2 * w₁ + 1 + b₁ / 2) 4
  have hq4_2 := Nat.mul_div_le (2 * w₂ + 1 + b₂) 4
  have hq3_2 := Nat.mul_div_le (2 * w₂ + 1 + b₂) 3
  have hE₄_eq : (x₂ + y₃ - 1 - w₁) + w₁ + 1 = x₂ + y₃ := by omega
  have hbh1 : 2 * (b₁ / 2) ≤ b₁ := by omega
  have hbh2 : b₁ ≤ 2 * (b₁ / 2) + 1 := by omega
  generalize x₂ + y₃ - 1 - w₁ = E₄ at hE₄_eq ⊢
  generalize b₁ / 2 = bh at hq4_1 hbh1 hbh2 ⊢
  clear hx₂ hy₃
  by_cases htriv1 : E₄ ≤ (w₁ + G_R + G_B - (2 * w₁ + 1 + bh) / 4) + bon
  · exact Or.inl htriv1
  right
  have htriv1' : w₁ + G_R + G_B + bon < E₄ + (2 * w₁ + 1 + bh) / 4 := by omega
  have hG' : (b₁ = 0 ∧ w₁ = w₂ ∧ b₂ = 0) ∨
      (b₁ ≤ 6 * (G_R + G_B) + 1 ∧ (w₁ = w₂ ∧ b₁ = b₂ ∨ w₂ ≤ (2 * w₂ + 1 + b₂) / 3 + G_R + G_B)) := by
    rcases hG with h | ⟨h1, h2 | h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨h1, Or.inl h2⟩
    · exact Or.inr ⟨h1, Or.inr (by omega)⟩
  clear hG htriv1
  by_cases htriv2 : E₅ ≤ bon
  · exact Or.inl htriv2
  right
  set tgt := E₅ - bon
  have ht_pos : 1 ≤ tgt := by dsimp only [tgt]; omega
  have ht_eq : tgt + bon = E₅ := by dsimp only [tgt]; omega
  clear_value tgt
  have hbon_b : b₁ = 0 ∧ 1 ≤ bon ∨ 1 ≤ b₁ ∧ 2 ≤ bon := by
    by_cases hb0 : b₁ = 0
    · exact Or.inl ⟨hb0, hbon1⟩
    · exact Or.inr ⟨by omega, hbon2 (by omega)⟩
  have hE₅_lin : 2 * E₅ + 1 ≤ b₂ := by omega
  by_cases hR :
      (2 * w₁ + 1 + b₁ < 3 * (x₂ + G_R) → tgt + (2 * w₁ + 1 + b₁) / 3 ≤ w₁ + G_R + G_B) ∧
      (2 * w₁ + 1 < b₁ + 3 * (x₂ + G_R) → 3 * (x₂ + G_R) ≤ 2 * w₁ + 1 + b₁ →
        2 * tgt + b₁ + 1 + 2 * x₂ ≤ 3 * (x₂ + G_R) + 2 * G_B) ∧
      (b₁ + 3 * (x₂ + G_R) ≤ 2 * w₁ + 1 → tgt + w₁ + 1 + x₂ ≤ 3 * (x₂ + G_R) + G_B)
  · left
    have hres := smart_div_target (w := w₁) (B := b₁) (d := 3) (z := x₂) (opp := y₃)
      (G_s := G_R) (G_o := G_B) (tgt := tgt) le_rfl (by omega) (by omega) (by omega)
      hR.1 (fun h1 h2 => ⟨hR.2.1 h1 h2, by have := hR.2.1 h1 h2; linarith⟩)
      (fun h2 => ⟨hR.2.2 h2, by have := hR.2.2 h2; linarith⟩)
    rcases hres with ⟨t, h1, h2, h3, h4⟩
    have h4' := add_le_sub_pos_l ht_pos h4
    refine ⟨t, h1, h2, h3, ?_⟩
    generalize (2 * w₁ + 1 - t + (b₁ - t)) / 3 = q at h4' ⊢; omega
  · right
    have hfR : (2 * w₁ + 1 + b₁ < 3 * (x₂ + G_R) ∧ w₁ + G_R + G_B < tgt + (2 * w₁ + 1 + b₁) / 3) ∨
        (2 * w₁ + 1 < b₁ + 3 * (x₂ + G_R) ∧ 3 * (x₂ + G_R) ≤ 2 * w₁ + 1 + b₁ ∧
          3 * (x₂ + G_R) + 2 * G_B < 2 * tgt + b₁ + 1 + 2 * x₂) ∨
        (b₁ + 3 * (x₂ + G_R) ≤ 2 * w₁ + 1 ∧ 3 * (x₂ + G_R) + G_B < tgt + w₁ + 1 + x₂) := by
      by_contra hn; push Not at hn
      exact hR ⟨fun h0 => hn.1 h0, fun h1 h2 => hn.2.1 h1 h2, fun h2 => hn.2.2 h2⟩
    clear hR
    have hq3 := Nat.mul_div_le (2 * w₁ + 1 + b₁) 3
    have hq4 := Nat.mul_div_le (2 * w₁ + 1 + b₁) 4
    have h0B : 2 * w₁ + 1 + b₁ < 4 * (y₃ + G_B) → tgt + (2 * w₁ + 1 + b₁) / 4 ≤ w₁ + G_B + G_R := by
      intro _
      rcases hbon_b with ⟨rfl, _⟩ | ⟨_, _⟩ <;>
        rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;>
        rcases hG' with ⟨_, rfl, rfl⟩ | ⟨hG1, ⟨rfl, rfl⟩ | hG2⟩ <;> linarith
    have h1B : 2 * w₁ + 1 < b₁ + 4 * (y₃ + G_B) → 4 * (y₃ + G_B) ≤ 2 * w₁ + 1 + b₁ →
        2 * tgt + b₁ + 1 + 2 * y₃ ≤ 4 * (y₃ + G_B) + 2 * G_R := by
      intro _ _
      rcases hbon_b with ⟨rfl, _⟩ | ⟨_, _⟩ <;>
        rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;>
        rcases hG' with ⟨_, rfl, rfl⟩ | ⟨hG1, ⟨rfl, rfl⟩ | hG2⟩ <;> linarith
    have h2B : b₁ + 4 * (y₃ + G_B) ≤ 2 * w₁ + 1 → tgt + w₁ + 1 + y₃ ≤ 4 * (y₃ + G_B) + G_R := by
      intro _
      rcases hbon_b with ⟨rfl, _⟩ | ⟨_, _⟩ <;>
        rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;>
        rcases hG' with ⟨_, rfl, rfl⟩ | ⟨hG1, ⟨rfl, rfl⟩ | hG2⟩ <;> linarith
    have hres := smart_div_target (w := w₁) (B := b₁) (d := 4) (z := y₃) (opp := x₂)
      (G_s := G_B) (G_o := G_R) (tgt := tgt) (by omega) (by omega) (by omega) (by omega)
      h0B (fun h1 h2 => ⟨h1B h1 h2, by have := h1B h1 h2; linarith⟩)
      (fun h2 => ⟨h2B h2, by have := h2B h2; linarith⟩)
    rcases hres with ⟨t, h1, h2, h3, h4⟩
    have h4' := add_le_sub_pos_l ht_pos h4
    refine ⟨t, h1, h2, h3, ?_⟩
    generalize (2 * w₁ + 1 - t + (b₁ - t)) / 4 = q at h4' ⊢; omega

set_option maxHeartbeats 600000 in
/-- Case B2 (`M = 2`, `y₀ ≤ q₃`, `s₁ = 4 (2, 3)`): with ANY `E_s2 ≤ E₄`,
either `s_red + E_s2 + bon ≥ E₄` (skip `4`) OR `y₀ + E_s2 ≤ E₄ + 2 * surp_multi(4) + bon` (`double_tau_M2`)! -/
lemma noTrig_caseB2_M2_yle {w b x₂ y₃ y₀ E_s2 G_R G_B s_red bon : ℕ}
    (hw : 3 ≤ w) (hb : 3 * b < 2 * w)
    (hbon1 : 1 ≤ bon) (hbon2 : 1 ≤ b → 2 ≤ bon)
    (hx₂ : x₂ ≤ (2 * w + 1 + b) / 3) (hy₃ : y₃ ≤ (2 * w + 1 + b) / 4)
    (hy₀ : y₀ ≤ (2 * w + 1 + b) / 4)
    (hs₄ : w + 2 ≤ x₂ + y₃) (_hEs2 : E_s2 ≤ x₂ + y₃ - 1 - w)
    (hsr : x₂ ≤ 3 * s_red + 1)
    (hG : b = 0 ∨ b ≤ 6 * (G_R + G_B) + 1) :
    let E₄ := x₂ + y₃ - 1 - w
    (E₄ ≤ s_red + E_s2 + bon) ∨
    (y₀ + E_s2 ≤ E₄ + bon) ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < y₃ + G_B ∧ (2 * w + 1 - t + (b - t)) / 3 < x₂ + G_R ∧
      y₀ + E_s2 ≤ E₄ + 2 * (w + G_R + G_B - (2 * w + 1 - t + (b - t)) / 3 - t) + bon) ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < x₂ + G_R ∧ (2 * w + 1 - t + (b - t)) / 4 < y₃ + G_B ∧
      y₀ + E_s2 ≤ E₄ + 2 * (w + G_R + G_B - (2 * w + 1 - t + (b - t)) / 4 - t) + bon) := by
  intro E₄
  have hx23 : 3 * x₂ ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_left 3 hx₂) (Nat.mul_div_le _ 3)
  have hy34 : 4 * y₃ ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_left 4 hy₃) (Nat.mul_div_le _ 4)
  have hy04 : 4 * y₀ ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_left 4 hy₀) (Nat.mul_div_le _ 4)
  have hE₄_eq : E₄ + w + 1 = x₂ + y₃ := by dsimp only [E₄]; omega
  clear hx₂ hy₃ hy₀
  by_cases h1 : E₄ ≤ s_red + E_s2 + bon
  · exact Or.inl h1
  right
  by_cases h2 : y₀ + E_s2 ≤ E₄ + bon
  · exact Or.inl h2
  right
  set need2 := y₀ + E_s2 - E₄ - bon
  set tgt := (need2 + 1) / 2
  have ht_pos : 1 ≤ tgt := by dsimp only [tgt, need2]; omega
  have ht_hi : 2 * tgt ≤ need2 + 1 := by dsimp only [tgt]; omega
  have ht_lo : need2 ≤ 2 * tgt := by dsimp only [tgt]; omega
  have hnd_eq : need2 + E₄ + bon = y₀ + E_s2 := by dsimp only [need2]; omega
  clear_value tgt need2
  have hbon_b : b = 0 ∧ 1 ≤ bon ∨ 1 ≤ b ∧ 2 ≤ bon := by
    by_cases hb0 : b = 0
    · exact Or.inl ⟨hb0, hbon1⟩
    · exact Or.inr ⟨by omega, hbon2 (by omega)⟩
  by_cases hR :
      (2 * w + 1 + b < 3 * (x₂ + G_R) → tgt + (2 * w + 1 + b) / 3 ≤ w + G_R + G_B) ∧
      (2 * w + 1 < b + 3 * (x₂ + G_R) → 3 * (x₂ + G_R) ≤ 2 * w + 1 + b →
        2 * tgt + b + 1 + 2 * x₂ ≤ 3 * (x₂ + G_R) + 2 * G_B) ∧
      (b + 3 * (x₂ + G_R) ≤ 2 * w + 1 → tgt + w + 1 + x₂ ≤ 3 * (x₂ + G_R) + G_B)
  · left
    have hres := smart_div_target (w := w) (B := b) (d := 3) (z := x₂) (opp := y₃)
      (G_s := G_R) (G_o := G_B) (tgt := tgt) le_rfl (by omega) (by omega) (by omega)
      hR.1 (fun ha hb' => ⟨hR.2.1 ha hb', by have := hR.2.1 ha hb'; linarith⟩)
      (fun ha => ⟨hR.2.2 ha, by have := hR.2.2 ha; linarith⟩)
    rcases hres with ⟨t, h1', h2', h3', h4'⟩
    have h4'' := add_le_sub_pos_l ht_pos h4'
    refine ⟨t, h1', h2', h3', ?_⟩
    generalize (2 * w + 1 - t + (b - t)) / 3 = q at h4'' ⊢; omega
  · right
    have hfR : (2 * w + 1 + b < 3 * (x₂ + G_R) ∧ w + G_R + G_B < tgt + (2 * w + 1 + b) / 3) ∨
        (2 * w + 1 < b + 3 * (x₂ + G_R) ∧ 3 * (x₂ + G_R) ≤ 2 * w + 1 + b ∧
          3 * (x₂ + G_R) + 2 * G_B < 2 * tgt + b + 1 + 2 * x₂) ∨
        (b + 3 * (x₂ + G_R) ≤ 2 * w + 1 ∧ 3 * (x₂ + G_R) + G_B < tgt + w + 1 + x₂) := by
      by_contra hn; push Not at hn
      exact hR ⟨fun h0 => hn.1 h0, fun ha hb' => hn.2.1 ha hb', fun ha => hn.2.2 ha⟩
    clear hR
    have hq3 := Nat.mul_div_le (2 * w + 1 + b) 3
    have hq4 := Nat.mul_div_le (2 * w + 1 + b) 4
    have h0B : 2 * w + 1 + b < 4 * (y₃ + G_B) → tgt + (2 * w + 1 + b) / 4 ≤ w + G_B + G_R := by
      intro _
      rcases hbon_b with ⟨rfl, _⟩ | ⟨_, _⟩ <;> rcases hG with hb0 | hG <;>
        rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
    have h1B : 2 * w + 1 < b + 4 * (y₃ + G_B) → 4 * (y₃ + G_B) ≤ 2 * w + 1 + b →
        2 * tgt + b + 1 + 2 * y₃ ≤ 4 * (y₃ + G_B) + 2 * G_R := by
      intro _ _
      rcases hbon_b with ⟨rfl, _⟩ | ⟨_, _⟩ <;> rcases hG with hb0 | hG <;>
        rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
    have h2B : b + 4 * (y₃ + G_B) ≤ 2 * w + 1 → tgt + w + 1 + y₃ ≤ 4 * (y₃ + G_B) + G_R := by
      intro _
      rcases hbon_b with ⟨rfl, _⟩ | ⟨_, _⟩ <;> rcases hG with hb0 | hG <;>
        rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
    have hres := smart_div_target (w := w) (B := b) (d := 4) (z := y₃) (opp := x₂)
      (G_s := G_B) (G_o := G_R) (tgt := tgt) (by omega) (by omega) (by omega) (by omega)
      h0B (fun ha hb' => ⟨h1B ha hb', by have := h1B ha hb'; linarith⟩)
      (fun ha => ⟨h2B ha, by have := h2B ha; linarith⟩)
    rcases hres with ⟨t, h1', h2', h3', h4'⟩
    have h4'' := add_le_sub_pos_l ht_pos h4'
    refine ⟨t, h1', h2', h3', ?_⟩
    generalize (2 * w + 1 - t + (b - t)) / 4 = q at h4'' ⊢; omega

set_option maxHeartbeats 600000 in
/-- Case B2 (`M = 3`, `y₀ ≤ q₄`, `s₁ = 5 (2, 4)`): with `2 * b ≤ w ∨ w ≤ 36 * S_ex`,
either `s_red + S_ex + bon ≥ E₅` OR `surp_Blue(w₀, d = 5, G = 0) + S_ex + bon ≥ E₅`
OR `surp_multi(5) + S_ex + bon ≥ y₀`! -/
lemma noTrig_caseB2_M3_yle {w b x₂ y₄ x₀ y₀ G_R G_B s_red S_ex bon : ℕ}
    (hw : 3 ≤ w) (hb : 3 * b < 2 * w)
    (hbon1 : 1 ≤ bon) (hbon2 : 1 ≤ b → 2 ≤ bon)
    (hx₂ : x₂ ≤ (2 * w + 1 + b) / 3) (hy₄ : y₄ ≤ (2 * w + 1 + b) / 5)
    (hx₀_le : x₀ ≤ w) (hy₀ : y₀ ≤ (2 * w + 1 + b) / 5)
    (hs₅ : w + 2 ≤ x₂ + y₄) (hs₄ : w + 2 ≤ x₀ + y₀)
    (hE5_le4 : x₂ + y₄ ≤ x₀ + y₀)
    (hsr : x₂ ≤ 3 * s_red + 1)
    (hG : b = 0 ∨ b ≤ 6 * (G_R + G_B) + 1)
    (hS : 2 * b ≤ w ∨ w ≤ 36 * S_ex) :
    let E₅ := x₂ + y₄ - 1 - w
    let E₄ := x₀ + y₀ - 1 - w
    (E₅ ≤ s_red + S_ex + bon) ∨
    (E₄ ≤ S_ex + bon) ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < x₀ ∧ (2 * w + 1 - t + (b - t)) / 5 < y₀ ∧
      E₅ ≤ (w - (2 * w + 1 - t + (b - t)) / 5 - t) + S_ex + bon) ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < y₄ + G_B ∧ (2 * w + 1 - t + (b - t)) / 3 < x₂ + G_R ∧
      E₄ ≤ (w + G_R + G_B - (2 * w + 1 - t + (b - t)) / 3 - t) + S_ex + bon) ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < x₂ + G_R ∧ (2 * w + 1 - t + (b - t)) / 5 < y₄ + G_B ∧
      E₄ ≤ (w + G_R + G_B - (2 * w + 1 - t + (b - t)) / 5 - t) + S_ex + bon) := by
  intro E₅ E₄
  have hx23 : 3 * x₂ ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_left 3 hx₂) (Nat.mul_div_le _ 3)
  have hy45 : 5 * y₄ ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_left 5 hy₄) (Nat.mul_div_le _ 5)
  have hy05 : 5 * y₀ ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_left 5 hy₀) (Nat.mul_div_le _ 5)
  have hE₅_eq : E₅ + w + 1 = x₂ + y₄ := by dsimp only [E₅]; omega
  have hE₄_eq : E₄ + w + 1 = x₀ + y₀ := by dsimp only [E₄]; omega
  clear hx₂ hy₄ hy₀
  by_cases h1 : E₅ ≤ s_red + S_ex + bon
  · exact Or.inl h1
  right
  by_cases h2 : E₄ ≤ S_ex + bon
  · exact Or.inl h2
  right
  set tgt1 := E₅ - (S_ex + bon)
  have ht1_pos : 1 ≤ tgt1 := by dsimp only [tgt1]; omega
  have ht1_eq : tgt1 + S_ex + bon = E₅ := by dsimp only [tgt1]; omega
  set tgt2 := E₄ - (S_ex + bon)
  have ht2_pos : 1 ≤ tgt2 := by dsimp only [tgt2]; omega
  have ht2_eq : tgt2 + S_ex + bon = E₄ := by dsimp only [tgt2]; omega
  clear_value tgt1 tgt2
  have hbon_b : b = 0 ∧ 1 ≤ bon ∨ 1 ≤ b ∧ 2 ≤ bon := by
    by_cases hb0 : b = 0
    · exact Or.inl ⟨hb0, hbon1⟩
    · exact Or.inr ⟨by omega, hbon2 (by omega)⟩
  by_cases hB0 :
      (2 * w + 1 < b + 5 * y₀ → 5 * y₀ ≤ 2 * w + 1 + b → 2 * tgt1 + b + 1 + 2 * y₀ ≤ 5 * y₀) ∧
      (b + 5 * y₀ ≤ 2 * w + 1 → tgt1 + w + 1 + y₀ ≤ 5 * y₀)
  · left
    have hres := smart_div_target (w := w) (B := b) (d := 5) (z := y₀) (opp := x₀)
      (G_s := 0) (G_o := 0) (tgt := tgt1) (by omega) (by omega) (by omega) (by omega)
      (fun h0 => by omega)
      (fun ha hb' => ⟨by simpa using hB0.1 ha hb', by have := hB0.1 ha hb'; linarith⟩)
      (fun ha => ⟨by simpa using hB0.2 ha, by have := hB0.2 ha; linarith⟩)
    rcases hres with ⟨t, h1', h2', h3', h4'⟩
    simp only [add_zero] at h2' h3' h4'
    have h4'' := add_le_sub_pos_l ht1_pos h4'
    refine ⟨t, h1', h2', h3', ?_⟩
    generalize (2 * w + 1 - t + (b - t)) / 5 = q at h4'' ⊢; omega
  · right
    have hfB0 : (2 * w + 1 < b + 5 * y₀ ∧ 5 * y₀ ≤ 2 * w + 1 + b ∧ 5 * y₀ < 2 * tgt1 + b + 1 + 2 * y₀) ∨
        (b + 5 * y₀ ≤ 2 * w + 1 ∧ 5 * y₀ < tgt1 + w + 1 + y₀) := by
      by_contra hn; push Not at hn; exact hB0 ⟨fun ha hb' => hn.1 ha hb', fun ha => hn.2 ha⟩
    clear hB0
    by_cases hR :
        (2 * w + 1 + b < 3 * (x₂ + G_R) → tgt2 + (2 * w + 1 + b) / 3 ≤ w + G_R + G_B) ∧
        (2 * w + 1 < b + 3 * (x₂ + G_R) → 3 * (x₂ + G_R) ≤ 2 * w + 1 + b →
          2 * tgt2 + b + 1 + 2 * x₂ ≤ 3 * (x₂ + G_R) + 2 * G_B) ∧
        (b + 3 * (x₂ + G_R) ≤ 2 * w + 1 → tgt2 + w + 1 + x₂ ≤ 3 * (x₂ + G_R) + G_B)
    · left
      have hres := smart_div_target (w := w) (B := b) (d := 3) (z := x₂) (opp := y₄)
        (G_s := G_R) (G_o := G_B) (tgt := tgt2) le_rfl (by omega) (by omega) (by omega)
        hR.1 (fun ha hb' => ⟨hR.2.1 ha hb', by have := hR.2.1 ha hb'; linarith⟩)
        (fun ha => ⟨hR.2.2 ha, by have := hR.2.2 ha; linarith⟩)
      rcases hres with ⟨t, h1', h2', h3', h4'⟩
      have h4'' := add_le_sub_pos_l ht2_pos h4'
      refine ⟨t, h1', h2', h3', ?_⟩
      generalize (2 * w + 1 - t + (b - t)) / 3 = q at h4'' ⊢; omega
    · right
      have hfR : (2 * w + 1 + b < 3 * (x₂ + G_R) ∧ w + G_R + G_B < tgt2 + (2 * w + 1 + b) / 3) ∨
          (2 * w + 1 < b + 3 * (x₂ + G_R) ∧ 3 * (x₂ + G_R) ≤ 2 * w + 1 + b ∧
            3 * (x₂ + G_R) + 2 * G_B < 2 * tgt2 + b + 1 + 2 * x₂) ∨
          (b + 3 * (x₂ + G_R) ≤ 2 * w + 1 ∧ 3 * (x₂ + G_R) + G_B < tgt2 + w + 1 + x₂) := by
        by_contra hn; push Not at hn
        exact hR ⟨fun h0 => hn.1 h0, fun ha hb' => hn.2.1 ha hb', fun ha => hn.2.2 ha⟩
      clear hR
      have hq3 := Nat.mul_div_le (2 * w + 1 + b) 3
      have hq5 := Nat.mul_div_le (2 * w + 1 + b) 5
      have h0B : 2 * w + 1 + b < 5 * (y₄ + G_B) → tgt2 + (2 * w + 1 + b) / 5 ≤ w + G_B + G_R := by
        intro _
        rcases hbon_b with ⟨rfl, _⟩ | ⟨_, _⟩ <;> rcases hG with hb0 | hG <;> rcases hS with h2b | h36 <;>
          rcases hfB0 with ⟨_, _, hfb⟩ | ⟨_, hfb⟩ <;> rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
      have h1B : 2 * w + 1 < b + 5 * (y₄ + G_B) → 5 * (y₄ + G_B) ≤ 2 * w + 1 + b →
          2 * tgt2 + b + 1 + 2 * y₄ ≤ 5 * (y₄ + G_B) + 2 * G_R := by
        intro _ _
        rcases hbon_b with ⟨rfl, _⟩ | ⟨_, _⟩ <;> rcases hG with hb0 | hG <;> rcases hS with h2b | h36 <;>
          rcases hfB0 with ⟨_, _, hfb⟩ | ⟨_, hfb⟩ <;> rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
      have h2B : b + 5 * (y₄ + G_B) ≤ 2 * w + 1 → tgt2 + w + 1 + y₄ ≤ 5 * (y₄ + G_B) + G_R := by
        intro _
        rcases hbon_b with ⟨rfl, _⟩ | ⟨_, _⟩ <;> rcases hG with hb0 | hG <;> rcases hS with h2b | h36 <;>
          rcases hfB0 with ⟨_, _, hfb⟩ | ⟨_, hfb⟩ <;> rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
      have hres := smart_div_target (w := w) (B := b) (d := 5) (z := y₄) (opp := x₂)
        (G_s := G_B) (G_o := G_R) (tgt := tgt2) (by omega) (by omega) (by omega) (by omega)
        h0B (fun ha hb' => ⟨h1B ha hb', by have := h1B ha hb'; linarith⟩)
        (fun ha => ⟨h2B ha, by have := h2B ha; linarith⟩)
      rcases hres with ⟨t, h1', h2', h3', h4'⟩
      have h4'' := add_le_sub_pos_l ht2_pos h4'
      refine ⟨t, h1', h2', h3', ?_⟩
      generalize (2 * w + 1 - t + (b - t)) / 5 = q at h4'' ⊢; omega

end Erdos561
