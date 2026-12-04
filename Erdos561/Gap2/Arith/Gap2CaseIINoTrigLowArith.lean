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

/-! ### 2. Case B2 (`M ≥ 2` Boundary Non-Fit) Arithmetic -/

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

end Erdos561
