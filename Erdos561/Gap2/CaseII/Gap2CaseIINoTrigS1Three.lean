module

public import Erdos561.Gap2.CaseII.Gap2CaseIINoTrigS1Low

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-! ### 1. Leaf 4: `s₁ = 3 (2, 2)` vs `s₂ ≥ 5` with `w₂.u = 2 ∨ w₂.v = 2` -/

set_option maxHeartbeats 600000 in
/-- Pure-`ℕ` arithmetic for `s₁ = 3 (2, 2)` vs `s₂ ≥ 5 (2, ≥ 4)` when `y₄' ≤ q₄(K₁)`:
single-tier or two-tier (`d = 5`) on `w₁` pays `E₅ = x₂ + y₄' - 1 - w₁`. -/
private lemma noTrig_s1_3_s2_5_yle_q4 {w₁ b₁ x₂ y₂ y₄ G_R G_B : ℕ}
    (hw₁ : 3 ≤ w₁) (hb₁ : 3 * b₁ < 2 * w₁)
    (hx₂ : x₂ ≤ (2 * w₁ + 1 + b₁) / 3) (hy₂ : y₂ ≤ (2 * w₁ + 1 + b₁) / 3)
    (hy₄_le_q : y₄ ≤ (2 * w₁ + 1 + b₁) / 5) (hy₄_le : y₄ ≤ y₂)
    (hs₃ : w₁ + 2 ≤ x₂ + y₂) (hs₅ : w₁ + 2 ≤ x₂ + y₄)
    (hG : b₁ = 0 ∨ b₁ ≤ 6 * (G_R + G_B) + 1) :
    (∃ t, t ≤ 2 * w₁ + 1 ∧ t < y₂ + G_B ∧
      (2 * w₁ + 1 - t + (b₁ / 2 - t)) / 3 < x₂ + G_R ∧
      x₂ + y₄ - 1 - w₁ ≤ w₁ + G_R + G_B - (2 * w₁ + 1 - t + (b₁ / 2 - t)) / 3 - t) ∨
    (∃ t, t ≤ 2 * w₁ + 1 ∧ t < x₂ + G_R ∧
      2 * w₁ + 1 - t + (b₁ / 2 - t) + 2 * (y₂ - y₄) < 5 * (y₂ + G_B) ∧
      x₂ + y₄ - 1 - w₁ ≤ w₁ + G_R + G_B - (2 * w₁ + 1 - t + (b₁ / 2 - t) + 2 * (y₂ - y₄)) / 5 - t) := by
  have hx23 : 3 * x₂ ≤ 2 * w₁ + 1 + b₁ := le_trans (Nat.mul_le_mul_left 3 hx₂) (Nat.mul_div_le _ 3)
  have hy23 : 3 * y₂ ≤ 2 * w₁ + 1 + b₁ := le_trans (Nat.mul_le_mul_left 3 hy₂) (Nat.mul_div_le _ 3)
  have hy45 : 5 * y₄ ≤ 2 * w₁ + 1 + b₁ := le_trans (Nat.mul_le_mul_left 5 hy₄_le_q) (Nat.mul_div_le _ 5)
  have hE₅_eq : (x₂ + y₄ - 1 - w₁) + w₁ + 1 = x₂ + y₄ := by omega
  have hdy : (y₂ - y₄) + y₄ = y₂ := by omega
  have hbh1 : 2 * (b₁ / 2) ≤ b₁ := by omega
  have hbh2 : b₁ ≤ 2 * (b₁ / 2) + 1 := by omega
  generalize x₂ + y₄ - 1 - w₁ = E₅ at hE₅_eq ⊢
  generalize y₂ - y₄ = d_y at hdy ⊢
  generalize b₁ / 2 = bh at hbh1 hbh2 ⊢
  clear hx₂ hy₂ hy₄_le_q
  by_cases hB :
      (2 * w₁ + 1 < bh + (3 * y₂ + 2 * y₄ + 5 * G_B) → 3 * y₂ + 2 * y₄ + 5 * G_B ≤ 2 * w₁ + 1 + bh →
        2 * E₅ + bh + 1 + 2 * y₂ ≤ 3 * y₂ + 2 * y₄ + 5 * G_B + 2 * G_R) ∧
      (bh + (3 * y₂ + 2 * y₄ + 5 * G_B) ≤ 2 * w₁ + 1 →
        E₅ + w₁ + 1 + y₂ ≤ 3 * y₂ + 2 * y₄ + 5 * G_B + G_R)
  · right
    have h0B : E₅ + (2 * w₁ + 1 + bh + 2 * d_y) / 5 ≤ w₁ + G_B + G_R := by
      have h5 := Nat.mul_div_le (2 * w₁ + 1 + bh + 2 * d_y) 5
      rcases hG with rfl | hG1 <;> linarith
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
      rcases hfB with ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> rcases hG with rfl | hG1 <;> linarith
    have h1R : 2 * w₁ + 1 < bh + 3 * (x₂ + G_R) → 3 * (x₂ + G_R) ≤ 2 * w₁ + 1 + bh →
        2 * E₅ + bh + 1 + 2 * x₂ ≤ 3 * (x₂ + G_R) + 2 * G_B := by
      intro _ _
      rcases hfB with ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> rcases hG with rfl | hG1 <;> linarith
    have h2R : bh + 3 * (x₂ + G_R) ≤ 2 * w₁ + 1 → E₅ + w₁ + 1 + x₂ ≤ 3 * (x₂ + G_R) + G_B := by
      intro _
      rcases hfB with ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> rcases hG with rfl | hG1 <;> linarith
    exact smart_div_target (w := w₁) (B := bh) (d := 3) (z := x₂) (opp := y₂)
      (G_s := G_R) (G_o := G_B) (tgt := E₅) le_rfl (by omega) (by omega) (by omega)
      (fun _ => h0R)
      (fun h1 h2 => ⟨h1R h1 h2, by have := h1R h1 h2; linarith⟩)
      (fun h2 => ⟨h2R h2, by have := h2R h2; linarith⟩)

set_option maxHeartbeats 600000 in
/-- Variant of `noTrig_s1_3_s2_5_trig_q4` allowing `G_t` (from `witness_cross_trig_*`) to be
independent of `(G_R, G_B)` (from `witness_multi_smart_full`). -/
private lemma noTrig_s1_3_s2_5_trig_q4_sepG {w₁ b₁ x₂ y₂ y₄ w₂ b₂ G_R G_B G_t bon : ℕ}
    (hw₁ : 3 ≤ w₁) (hw₂ : 3 ≤ w₂)
    (hb₁ : 3 * b₁ < 2 * w₁) (hb₁₂ : 3 * b₁ < 2 * w₂) (hb₂₁ : 3 * b₂ < 2 * w₁) (hb₂ : 3 * b₂ < 2 * w₂)
    (hbon1 : 1 ≤ bon) (hbon2 : 1 ≤ b₁ → 2 ≤ bon)
    (hx₂ : x₂ ≤ (2 * w₁ + 1 + b₁) / 3) (hy₂ : y₂ ≤ (2 * w₁ + 1 + b₁) / 3)
    (hy₄_gt : (2 * w₁ + 1 + b₁) / 5 < y₄) (hy₄_le : y₄ ≤ y₂)
    (hs₃ : w₁ + 2 ≤ x₂ + y₂) (hs₅ : w₁ + 2 ≤ x₂ + y₄)
    (hE₅_le : x₂ + y₄ - 1 - w₁ ≤ (2 * w₂ + 1 + b₂) / 3 + (2 * w₂ + 1 + b₂) / 5 - 1 - w₂)
    (hG : (b₁ = 0 ∧ w₁ = w₂ ∧ b₂ = 0) ∨
      (b₁ ≤ 6 * (G_R + G_B) + 1 ∧ (w₁ = w₂ ∧ b₁ = b₂ ∨ w₂ - (2 * w₂ + 1 + b₂) / 3 ≤ G_R + G_B)))
    (hGt : (b₁ = 0 ∧ w₁ = w₂ ∧ b₂ = 0) ∨
      (b₁ ≤ 6 * G_t + 1 ∧ (w₁ = w₂ ∧ b₁ = b₂ ∨ w₂ - (2 * w₂ + 1 + b₂) / 3 ≤ G_t))) :
    (x₂ + y₂ - 1 - w₁ ≤ (w₁ + G_t - (2 * w₁ + 1 + b₁) / 5) + bon) ∨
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
  by_cases htriv : E₃ ≤ (w₁ + G_t - (2 * w₁ + 1 + b₁) / 5) + bon
  · exact Or.inl htriv
  right
  have htriv' : w₁ + G_t + bon < E₃ + (2 * w₁ + 1 + b₁) / 5 := by omega
  have hE₅_lin : 15 * E₅ + 7 ≤ w₂ + 8 * b₂ := by omega
  have hG' : (b₁ = 0 ∧ w₁ = w₂ ∧ b₂ = 0) ∨
      (b₁ ≤ 6 * (G_R + G_B) + 1 ∧ b₁ ≤ 6 * G_t + 1 ∧
        (w₁ = w₂ ∧ b₁ = b₂ ∨
          (w₂ ≤ (2 * w₂ + 1 + b₂) / 3 + G_R + G_B ∧ w₂ ≤ (2 * w₂ + 1 + b₂) / 3 + G_t))) := by
    rcases hG with h | ⟨h1, h2 | h2⟩
    · exact Or.inl h
    · rcases hGt with ht | ⟨ht1, ht2 | ht2⟩
      · exact Or.inl ht
      · exact Or.inr ⟨h1, ht1, Or.inl h2⟩
      · exact Or.inr ⟨h1, ht1, Or.inl h2⟩
    · rcases hGt with ht | ⟨ht1, ht2 | ht2⟩
      · exact Or.inl ht
      · exact Or.inr ⟨h1, ht1, Or.inl ht2⟩
      · exact Or.inr ⟨h1, ht1, Or.inr ⟨by omega, by omega⟩⟩
  clear hG hGt htriv
  by_cases hB :
      (2 * w₁ + 1 < bh + (3 * y₂ + 2 * y₄ + 5 * G_B) → 3 * y₂ + 2 * y₄ + 5 * G_B ≤ 2 * w₁ + 1 + bh →
        2 * E₅ + bh + 1 + 2 * y₂ ≤ 3 * y₂ + 2 * y₄ + 5 * G_B + 2 * G_R) ∧
      (bh + (3 * y₂ + 2 * y₄ + 5 * G_B) ≤ 2 * w₁ + 1 →
        E₅ + w₁ + 1 + y₂ ≤ 3 * y₂ + 2 * y₄ + 5 * G_B + G_R)
  · right
    have h0B : E₅ + (2 * w₁ + 1 + bh + 2 * d_y) / 5 ≤ w₁ + G_B + G_R := by
      have h5 := Nat.mul_div_le (2 * w₁ + 1 + bh + 2 * d_y) 5
      rcases hG' with ⟨rfl, rfl, rfl⟩ | ⟨hG1, hGt1, ⟨rfl, rfl⟩ | ⟨hG2, hGt2⟩⟩ <;> linarith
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
        rcases hG' with ⟨rfl, rfl, rfl⟩ | ⟨hG1, hGt1, ⟨rfl, rfl⟩ | ⟨hG2, hGt2⟩⟩ <;> linarith
    have h1R : 2 * w₁ + 1 < bh + 3 * (x₂ + G_R) → 3 * (x₂ + G_R) ≤ 2 * w₁ + 1 + bh →
        2 * E₅ + bh + 1 + 2 * x₂ ≤ 3 * (x₂ + G_R) + 2 * G_B := by
      intro _ _
      rcases hfB with ⟨_, _, hf⟩ | ⟨_, hf⟩ <;>
        rcases hG' with ⟨rfl, rfl, rfl⟩ | ⟨hG1, hGt1, ⟨rfl, rfl⟩ | ⟨hG2, hGt2⟩⟩ <;> linarith
    have h2R : bh + 3 * (x₂ + G_R) ≤ 2 * w₁ + 1 → E₅ + w₁ + 1 + x₂ ≤ 3 * (x₂ + G_R) + G_B := by
      intro _
      rcases hfB with ⟨_, _, hf⟩ | ⟨_, hf⟩ <;>
        rcases hG' with ⟨rfl, rfl, rfl⟩ | ⟨hG1, hGt1, ⟨rfl, rfl⟩ | ⟨hG2, hGt2⟩⟩ <;> linarith
    exact smart_div_target (w := w₁) (B := bh) (d := 3) (z := x₂) (opp := y₂)
      (G_s := G_R) (G_o := G_B) (tgt := E₅) le_rfl (by omega) (by omega) (by omega)
      (fun _ => h0R)
      (fun h1 h2 => ⟨h1R h1 h2, by have := h1R h1 h2; linarith⟩)
      (fun h2 => ⟨h2R h2, by have := h2R h2; linarith⟩)

set_option maxHeartbeats 600000 in
/-- Closes `h_min = s₁ = 3 (2, 2)` vs `s₂ ≥ 5` when `w₂.u = 2 ∨ w₂.v = 2`. -/
theorem noTrig_close_s1_3_s2_ge5_u2_rem (ctx : CaseIICtx) (htop : CaseIITopData ctx)
    (hallNT : ∀ h ∈ ctx.T, ¬ IsZOCovered ctx h → ∃ w : TrappedWitness ctx h, IsNoTrigBounded w)
    (hlow : ∀ h ∈ Finset.Icc 1 2, layerW ctx.F h ≤ ctx.Δ + layerW ctx.F' h)
    (w₁ : TrappedWitness ctx 3) (hNT₁ : IsNoTrigBounded w₁)
    {s₂ : ℕ} (hs₂_lo : 5 ≤ s₂) (hs₂_D : s₂ ≤ ctx.D)
    (hzo_mid : ∀ h ∈ Finset.Icc 4 (s₂ - 1), IsZOCovered ctx h)
    (w₂ : TrappedWitness ctx s₂) (hNT₂ : IsNoTrigBounded w₂)
    (hu2_or_v2 : w₂.u = 2 ∨ w₂.v = 2) : ctx.Goal := by
  have hKb₁ := ctx.hK_bounds w₁.hK; have hKb₂ := ctx.hK_bounds w₂.hK
  have ⟨hW1_sub, _⟩ := w₁.hWh_sub_Δ; have ⟨hW2_sub, hW2_pos⟩ := w₂.hWh_sub_Δ
  have hu1_2 : w₁.u = 2 := by have := hNT₁.1; have := hNT₁.2.1; have := w₁.huv; omega
  have hv1_2 : w₁.v = 2 := by have := hNT₁.1; have := hNT₁.2.1; have := w₁.huv; omega
  have hbon1 := ctx.hBonus_pos
  have hbon2 : 1 ≤ w₁.b_star → 2 ≤ ctx.Bonus := fun h => bonus_ge2_of_bdry_pos ctx htop w₁.hK h
  have htau2 : ∃ α₂ β₂, α₂ + β₂ = 1 ∧ layerW ctx.F 2 ≤ ctx.Δ + tauAB ctx.H α₂ β₂ := by
    by_cases hp : 1 ≤ layerW ctx.F' 2
    · obtain ⟨α₂, β₂, hs, hle⟩ := layerW_le_tauAB_of_arrowsFam ctx.hF'_val ctx.hH_arr le_rfl hp
      exact ⟨α₂, β₂, hs, le_trans (hlow 2 (by simp)) (by omega)⟩
    · exact ⟨0, 1, rfl, le_trans (hlow 2 (by simp)) (by omega)⟩
  obtain ⟨α₂, β₂, hsum2, hW2_le⟩ := htau2
  have hhi_zero : ∀ h ∈ Finset.Icc (s₂ + 1) ctx.D,
      ∃ α β, α + β = h - 1 ∧ layerW ctx.F h + 0 ≤ ctx.Δ + tauAB ctx.H α β := fun h hh => by
    obtain ⟨α, β, hs, hle⟩ := noTrig_any_layer_covered ctx hallNT
      (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩)
    exact ⟨α, β, hs, by simpa using hle⟩
  have hcap1 : noTrigBCap w₁.b_star w₁.u w₁.v = w₁.b_star / 2 := by
    unfold noTrigBCap; rw [if_pos (by omega)]
  have hb₁_lt : 3 * w₁.b_star < 2 * w₁.w_star := by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega
  have hb₁₂_lt : 3 * w₁.b_star < 2 * w₂.w_star := by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega
  have hb₂₁_lt : 3 * w₂.b_star < 2 * w₁.w_star := by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega
  have hb₂_lt : 3 * w₂.b_star < 2 * w₂.w_star := by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega
  have hx1_q : w₁.x_u ≤ (2 * w₁.w_star + 1 + w₁.b_star) / 3 := by simpa [hu1_2] using hNT₁.2.2.1
  have hy1_q : w₁.y_v ≤ (2 * w₁.w_star + 1 + w₁.b_star) / 3 := by simpa [hv1_2] using hNT₁.2.2.2
  have hcross_sum := witness_cross_countGe_sum_ge htop.hk0 w₁ w₂
  obtain ⟨G_R, G_B, hG, hgap, hRed, hBlue, hRed2T, hBlue2T⟩ := witness_multi_smart_full htop w₁ hNT₁.1 hNT₁.2.1
  have hG_pair : (w₁.b_star = 0 ∧ w₁.w_star = w₂.w_star ∧ w₂.b_star = 0) ∨
      (w₁.b_star ≤ 6 * (G_R + G_B) + 1 ∧
        (w₁.w_star = w₂.w_star ∧ w₁.b_star = w₂.b_star ∨
          w₂.w_star - (2 * w₂.w_star + 1 + w₂.b_star) / 3 ≤ G_R + G_B)) := by
    by_cases hKeq : w₁.K_star = w₂.K_star
    · have hw_eq : w₁.w_star = w₂.w_star := by dsimp only [TrappedWitness.w_star]; rw [hKeq]
      have hb_eq : w₁.b_star = w₂.b_star := by dsimp only [TrappedWitness.b_star]; rw [hKeq]
      rcases hG with h0 | hle
      · exact Or.inl ⟨h0, hw_eq, by omega⟩
      · exact Or.inr ⟨hle, Or.inl ⟨hw_eq, hb_eq⟩⟩
    · have hgap2 : w₂.w_star - (2 * w₂.w_star + 1 + w₂.b_star) / 3 ≤ G_R + G_B :=
        hgap w₂.K_star w₂.hK (Ne.symm hKeq)
      have hG1 : w₁.b_star ≤ 6 * (G_R + G_B) + 1 := by
        rcases hG with h0 | hle
        · omega
        · exact hle
      exact Or.inr ⟨hG1, Or.inr hgap2⟩
  set E₂ := layerW ctx.F s₂ - ctx.Δ
  have hE₂_pos : 1 ≤ E₂ := by dsimp only [E₂]; omega
  rcases hu2_or_v2 with hu2eq | hv2eq
  · -- `w₂.u = 2, 4 ≤ w₂.v`
    have hv2_4 : 4 ≤ w₂.v := by have := w₂.huv; omega
    have hE₂_hi : E₂ ≤ (2 * w₂.w_star + 1 + w₂.b_star) / 3 + (2 * w₂.w_star + 1 + w₂.b_star) / 5 - 1 - w₂.w_star := by
      have hx2 : w₂.x_u ≤ (2 * w₂.w_star + 1 + w₂.b_star) / 3 := by simpa [hu2eq] using hNT₂.2.2.1
      have hy2 : w₂.y_v ≤ (2 * w₂.w_star + 1 + w₂.b_star) / 5 :=
        le_trans hNT₂.2.2.2 (Nat.div_le_div_left (by omega) (by omega))
      dsimp only [E₂]; omega
    have hca2 : countGe w₁.a' w₂.u = w₁.x_u := by dsimp only [TrappedWitness.x_u]; rw [hu2eq, hu1_2]
    set y₄_real := countGe w₁.b' w₂.v
    have hy₄_le_y2 : y₄_real ≤ w₁.y_v := by
      dsimp only [y₄_real, TrappedWitness.y_v]; rw [hv1_2]; exact countGe_antitone_val w₁.b' (by omega)
    have hy₄_le_4 : y₄_real ≤ countGe w₁.b' 4 := countGe_antitone_val w₁.b' hv2_4
    have hE₂_le_cross : E₂ ≤ w₁.x_u + y₄_real - 1 - w₁.w_star := by
      dsimp only [E₂, y₄_real]; rw [hca2] at hcross_sum; omega
    have hx1_lt : w₁.x_u ≤ w₁.w_star := by
      have h3 := Nat.mul_div_le (2 * w₁.w_star + 1 + w₁.b_star) 3; omega
    set y₄' := E₂ + w₁.w_star + 1 - w₁.x_u
    have hy₄'_eq : w₁.x_u + y₄' - 1 - w₁.w_star = E₂ := by dsimp only [y₄']; omega
    have hy₄'_le_real : y₄' ≤ y₄_real := by dsimp only [y₄']; omega
    have hy₄'_le_y2 : y₄' ≤ w₁.y_v := le_trans hy₄'_le_real hy₄_le_y2
    have htau_eq : tauAB ctx.H (w₁.u - 1) (w₁.v - 1) = tauAB ctx.H 1 1 := by rw [hu1_2, hv1_2]
    have hclose_red : (∃ t, t ≤ 2 * w₁.w_star + 1 ∧ t < w₁.y_v + G_B ∧
        (2 * w₁.w_star + 1 - t + (w₁.b_star / 2 - t)) / 3 < w₁.x_u + G_R ∧
        E₂ ≤ w₁.w_star + G_R + G_B - (2 * w₁.w_star + 1 - t + (w₁.b_star / 2 - t)) / 3 - t) → ctx.Goal := by
      rintro ⟨t, ht1, ht2, ht3, ht4⟩
      have hd : (2 * w₁.w_star + 1 - t + (noTrigBCap w₁.b_star w₁.u w₁.v - t)) / (w₁.u + 1) =
          (2 * w₁.w_star + 1 - t + (w₁.b_star / 2 - t)) / 3 := by rw [hcap1, hu1_2]
      have hs := hRed t ht1 ht2 (by rw [hd]; exact ht3)
      rw [hd, htau_eq] at hs
      refine trig_close_M1_plus_tau11_skip ctx (s := s₂) (α₂ := α₂) (β₂ := β₂)
        (by omega) hs₂_D hsum2 (hlow 1 (by simp)) hzo_mid (fun _ => 0) hhi_zero ?_
      simp only [Finset.sum_const_zero, add_zero]; dsimp only [E₂] at ht4; omega
    have hclose_blue2T : (∃ t, t ≤ 2 * w₁.w_star + 1 ∧ t < w₁.x_u + G_R ∧
        2 * w₁.w_star + 1 - t + (w₁.b_star / 2 - t) + 2 * (w₁.y_v - y₄') < 5 * (w₁.y_v + G_B) ∧
        E₂ ≤ w₁.w_star + G_R + G_B - (2 * w₁.w_star + 1 - t + (w₁.b_star / 2 - t) + 2 * (w₁.y_v - y₄')) / 5 - t) → ctx.Goal := by
      rintro ⟨t, ht1, ht2, ht3, ht4⟩
      have hcb4 : 1 ≤ countGe w₁.b' 4 := by omega
      have hdiff_le : w₁.y_v - countGe w₁.b' 4 ≤ w₁.y_v - y₄' := by omega
      have hlt : 2 * w₁.w_star + 1 - t + (noTrigBCap w₁.b_star w₁.u w₁.v - t) +
          (4 - w₁.v) * (w₁.y_v - countGe w₁.b' 4) < (4 + 1) * (w₁.y_v + G_B) := by
        rw [hcap1, hv1_2]; omega
      have hs := hBlue2T t 4 (by omega) hcb4 ht1 ht2 hlt
      rw [htau_eq, hcap1, hv1_2] at hs
      have hdiv_le : (2 * w₁.w_star + 1 - t + (w₁.b_star / 2 - t) + (4 - 2) * (w₁.y_v - countGe w₁.b' 4)) / (4 + 1) ≤
          (2 * w₁.w_star + 1 - t + (w₁.b_star / 2 - t) + 2 * (w₁.y_v - y₄')) / 5 :=
        Nat.div_le_div_right (by omega)
      refine trig_close_M1_plus_tau11_skip ctx (s := s₂) (α₂ := α₂) (β₂ := β₂)
        (by omega) hs₂_D hsum2 (hlow 1 (by simp)) hzo_mid (fun _ => 0) hhi_zero ?_
      simp only [Finset.sum_const_zero, add_zero]; dsimp only [E₂] at ht4; omega
    by_cases hy4_gt : (2 * w₁.w_star + 1 + w₁.b_star) / 5 < y₄'
    · have hxa : 1 ≤ countGe w₁.a' w₂.u := by rw [hca2]; omega
      have hyb : (2 * w₁.w_star + 1 + w₁.b_star) / (w₂.v + 1) < countGe w₁.b' w₂.v := by
        have hdiv : (2 * w₁.w_star + 1 + w₁.b_star) / (w₂.v + 1) ≤ (2 * w₁.w_star + 1 + w₁.b_star) / 5 :=
          Nat.div_le_div_left (by omega) (by omega)
        dsimp only [y₄_real] at hy₄'_le_real; omega
      obtain ⟨G_t, hG_t, hgap_t, hsurp_t⟩ :=
        witness_cross_trig_blue htop htop.hk0 w₁ w₂ (by omega) (by omega) ⟨rfl, rfl⟩ hxa hyb
      have hGt_pair : (w₁.b_star = 0 ∧ w₁.w_star = w₂.w_star ∧ w₂.b_star = 0) ∨
          (w₁.b_star ≤ 6 * G_t + 1 ∧
            (w₁.w_star = w₂.w_star ∧ w₁.b_star = w₂.b_star ∨
              w₂.w_star - (2 * w₂.w_star + 1 + w₂.b_star) / 3 ≤ G_t)) := by
        by_cases hKeq : w₁.K_star = w₂.K_star
        · have hw_eq : w₁.w_star = w₂.w_star := by dsimp only [TrappedWitness.w_star]; rw [hKeq]
          have hb_eq : w₁.b_star = w₂.b_star := by dsimp only [TrappedWitness.b_star]; rw [hKeq]
          rcases hG_t with h0 | hle
          · exact Or.inl ⟨h0, hw_eq, by omega⟩
          · exact Or.inr ⟨hle, Or.inl ⟨hw_eq, hb_eq⟩⟩
        · have hgap2 := hgap_t w₂.K_star w₂.hK (Ne.symm hKeq)
          rcases hG_t with h0 | hle
          · exact Or.inr ⟨by omega, Or.inr hgap2⟩
          · exact Or.inr ⟨hle, Or.inr hgap2⟩
      have hE5_le_y4' : w₁.x_u + y₄' - 1 - w₁.w_star ≤
          (2 * w₂.w_star + 1 + w₂.b_star) / 3 + (2 * w₂.w_star + 1 + w₂.b_star) / 5 - 1 - w₂.w_star := by
        rw [hy₄'_eq]; exact hE₂_hi
      rcases noTrig_s1_3_s2_5_trig_q4_sepG (w₁ := w₁.w_star) (w₂ := w₂.w_star) hKb₁.2.2.1 hKb₂.2.2.1 hb₁_lt hb₁₂_lt hb₂₁_lt hb₂_lt
        hbon1 hbon2 hx1_q hy1_q hy4_gt hy₄'_le_y2 (by omega) (by omega)
        hE5_le_y4' hG_pair hGt_pair with hskip3 | hR | hB2T
      · have hdiv : (2 * w₁.w_star + 1 + w₁.b_star) / (w₂.v + 1) ≤ (2 * w₁.w_star + 1 + w₁.b_star) / 5 :=
          Nat.div_le_div_left (by omega) (by omega)
        have hS_le : w₁.w_star + G_t - (2 * w₁.w_star + 1 + w₁.b_star) / 5 ≤
            w₁.w_star + G_t - (2 * w₁.w_star + 1 + w₁.b_star) / (w₂.v + 1) := Nat.sub_le_sub_left hdiv _
        have hsurp_le : layerW ctx.F s₂ + (w₁.w_star + G_t - (2 * w₁.w_star + 1 + w₁.b_star) / 5) ≤
            ctx.Δ + tauAB ctx.H (w₂.u - 1) (w₂.v - 1) :=
          le_trans (Nat.add_le_add_left hS_le _) hsurp_t
        have hpay : layerW ctx.F 3 ≤
            ctx.Δ + (w₁.w_star + G_t - (2 * w₁.w_star + 1 + w₁.b_star) / 5) + ctx.Bonus := by
          rw [← hW1_sub] at hskip3
          have := Nat.sub_le_iff_le_add'.mp hskip3
          rwa [← Nat.add_assoc] at this
        exact trig_close_skip_M1_single_surp ctx hallNT (M := 2) (s₂ := s₂)
          (α₂ := w₂.u - 1) (β₂ := w₂.v - 1) (S := w₁.w_star + G_t - (2 * w₁.w_star + 1 + w₁.b_star) / 5)
          (by omega) (by omega) hs₂_D hlow (by have := w₂.huv; omega) hsurp_le hpay
      · rw [hy₄'_eq] at hR; exact hclose_red hR
      · rw [hy₄'_eq] at hB2T; exact hclose_blue2T hB2T
    · rcases noTrig_s1_3_s2_5_yle_q4 (w₁ := w₁.w_star) hKb₁.2.2.1 hb₁_lt hx1_q hy1_q (by omega) hy₄'_le_y2
        (by omega) (by omega) hG with hR | hB2T
      · rw [hy₄'_eq] at hR; exact hclose_red hR
      · rw [hy₄'_eq] at hB2T; exact hclose_blue2T hB2T
  · -- `w₂.v = 2, 4 ≤ w₂.u` (completely symmetric!)
    have hu2_4 : 4 ≤ w₂.u := by have := w₂.huv; omega
    have hE₂_hi : E₂ ≤ (2 * w₂.w_star + 1 + w₂.b_star) / 3 + (2 * w₂.w_star + 1 + w₂.b_star) / 5 - 1 - w₂.w_star := by
      have hy2 : w₂.y_v ≤ (2 * w₂.w_star + 1 + w₂.b_star) / 3 := by simpa [hv2eq] using hNT₂.2.2.2
      have hx2 : w₂.x_u ≤ (2 * w₂.w_star + 1 + w₂.b_star) / 5 :=
        le_trans hNT₂.2.2.1 (Nat.div_le_div_left (by omega) (by omega))
      dsimp only [E₂]; omega
    have hcb2 : countGe w₁.b' w₂.v = w₁.y_v := by dsimp only [TrappedWitness.y_v]; rw [hv2eq, hv1_2]
    set x₄_real := countGe w₁.a' w₂.u
    have hx₄_le_x2 : x₄_real ≤ w₁.x_u := by
      dsimp only [x₄_real, TrappedWitness.x_u]; rw [hu1_2]; exact countGe_antitone_val w₁.a' (by omega)
    have hx₄_le_4 : x₄_real ≤ countGe w₁.a' 4 := countGe_antitone_val w₁.a' hu2_4
    have hE₂_le_cross : E₂ ≤ w₁.y_v + x₄_real - 1 - w₁.w_star := by
      dsimp only [E₂, x₄_real]; rw [hcb2] at hcross_sum; omega
    have hy1_lt : w₁.y_v ≤ w₁.w_star := by
      have h3 := Nat.mul_div_le (2 * w₁.w_star + 1 + w₁.b_star) 3; omega
    set x₄' := E₂ + w₁.w_star + 1 - w₁.y_v
    have hx₄'_eq : w₁.y_v + x₄' - 1 - w₁.w_star = E₂ := by dsimp only [x₄']; omega
    have hx₄'_le_real : x₄' ≤ x₄_real := by dsimp only [x₄']; omega
    have hx₄'_le_x2 : x₄' ≤ w₁.x_u := le_trans hx₄'_le_real hx₄_le_x2
    have htau_eq : tauAB ctx.H (w₁.u - 1) (w₁.v - 1) = tauAB ctx.H 1 1 := by rw [hu1_2, hv1_2]
    have hclose_blue : (∃ t, t ≤ 2 * w₁.w_star + 1 ∧ t < w₁.x_u + G_R ∧
        (2 * w₁.w_star + 1 - t + (w₁.b_star / 2 - t)) / 3 < w₁.y_v + G_B ∧
        E₂ ≤ w₁.w_star + G_B + G_R - (2 * w₁.w_star + 1 - t + (w₁.b_star / 2 - t)) / 3 - t) → ctx.Goal := by
      rintro ⟨t, ht1, ht2, ht3, ht4⟩
      have hd : (2 * w₁.w_star + 1 - t + (noTrigBCap w₁.b_star w₁.u w₁.v - t)) / (w₁.v + 1) =
          (2 * w₁.w_star + 1 - t + (w₁.b_star / 2 - t)) / 3 := by rw [hcap1, hv1_2]
      have hs := hBlue t ht1 ht2 (by rw [hd]; exact ht3)
      rw [hd, htau_eq] at hs
      refine trig_close_M1_plus_tau11_skip ctx (s := s₂) (α₂ := α₂) (β₂ := β₂)
        (by omega) hs₂_D hsum2 (hlow 1 (by simp)) hzo_mid (fun _ => 0) hhi_zero ?_
      simp only [Finset.sum_const_zero, add_zero]; dsimp only [E₂] at ht4; omega
    have hclose_red2T : (∃ t, t ≤ 2 * w₁.w_star + 1 ∧ t < w₁.y_v + G_B ∧
        2 * w₁.w_star + 1 - t + (w₁.b_star / 2 - t) + 2 * (w₁.x_u - x₄') < 5 * (w₁.x_u + G_R) ∧
        E₂ ≤ w₁.w_star + G_B + G_R - (2 * w₁.w_star + 1 - t + (w₁.b_star / 2 - t) + 2 * (w₁.x_u - x₄')) / 5 - t) → ctx.Goal := by
      rintro ⟨t, ht1, ht2, ht3, ht4⟩
      have hca4 : 1 ≤ countGe w₁.a' 4 := by omega
      have hlt : 2 * w₁.w_star + 1 - t + (noTrigBCap w₁.b_star w₁.u w₁.v - t) +
          (4 - w₁.u) * (w₁.x_u - countGe w₁.a' 4) < (4 + 1) * (w₁.x_u + G_R) := by
        rw [hcap1, hu1_2]; omega
      have hs := hRed2T t 4 (by omega) hca4 ht1 ht2 hlt
      rw [htau_eq, hcap1, hu1_2] at hs
      have hdiv_le : (2 * w₁.w_star + 1 - t + (w₁.b_star / 2 - t) + (4 - 2) * (w₁.x_u - countGe w₁.a' 4)) / (4 + 1) ≤
          (2 * w₁.w_star + 1 - t + (w₁.b_star / 2 - t) + 2 * (w₁.x_u - x₄')) / 5 :=
        Nat.div_le_div_right (by omega)
      refine trig_close_M1_plus_tau11_skip ctx (s := s₂) (α₂ := α₂) (β₂ := β₂)
        (by omega) hs₂_D hsum2 (hlow 1 (by simp)) hzo_mid (fun _ => 0) hhi_zero ?_
      simp only [Finset.sum_const_zero, add_zero]; dsimp only [E₂] at ht4; omega
    have hG_pair_sw : (w₁.b_star = 0 ∧ w₁.w_star = w₂.w_star ∧ w₂.b_star = 0) ∨
        (w₁.b_star ≤ 6 * (G_B + G_R) + 1 ∧
          (w₁.w_star = w₂.w_star ∧ w₁.b_star = w₂.b_star ∨
            w₂.w_star - (2 * w₂.w_star + 1 + w₂.b_star) / 3 ≤ G_B + G_R)) := by
      rwa [add_comm G_B G_R]
    by_cases hx4_gt : (2 * w₁.w_star + 1 + w₁.b_star) / 5 < x₄'
    · have hyb : 1 ≤ countGe w₁.b' w₂.v := by rw [hcb2]; omega
      have hxa : (2 * w₁.w_star + 1 + w₁.b_star) / (w₂.u + 1) < countGe w₁.a' w₂.u := by
        have hdiv : (2 * w₁.w_star + 1 + w₁.b_star) / (w₂.u + 1) ≤ (2 * w₁.w_star + 1 + w₁.b_star) / 5 :=
          Nat.div_le_div_left (by omega) (by omega)
        dsimp only [x₄_real] at hx₄'_le_real; omega
      obtain ⟨G_t, hG_t, hgap_t, hsurp_t⟩ :=
        witness_cross_trig_red htop htop.hk0 w₁ w₂ (by omega) (by omega) ⟨rfl, rfl⟩ hyb hxa
      have hGt_pair : (w₁.b_star = 0 ∧ w₁.w_star = w₂.w_star ∧ w₂.b_star = 0) ∨
          (w₁.b_star ≤ 6 * G_t + 1 ∧
            (w₁.w_star = w₂.w_star ∧ w₁.b_star = w₂.b_star ∨
              w₂.w_star - (2 * w₂.w_star + 1 + w₂.b_star) / 3 ≤ G_t)) := by
        by_cases hKeq : w₁.K_star = w₂.K_star
        · have hw_eq : w₁.w_star = w₂.w_star := by dsimp only [TrappedWitness.w_star]; rw [hKeq]
          have hb_eq : w₁.b_star = w₂.b_star := by dsimp only [TrappedWitness.b_star]; rw [hKeq]
          rcases hG_t with h0 | hle
          · exact Or.inl ⟨h0, hw_eq, by omega⟩
          · exact Or.inr ⟨hle, Or.inl ⟨hw_eq, hb_eq⟩⟩
        · have hgap2 := hgap_t w₂.K_star w₂.hK (Ne.symm hKeq)
          rcases hG_t with h0 | hle
          · exact Or.inr ⟨by omega, Or.inr hgap2⟩
          · exact Or.inr ⟨hle, Or.inr hgap2⟩
      have hE5_le_x4' : w₁.y_v + x₄' - 1 - w₁.w_star ≤
          (2 * w₂.w_star + 1 + w₂.b_star) / 3 + (2 * w₂.w_star + 1 + w₂.b_star) / 5 - 1 - w₂.w_star := by
        rw [hx₄'_eq]; exact hE₂_hi
      rcases noTrig_s1_3_s2_5_trig_q4_sepG (w₁ := w₁.w_star) (w₂ := w₂.w_star) hKb₁.2.2.1 hKb₂.2.2.1 hb₁_lt hb₁₂_lt hb₂₁_lt hb₂_lt
        hbon1 hbon2 hy1_q hx1_q hx4_gt hx₄'_le_x2 (by omega) (by omega)
        hE5_le_x4' hG_pair_sw hGt_pair with hskip3 | hB | hR2T
      · have hdiv : (2 * w₁.w_star + 1 + w₁.b_star) / (w₂.u + 1) ≤ (2 * w₁.w_star + 1 + w₁.b_star) / 5 :=
          Nat.div_le_div_left (by omega) (by omega)
        have hS_le : w₁.w_star + G_t - (2 * w₁.w_star + 1 + w₁.b_star) / 5 ≤
            w₁.w_star + G_t - (2 * w₁.w_star + 1 + w₁.b_star) / (w₂.u + 1) := Nat.sub_le_sub_left hdiv _
        have hsurp_le : layerW ctx.F s₂ + (w₁.w_star + G_t - (2 * w₁.w_star + 1 + w₁.b_star) / 5) ≤
            ctx.Δ + tauAB ctx.H (w₂.u - 1) (w₂.v - 1) :=
          le_trans (Nat.add_le_add_left hS_le _) hsurp_t
        have hpay : layerW ctx.F 3 ≤
            ctx.Δ + (w₁.w_star + G_t - (2 * w₁.w_star + 1 + w₁.b_star) / 5) + ctx.Bonus := by
          have hW1_comm : w₁.y_v + w₁.x_u - 1 - w₁.w_star = layerW ctx.F 3 - ctx.Δ := by
            rw [add_comm, ← hW1_sub]
          rw [hW1_comm] at hskip3
          have := Nat.sub_le_iff_le_add'.mp hskip3
          rwa [← Nat.add_assoc] at this
        exact trig_close_skip_M1_single_surp ctx hallNT (M := 2) (s₂ := s₂)
          (α₂ := w₂.u - 1) (β₂ := w₂.v - 1) (S := w₁.w_star + G_t - (2 * w₁.w_star + 1 + w₁.b_star) / 5)
          (by omega) (by omega) hs₂_D hlow (by have := w₂.huv; omega) hsurp_le hpay
      · rw [hx₄'_eq] at hB; exact hclose_blue hB
      · rw [hx₄'_eq] at hR2T; exact hclose_red2T hR2T
    · rcases noTrig_s1_3_s2_5_yle_q4 (w₁ := w₁.w_star) hKb₁.2.2.1 hb₁_lt hy1_q hx1_q (by omega) hx₄'_le_x2
        (by omega) (by omega) (by rwa [add_comm G_B G_R]) with hB | hR2T
      · rw [hx₄'_eq] at hB; exact hclose_blue hB
      · rw [hx₄'_eq] at hR2T; exact hclose_red2T hR2T

/-! ### 2. Leaf 3: `s₁ = 3 (2, 2)` vs `s₂ = 4` Non-Cross-Triggered -/

private lemma w4_smart_bRB_or_fail_s3 {ctx : CaseIICtx} (htop : CaseIITopData ctx)
    (w₂ : TrappedWitness ctx 4) (hNT₂ : IsNoTrigBounded w₂) (tgt : ℕ) :
    ∃ G₂ bR bB : ℕ, bR + bB ≤ w₂.b_star ∧
      (w₂.b_star = 0 ∨ w₂.b_star ≤ 6 * G₂ + 1) ∧
      (∀ K₂ ∈ ctx.Ks, K₂ ≠ w₂.K_star →
        K₂.card / 2 - (2 * (K₂.card / 2) + 1 + bdryDef ctx.G ctx.D K₂) / 3 ≤ G₂) ∧
      12 * (w₂.w_star + 1 + (layerW ctx.F 4 - ctx.Δ)) ≤ 7 * (2 * w₂.w_star + 1 + w₂.b_star) ∧
      (layerW ctx.F 4 + tgt ≤ ctx.Δ + tauAB ctx.H (w₂.u - 1) (w₂.v - 1) ∨
        PairFail23 w₂.w_star w₂.b_star bR bB (layerW ctx.F 4 - ctx.Δ) G₂ tgt) := by
  have hKb := ctx.hK_bounds w₂.hK
  have ⟨hW_sub, hW_pos⟩ := w₂.hWh_sub_Δ
  have hu2 := hNT₂.1; have hv2 := hNT₂.2.1; have huv := w₂.huv
  have hsum_xy : w₂.w_star + 2 ≤ w₂.x_u + w₂.y_v := by omega
  have hb_lt : 3 * w₂.b_star < 2 * w₂.w_star := by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega
  obtain ⟨G_R, G_B, bR, bB, hbRB, hG, hgap, hRed, hBlue⟩ := witness_multi_smart_bRB_full htop w₂ hu2 hv2
  by_cases hu2eq : w₂.u = 2
  · have hv3eq : w₂.v = 3 := by omega
    have hx3 : 3 * w₂.x_u ≤ 2 * w₂.w_star + 1 + w₂.b_star := by
      have h1 : w₂.x_u ≤ (2 * w₂.w_star + 1 + w₂.b_star) / 3 := by simpa [hu2eq] using hNT₂.2.2.1
      exact le_trans (Nat.mul_le_mul_left 3 h1) (Nat.mul_div_le _ 3)
    have hy4 : 4 * w₂.y_v ≤ 2 * w₂.w_star + 1 + w₂.b_star := by
      have h1 : w₂.y_v ≤ (2 * w₂.w_star + 1 + w₂.b_star) / 4 := by simpa [hv3eq] using hNT₂.2.2.2
      exact le_trans (Nat.mul_le_mul_left 4 h1) (Nat.mul_div_le _ 4)
    refine ⟨G_R + G_B, bR, bB, hbRB, hG, hgap, by omega, ?_⟩
    rcases smart_pair23_or_fail (w := w₂.w_star) (b := w₂.b_star) (bR := bR) (bB := bB)
      (x := w₂.x_u) (y := w₂.y_v) (G_R := G_R) (G_B := G_B) (tgt := tgt)
      (by omega) (by omega) (by omega) (by omega) hx3 hy4 hsum_xy with
      ⟨t, ht1, ht2, ht3, ht4⟩ | ⟨t, ht1, ht2, ht3, ht4⟩ | hf
    · left
      have hd : (2 * w₂.w_star + 1 - t + (bR - t)) / (w₂.u + 1) = (2 * w₂.w_star + 1 - t + (bR - t)) / 3 := by rw [hu2eq]
      have hs := hRed t ht1 ht2 (by rw [hd]; exact ht3)
      rw [hd] at hs; exact le_trans (Nat.add_le_add_left ht4 _) hs
    · left
      have hd : (2 * w₂.w_star + 1 - t + (bB - t)) / (w₂.v + 1) = (2 * w₂.w_star + 1 - t + (bB - t)) / 4 := by rw [hv3eq]
      have hs := hBlue t ht1 ht2 (by rw [hd]; exact ht3)
      rw [hd] at hs; exact le_trans (Nat.add_le_add_left ht4 _) hs
    · right; rwa [hW_sub]
  · have hu3eq : w₂.u = 3 := by omega
    have hv2eq : w₂.v = 2 := by omega
    have hy3 : 3 * w₂.y_v ≤ 2 * w₂.w_star + 1 + w₂.b_star := by
      have h1 : w₂.y_v ≤ (2 * w₂.w_star + 1 + w₂.b_star) / 3 := by simpa [hv2eq] using hNT₂.2.2.2
      exact le_trans (Nat.mul_le_mul_left 3 h1) (Nat.mul_div_le _ 3)
    have hx4 : 4 * w₂.x_u ≤ 2 * w₂.w_star + 1 + w₂.b_star := by
      have h1 : w₂.x_u ≤ (2 * w₂.w_star + 1 + w₂.b_star) / 4 := by simpa [hu3eq] using hNT₂.2.2.1
      exact le_trans (Nat.mul_le_mul_left 4 h1) (Nat.mul_div_le _ 4)
    refine ⟨G_R + G_B, bB, bR, by omega, hG, hgap, by omega, ?_⟩
    rcases smart_pair23_or_fail (w := w₂.w_star) (b := w₂.b_star) (bR := bB) (bB := bR)
      (x := w₂.y_v) (y := w₂.x_u) (G_R := G_B) (G_B := G_R) (tgt := tgt)
      (by omega) (by omega) (by omega) (by omega) hy3 hx4 (by omega) with
      ⟨t, ht1, ht2, ht3, ht4⟩ | ⟨t, ht1, ht2, ht3, ht4⟩ | hf
    · left
      have hd : (2 * w₂.w_star + 1 - t + (bB - t)) / (w₂.v + 1) = (2 * w₂.w_star + 1 - t + (bB - t)) / 3 := by rw [hv2eq]
      have hs := hBlue t ht1 ht2 (by rw [hd]; exact ht3)
      rw [hd] at hs; exact le_trans (Nat.add_le_add_left (by omega) _) hs
    · left
      have hd : (2 * w₂.w_star + 1 - t + (bR - t)) / (w₂.u + 1) = (2 * w₂.w_star + 1 - t + (bR - t)) / 4 := by rw [hu3eq]
      have hs := hRed t ht1 ht2 (by rw [hd]; exact ht3)
      rw [hd] at hs; exact le_trans (Nat.add_le_add_left (by omega) _) hs
    · right
      have hE : w₂.y_v + w₂.x_u - 1 - w₂.w_star = layerW ctx.F 4 - ctx.Δ := by omega
      have hGcomm : G_B + G_R = G_R + G_B := add_comm _ _
      rwa [hE, hGcomm] at hf

set_option maxHeartbeats 1200000 in
private lemma noTrig_s1_3_s2_4_sameK_arith
    {w b bR₂ bB₂ E₃ E₄ G₁ G₂ bon : ℕ}
    (hw : 3 ≤ w) (hb : 3 * b < 2 * w)
    (hE₃_pos : 1 ≤ E₃) (hE₄_pos : 1 ≤ E₄) (hE43 : E₄ ≤ E₃)
    (hE₃_hi : 3 * (w + 1 + E₃) ≤ 2 * (2 * w + 1 + b))
    (hE₄_hi : 12 * (w + 1 + E₄) ≤ 7 * (2 * w + 1 + b))
    (hbRB₂ : bR₂ + bB₂ ≤ b)
    (hbon1 : 1 ≤ bon) (hbon2 : 1 ≤ b → 2 ≤ bon)
    (hG : b = 0 ∨ (b ≤ 6 * G₁ + 1 ∧ b ≤ 6 * G₂ + 1))
    (ht1 : bon ≤ E₄) (ht2 : bon + 1 ≤ E₃)
    (hf₁ : PairFail22 w b (b / 2) E₃ G₁ (E₄ + 1 - bon))
    (h2T : 4 * (w + G₁ + 1) ≤ 4 * (E₄ + 1 - bon) + (2 * w + 1 + b / 2 + (E₃ - E₄)) ∨
      4 * (E₃ + w + 1) ≤ 2 * w + 1 + b / 2 + (E₃ - E₄) + 4 * ((2 * w + 1 + b) / 3))
    (hf₂ : PairFail23 w b bR₂ bB₂ E₄ G₂ ((E₃ - bon + 1) / 2)) : False := by
  have hbh1 : 2 * (b / 2) ≤ b := by omega
  have hbh2 : b ≤ 2 * (b / 2) + 1 := by omega
  have hq3_le : 3 * ((2 * w + 1 + b) / 3) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 3
  have ht1_eq : (E₄ + 1 - bon) + bon = E₄ + 1 := by omega
  have ht2_lo : E₃ - bon ≤ 2 * ((E₃ - bon + 1) / 2) := by omega
  have ht2_hi : 2 * ((E₃ - bon + 1) / 2) ≤ E₃ - bon + 1 := by omega
  have ht2_eq : (E₃ - bon) + bon = E₃ := by omega
  have hE34_eq : (E₃ - E₄) + E₄ = E₃ := by omega
  generalize b / 2 = bh at hbh1 hbh2 hf₁ h2T
  generalize (2 * w + 1 + b) / 3 = q3 at hq3_le h2T
  generalize E₄ + 1 - bon = tgt1 at ht1_eq hf₁ h2T
  generalize (E₃ - bon + 1) / 2 = tgt2 at ht2_lo ht2_hi hf₂
  generalize E₃ - E₄ = d34 at hE34_eq h2T
  rcases hG with rfl | ⟨hG1, hG2⟩
  · rcases hf₁ with h1 | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
      rcases hf₂ with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ |
        ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ <;> linarith
  · by_cases hb0 : b = 0
    · subst hb0
      rcases hf₁ with h1 | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
        rcases hf₂ with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ |
          ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ <;> linarith
    · have hbon2' : 2 ≤ bon := hbon2 (by omega)
      rcases h2T with h2Ta | h2Tb <;>
        rcases hf₁ with h1 | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
        rcases hf₂ with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ |
          ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ <;> linarith

set_option maxHeartbeats 800000 in
private lemma noTrig_s1_3_s2_4_diffK_arith
    {w₁ b₁ w₂ b₂ bR₂ bB₂ E₃ E₄ G₁ G₂ bon : ℕ}
    (hw₁ : 3 ≤ w₁) (_hw₂ : 3 ≤ w₂)
    (hb₁ : 3 * b₁ < 2 * w₁) (hb₁₂ : 3 * b₁ < 2 * w₂) (hb₂₁ : 3 * b₂ < 2 * w₁) (hb₂ : 3 * b₂ < 2 * w₂)
    (_hE₃_pos : 1 ≤ E₃) (hE₄_pos : 1 ≤ E₄) (hE43 : E₄ ≤ E₃)
    (hE₃_hi : 3 * (w₁ + 1 + E₃) ≤ 2 * (2 * w₁ + 1 + b₁))
    (hE₄_hi1 : 12 * (w₁ + 1 + E₄) ≤ 7 * (2 * w₁ + 1 + b₁))
    (hE₄_hi2 : 12 * (w₂ + 1 + E₄) ≤ 7 * (2 * w₂ + 1 + b₂))
    (hbRB₂ : bR₂ + bB₂ ≤ b₂)
    (hbon1 : 1 ≤ bon) (hbon2 : 1 ≤ b₁ ∨ 1 ≤ b₂ → 2 ≤ bon)
    (hG1w : 3 * G₁ + b₂ + 1 ≥ w₂) (hG2w : 3 * G₂ + b₁ + 1 ≥ w₁)
    (hG1 : b₁ ≤ 6 * G₁ + 1) (hG2 : b₂ ≤ 6 * G₂ + 1)
    (ht1 : bon ≤ E₄) (ht2 : bon + 1 ≤ E₃)
    (hf₁ : PairFail22 w₁ b₁ (b₁ / 2) E₃ G₁ (E₄ + 1 - bon))
    (h2T : 4 * (w₁ + G₁ + 1) ≤ 4 * (E₄ + 1 - bon) + (2 * w₁ + 1 + b₁ / 2 + (E₃ - E₄)) ∨
      4 * (E₃ + w₁ + 1) ≤ 2 * w₁ + 1 + b₁ / 2 + (E₃ - E₄) + 4 * ((2 * w₁ + 1 + b₁) / 3))
    (hf₂ : PairFail23 w₂ b₂ bR₂ bB₂ E₄ G₂ ((E₃ - bon + 1) / 2)) : False := by
  have hbh1 : 2 * (b₁ / 2) ≤ b₁ := by omega
  have hbh2 : b₁ ≤ 2 * (b₁ / 2) + 1 := by omega
  have hq3_le : 3 * ((2 * w₁ + 1 + b₁) / 3) ≤ 2 * w₁ + 1 + b₁ := Nat.mul_div_le _ 3
  have ht1_eq : (E₄ + 1 - bon) + bon = E₄ + 1 := by omega
  have ht2_lo : E₃ - bon ≤ 2 * ((E₃ - bon + 1) / 2) := by omega
  have ht2_hi : 2 * ((E₃ - bon + 1) / 2) ≤ E₃ - bon + 1 := by omega
  have ht2_eq : (E₃ - bon) + bon = E₃ := by omega
  have hE34_eq : (E₃ - E₄) + E₄ = E₃ := by omega
  generalize b₁ / 2 = bh at hbh1 hbh2 hf₁ h2T
  generalize (2 * w₁ + 1 + b₁) / 3 = q3 at hq3_le h2T
  generalize E₄ + 1 - bon = tgt1 at ht1_eq hf₁ h2T
  generalize (E₃ - bon + 1) / 2 = tgt2 at ht2_lo ht2_hi hf₂
  generalize E₃ - E₄ = d34 at hE34_eq h2T
  by_cases hb0 : b₁ = 0 ∧ b₂ = 0
  · rcases hb0 with ⟨rfl, rfl⟩
    rcases hf₁ with h1 | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
      rcases hf₂ with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ |
        ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ <;> linarith
  · have hbon2' : 2 ≤ bon := hbon2 (by omega)
    rcases h2T with h2Ta | h2Tb <;>
      rcases hf₁ with h1 | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
      rcases hf₂ with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ |
        ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ <;> linarith

set_option maxHeartbeats 600000 in
/-- Closes `h_min = s₁ = 3 (2, 2)` vs `s₂ = 4` when `w₁` is NOT cross-triggered at `3`. -/
theorem noTrig_close_s1_3_s2_4_no_cross_rem (ctx : CaseIICtx) (htop : CaseIITopData ctx)
    (hallNT : ∀ h ∈ ctx.T, ¬ IsZOCovered ctx h → ∃ w : TrappedWitness ctx h, IsNoTrigBounded w)
    (hlow : ∀ h ∈ Finset.Icc 1 2, layerW ctx.F h ≤ ctx.Δ + layerW ctx.F' h)
    (w₁ : TrappedWitness ctx 3) (hNT₁ : IsNoTrigBounded w₁)
    (w₂ : TrappedWitness ctx 4) (hNT₂ : IsNoTrigBounded w₂)
    (hnocross : (w₂.u = 2 ∧ w₂.v = 3 ∧ countGe w₁.b' 3 ≤ (2 * w₁.w_star + 1 + w₁.b_star) / 4) ∨
      (w₂.u = 3 ∧ w₂.v = 2 ∧ countGe w₁.a' 3 ≤ (2 * w₁.w_star + 1 + w₁.b_star) / 4)) :
    ctx.Goal := by
  have hKb₁ := ctx.hK_bounds w₁.hK; have hKb₂ := ctx.hK_bounds w₂.hK
  have ⟨hW1_sub, hW1_pos⟩ := w₁.hWh_sub_Δ; have ⟨hW2_sub, hW2_pos⟩ := w₂.hWh_sub_Δ
  have hu1_2 : w₁.u = 2 := by have := hNT₁.1; have := hNT₁.2.1; have := w₁.huv; omega
  have hv1_2 : w₁.v = 2 := by have := hNT₁.1; have := hNT₁.2.1; have := w₁.huv; omega
  have hsum4 : (w₂.u - 1) + (w₂.v - 1) = 3 := by
    rcases hnocross with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> omega
  have hE43 : layerW ctx.F 4 - ctx.Δ ≤ layerW ctx.F 3 - ctx.Δ := by
    have hW_anti : layerW ctx.F 4 ≤ layerW ctx.F 3 :=
      layerW_shiftFam_antitone ctx.hn ctx.hm ctx.hS (by omega) (by omega)
    omega
  have hbon1 := ctx.hBonus_pos
  have hbon2 : 1 ≤ w₁.b_star ∨ 1 ≤ w₂.b_star → 2 ≤ ctx.Bonus := fun h => by
    rcases h with h1 | h2
    · exact bonus_ge2_of_bdry_pos ctx htop w₁.hK h1
    · exact bonus_ge2_of_bdry_pos ctx htop w₂.hK h2
  have htau2 : ∃ α₂ β₂, α₂ + β₂ = 1 ∧ layerW ctx.F 2 ≤ ctx.Δ + tauAB ctx.H α₂ β₂ := by
    by_cases hp : 1 ≤ layerW ctx.F' 2
    · obtain ⟨α₂, β₂, hs, hle⟩ := layerW_le_tauAB_of_arrowsFam ctx.hF'_val ctx.hH_arr le_rfl hp
      exact ⟨α₂, β₂, hs, le_trans (hlow 2 (by simp)) (by omega)⟩
    · exact ⟨0, 1, rfl, le_trans (hlow 2 (by simp)) (by omega)⟩
  obtain ⟨α₂, β₂, hsum2, hW2_le⟩ := htau2
  have hhi_zero4 : ∀ h ∈ Finset.Icc 5 ctx.D,
      ∃ α β, α + β = h - 1 ∧ layerW ctx.F h + 0 ≤ ctx.Δ + tauAB ctx.H α β := fun h hh => by
    obtain ⟨α, β, hs, hle⟩ := noTrig_any_layer_covered ctx hallNT
      (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩)
    exact ⟨α, β, hs, by simpa using hle⟩
  have hzo_mid4 : ∀ h ∈ Finset.Icc 4 (4 - 1), IsZOCovered ctx h := by
    intro h hh; simp only [Finset.mem_Icc] at hh; omega
  by_cases hE3_bon : layerW ctx.F 3 ≤ ctx.Δ + ctx.Bonus
  · refine trig_close_skip_M1_surp ctx (M := 2) (by omega) (by have := ctx.hD5; omega) hlow
      (fun _ => 0)
      (fun h hh => by
        obtain ⟨α, β, hs, hle⟩ := noTrig_any_layer_covered ctx hallNT
          (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩)
        exact ⟨α, β, hs, by simpa using hle⟩) ?_
    simp only [Finset.sum_const_zero, add_zero]; exact hE3_bon
  by_cases hE4_lt_bon : layerW ctx.F 4 < ctx.Δ + ctx.Bonus
  · have htau3 : layerW ctx.F 3 ≤ ctx.Δ + tauAB ctx.H 1 1 := by
      have h1 := noTrig_layerW_le_add_tauAB ctx w₁.hhT w₁ hNT₁.1 hNT₁.2.1
      rwa [hu1_2, hv1_2] at h1
    refine trig_close_M1_plus_tau11_skip ctx (s := 4) (α₂ := α₂) (β₂ := β₂)
      le_rfl (by have := ctx.hD5; omega) hsum2 (hlow 1 (by simp)) hzo_mid4 (fun _ => 0) hhi_zero4 ?_
    simp only [Finset.sum_const_zero, add_zero]; omega
  set E₃ := layerW ctx.F 3 - ctx.Δ
  set E₄ := layerW ctx.F 4 - ctx.Δ
  have ht1 : ctx.Bonus ≤ E₄ := by dsimp only [E₄]; omega
  have ht2 : ctx.Bonus + 1 ≤ E₃ := by dsimp only [E₃]; omega
  have hb₁_lt : 3 * w₁.b_star < 2 * w₁.w_star := by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega
  have hb₁₂_lt : 3 * w₁.b_star < 2 * w₂.w_star := by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega
  have hb₂₁_lt : 3 * w₂.b_star < 2 * w₁.w_star := by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega
  have hb₂_lt : 3 * w₂.b_star < 2 * w₂.w_star := by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega
  have hcap1 : noTrigBCap w₁.b_star w₁.u w₁.v = w₁.b_star / 2 := by
    unfold noTrigBCap; rw [if_pos (by omega)]
  have hE₃_hi : 3 * (w₁.w_star + 1 + E₃) ≤ 2 * (2 * w₁.w_star + 1 + w₁.b_star) := by
    have hx : 3 * w₁.x_u ≤ 2 * w₁.w_star + 1 + w₁.b_star :=
      le_trans (Nat.mul_le_mul_left 3 (by simpa [hu1_2] using hNT₁.2.2.1)) (Nat.mul_div_le _ 3)
    have hy : 3 * w₁.y_v ≤ 2 * w₁.w_star + 1 + w₁.b_star :=
      le_trans (Nat.mul_le_mul_left 3 (by simpa [hv1_2] using hNT₁.2.2.2)) (Nat.mul_div_le _ 3)
    dsimp only [E₃]; omega
  have hE₄_hi1 : 12 * (w₁.w_star + 1 + E₄) ≤ 7 * (2 * w₁.w_star + 1 + w₁.b_star) := by
    have hcross := witness_cross_countGe_sum_ge htop.hk0 w₁ w₂
    rcases hnocross with ⟨hu2, hv3, hq3⟩ | ⟨hu3, hv2, hq3⟩
    · have hca2 : countGe w₁.a' w₂.u = w₁.x_u := by dsimp only [TrappedWitness.x_u]; rw [hu2, hu1_2]
      have hx3 : 3 * w₁.x_u ≤ 2 * w₁.w_star + 1 + w₁.b_star :=
        le_trans (Nat.mul_le_mul_left 3 (by simpa [hu1_2] using hNT₁.2.2.1)) (Nat.mul_div_le _ 3)
      have hy4 : 4 * countGe w₁.b' 3 ≤ 2 * w₁.w_star + 1 + w₁.b_star :=
        le_trans (Nat.mul_le_mul_left 4 hq3) (Nat.mul_div_le _ 4)
      rw [hca2, hv3] at hcross; dsimp only [E₄]; omega
    · have hcb2 : countGe w₁.b' w₂.v = w₁.y_v := by dsimp only [TrappedWitness.y_v]; rw [hv2, hv1_2]
      have hy3 : 3 * w₁.y_v ≤ 2 * w₁.w_star + 1 + w₁.b_star :=
        le_trans (Nat.mul_le_mul_left 3 (by simpa [hv1_2] using hNT₁.2.2.2)) (Nat.mul_div_le _ 3)
      have hx4 : 4 * countGe w₁.a' 3 ≤ 2 * w₁.w_star + 1 + w₁.b_star :=
        le_trans (Nat.mul_le_mul_left 4 hq3) (Nat.mul_div_le _ 4)
      rw [hcb2, hu3] at hcross; dsimp only [E₄]; omega
  obtain ⟨G_R₁, G_B₁, hG₁, hgap₁, hRed₁, hBlue₁, hRed2T₁, hBlue2T₁⟩ := witness_multi_smart_full htop w₁ hNT₁.1 hNT₁.2.1
  have hxu1_pos : 1 ≤ w₁.x_u := by
    have := w₁.hxu_lo; dsimp only [TrappedWitness.x_u, TrappedWitness.a', TrappedWitness.W₁]; omega
  have hyv1_pos : 1 ≤ w₁.y_v := by
    have := w₁.hyv_lo; dsimp only [TrappedWitness.y_v, TrappedWitness.b', TrappedWitness.W₂]; omega
  -- Check `t = 0` two-tier (`v' = 3`) on `w₁` first!
  have h2T_or_close :
      (4 * (w₁.w_star + (G_R₁ + G_B₁) + 1) ≤ 4 * (E₄ + 1 - ctx.Bonus) + (2 * w₁.w_star + 1 + w₁.b_star / 2 + (E₃ - E₄)) ∨
       4 * (E₃ + w₁.w_star + 1) ≤ 2 * w₁.w_star + 1 + w₁.b_star / 2 + (E₃ - E₄) + 4 * ((2 * w₁.w_star + 1 + w₁.b_star) / 3)) ∨
      ctx.Goal := by
    by_cases hcond :
        4 * (w₁.w_star + (G_R₁ + G_B₁) + 1) ≤ 4 * (E₄ + 1 - ctx.Bonus) + (2 * w₁.w_star + 1 + w₁.b_star / 2 + (E₃ - E₄)) ∨
        4 * (E₃ + w₁.w_star + 1) ≤ 2 * w₁.w_star + 1 + w₁.b_star / 2 + (E₃ - E₄) + 4 * ((2 * w₁.w_star + 1 + w₁.b_star) / 3)
    · exact Or.inl hcond
    · right
      push Not at hcond
      have htau_eq : tauAB ctx.H (w₁.u - 1) (w₁.v - 1) = tauAB ctx.H 1 1 := by rw [hu1_2, hv1_2]
      have hcross := witness_cross_countGe_sum_ge htop.hk0 w₁ w₂
      rcases hnocross with ⟨hu2, hv3, _⟩ | ⟨hu3, hv2, _⟩
      · have hca2 : countGe w₁.a' w₂.u = w₁.x_u := by dsimp only [TrappedWitness.x_u]; rw [hu2, hu1_2]
        rw [hca2, hv3] at hcross
        have hx1_q : w₁.x_u ≤ (2 * w₁.w_star + 1 + w₁.b_star) / 3 := by simpa [hu1_2] using hNT₁.2.2.1
        have hx1_le_w : w₁.x_u ≤ w₁.w_star := by have := Nat.mul_div_le (2 * w₁.w_star + 1 + w₁.b_star) 3; omega
        have hcb3 : 1 ≤ countGe w₁.b' 3 := by omega
        have hdiff : w₁.y_v - countGe w₁.b' 3 ≤ E₃ - E₄ := by omega
        have hlt : 2 * w₁.w_star + 1 - 0 + (noTrigBCap w₁.b_star w₁.u w₁.v - 0) +
            (3 - w₁.v) * (w₁.y_v - countGe w₁.b' 3) < (3 + 1) * (w₁.y_v + G_B₁) := by
          rw [hcap1, hv1_2]; omega
        have hs := hBlue2T₁ 0 3 (by omega) hcb3 (by omega) (by omega) hlt
        rw [htau_eq, hcap1, hv1_2] at hs
        have hdiv : (2 * w₁.w_star + 1 - 0 + (w₁.b_star / 2 - 0) + (3 - 2) * (w₁.y_v - countGe w₁.b' 3)) / (3 + 1) ≤
            (2 * w₁.w_star + 1 + w₁.b_star / 2 + (E₃ - E₄)) / 4 := Nat.div_le_div_right (by omega)
        have h4div := Nat.mul_div_le (2 * w₁.w_star + 1 + w₁.b_star / 2 + (E₃ - E₄)) 4
        refine trig_close_M1_plus_tau11_skip ctx (s := 4) (α₂ := α₂) (β₂ := β₂)
          le_rfl (by have := ctx.hD5; omega) hsum2 (hlow 1 (by simp)) hzo_mid4 (fun _ => 0) hhi_zero4 ?_
        simp only [Finset.sum_const_zero, add_zero]; dsimp only [E₄] at hcond ht1 ⊢; omega
      · have hcb2 : countGe w₁.b' w₂.v = w₁.y_v := by dsimp only [TrappedWitness.y_v]; rw [hv2, hv1_2]
        rw [hcb2, hu3] at hcross
        have hy1_q : w₁.y_v ≤ (2 * w₁.w_star + 1 + w₁.b_star) / 3 := by simpa [hv1_2] using hNT₁.2.2.2
        have hy1_le_w : w₁.y_v ≤ w₁.w_star := by have := Nat.mul_div_le (2 * w₁.w_star + 1 + w₁.b_star) 3; omega
        have hca3 : 1 ≤ countGe w₁.a' 3 := by omega
        have hdiff : w₁.x_u - countGe w₁.a' 3 ≤ E₃ - E₄ := by omega
        have hlt : 2 * w₁.w_star + 1 - 0 + (noTrigBCap w₁.b_star w₁.u w₁.v - 0) +
            (3 - w₁.u) * (w₁.x_u - countGe w₁.a' 3) < (3 + 1) * (w₁.x_u + G_R₁) := by
          rw [hcap1, hu1_2]; omega
        have hs := hRed2T₁ 0 3 (by omega) hca3 (by omega) (by omega) hlt
        rw [htau_eq, hcap1, hu1_2] at hs
        have hdiv : (2 * w₁.w_star + 1 - 0 + (w₁.b_star / 2 - 0) + (3 - 2) * (w₁.x_u - countGe w₁.a' 3)) / (3 + 1) ≤
            (2 * w₁.w_star + 1 + w₁.b_star / 2 + (E₃ - E₄)) / 4 := Nat.div_le_div_right (by omega)
        have h4div := Nat.mul_div_le (2 * w₁.w_star + 1 + w₁.b_star / 2 + (E₃ - E₄)) 4
        refine trig_close_M1_plus_tau11_skip ctx (s := 4) (α₂ := α₂) (β₂ := β₂)
          le_rfl (by have := ctx.hD5; omega) hsum2 (hlow 1 (by simp)) hzo_mid4 (fun _ => 0) hhi_zero4 ?_
        simp only [Finset.sum_const_zero, add_zero]; dsimp only [E₄] at hcond ht1 ⊢; omega
  rcases h2T_or_close with h2T_fail | hGoal
  swap
  · exact hGoal
  rcases smart_pair22_or_fail (w := w₁.w_star) (b := w₁.b_star) (bh := w₁.b_star / 2)
    (x := w₁.x_u) (y := w₁.y_v) (G_R := G_R₁) (G_B := G_B₁) (tgt := E₄ + 1 - ctx.Bonus)
    (by omega) hxu1_pos hyv1_pos (by omega) with ⟨t, ht_1, ht_2, ht_3, ht_4⟩ | ⟨t, ht_1, ht_2, ht_3, ht_4⟩ | hf₁
  · have hd : (2 * w₁.w_star + 1 - t + (noTrigBCap w₁.b_star w₁.u w₁.v - t)) / (w₁.u + 1) =
        (2 * w₁.w_star + 1 - t + (w₁.b_star / 2 - t)) / 3 := by rw [hcap1, hu1_2]
    have htau_eq : tauAB ctx.H (w₁.u - 1) (w₁.v - 1) = tauAB ctx.H 1 1 := by rw [hu1_2, hv1_2]
    have hs := hRed₁ t ht_1 ht_2 (by rw [hd]; exact ht_3)
    rw [hd, htau_eq] at hs
    refine trig_close_M1_plus_tau11_skip ctx (s := 4) (α₂ := α₂) (β₂ := β₂)
      le_rfl (by have := ctx.hD5; omega) hsum2 (hlow 1 (by simp)) hzo_mid4 (fun _ => 0) hhi_zero4 ?_
    simp only [Finset.sum_const_zero, add_zero]; dsimp only [E₄] at ht_4 ht1; omega
  · have hd : (2 * w₁.w_star + 1 - t + (noTrigBCap w₁.b_star w₁.u w₁.v - t)) / (w₁.v + 1) =
        (2 * w₁.w_star + 1 - t + (w₁.b_star / 2 - t)) / 3 := by rw [hcap1, hv1_2]
    have htau_eq : tauAB ctx.H (w₁.u - 1) (w₁.v - 1) = tauAB ctx.H 1 1 := by rw [hu1_2, hv1_2]
    have hs := hBlue₁ t ht_1 ht_2 (by rw [hd]; exact ht_3)
    rw [hd, htau_eq] at hs
    refine trig_close_M1_plus_tau11_skip ctx (s := 4) (α₂ := α₂) (β₂ := β₂)
      le_rfl (by have := ctx.hD5; omega) hsum2 (hlow 1 (by simp)) hzo_mid4 (fun _ => 0) hhi_zero4 ?_
    simp only [Finset.sum_const_zero, add_zero]; dsimp only [E₄] at ht_4 ht1; omega
  · obtain ⟨G₂, bR₂, bB₂, hbRB₂, hG₂, hgap₂, hE₄_hi2, hres₂⟩ :=
      w4_smart_bRB_or_fail_s3 htop w₂ hNT₂ ((E₃ - ctx.Bonus + 1) / 2)
    rcases hres₂ with hok₂ | hf₂
    · by_cases hall5 : ∀ h ∈ Finset.Icc 5 ctx.D, IsZOCovered ctx h
      · refine trig_close_double_tau_M2_zero_clean ctx hsum4 hlow hall5 ?_
        dsimp only [E₃] at hok₂ ht2; omega
      · push Not at hall5
        set BadHi5 := (Finset.Icc 5 ctx.D).filter (fun h => ¬ IsZOCovered ctx h)
        have hBadHi5_ne : BadHi5.Nonempty := by
          obtain ⟨h, hh, hnot⟩ := hall5; exact ⟨h, Finset.mem_filter.mpr ⟨hh, hnot⟩⟩
        set s₃ := BadHi5.min' hBadHi5_ne
        have hs₃_Icc : s₃ ∈ Finset.Icc 5 ctx.D := (Finset.mem_filter.mp (Finset.min'_mem BadHi5 hBadHi5_ne)).1
        have hs₃_lo : 5 ≤ s₃ := (Finset.mem_Icc.mp hs₃_Icc).1
        have hs₃_D : s₃ ≤ ctx.D := (Finset.mem_Icc.mp hs₃_Icc).2
        have hzo5_mid : ∀ h ∈ Finset.Icc 5 (s₃ - 1), IsZOCovered ctx h := by
          intro h hh; by_contra hnot
          have hm : h ∈ BadHi5 := Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; omega⟩, hnot⟩
          have hle := Finset.min'_le BadHi5 h hm
          have := (Finset.mem_Icc.mp hh).2; omega
        have hW_s3 : layerW ctx.F s₃ ≤ layerW ctx.F 4 :=
          layerW_shiftFam_antitone ctx.hn ctx.hm ctx.hS (by omega) (by omega)
        refine trig_close_double_tau_M2_skip_clean ctx hs₃_lo hs₃_D hsum4 hlow hzo5_mid (fun _ => 0)
          (fun h hh => by
            obtain ⟨α, β, hs, hle⟩ := noTrig_any_layer_covered ctx hallNT
              (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩)
            exact ⟨α, β, hs, by simpa using hle⟩) ?_
        simp only [Finset.sum_const_zero, add_zero]; dsimp only [E₃] at hok₂ ht2; omega
    · have hK := witness_pair_hK w₁ w₂ hG₁ hgap₁ hG₂ hgap₂
      have hf₁' : PairFail22 w₁.w_star w₁.b_star (w₁.b_star / 2) E₃ (G_R₁ + G_B₁) (E₄ + 1 - ctx.Bonus) := by
        dsimp only [E₃]; rwa [← hW1_sub] at hf₁
      rcases hK with ⟨hw_eq, hb_eq, hG_eq⟩ | ⟨hG1w, hG2w, hG1, hG2⟩
      · rw [← hb_eq] at hbRB₂
        rw [← hw_eq, ← hb_eq] at hf₂
        exact False.elim (noTrig_s1_3_s2_4_sameK_arith hKb₁.2.2.1 hb₁_lt
          (by dsimp only [E₃]; omega) (by dsimp only [E₄]; omega) hE43
          hE₃_hi hE₄_hi1 hbRB₂ hbon1 (fun h => hbon2 (Or.inl h)) hG_eq ht1 ht2 hf₁' h2T_fail hf₂)
      · exact False.elim (noTrig_s1_3_s2_4_diffK_arith hKb₁.2.2.1 hKb₂.2.2.1
          hb₁_lt hb₁₂_lt hb₂₁_lt hb₂_lt (by dsimp only [E₃]; omega) (by dsimp only [E₄]; omega) hE43
          hE₃_hi hE₄_hi1 hE₄_hi2 hbRB₂ hbon1 hbon2 hG1w hG2w hG1 hG2 ht1 ht2 hf₁' h2T_fail hf₂)

end Erdos561
