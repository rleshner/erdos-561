module

public import Erdos561.Gap2.Arith.Gap2CaseIITrigC4NoTrigArith

@[expose] public section

namespace Erdos561

private lemma add_le_sub_pos_c {a b c d : ℕ} (ha : 1 ≤ a) (h : a ≤ b - c - d) :
    a + c + d ≤ b := by omega

/-! ### 1. `s₁ = M + 1 ≥ 6` Universal Skip-`s₂` Arithmetic (`u = 2` and `3 ≤ u, v`) -/

set_option maxHeartbeats 800000 in
/-- For `5 ≤ M ≤ 21` (`s₁ = M + 1 ≥ 6`, `u = 2, v = M`), `surp_bRB(s₁) + bonus ≥ E₁ + (M / 2 + 1)`
whenever `bonus ≥ 1` (and `bonus ≥ 2` when `1 ≤ b`). -/
lemma noTrig_ge6_skip_surp_u2 {w b M x y bonus bR bB : ℕ}
    (hw : 3 ≤ w) (hb : 3 * b < 2 * w)
    (hM5 : 5 ≤ M) (hM22 : M ≤ 22)
    (hbon1 : 1 ≤ bonus) (hbon2 : 1 ≤ b → 2 ≤ bonus)
    (hx : x ≤ (2 * w + 1 + b) / 3) (hy : y ≤ (2 * w + 1 + b) / (M + 1))
    (hsum : w + 2 ≤ x + y) (hbRB : bR + bB ≤ b) :
    let E := x + y - 1 - w
    let slack := M / 2 + 1
    (E + slack ≤ bonus) ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < y ∧ (2 * w + 1 - t + (bR - t)) / 3 < x ∧
      E + slack ≤ (w - (2 * w + 1 - t + (bR - t)) / 3 - t) + bonus) ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < x ∧ (2 * w + 1 - t + (bB - t)) / (M + 1) < y ∧
      E + slack ≤ (w - (2 * w + 1 - t + (bB - t)) / (M + 1) - t) + bonus) := by
  intro E slack
  have hx3 : 3 * x ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_left 3 hx) (Nat.mul_div_le _ 3)
  have hyM : (M + 1) * y ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_left (M + 1) hy) (Nat.mul_div_le _ (M + 1))
  have hE_eq : E + w + 1 = x + y := by dsimp only [E]; omega
  have hsl_hi : 2 * slack ≤ M + 2 := by dsimp only [slack]; omega
  clear hx hy
  by_cases htriv : E + slack ≤ bonus
  · exact Or.inl htriv
  right
  set tgt := E + slack - bonus
  have ht_pos : 1 ≤ tgt := by dsimp only [tgt]; omega
  have ht_eq : tgt + bonus = E + slack := by dsimp only [tgt]; omega
  clear_value tgt
  have hbon_b : b = 0 ∧ 1 ≤ bonus ∨ 1 ≤ b ∧ 2 ≤ bonus := by
    by_cases hb0 : b = 0
    · exact Or.inl ⟨hb0, hbon1⟩
    · exact Or.inr ⟨by omega, hbon2 (by omega)⟩
  by_cases hR :
      (2 * w + 1 + bR < 3 * x → tgt + (2 * w + 1 + bR) / 3 ≤ w) ∧
      (2 * w + 1 < bR + 3 * x → 3 * x ≤ 2 * w + 1 + bR → 2 * tgt + bR + 1 + 2 * x ≤ 3 * x) ∧
      (bR + 3 * x ≤ 2 * w + 1 → tgt + w + 1 + x ≤ 3 * x)
  · left
    have hres := smart_div_target (w := w) (B := bR) (d := 3) (z := x) (opp := y)
      (G_s := 0) (G_o := 0) (tgt := tgt) le_rfl (by omega) (by omega) (by omega)
      (fun h0 => by simpa using hR.1 h0)
      (fun h1 h2 => ⟨by simpa using hR.2.1 h1 h2, by have := hR.2.1 h1 h2; linarith⟩)
      (fun h2 => ⟨by simpa using hR.2.2 h2, by have := hR.2.2 h2; linarith⟩)
    rcases hres with ⟨t, h1, h2, h3, h4⟩
    simp only [add_zero] at h2 h3 h4
    have h4' := add_le_sub_pos_c ht_pos h4
    refine ⟨t, h1, h2, h3, ?_⟩
    generalize (2 * w + 1 - t + (bR - t)) / 3 = q at h4' ⊢; omega
  · right
    have hfR : (2 * w + 1 + bR < 3 * x ∧ w < tgt + (2 * w + 1 + bR) / 3) ∨
        (2 * w + 1 < bR + 3 * x ∧ 3 * x ≤ 2 * w + 1 + bR ∧ 3 * x < 2 * tgt + bR + 1 + 2 * x) ∨
        (bR + 3 * x ≤ 2 * w + 1 ∧ 3 * x < tgt + w + 1 + x) := by
      by_contra hn; push Not at hn
      exact hR ⟨fun h0 => hn.1 h0, fun h1 h2 => hn.2.1 h1 h2, fun h2 => hn.2.2 h2⟩
    clear hR
    have hq3R := Nat.mul_div_le (2 * w + 1 + bR) 3
    generalize (2 * w + 1 + bR) / 3 = q3R at hq3R hfR
    have hMb : (M = 5 ∧ 6 * y ≤ 2 * w + 1 + b ∧ slack = 3) ∨
        (M = 6 ∧ 7 * y ≤ 2 * w + 1 + b ∧ slack = 4) ∨
        (M = 7 ∧ 8 * y ≤ 2 * w + 1 + b ∧ slack = 4) ∨
        (8 ≤ M ∧ M ≤ 11 ∧ 9 * y ≤ 2 * w + 1 + b ∧ slack ≤ 6) ∨
        (12 ≤ M ∧ M ≤ 16 ∧ 13 * y ≤ 2 * w + 1 + b ∧ slack ≤ 9) ∨
        (17 ≤ M ∧ M ≤ 21 ∧ 18 * y ≤ 2 * w + 1 + b ∧ slack ≤ 11) ∨
        (M = 22 ∧ 23 * y ≤ 2 * w + 1 + b ∧ slack = 12) := by
      by_cases h5 : M = 5
      · exact Or.inl ⟨h5, by simpa [h5] using hyM, by simp [slack, h5]⟩
      by_cases h6 : M = 6
      · exact Or.inr (Or.inl ⟨h6, by simpa [h6] using hyM, by simp [slack, h6]⟩)
      by_cases h7 : M = 7
      · exact Or.inr (Or.inr (Or.inl ⟨h7, by simpa [h7] using hyM, by simp [slack, h7]⟩))
      by_cases h11 : M ≤ 11
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, h11,
          le_trans (Nat.mul_le_mul_right y (by omega : 9 ≤ M + 1)) hyM, by omega⟩)))
      by_cases h16 : M ≤ 16
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, h16,
          le_trans (Nat.mul_le_mul_right y (by omega : 13 ≤ M + 1)) hyM, by omega⟩))))
      by_cases h21 : M ≤ 21
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, h21,
          le_trans (Nat.mul_le_mul_right y (by omega : 18 ≤ M + 1)) hyM, by omega⟩)))))
      have h22 : M = 22 := by omega
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h22, by simpa [h22] using hyM, by simp [slack, h22]⟩)))))
    have hqB : (M + 1) * ((2 * w + 1 + bB) / (M + 1)) ≤ 2 * w + 1 + bB := Nat.mul_div_le _ (M + 1)
    have h0B : 2 * w + 1 + bB < (M + 1) * y → tgt + (2 * w + 1 + bB) / (M + 1) ≤ w := by
      intro _
      have hqB6 : 6 * ((2 * w + 1 + bB) / (M + 1)) ≤ 2 * w + 1 + bB :=
        le_trans (Nat.mul_le_mul_right _ (by omega : 6 ≤ M + 1)) hqB
      have hqB9 : 8 ≤ M → 9 * ((2 * w + 1 + bB) / (M + 1)) ≤ 2 * w + 1 + bB := fun h =>
        le_trans (Nat.mul_le_mul_right _ (by omega : 9 ≤ M + 1)) hqB
      have hqB13 : 12 ≤ M → 13 * ((2 * w + 1 + bB) / (M + 1)) ≤ 2 * w + 1 + bB := fun h =>
        le_trans (Nat.mul_le_mul_right _ (by omega : 13 ≤ M + 1)) hqB
      have hqB18 : 17 ≤ M → 18 * ((2 * w + 1 + bB) / (M + 1)) ≤ 2 * w + 1 + bB := fun h =>
        le_trans (Nat.mul_le_mul_right _ (by omega : 18 ≤ M + 1)) hqB
      rcases hMb with ⟨h5, h6y, hsl⟩ | ⟨h6, h7y, hsl⟩ | ⟨h7, h8y, hsl⟩ | ⟨h8, _, h9y, hsl⟩ | ⟨h12, _, h13y, hsl⟩ | ⟨h17, _, h18y, hsl⟩ | ⟨h22, h23y, hsl⟩
      · rcases hbon_b with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
      · have hqB7 : 7 * ((2 * w + 1 + bB) / (M + 1)) ≤ 2 * w + 1 + bB := by rw [h6] at hqB ⊢; exact hqB
        rcases hbon_b with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
      · have hqB8 : 8 * ((2 * w + 1 + bB) / (M + 1)) ≤ 2 * w + 1 + bB := by rw [h7] at hqB ⊢; exact hqB
        rcases hbon_b with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
      · have := hqB9 h8
        rcases hbon_b with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
      · have := hqB13 h12
        rcases hbon_b with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
      · have := hqB18 h17
        rcases hbon_b with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
      · have hqB23 : 23 * ((2 * w + 1 + bB) / (M + 1)) ≤ 2 * w + 1 + bB := by rw [h22] at hqB ⊢; exact hqB
        rcases hbon_b with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
    have h1B : 2 * w + 1 < bB + (M + 1) * y → (M + 1) * y ≤ 2 * w + 1 + bB →
        2 * tgt + bB + 1 + 2 * y ≤ (M + 1) * y := by
      intro _ _
      rcases hMb with ⟨h5, h6y, hsl⟩ | ⟨h6, h7y, hsl⟩ | ⟨h7, h8y, hsl⟩ | ⟨h8, _, h9y, hsl⟩ | ⟨h12, _, h13y, hsl⟩ | ⟨h17, _, h18y, hsl⟩ | ⟨h22, h23y, hsl⟩
      · have hMy : (M + 1) * y = 6 * y := by rw [h5]
        rcases hbon_b with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
      · have hMy : (M + 1) * y = 7 * y := by rw [h6]
        rcases hbon_b with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
      · have hMy : (M + 1) * y = 8 * y := by rw [h7]
        rcases hbon_b with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
      · have hMy : 9 * y ≤ (M + 1) * y := Nat.mul_le_mul_right y (by omega)
        rcases hbon_b with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
      · have hMy : 13 * y ≤ (M + 1) * y := Nat.mul_le_mul_right y (by omega)
        rcases hbon_b with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
      · have hMy : 18 * y ≤ (M + 1) * y := Nat.mul_le_mul_right y (by omega)
        rcases hbon_b with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
      · have hMy : (M + 1) * y = 23 * y := by rw [h22]
        rcases hbon_b with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
    have h2B : bB + (M + 1) * y ≤ 2 * w + 1 → tgt + w + 1 + y ≤ (M + 1) * y := by
      intro _
      rcases hMb with ⟨h5, h6y, hsl⟩ | ⟨h6, h7y, hsl⟩ | ⟨h7, h8y, hsl⟩ | ⟨h8, _, h9y, hsl⟩ | ⟨h12, _, h13y, hsl⟩ | ⟨h17, _, h18y, hsl⟩ | ⟨h22, h23y, hsl⟩
      · have hMy : (M + 1) * y = 6 * y := by rw [h5]
        rcases hbon_b with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> omega
      · have hMy : (M + 1) * y = 7 * y := by rw [h6]
        rcases hbon_b with ⟨_, _⟩ | ⟨_, _⟩
        · rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> omega
        · rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩
          · omega
          · by_contra hlt; push Not at hlt
            have hlo : 8 * E + 5 ≤ 3 * y := by linarith
            have hhi : 3 * y ≤ 4 * E + 10 := by linarith
            have hE1 : E = 1 := by omega
            rw [hE1] at hlo hhi; omega
          · omega
      · have hMy : (M + 1) * y = 8 * y := by rw [h7]
        rcases hbon_b with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
      · have hMy : 9 * y ≤ (M + 1) * y := Nat.mul_le_mul_right y (by omega)
        rcases hbon_b with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
      · have hMy : 13 * y ≤ (M + 1) * y := Nat.mul_le_mul_right y (by omega)
        rcases hbon_b with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
      · have hMy : 18 * y ≤ (M + 1) * y := Nat.mul_le_mul_right y (by omega)
        rcases hbon_b with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
      · have hMy : (M + 1) * y = 23 * y := by rw [h22]
        rcases hbon_b with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
    have hres := smart_div_target (w := w) (B := bB) (d := M + 1) (z := y) (opp := x)
      (G_s := 0) (G_o := 0) (tgt := tgt) (by omega) (by omega) (by omega) (by omega)
      (fun h0 => by simpa using h0B h0)
      (fun h1 h2 => ⟨by simpa using h1B h1 h2, by have := h1B h1 h2; linarith⟩)
      (fun h2 => ⟨by simpa using h2B h2, by have := h2B h2; linarith⟩)
    rcases hres with ⟨t, h1, h2, h3, h4⟩
    simp only [add_zero] at h2 h3 h4
    have h4' := add_le_sub_pos_c ht_pos h4
    refine ⟨t, h1, h2, h3, ?_⟩
    generalize (2 * w + 1 - t + (bB - t)) / (M + 1) = q at h4' ⊢; omega

set_option maxHeartbeats 600000 in
/-- For `3 ≤ u, 3 ≤ v` with `(u, v) ∈ {(3,4),(4,3),(4,4),(3,6),(6,3)}`, `surp_bRB + bonus ≥ E + 4`. -/
lemma noTrig_ge6_skip_surp_ge3 {w b u v x y bonus bR bB : ℕ}
    (hw : 3 ≤ w) (hb : 3 * b < 2 * w)
    (huv : (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) ∨ (u = 4 ∧ v = 4) ∨ (u = 3 ∧ v = 6) ∨ (u = 6 ∧ v = 3))
    (hbon1 : 1 ≤ bonus) (hbon2 : 1 ≤ b → 2 ≤ bonus)
    (hx : x ≤ (2 * w + 1 + b) / (u + 1)) (hy : y ≤ (2 * w + 1 + b) / (v + 1))
    (hsum : w + 2 ≤ x + y) (hbRB : bR + bB ≤ b) :
    let E := x + y - 1 - w
    (E + 4 ≤ bonus) ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < y ∧ (2 * w + 1 - t + (bR - t)) / (u + 1) < x ∧
      E + 4 ≤ (w - (2 * w + 1 - t + (bR - t)) / (u + 1) - t) + bonus) ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < x ∧ (2 * w + 1 - t + (bB - t)) / (v + 1) < y ∧
      E + 4 ≤ (w - (2 * w + 1 - t + (bB - t)) / (v + 1) - t) + bonus) := by
  intro E
  have hxm : (u + 1) * x ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_left (u + 1) hx) (Nat.mul_div_le _ (u + 1))
  have hym : (v + 1) * y ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_left (v + 1) hy) (Nat.mul_div_le _ (v + 1))
  have hE_eq : E + w + 1 = x + y := by dsimp only [E]; omega
  clear hx hy
  by_cases htriv : E + 4 ≤ bonus
  · exact Or.inl htriv
  right
  set tgt := E + 4 - bonus
  have ht_pos : 1 ≤ tgt := by dsimp only [tgt]; omega
  have ht_eq : tgt + bonus = E + 4 := by dsimp only [tgt]; omega
  clear_value tgt
  have hbon_b : b = 0 ∧ 1 ≤ bonus ∨ 1 ≤ b ∧ 2 ≤ bonus := by
    by_cases hb0 : b = 0
    · exact Or.inl ⟨hb0, hbon1⟩
    · exact Or.inr ⟨by omega, hbon2 (by omega)⟩
  have hcore : ∀ (d e a c p q : ℕ),
      ((d = 4 ∧ e = 5) ∨ (d = 5 ∧ e = 4) ∨ (d = 5 ∧ e = 5) ∨ (d = 4 ∧ e = 7) ∨ (d = 7 ∧ e = 4)) →
      d * a ≤ 2 * w + 1 + b → e * c ≤ 2 * w + 1 + b →
      E + w + 1 = a + c → p + q ≤ b →
      (∃ t, t ≤ 2 * w + 1 ∧ t < c ∧ (2 * w + 1 - t + (p - t)) / d < a ∧
        E + 4 ≤ (w - (2 * w + 1 - t + (p - t)) / d - t) + bonus) ∨
      (∃ t, t ≤ 2 * w + 1 ∧ t < a ∧ (2 * w + 1 - t + (q - t)) / e < c ∧
        E + 4 ≤ (w - (2 * w + 1 - t + (q - t)) / e - t) + bonus) := by
    intro d e a c p q hde ha hc hEa hpq
    by_cases hR :
        (2 * w + 1 + p < d * a → tgt + (2 * w + 1 + p) / d ≤ w) ∧
        (2 * w + 1 < p + d * a → d * a ≤ 2 * w + 1 + p → 2 * tgt + p + 1 + 2 * a ≤ d * a) ∧
        (p + d * a ≤ 2 * w + 1 → tgt + w + 1 + a ≤ d * a)
    · left
      have hres := smart_div_target (w := w) (B := p) (d := d) (z := a) (opp := c)
        (G_s := 0) (G_o := 0) (tgt := tgt)
        (by rcases hde with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)
        (by omega)
        (by rcases hde with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)
        (by rcases hde with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)
        (fun h0 => by simpa using hR.1 h0)
        (fun h1 h2 => ⟨by simpa using hR.2.1 h1 h2, by have := hR.2.1 h1 h2; linarith⟩)
        (fun h2 => ⟨by simpa using hR.2.2 h2, by have := hR.2.2 h2; linarith⟩)
      rcases hres with ⟨t, h1, h2, h3, h4⟩
      simp only [add_zero] at h2 h3 h4
      have h4' := add_le_sub_pos_c ht_pos h4
      refine ⟨t, h1, h2, h3, ?_⟩
      generalize (2 * w + 1 - t + (p - t)) / d = q0 at h4' ⊢; omega
    · right
      have hfR : (2 * w + 1 + p < d * a ∧ w < tgt + (2 * w + 1 + p) / d) ∨
          (2 * w + 1 < p + d * a ∧ d * a ≤ 2 * w + 1 + p ∧ d * a < 2 * tgt + p + 1 + 2 * a) ∨
          (p + d * a ≤ 2 * w + 1 ∧ d * a < tgt + w + 1 + a) := by
        by_contra hn; push Not at hn
        exact hR ⟨fun h0 => hn.1 h0, fun h1 h2 => hn.2.1 h1 h2, fun h2 => hn.2.2 h2⟩
      clear hR
      have hqd := Nat.mul_div_le (2 * w + 1 + p) d
      have hqe := Nat.mul_div_le (2 * w + 1 + q) e
      have h0B : 2 * w + 1 + q < e * c → tgt + (2 * w + 1 + q) / e ≤ w := by
        intro _
        rcases hde with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases hbon_b with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
      have h1B : 2 * w + 1 < q + e * c → e * c ≤ 2 * w + 1 + q → 2 * tgt + q + 1 + 2 * c ≤ e * c := by
        intro _ _
        rcases hde with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases hbon_b with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
      have h2B : q + e * c ≤ 2 * w + 1 → tgt + w + 1 + c ≤ e * c := by
        intro _
        rcases hde with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases hbon_b with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
      have hres := smart_div_target (w := w) (B := q) (d := e) (z := c) (opp := a)
        (G_s := 0) (G_o := 0) (tgt := tgt)
        (by rcases hde with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)
        (by omega)
        (by rcases hde with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)
        (by rcases hde with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)
        (fun h0 => by simpa using h0B h0)
        (fun h1 h2 => ⟨by simpa using h1B h1 h2, by have := h1B h1 h2; linarith⟩)
        (fun h2 => ⟨by simpa using h2B h2, by have := h2B h2; linarith⟩)
      rcases hres with ⟨t, h1, h2, h3, h4⟩
      simp only [add_zero] at h2 h3 h4
      have h4' := add_le_sub_pos_c ht_pos h4
      refine ⟨t, h1, h2, h3, ?_⟩
      generalize (2 * w + 1 - t + (q - t)) / e = q0 at h4' ⊢; omega
  exact hcore (u + 1) (v + 1) x y bR bB
    (by rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)
    hxm hym hE_eq hbRB

/-! ### 2. `s₁ = 5 (2, 4)` vs `s₂ ≥ 6` (`d₂ + e₂ ≥ 9`) with `M = 4` Slack `= 3` -/

set_option maxHeartbeats 1000000 in
/-- Plain `h = 5 (2, 4)` + `S_ex + bonus` pays `E₂ + 3`, OR plain `s₂ ≥ 6` (`d₂ + e₂ ≥ 9`) + `bonus`
pays `E₁`, whenever `2 * b ≤ w ∨ w ≤ 36 * (S_ex + bonus)` and `bonus ≥ 1` (`≥ 2` if `1 ≤ b`). -/
lemma noTrig_h5_ge6_with_slack3 {w b x₁ y₁ d₂ e₂ x₂ y₂ bR₁ bB₁ bR₂ bB₂ bonus S_ex : ℕ}
    (hw : 3 ≤ w) (hb : 3 * b < 2 * w)
    (hbon1 : 1 ≤ bonus) (hbon2 : 1 ≤ b → 2 ≤ bonus)
    (hx₁ : x₁ ≤ (2 * w + 1 + b) / 3) (hy₁ : y₁ ≤ (2 * w + 1 + b) / 5)
    (hs₁ : w + 2 ≤ x₁ + y₁)
    (hd₂ : 3 ≤ d₂) (he₂ : 3 ≤ e₂) (hde₂ : 9 ≤ d₂ + e₂)
    (hx₂ : x₂ ≤ (2 * w + 1 + b) / d₂) (hy₂ : y₂ ≤ (2 * w + 1 + b) / e₂)
    (hs₂ : w + 2 ≤ x₂ + y₂) (hE21 : x₂ + y₂ ≤ x₁ + y₁)
    (hb1 : bR₁ + bB₁ ≤ b) (hb2 : bR₂ + bB₂ ≤ b)
    (hS : 2 * b ≤ w ∨ w ≤ 36 * S_ex) :
    (x₂ + y₂ - 1 - w + 3 ≤ S_ex + bonus) ∨
    (x₁ + y₁ - 1 - w ≤ bonus) ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < y₁ ∧ (2 * w + 1 - t + (bR₁ - t)) / 3 < x₁ ∧
      x₂ + y₂ - 1 - w + 3 ≤ (w - (2 * w + 1 - t + (bR₁ - t)) / 3 - t) + S_ex + bonus) ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < x₁ ∧ (2 * w + 1 - t + (bB₁ - t)) / 5 < y₁ ∧
      x₂ + y₂ - 1 - w + 3 ≤ (w - (2 * w + 1 - t + (bB₁ - t)) / 5 - t) + S_ex + bonus) ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < y₂ ∧ (2 * w + 1 - t + (bR₂ - t)) / d₂ < x₂ ∧
      x₁ + y₁ - 1 - w ≤ (w - (2 * w + 1 - t + (bR₂ - t)) / d₂ - t) + bonus) ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < x₂ ∧ (2 * w + 1 - t + (bB₂ - t)) / e₂ < y₂ ∧
      x₁ + y₁ - 1 - w ≤ (w - (2 * w + 1 - t + (bB₂ - t)) / e₂ - t) + bonus) := by
  have hx13 : 3 * x₁ ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_left 3 hx₁) (Nat.mul_div_le _ 3)
  have hy15 : 5 * y₁ ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_left 5 hy₁) (Nat.mul_div_le _ 5)
  have hx2m : d₂ * x₂ ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_left d₂ hx₂) (Nat.mul_div_le _ d₂)
  have hy2m : e₂ * y₂ ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_left e₂ hy₂) (Nat.mul_div_le _ e₂)
  have hx23 : 3 * x₂ ≤ d₂ * x₂ := Nat.mul_le_mul_right x₂ hd₂
  have hy23 : 3 * y₂ ≤ e₂ * y₂ := Nat.mul_le_mul_right y₂ he₂
  have hE1_eq : (x₁ + y₁ - 1 - w) + w + 1 = x₁ + y₁ := by omega
  have hE2_eq : (x₂ + y₂ - 1 - w) + w + 1 = x₂ + y₂ := by omega
  generalize x₁ + y₁ - 1 - w = E₁ at hE1_eq ⊢
  generalize x₂ + y₂ - 1 - w = E₂ at hE2_eq ⊢
  clear hx₁ hy₁ hx₂ hy₂ hs₁ hs₂
  by_cases htriv1 : E₂ + 3 ≤ S_ex + bonus
  · exact Or.inl htriv1
  right
  by_cases htriv2 : E₁ ≤ bonus
  · exact Or.inl htriv2
  right
  set tgt1 := E₂ + 3 - (S_ex + bonus)
  have ht1_pos : 1 ≤ tgt1 := by dsimp only [tgt1]; omega
  have ht1_eq : tgt1 + S_ex + bonus = E₂ + 3 := by dsimp only [tgt1]; omega
  set tgt2 := E₁ - bonus
  have ht2_pos : 1 ≤ tgt2 := by dsimp only [tgt2]; omega
  have ht2_eq : tgt2 + bonus = E₁ := by dsimp only [tgt2]; omega
  clear_value tgt1 tgt2
  have hbon_b : b = 0 ∧ 1 ≤ bonus ∨ 1 ≤ b ∧ 2 ≤ bonus := by
    by_cases hb0 : b = 0
    · exact Or.inl ⟨hb0, hbon1⟩
    · exact Or.inr ⟨by omega, hbon2 (by omega)⟩
  by_cases hR1 :
      (2 * w + 1 + bR₁ < 3 * x₁ → tgt1 + (2 * w + 1 + bR₁) / 3 ≤ w) ∧
      (2 * w + 1 < bR₁ + 3 * x₁ → 3 * x₁ ≤ 2 * w + 1 + bR₁ → 2 * tgt1 + bR₁ + 1 + 2 * x₁ ≤ 3 * x₁) ∧
      (bR₁ + 3 * x₁ ≤ 2 * w + 1 → tgt1 + w + 1 + x₁ ≤ 3 * x₁)
  · left
    have hres := smart_div_target (w := w) (B := bR₁) (d := 3) (z := x₁) (opp := y₁)
      (G_s := 0) (G_o := 0) (tgt := tgt1) le_rfl (by omega) (by omega) (by omega)
      (fun h0 => by simpa using hR1.1 h0)
      (fun h1 h2 => ⟨by simpa using hR1.2.1 h1 h2, by have := hR1.2.1 h1 h2; linarith⟩)
      (fun h2 => ⟨by simpa using hR1.2.2 h2, by have := hR1.2.2 h2; linarith⟩)
    rcases hres with ⟨t, h1, h2, h3, h4⟩
    simp only [add_zero] at h2 h3 h4
    have h4' := add_le_sub_pos_c ht1_pos h4
    refine ⟨t, h1, h2, h3, ?_⟩
    generalize (2 * w + 1 - t + (bR₁ - t)) / 3 = q at h4' ⊢; omega
  · right
    by_cases hB1 :
        (2 * w + 1 + bB₁ < 5 * y₁ → tgt1 + (2 * w + 1 + bB₁) / 5 ≤ w) ∧
        (2 * w + 1 < bB₁ + 5 * y₁ → 5 * y₁ ≤ 2 * w + 1 + bB₁ → 2 * tgt1 + bB₁ + 1 + 2 * y₁ ≤ 5 * y₁) ∧
        (bB₁ + 5 * y₁ ≤ 2 * w + 1 → tgt1 + w + 1 + y₁ ≤ 5 * y₁)
    · left
      have hres := smart_div_target (w := w) (B := bB₁) (d := 5) (z := y₁) (opp := x₁)
        (G_s := 0) (G_o := 0) (tgt := tgt1) (by omega) (by omega) (by omega) (by omega)
        (fun h0 => by simpa using hB1.1 h0)
        (fun h1 h2 => ⟨by simpa using hB1.2.1 h1 h2, by have := hB1.2.1 h1 h2; linarith⟩)
        (fun h2 => ⟨by simpa using hB1.2.2 h2, by have := hB1.2.2 h2; linarith⟩)
      rcases hres with ⟨t, h1, h2, h3, h4⟩
      simp only [add_zero] at h2 h3 h4
      have h4' := add_le_sub_pos_c ht1_pos h4
      refine ⟨t, h1, h2, h3, ?_⟩
      generalize (2 * w + 1 - t + (bB₁ - t)) / 5 = q at h4' ⊢; omega
    · right
      have hfR1 : (2 * w + 1 + bR₁ < 3 * x₁ ∧ w < tgt1 + (2 * w + 1 + bR₁) / 3) ∨
          (2 * w + 1 < bR₁ + 3 * x₁ ∧ 3 * x₁ ≤ 2 * w + 1 + bR₁ ∧ 3 * x₁ < 2 * tgt1 + bR₁ + 1 + 2 * x₁) ∨
          (bR₁ + 3 * x₁ ≤ 2 * w + 1 ∧ 3 * x₁ < tgt1 + w + 1 + x₁) := by
        by_contra hn; push Not at hn
        exact hR1 ⟨fun h0 => hn.1 h0, fun h1 h2 => hn.2.1 h1 h2, fun h2 => hn.2.2 h2⟩
      have hfB1 : (2 * w + 1 + bB₁ < 5 * y₁ ∧ w < tgt1 + (2 * w + 1 + bB₁) / 5) ∨
          (2 * w + 1 < bB₁ + 5 * y₁ ∧ 5 * y₁ ≤ 2 * w + 1 + bB₁ ∧ 5 * y₁ < 2 * tgt1 + bB₁ + 1 + 2 * y₁) ∨
          (bB₁ + 5 * y₁ ≤ 2 * w + 1 ∧ 5 * y₁ < tgt1 + w + 1 + y₁) := by
        by_contra hn; push Not at hn
        exact hB1 ⟨fun h0 => hn.1 h0, fun h1 h2 => hn.2.1 h1 h2, fun h2 => hn.2.2 h2⟩
      clear hR1 hB1
      have hq3 := Nat.mul_div_le (2 * w + 1 + bR₁) 3
      have hq5 := Nat.mul_div_le (2 * w + 1 + bB₁) 5
      generalize (2 * w + 1 + bR₁) / 3 = q3 at hq3 hfR1
      generalize (2 * w + 1 + bB₁) / 5 = q5 at hq5 hfB1
      -- Compress `hfR1` + `hfB1` into clean linear bounds on `(E₁, tgt1, w, b)`!
      -- Compress `hfR1` + `hfB1` into clean linear bounds on `(E₁, tgt1, w, b)`!
      have hE2_le : E₂ ≤ E₁ := by omega
      have h15E1 : 15 * E₁ + 7 ≤ w + 8 * b := by linarith
      have hE_rel : 12 * E₁ + 9 * w + 12 ≤ 27 * tgt1 + 12 * b := by
        rcases hfR1 with ⟨_, h1⟩ | ⟨_, _, h1⟩ | ⟨_, h1⟩ <;>
          rcases hfB1 with ⟨_, h2⟩ | ⟨_, _, h2⟩ | ⟨_, h2⟩ <;> linarith
      have hE1_b : 4 * E₁ ≤ 3 * tgt1 + b + 4 := by
        rcases hfR1 with ⟨_, h1⟩ | ⟨_, _, h1⟩ | ⟨_, h1⟩ <;>
          rcases hfB1 with ⟨_, h2⟩ | ⟨_, _, h2⟩ | ⟨_, h2⟩ <;> linarith
      clear hfR1 hfB1 hq3 hq5 hx13 hy15 bR₁ bB₁ hb1
      have hqR2 := Nat.mul_div_le (2 * w + 1 + bR₂) d₂
      have hqB2 := Nat.mul_div_le (2 * w + 1 + bB₂) e₂
      have hqR2_3 : 3 * ((2 * w + 1 + bR₂) / d₂) ≤ d₂ * ((2 * w + 1 + bR₂) / d₂) := Nat.mul_le_mul_right _ hd₂
      have hqB2_3 : 3 * ((2 * w + 1 + bB₂) / e₂) ≤ e₂ * ((2 * w + 1 + bB₂) / e₂) := Nat.mul_le_mul_right _ he₂
      have h_case : (3 * x₂ ≤ d₂ * x₂ ∧ 6 * y₂ ≤ e₂ * y₂ ∧ 6 * ((2 * w + 1 + bB₂) / e₂) ≤ e₂ * ((2 * w + 1 + bB₂) / e₂)) ∨
          (6 * x₂ ≤ d₂ * x₂ ∧ 6 * ((2 * w + 1 + bR₂) / d₂) ≤ d₂ * ((2 * w + 1 + bR₂) / d₂) ∧ 3 * y₂ ≤ e₂ * y₂) ∨
          (4 * x₂ ≤ d₂ * x₂ ∧ 4 * ((2 * w + 1 + bR₂) / d₂) ≤ d₂ * ((2 * w + 1 + bR₂) / d₂) ∧
            5 * y₂ ≤ e₂ * y₂ ∧ 5 * ((2 * w + 1 + bB₂) / e₂) ≤ e₂ * ((2 * w + 1 + bB₂) / e₂)) ∨
          (5 * x₂ ≤ d₂ * x₂ ∧ 5 * ((2 * w + 1 + bR₂) / d₂) ≤ d₂ * ((2 * w + 1 + bR₂) / d₂) ∧
            4 * y₂ ≤ e₂ * y₂ ∧ 4 * ((2 * w + 1 + bB₂) / e₂) ≤ e₂ * ((2 * w + 1 + bB₂) / e₂)) := by
        by_cases hd4 : 4 ≤ d₂
        · by_cases he4 : 4 ≤ e₂
          · by_cases hd5 : 5 ≤ d₂
            · exact Or.inr (Or.inr (Or.inr ⟨Nat.mul_le_mul_right _ hd5, Nat.mul_le_mul_right _ hd5,
                Nat.mul_le_mul_right _ he4, Nat.mul_le_mul_right _ he4⟩))
            · exact Or.inr (Or.inr (Or.inl ⟨Nat.mul_le_mul_right _ hd4, Nat.mul_le_mul_right _ hd4,
                Nat.mul_le_mul_right _ (by omega : 5 ≤ e₂), Nat.mul_le_mul_right _ (by omega : 5 ≤ e₂)⟩))
          · exact Or.inr (Or.inl ⟨Nat.mul_le_mul_right _ (by omega : 6 ≤ d₂),
              Nat.mul_le_mul_right _ (by omega : 6 ≤ d₂), hy23⟩)
        · exact Or.inl ⟨hx23, Nat.mul_le_mul_right _ (by omega : 6 ≤ e₂),
            Nat.mul_le_mul_right _ (by omega : 6 ≤ e₂)⟩
      by_cases hR2 :
          (2 * w + 1 + bR₂ < d₂ * x₂ → tgt2 + (2 * w + 1 + bR₂) / d₂ ≤ w) ∧
          (2 * w + 1 < bR₂ + d₂ * x₂ → d₂ * x₂ ≤ 2 * w + 1 + bR₂ → 2 * tgt2 + bR₂ + 1 + 2 * x₂ ≤ d₂ * x₂) ∧
          (bR₂ + d₂ * x₂ ≤ 2 * w + 1 → tgt2 + w + 1 + x₂ ≤ d₂ * x₂)
      · left
        have hres := smart_div_target (w := w) (B := bR₂) (d := d₂) (z := x₂) (opp := y₂)
          (G_s := 0) (G_o := 0) (tgt := tgt2) hd₂ (by omega) (by omega) (by omega)
          (fun h0 => by simpa using hR2.1 h0)
          (fun h1 h2 => ⟨by simpa using hR2.2.1 h1 h2, by have := hR2.2.1 h1 h2; linarith⟩)
          (fun h2 => ⟨by simpa using hR2.2.2 h2, by have := hR2.2.2 h2; linarith⟩)
        rcases hres with ⟨t, h1, h2, h3, h4⟩
        simp only [add_zero] at h2 h3 h4
        have h4' := add_le_sub_pos_c ht2_pos h4
        refine ⟨t, h1, h2, h3, ?_⟩
        generalize (2 * w + 1 - t + (bR₂ - t)) / d₂ = q at h4' ⊢; omega
      · right
        have hfR2 : (2 * w + 1 + bR₂ < d₂ * x₂ ∧ w < tgt2 + (2 * w + 1 + bR₂) / d₂) ∨
            (2 * w + 1 < bR₂ + d₂ * x₂ ∧ d₂ * x₂ ≤ 2 * w + 1 + bR₂ ∧ d₂ * x₂ < 2 * tgt2 + bR₂ + 1 + 2 * x₂) ∨
            (bR₂ + d₂ * x₂ ≤ 2 * w + 1 ∧ d₂ * x₂ < tgt2 + w + 1 + x₂) := by
          by_contra hn; push Not at hn
          exact hR2 ⟨fun h0 => hn.1 h0, fun h1 h2 => hn.2.1 h1 h2, fun h2 => hn.2.2 h2⟩
        clear hR2
        have h0B : 2 * w + 1 + bB₂ < e₂ * y₂ → tgt2 + (2 * w + 1 + bB₂) / e₂ ≤ w := by
          intro _
          rcases hbon_b with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hS with h2b | hw36
          · rcases h_case with ⟨_, h6y, h6qB⟩ | ⟨h6x, h6qR, _⟩ | ⟨h4x, h4qR, h5y, h5qB⟩ | ⟨h5x, h5qR, h4y, h4qB⟩ <;>
              rcases hfR2 with ⟨_, hf2⟩ | ⟨_, _, hf2⟩ | ⟨_, hf2⟩ <;> linarith
          · rcases h_case with ⟨_, h6y, h6qB⟩ | ⟨h6x, h6qR, _⟩ | ⟨h4x, h4qR, h5y, h5qB⟩ | ⟨h5x, h5qR, h4y, h4qB⟩ <;>
              rcases hfR2 with ⟨_, hf2⟩ | ⟨_, _, hf2⟩ | ⟨_, hf2⟩ <;> linarith
          · rcases h_case with ⟨_, h6y, h6qB⟩ | ⟨h6x, h6qR, _⟩ | ⟨h4x, h4qR, h5y, h5qB⟩ | ⟨h5x, h5qR, h4y, h4qB⟩ <;>
              rcases hfR2 with ⟨_, hf2⟩ | ⟨_, _, hf2⟩ | ⟨_, hf2⟩ <;> linarith
          · rcases h_case with ⟨_, h6y, h6qB⟩ | ⟨h6x, h6qR, _⟩ | ⟨h4x, h4qR, h5y, h5qB⟩ | ⟨h5x, h5qR, h4y, h4qB⟩ <;>
              rcases hfR2 with ⟨_, hf2⟩ | ⟨_, _, hf2⟩ | ⟨_, hf2⟩ <;> linarith
        have h1B : 2 * w + 1 < bB₂ + e₂ * y₂ → e₂ * y₂ ≤ 2 * w + 1 + bB₂ →
            2 * tgt2 + bB₂ + 1 + 2 * y₂ ≤ e₂ * y₂ := by
          intro _ _
          rcases hbon_b with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hS with h2b | hw36
          · rcases h_case with ⟨_, h6y, h6qB⟩ | ⟨h6x, h6qR, _⟩ | ⟨h4x, h4qR, h5y, h5qB⟩ | ⟨h5x, h5qR, h4y, h4qB⟩ <;>
              rcases hfR2 with ⟨_, hf2⟩ | ⟨_, _, hf2⟩ | ⟨_, hf2⟩ <;> linarith
          · rcases h_case with ⟨_, h6y, h6qB⟩ | ⟨h6x, h6qR, _⟩ | ⟨h4x, h4qR, h5y, h5qB⟩ | ⟨h5x, h5qR, h4y, h4qB⟩ <;>
              rcases hfR2 with ⟨_, hf2⟩ | ⟨_, _, hf2⟩ | ⟨_, hf2⟩ <;> linarith
          · rcases h_case with ⟨_, h6y, h6qB⟩ | ⟨h6x, h6qR, _⟩ | ⟨h4x, h4qR, h5y, h5qB⟩ | ⟨h5x, h5qR, h4y, h4qB⟩ <;>
              rcases hfR2 with ⟨_, hf2⟩ | ⟨_, _, hf2⟩ | ⟨_, hf2⟩ <;> linarith
          · rcases h_case with ⟨_, h6y, h6qB⟩ | ⟨h6x, h6qR, _⟩ | ⟨h4x, h4qR, h5y, h5qB⟩ | ⟨h5x, h5qR, h4y, h4qB⟩ <;>
              rcases hfR2 with ⟨_, hf2⟩ | ⟨_, _, hf2⟩ | ⟨_, hf2⟩ <;> linarith
        have h2B : bB₂ + e₂ * y₂ ≤ 2 * w + 1 → tgt2 + w + 1 + y₂ ≤ e₂ * y₂ := by
          intro _
          rcases hbon_b with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hS with h2b | hw36
          · rcases h_case with ⟨_, h6y, h6qB⟩ | ⟨h6x, h6qR, _⟩ | ⟨h4x, h4qR, h5y, h5qB⟩ | ⟨h5x, h5qR, h4y, h4qB⟩ <;>
              rcases hfR2 with ⟨_, hf2⟩ | ⟨_, _, hf2⟩ | ⟨_, hf2⟩ <;> linarith
          · rcases h_case with ⟨_, h6y, h6qB⟩ | ⟨h6x, h6qR, _⟩ | ⟨h4x, h4qR, h5y, h5qB⟩ | ⟨h5x, h5qR, h4y, h4qB⟩ <;>
              rcases hfR2 with ⟨_, hf2⟩ | ⟨_, _, hf2⟩ | ⟨_, hf2⟩ <;> linarith
          · rcases h_case with ⟨_, h6y, h6qB⟩ | ⟨h6x, h6qR, _⟩ | ⟨h4x, h4qR, h5y, h5qB⟩ | ⟨h5x, h5qR, h4y, h4qB⟩ <;>
              rcases hfR2 with ⟨_, hf2⟩ | ⟨_, _, hf2⟩ | ⟨_, hf2⟩ <;> linarith
          · rcases h_case with ⟨_, h6y, h6qB⟩ | ⟨h6x, h6qR, _⟩ | ⟨h4x, h4qR, h5y, h5qB⟩ | ⟨h5x, h5qR, h4y, h4qB⟩ <;>
              rcases hfR2 with ⟨_, hf2⟩ | ⟨_, _, hf2⟩ | ⟨_, hf2⟩ <;> linarith
        have hres := smart_div_target (w := w) (B := bB₂) (d := e₂) (z := y₂) (opp := x₂)
          (G_s := 0) (G_o := 0) (tgt := tgt2) he₂ (by omega) (by omega) (by omega)
          (fun h0 => by simpa using h0B h0)
          (fun h1 h2 => ⟨by simpa using h1B h1 h2, by have := h1B h1 h2; linarith⟩)
          (fun h2 => ⟨by simpa using h2B h2, by have := h2B h2; linarith⟩)
        rcases hres with ⟨t, h1, h2, h3, h4⟩
        simp only [add_zero] at h2 h3 h4
        have h4' := add_le_sub_pos_c ht2_pos h4
        refine ⟨t, h1, h2, h3, ?_⟩
        generalize (2 * w + 1 - t + (bB₂ - t)) / e₂ = q at h4' ⊢; omega

/-! ### 3. `b = 0`, `q_4`-Triggered, and Untrapped-`s₂` Arithmetic -/

lemma noTrig_b0_E4_le_w_sub_q2 {w : ℕ} (hw : 3 ≤ w) :
    (2 * w + 1) / 3 + (2 * w + 1) / 4 - 1 - w ≤ w - (2 * w + 1) / 3 := by omega

lemma noTrig_E4_le_w_add_G_sub_q4 {w b G : ℕ} (hw : 3 ≤ w) (hb : 3 * b < 2 * w)
    (hG : b = 0 ∨ b ≤ 6 * G + 1) :
    (2 * w + 1 + b) / 3 + (2 * w + 1 + b) / 4 - 1 - w ≤
      (w + G - (2 * w + 1 + b) / 5) + 2 := by
  have h3 := Nat.mul_div_le (2 * w + 1 + b) 3
  have h4 := Nat.mul_div_le (2 * w + 1 + b) 4
  have h5 := Nat.mul_div_le (2 * w + 1 + b) 5
  rcases hG with rfl | hG <;> omega

/-- For `s₁ = 4 (2, 3)` with `1 ≤ b` and `b ≤ 6 * G + 1`:
`E₄ ≤ surp_bRB(4) + (w + G - q_2) + 1`. -/
lemma noTrig_h4_untrapped_s2_arith {w b G x₂ y₃ bR bB : ℕ}
    (hw : 3 ≤ w) (hb : 3 * b < 2 * w) (hG : b ≤ 6 * G + 1)
    (hx₂ : x₂ ≤ (2 * w + 1 + b) / 3) (hy₃ : y₃ ≤ (2 * w + 1 + b) / 4)
    (hsum : w + 2 ≤ x₂ + y₃) (hbRB : bR + bB ≤ b) :
    let E₄ := x₂ + y₃ - 1 - w
    let s₂ := w + G - (2 * w + 1 + b) / 3
    (E₄ ≤ s₂ + 1) ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < y₃ ∧ (2 * w + 1 - t + (bR - t)) / 3 < x₂ ∧
      E₄ ≤ (w - (2 * w + 1 - t + (bR - t)) / 3 - t) + s₂ + 1) ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < x₂ ∧ (2 * w + 1 - t + (bB - t)) / 4 < y₃ ∧
      E₄ ≤ (w - (2 * w + 1 - t + (bB - t)) / 4 - t) + s₂ + 1) := by
  intro E₄ s₂
  have hx23 : 3 * x₂ ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_left 3 hx₂) (Nat.mul_div_le _ 3)
  have hy34 : 4 * y₃ ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_left 4 hy₃) (Nat.mul_div_le _ 4)
  have hq2 := Nat.mul_div_le (2 * w + 1 + b) 3
  have hE_eq : E₄ + w + 1 = x₂ + y₃ := by dsimp only [E₄]; omega
  have hs2_ge : 3 * s₂ + 2 * w + 1 + b ≥ 3 * (w + G) := by dsimp only [s₂]; omega
  clear hx₂ hy₃
  by_cases htriv : E₄ ≤ s₂ + 1
  · exact Or.inl htriv
  right
  set tgt := E₄ - (s₂ + 1)
  have ht_pos : 1 ≤ tgt := by dsimp only [tgt]; omega
  have ht_eq : tgt + s₂ + 1 = E₄ := by dsimp only [tgt]; omega
  clear_value tgt
  by_cases hR :
      (2 * w + 1 + bR < 3 * x₂ → tgt + (2 * w + 1 + bR) / 3 ≤ w) ∧
      (2 * w + 1 < bR + 3 * x₂ → 3 * x₂ ≤ 2 * w + 1 + bR → 2 * tgt + bR + 1 + 2 * x₂ ≤ 3 * x₂) ∧
      (bR + 3 * x₂ ≤ 2 * w + 1 → tgt + w + 1 + x₂ ≤ 3 * x₂)
  · left
    have hres := smart_div_target (w := w) (B := bR) (d := 3) (z := x₂) (opp := y₃)
      (G_s := 0) (G_o := 0) (tgt := tgt) le_rfl (by omega) (by omega) (by omega)
      (fun h0 => by simpa using hR.1 h0)
      (fun h1 h2 => ⟨by simpa using hR.2.1 h1 h2, by have := hR.2.1 h1 h2; linarith⟩)
      (fun h2 => ⟨by simpa using hR.2.2 h2, by have := hR.2.2 h2; linarith⟩)
    rcases hres with ⟨t, h1, h2, h3, h4⟩
    simp only [add_zero] at h2 h3 h4
    have h4' := add_le_sub_pos_c ht_pos h4
    refine ⟨t, h1, h2, h3, ?_⟩
    generalize (2 * w + 1 - t + (bR - t)) / 3 = q at h4' ⊢; omega
  · right
    have hfR : (2 * w + 1 + bR < 3 * x₂ ∧ w < tgt + (2 * w + 1 + bR) / 3) ∨
        (2 * w + 1 < bR + 3 * x₂ ∧ 3 * x₂ ≤ 2 * w + 1 + bR ∧ 3 * x₂ < 2 * tgt + bR + 1 + 2 * x₂) ∨
        (bR + 3 * x₂ ≤ 2 * w + 1 ∧ 3 * x₂ < tgt + w + 1 + x₂) := by
      by_contra hn; push Not at hn
      exact hR ⟨fun h0 => hn.1 h0, fun h1 h2 => hn.2.1 h1 h2, fun h2 => hn.2.2 h2⟩
    clear hR
    have hq3R := Nat.mul_div_le (2 * w + 1 + bR) 3
    have hq4B := Nat.mul_div_le (2 * w + 1 + bB) 4
    have h0B : 2 * w + 1 + bB < 4 * y₃ → tgt + (2 * w + 1 + bB) / 4 ≤ w := by
      intro _; rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
    have h1B : 2 * w + 1 < bB + 4 * y₃ → 4 * y₃ ≤ 2 * w + 1 + bB → 2 * tgt + bB + 1 + 2 * y₃ ≤ 4 * y₃ := by
      intro _ _; rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
    have h2B : bB + 4 * y₃ ≤ 2 * w + 1 → tgt + w + 1 + y₃ ≤ 4 * y₃ := by
      intro _; rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
    have hres := smart_div_target (w := w) (B := bB) (d := 4) (z := y₃) (opp := x₂)
      (G_s := 0) (G_o := 0) (tgt := tgt) (by omega) (by omega) (by omega) (by omega)
      (fun h0 => by simpa using h0B h0)
      (fun h1 h2 => ⟨by simpa using h1B h1 h2, by have := h1B h1 h2; linarith⟩)
      (fun h2 => ⟨by simpa using h2B h2, by have := h2B h2; linarith⟩)
    rcases hres with ⟨t, h1, h2, h3, h4⟩
    simp only [add_zero] at h2 h3 h4
    have h4' := add_le_sub_pos_c ht_pos h4
    refine ⟨t, h1, h2, h3, ?_⟩
    generalize (2 * w + 1 - t + (bB - t)) / 4 = q at h4' ⊢; omega

/-- For `s₁ = 5 (2, 4)` with `b ≤ 6 * G + 1`: either `E₅ ≤ (w + G - q_2) + 2` OR
`E₅ + 4 ≤ 3 * (w + G - q_2)` (combining with `smart_bRB_h5_surp_two_thirds` `3 * surp(5) ≥ 2 * E₅`!). -/
lemma noTrig_h5_untrapped_s2_arith {w b G x₂ y₄ : ℕ}
    (hw : 3 ≤ w) (hb : 3 * b < 2 * w) (hG : b ≤ 6 * G + 1)
    (hx₂ : x₂ ≤ (2 * w + 1 + b) / 3) (hy₄ : y₄ ≤ (2 * w + 1 + b) / 5)
    (hsum : w + 2 ≤ x₂ + y₄) :
    let E₅ := x₂ + y₄ - 1 - w
    let s₂ := w + G - (2 * w + 1 + b) / 3
    E₅ ≤ s₂ + 2 ∨ E₅ + 4 ≤ 3 * s₂ := by
  intro E₅ s₂
  have hx23 : 3 * x₂ ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_left 3 hx₂) (Nat.mul_div_le _ 3)
  have hy45 : 5 * y₄ ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_left 5 hy₄) (Nat.mul_div_le _ 5)
  have hq2 := Nat.mul_div_le (2 * w + 1 + b) 3
  have hE_eq : E₅ + w + 1 = x₂ + y₄ := by dsimp only [E₅]; omega
  dsimp only [s₂]; omega

end Erdos561
