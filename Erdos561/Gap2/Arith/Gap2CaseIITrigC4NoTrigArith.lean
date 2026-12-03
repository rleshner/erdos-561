module

public import Erdos561.Gap2.Arith.Gap2CaseIITrigC4Arith

public section

namespace Erdos561

/-- Any `noTrig`-bounded trapped layer `(u, v)` (`2 ≤ u, 2 ≤ v, u + v = h + 1`, `3 * b < 2 * w`)
satisfies `h ≤ 23`. In particular, whenever `58 ≤ D`, every `noTrig`-bounded layer has `h < D`. -/
lemma noTrig_h_le_23 {w b u v h x y : ℕ}
    (hb : 3 * b < 2 * w) (hu2 : 2 ≤ u) (hv2 : 2 ≤ v) (huv : u + v = h + 1)
    (hx : x ≤ (2 * w + 1 + b) / (u + 1)) (hy : y ≤ (2 * w + 1 + b) / (v + 1))
    (hsum : w + 2 ≤ x + y) :
    h ≤ 23 := by
  by_contra hgt; push Not at hgt
  have hxm : (u + 1) * x ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_left (u + 1) hx) (Nat.mul_div_le _ (u + 1))
  have hym : (v + 1) * y ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_left (v + 1) hy) (Nat.mul_div_le _ (v + 1))
  have hsym : ∀ a₁ a₂ p q, 2 ≤ a₁ → a₁ ≤ a₂ → a₁ + a₂ = h + 1 →
      (a₁ + 1) * p ≤ 2 * w + 1 + b → (a₂ + 1) * q ≤ 2 * w + 1 + b → w + 2 ≤ p + q → False := by
    intro a₁ a₂ p q ha1 hle ha12 hp hq hspq
    by_cases h2 : a₁ = 2
    · have hp3 : 3 * p ≤ 2 * w + 1 + b := by simpa [h2] using hp
      have hq24 : 24 * q ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_right q (by omega : 24 ≤ a₂ + 1)) hq
      omega
    · have hp4 : 4 * p ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_right p (by omega : 4 ≤ a₁ + 1)) hp
      have hq14 : 14 * q ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_right q (by omega : 14 ≤ a₂ + 1)) hq
      omega
  by_cases hle : u ≤ v
  · exact hsym u v x y hu2 hle huv hxm hym hsum
  · exact hsym v u y x hv2 (by omega) (by omega) hym hxm (by omega)

/-- For any `h = 5 (2, 4)` witness (`3 * x ≤ 2w + 1 + b`, `5 * y ≤ 2w + 1 + b`, `bR + bB ≤ b`),
`tauAB H 1 3` achieves surplus `≥ (2 * E₅) / 3`. -/
lemma smart_bRB_h5_surp_two_thirds {w b x y bR bB : ℕ}
    (hw : 3 ≤ w) (hb : 3 * b < 2 * w)
    (hx : x ≤ (2 * w + 1 + b) / 3) (hy : y ≤ (2 * w + 1 + b) / 5)
    (hs : w + 2 ≤ x + y) (hbRB : bR + bB ≤ b) :
    let E := x + y - 1 - w
    (E ≤ 1) ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < y ∧ (2 * w + 1 - t + (bR - t)) / 3 < x ∧
      (2 * E) / 3 ≤ w - (2 * w + 1 - t + (bR - t)) / 3 - t) ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < x ∧ (2 * w + 1 - t + (bB - t)) / 5 < y ∧
      (2 * E) / 3 ≤ w - (2 * w + 1 - t + (bB - t)) / 5 - t) := by
  intro E
  have hx3 : 3 * x ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_left 3 hx) (Nat.mul_div_le _ 3)
  have hy5 : 5 * y ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_left 5 hy) (Nat.mul_div_le _ 5)
  have hE_eq : E + w + 1 = x + y := by dsimp only [E]; omega
  clear hx hy
  by_cases hE1 : E ≤ 1
  · exact Or.inl hE1
  right
  set tgt := (2 * E) / 3
  have ht_pos : 1 ≤ tgt := by dsimp only [tgt]; omega
  have ht_hi : 3 * tgt ≤ 2 * E := Nat.mul_div_le (2 * E) 3
  clear_value tgt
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
    simpa using hres
  · right
    have hfR : (2 * w + 1 + bR < 3 * x ∧ w < tgt + (2 * w + 1 + bR) / 3) ∨
        (2 * w + 1 < bR + 3 * x ∧ 3 * x ≤ 2 * w + 1 + bR ∧ 3 * x < 2 * tgt + bR + 1 + 2 * x) ∨
        (bR + 3 * x ≤ 2 * w + 1 ∧ 3 * x < tgt + w + 1 + x) := by
      by_contra hn; push Not at hn; exact hR ⟨fun h0 => hn.1 h0, fun h1 h2 => hn.2.1 h1 h2, fun h2 => hn.2.2 h2⟩
    clear hR
    have h3R := Nat.mul_div_le (2 * w + 1 + bR) 3
    generalize (2 * w + 1 + bR) / 3 = q3R at h3R hfR
    have h0B : 2 * w + 1 + bB < 5 * y → tgt + (2 * w + 1 + bB) / 5 ≤ w := by
      intro _; have h5 := Nat.mul_div_le (2 * w + 1 + bB) 5
      rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
    have h1B : 2 * w + 1 < bB + 5 * y → 5 * y ≤ 2 * w + 1 + bB → 2 * tgt + bB + 1 + 2 * y ≤ 5 * y := by
      intro _ _; rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
    have h2B : bB + 5 * y ≤ 2 * w + 1 → tgt + w + 1 + y ≤ 5 * y := by
      intro _; rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
    have hres := smart_div_target (w := w) (B := bB) (d := 5) (z := y) (opp := x)
      (G_s := 0) (G_o := 0) (tgt := tgt) (by omega) (by omega) (by omega) (by omega)
      (fun h0 => by simpa using h0B h0)
      (fun h1 h2 => ⟨by simpa using h1B h1 h2, by have := h1B h1 h2; linarith⟩)
      (fun h2 => ⟨by simpa using h2B h2, by have := h2B h2; linarith⟩)
    simpa using hres

end Erdos561
