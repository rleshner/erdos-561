module

public import Erdos561.Gap2.Arith.Gap2CaseIITrigC4Arith

@[expose] public section

namespace Erdos561

/-! ### 1. Exact Phase-Guarded `smart_div_target` Dichotomy & Concrete `(x, y, G_R, G_B)` Elimination -/

/-- Exact phase-guarded dichotomy for `smart_div_target` when `w + 2 ≤ z + opp`. -/
lemma smart_div_target_or_fail {w B d z opp G_s G_o tgt : ℕ}
    (hd : 3 ≤ d) (hBw : B ≤ 2 * w + 1) (hz : 1 ≤ z) (hopp : 1 ≤ opp)
    (hsum : w + 2 ≤ z + opp) :
    (∃ t, t ≤ 2 * w + 1 ∧ t < opp + G_o ∧
      (2 * w + 1 - t + (B - t)) / d < z + G_s ∧
      tgt ≤ w + G_s + G_o - (2 * w + 1 - t + (B - t)) / d - t) ∨
    (2 * w + 1 + B < d * (z + G_s) ∧ d * (w + G_s + G_o + 1) ≤ d * tgt + (2 * w + 1 + B)) ∨
    (2 * w + 1 < B + d * (z + G_s) ∧ d * (z + G_s) ≤ 2 * w + 1 + B ∧
      d * (z + G_s) + 2 * G_o < 2 * tgt + B + 1 + 2 * z) ∨
    (B + d * (z + G_s) ≤ 2 * w + 1 ∧ d * (z + G_s) + G_o < tgt + w + 1 + z) := by
  by_cases h0 : 2 * w + 1 + B < d * (z + G_s)
  · by_cases h0ok : tgt + (2 * w + 1 + B) / d ≤ w + G_s + G_o
    · left
      exact smart_div_target hd hBw hz hopp (fun _ => h0ok) (fun _ h => absurd h (by omega))
        (fun h => absurd h (by omega))
    · right; left
      have hdm := Nat.mul_div_le (2 * w + 1 + B) d
      have hlt : w + G_s + G_o + 1 ≤ tgt + (2 * w + 1 + B) / d := by omega
      have hmul : d * (w + G_s + G_o + 1) ≤ d * tgt + d * ((2 * w + 1 + B) / d) := by
        rw [← Nat.mul_add]; exact Nat.mul_le_mul_left d hlt
      exact ⟨h0, le_trans hmul (Nat.add_le_add_left hdm (d * tgt))⟩
  · by_cases h1 : 2 * w + 1 < B + d * (z + G_s)
    · by_cases h1ok : 2 * tgt + B + 1 + 2 * z ≤ d * (z + G_s) + 2 * G_o
      · left
        exact smart_div_target hd hBw hz hopp (fun h => absurd h h0)
          (fun _ _ => ⟨h1ok, by linarith⟩) (fun h => absurd h (by omega))
      · right; right; left; exact ⟨h1, by omega, by omega⟩
    · by_cases h2ok : tgt + w + 1 + z ≤ d * (z + G_s) + G_o
      · left
        exact smart_div_target hd hBw hz hopp (fun h => absurd h h0)
          (fun h _ => absurd h h1) (fun _ => ⟨h2ok, by linarith⟩)
      · right; right; right; exact ⟨by omega, by omega⟩

/-- Concrete failure predicate for `(2, 2)` with `B = bh` (`2 * bh ≤ b`). Only 4 disjuncts! -/
def PairFail22 (w _b bh E G tgt : ℕ) : Prop :=
  (w + 3 * G + 2 ≤ 3 * tgt + bh) ∨
  (9 * (w + 1 + E + G) ≤ 6 * (2 * w + 1 + bh) ∧ (w + 1 + E) + 5 * G ≤ 4 * tgt + 2 * bh) ∨
  (9 * (w + 1 + E + G) + 6 * bh ≤ 6 * (2 * w + 1) ∧ 4 * (w + 1 + E) + 8 * G ≤ 4 * (tgt + w)) ∨
  (9 * (w + 1 + E + G) ≤ 6 * (2 * w + 1) ∧ 2 * (w + 1 + E) + 7 * G ≤ 5 * tgt + 2 * bh + w)

lemma smart_pair22_or_fail {w b bh x y G_R G_B tgt : ℕ}
    (hBw : bh ≤ 2 * w + 1) (hx1 : 1 ≤ x) (hy1 : 1 ≤ y) (hsum : w + 2 ≤ x + y) :
    (∃ t, t ≤ 2 * w + 1 ∧ t < y + G_B ∧ (2 * w + 1 - t + (bh - t)) / 3 < x + G_R ∧
      tgt ≤ w + G_R + G_B - (2 * w + 1 - t + (bh - t)) / 3 - t) ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < x + G_R ∧ (2 * w + 1 - t + (bh - t)) / 3 < y + G_B ∧
      tgt ≤ w + G_R + G_B - (2 * w + 1 - t + (bh - t)) / 3 - t) ∨
    PairFail22 w b bh (x + y - 1 - w) (G_R + G_B) tgt := by
  have hE : w + 1 + (x + y - 1 - w) = x + y := by omega
  rcases smart_div_target_or_fail (w := w) (B := bh) (d := 3) (z := x) (opp := y)
    (G_s := G_R) (G_o := G_B) (tgt := tgt) le_rfl hBw hx1 hy1 hsum with hR | hR0 | hR1 | hR2
  · exact Or.inl hR
  all_goals
    rcases smart_div_target_or_fail (w := w) (B := bh) (d := 3) (z := y) (opp := x)
      (G_s := G_B) (G_o := G_R) (tgt := tgt) le_rfl hBw hy1 hx1 (by omega) with hB | hB0 | hB1 | hB2
    · exact Or.inr (Or.inl (by rcases hB with ⟨t, h1, h2, h3, h4⟩; exact ⟨t, h1, h2, h3, by rw [add_right_comm w G_R G_B]; exact h4⟩))
  all_goals right; right; unfold PairFail22
  · left; omega
  · left; omega
  · left; omega
  · left; omega
  · right; left; exact ⟨by omega, by omega⟩
  · right; right; right; exact ⟨by omega, by omega⟩
  · left; omega
  · right; right; right; exact ⟨by omega, by omega⟩
  · right; right; left; exact ⟨by omega, by omega⟩

/-- Concrete failure predicate for `(3, 3)` with `B = b`. Only 4 disjuncts! -/
def PairFail33 (w b E G tgt : ℕ) : Prop :=
  (2 * w + 4 * G + 3 ≤ 4 * tgt + b) ∨
  (16 * (w + 1 + E + G) ≤ 8 * (2 * w + 1 + b) ∧ 4 * (w + 1 + E) + 12 * G ≤ 8 * tgt + 4 * b) ∨
  (16 * (w + 1 + E + G) + 8 * b ≤ 8 * (2 * w + 1) ∧ 9 * (w + 1 + E) + 15 * G ≤ 6 * (tgt + w)) ∨
  (16 * (w + 1 + E + G) ≤ 8 * (2 * w + 1) ∧ 6 * (w + 1 + E) + 14 * G ≤ 8 * tgt + 3 * b + 2 * w)

lemma smart_pair33_or_fail {w b x y G_R G_B tgt : ℕ}
    (hBw : b ≤ 2 * w + 1) (hx1 : 1 ≤ x) (hy1 : 1 ≤ y) (hsum : w + 2 ≤ x + y) :
    (∃ t, t ≤ 2 * w + 1 ∧ t < y + G_B ∧ (2 * w + 1 - t + (b - t)) / 4 < x + G_R ∧
      tgt ≤ w + G_R + G_B - (2 * w + 1 - t + (b - t)) / 4 - t) ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < x + G_R ∧ (2 * w + 1 - t + (b - t)) / 4 < y + G_B ∧
      tgt ≤ w + G_R + G_B - (2 * w + 1 - t + (b - t)) / 4 - t) ∨
    PairFail33 w b (x + y - 1 - w) (G_R + G_B) tgt := by
  have hE : w + 1 + (x + y - 1 - w) = x + y := by omega
  rcases smart_div_target_or_fail (w := w) (B := b) (d := 4) (z := x) (opp := y)
    (G_s := G_R) (G_o := G_B) (tgt := tgt) (by omega) hBw hx1 hy1 hsum with hR | hR0 | hR1 | hR2
  · exact Or.inl hR
  all_goals
    rcases smart_div_target_or_fail (w := w) (B := b) (d := 4) (z := y) (opp := x)
      (G_s := G_B) (G_o := G_R) (tgt := tgt) (by omega) hBw hy1 hx1 (by omega) with hB | hB0 | hB1 | hB2
    · exact Or.inr (Or.inl (by rcases hB with ⟨t, h1, h2, h3, h4⟩; exact ⟨t, h1, h2, h3, by rw [add_right_comm w G_R G_B]; exact h4⟩))
  all_goals right; right; unfold PairFail33
  · left; omega
  · left; omega
  · left; omega
  · left; omega
  · right; left; exact ⟨by omega, by omega⟩
  · right; right; right; exact ⟨by omega, by omega⟩
  · left; omega
  · right; right; right; exact ⟨by omega, by omega⟩
  · right; right; left; exact ⟨by omega, by omega⟩

/-- Concrete failure predicate for `(2, 3)` with separate `bR, bB` (`bR + bB ≤ b` or `bR = bB = b`). -/
def PairFail23 (w b bR bB E G tgt : ℕ) : Prop :=
  (w + 3 * G + 2 ≤ 3 * tgt + bR ∧ 2 * w + 4 * G + 3 ≤ 4 * tgt + bB) ∨
  (w + 3 * G + 2 ≤ 3 * tgt + bR ∧ 6 * (w + 1 + E) + 6 * G ≤ 3 * (2 * tgt + bB) + 2 * (2 * w + 1 + b)) ∨
  (w + 3 * G + 2 ≤ 3 * tgt + bR ∧ 9 * (w + 1 + E) + 3 * G ≤ 3 * (tgt + w) + 3 * (2 * w + 1 + b)) ∨
  (2 * w + 4 * G + 3 ≤ 4 * tgt + bB ∧ 4 * (w + 1 + E) + 8 * G ≤ 4 * (2 * tgt + bR) + (2 * w + 1 + b)) ∨
  (2 * w + 4 * G + 3 ≤ 4 * tgt + bB ∧ 8 * (w + 1 + E) + 4 * G ≤ 4 * (tgt + w) + 2 * (2 * w + 1 + b)) ∨
  (12 * (w + 1 + E + G) ≤ 4 * (2 * w + 1 + bR) + 3 * (2 * w + 1 + bB) ∧
    2 * (w + 1 + E) + 8 * G ≤ 6 * tgt + 2 * bR + bB) ∨
  (12 * (w + 1 + E + G) + 4 * bR + 3 * bB ≤ 7 * (2 * w + 1) ∧
    6 * (w + 1 + E) + 11 * G ≤ 5 * (tgt + w)) ∨
  (12 * (w + 1 + E + G) + 3 * bB ≤ 7 * (2 * w + 1) + 4 * bR ∧
    3 * (w + 1 + E) + 10 * G ≤ 7 * tgt + 3 * bR + w) ∨
  (12 * (w + 1 + E + G) + 4 * bR ≤ 7 * (2 * w + 1) + 3 * bB ∧
    4 * (w + 1 + E) + 10 * G ≤ 6 * tgt + 2 * bB + 2 * w)

lemma smart_pair23_or_fail {w b bR bB x y G_R G_B tgt : ℕ}
    (hbRw : bR ≤ 2 * w + 1) (hbBw : bB ≤ 2 * w + 1) (hx1 : 1 ≤ x) (hy1 : 1 ≤ y)
    (hxQ : 3 * x ≤ 2 * w + 1 + b) (hyQ : 4 * y ≤ 2 * w + 1 + b) (hsum : w + 2 ≤ x + y) :
    (∃ t, t ≤ 2 * w + 1 ∧ t < y + G_B ∧ (2 * w + 1 - t + (bR - t)) / 3 < x + G_R ∧
      tgt ≤ w + G_R + G_B - (2 * w + 1 - t + (bR - t)) / 3 - t) ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < x + G_R ∧ (2 * w + 1 - t + (bB - t)) / 4 < y + G_B ∧
      tgt ≤ w + G_R + G_B - (2 * w + 1 - t + (bB - t)) / 4 - t) ∨
    PairFail23 w b bR bB (x + y - 1 - w) (G_R + G_B) tgt := by
  have hE : w + 1 + (x + y - 1 - w) = x + y := by omega
  rcases smart_div_target_or_fail (w := w) (B := bR) (d := 3) (z := x) (opp := y)
    (G_s := G_R) (G_o := G_B) (tgt := tgt) le_rfl hbRw hx1 hy1 hsum with hR | hR0 | hR1 | hR2
  · exact Or.inl hR
  all_goals
    rcases smart_div_target_or_fail (w := w) (B := bB) (d := 4) (z := y) (opp := x)
      (G_s := G_B) (G_o := G_R) (tgt := tgt) (by omega) hbBw hy1 hx1 (by omega) with hB | hB0 | hB1 | hB2
    · exact Or.inr (Or.inl (by rcases hB with ⟨t, h1, h2, h3, h4⟩; exact ⟨t, h1, h2, h3, by rw [add_right_comm w G_R G_B]; exact h4⟩))
  all_goals right; right; unfold PairFail23
  · left; exact ⟨by omega, by omega⟩
  · right; left; exact ⟨by omega, by omega⟩
  · right; right; left; exact ⟨by omega, by omega⟩
  · right; right; right; left; exact ⟨by omega, by omega⟩
  · right; right; right; right; right; left; exact ⟨by omega, by omega⟩
  · right; right; right; right; right; right; right; left; exact ⟨by omega, by omega⟩
  · right; right; right; right; left; exact ⟨by omega, by omega⟩
  · right; right; right; right; right; right; right; right; exact ⟨by omega, by omega⟩
  · right; right; right; right; right; right; left; exact ⟨by omega, by omega⟩

/-- Concrete failure predicate for `(2, 4)` with separate `bR, bB` (`bR + bB ≤ b`). -/
def PairFail24 (w b bR bB E G tgt : ℕ) : Prop :=
  (w + 3 * G + 2 ≤ 3 * tgt + bR ∧ 3 * w + 5 * G + 4 ≤ 5 * tgt + bB) ∨
  (w + 3 * G + 2 ≤ 3 * tgt + bR ∧ 9 * (w + 1 + E) + 6 * G ≤ 3 * (2 * tgt + bB) + 3 * (2 * w + 1 + b)) ∨
  (w + 3 * G + 2 ≤ 3 * tgt + bR ∧ 12 * (w + 1 + E) + 3 * G ≤ 3 * (tgt + w) + 4 * (2 * w + 1 + b)) ∨
  (3 * w + 5 * G + 4 ≤ 5 * tgt + bB ∧ 5 * (w + 1 + E) + 10 * G ≤ 5 * (2 * tgt + bR) + (2 * w + 1 + b)) ∨
  (3 * w + 5 * G + 4 ≤ 5 * tgt + bB ∧ 10 * (w + 1 + E) + 5 * G ≤ 5 * (tgt + w) + 2 * (2 * w + 1 + b)) ∨
  (15 * (w + 1 + E + G) ≤ 5 * (2 * w + 1 + bR) + 3 * (2 * w + 1 + bB) ∧
    3 * (w + 1 + E) + 11 * G ≤ 8 * tgt + 3 * bR + bB) ∨
  (15 * (w + 1 + E + G) + 5 * bR + 3 * bB ≤ 8 * (2 * w + 1) ∧
    8 * (w + 1 + E) + 14 * G ≤ 6 * (tgt + w)) ∨
  (15 * (w + 1 + E + G) + 3 * bB ≤ 8 * (2 * w + 1) + 5 * bR ∧
    4 * (w + 1 + E) + 13 * G ≤ 9 * tgt + 4 * bR + w) ∨
  (15 * (w + 1 + E + G) + 5 * bR ≤ 8 * (2 * w + 1) + 3 * bB ∧
    6 * (w + 1 + E) + 13 * G ≤ 7 * tgt + 2 * bB + 3 * w)

lemma smart_pair24_or_fail {w b bR bB x y G_R G_B tgt : ℕ}
    (hbRw : bR ≤ 2 * w + 1) (hbBw : bB ≤ 2 * w + 1) (hx1 : 1 ≤ x) (hy1 : 1 ≤ y)
    (hxQ : 3 * x ≤ 2 * w + 1 + b) (hyQ : 5 * y ≤ 2 * w + 1 + b) (hsum : w + 2 ≤ x + y) :
    (∃ t, t ≤ 2 * w + 1 ∧ t < y + G_B ∧ (2 * w + 1 - t + (bR - t)) / 3 < x + G_R ∧
      tgt ≤ w + G_R + G_B - (2 * w + 1 - t + (bR - t)) / 3 - t) ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < x + G_R ∧ (2 * w + 1 - t + (bB - t)) / 5 < y + G_B ∧
      tgt ≤ w + G_R + G_B - (2 * w + 1 - t + (bB - t)) / 5 - t) ∨
    PairFail24 w b bR bB (x + y - 1 - w) (G_R + G_B) tgt := by
  have hE : w + 1 + (x + y - 1 - w) = x + y := by omega
  rcases smart_div_target_or_fail (w := w) (B := bR) (d := 3) (z := x) (opp := y)
    (G_s := G_R) (G_o := G_B) (tgt := tgt) le_rfl hbRw hx1 hy1 hsum with hR | hR0 | hR1 | hR2
  · exact Or.inl hR
  all_goals
    rcases smart_div_target_or_fail (w := w) (B := bB) (d := 5) (z := y) (opp := x)
      (G_s := G_B) (G_o := G_R) (tgt := tgt) (by omega) hbBw hy1 hx1 (by omega) with hB | hB0 | hB1 | hB2
    · exact Or.inr (Or.inl (by rcases hB with ⟨t, h1, h2, h3, h4⟩; exact ⟨t, h1, h2, h3, by rw [add_right_comm w G_R G_B]; exact h4⟩))
  all_goals right; right; unfold PairFail24
  · left; exact ⟨by omega, by omega⟩
  · right; left; exact ⟨by omega, by omega⟩
  · right; right; left; exact ⟨by omega, by omega⟩
  · right; right; right; left; exact ⟨by omega, by omega⟩
  · right; right; right; right; right; left; exact ⟨by omega, by omega⟩
  · right; right; right; right; right; right; right; left; exact ⟨by omega, by omega⟩
  · right; right; right; right; left; exact ⟨by omega, by omega⟩
  · right; right; right; right; right; right; right; right; exact ⟨by omega, by omega⟩
  · right; right; right; right; right; right; left; exact ⟨by omega, by omega⟩

/-! ### 2. Four Master Contradiction Theorems -/

private lemma pair_G_bon_cases {w₁ b₁ w₂ b₂ G₁ G₂ bon : ℕ}
    (hbon1 : 1 ≤ bon) (hbon2 : 1 ≤ b₁ ∨ 1 ≤ b₂ → 2 ≤ bon)
    (hK : (w₁ = w₂ ∧ b₁ = b₂ ∧ (b₁ = 0 ∨ (b₁ ≤ 6 * G₁ + 1 ∧ b₁ ≤ 6 * G₂ + 1))) ∨
      (3 * G₁ + b₂ + 1 ≥ w₂ ∧ 3 * G₂ + b₁ + 1 ≥ w₁ ∧ b₁ ≤ 6 * G₁ + 1 ∧ b₂ ≤ 6 * G₂ + 1)) :
    (w₁ = w₂ ∧ b₁ = 0 ∧ b₂ = 0 ∧ 1 ≤ bon) ∨
    (w₁ = w₂ ∧ b₁ = b₂ ∧ 2 ≤ bon ∧ b₁ ≤ 6 * G₁ + 1 ∧ b₁ ≤ 6 * G₂ + 1) ∨
    (3 * G₁ + b₂ + 1 ≥ w₂ ∧ 3 * G₂ + b₁ + 1 ≥ w₁ ∧ b₁ ≤ 6 * G₁ + 1 ∧ b₂ ≤ 6 * G₂ + 1 ∧
      ((b₁ = 0 ∧ b₂ = 0 ∧ 1 ≤ bon) ∨ 2 ≤ bon)) := by
  rcases hK with ⟨rfl, rfl, h0 | hG⟩ | hdiff
  · left; exact ⟨rfl, h0, h0, hbon1⟩
  · by_cases hb0 : b₁ = 0
    · left; exact ⟨rfl, hb0, hb0, hbon1⟩
    · right; left; exact ⟨rfl, rfl, hbon2 (Or.inl (by omega)), hG.1, hG.2⟩
  · right; right
    by_cases hb0 : b₁ = 0 ∧ b₂ = 0
    · exact ⟨hdiff.1, hdiff.2.1, hdiff.2.2.1, hdiff.2.2.2, Or.inl ⟨hb0.1, hb0.2, hbon1⟩⟩
    · exact ⟨hdiff.1, hdiff.2.1, hdiff.2.2.1, hdiff.2.2.2, Or.inr (hbon2 (by omega))⟩

set_option maxHeartbeats 600000 in
private lemma noTrig_pair_4_5_u2_same {w b bR₁ bB₁ bR₂ bB₂ E₁ E₂ G₁ G₂ bon t1 t2 : ℕ}
    (hb : 3 * b < 2 * w) (hbRB₁ : bR₁ + bB₁ ≤ b) (hbRB₂ : bR₂ + bB₂ ≤ b)
    (hE₁_hi : 12 * (w + 1 + E₁) ≤ 7 * (2 * w + 1 + b))
    (hE₂_hi : 15 * (w + 1 + E₂) ≤ 8 * (2 * w + 1 + b))
    (h1s : t1 + bon = E₂ + 1) (h2s : t2 + bon = E₁)
    (hbon : (b = 0 ∧ 1 ≤ bon) ∨ (2 ≤ bon ∧ b ≤ 6 * G₁ + 1 ∧ b ≤ 6 * G₂ + 1))
    (hf1 : PairFail23 w b bR₁ bB₁ E₁ G₁ t1)
    (hf2 : PairFail24 w b bR₂ bB₂ E₂ G₂ t2) : False := by
  dsimp only [PairFail23, PairFail24] at hf1 hf2
  rcases hbon with ⟨rfl, hbon⟩ | ⟨hbon, hG1, hG2⟩
  · rcases hf1 with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases hf2 with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
    linarith
  · rcases hf1 with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases hf2 with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
    linarith

set_option maxHeartbeats 600000 in
private lemma noTrig_pair_4_5_u2_diff {w₁ b₁ bR₁ bB₁ w₂ b₂ bR₂ bB₂ E₁ E₂ G₁ G₂ bon t1 t2 : ℕ}
    (hb₁ : 3 * b₁ < 2 * w₁) (hb₁₂ : 3 * b₁ < 2 * w₂) (hb₂₁ : 3 * b₂ < 2 * w₁) (hb₂ : 3 * b₂ < 2 * w₂)
    (hbRB₁ : bR₁ + bB₁ ≤ b₁) (hbRB₂ : bR₂ + bB₂ ≤ b₂)
    (hE₁_hi : 12 * (w₁ + 1 + E₁) ≤ 7 * (2 * w₁ + 1 + b₁))
    (hE₂_hi : 15 * (w₂ + 1 + E₂) ≤ 8 * (2 * w₂ + 1 + b₂))
    (h1s : t1 + bon = E₂ + 1) (h2s : t2 + bon = E₁)
    (hG1w : 3 * G₁ + b₂ + 1 ≥ w₂) (hG2w : 3 * G₂ + b₁ + 1 ≥ w₁)
    (hG1 : b₁ ≤ 6 * G₁ + 1) (hG2 : b₂ ≤ 6 * G₂ + 1)
    (hbon : (b₁ = 0 ∧ b₂ = 0 ∧ 1 ≤ bon) ∨ 2 ≤ bon)
    (hf1 : PairFail23 w₁ b₁ bR₁ bB₁ E₁ G₁ t1)
    (hf2 : PairFail24 w₂ b₂ bR₂ bB₂ E₂ G₂ t2) : False := by
  dsimp only [PairFail23, PairFail24] at hf1 hf2
  rcases hbon with ⟨rfl, rfl, hbon⟩ | hbon
  · rcases hf1 with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases hf2 with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
    linarith
  · rcases hf1 with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases hf2 with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
    linarith

/-- **Universal `s₁ = 4 (2, 3)` vs `s₂ ≥ 5 (2, ≥ 4)` (or `(≥ 4, 2)`) via `bR + bB ≤ b` + `G`** (with slack 1 on `h = 4`)! -/
theorem noTrig_pair_4_5_u2_false {w₁ b₁ bR₁ bB₁ w₂ b₂ bR₂ bB₂ E₁ E₂ G₁ G₂ bon : ℕ}
    (_hw₁ : 3 ≤ w₁) (_hw₂ : 3 ≤ w₂)
    (hb₁ : 3 * b₁ < 2 * w₁) (hb₁₂ : 3 * b₁ < 2 * w₂) (hb₂₁ : 3 * b₂ < 2 * w₁) (hb₂ : 3 * b₂ < 2 * w₂)
    (hbRB₁ : bR₁ + bB₁ ≤ b₁) (hbRB₂ : bR₂ + bB₂ ≤ b₂)
    (_hE₁_pos : 1 ≤ E₁) (_hE₂_pos : 1 ≤ E₂) (_hE21 : E₂ ≤ E₁)
    (hE₁_hi : 12 * (w₁ + 1 + E₁) ≤ 7 * (2 * w₁ + 1 + b₁))
    (hE₂_hi : 15 * (w₂ + 1 + E₂) ≤ 8 * (2 * w₂ + 1 + b₂))
    (hbon1 : 1 ≤ bon) (hbon2 : 1 ≤ b₁ ∨ 1 ≤ b₂ → 2 ≤ bon)
    (hK : (w₁ = w₂ ∧ b₁ = b₂ ∧ (b₁ = 0 ∨ (b₁ ≤ 6 * G₁ + 1 ∧ b₁ ≤ 6 * G₂ + 1))) ∨
      (3 * G₁ + b₂ + 1 ≥ w₂ ∧ 3 * G₂ + b₁ + 1 ≥ w₁ ∧ b₁ ≤ 6 * G₁ + 1 ∧ b₂ ≤ 6 * G₂ + 1))
    (ht1 : bon ≤ E₂) (ht2 : bon + 1 ≤ E₁)
    (hf1 : PairFail23 w₁ b₁ bR₁ bB₁ E₁ G₁ (E₂ + 1 - bon))
    (hf2 : PairFail24 w₂ b₂ bR₂ bB₂ E₂ G₂ (E₁ - bon)) : False := by
  have h1s : (E₂ + 1 - bon) + bon = E₂ + 1 := by omega
  have h2s : (E₁ - bon) + bon = E₁ := by omega
  rcases pair_G_bon_cases hbon1 hbon2 hK with
    ⟨rfl, rfl, rfl, hbon⟩ | ⟨rfl, rfl, hbon, hG1, hG2⟩ | ⟨hG1w, hG2w, hG1, hG2, hbon⟩
  · exact noTrig_pair_4_5_u2_same hb₁ hbRB₁ hbRB₂ hE₁_hi hE₂_hi h1s h2s (Or.inl ⟨rfl, hbon⟩) hf1 hf2
  · exact noTrig_pair_4_5_u2_same hb₁ hbRB₁ hbRB₂ hE₁_hi hE₂_hi h1s h2s (Or.inr ⟨hbon, hG1, hG2⟩) hf1 hf2
  · exact noTrig_pair_4_5_u2_diff hb₁ hb₁₂ hb₂₁ hb₂ hbRB₁ hbRB₂ hE₁_hi hE₂_hi h1s h2s hG1w hG2w hG1 hG2 hbon hf1 hf2

set_option maxHeartbeats 600000 in
/-- **Universal `s₁ = 4 (2, 3)` vs `s₂ ≥ 5 (≥ 3, ≥ 3)`** (with slack 1 on `h = 4`, even with `bR₁ = bB₁ = b₁`!). -/
theorem noTrig_pair_4_5_ge3_false {w₁ b₁ w₂ b₂ E₁ E₂ G₁ G₂ bon : ℕ}
    (_hw₁ : 3 ≤ w₁) (hw₂ : 3 ≤ w₂)
    (hb₁ : 3 * b₁ < 2 * w₁) (hb₁₂ : 3 * b₁ < 2 * w₂) (hb₂₁ : 3 * b₂ < 2 * w₁) (hb₂ : 3 * b₂ < 2 * w₂)
    (_hE₁_pos : 1 ≤ E₁) (hE₂_pos : 1 ≤ E₂) (hE21 : E₂ ≤ E₁)
    (hE₁_hi : 12 * (w₁ + 1 + E₁) ≤ 7 * (2 * w₁ + 1 + b₁))
    (hE₂_hi : 2 * (w₂ + 1 + E₂) ≤ 2 * w₂ + 1 + b₂)
    (hbon1 : 1 ≤ bon) (hbon2 : 1 ≤ b₁ ∨ 1 ≤ b₂ → 2 ≤ bon)
    (hK : (w₁ = w₂ ∧ b₁ = b₂ ∧ (b₁ = 0 ∨ (b₁ ≤ 6 * G₁ + 1 ∧ b₁ ≤ 6 * G₂ + 1))) ∨
      (3 * G₁ + b₂ + 1 ≥ w₂ ∧ 3 * G₂ + b₁ + 1 ≥ w₁ ∧ b₁ ≤ 6 * G₁ + 1 ∧ b₂ ≤ 6 * G₂ + 1))
    (ht1 : bon ≤ E₂) (ht2 : bon + 1 ≤ E₁)
    (hf1 : PairFail23 w₁ b₁ b₁ b₁ E₁ G₁ (E₂ + 1 - bon))
    (hf2 : PairFail33 w₂ b₂ E₂ G₂ (E₁ - bon)) : False := by
  have h1s : (E₂ + 1 - bon) + bon = E₂ + 1 := by omega
  have h2s : (E₁ - bon) + bon = E₁ := by omega
  generalize E₂ - bon = t1 at h1s hf1
  generalize E₁ - bon = t2 at h2s hf2
  dsimp only [PairFail23, PairFail33] at hf1 hf2
  have hKc := pair_G_bon_cases hbon1 hbon2 hK
  clear hK hbon1 hbon2
  rcases hKc with ⟨rfl, rfl, _, hbon⟩ | ⟨rfl, rfl, hbon, hG1, hG2⟩ | ⟨hG1w, hG2w, hG1, hG2, hbon⟩
  · rcases hf1 with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases hf2 with _ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
  · rcases hf1 with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases hf2 with _ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
  · rcases hbon with ⟨rfl, rfl, hbon⟩ | hbon
    · rcases hf1 with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
      rcases hf2 with _ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
    · rcases hf1 with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
      rcases hf2 with _ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> linarith

/-- **Universal `s₁ = 3 (2, 2)` vs `s₂ ≥ 5 (≥ 3, ≥ 3)`**! -/
theorem noTrig_pair_3_5_ge3_false {w₁ b₁ w₂ b₂ E₁ E₂ G₁ G₂ bon : ℕ}
    (_hw₁ : 3 ≤ w₁) (hw₂ : 3 ≤ w₂)
    (hb₁ : 3 * b₁ < 2 * w₁) (hb₁₂ : 3 * b₁ < 2 * w₂) (hb₂₁ : 3 * b₂ < 2 * w₁) (hb₂ : 3 * b₂ < 2 * w₂)
    (_hE₁_pos : 1 ≤ E₁) (hE₂_pos : 1 ≤ E₂) (hE21 : E₂ ≤ E₁)
    (hE₁_hi : 3 * (w₁ + 1 + E₁) ≤ 2 * (2 * w₁ + 1 + b₁))
    (hE₂_hi : 2 * (w₂ + 1 + E₂) ≤ 2 * w₂ + 1 + b₂)
    (hbon1 : 1 ≤ bon) (hbon2 : 1 ≤ b₁ ∨ 1 ≤ b₂ → 2 ≤ bon)
    (hK : (w₁ = w₂ ∧ b₁ = b₂ ∧ (b₁ = 0 ∨ (b₁ ≤ 6 * G₁ + 1 ∧ b₁ ≤ 6 * G₂ + 1))) ∨
      (3 * G₁ + b₂ + 1 ≥ w₂ ∧ 3 * G₂ + b₁ + 1 ≥ w₁ ∧ b₁ ≤ 6 * G₁ + 1 ∧ b₂ ≤ 6 * G₂ + 1))
    (ht1 : bon ≤ E₂) (ht2 : bon + 1 ≤ E₁)
    (hf1 : PairFail22 w₁ b₁ (b₁ / 2) E₁ G₁ (E₂ + 1 - bon))
    (hf2 : PairFail33 w₂ b₂ E₂ G₂ (E₁ - bon)) : False := by
  have h1s : (E₂ + 1 - bon) + bon = E₂ + 1 := by omega
  have h2s : (E₁ - bon) + bon = E₁ := by omega
  have hbh1 : 2 * (b₁ / 2) ≤ b₁ := by omega
  have hbh2 : b₁ ≤ 2 * (b₁ / 2) + 1 := by omega
  generalize E₂ + 1 - bon = t1 at h1s hf1
  generalize E₁ - bon = t2 at h2s hf2
  generalize b₁ / 2 = bh at hbh1 hbh2 hf1
  dsimp only [PairFail22, PairFail33] at hf1 hf2
  have hKc := pair_G_bon_cases hbon1 hbon2 hK
  clear hK hbon1 hbon2
  rcases hKc with ⟨rfl, rfl, _, hbon⟩ | ⟨rfl, rfl, hbon, hG1, hG2⟩ | ⟨hG1w, hG2w, hG1, hG2, hbon⟩
  · rcases hf1 with _ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hf2 with _ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
  · rcases hf1 with _ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hf2 with _ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
  · rcases hbon with ⟨rfl, rfl, hbon⟩ | hbon
    · rcases hf1 with _ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hf2 with _ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
    · rcases hf1 with _ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hf2 with _ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> linarith

/-- **Universal `h ≥ 5` Surplus ≥ `2 * g`** (`(2, ≥ 4)` with `bR + bB ≤ b` + `G`, for any `g ≤ G, g ≤ E, 6 * g ≤ b + 4`)! -/
theorem noTrig_ge5_u2_surp_ge_two_g_false {w b bR bB E G g : ℕ}
    (hb : 3 * b < 2 * w) (hbRB : bR + bB ≤ b)
    (hE_hi : 15 * (w + 1 + E) ≤ 8 * (2 * w + 1 + b))
    (hG : b = 0 ∨ b ≤ 6 * G + 1) (hgG : g ≤ G) (hgE : g ≤ E) (hg_hi : 6 * g ≤ b + 4)
    (hf : PairFail24 w b bR bB E G (2 * g)) : False := by
  dsimp only [PairFail24] at hf
  rcases hG with rfl | hG
  · rcases hf with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
  · rcases hf with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> linarith

/-- **Universal `h ≥ 5` Surplus ≥ `E + G`** (`(≥ 3, ≥ 3)` with `b` + `G`)! -/
theorem noTrig_ge5_ge3_surp_ge_E_add_G_false {w b E G : ℕ}
    (hb : 3 * b < 2 * w) (hE_hi : 2 * (w + 1 + E) ≤ 2 * w + 1 + b)
    (hf : PairFail33 w b E G (E + G)) : False := by
  dsimp only [PairFail33] at hf
  rcases hf with _ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> linarith

/-- **`s₁ = 3 (2, 2)` vs `s₂ = 4 (2, 3)` (`y₃' > q₃(K₁)`) + `s₃ ≥ 5`**! -/
theorem noTrig_s1_3_s2_4_trig_q3_s3_false {w₁ b₁ w₂ b₂ E₃ E₄ E_s3 surp3 G₁ G_t G₃ bon : ℕ}
    (_hw₁ : 3 ≤ w₁) (_hw₂ : 3 ≤ w₂)
    (hb₁ : 3 * b₁ < 2 * w₁) (hb₁₂ : 3 * b₁ < 2 * w₂) (hb₂₁ : 3 * b₂ < 2 * w₁) (hb₂ : 3 * b₂ < 2 * w₂)
    (_hE₃_pos : 1 ≤ E₃) (_hE₄_pos : 1 ≤ E₄) (_hE43 : E₄ ≤ E₃) (_hEs3_le : E_s3 ≤ E₄)
    (hE₃_hi : 3 * (w₁ + 1 + E₃) ≤ 2 * (2 * w₁ + 1 + b₁))
    (hE₄_hi : 12 * (w₂ + 1 + E₄) ≤ 7 * (2 * w₂ + 1 + b₂))
    (hbon1 : 1 ≤ bon) (hbon2 : 1 ≤ b₁ ∨ 1 ≤ b₂ → 2 ≤ bon)
    (hsurp3 : 2 * E_s3 ≤ surp3 ∨ (2 * G₃ ≤ surp3 ∧ E_s3 ≤ surp3 ∧
      (b₁ = 0 ∨ b₁ ≤ 6 * G₃ + 1) ∧ (b₂ = 0 ∨ b₂ ≤ 6 * G₃ + 1)))
    (hK : (w₁ = w₂ ∧ b₁ = b₂ ∧ (b₁ = 0 ∨ (b₁ ≤ 6 * G₁ + 1 ∧ b₁ ≤ 6 * G_t + 1))) ∨
      (3 * G₁ + b₂ + 1 ≥ w₂ ∧ 3 * G_t + b₂ + 1 ≥ w₂ ∧ b₁ ≤ 6 * G₁ + 1 ∧ b₁ ≤ 6 * G_t + 1))
    (hdt_fail : 2 * (w₁ + G_t - (2 * w₁ + 1 + b₁) / 4) + bon < E₃ + E_s3)
    (ht1 : surp3 + bon ≤ E₄)
    (hf1 : PairFail22 w₁ b₁ (b₁ / 2) E₃ G₁ (E₄ + 1 - surp3 - bon)) : False := by
  have h1s : (E₄ + 1 - surp3 - bon) + surp3 + bon = E₄ + 1 := by omega
  have hbh1 : 2 * (b₁ / 2) ≤ b₁ := by omega
  have hbh2 : b₁ ≤ 2 * (b₁ / 2) + 1 := by omega
  have hq4 : 4 * ((2 * w₁ + 1 + b₁) / 4) ≤ 2 * w₁ + 1 + b₁ := Nat.mul_div_le _ 4
  have hq4_le : (2 * w₁ + 1 + b₁) / 4 ≤ w₁ := by omega
  have hdt : 2 * (w₁ + G_t) + bon + 1 ≤ E₃ + E_s3 + 2 * ((2 * w₁ + 1 + b₁) / 4) := by omega
  generalize (2 * w₁ + 1 + b₁) / 4 = q3 at hq4 hq4_le hdt
  clear hdt_fail
  generalize E₄ + 1 - surp3 - bon = t1 at h1s hf1
  generalize b₁ / 2 = bh at hbh1 hbh2 hf1
  dsimp only [PairFail22] at hf1
  rcases hK with ⟨rfl, rfl, h0 | ⟨hG1, hGt⟩⟩ | ⟨hG1w, hGtw, hG1, hGt⟩
  · subst h0; rcases hf1 with _ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
  · by_cases hb0 : b₁ = 0
    · subst hb0; rcases hf1 with _ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
    · have hbon := hbon2 (Or.inl (by omega))
      rcases hsurp3 with h2E | ⟨h2G, _, rfl | hG3b, _⟩
      · rcases hf1 with _ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
      · exact absurd rfl hb0
      · rcases hf1 with _ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
  · by_cases hb0 : b₁ = 0 ∧ b₂ = 0
    · rcases hb0 with ⟨rfl, rfl⟩; rcases hf1 with _ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
    · have hbon := hbon2 (by omega)
      rcases hsurp3 with h2E | ⟨h2G, _, hG31, hG32⟩
      · rcases hf1 with _ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
      · rcases hG31 with rfl | hG31 <;> rcases hG32 with rfl | hG32 <;>
        (rcases hf1 with _ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> linarith)

/-- **Universal `h ≥ 5` Surplus ≥ `G + 1`** (`(2, ≥ 4)` with `bR + bB ≤ b` + `G`)! -/
theorem noTrig_ge5_u2_surp_ge_G_add_1_false {w b bR bB E G : ℕ}
    (hb : 3 * b < 2 * w) (hbRB : bR + bB ≤ b) (hE1 : 1 ≤ E)
    (hE_hi : 15 * (w + 1 + E) ≤ 8 * (2 * w + 1 + b))
    (hf : PairFail24 w b bR bB E G (G + 1)) : False := by
  dsimp only [PairFail24] at hf
  rcases hf with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> linarith

/-- **Universal `h = 4 (2, 3)` + `G₃ + 1` + `bon ≥ 2` ≥ `E₄ + 1`** (`1 ≤ b`, `b ≤ 6 * G₁ + 1`, `b ≤ 6 * G₃ + 1`)! -/
theorem noTrig_h4_multi_bRB_add_G_false {w b bR bB E G₁ G₃ : ℕ}
    (hb : 3 * b < 2 * w) (hbRB : bR + bB ≤ b)
    (hE_hi : 12 * (w + 1 + E) ≤ 7 * (2 * w + 1 + b))
    (hG1 : b ≤ 6 * G₁ + 1) (hG3 : b ≤ 6 * G₃ + 1)
    (ht : G₃ + 2 ≤ E)
    (hf : PairFail23 w b bR bB E G₁ (E - (G₃ + 2))) : False := by
  have hts : (E - (G₃ + 2)) + (G₃ + 2) = E := by omega
  generalize E - (G₃ + 2) = t at hts hf
  dsimp only [PairFail23] at hf
  rcases hf with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> linarith

end Erdos561
