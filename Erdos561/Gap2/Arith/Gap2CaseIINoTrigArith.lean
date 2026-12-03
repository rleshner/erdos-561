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

/-! ### 1. Zero-Surplus Unconditional Smart-`U_K` Trigger -/

/-- Effective boundary budget after choosing `(R₀, B₀)` symmetrically when `u = v`. -/
def noTrigBCap (b u v : ℕ) : ℕ :=
  if u = v then b / 2 else b

private lemma mul_div_bound_of_le_div {n d q : ℕ} (h : q ≤ n / d) : d * q ≤ n :=
  le_trans (Nat.mul_le_mul_left d h) (Nat.mul_div_le n d)

/-- Unconditional smart-`U_K` trigger (zero-surplus): for ANY `3 ≤ w`, `3 * b < 2 * w`,
`2 ≤ u`, `2 ≤ v`, `x ≤ w`, `y ≤ w`, `w + 2 ≤ x + y`, either Red triggers at `t = w + 1 - x`
or Blue triggers at `t = w + 1 - y`. Does not even require `x ≤ Q_u` or `y ≤ Q_v`. -/
lemma noTrig_trigger_zero_surplus {w b u v x y : ℕ}
    (_hw : 3 ≤ w) (hb : 3 * b < 2 * w)
    (hu : 2 ≤ u) (hv : 2 ≤ v) (hx : x ≤ w) (hy : y ≤ w) (hsum : w + 2 ≤ x + y) :
    let B := noTrigBCap b u v
    (2 * w + 1 - (w + 1 - x) + (B - (w + 1 - x))) / (u + 1) < x ∨
    (2 * w + 1 - (w + 1 - y) + (B - (w + 1 - y))) / (v + 1) < y := by
  intro B
  by_contra h
  push Not at h
  rcases h with ⟨hR, hB⟩
  have hR_mul : (u + 1) * x ≤ 2 * w + 1 - (w + 1 - x) + (B - (w + 1 - x)) :=
    mul_div_bound_of_le_div hR
  have hB_mul : (v + 1) * y ≤ 2 * w + 1 - (w + 1 - y) + (B - (w + 1 - y)) :=
    mul_div_bound_of_le_div hB
  rw [Nat.add_mul, one_mul] at hR_mul hB_mul
  have hR_simp : u * x ≤ w + (B - (w + 1 - x)) := by omega
  have hB_simp : v * y ≤ w + (B - (w + 1 - y)) := by omega
  have hB_le : B ≤ b := by dsimp only [B, noTrigBCap]; split_ifs <;> omega
  by_cases hu2 : u = 2
  · by_cases hv2 : v = 2
    · have hB_half : 3 * B ≤ w - 1 := by
        dsimp only [B, noTrigBCap]; rw [if_pos (by omega)]; omega
      have hx2 : 2 * x ≤ w := by
        rw [hu2] at hR_simp
        by_cases hbt : B ≤ w + 1 - x
        · have : B - (w + 1 - x) = 0 := by omega
          omega
        · omega
      have hy2 : 2 * y ≤ w := by
        rw [hv2] at hB_simp
        by_cases hbt : B ≤ w + 1 - y
        · have : B - (w + 1 - y) = 0 := by omega
          omega
        · omega
      omega
    · have hv3 : 3 ≤ v := by omega
      have hx3 : 3 * x ≤ 2 * w := by
        rw [hu2] at hR_simp
        by_cases hbt : B ≤ w + 1 - x
        · have : B - (w + 1 - x) = 0 := by omega
          omega
        · omega
      have hy3 : 3 * y ≤ w := by
        have h3y : 3 * y ≤ v * y := Nat.mul_le_mul_right y hv3
        by_cases hbt : B ≤ w + 1 - y
        · have : B - (w + 1 - y) = 0 := by omega
          omega
        · omega
      omega
  · have hu3 : 3 ≤ u := by omega
    have hx3 : 3 * x ≤ w := by
      have h3x : 3 * x ≤ u * x := Nat.mul_le_mul_right x hu3
      by_cases hbt : B ≤ w + 1 - x
      · have : B - (w + 1 - x) = 0 := by omega
        omega
      · omega
    by_cases hv2 : v = 2
    · have hy3 : 3 * y ≤ 2 * w := by
        rw [hv2] at hB_simp
        by_cases hbt : B ≤ w + 1 - y
        · have : B - (w + 1 - y) = 0 := by omega
          omega
        · omega
      omega
    · have hv3 : 3 ≤ v := by omega
      have hy3 : 3 * y ≤ w := by
        have h3y : 3 * y ≤ v * y := Nat.mul_le_mul_right y hv3
        by_cases hbt : B ≤ w + 1 - y
        · have : B - (w + 1 - y) = 0 := by omega
          omega
        · omega
      omega

/-! ### 2. Strengthened Smart-`U_K` Surplus Bounds -/

/-- Explicit surplus guaranteed at any No-Trigger layer `(w, b, u, v)` with excess `E = x + y - 1 - w`. -/
def noTrigSurplus (w b u v E : ℕ) : ℕ :=
  max (if b ≤ 1 then E else 0)
    (if 3 ≤ u ∧ 3 ≤ v then (w + 3 * E + 2) / 6
     else if (u = 2 ∧ 4 ≤ v) ∨ (4 ≤ u ∧ v = 2) then (w + 6 * E + 11) / 36
     else if (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) then E / 5
     else E / 4)

/-- General surplus trigger predicate for a target surplus `s`. -/
def SmartTriggerWithSurplus (w b u v x y s : ℕ) : Prop :=
  (∃ t : ℕ, t < y ∧ t ≤ 2 * w + 1 ∧
    (2 * w + 1 - t + (noTrigBCap b u v - t)) / (u + 1) < x ∧
    (2 * w + 1 - t + (noTrigBCap b u v - t)) / (u + 1) + t + s ≤ w) ∨
  (∃ t : ℕ, t < x ∧ t ≤ 2 * w + 1 ∧
    (2 * w + 1 - t + (noTrigBCap b u v - t)) / (v + 1) < y ∧
    (2 * w + 1 - t + (noTrigBCap b u v - t)) / (v + 1) + t + s ≤ w)

/-- Surplus `s = E` whenever `b ≤ 1` (`2 * E ≤ tauAB H (u - 1) (v - 1)`). -/
lemma noTrig_trigger_bstar_le_1 {w b u v x y : ℕ}
    (_hw : 3 ≤ w) (hb : b ≤ 1)
    (hu : 2 ≤ u) (hv : 2 ≤ v) (hx : x ≤ w) (hy : y ≤ w) (hsum : w + 2 ≤ x + y)
    (hxQ : x ≤ (2 * w + 1 + b) / (u + 1)) (hyQ : y ≤ (2 * w + 1 + b) / (v + 1)) :
    SmartTriggerWithSurplus w b u v x y (x + y - 1 - w) := by
  unfold SmartTriggerWithSurplus
  set E := x + y - 1 - w
  have hux : (u + 1) * x ≤ 2 * w + 1 + b := mul_div_bound_of_le_div hxQ
  have hvy : (v + 1) * y ≤ 2 * w + 1 + b := mul_div_bound_of_le_div hyQ
  have h3x : 3 * x ≤ 2 * w + 2 := le_trans (Nat.mul_le_mul_right x (by omega : 3 ≤ u + 1)) (by omega)
  have h3y : 3 * y ≤ 2 * w + 2 := le_trans (Nat.mul_le_mul_right y (by omega : 3 ≤ v + 1)) (by omega)
  have hEs_x : E ≤ w + 1 - x := by omega
  have hEs_y : E ≤ w + 1 - y := by omega
  set tR := w + 1 - x - E
  set tB := w + 1 - y - E
  by_cases hR : (2 * w + 1 - tR + (noTrigBCap b u v - tR)) / (u + 1) < x
  · left; exact ⟨tR, by omega, by omega, hR, by omega⟩
  · by_cases hB : (2 * w + 1 - tB + (noTrigBCap b u v - tB)) / (v + 1) < y
    · right; exact ⟨tB, by omega, by omega, hB, by omega⟩
    · exfalso
      push Not at hR hB
      have hR_mul : (u + 1) * x ≤ 2 * w + 1 - tR + (noTrigBCap b u v - tR) :=
        mul_div_bound_of_le_div hR
      have hB_mul : (v + 1) * y ≤ 2 * w + 1 - tB + (noTrigBCap b u v - tB) :=
        mul_div_bound_of_le_div hB
      have hB_le : noTrigBCap b u v ≤ b := by unfold noTrigBCap; split_ifs <;> omega
      have hzero : noTrigBCap b u v - tR = 0 ∧ noTrigBCap b u v - tB = 0 := by
        by_cases huv : u = v
        · have hB0 : noTrigBCap b u v = 0 := by unfold noTrigBCap; rw [if_pos huv]; omega
          omega
        · have h3or : 3 ≤ u ∨ 3 ≤ v := by omega
          rcases h3or with hu3 | hv3
          · have h4x : 4 * x ≤ 2 * w + 2 :=
              le_trans (Nat.mul_le_mul_right x (by omega : 4 ≤ u + 1)) (by omega)
            omega
          · have h4y : 4 * y ≤ 2 * w + 2 :=
              le_trans (Nat.mul_le_mul_right y (by omega : 4 ≤ v + 1)) (by omega)
            omega
      rw [hzero.1, add_zero] at hR_mul
      rw [hzero.2, add_zero] at hB_mul
      have h3x' : 3 * x ≤ 2 * w + 1 - tR :=
        le_trans (Nat.mul_le_mul_right x (by omega : 3 ≤ u + 1)) hR_mul
      have h3y' : 3 * y ≤ 2 * w + 1 - tB :=
        le_trans (Nat.mul_le_mul_right y (by omega : 3 ≤ v + 1)) hB_mul
      omega

/-- Surplus `s = (w + 3 * E + 2) / 6` whenever `3 ≤ u ∧ 3 ≤ v`. -/
lemma noTrig_trigger_ge3_ge3 {w b u v x y : ℕ}
    (_hw : 3 ≤ w) (hb : 3 * b < 2 * w)
    (hu : 3 ≤ u) (hv : 3 ≤ v) (hx : x ≤ w) (hy : y ≤ w) (hsum : w + 2 ≤ x + y)
    (hxQ : x ≤ (2 * w + 1 + b) / (u + 1)) (hyQ : y ≤ (2 * w + 1 + b) / (v + 1)) :
    SmartTriggerWithSurplus w b u v x y ((w + 3 * (x + y - 1 - w) + 2) / 6) := by
  unfold SmartTriggerWithSurplus
  set E := x + y - 1 - w
  set s := (w + 3 * E + 2) / 6
  have hB_le : noTrigBCap b u v ≤ b := by unfold noTrigBCap; split_ifs <;> omega
  have h4x : 4 * x ≤ 2 * w + 1 + b :=
    le_trans (Nat.mul_le_mul_right x (by omega : 4 ≤ u + 1)) (mul_div_bound_of_le_div hxQ)
  have h4y : 4 * y ≤ 2 * w + 1 + b :=
    le_trans (Nat.mul_le_mul_right y (by omega : 4 ≤ v + 1)) (mul_div_bound_of_le_div hyQ)
  have hs_x : s ≤ w + 1 - x := by omega
  have hs_y : s ≤ w + 1 - y := by omega
  set tR := w + 1 - x - s
  set tB := w + 1 - y - s
  by_cases hR : (2 * w + 1 - tR + (noTrigBCap b u v - tR)) / (u + 1) < x
  · left; exact ⟨tR, by omega, by omega, hR, by omega⟩
  · by_cases hB : (2 * w + 1 - tB + (noTrigBCap b u v - tB)) / (v + 1) < y
    · right; exact ⟨tB, by omega, by omega, hB, by omega⟩
    · exfalso
      push Not at hR hB
      have hR_mul : 4 * x ≤ 2 * w + 1 - tR + (noTrigBCap b u v - tR) :=
        le_trans (Nat.mul_le_mul_right x (by omega : 4 ≤ u + 1)) (mul_div_bound_of_le_div hR)
      have hB_mul : 4 * y ≤ 2 * w + 1 - tB + (noTrigBCap b u v - tB) :=
        le_trans (Nat.mul_le_mul_right y (by omega : 4 ≤ v + 1)) (mul_div_bound_of_le_div hB)
      have h3x_le : 3 * x ≤ w + 3 * s := by
        by_cases hbt : noTrigBCap b u v ≤ tR
        · have : noTrigBCap b u v - tR = 0 := by omega
          omega
        · omega
      have h3y_le : 3 * y ≤ w + 3 * s := by
        by_cases hbt : noTrigBCap b u v ≤ tB
        · have : noTrigBCap b u v - tB = 0 := by omega
          omega
        · omega
      omega

/-- Surplus `s = (w + 6 * E + 11) / 36` whenever `u = 2 ∧ 4 ≤ v`. -/
lemma noTrig_trigger_2_ge4 {w b u v x y : ℕ}
    (_hw : 3 ≤ w) (hb : 3 * b < 2 * w)
    (hu : u = 2) (hv : 4 ≤ v) (hx : x ≤ w) (hy : y ≤ w) (hsum : w + 2 ≤ x + y)
    (hxQ : x ≤ (2 * w + 1 + b) / (u + 1)) (hyQ : y ≤ (2 * w + 1 + b) / (v + 1)) :
    SmartTriggerWithSurplus w b u v x y ((w + 6 * (x + y - 1 - w) + 11) / 36) := by
  unfold SmartTriggerWithSurplus
  set E := x + y - 1 - w
  set s := (w + 6 * E + 11) / 36
  have hB_le : noTrigBCap b u v ≤ b := by unfold noTrigBCap; split_ifs <;> omega
  have h3x : 3 * x ≤ 2 * w + 1 + b :=
    le_trans (Nat.mul_le_mul_right x (by omega : 3 ≤ u + 1)) (mul_div_bound_of_le_div hxQ)
  have h5y : 5 * y ≤ 2 * w + 1 + b :=
    le_trans (Nat.mul_le_mul_right y (by omega : 5 ≤ v + 1)) (mul_div_bound_of_le_div hyQ)
  have hs_x : s ≤ w + 1 - x := by omega
  have hs_y : s ≤ w + 1 - y := by omega
  set tR := w + 1 - x - s
  set tB := w + 1 - y - s
  by_cases hR : (2 * w + 1 - tR + (noTrigBCap b u v - tR)) / (u + 1) < x
  · left; exact ⟨tR, by omega, by omega, hR, by omega⟩
  · by_cases hB : (2 * w + 1 - tB + (noTrigBCap b u v - tB)) / (v + 1) < y
    · right; exact ⟨tB, by omega, by omega, hB, by omega⟩
    · exfalso
      push Not at hR hB
      have hR_mul : 3 * x ≤ 2 * w + 1 - tR + (noTrigBCap b u v - tR) :=
        le_trans (Nat.mul_le_mul_right x (by omega : 3 ≤ u + 1)) (mul_div_bound_of_le_div hR)
      have hB_mul : 5 * y ≤ 2 * w + 1 - tB + (noTrigBCap b u v - tB) :=
        le_trans (Nat.mul_le_mul_right y (by omega : 5 ≤ v + 1)) (mul_div_bound_of_le_div hB)
      have h3x_le : 3 * x ≤ 2 * w + 6 * s := by
        by_cases hbt : noTrigBCap b u v ≤ tR
        · have : noTrigBCap b u v - tR = 0 := by omega
          omega
        · omega
      have h4y_le : 4 * y ≤ w + 4 * s := by
        by_cases hbt : noTrigBCap b u v ≤ tB
        · have : noTrigBCap b u v - tB = 0 := by omega
          omega
        · omega
      omega

/-- Surplus `s = E / 5` whenever `u = 2 ∧ v = 3`. -/
lemma noTrig_trigger_2_3 {w b u v x y : ℕ}
    (_hw : 3 ≤ w) (hb : 3 * b < 2 * w)
    (hu : u = 2) (hv : v = 3) (hx : x ≤ w) (hy : y ≤ w) (hsum : w + 2 ≤ x + y)
    (hxQ : x ≤ (2 * w + 1 + b) / (u + 1)) (hyQ : y ≤ (2 * w + 1 + b) / (v + 1)) :
    SmartTriggerWithSurplus w b u v x y ((x + y - 1 - w) / 5) := by
  unfold SmartTriggerWithSurplus
  set E := x + y - 1 - w
  set s := E / 5
  have hB_le : noTrigBCap b u v ≤ b := by unfold noTrigBCap; split_ifs <;> omega
  have h3x : 3 * x ≤ 2 * w + 1 + b :=
    le_trans (Nat.mul_le_mul_right x (by omega : 3 ≤ u + 1)) (mul_div_bound_of_le_div hxQ)
  have h4y : 4 * y ≤ 2 * w + 1 + b :=
    le_trans (Nat.mul_le_mul_right y (by omega : 4 ≤ v + 1)) (mul_div_bound_of_le_div hyQ)
  have hs_x : s ≤ w + 1 - x := by omega
  have hs_y : s ≤ w + 1 - y := by omega
  set tR := w + 1 - x - s
  set tB := w + 1 - y - s
  by_cases hR : (2 * w + 1 - tR + (noTrigBCap b u v - tR)) / (u + 1) < x
  · left; exact ⟨tR, by omega, by omega, hR, by omega⟩
  · by_cases hB : (2 * w + 1 - tB + (noTrigBCap b u v - tB)) / (v + 1) < y
    · right; exact ⟨tB, by omega, by omega, hB, by omega⟩
    · exfalso
      push Not at hR hB
      have hR_mul : 3 * x ≤ 2 * w + 1 - tR + (noTrigBCap b u v - tR) :=
        le_trans (Nat.mul_le_mul_right x (by omega : 3 ≤ u + 1)) (mul_div_bound_of_le_div hR)
      have hB_mul : 4 * y ≤ 2 * w + 1 - tB + (noTrigBCap b u v - tB) :=
        le_trans (Nat.mul_le_mul_right y (by omega : 4 ≤ v + 1)) (mul_div_bound_of_le_div hB)
      have h3x_le : 3 * x ≤ 2 * w + 6 * s := by
        by_cases hbt : noTrigBCap b u v ≤ tR
        · have : noTrigBCap b u v - tR = 0 := by omega
          omega
        · omega
      have h3y_le : 3 * y ≤ w + 3 * s := by
        by_cases hbt : noTrigBCap b u v ≤ tB
        · have : noTrigBCap b u v - tB = 0 := by omega
          omega
        · omega
      omega

/-- Surplus `s = E / 4` whenever `u = 2 ∧ v = 2`. -/
lemma noTrig_trigger_2_2 {w b u v x y : ℕ}
    (hw : 3 ≤ w) (hb : 3 * b < 2 * w)
    (hu : u = 2) (hv : v = 2) (hx : x ≤ w) (hy : y ≤ w) (hsum : w + 2 ≤ x + y)
    (hxQ : x ≤ (2 * w + 1 + b) / (u + 1)) (hyQ : y ≤ (2 * w + 1 + b) / (v + 1)) :
    SmartTriggerWithSurplus w b u v x y ((x + y - 1 - w) / 4) := by
  subst hu; subst hv
  unfold SmartTriggerWithSurplus
  set E := x + y - 1 - w
  set s := E / 4
  have hB_half : 3 * noTrigBCap b 2 2 ≤ w - 1 := by
    unfold noTrigBCap; rw [if_pos rfl]; omega
  have h3x : 3 * x ≤ 2 * w + 1 + b := mul_div_bound_of_le_div hxQ
  have h3y : 3 * y ≤ 2 * w + 1 + b := mul_div_bound_of_le_div hyQ
  have hq0_le : (2 * w + 1 + noTrigBCap b 2 2) / 3 + s ≤ w := by
    have hq3 : 3 * ((2 * w + 1 + noTrigBCap b 2 2) / 3) ≤ 2 * w + 1 + noTrigBCap b 2 2 :=
      Nat.mul_div_le (2 * w + 1 + noTrigBCap b 2 2) 3
    omega
  by_cases hxs : w + 1 - x < s
  · left
    refine ⟨0, by omega, by omega, ?_, ?_⟩
    · rw [Nat.sub_zero, Nat.sub_zero]; omega
    · rw [Nat.sub_zero, Nat.sub_zero, add_zero]; exact hq0_le
  · by_cases hys : w + 1 - y < s
    · right
      refine ⟨0, by omega, by omega, ?_, ?_⟩
      · rw [Nat.sub_zero, Nat.sub_zero]; omega
      · rw [Nat.sub_zero, Nat.sub_zero, add_zero]; exact hq0_le
    · push Not at hxs hys
      set tR := w + 1 - x - s
      set tB := w + 1 - y - s
      by_cases hR : (2 * w + 1 - tR + (noTrigBCap b 2 2 - tR)) / 3 < x
      · left; exact ⟨tR, by omega, by omega, hR, by omega⟩
      · by_cases hB : (2 * w + 1 - tB + (noTrigBCap b 2 2 - tB)) / 3 < y
        · right; exact ⟨tB, by omega, by omega, hB, by omega⟩
        · exfalso
          push Not at hR hB
          have hR_mul : 3 * x ≤ 2 * w + 1 - tR + (noTrigBCap b 2 2 - tR) :=
            mul_div_bound_of_le_div hR
          have hB_mul : 3 * y ≤ 2 * w + 1 - tB + (noTrigBCap b 2 2 - tB) :=
            mul_div_bound_of_le_div hB
          have h4s : 4 * s ≤ E := Nat.mul_div_le E 4
          clear hxQ hyQ hq0_le hR hB h3x h3y hb
          generalize hBeq : noTrigBCap b 2 2 = B at hB_half hR_mul hB_mul
          have hR_case : 2 * x ≤ w + s ∨ x + 1 ≤ 2 * s + B := by
            by_cases hbt : B ≤ tR
            · left; have : B - tR = 0 := Nat.sub_eq_zero_of_le hbt; omega
            · right; omega
          have hB_case : 2 * y ≤ w + s ∨ y + 1 ≤ 2 * s + B := by
            by_cases hbt : B ≤ tB
            · left; have : B - tB = 0 := Nat.sub_eq_zero_of_le hbt; omega
            · right; omega
          rcases hR_case with hRA | hRB <;> rcases hB_case with hBA | hBB <;> omega

/-- Symmetry of `SmartTriggerWithSurplus` under swapping `(u, x) ↔ (v, y)`. -/
lemma smartTriggerWithSurplus_symm {w b u v x y s : ℕ}
    (h : SmartTriggerWithSurplus w b u v x y s) :
    SmartTriggerWithSurplus w b v u y x s := by
  unfold SmartTriggerWithSurplus noTrigBCap at h ⊢
  have heq : (if u = v then b / 2 else b) = (if v = u then b / 2 else b) := by
    by_cases huv : u = v
    · rw [if_pos huv, if_pos huv.symm]
    · rw [if_neg huv, if_neg (Ne.symm huv)]
  rw [heq] at h
  exact h.symm

/-- Master pure-arithmetic trigger theorem for Branch B (`NoTrig`):
guarantees full `noTrigSurplus w b u v (x + y - 1 - w)` for EVERY `3 ≤ w`, `3 * b < 2 * w`,
`2 ≤ u`, `2 ≤ v`, `x ≤ min w ((2*w + 1 + b)/(u + 1))`, `y ≤ min w ((2*w + 1 + b)/(v + 1))`,
`w + 2 ≤ x + y`. -/
theorem noTrig_trigger_surplus {w b u v x y : ℕ}
    (hw : 3 ≤ w) (hb : 3 * b < 2 * w)
    (hu : 2 ≤ u) (hv : 2 ≤ v) (hx : x ≤ w) (hy : y ≤ w) (hsum : w + 2 ≤ x + y)
    (hxQ : x ≤ (2 * w + 1 + b) / (u + 1)) (hyQ : y ≤ (2 * w + 1 + b) / (v + 1)) :
    SmartTriggerWithSurplus w b u v x y (noTrigSurplus w b u v (x + y - 1 - w)) := by
  set E := x + y - 1 - w
  have hmain : SmartTriggerWithSurplus w b u v x y
      (if 3 ≤ u ∧ 3 ≤ v then (w + 3 * E + 2) / 6
       else if (u = 2 ∧ 4 ≤ v) ∨ (4 ≤ u ∧ v = 2) then (w + 6 * E + 11) / 36
       else if (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) then E / 5
       else E / 4) := by
    by_cases h33 : 3 ≤ u ∧ 3 ≤ v
    · rw [if_pos h33]
      exact noTrig_trigger_ge3_ge3 hw hb h33.1 h33.2 hx hy hsum hxQ hyQ
    · rw [if_neg h33]
      by_cases h24 : (u = 2 ∧ 4 ≤ v) ∨ (4 ≤ u ∧ v = 2)
      · rw [if_pos h24]
        rcases h24 with ⟨rfl, hv4⟩ | ⟨hu4, rfl⟩
        · exact noTrig_trigger_2_ge4 hw hb rfl hv4 hx hy hsum hxQ hyQ
        · have hsw := noTrig_trigger_2_ge4 hw hb rfl hu4 hy hx (by omega) hyQ hxQ
          have hE : y + x - 1 - w = E := by omega
          rw [hE] at hsw
          exact smartTriggerWithSurplus_symm hsw
      · rw [if_neg h24]
        by_cases h23 : (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
        · rw [if_pos h23]
          rcases h23 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact noTrig_trigger_2_3 hw hb rfl rfl hx hy hsum hxQ hyQ
          · have hsw := noTrig_trigger_2_3 hw hb rfl rfl hy hx (by omega) hyQ hxQ
            have hE : y + x - 1 - w = E := by omega
            rw [hE] at hsw
            exact smartTriggerWithSurplus_symm hsw
        · rw [if_neg h23]
          have hu2 : u = 2 := by omega
          have hv2 : v = 2 := by omega
          exact noTrig_trigger_2_2 hw hb hu2 hv2 hx hy hsum hxQ hyQ
  unfold noTrigSurplus
  by_cases hb1 : b ≤ 1
  · simp only [hb1, ↓reduceIte]
    by_cases hle : E ≤ (if 3 ≤ u ∧ 3 ≤ v then (w + 3 * E + 2) / 6
        else if (u = 2 ∧ 4 ≤ v) ∨ (4 ≤ u ∧ v = 2) then (w + 6 * E + 11) / 36
        else if (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) then E / 5
        else E / 4)
    · rwa [Nat.max_eq_right hle]
    · rw [Nat.max_eq_left (by omega)]
      exact noTrig_trigger_bstar_le_1 hw hb1 hu hv hx hy hsum hxQ hyQ
  · simp only [hb1, ↓reduceIte, Nat.zero_max]
    exact hmain

/-! ### 3. Pure Arithmetic Closure Helpers for Pure No-Trigger / Zero-Offset `T` -/

/-- Helper: split `∑ h ∈ Icc 1 D, f h` at `M` (`M ≤ D`). -/
lemma noTrig_sum_Icc_split {D M : ℕ} (hMD : M ≤ D) (f : ℕ → ℕ) :
    ∑ h ∈ Finset.Icc 1 D, f h =
      (∑ h ∈ Finset.Icc 1 M, f h) + ∑ h ∈ Finset.Icc (M + 1) D, f h := by
  have hunion : Finset.Icc 1 D = Finset.Icc 1 M ∪ Finset.Icc (M + 1) D := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Icc (M + 1) D) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_Icc] at hx1 hx2; omega
  rw [hunion, Finset.sum_union hdisj]

/-- Closure arithmetic for `dpZ` at `M` when every `h ∈ Icc (M + 1) D` satisfies `W h ≤ Δ + tau h`. -/
lemma noTrig_dpZ_arith {D M Δ E_const need eH : ℕ} (hMD : M ≤ D)
    (hBonus : need ≤ E_const) (W W' tau : ℕ → ℕ)
    (hdpZ : (∑ h ∈ Finset.Icc 1 M, W' h) + ∑ h ∈ Finset.Icc (M + 1) D, tau h ≤ eH)
    (hlow : ∀ h ∈ Finset.Icc 1 M, W h ≤ Δ + W' h)
    (hhi : ∀ h ∈ Finset.Icc (M + 1) D, W h ≤ Δ + tau h) :
    (∑ h ∈ Finset.Icc 1 D, W h) + need ≤ D * Δ + E_const + eH := by
  rw [noTrig_sum_Icc_split hMD W]
  have h1 : ∑ h ∈ Finset.Icc 1 M, W h ≤ M * Δ + ∑ h ∈ Finset.Icc 1 M, W' h := by
    calc ∑ h ∈ Finset.Icc 1 M, W h
        ≤ ∑ h ∈ Finset.Icc 1 M, (Δ + W' h) := Finset.sum_le_sum hlow
      _ = M * Δ + ∑ h ∈ Finset.Icc 1 M, W' h := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]; simp
  have h2 : ∑ h ∈ Finset.Icc (M + 1) D, W h ≤ (D - M) * Δ + ∑ h ∈ Finset.Icc (M + 1) D, tau h := by
    calc ∑ h ∈ Finset.Icc (M + 1) D, W h
        ≤ ∑ h ∈ Finset.Icc (M + 1) D, (Δ + tau h) := Finset.sum_le_sum hhi
      _ = (D - M) * Δ + ∑ h ∈ Finset.Icc (M + 1) D, tau h := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]
          have : D + 1 - (M + 1) = D - M := by omega
          rw [this]
  have hmul : M * Δ + (D - M) * Δ = D * Δ := by
    rw [← Nat.add_mul, Nat.add_sub_of_le hMD]
  omega

/-- Closure arithmetic for `topTau_zero` at `M < D` (`Icc 1 M` untrapped, `M + 1` bounded by `tau0`,
`Icc (M + 2) D` bounded by zero-offset `tau`). -/
lemma noTrig_topTau_zero_arith {D M Δ E_const need tau0 eH : ℕ} (hMD : M + 1 ≤ D)
    (hBonus : need ≤ E_const) (W W' tau : ℕ → ℕ)
    (hpeel : (∑ h ∈ Finset.Icc 1 M, W' h) + tau0 + ∑ h ∈ Finset.Icc (M + 2) D, tau h ≤ eH)
    (hlow : ∀ h ∈ Finset.Icc 1 M, W h ≤ Δ + W' h)
    (hM1 : W (M + 1) ≤ Δ + tau0)
    (hhi : ∀ h ∈ Finset.Icc (M + 2) D, W h ≤ Δ + tau h) :
    (∑ h ∈ Finset.Icc 1 D, W h) + need ≤ D * Δ + E_const + eH := by
  have hsp1 := noTrig_sum_Icc_split (by omega : M ≤ D) W
  have hsp2 : ∑ h ∈ Finset.Icc (M + 1) D, W h = W (M + 1) + ∑ h ∈ Finset.Icc (M + 2) D, W h := by
    have h1 : Finset.Icc (M + 1) D = insert (M + 1) (Finset.Icc (M + 2) D) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp)]
  have h1 : ∑ h ∈ Finset.Icc 1 M, W h ≤ M * Δ + ∑ h ∈ Finset.Icc 1 M, W' h := by
    calc ∑ h ∈ Finset.Icc 1 M, W h
        ≤ ∑ h ∈ Finset.Icc 1 M, (Δ + W' h) := Finset.sum_le_sum hlow
      _ = M * Δ + ∑ h ∈ Finset.Icc 1 M, W' h := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]; simp
  have h2 : ∑ h ∈ Finset.Icc (M + 2) D, W h ≤ (D - (M + 1)) * Δ + ∑ h ∈ Finset.Icc (M + 2) D, tau h := by
    calc ∑ h ∈ Finset.Icc (M + 2) D, W h
        ≤ ∑ h ∈ Finset.Icc (M + 2) D, (Δ + tau h) := Finset.sum_le_sum hhi
      _ = (D - (M + 1)) * Δ + ∑ h ∈ Finset.Icc (M + 2) D, tau h := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]
          have : D + 1 - (M + 2) = D - (M + 1) := by omega
          rw [this]
  have hmul : M * Δ + Δ + (D - (M + 1)) * Δ = D * Δ := by
    have : M + 1 + (D - (M + 1)) = D := by omega
    nlinarith
  omega

/-- Closure arithmetic for `T = {D}` via `peel_to_M_base` at `D - 1`. -/
lemma noTrig_top_arith {D Δ E_const need tauD eH : ℕ} (hD1 : 1 ≤ D)
    (hBonus : need ≤ E_const) (W W' : ℕ → ℕ)
    (hbase : (∑ h ∈ Finset.Icc 1 (D - 1), W' h) + tauD ≤ eH)
    (hlow : ∀ h ∈ Finset.Icc 1 (D - 1), W h ≤ Δ + W' h)
    (hWD : W D ≤ Δ + tauD) :
    (∑ h ∈ Finset.Icc 1 D, W h) + need ≤ D * Δ + E_const + eH := by
  have hsplit : ∑ h ∈ Finset.Icc 1 D, W h = (∑ h ∈ Finset.Icc 1 (D - 1), W h) + W D := by
    have h1 : Finset.Icc 1 D = insert D (Finset.Icc 1 (D - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp; omega), add_comm]
  have h1 : ∑ h ∈ Finset.Icc 1 (D - 1), W h ≤ (D - 1) * Δ + ∑ h ∈ Finset.Icc 1 (D - 1), W' h := by
    calc ∑ h ∈ Finset.Icc 1 (D - 1), W h
        ≤ ∑ h ∈ Finset.Icc 1 (D - 1), (Δ + W' h) := Finset.sum_le_sum hlow
      _ = (D - 1) * Δ + ∑ h ∈ Finset.Icc 1 (D - 1), W' h := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]; simp
  have hmul : (D - 1) * Δ + Δ = D * Δ := by
    have : (D - 1) + 1 = D := by omega
    nlinarith
  omega

end Erdos561
