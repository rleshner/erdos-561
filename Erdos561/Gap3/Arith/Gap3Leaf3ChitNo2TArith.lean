module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Erdos561

/-- Per-`v` sharp excess bounds from `(v + 1) * cb ≤ 4 * W_blue + 2 * D - 2` (`D ≤ 2 * W_blue`):
the excess `cb - 1 - W_blue` vanishes for all `v ≥ 7` and decays rapidly for `v ∈ {3, 4, 5, 6}`. -/
lemma chit_no2T_err_bounds {D v cb W_blue : ℕ}
    (_hD : 4 ≤ D) (_hv : 3 ≤ v) (hWbD : D ≤ 2 * W_blue)
    (hbud : (v + 1) * cb ≤ 4 * W_blue + 2 * D - 2) :
    (v = 3 → cb - 1 - W_blue ≤ (D - 3) / 2) ∧
    (v = 4 → 10 * (cb - 1 - W_blue) ≤ 3 * D - 14) ∧
    (v = 5 → 6 * (cb - 1 - W_blue) ≤ D - 8) ∧
    (v = 6 → 14 * (cb - 1 - W_blue) ≤ D - 18) ∧
    (7 ≤ v → cb - 1 - W_blue = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hv3; subst hv3; omega
  · intro hv4; subst hv4; omega
  · intro hv5; subst hv5; omega
  · intro hv6; subst hv6; omega
  · intro hv7
    have h8 : 8 * cb ≤ (v + 1) * cb := Nat.mul_le_mul_right cb (by omega)
    omega

/-- When `3 ≤ W` and `D * W ≤ 2 * e_const`, the sum `e3 + e4 + e5 + e6 + W ≤ e_const + 1`. -/
lemma chit_no2T_err_sum_W3 {D W e_const e3 e4 e5 e6 : ℕ}
    (hD : 4 ≤ D) (hW3 : 3 ≤ W) (hec : D * W ≤ 2 * e_const)
    (he3 : e3 ≤ (D - 3) / 2) (he4 : 10 * e4 ≤ 3 * D - 14)
    (he5 : 6 * e5 ≤ D - 8) (he6 : 14 * e6 ≤ D - 18) :
    e3 + e4 + e5 + e6 + W ≤ e_const + 1 := by
  by_cases hD18 : D < 18
  · interval_cases D <;> omega
  · have h1 : 210 * e3 ≤ 105 * D - 315 := by omega
    have h2 : 210 * e4 ≤ 63 * D - 294 := by omega
    have h3 : 210 * e5 ≤ 35 * D - 280 := by omega
    have h4 : 210 * e6 ≤ 15 * D - 270 := by omega
    have h6 : 218 * D - 1159 + 420 * W ≤ 105 * (D * W) + 210 := by
      have hge : 1159 ≤ 218 * D := by omega
      zify [hge]
      nlinarith
    omega

/-- When `W = 2` (`D ≤ e_const`), `e3 + e4 + e5 + e6 + 1 ≤ D` holds whenever `e3 = 0`, `e6 = 0`,
or `8 * e3 ≤ 3 * D - 28`. -/
lemma chit_no2T_err_sum_W2_drop {D e3 e4 e5 e6 : ℕ}
    (hD : 4 ≤ D)
    (he3 : e3 ≤ (D - 3) / 2) (he4 : 10 * e4 ≤ 3 * D - 14)
    (he5 : 6 * e5 ≤ D - 8) (he6 : 14 * e6 ≤ D - 18) :
    (0 + e4 + e5 + e6 + 1 ≤ D) ∧
    (e3 + e4 + e5 + 0 + 1 ≤ D) ∧
    (8 * e3 ≤ 3 * D - 28 → e3 + e4 + e5 + e6 + 1 ≤ D) := by
  refine ⟨?_, ?_, ?_⟩
  · by_cases hD8 : D < 8
    · interval_cases D <;> omega
    · have h1 : 210 * e4 ≤ 63 * D - 294 := by omega
      have h2 : 210 * e5 ≤ 35 * D - 280 := by omega
      have h3 : 210 * e6 ≤ 15 * D := by omega
      omega
  · by_cases hD8 : D < 8
    · interval_cases D <;> omega
    · have h1 : 210 * e3 ≤ 105 * D - 315 := by omega
      have h2 : 210 * e4 ≤ 63 * D - 294 := by omega
      have h3 : 210 * e5 ≤ 35 * D - 280 := by omega
      omega
  · intro he3'
    by_cases hD18 : D < 18
    · interval_cases D <;> omega
    · have h1 : 840 * e3 ≤ 315 * D - 2940 := by omega
      have h2 : 840 * e4 ≤ 252 * D - 1176 := by omega
      have h3 : 840 * e5 ≤ 140 * D - 1120 := by omega
      have h4 : 840 * e6 ≤ 60 * D - 1080 := by omega
      omega

end Erdos561
