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

end Erdos561
