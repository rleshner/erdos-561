module

public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Nat.Log

public section

namespace Erdos561

/-- `T₄ ≠ ∅` is impossible in the open `f₃ = (3,1)` branch. -/
lemma open_A1 {w b s t x2 x3 y2 y3 B e0 z2 z3 ktri S4 Z4 Y4 T4c f2 f3 fM : ℕ}
    (h3b : 3 * b + 1 ≤ 2 * w) (hx3 : x3 ≤ x2)
    (hy2q : 3 * y2 ≤ 2 * w + 1 + b) (hwx3y2 : w + 2 ≤ x3 + y2) (hY4 : Y4 ≤ S4 + Z4)
    (hZ : 2 * (t - w + x2 - 1) + (y3 - z3) + S4 ≤ 2 * z2 + 1 + (b - 2 * (x2 - 1)))
    (hfM : fM + s + x2 + 1 ≤ y2)
    (hacc1 : 2 * (s + t - 1) + (y2 - (z2 - min (s - 1) z2)) + (y3 - z3) + S4 + 2 * ktri ≤
      2 * w + 1 + 2 * (e0 + z2))
    (hfs : e0 + 2 * z2 + z3 + Z4 + B + w + 1 + T4c < s + t + f2 + f3 + fM + Y4)
    (hf2 : f2 + w + 1 ≤ t + x2) (hf3 : f3 ≤ z3) (ht : w + 1 ≤ t) (hx2 : 1 ≤ x2) (hs1 : 1 ≤ s)
    (hT4c : w + 1 ≤ T4c + s) : False := by
  have h3 : (t - w + x2 - 1) + w + 1 = t + x2 := by omega
  have hst : (s + t - 1) + 1 = s + t := by omega
  have hbb : (b - 2 * (x2 - 1)) + 2 * x2 = b + 2 ∨ (b - 2 * (x2 - 1) = 0 ∧ b + 2 ≤ 2 * x2) := by omega
  generalize t - w + x2 - 1 = TT at hZ h3
  generalize s + t - 1 = ST at hacc1 hst
  generalize y3 - z3 = U3 at hZ hacc1
  generalize y2 - (z2 - min (s - 1) z2) = U2 at hacc1
  generalize b - 2 * (x2 - 1) = BB at hZ hbb
  rcases hbb with hbb | ⟨hbb, hbb'⟩
  · linarith only [h3b, hx3, hy2q, hwx3y2, hY4, hZ, hfM, hacc1, hfs, hf2, hf3, h3, hst, hT4c, hbb]
  · linarith only [hy2q, hY4, hZ, hfM, hacc1, hfs, hf2, hf3, h3, hst, hT4c, hbb, hbb']

/-- `t + 1 < x₂ + y₂` is impossible in the open `f₃ = (3,1)` branch. -/
lemma open_A2 {w b s t x2 y2 y3 y4 B e0 z2 z3 ktri S4 Z4 Y4 T4c f2 f3 fM : ℕ}
    (hy2q : 3 * y2 ≤ 2 * w + 1 + b) (hy32 : y3 ≤ y2) (hy43 : y4 ≤ y3)
    (hY4 : Y4 ≤ S4 + Z4) (hY4T : 5 * Y4 ≤ 12 * T4c)
    (hZ : 2 * (t - w + x2 - 1) + (y3 - z3) + S4 ≤ 2 * z2 + 1 + (b - 2 * (x2 - 1)))
    (hfM : fM + s + x2 + 1 ≤ y2)
    (hacc1 : 2 * (s + t - 1) + (y2 - (z2 - min (s - 1) z2)) + (y3 - z3) + S4 + 2 * ktri ≤
      2 * w + 1 + 2 * (e0 + z2))
    (hfs : e0 + 2 * z2 + z3 + Z4 + B + w + 1 + T4c < s + t + f2 + f3 + fM + Y4)
    (hsZ : s - 1 ≤ z2) (hf2 : f2 + w + 1 ≤ t + x2) (hf3 : f3 ≤ z3)
    (hwsy4 : w + 2 ≤ s + y4) (hb : b < 2 * (s - 1)) (ht : w + 1 ≤ t) (hx2 : 1 ≤ x2)
    (hneg : t + 1 < x2 + y2) : False := by
  have hb' : b + 3 ≤ 2 * s := by omega
  have h1 : y2 + s ≤ (y2 - (z2 - min (s - 1) z2)) + z2 + 1 := by rw [min_eq_left hsZ]; omega
  have h3 : (t - w + x2 - 1) + w + 1 = t + x2 := by omega
  have hst : (s + t - 1) + 1 = s + t := by omega
  have hbb : (b - 2 * (x2 - 1)) + 2 * x2 = b + 2 ∨ (b - 2 * (x2 - 1) = 0 ∧ b + 2 ≤ 2 * x2) := by omega
  generalize t - w + x2 - 1 = TT at hZ h3
  generalize s + t - 1 = ST at hacc1 hst
  generalize y3 - z3 = U3 at hZ hacc1
  generalize y2 - (z2 - min (s - 1) z2) = U2 at hacc1 h1
  generalize b - 2 * (x2 - 1) = BB at hZ hbb
  rcases hbb with hbb | ⟨hbb, hbb'⟩
  · linarith only [hy2q, hY4, hY4T, hZ, hfM, hacc1, hfs, hf2, hf3, hb', h1, h3, hst, ht, hneg, hbb]
  · linarith only [hy2q, hy32, hy43, hY4, hY4T, hZ, hfM, hacc1, hfs, hf2, hf3, hwsy4, hb', h1, h3,
      hst, hneg, hbb, hbb']

/-- `t + 1 < s + y₄` is impossible in the open `f₃ = (3,1)` branch. -/
lemma open_A3 {w b s t x2 x3 y2 y3 y4 B e0 z2 z3 ktri S4 Z4 Y4 T4c f2 f3 fM : ℕ}
    (hx3 : x3 ≤ x2) (hsEa : s + x2 + x3 ≤ w) (hy4q : 5 * y4 ≤ 2 * w + 1 + b)
    (hy43 : y4 ≤ y3) (hY4 : Y4 ≤ S4 + Z4) (hfM : fM + s + x2 + 1 ≤ y2)
    (hacc3 : s + t - 1 + 2 * (y2 - (z2 - min (s - 1) z2)) + (y3 - z3) + S4 + ktri ≤
      2 * w + 1 + e0 + z2)
    (hfs : e0 + 2 * z2 + z3 + Z4 + B + w + 1 + T4c < s + t + f2 + f3 + fM + Y4)
    (hf2 : f2 + w + 1 ≤ t + x2) (hf3t : f3 + w + 1 ≤ x3 + t)
    (hb : b < 2 * (s - 1)) (hsZ : s - 1 ≤ z2) (ht : w + 1 ≤ t)
    (hneg : t + 1 < s + y4) : False := by
  have hb' : b + 3 ≤ 2 * s := by omega
  have h1 : y2 + s ≤ (y2 - (z2 - min (s - 1) z2)) + z2 + 1 := by rw [min_eq_left hsZ]; omega
  have h2 : y3 ≤ (y3 - z3) + z3 := by omega
  have hst : (s + t - 1) + 1 = s + t := by omega
  generalize s + t - 1 = ST at hacc3 hst
  generalize y3 - z3 = U3 at hacc3 h2
  generalize y2 - (z2 - min (s - 1) z2) = U2 at hacc3 h1
  linarith only [hx3, hsEa, hy4q, hy43, hY4, hfM, hacc3, hfs, hf2, hf3t, hb', h1, h2, hst, ht, hneg]

/-- Top-`τ` payment for the unique `M₂` layer `hs` (slice `(hs - 1, 2)`, pair `(hs - 2, 1)`):
`f + (log₂(hs - 1) + 1) ≤ τ + B`. -/
lemma open_A4 {w b s y2 B f hs xU tau : ℕ}
    (h3b : 3 * b + 1 ≤ 2 * w) (hB2 : 2 ≤ B) (hy2q : 3 * y2 ≤ 2 * w + 1 + b) (hb : b < 2 * (s - 1))
    (hhs : 4 ≤ hs) (hxU : 1 ≤ xU) (hf1 : 1 ≤ f) (hf : f + w + 1 ≤ xU + y2)
    (hP : (hs - 2) * xU + s ≤ w)
    (hcap : y2 ≤ (2 * w + 1 - (xU - 1) + (b - (xU - 1))) / 3 + tau) :
    f + (Nat.log 2 (hs - 1) + 1) ≤ tau + B := by
  have hb' : b + 3 ≤ 2 * s := by omega
  have hP2 : 2 * xU ≤ (hs - 2) * xU := Nat.mul_le_mul_right xU (by omega)
  have hxw : xU ≤ w := by linarith only [hP, hP2]
  set c3 := (2 * w + 1 - (xU - 1) + (b - (xU - 1))) / 3 with hc3_def
  have hc3 : 3 * c3 ≤ 2 * w + 1 - (xU - 1) + (b - (xU - 1)) := by
    rw [hc3_def, mul_comm]; exact Nat.div_mul_le_self _ 3
  have hnum : 3 * c3 + 2 * xU ≤ 2 * w + 3 + b ∨ (b + 2 ≤ xU ∧ 3 * c3 + xU ≤ 2 * w + 2) := by omega
  clear_value c3
  by_cases h8 : 8 ≤ hs
  · have hP6 : 6 * xU ≤ (hs - 2) * xU := Nat.mul_le_mul_right xU (by omega)
    exfalso
    linarith only [h3b, hy2q, hb', hf1, hf, hP, hP6]
  by_cases h4 : hs = 4
  · subst h4
    have hlog : Nat.log 2 3 < 2 := Nat.log_lt_of_lt_pow (by norm_num) (by norm_num)
    have hP4 : (4 - 2) * xU = 2 * xU := rfl
    rw [hP4] at hP
    rcases hnum with hn | ⟨hn1, hn2⟩
    · linarith only [h3b, hB2, hy2q, hb', hf1, hf, hP, hcap, hn, hlog]
    · linarith only [h3b, hB2, hy2q, hb', hf1, hf, hP, hcap, hn1, hn2, hlog]
  · have hlog : Nat.log 2 (hs - 1) < 3 := Nat.log_lt_of_lt_pow (by omega) (by
      have : hs - 1 < 8 := by omega
      simpa using this)
    have hP3 : 3 * xU ≤ (hs - 2) * xU := Nat.mul_le_mul_right xU (by omega)
    rcases hnum with hn | ⟨hn1, hn2⟩
    · linarith only [h3b, hB2, hy2q, hb', hf1, hf, hP, hP3, hcap, hn, hlog]
    · linarith only [h3b, hB2, hy2q, hb', hf1, hf, hP, hP3, hcap, hn1, hn2, hlog]

end Erdos561
