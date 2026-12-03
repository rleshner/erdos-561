module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Erdos561

/-- Downward peel combiner closing `LF ≤ G_e` when `A_pos + WD + W ≤ Δ + e_const + S_peel`. -/
lemma chit_step3_close_nat {LF Slo Smid WD W Δ e_const S_peel H_e G_e h_min D A_pos : ℕ}
    (hmin2 : 2 ≤ h_min) (hmin_le : h_min ≤ D - 1)
    (hLF : LF = Slo + Smid + WD + W)
    (hlo : Slo + S_peel ≤ (h_min - 1) * Δ + H_e)
    (hmid : Smid ≤ (D - h_min) * Δ + A_pos)
    (hclose : A_pos + WD + W ≤ Δ + e_const + S_peel)
    (hGe : D * Δ + e_const + H_e ≤ G_e) :
    LF ≤ G_e := by
  have hDsplit : (h_min - 1) * Δ + (D - h_min) * Δ + Δ = D * Δ := by
    rw [← Nat.add_mul, ← Nat.add_one_mul, show h_min - 1 + (D - h_min) + 1 = D by omega]
  linarith only [hLF, hlo, hmid, hclose, hGe, hDsplit]

/-- When `(v + 1) * cb ≤ 2 * w₁ + D - 1` (`v ≥ 3`, `D ≤ 2 * w₁`), `cb ≤ w₁ - 1` and
`4 * cb ≤ 2 * w₁ + D - 1`. -/
lemma chit_small_cb_ub {D v cb w₁ : ℕ}
    (hv : 3 ≤ v) (hw₁D : D ≤ 2 * w₁)
    (hbud : (v + 1) * cb ≤ 2 * w₁ + D - 1) :
    4 * cb ≤ 2 * w₁ + D - 1 ∧ cb ≤ w₁ - 1 := by
  have h4cb : 4 * cb ≤ (v + 1) * cb := Nat.mul_le_mul_right cb (by omega)
  omega

end Erdos561
