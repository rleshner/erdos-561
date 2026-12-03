module

public import Erdos561.Gap2.Core.Gap2LPDual

@[expose] public section

open Finset

namespace Erdos561

/-! ### 0. Shared Interval & `gap2Q` Helpers -/

private lemma a2iii_q2_add_q10_le_w {D w bstar : ℕ} (hD : 11 ≤ D) (hw : D + 1 ≤ w)
    (hb : 3 * bstar ≤ D - 1) : gap2Q w bstar 2 + gap2Q w bstar 10 ≤ w := by
  have h2 := gap2Q_mul_le w bstar 2
  have h10 := gap2Q_mul_le w bstar 10
  omega

private lemma a2iii_q2_add_q5_le_w_of_bstar1 {w bstar : ℕ} (hb : bstar ≤ 1) :
    gap2Q w bstar 2 + gap2Q w bstar 5 ≤ w + 1 := by
  have h2 := gap2Q_mul_le w bstar 2
  have h5 := gap2Q_mul_le w bstar 5
  omega

private lemma a2iii_q3_add_q3_le_w_of_bstar1 {w bstar : ℕ} (hb : bstar ≤ 1) :
    gap2Q w bstar 3 + gap2Q w bstar 3 ≤ w + 1 := by
  have h3 := gap2Q_mul_le w bstar 3
  omega

private lemma a2iii_q2_lower (w bstar : ℕ) : 2 * w + 1 + bstar ≤ 3 * gap2Q w bstar 2 + 2 := by
  unfold gap2Q; omega

private lemma a2iii_x2_le_q2 {w bstar s x2 : ℕ} (hs : x2 ≤ s) (hfit : 2 * s + x2 ≤ 2 * w + 1) :
    x2 ≤ gap2Q w bstar 2 := by
  have := a2iii_q2_lower w bstar; omega

private lemma a2iii_q3_add_q4_le {w bstar : ℕ} (hw : 6 ≤ w) :
    gap2Q w bstar 3 + gap2Q w bstar 4 ≤ gap2Q w bstar 2 + gap2Q w bstar 5 := by
  unfold gap2Q; omega

private lemma a2iii_sum_Icc_le_neg_card {a b : ℕ} {f : ℕ → ℤ}
    (hf : ∀ h ∈ Finset.Icc a b, f h ≤ -1) :
    ∑ h ∈ Finset.Icc a b, f h ≤ -((Finset.Icc a b).card : ℤ) := by
  calc ∑ h ∈ Finset.Icc a b, f h ≤ ∑ _h ∈ Finset.Icc a b, (-1 : ℤ) := Finset.sum_le_sum hf
    _ = -((Finset.Icc a b).card : ℤ) := by simp

private lemma a2iii_Icc_4_split {D : ℕ} (hD6 : 6 ≤ D) :
    Finset.Icc 4 (D - 1) = insert 4 (insert 5 (Finset.Icc 6 (D - 1))) := by
  ext h; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

private lemma a2iii_Icc_1_D_split {D : ℕ} (hD : 5 ≤ D) (f : ℕ → ℤ) :
    ∑ h ∈ Finset.Icc 1 D, f h =
      f 1 + f 2 + f 3 + (∑ h ∈ Finset.Icc 4 (D - 1), f h) + f D := by
  have h1 : Finset.Icc 1 D = insert 1 (insert 2 (insert 3 (insert D (Finset.Icc 4 (D - 1))))) := by
    ext h; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [h1, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
    Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega)]
  ring

private lemma a2iii_sum_Icc_4_split {D : ℕ} (hD : 5 ≤ D) (f : ℕ → ℤ)
    (h11 : ∀ h ∈ Finset.Icc 11 (D - 1), f h ≤ -1) :
    ∑ h ∈ Finset.Icc 4 (D - 1), f h ≤
      (∑ h ∈ Finset.Icc 4 (min (D - 1) 10), f h) - ((D - 11 : ℕ) : ℤ) := by
  by_cases hD11 : D ≤ 11
  · have hmin : min (D - 1) 10 = D - 1 := Nat.min_eq_left (by omega)
    rw [hmin, show D - 11 = 0 by omega]; simp
  · have hU : Finset.Icc 4 (D - 1) = Finset.Icc 4 10 ∪ Finset.Icc 11 (D - 1) := by
      ext h; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdj : Disjoint (Finset.Icc 4 10) (Finset.Icc 11 (D - 1)) := by
      rw [Finset.disjoint_left]; intro h h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    have hmin : min (D - 1) 10 = 10 := Nat.min_eq_right (by omega)
    rw [hmin, hU, Finset.sum_union hdj]
    have ht := a2iii_sum_Icc_le_neg_card h11
    have hcard : (Finset.Icc 11 (D - 1)).card = D - 11 := by rw [Nat.card_Icc]; omega
    rw [hcard] at ht; linarith

private lemma a2iii_sum_Icc_4_10_bound {D : ℕ} (hD : 5 ≤ D) (f : ℕ → ℤ)
    (e4 e5 e6 e7 e8 e9 e10 : ℤ)
    (h4 : 4 ≤ D - 1 → f 4 ≤ e4) (h5 : 5 ≤ D - 1 → f 5 ≤ e5)
    (h6 : 6 ≤ D - 1 → f 6 ≤ e6) (h7 : 7 ≤ D - 1 → f 7 ≤ e7)
    (h8 : 8 ≤ D - 1 → f 8 ≤ e8) (h9 : 9 ≤ D - 1 → f 9 ≤ e9)
    (h10 : 10 ≤ D - 1 → f 10 ≤ e10) :
    ∑ h ∈ Finset.Icc 4 (min (D - 1) 10), f h ≤
      e4 + (if 6 ≤ D then e5 else 0) + (if 7 ≤ D then e6 else 0) +
      (if 8 ≤ D then e7 else 0) + (if 9 ≤ D then e8 else 0) +
      (if 10 ≤ D then e9 else 0) + (if 11 ≤ D then e10 else 0) := by
  have hle : min (D - 1) 10 = 4 ∨ min (D - 1) 10 = 5 ∨ min (D - 1) 10 = 6 ∨
      min (D - 1) 10 = 7 ∨ min (D - 1) 10 = 8 ∨ min (D - 1) 10 = 9 ∨ min (D - 1) 10 = 10 := by omega
  rcases hle with hm | hm | hm | hm | hm | hm | hm <;> rw [hm]
  · have hD5 : D = 5 := by omega
    subst hD5; simp only [Finset.Icc_self, Finset.sum_singleton]
    have := h4 (by omega); simp; linarith
  · have hD6 : D = 6 := by omega
    subst hD6; rw [show Finset.Icc 4 5 = {4, 5} by decide]
    simp only [Finset.sum_insert (by decide : (4 : ℕ) ∉ ({5} : Finset ℕ)), Finset.sum_singleton]
    have := h4 (by omega); have := h5 (by omega); simp; linarith
  · have hD7 : D = 7 := by omega
    subst hD7; rw [show Finset.Icc 4 6 = {4, 5, 6} by decide]
    simp only [Finset.sum_insert (by decide : (4 : ℕ) ∉ ({5, 6} : Finset ℕ)),
      Finset.sum_insert (by decide : (5 : ℕ) ∉ ({6} : Finset ℕ)), Finset.sum_singleton]
    have := h4 (by omega); have := h5 (by omega); have := h6 (by omega); simp; linarith
  · have hD8 : D = 8 := by omega
    subst hD8; rw [show Finset.Icc 4 7 = {4, 5, 6, 7} by decide]
    simp only [Finset.sum_insert (by decide : (4 : ℕ) ∉ ({5, 6, 7} : Finset ℕ)),
      Finset.sum_insert (by decide : (5 : ℕ) ∉ ({6, 7} : Finset ℕ)),
      Finset.sum_insert (by decide : (6 : ℕ) ∉ ({7} : Finset ℕ)), Finset.sum_singleton]
    have := h4 (by omega); have := h5 (by omega); have := h6 (by omega); have := h7 (by omega); simp; linarith
  · have hD9 : D = 9 := by omega
    subst hD9; rw [show Finset.Icc 4 8 = {4, 5, 6, 7, 8} by decide]
    simp only [Finset.sum_insert (by decide : (4 : ℕ) ∉ ({5, 6, 7, 8} : Finset ℕ)),
      Finset.sum_insert (by decide : (5 : ℕ) ∉ ({6, 7, 8} : Finset ℕ)),
      Finset.sum_insert (by decide : (6 : ℕ) ∉ ({7, 8} : Finset ℕ)),
      Finset.sum_insert (by decide : (7 : ℕ) ∉ ({8} : Finset ℕ)), Finset.sum_singleton]
    have := h4 (by omega); have := h5 (by omega); have := h6 (by omega); have := h7 (by omega); have := h8 (by omega)
    simp; linarith
  · have hD10 : D = 10 := by omega
    subst hD10; rw [show Finset.Icc 4 9 = {4, 5, 6, 7, 8, 9} by decide]
    simp only [Finset.sum_insert (by decide : (4 : ℕ) ∉ ({5, 6, 7, 8, 9} : Finset ℕ)),
      Finset.sum_insert (by decide : (5 : ℕ) ∉ ({6, 7, 8, 9} : Finset ℕ)),
      Finset.sum_insert (by decide : (6 : ℕ) ∉ ({7, 8, 9} : Finset ℕ)),
      Finset.sum_insert (by decide : (7 : ℕ) ∉ ({8, 9} : Finset ℕ)),
      Finset.sum_insert (by decide : (8 : ℕ) ∉ ({9} : Finset ℕ)), Finset.sum_singleton]
    have := h4 (by omega); have := h5 (by omega); have := h6 (by omega); have := h7 (by omega)
    have := h8 (by omega); have := h9 (by omega); simp; linarith
  · have hD11 : 11 ≤ D := by omega
    rw [show Finset.Icc 4 10 = {4, 5, 6, 7, 8, 9, 10} by decide]
    simp only [Finset.sum_insert (by decide : (4 : ℕ) ∉ ({5, 6, 7, 8, 9, 10} : Finset ℕ)),
      Finset.sum_insert (by decide : (5 : ℕ) ∉ ({6, 7, 8, 9, 10} : Finset ℕ)),
      Finset.sum_insert (by decide : (6 : ℕ) ∉ ({7, 8, 9, 10} : Finset ℕ)),
      Finset.sum_insert (by decide : (7 : ℕ) ∉ ({8, 9, 10} : Finset ℕ)),
      Finset.sum_insert (by decide : (8 : ℕ) ∉ ({9, 10} : Finset ℕ)),
      Finset.sum_insert (by decide : (9 : ℕ) ∉ ({10} : Finset ℕ)), Finset.sum_singleton]
    have := h4 (by omega); have := h5 (by omega); have := h6 (by omega); have := h7 (by omega)
    have := h8 (by omega); have := h9 (by omega); have := h10 (by omega)
    simp only [show 6 ≤ D by omega, show 7 ≤ D by omega, show 8 ≤ D by omega,
      show 9 ≤ D by omega, show 10 ≤ D by omega, hD11, ↓reduceIte]
    linarith

private lemma a2iii_tail_6_10_le_one {D w bstar : ℕ} (hD : 11 ≤ D) (hw : D + 1 ≤ w)
    (hb : 3 * bstar ≤ D - 1) :
    let e6 : ℤ := ((gap2Q w bstar 2 + gap2Q w bstar 5 - 1 - w : ℕ) : ℤ)
    let e7 : ℤ := ((gap2Q w bstar 2 + gap2Q w bstar 6 - 1 - w : ℕ) : ℤ)
    let e8 : ℤ := ((gap2Q w bstar 2 + gap2Q w bstar 7 - 1 - w : ℕ) : ℤ)
    let e9 : ℤ := ((gap2Q w bstar 2 + gap2Q w bstar 8 - 1 - w : ℕ) : ℤ)
    let e10 : ℤ := ((gap2Q w bstar 2 + gap2Q w bstar 9 - 1 - w : ℕ) : ℤ)
    e6 + e7 + e8 + e9 + e10 - ((D - 11 : ℕ) : ℤ) ≤ 1 ∧
      5 * (e6 + e7 + e8 + e9 + e10 - ((D - 11 : ℕ) : ℤ)) ≤ -9 * (bstar : ℤ) + 55 := by
  intro e6 e7 e8 e9 e10
  have h2 := gap2Q_mul_le w bstar 2
  have h5 := gap2Q_mul_le w bstar 5
  have h6 := gap2Q_mul_le w bstar 6
  have h7 := gap2Q_mul_le w bstar 7
  have h8 := gap2Q_mul_le w bstar 8
  have h9 := gap2Q_mul_le w bstar 9
  have he6 : 2 * e6 ≤ (bstar : ℤ) + 1 := by dsimp only [e6]; omega
  have he7 : 21 * e7 ≤ 7 * (bstar : ℤ) := by dsimp only [e7]; omega
  have he8 : 24 * e8 ≤ 5 * (bstar : ℤ) := by dsimp only [e8]; omega
  have he9 : 9 * e9 ≤ (bstar : ℤ) := by dsimp only [e9]; omega
  have he10 : 30 * e10 ≤ (bstar : ℤ) := by dsimp only [e10]; omega
  have hD_b : (3 : ℤ) * bstar - 10 ≤ ((D - 11 : ℕ) : ℤ) := by omega
  refine ⟨?_, by omega⟩
  by_cases hb4 : bstar ≤ 4
  · have hz : e7 = 0 ∧ e8 = 0 ∧ e9 = 0 ∧ e10 = 0 := by dsimp only [e7, e8, e9, e10]; omega
    omega
  · by_cases hb7 : bstar ≤ 7
    · have hz : e8 = 0 ∧ e9 = 0 ∧ e10 = 0 := by dsimp only [e8, e9, e10]; omega
      omega
    · omega

/-! ### 1. Subcase III.1 (`k_min ≥ 2`): `Ma ≤ 2` and `D - 1 ≤ x_2` -/

theorem gap2_a2iii_sub1_Ma_le_two {D w s x2 Ma : ℕ}
    (hD : 5 ≤ D) (hMa1 : 1 ≤ Ma) (hs : x2 ≤ s) (hsw : s ≤ w)
    (hfit : 2 * s + x2 ≤ 2 * w + 1)
    (htight : (s - x2) + Ma * (w - s) + D ≤ w + 1) :
    Ma ≤ 2 ∧ D - 1 ≤ x2 ∧ 3 * x2 ≤ 2 * w + 1 ∧ (Ma = 2 → w - s + D ≤ x2 + 1) := by
  have h3x : 3 * x2 ≤ 2 * w + 1 := by omega
  have hMa2 : Ma ≤ 2 := by
    by_contra hgt
    have h3 : 3 ≤ Ma := by omega
    have hmul : 3 * (w - s) ≤ Ma * (w - s) := Nat.mul_le_mul_right (w - s) h3
    omega
  have hx2D : D - 1 ≤ x2 := by
    have h1 : 1 * (w - s) ≤ Ma * (w - s) := Nat.mul_le_mul_right (w - s) hMa1
    omega
  refine ⟨hMa2, hx2D, h3x, fun h2 => ?_⟩
  subst h2; omega

/-! ### 2. Subcase III.1 when `y_2 > q_2` -/

set_option maxHeartbeats 400000 in
private lemma gap2_a2iii_sub1_ygt_core {D w bstar x2 s mb q2 q3 q4 q6 : ℕ}
    (hD : 5 ≤ D) (hw : D + 1 ≤ w) (hb : 3 * bstar ≤ D - 1)
    (hq2 : 3 * q2 ≤ 2 * w + 1 + bstar) (hq2_lo : 2 * w + 1 + bstar ≤ 3 * q2 + 2)
    (hq3 : 4 * q3 ≤ 2 * w + 1 + bstar) (hq4 : 5 * q4 ≤ 2 * w + 1 + bstar)
    (hq6 : 7 * q6 ≤ 2 * w + 1 + bstar)
    (hx2D : D - 1 ≤ x2) (hs : x2 ≤ s) (hsw : s ≤ w) (hfit : 2 * s + x2 ≤ 2 * w + 1)
    (hmb : 3 * mb ≤ 3 * w - q2)
    (d1 d2 d3 b4 b5 bD tail : ℤ)
    (hd1 : d1 ≤ -1)
    (hd2 : d2 ≤ (mb : ℤ) - w ∨ d2 ≤ (q2 : ℤ) - w)
    (hd3 : d3 ≤ (mb : ℤ) - w ∨ d3 ≤ (q2 : ℤ) - w ∨ (x2 + q2 + 1 ≤ w ∧ d3 ≤ -1) ∨
      (w - s + D ≤ x2 + 1 ∧ d3 ≤ (w : ℤ) - s + 1 - x2))
    (hb4 : b4 ≤ -1 ∨ b4 ≤ (x2 : ℤ) + q3 - 1 - w)
    (hb5 : b5 ≤ -1 ∨ b5 ≤ (x2 : ℤ) + q4 - 1 - w ∨ b5 ≤ (q3 : ℤ) + q3 - 1 - w)
    (hbD : (bstar ≤ 1 ∧ (bD ≤ -1 ∨ bD ≤ (x2 : ℤ) + q4 - 1 - w ∨ bD ≤ (q3 : ℤ) + q3 - 1 - w)) ∨
      (8 ≤ D ∧ (bD ≤ -1 ∨ bD ≤ (q3 : ℤ) + q6 - 1 - w)))
    (htail : (bstar ≤ 1 ∧ (tail ≤ 0 ∨ (D = 5 ∧ b5 = -1 ∧ tail = 1))) ∨
      (8 ≤ D ∧ tail ≤ 1 ∧ 5 * tail ≤ -9 * (bstar : ℤ) + 55)) :
    d1 + d2 + d3 + b4 + b5 + tail + bD ≤ 0 := by
  have hD' : (5 : ℤ) ≤ D := by exact_mod_cast hD
  have hw' : (D : ℤ) + 1 ≤ w := by exact_mod_cast hw
  have hb' : 3 * (bstar : ℤ) ≤ (D : ℤ) - 1 := by
    have h1' : (3 * bstar : ℤ) ≤ ((D - 1 : ℕ) : ℤ) := by exact_mod_cast hb
    rw [Nat.cast_sub (by omega : 1 ≤ D)] at h1'; push_cast at h1'; linarith
  have hq2' : 3 * (q2 : ℤ) ≤ 2 * w + 1 + bstar := by exact_mod_cast hq2
  have hq2_lo' : 2 * (w : ℤ) + 1 + bstar ≤ 3 * q2 + 2 := by exact_mod_cast hq2_lo
  have hq3' : 4 * (q3 : ℤ) ≤ 2 * w + 1 + bstar := by exact_mod_cast hq3
  have hq4' : 5 * (q4 : ℤ) ≤ 2 * w + 1 + bstar := by exact_mod_cast hq4
  have hq6' : 7 * (q6 : ℤ) ≤ 2 * w + 1 + bstar := by exact_mod_cast hq6
  have hx2D' : (D : ℤ) - 1 ≤ x2 := by
    have h1' : ((D - 1 : ℕ) : ℤ) ≤ x2 := by exact_mod_cast hx2D
    rw [Nat.cast_sub (by omega : 1 ≤ D)] at h1'; push_cast at h1'; linarith
  have hs' : (x2 : ℤ) ≤ s := by exact_mod_cast hs
  have hsw' : (s : ℤ) ≤ w := by exact_mod_cast hsw
  have hfit' : 2 * (s : ℤ) + x2 ≤ 2 * w + 1 := by exact_mod_cast hfit
  have hmb' : 3 * (mb : ℤ) ≤ 3 * w - q2 := by
    have hq2w : q2 ≤ 3 * w := by omega
    have h1' : (3 * mb : ℤ) ≤ ((3 * w - q2 : ℕ) : ℤ) := by exact_mod_cast hmb
    push_cast [Nat.cast_sub hq2w] at h1'; linarith
  have hb_nn : (0 : ℤ) ≤ bstar := Nat.cast_nonneg _
  have hd2' : 3 * d2 ≤ -(q2 : ℤ) + 1 := by
    rcases hd2 with h | h <;> linarith
  have hd3' : 3 * d3 ≤ -(q2 : ℤ) + 1 ∨ ((x2 : ℤ) + q2 + 1 ≤ w ∧ d3 ≤ -1) ∨
      ((w : ℤ) - s + D ≤ x2 + 1 ∧ d3 ≤ (w : ℤ) - s + 1 - x2) := by
    rcases hd3 with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl ⟨by exact_mod_cast h1, h2⟩)
    · exact Or.inr (Or.inr ⟨by
        have h1' : ((w - s + D : ℕ) : ℤ) ≤ ((x2 + 1 : ℕ) : ℤ) := by exact_mod_cast h1
        push_cast [Nat.cast_sub hsw] at h1'; linarith, h2⟩)
  have hbD' : ((bstar : ℤ) ≤ 1 ∧ (bD ≤ -1 ∨ bD ≤ (x2 : ℤ) + q4 - 1 - w ∨ bD ≤ (q3 : ℤ) + q3 - 1 - w)) ∨
      ((8 : ℤ) ≤ D ∧ (bD ≤ -1 ∨ bD ≤ (q3 : ℤ) + q6 - 1 - w)) := by
    rcases hbD with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by exact_mod_cast h1, h2⟩
    · exact Or.inr ⟨by exact_mod_cast h1, h2⟩
  have htail' : ((bstar : ℤ) ≤ 1 ∧ (tail ≤ 0 ∨ (b5 = -1 ∧ tail = 1))) ∨
      ((8 : ℤ) ≤ D ∧ tail ≤ 1 ∧ 5 * tail ≤ -9 * (bstar : ℤ) + 55) := by
    rcases htail with ⟨h1, h2 | ⟨_, h2a, h2b⟩⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨by exact_mod_cast h1, Or.inl h2⟩
    · exact Or.inl ⟨by exact_mod_cast h1, Or.inr ⟨h2a, h2b⟩⟩
    · exact Or.inr ⟨by exact_mod_cast h1, h2, h3⟩
  clear hD hw hb hq2 hq2_lo hq3 hq4 hq6 hx2D hs hsw hfit hmb hd2 hd3 hbD htail
  rcases htail' with ⟨hb1, ht0 | ⟨hb5e, ht1⟩⟩ | ⟨hD8, ht1, ht2⟩
  · rcases hbD' with ⟨_, hD_c⟩ | ⟨hD8, hD_c⟩
    · rcases hd3' with h3 | ⟨hxq, h3⟩ | ⟨hws, h3⟩ <;> rcases hb4 with h4 | h4 <;>
        rcases hb5 with h5 | h5 | h5 <;> rcases hD_c with hDv | hDv | hDv <;> linarith
    · rcases hd3' with h3 | ⟨hxq, h3⟩ | ⟨hws, h3⟩ <;> rcases hb4 with h4 | h4 <;>
        rcases hb5 with h5 | h5 | h5 <;> rcases hD_c with hDv | hDv <;> linarith
  · rcases hbD' with ⟨_, hD_c⟩ | ⟨hD8, hD_c⟩
    · rcases hd3' with h3 | ⟨hxq, h3⟩ | ⟨hws, h3⟩ <;> rcases hb4 with h4 | h4 <;>
        rcases hD_c with hDv | hDv | hDv <;> linarith
    · rcases hd3' with h3 | ⟨hxq, h3⟩ | ⟨hws, h3⟩ <;> rcases hb4 with h4 | h4 <;>
        rcases hD_c with hDv | hDv <;> linarith
  · rcases hbD' with ⟨hb1, hD_c⟩ | ⟨_, hD_c⟩
    · rcases hd3' with h3 | ⟨hxq, h3⟩ | ⟨hws, h3⟩ <;> rcases hb4 with h4 | h4 <;>
        rcases hb5 with h5 | h5 | h5 <;> rcases hD_c with hDv | hDv | hDv <;> linarith
    · rcases hd3' with h3 | ⟨hxq, h3⟩ | ⟨hws, h3⟩ <;> rcases hb4 with h4 | h4 <;>
        rcases hb5 with h5 | h5 | h5 <;> rcases hD_c with hDv | hDv <;> linarith

/-- **Case A2-III Subcase III.1 (`y_2 > q_2`)**: handles ALL `D ≥ 5, w ≥ D + 1, 3*b* ≤ D - 1`! -/
theorem gap2_a2iii_sub1_ygt {D w bstar x2 s mb : ℕ}
    (hD : 5 ≤ D) (hw : D + 1 ≤ w) (hb : 3 * bstar ≤ D - 1) (hb7 : D ≤ 7 → bstar ≤ 1)
    (hx2D : D - 1 ≤ x2) (hs : x2 ≤ s) (hsw : s ≤ w) (hfit : 2 * s + x2 ≤ 2 * w + 1)
    (hmb : 3 * mb ≤ 3 * w - gap2Q w bstar 2)
    (δ : ℕ → ℤ)
    (h1 : δ 1 - (w : ℤ) ≤ -1)
    (h2 : δ 2 - (w : ℤ) ≤ (mb : ℤ) - w ∨ δ 2 - (w : ℤ) ≤ (gap2Q w bstar 2 : ℤ) - w)
    (h3 : δ 3 - (w : ℤ) ≤ (mb : ℤ) - w ∨ δ 3 - (w : ℤ) ≤ (gap2Q w bstar 2 : ℤ) - w ∨
      (x2 + gap2Q w bstar 2 + 1 ≤ w ∧ δ 3 - (w : ℤ) ≤ -1) ∨
      (w - s + D ≤ x2 + 1 ∧ δ 3 - (w : ℤ) ≤ (w : ℤ) - s + 1 - x2))
    (hmid : ∀ h ∈ Finset.Icc 4 (D - 1),
      δ h - (w : ℤ) ≤ max (-1 : ℤ)
        (max (((x2 + gap2Q w bstar (h - 1) - 1 : ℕ) : ℤ) - w)
          (if h = 5 then (((gap2Q w bstar 3 + gap2Q w bstar 3 - 1 : ℕ) : ℤ) - w)
           else if h = 6 then (((gap2Q w bstar 3 + gap2Q w bstar 4 - 1 : ℕ) : ℤ) - w)
           else -1)))
    (hD_bd : (bstar ≤ 1 ∧ δ D - (w : ℤ) ≤ max (-1 : ℤ)
        (max (((x2 + gap2Q w bstar (D - 1) - 1 : ℕ) : ℤ) - w)
          (((gap2Q w bstar 3 + gap2Q w bstar 3 - 1 : ℕ) : ℤ) - w))) ∨
      (8 ≤ D ∧ δ D - (w : ℤ) ≤ max (-1 : ℤ)
        (((gap2Q w bstar 3 + gap2Q w bstar (D - 2) - 1 : ℕ) : ℤ) - w))) :
    ∑ h ∈ Finset.Icc 1 D, (δ h - (w : ℤ)) ≤ 0 := by
  have hq2 := gap2Q_mul_le w bstar 2
  have hq2_lo := a2iii_q2_lower w bstar
  have hq3 := gap2Q_mul_le w bstar 3
  have hq4 := gap2Q_mul_le w bstar 4
  have hq5 := gap2Q_mul_le w bstar 5
  have hq6 := gap2Q_mul_le w bstar 6
  have hq7 := gap2Q_mul_le w bstar 7
  have hq8 := gap2Q_mul_le w bstar 8
  have hq9 := gap2Q_mul_le w bstar 9
  have hq3_pos : 1 ≤ gap2Q w bstar 3 := by unfold gap2Q; omega
  have hq34 := a2iii_q3_add_q4_le (bstar := bstar) (by omega : 6 ≤ w)
  have hx2q : x2 ≤ gap2Q w bstar 2 := a2iii_x2_le_q2 hs hfit
  rw [a2iii_Icc_1_D_split hD]
  have h11 : ∀ h ∈ Finset.Icc 11 (D - 1), δ h - (w : ℤ) ≤ -1 := fun h hh => by
    have hh1 := (Finset.mem_Icc.mp hh).1; have hh2 := (Finset.mem_Icc.mp hh).2
    have hD11 : 11 ≤ D := Nat.le_of_lt (Nat.lt_of_le_of_lt hh1 (Nat.lt_of_le_of_lt hh2 (Nat.sub_lt (by omega) (by decide))))
    have hqh : gap2Q w bstar (h - 1) ≤ gap2Q w bstar 10 := gap2Q_anti w bstar (Nat.le_sub_one_of_lt (lt_of_lt_of_le (by decide : 10 < 11) hh1))
    have hq210 := a2iii_q2_add_q10_le_w hD11 hw hb
    have hm := hmid h (Finset.mem_Icc.mpr ⟨le_trans (by decide : 4 ≤ 11) hh1, hh2⟩)
    clear hmid hD_bd h1 h2 h3
    refine le_trans hm (max_le le_rfl (max_le (by omega) ?_))
    split_ifs <;> omega
  have htail := a2iii_sum_Icc_4_split hD (fun h => δ h - (w : ℤ)) h11
  set e6 : ℤ := ((gap2Q w bstar 2 + gap2Q w bstar 5 - 1 - w : ℕ) : ℤ)
  set e7 : ℤ := ((gap2Q w bstar 2 + gap2Q w bstar 6 - 1 - w : ℕ) : ℤ)
  set e8 : ℤ := ((gap2Q w bstar 2 + gap2Q w bstar 7 - 1 - w : ℕ) : ℤ)
  set e9 : ℤ := ((gap2Q w bstar 2 + gap2Q w bstar 8 - 1 - w : ℕ) : ℤ)
  set e10 : ℤ := ((gap2Q w bstar 2 + gap2Q w bstar 9 - 1 - w : ℕ) : ℤ)
  have h410 := a2iii_sum_Icc_4_10_bound hD (fun h => δ h - (w : ℤ))
    (δ 4 - (w : ℤ)) (if 6 ≤ D then δ 5 - (w : ℤ) else -1) e6 e7 e8 e9 e10
    (fun _ => le_rfl)
    (fun hh => by simp only [show 6 ≤ D from Nat.succ_le_of_lt (Nat.lt_of_le_of_lt hh (Nat.sub_lt (lt_of_lt_of_le (by decide) hD) (by decide))), ↓reduceIte]; exact le_rfl)
    (fun hh => by have hm := hmid 6 (Finset.mem_Icc.mpr ⟨by decide, hh⟩); simp only [show (6 - 1 : ℕ) = 5 by rfl, show ¬(6 = 5) by decide, ↓reduceIte] at hm; clear hmid hD_bd h1 h2 h3 h11 htail; dsimp only [e6]; omega)
    (fun hh => by have hm := hmid 7 (Finset.mem_Icc.mpr ⟨by decide, hh⟩); simp only [show (7 - 1 : ℕ) = 6 by rfl, show ¬(7 = 5) by decide, show ¬(7 = 6) by decide, ↓reduceIte] at hm; clear hmid hD_bd h1 h2 h3 h11 htail; dsimp only [e7]; omega)
    (fun hh => by have hm := hmid 8 (Finset.mem_Icc.mpr ⟨by decide, hh⟩); simp only [show (8 - 1 : ℕ) = 7 by rfl, show ¬(8 = 5) by decide, show ¬(8 = 6) by decide, ↓reduceIte] at hm; clear hmid hD_bd h1 h2 h3 h11 htail; dsimp only [e8]; omega)
    (fun hh => by have hm := hmid 9 (Finset.mem_Icc.mpr ⟨by decide, hh⟩); simp only [show (9 - 1 : ℕ) = 8 by rfl, show ¬(9 = 5) by decide, show ¬(9 = 6) by decide, ↓reduceIte] at hm; clear hmid hD_bd h1 h2 h3 h11 htail; dsimp only [e9]; omega)
    (fun hh => by have hm := hmid 10 (Finset.mem_Icc.mpr ⟨by decide, hh⟩); simp only [show (10 - 1 : ℕ) = 9 by rfl, show ¬(10 = 5) by decide, show ¬(10 = 6) by decide, ↓reduceIte] at hm; clear hmid hD_bd h1 h2 h3 h11 htail; dsimp only [e10]; omega)
  set b5v : ℤ := if 6 ≤ D then δ 5 - (w : ℤ) else -1
  set tail : ℤ := (if 7 ≤ D then e6 else 0) + (if 8 ≤ D then e7 else 0) +
      (if 9 ≤ D then e8 else 0) + (if 10 ≤ D then e9 else 0) +
      (if 11 ≤ D then e10 else 0) - ((D - 11 : ℕ) : ℤ) + (if 6 ≤ D then 0 else 1)
  have hsum_split : ∑ h ∈ Finset.Icc 4 (D - 1), (δ h - (w : ℤ)) ≤ (δ 4 - (w : ℤ)) + b5v + tail := by
    dsimp only [b5v, tail] at h410 ⊢
    by_cases h6 : 6 ≤ D <;> simp only [h6, ↓reduceIte] at h410 ⊢ <;> linarith
  have hb4 : δ 4 - (w : ℤ) ≤ -1 ∨ δ 4 - (w : ℤ) ≤ (x2 : ℤ) + gap2Q w bstar 3 - 1 - w := by
    have h4le : 4 ≤ D - 1 := Nat.le_sub_one_of_lt (lt_of_lt_of_le (by decide : 4 < 5) hD)
    have hm := hmid 4 (Finset.mem_Icc.mpr ⟨le_rfl, h4le⟩)
    simp only [show (4 - 1 : ℕ) = 3 by rfl, show ¬(4 = 5) by decide, show ¬(4 = 6) by decide, ↓reduceIte] at hm
    clear hmid hD_bd h1 h2 h3 h11 htail h410 hsum_split e6 e7 e8 e9 e10 b5v tail
    rcases le_max_iff.mp hm with h | h
    · exact Or.inl h
    · rcases le_max_iff.mp h with h | h
      · exact Or.inr (by omega)
      · exact Or.inl h
  have hb5 : b5v ≤ -1 ∨ b5v ≤ (x2 : ℤ) + gap2Q w bstar 4 - 1 - w ∨
      b5v ≤ (gap2Q w bstar 3 : ℤ) + gap2Q w bstar 3 - 1 - w := by
    dsimp only [b5v]
    by_cases h6 : 6 ≤ D
    · simp only [h6, ↓reduceIte]
      have h5le : 5 ≤ D - 1 := Nat.le_sub_one_of_lt (lt_of_lt_of_le (by decide : 5 < 6) h6)
      have hm := hmid 5 (Finset.mem_Icc.mpr ⟨by decide, h5le⟩)
      simp only [show (5 - 1 : ℕ) = 4 by rfl, ↓reduceIte] at hm
      clear hmid hD_bd h1 h2 h3 h11 htail h410 hsum_split hb4 e6 e7 e8 e9 e10 tail
      rcases le_max_iff.mp hm with h | h
      · exact Or.inl h
      · rcases le_max_iff.mp h with h | h
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inr (Or.inr (by omega))
    · simp only [h6, ↓reduceIte]; exact Or.inl le_rfl
  have hbD : (bstar ≤ 1 ∧ (δ D - (w : ℤ) ≤ -1 ∨ δ D - (w : ℤ) ≤ (x2 : ℤ) + gap2Q w bstar 4 - 1 - w ∨
        δ D - (w : ℤ) ≤ (gap2Q w bstar 3 : ℤ) + gap2Q w bstar 3 - 1 - w)) ∨
      (8 ≤ D ∧ (δ D - (w : ℤ) ≤ -1 ∨ δ D - (w : ℤ) ≤ (gap2Q w bstar 3 : ℤ) + gap2Q w bstar 6 - 1 - w)) := by
    rcases hD_bd with ⟨hb1, hle⟩ | ⟨hD8, hle⟩
    · left; refine ⟨hb1, ?_⟩
      have h4le : 4 ≤ D - 1 := Nat.le_sub_one_of_lt (lt_of_lt_of_le (by decide : 4 < 5) hD)
      have hqDm1 : gap2Q w bstar (D - 1) ≤ gap2Q w bstar 4 := gap2Q_anti w bstar h4le
      clear hmid h1 h2 h3 h11 htail h410 hsum_split hb4 hb5 e6 e7 e8 e9 e10 b5v tail
      rcases le_max_iff.mp hle with h | h
      · exact Or.inl h
      · rcases le_max_iff.mp h with h | h
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inr (Or.inr (by omega))
    · right; refine ⟨hD8, ?_⟩
      have h6le : 6 ≤ D - 2 := Nat.le_sub_of_add_le hD8
      have hqDm2 : gap2Q w bstar (D - 2) ≤ gap2Q w bstar 6 := gap2Q_anti w bstar h6le
      clear hmid h1 h2 h3 h11 htail h410 hsum_split hb4 hb5 e6 e7 e8 e9 e10 b5v tail
      rcases le_max_iff.mp hle with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
  have htail_bd : (bstar ≤ 1 ∧ (tail ≤ 0 ∨ (D = 5 ∧ b5v = -1 ∧ tail = 1))) ∨
      (8 ≤ D ∧ tail ≤ 1 ∧ 5 * tail ≤ -9 * (bstar : ℤ) + 55) := by
    clear hmid hD_bd h1 h2 h3 h11 htail h410 hsum_split hb4 hb5 hbD
    by_cases hD7 : D ≤ 7
    · left; refine ⟨hb7 hD7, ?_⟩
      have hb1 := hb7 hD7
      have h60 : e6 = 0 := by dsimp only [e6]; omega
      have h70 : e7 = 0 := by dsimp only [e7]; omega
      have h80 : e8 = 0 := by dsimp only [e8]; omega
      have h90 : e9 = 0 := by dsimp only [e9]; omega
      have h100 : e10 = 0 := by dsimp only [e10]; omega
      by_cases hD6 : 6 ≤ D
      · left; dsimp only [tail]
        simp only [h60, h70, h80, h90, h100, hD6, show D - 11 = 0 by omega, ite_self, Nat.cast_zero, add_zero, sub_zero, ↓reduceIte]
        exact le_rfl
      · right; refine ⟨by omega, ?_, ?_⟩
        · dsimp only [b5v]; simp only [hD6, ↓reduceIte]
        · dsimp only [tail]
          simp only [h60, h70, h80, h90, h100, hD6, show D - 11 = 0 by omega, ite_self, Nat.cast_zero, add_zero, sub_zero, zero_add, ↓reduceIte]
    · by_cases hD10 : D ≤ 10
      · right; refine ⟨by omega, ?_⟩
        have hb3 : bstar ≤ 3 := by omega
        have h70 : e7 = 0 := by dsimp only [e7]; omega
        have h80 : e8 = 0 := by dsimp only [e8]; omega
        have h90 : e9 = 0 := by dsimp only [e9]; omega
        have h100 : e10 = 0 := by dsimp only [e10]; omega
        have h6_1 : e6 ≤ 1 := by dsimp only [e6]; omega
        dsimp only [tail]
        simp only [show 6 ≤ D by omega, show 7 ≤ D by omega, h70, h80, h90, h100, show D - 11 = 0 by omega,
          ite_self, Nat.cast_zero, add_zero, sub_zero, ↓reduceIte]
        exact ⟨h6_1, by linarith⟩
      · push Not at hD10
        right; refine ⟨by omega, ?_⟩
        have h := a2iii_tail_6_10_le_one hD10 hw hb
        dsimp only [tail]
        simp only [show 6 ≤ D by omega, show 7 ≤ D by omega, show 8 ≤ D by omega,
          show 9 ≤ D by omega, show 10 ≤ D by omega, show 11 ≤ D by omega, ↓reduceIte, add_zero]
        exact ⟨h.1, by linarith [h.2]⟩
  have hcore := gap2_a2iii_sub1_ygt_core hD hw hb hq2 hq2_lo hq3 hq4 hq6 hx2D hs hsw hfit hmb
    (δ 1 - (w : ℤ)) (δ 2 - (w : ℤ)) (δ 3 - (w : ℤ)) (δ 4 - (w : ℤ)) b5v (δ D - (w : ℤ)) tail
    h1 h2 h3 hb4 hb5 hbD htail_bd
  linarith

/-! ### 3. Subcase III.1 when `y_2 ≤ q_2` and `w + 1 < x_2 + y_2` -/

set_option maxHeartbeats 800000 in
private lemma gap2_a2iii_sub1_yle_core_bstar1 {D w bstar q2 q3 q4 s t x2 y2 x3p y3p mb : ℕ}
    (hD : 5 ≤ D) (hw : D + 1 ≤ w) (hb1 : bstar ≤ 1)
    (hq2 : 3 * q2 ≤ 2 * w + 1 + bstar) (hq3 : 4 * q3 ≤ 2 * w + 1 + bstar)
    (hq4 : 5 * q4 ≤ 2 * w + 1 + bstar)
    (hx2D : D - 1 ≤ x2) (hs : x2 ≤ s) (hsw : s ≤ w) (hfit : 2 * s + x2 + x3p ≤ 2 * w + 1)
    (ht : y2 ≤ t) (htw : t ≤ w) (hy2q : y2 ≤ q2) (hbig : w + 1 < x2 + y2)
    (hx3_x2 : x3p ≤ x2) (hx3_q3 : x3p ≤ q3)
    (hy3_y2 : y3p ≤ y2) (hy3_q3 : y3p ≤ q3)
    (hmb : 3 * mb ≤ 2 * w + 1 + (t - y2))
    (d1 d2 d3 b4 bD : ℤ)
    (hd1 : (d1 ≤ (s : ℤ) - 1 - w ∧ t ≤ s) ∨ (d1 ≤ (t : ℤ) - 1 - w ∧ s ≤ t))
    (hd2 : d2 ≤ (mb : ℤ) - w ∨ (w - s + D ≤ x2 + 1 ∧ t + x2 ≤ s + y2 ∧ d2 ≤ (w : ℤ) - s + 1 - x2))
    (hd3 : (d3 ≤ (x2 : ℤ) + y2 - 1 - w ∧
        d3 ≤ (x2 : ℤ) + y2 - 1 - ((y3p - (2 * w + 2 - (2 * s + x2)) : ℕ) : ℤ) - w ∧
        (1 ≤ x3p → d3 ≤ (x2 : ℤ) + y2 - 1 - ((x3p + t - mb - 1 : ℕ) : ℤ) - w)) ∨
      d3 ≤ (mb : ℤ) - w ∨
      (w - s + D ≤ x2 + 1 ∧ d3 ≤ (w : ℤ) - s + 1 - x2 - x3p))
    (hb4 : b4 ≤ -1 ∨ b4 ≤ (x2 : ℤ) + y3p - 1 - w ∨ b4 ≤ (y2 : ℤ) + x3p - 1 - w)
    (hD_c : bD ≤ (q2 : ℤ) - 1 - w ∨
      (bD ≤ (x2 : ℤ) + q4 - 1 - w ∧ bD ≤ (x2 : ℤ) + y3p - 1 - w) ∨
      (bD ≤ (y2 : ℤ) + q4 - 1 - w ∧ bD ≤ (y2 : ℤ) + x3p - 1 - w) ∨
      bD ≤ (x3p : ℤ) + y3p - 1 - w) :
    d1 + d2 + d3 + b4 + bD ≤ 0 := by
  have hD' : (5 : ℤ) ≤ D := by exact_mod_cast hD
  have hw' : (D : ℤ) + 1 ≤ w := by exact_mod_cast hw
  have hb1' : (bstar : ℤ) ≤ 1 := by exact_mod_cast hb1
  have hq2' : 3 * (q2 : ℤ) ≤ 2 * w + 1 + bstar := by exact_mod_cast hq2
  have hq3' : 4 * (q3 : ℤ) ≤ 2 * w + 1 + bstar := by exact_mod_cast hq3
  have hq4' : 5 * (q4 : ℤ) ≤ 2 * w + 1 + bstar := by exact_mod_cast hq4
  have hx2D' : (D : ℤ) - 1 ≤ x2 := by
    have h1' : ((D - 1 : ℕ) : ℤ) ≤ x2 := by exact_mod_cast hx2D
    rw [Nat.cast_sub (by omega : 1 ≤ D)] at h1'; push_cast at h1'; linarith
  have hs' : (x2 : ℤ) ≤ s := by exact_mod_cast hs
  have hsw' : (s : ℤ) ≤ w := by exact_mod_cast hsw
  have hfit' : 2 * (s : ℤ) + x2 + x3p ≤ 2 * w + 1 := by exact_mod_cast hfit
  have ht' : (y2 : ℤ) ≤ t := by exact_mod_cast ht
  have htw' : (t : ℤ) ≤ w := by exact_mod_cast htw
  have hy2q' : (y2 : ℤ) ≤ q2 := by exact_mod_cast hy2q
  have hbig' : (w : ℤ) + 2 ≤ x2 + y2 := by
    have h1' : (w + 2 : ℤ) ≤ ((x2 + y2 : ℕ) : ℤ) := by exact_mod_cast hbig
    push_cast at h1'; linarith
  have hx3_x2' : (x3p : ℤ) ≤ x2 := by exact_mod_cast hx3_x2
  have hx3_q3' : (x3p : ℤ) ≤ q3 := by exact_mod_cast hx3_q3
  have hy3_y2' : (y3p : ℤ) ≤ y2 := by exact_mod_cast hy3_y2
  have hy3_q3' : (y3p : ℤ) ≤ q3 := by exact_mod_cast hy3_q3
  have hmb' : 3 * (mb : ℤ) ≤ 2 * w + 1 + t - y2 := by
    have h1' : (3 * mb : ℤ) ≤ ((2 * w + 1 + (t - y2) : ℕ) : ℤ) := by exact_mod_cast hmb
    push_cast [Nat.cast_sub ht] at h1'; linarith
  have hx3_nn : (0 : ℤ) ≤ x3p := Nat.cast_nonneg _
  have hy3_nn : (0 : ℤ) ≤ y3p := Nat.cast_nonneg _
  have hb_nn : (0 : ℤ) ≤ bstar := Nat.cast_nonneg _
  have hd1' : (d1 ≤ (s : ℤ) - 1 - w ∧ (t : ℤ) ≤ s) ∨ (d1 ≤ (t : ℤ) - 1 - w ∧ (s : ℤ) ≤ t) := by
    rcases hd1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, by exact_mod_cast h2⟩
    · exact Or.inr ⟨h1, by exact_mod_cast h2⟩
  have hd2' : d2 ≤ (mb : ℤ) - w ∨ ((w : ℤ) - s + D ≤ x2 + 1 ∧ (t : ℤ) + x2 ≤ s + y2 ∧ d2 ≤ (w : ℤ) - s + 1 - x2) := by
    rcases hd2 with h | ⟨h1, h2, h3⟩
    · exact Or.inl h
    · refine Or.inr ⟨?_, by exact_mod_cast h2, h3⟩
      have h1' : ((w - s + D : ℕ) : ℤ) ≤ ((x2 + 1 : ℕ) : ℤ) := by exact_mod_cast h1
      push_cast [Nat.cast_sub hsw] at h1'; linarith
  have hd3' : (d3 ≤ (x2 : ℤ) + y2 - 1 - w ∧
      (d3 ≤ (x2 : ℤ) + y2 - 1 - (y3p - (2 * w + 2 - (2 * s + x2))) - w ∨ (y3p : ℤ) ≤ 2 * w + 2 - (2 * s + x2)) ∧
      ((x3p : ℤ) = 0 ∨ d3 ≤ (x2 : ℤ) + y2 - x3p - t + mb - w ∨ (x3p : ℤ) + t ≤ mb)) ∨
      d3 ≤ (mb : ℤ) - w ∨
      ((w : ℤ) - s + D ≤ x2 + 1 ∧ d3 ≤ (w : ℤ) - s + 1 - x2 - x3p) := by
    rcases hd3 with ⟨h30, h3a, h3b⟩ | h3m | ⟨hws, h3i⟩
    · left; refine ⟨h30, ?_, ?_⟩
      · by_cases hpa : 2 * w + 2 - (2 * s + x2) ≤ y3p
        · left
          have hsub : ((y3p - (2 * w + 2 - (2 * s + x2)) : ℕ) : ℤ) = (y3p : ℤ) - (2 * w + 2 - (2 * s + x2)) := by
            rw [Nat.cast_sub hpa, Nat.cast_sub (by omega : 2 * s + x2 ≤ 2 * w + 2)]; push_cast; ring
          linarith
        · right
          have h1' : (y3p : ℤ) ≤ ((2 * w + 2 - (2 * s + x2) : ℕ) : ℤ) := by exact_mod_cast (le_of_not_ge hpa)
          rw [Nat.cast_sub (by omega : 2 * s + x2 ≤ 2 * w + 2)] at h1'; push_cast at h1'; linarith
      · by_cases hx0 : x3p = 0
        · exact Or.inl (by exact_mod_cast hx0)
        · have h3bv := h3b (by omega)
          by_cases hsub : mb + 1 ≤ x3p + t
          · right; left
            have heq : ((x3p + t - mb - 1 : ℕ) : ℤ) = (x3p : ℤ) + t - mb - 1 := by
              rw [show x3p + t - mb - 1 = (x3p + t) - (mb + 1) by omega, Nat.cast_sub hsub]; push_cast; ring
            linarith
          · right; right
            have h1' : ((x3p + t : ℕ) : ℤ) ≤ (mb : ℤ) := by exact_mod_cast (show x3p + t ≤ mb by omega)
            push_cast at h1'; linarith
    · exact Or.inr (Or.inl h3m)
    · right; right; refine ⟨?_, h3i⟩
      have h1' : ((w - s + D : ℕ) : ℤ) ≤ ((x2 + 1 : ℕ) : ℤ) := by exact_mod_cast hws
      push_cast [Nat.cast_sub hsw] at h1'; linarith
  clear hD hw hb1 hq2 hq3 hq4 hx2D hs hsw hfit ht htw hy2q hbig hx3_x2 hx3_q3 hy3_y2 hy3_q3 hmb hd1 hd2 hd3
  rcases hd1' with ⟨h1, hst⟩ | ⟨h1, hst⟩ <;> rcases hd2' with h2 | ⟨hws2, htx2, h2⟩ <;>
    rcases hd3' with ⟨h30, h3a, h3b⟩ | h3m | ⟨hws3, h3i⟩
  · rcases h3a with h3a | h3a <;> rcases h3b with hx0 | h3b | h3b <;>
      rcases hb4 with h4 | h4 | h4 <;> rcases hD_c with hDv | ⟨hDa, hDb⟩ | ⟨hDa, hDb⟩ | hDv <;> linarith
  · rcases hb4 with h4 | h4 | h4 <;> rcases hD_c with hDv | ⟨hDa, hDb⟩ | ⟨hDa, hDb⟩ | hDv <;> linarith
  · rcases hb4 with h4 | h4 | h4 <;> rcases hD_c with hDv | ⟨hDa, hDb⟩ | ⟨hDa, hDb⟩ | hDv <;> linarith
  · rcases h3a with h3a | h3a <;> rcases h3b with hx0 | h3b | h3b <;>
      rcases hb4 with h4 | h4 | h4 <;> rcases hD_c with hDv | ⟨hDa, hDb⟩ | ⟨hDa, hDb⟩ | hDv <;> linarith
  · rcases hb4 with h4 | h4 | h4 <;> rcases hD_c with hDv | ⟨hDa, hDb⟩ | ⟨hDa, hDb⟩ | hDv <;> linarith
  · rcases hb4 with h4 | h4 | h4 <;> rcases hD_c with hDv | ⟨hDa, hDb⟩ | ⟨hDa, hDb⟩ | hDv <;> linarith
  · rcases h3a with h3a | h3a <;> rcases h3b with hx0 | h3b | h3b <;>
      rcases hb4 with h4 | h4 | h4 <;> rcases hD_c with hDv | ⟨hDa, hDb⟩ | ⟨hDa, hDb⟩ | hDv <;> linarith
  · rcases hb4 with h4 | h4 | h4 <;> rcases hD_c with hDv | ⟨hDa, hDb⟩ | ⟨hDa, hDb⟩ | hDv <;> linarith
  · rcases hb4 with h4 | h4 | h4 <;> rcases hD_c with hDv | ⟨hDa, hDb⟩ | ⟨hDa, hDb⟩ | hDv <;> linarith
  · rcases h3a with h3a | h3a <;> rcases h3b with hx0 | h3b | h3b <;>
      rcases hb4 with h4 | h4 | h4 <;> rcases hD_c with hDv | ⟨hDa, hDb⟩ | ⟨hDa, hDb⟩ | hDv <;> linarith
  · rcases hb4 with h4 | h4 | h4 <;> rcases hD_c with hDv | ⟨hDa, hDb⟩ | ⟨hDa, hDb⟩ | hDv <;> linarith
  · rcases hb4 with h4 | h4 | h4 <;> rcases hD_c with hDv | ⟨hDa, hDb⟩ | ⟨hDa, hDb⟩ | hDv <;> linarith

set_option maxHeartbeats 1200000 in
private lemma gap2_a2iii_sub1_yle_core_large_h2_mb {D w bstar q2 q3 q4 q6 s t x2 y2 x3p y3p mb : ℕ}
    (hD : 8 ≤ D) (hw : D + 1 ≤ w) (hb : 3 * bstar ≤ D - 1)
    (hq2 : 3 * q2 ≤ 2 * w + 1 + bstar) (hq3 : 4 * q3 ≤ 2 * w + 1 + bstar)
    (hq4 : 5 * q4 ≤ 2 * w + 1 + bstar) (hq6 : 7 * q6 ≤ 2 * w + 1 + bstar)
    (hx2D : D - 1 ≤ x2) (hs : x2 ≤ s) (hsw : s ≤ w) (hfit : 2 * s + x2 + x3p ≤ 2 * w + 1)
    (ht : y2 ≤ t) (htw : t ≤ w) (hy2q : y2 ≤ q2) (hbig : w + 1 < x2 + y2)
    (hx3_x2 : x3p ≤ x2) (hx3_q3 : x3p ≤ q3)
    (hy3_y2 : y3p ≤ y2) (hy3_q3 : y3p ≤ q3)
    (hmb : 3 * mb ≤ 2 * w + 1 + (t - y2))
    (d1 d2 d3 b4 b5 bD tail : ℤ)
    (hd1 : (d1 ≤ (s : ℤ) - 1 - w ∧ t ≤ s) ∨ (d1 ≤ (t : ℤ) - 1 - w ∧ s ≤ t))
    (h2 : d2 ≤ (mb : ℤ) - w)
    (hd3 : d3 ≤ (x2 : ℤ) + y2 - 1 - w ∧
      d3 ≤ (x2 : ℤ) + y2 - 1 - ((y3p - (2 * w + 2 - (2 * s + x2)) : ℕ) : ℤ) - w ∧
      (1 ≤ x3p → d3 ≤ (x2 : ℤ) + y2 - 1 - ((x3p + t - mb - 1 : ℕ) : ℤ) - w))
    (hb4 : b4 ≤ -1 ∨ b4 ≤ (x2 : ℤ) + y3p - 1 - w ∨ b4 ≤ (y2 : ℤ) + x3p - 1 - w)
    (hb5 : b5 ≤ -1 ∨ (b5 ≤ (x2 : ℤ) + q4 - 1 - w ∧ b5 ≤ (x2 : ℤ) + y3p - 1 - w) ∨
      (b5 ≤ (y2 : ℤ) + q4 - 1 - w ∧ b5 ≤ (y2 : ℤ) + x3p - 1 - w) ∨
      b5 ≤ (x3p : ℤ) + y3p - 1 - w)
    (htail1 : tail ≤ 1) (htail2 : 5 * tail ≤ -9 * (bstar : ℤ) + 55)
    (hbD_u : bD ≤ (q2 : ℤ) - 1 - w ∨ (bD ≤ (q3 : ℤ) + q6 - 1 - w ∧ bD ≤ (x3p : ℤ) + y3p - 1 - w)) :
    d1 + d2 + d3 + b4 + b5 + tail + bD ≤ 0 := by
  have hD' : (8 : ℤ) ≤ D := by exact_mod_cast hD
  have hw' : (D : ℤ) + 1 ≤ w := by exact_mod_cast hw
  have hb' : 3 * (bstar : ℤ) ≤ (D : ℤ) - 1 := by
    have h1' : (3 * bstar : ℤ) ≤ ((D - 1 : ℕ) : ℤ) := by exact_mod_cast hb
    rw [Nat.cast_sub (by omega : 1 ≤ D)] at h1'; push_cast at h1'; linarith
  have hq2' : 3 * (q2 : ℤ) ≤ 2 * w + 1 + bstar := by exact_mod_cast hq2
  have hq3' : 4 * (q3 : ℤ) ≤ 2 * w + 1 + bstar := by exact_mod_cast hq3
  have hq4' : 5 * (q4 : ℤ) ≤ 2 * w + 1 + bstar := by exact_mod_cast hq4
  have hq6' : 7 * (q6 : ℤ) ≤ 2 * w + 1 + bstar := by exact_mod_cast hq6
  have hx2D' : (D : ℤ) - 1 ≤ x2 := by
    have h1' : ((D - 1 : ℕ) : ℤ) ≤ x2 := by exact_mod_cast hx2D
    rw [Nat.cast_sub (by omega : 1 ≤ D)] at h1'; push_cast at h1'; linarith
  have hs' : (x2 : ℤ) ≤ s := by exact_mod_cast hs
  have hsw' : (s : ℤ) ≤ w := by exact_mod_cast hsw
  have hfit' : 2 * (s : ℤ) + x2 + x3p ≤ 2 * w + 1 := by exact_mod_cast hfit
  have ht' : (y2 : ℤ) ≤ t := by exact_mod_cast ht
  have htw' : (t : ℤ) ≤ w := by exact_mod_cast htw
  have hy2q' : (y2 : ℤ) ≤ q2 := by exact_mod_cast hy2q
  have hbig' : (w : ℤ) + 2 ≤ x2 + y2 := by
    have h1' : (w + 2 : ℤ) ≤ ((x2 + y2 : ℕ) : ℤ) := by exact_mod_cast hbig
    push_cast at h1'; linarith
  have hx3_x2' : (x3p : ℤ) ≤ x2 := by exact_mod_cast hx3_x2
  have hx3_q3' : (x3p : ℤ) ≤ q3 := by exact_mod_cast hx3_q3
  have hy3_y2' : (y3p : ℤ) ≤ y2 := by exact_mod_cast hy3_y2
  have hy3_q3' : (y3p : ℤ) ≤ q3 := by exact_mod_cast hy3_q3
  have hmb' : 3 * (mb : ℤ) ≤ 2 * w + 1 + t - y2 := by
    have h1' : (3 * mb : ℤ) ≤ ((2 * w + 1 + (t - y2) : ℕ) : ℤ) := by exact_mod_cast hmb
    push_cast [Nat.cast_sub ht] at h1'; linarith
  have hx3_nn : (0 : ℤ) ≤ x3p := Nat.cast_nonneg _
  have hy3_nn : (0 : ℤ) ≤ y3p := Nat.cast_nonneg _
  have hb_nn : (0 : ℤ) ≤ bstar := Nat.cast_nonneg _
  have hd1' : (d1 ≤ (s : ℤ) - 1 - w ∧ (t : ℤ) ≤ s) ∨ (d1 ≤ (t : ℤ) - 1 - w ∧ (s : ℤ) ≤ t) := by
    rcases hd1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, by exact_mod_cast h2⟩
    · exact Or.inr ⟨h1, by exact_mod_cast h2⟩
  have h30 := hd3.1
  have h3a' : d3 ≤ (x2 : ℤ) + y2 - 1 - (y3p - (2 * w + 2 - (2 * s + x2))) - w ∨ (y3p : ℤ) ≤ 2 * w + 2 - (2 * s + x2) := by
    by_cases hpa : 2 * w + 2 - (2 * s + x2) ≤ y3p
    · left
      have hsub : ((y3p - (2 * w + 2 - (2 * s + x2)) : ℕ) : ℤ) = (y3p : ℤ) - (2 * w + 2 - (2 * s + x2)) := by
        rw [Nat.cast_sub hpa, Nat.cast_sub (by omega : 2 * s + x2 ≤ 2 * w + 2)]; push_cast; ring
      linarith [hd3.2.1]
    · right
      have h1' : (y3p : ℤ) ≤ ((2 * w + 2 - (2 * s + x2) : ℕ) : ℤ) := by exact_mod_cast (le_of_not_ge hpa)
      rw [Nat.cast_sub (by omega : 2 * s + x2 ≤ 2 * w + 2)] at h1'; push_cast at h1'; linarith
  have h3b' : (x3p : ℤ) = 0 ∨ d3 ≤ (x2 : ℤ) + y2 - x3p - t + mb - w ∨ (x3p : ℤ) + t ≤ mb := by
    by_cases hx0 : x3p = 0
    · exact Or.inl (by exact_mod_cast hx0)
    · have h3bv := hd3.2.2 (by omega)
      by_cases hsub : mb + 1 ≤ x3p + t
      · right; left
        have heq : ((x3p + t - mb - 1 : ℕ) : ℤ) = (x3p : ℤ) + t - mb - 1 := by
          rw [show x3p + t - mb - 1 = (x3p + t) - (mb + 1) by omega, Nat.cast_sub hsub]; push_cast; ring
        linarith
      · right; right
        have h1' : ((x3p + t : ℕ) : ℤ) ≤ (mb : ℤ) := by exact_mod_cast (show x3p + t ≤ mb by omega)
        push_cast at h1'; linarith
  clear hD hw hb hq2 hq3 hq4 hq6 hx2D hs hsw hfit ht htw hy2q hbig hx3_x2 hx3_q3 hy3_y2 hy3_q3 hmb hd1 hd3
  rcases hbD_u with hDv | ⟨hDa, hDb⟩
  · rcases hd1' with ⟨h1, hst⟩ | ⟨h1, hst⟩ <;> rcases h3a' with h3a | h3a <;> rcases h3b' with hx0 | h3b | h3b <;>
      rcases hb4 with h4 | h4 | h4 <;> rcases hb5 with h5 | ⟨h5a, h5b⟩ | ⟨h5a, h5b⟩ | h5 <;> linarith
  · rcases hd1' with ⟨h1, hst⟩ | ⟨h1, hst⟩ <;> rcases h3a' with h3a | h3a <;> rcases h3b' with hx0 | h3b | h3b <;>
      rcases hb4 with h4 | h4 | h4 <;> rcases hb5 with h5 | ⟨h5a, h5b⟩ | ⟨h5a, h5b⟩ | h5 <;> linarith

set_option maxHeartbeats 1200000 in
private lemma gap2_a2iii_sub1_yle_core_large_h2_iso {D w bstar q2 q3 q4 q6 s t x2 y2 x3p y3p mb : ℕ}
    (hD : 8 ≤ D) (hw : D + 1 ≤ w) (hb : 3 * bstar ≤ D - 1)
    (hq2 : 3 * q2 ≤ 2 * w + 1 + bstar) (hq3 : 4 * q3 ≤ 2 * w + 1 + bstar)
    (hq4 : 5 * q4 ≤ 2 * w + 1 + bstar) (hq6 : 7 * q6 ≤ 2 * w + 1 + bstar)
    (hx2D : D - 1 ≤ x2) (hs : x2 ≤ s) (hsw : s ≤ w) (hfit : 2 * s + x2 + x3p ≤ 2 * w + 1)
    (ht : y2 ≤ t) (htw : t ≤ w) (hy2q : y2 ≤ q2) (hbig : w + 1 < x2 + y2)
    (hx3_x2 : x3p ≤ x2) (hx3_q3 : x3p ≤ q3)
    (hy3_y2 : y3p ≤ y2) (hy3_q3 : y3p ≤ q3)
    (hmb : 3 * mb ≤ 2 * w + 1 + (t - y2))
    (d1 d2 d3 b4 b5 bD tail : ℤ)
    (hd1 : (d1 ≤ (s : ℤ) - 1 - w ∧ t ≤ s) ∨ (d1 ≤ (t : ℤ) - 1 - w ∧ s ≤ t))
    (hws2 : w - s + D ≤ x2 + 1) (htx2 : t + x2 ≤ s + y2) (h2 : d2 ≤ (w : ℤ) - s + 1 - x2)
    (hd3 : d3 ≤ (x2 : ℤ) + y2 - 1 - w ∧
      d3 ≤ (x2 : ℤ) + y2 - 1 - ((y3p - (2 * w + 2 - (2 * s + x2)) : ℕ) : ℤ) - w ∧
      (1 ≤ x3p → d3 ≤ (x2 : ℤ) + y2 - 1 - ((x3p + t - mb - 1 : ℕ) : ℤ) - w))
    (hb4 : b4 ≤ -1 ∨ b4 ≤ (x2 : ℤ) + y3p - 1 - w ∨ b4 ≤ (y2 : ℤ) + x3p - 1 - w)
    (hb5 : b5 ≤ -1 ∨ (b5 ≤ (x2 : ℤ) + q4 - 1 - w ∧ b5 ≤ (x2 : ℤ) + y3p - 1 - w) ∨
      (b5 ≤ (y2 : ℤ) + q4 - 1 - w ∧ b5 ≤ (y2 : ℤ) + x3p - 1 - w) ∨
      b5 ≤ (x3p : ℤ) + y3p - 1 - w)
    (htail1 : tail ≤ 1) (htail2 : 5 * tail ≤ -9 * (bstar : ℤ) + 55)
    (hbD_u : bD ≤ (q2 : ℤ) - 1 - w ∨ (bD ≤ (q3 : ℤ) + q6 - 1 - w ∧ bD ≤ (x3p : ℤ) + y3p - 1 - w)) :
    d1 + d2 + d3 + b4 + b5 + tail + bD ≤ 0 := by
  have hD' : (8 : ℤ) ≤ D := by exact_mod_cast hD
  have hw' : (D : ℤ) + 1 ≤ w := by exact_mod_cast hw
  have hb' : 3 * (bstar : ℤ) ≤ (D : ℤ) - 1 := by
    have h1' : (3 * bstar : ℤ) ≤ ((D - 1 : ℕ) : ℤ) := by exact_mod_cast hb
    rw [Nat.cast_sub (by omega : 1 ≤ D)] at h1'; push_cast at h1'; linarith
  have hq2' : 3 * (q2 : ℤ) ≤ 2 * w + 1 + bstar := by exact_mod_cast hq2
  have hq3' : 4 * (q3 : ℤ) ≤ 2 * w + 1 + bstar := by exact_mod_cast hq3
  have hq4' : 5 * (q4 : ℤ) ≤ 2 * w + 1 + bstar := by exact_mod_cast hq4
  have hq6' : 7 * (q6 : ℤ) ≤ 2 * w + 1 + bstar := by exact_mod_cast hq6
  have hx2D' : (D : ℤ) - 1 ≤ x2 := by
    have h1' : ((D - 1 : ℕ) : ℤ) ≤ x2 := by exact_mod_cast hx2D
    rw [Nat.cast_sub (by omega : 1 ≤ D)] at h1'; push_cast at h1'; linarith
  have hs' : (x2 : ℤ) ≤ s := by exact_mod_cast hs
  have hsw' : (s : ℤ) ≤ w := by exact_mod_cast hsw
  have hfit' : 2 * (s : ℤ) + x2 + x3p ≤ 2 * w + 1 := by exact_mod_cast hfit
  have ht' : (y2 : ℤ) ≤ t := by exact_mod_cast ht
  have htw' : (t : ℤ) ≤ w := by exact_mod_cast htw
  have hy2q' : (y2 : ℤ) ≤ q2 := by exact_mod_cast hy2q
  have hbig' : (w : ℤ) + 2 ≤ x2 + y2 := by
    have h1' : (w + 2 : ℤ) ≤ ((x2 + y2 : ℕ) : ℤ) := by exact_mod_cast hbig
    push_cast at h1'; linarith
  have hx3_x2' : (x3p : ℤ) ≤ x2 := by exact_mod_cast hx3_x2
  have hx3_q3' : (x3p : ℤ) ≤ q3 := by exact_mod_cast hx3_q3
  have hy3_y2' : (y3p : ℤ) ≤ y2 := by exact_mod_cast hy3_y2
  have hy3_q3' : (y3p : ℤ) ≤ q3 := by exact_mod_cast hy3_q3
  have hmb' : 3 * (mb : ℤ) ≤ 2 * w + 1 + t - y2 := by
    have h1' : (3 * mb : ℤ) ≤ ((2 * w + 1 + (t - y2) : ℕ) : ℤ) := by exact_mod_cast hmb
    push_cast [Nat.cast_sub ht] at h1'; linarith
  have hws2' : (w : ℤ) - s + D ≤ x2 + 1 := by
    have h1' : ((w - s + D : ℕ) : ℤ) ≤ ((x2 + 1 : ℕ) : ℤ) := by exact_mod_cast hws2
    push_cast [Nat.cast_sub hsw] at h1'; linarith
  have htx2' : (t : ℤ) + x2 ≤ s + y2 := by exact_mod_cast htx2
  have hx3_nn : (0 : ℤ) ≤ x3p := Nat.cast_nonneg _
  have hy3_nn : (0 : ℤ) ≤ y3p := Nat.cast_nonneg _
  have hb_nn : (0 : ℤ) ≤ bstar := Nat.cast_nonneg _
  have hd1' : (d1 ≤ (s : ℤ) - 1 - w ∧ (t : ℤ) ≤ s) ∨ (d1 ≤ (t : ℤ) - 1 - w ∧ (s : ℤ) ≤ t) := by
    rcases hd1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, by exact_mod_cast h2⟩
    · exact Or.inr ⟨h1, by exact_mod_cast h2⟩
  have h30 := hd3.1
  have h3a' : d3 ≤ (x2 : ℤ) + y2 - 1 - (y3p - (2 * w + 2 - (2 * s + x2))) - w ∨ (y3p : ℤ) ≤ 2 * w + 2 - (2 * s + x2) := by
    by_cases hpa : 2 * w + 2 - (2 * s + x2) ≤ y3p
    · left
      have hsub : ((y3p - (2 * w + 2 - (2 * s + x2)) : ℕ) : ℤ) = (y3p : ℤ) - (2 * w + 2 - (2 * s + x2)) := by
        rw [Nat.cast_sub hpa, Nat.cast_sub (by omega : 2 * s + x2 ≤ 2 * w + 2)]; push_cast; ring
      linarith [hd3.2.1]
    · right
      have h1' : (y3p : ℤ) ≤ ((2 * w + 2 - (2 * s + x2) : ℕ) : ℤ) := by exact_mod_cast (le_of_not_ge hpa)
      rw [Nat.cast_sub (by omega : 2 * s + x2 ≤ 2 * w + 2)] at h1'; push_cast at h1'; linarith
  have h3b' : (x3p : ℤ) = 0 ∨ d3 ≤ (x2 : ℤ) + y2 - x3p - t + mb - w ∨ (x3p : ℤ) + t ≤ mb := by
    by_cases hx0 : x3p = 0
    · exact Or.inl (by exact_mod_cast hx0)
    · have h3bv := hd3.2.2 (by omega)
      by_cases hsub : mb + 1 ≤ x3p + t
      · right; left
        have heq : ((x3p + t - mb - 1 : ℕ) : ℤ) = (x3p : ℤ) + t - mb - 1 := by
          rw [show x3p + t - mb - 1 = (x3p + t) - (mb + 1) by omega, Nat.cast_sub hsub]; push_cast; ring
        linarith
      · right; right
        have h1' : ((x3p + t : ℕ) : ℤ) ≤ (mb : ℤ) := by exact_mod_cast (show x3p + t ≤ mb by omega)
        push_cast at h1'; linarith
  clear hD hw hb hq2 hq3 hq4 hq6 hx2D hs hsw hfit ht htw hy2q hbig hx3_x2 hx3_q3 hy3_y2 hy3_q3 hmb hd1 hd3 hws2 htx2
  rcases hbD_u with hDv | ⟨hDa, hDb⟩
  · rcases hd1' with ⟨h1, hst⟩ | ⟨h1, hst⟩ <;> rcases h3a' with h3a | h3a <;> rcases h3b' with hx0 | h3b | h3b <;>
      rcases hb4 with h4 | h4 | h4 <;> rcases hb5 with h5 | ⟨h5a, h5b⟩ | ⟨h5a, h5b⟩ | h5 <;> linarith
  · rcases hd1' with ⟨h1, hst⟩ | ⟨h1, hst⟩ <;> rcases h3a' with h3a | h3a <;> rcases h3b' with hx0 | h3b | h3b <;>
      rcases hb4 with h4 | h4 | h4 <;> rcases hb5 with h5 | ⟨h5a, h5b⟩ | ⟨h5a, h5b⟩ | h5 <;> linarith

set_option maxHeartbeats 800000 in
private lemma gap2_a2iii_sub1_yle_core_large_alt {D w bstar q2 q3 q4 q6 s t x2 y2 x3p y3p mb : ℕ}
    (hD : 8 ≤ D) (hw : D + 1 ≤ w) (hb : 3 * bstar ≤ D - 1)
    (hq2 : 3 * q2 ≤ 2 * w + 1 + bstar) (hq3 : 4 * q3 ≤ 2 * w + 1 + bstar)
    (hq4 : 5 * q4 ≤ 2 * w + 1 + bstar) (hq6 : 7 * q6 ≤ 2 * w + 1 + bstar)
    (hx2D : D - 1 ≤ x2) (hs : x2 ≤ s) (hsw : s ≤ w) (hfit : 2 * s + x2 + x3p ≤ 2 * w + 1)
    (ht : y2 ≤ t) (htw : t ≤ w) (hy2q : y2 ≤ q2) (hbig : w + 1 < x2 + y2)
    (hx3_x2 : x3p ≤ x2) (hx3_q3 : x3p ≤ q3)
    (hy3_y2 : y3p ≤ y2) (hy3_q3 : y3p ≤ q3)
    (hmb : 3 * mb ≤ 2 * w + 1 + (t - y2))
    (d1 d2 d3 b4 b5 bD tail : ℤ)
    (hd1 : (d1 ≤ (s : ℤ) - 1 - w ∧ t ≤ s) ∨ (d1 ≤ (t : ℤ) - 1 - w ∧ s ≤ t))
    (hd2 : d2 ≤ (mb : ℤ) - w ∨ (w - s + D ≤ x2 + 1 ∧ t + x2 ≤ s + y2 ∧ d2 ≤ (w : ℤ) - s + 1 - x2))
    (hd3 : d3 ≤ (mb : ℤ) - w ∨ (w - s + D ≤ x2 + 1 ∧ d3 ≤ (w : ℤ) - s + 1 - x2 - x3p))
    (hb4 : b4 ≤ -1 ∨ b4 ≤ (x2 : ℤ) + y3p - 1 - w ∨ b4 ≤ (y2 : ℤ) + x3p - 1 - w)
    (hb5 : b5 ≤ -1 ∨ (b5 ≤ (x2 : ℤ) + q4 - 1 - w ∧ b5 ≤ (x2 : ℤ) + y3p - 1 - w) ∨
      (b5 ≤ (y2 : ℤ) + q4 - 1 - w ∧ b5 ≤ (y2 : ℤ) + x3p - 1 - w) ∨
      b5 ≤ (x3p : ℤ) + y3p - 1 - w)
    (htail1 : tail ≤ 1) (htail2 : 5 * tail ≤ -9 * (bstar : ℤ) + 55)
    (hbD_u : bD ≤ (q2 : ℤ) - 1 - w ∨ (bD ≤ (q3 : ℤ) + q6 - 1 - w ∧ bD ≤ (x3p : ℤ) + y3p - 1 - w)) :
    d1 + d2 + d3 + b4 + b5 + tail + bD ≤ 0 := by
  have hD' : (8 : ℤ) ≤ D := by exact_mod_cast hD
  have hw' : (D : ℤ) + 1 ≤ w := by exact_mod_cast hw
  have hb' : 3 * (bstar : ℤ) ≤ (D : ℤ) - 1 := by
    have h1' : (3 * bstar : ℤ) ≤ ((D - 1 : ℕ) : ℤ) := by exact_mod_cast hb
    rw [Nat.cast_sub (by omega : 1 ≤ D)] at h1'; push_cast at h1'; linarith
  have hq2' : 3 * (q2 : ℤ) ≤ 2 * w + 1 + bstar := by exact_mod_cast hq2
  have hq3' : 4 * (q3 : ℤ) ≤ 2 * w + 1 + bstar := by exact_mod_cast hq3
  have hq4' : 5 * (q4 : ℤ) ≤ 2 * w + 1 + bstar := by exact_mod_cast hq4
  have hq6' : 7 * (q6 : ℤ) ≤ 2 * w + 1 + bstar := by exact_mod_cast hq6
  have hx2D' : (D : ℤ) - 1 ≤ x2 := by
    have h1' : ((D - 1 : ℕ) : ℤ) ≤ x2 := by exact_mod_cast hx2D
    rw [Nat.cast_sub (by omega : 1 ≤ D)] at h1'; push_cast at h1'; linarith
  have hs' : (x2 : ℤ) ≤ s := by exact_mod_cast hs
  have hsw' : (s : ℤ) ≤ w := by exact_mod_cast hsw
  have hfit' : 2 * (s : ℤ) + x2 + x3p ≤ 2 * w + 1 := by exact_mod_cast hfit
  have ht' : (y2 : ℤ) ≤ t := by exact_mod_cast ht
  have htw' : (t : ℤ) ≤ w := by exact_mod_cast htw
  have hy2q' : (y2 : ℤ) ≤ q2 := by exact_mod_cast hy2q
  have hbig' : (w : ℤ) + 2 ≤ x2 + y2 := by
    have h1' : (w + 2 : ℤ) ≤ ((x2 + y2 : ℕ) : ℤ) := by exact_mod_cast hbig
    push_cast at h1'; linarith
  have hx3_x2' : (x3p : ℤ) ≤ x2 := by exact_mod_cast hx3_x2
  have hx3_q3' : (x3p : ℤ) ≤ q3 := by exact_mod_cast hx3_q3
  have hy3_y2' : (y3p : ℤ) ≤ y2 := by exact_mod_cast hy3_y2
  have hy3_q3' : (y3p : ℤ) ≤ q3 := by exact_mod_cast hy3_q3
  have hmb' : 3 * (mb : ℤ) ≤ 2 * w + 1 + t - y2 := by
    have h1' : (3 * mb : ℤ) ≤ ((2 * w + 1 + (t - y2) : ℕ) : ℤ) := by exact_mod_cast hmb
    push_cast [Nat.cast_sub ht] at h1'; linarith
  have hx3_nn : (0 : ℤ) ≤ x3p := Nat.cast_nonneg _
  have hy3_nn : (0 : ℤ) ≤ y3p := Nat.cast_nonneg _
  have hb_nn : (0 : ℤ) ≤ bstar := Nat.cast_nonneg _
  have hd1' : (d1 ≤ (s : ℤ) - 1 - w ∧ (t : ℤ) ≤ s) ∨ (d1 ≤ (t : ℤ) - 1 - w ∧ (s : ℤ) ≤ t) := by
    rcases hd1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, by exact_mod_cast h2⟩
    · exact Or.inr ⟨h1, by exact_mod_cast h2⟩
  have hd2' : d2 ≤ (mb : ℤ) - w ∨ ((w : ℤ) - s + D ≤ x2 + 1 ∧ (t : ℤ) + x2 ≤ s + y2 ∧ d2 ≤ (w : ℤ) - s + 1 - x2) := by
    rcases hd2 with h | ⟨h1, h2, h3⟩
    · exact Or.inl h
    · refine Or.inr ⟨?_, by exact_mod_cast h2, h3⟩
      have h1' : ((w - s + D : ℕ) : ℤ) ≤ ((x2 + 1 : ℕ) : ℤ) := by exact_mod_cast h1
      push_cast [Nat.cast_sub hsw] at h1'; linarith
  have hd3' : d3 ≤ (mb : ℤ) - w ∨ ((w : ℤ) - s + D ≤ x2 + 1 ∧ d3 ≤ (w : ℤ) - s + 1 - x2 - x3p) := by
    rcases hd3 with h | ⟨h1, h2⟩
    · exact Or.inl h
    · refine Or.inr ⟨?_, h2⟩
      have h1' : ((w - s + D : ℕ) : ℤ) ≤ ((x2 + 1 : ℕ) : ℤ) := by exact_mod_cast h1
      push_cast [Nat.cast_sub hsw] at h1'; linarith
  clear hD hw hb hq2 hq3 hq4 hq6 hx2D hs hsw hfit ht htw hy2q hbig hx3_x2 hx3_q3 hy3_y2 hy3_q3 hmb hd1 hd2 hd3
  rcases hd1' with ⟨h1, hst⟩ | ⟨h1, hst⟩ <;> rcases hd2' with h2 | ⟨hws2, htx2, h2⟩ <;>
    rcases hd3' with h3m | ⟨hws3, h3i⟩ <;> rcases hb4 with h4 | h4 | h4 <;>
    rcases hb5 with h5 | ⟨h5a, h5b⟩ | ⟨h5a, h5b⟩ | h5 <;> rcases hbD_u with hDv | ⟨hDa, hDb⟩ <;> linarith

set_option maxHeartbeats 400000 in
/-- **Case A2-III Subcase III.1 (`y_2 ≤ q_2`, `w + 1 < x_2 + y_2`, `b* ≤ 1`, `D ≥ 5`)**. -/
theorem gap2_a2iii_sub1_yle_bstar1 {D w bstar s t x2 y2 x3p y3p mb : ℕ}
    (hD : 5 ≤ D) (hw : D + 1 ≤ w) (hb1 : bstar ≤ 1)
    (hx2D : D - 1 ≤ x2) (hs : x2 ≤ s) (hsw : s ≤ w) (hfit : 2 * s + x2 + x3p ≤ 2 * w + 1)
    (ht : y2 ≤ t) (htw : t ≤ w) (hy2q : y2 ≤ gap2Q w bstar 2) (hbig : w + 1 < x2 + y2)
    (hx3 : x3p ≤ min x2 (gap2Q w bstar 3)) (hy3 : y3p ≤ min y2 (gap2Q w bstar 3))
    (hmb : 3 * mb ≤ 2 * w + 1 + (t - y2))
    (δ : ℕ → ℤ)
    (h1 : δ 1 - (w : ℤ) ≤ (max s t : ℤ) - 1 - w)
    (h2 : δ 2 - (w : ℤ) ≤ (mb : ℤ) - w ∨
      (w - s + D ≤ x2 + 1 ∧ t + x2 ≤ s + y2 ∧ δ 2 - (w : ℤ) ≤ (w : ℤ) - s + 1 - x2))
    (h3 : (δ 3 - (w : ℤ) ≤ ((x2 + y2 - 1 : ℕ) : ℤ) - w ∧
        δ 3 - (w : ℤ) ≤ ((x2 + y2 - 1 : ℕ) : ℤ) - ((y3p - (2 * w + 2 - (2 * s + x2)) : ℕ) : ℤ) - w ∧
        (1 ≤ x3p → δ 3 - (w : ℤ) ≤ ((x2 + y2 - 1 : ℕ) : ℤ) - ((x3p + t - mb - 1 : ℕ) : ℤ) - w)) ∨
      δ 3 - (w : ℤ) ≤ (mb : ℤ) - w ∨
      (w - s + D ≤ x2 + 1 ∧ δ 3 - (w : ℤ) ≤ (w : ℤ) - s + 1 - x2 - x3p))
    (hmid : ∀ h ∈ Finset.Icc 4 (D - 1),
      δ h - (w : ℤ) ≤ max (-1 : ℤ)
        (max (((x2 + min (gap2Q w bstar (h - 1)) y3p - 1 : ℕ) : ℤ) - w)
          (max (((y2 + min (gap2Q w bstar (h - 1)) x3p - 1 : ℕ) : ℤ) - w)
            (if h = 5 then (((x3p + y3p - 1 : ℕ) : ℤ) - w) else -1))))
    (hD_bd : δ D - (w : ℤ) ≤ max ((gap2Q w bstar 2 : ℤ) - 1 - w)
      (max (((x2 + min (gap2Q w bstar (D - 1)) y3p - 1 : ℕ) : ℤ) - w)
        (max (((y2 + min (gap2Q w bstar (D - 1)) x3p - 1 : ℕ) : ℤ) - w)
          (((x3p + y3p - 1 : ℕ) : ℤ) - w)))) :
    ∑ h ∈ Finset.Icc 1 D, (δ h - (w : ℤ)) ≤ 0 := by
  have hq2 := gap2Q_mul_le w bstar 2
  have hq3 := gap2Q_mul_le w bstar 3
  have hq4 := gap2Q_mul_le w bstar 4
  have hq33 := a2iii_q3_add_q3_le_w_of_bstar1 (w := w) hb1
  have hq25 := a2iii_q2_add_q5_le_w_of_bstar1 (w := w) hb1
  have hfit2 : 2 * s + x2 ≤ 2 * w + 1 := Nat.le_trans (Nat.le_add_right _ _) hfit
  have hx2q : x2 ≤ gap2Q w bstar 2 := a2iii_x2_le_q2 hs hfit2
  have hx3_x2 : x3p ≤ x2 := le_trans hx3 (min_le_left _ _)
  have hx3_q3 : x3p ≤ gap2Q w bstar 3 := le_trans hx3 (min_le_right _ _)
  have hy3_y2 : y3p ≤ y2 := le_trans hy3 (min_le_left _ _)
  have hy3_q3 : y3p ≤ gap2Q w bstar 3 := le_trans hy3 (min_le_right _ _)
  have h3' : (δ 3 - (w : ℤ) ≤ (x2 : ℤ) + y2 - 1 - w ∧
      δ 3 - (w : ℤ) ≤ (x2 : ℤ) + y2 - 1 - ((y3p - (2 * w + 2 - (2 * s + x2)) : ℕ) : ℤ) - w ∧
      (1 ≤ x3p → δ 3 - (w : ℤ) ≤ (x2 : ℤ) + y2 - 1 - ((x3p + t - mb - 1 : ℕ) : ℤ) - w)) ∨
      δ 3 - (w : ℤ) ≤ (mb : ℤ) - w ∨
      (w - s + D ≤ x2 + 1 ∧ δ 3 - (w : ℤ) ≤ (w : ℤ) - s + 1 - x2 - x3p) := by
    rcases h3 with ⟨a, b, c⟩ | h | h
    · left; refine ⟨by clear hmid hD_bd h1 h2; omega, by clear hmid hD_bd h1 h2; omega,
        fun hx => by have := c hx; clear hmid hD_bd h1 h2; omega⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hd1 : (δ 1 - (w : ℤ) ≤ (s : ℤ) - 1 - w ∧ t ≤ s) ∨ (δ 1 - (w : ℤ) ≤ (t : ℤ) - 1 - w ∧ s ≤ t) := by
    by_cases hst : t ≤ s
    · left; refine ⟨?_, hst⟩; have hm : (max s t : ℤ) = (s : ℤ) := max_eq_left (Int.ofNat_le.mpr hst); rwa [hm] at h1
    · right; refine ⟨?_, le_of_not_ge hst⟩; have hm : (max s t : ℤ) = (t : ℤ) := max_eq_right (Int.ofNat_le.mpr (le_of_not_ge hst)); rwa [hm] at h1
  have hb4 : δ 4 - (w : ℤ) ≤ -1 ∨ δ 4 - (w : ℤ) ≤ (x2 : ℤ) + y3p - 1 - w ∨ δ 4 - (w : ℤ) ≤ (y2 : ℤ) + x3p - 1 - w := by
    have h4le : 4 ≤ D - 1 := Nat.le_sub_one_of_lt (lt_of_lt_of_le (by decide : 4 < 5) hD)
    have hm := hmid 4 (Finset.mem_Icc.mpr ⟨le_rfl, h4le⟩)
    simp only [show (4 - 1 : ℕ) = 3 by rfl, show ¬(4 = 5) by decide, ↓reduceIte] at hm
    clear hmid hD_bd h1 h2 h3 h3' hd1
    rcases le_max_iff.mp hm with h | h
    · exact Or.inl h
    · rcases le_max_iff.mp h with h | h
      · exact Or.inr (Or.inl (by omega))
      · rcases le_max_iff.mp h with h | h
        · exact Or.inr (Or.inr (by omega))
        · exact Or.inl h
  have hD_ch_of_le : ∀ z : ℤ,
      z ≤ max ((gap2Q w bstar 2 : ℤ) - 1 - w)
        (max (((x2 + min (gap2Q w bstar 4) y3p - 1 : ℕ) : ℤ) - w)
          (max (((y2 + min (gap2Q w bstar 4) x3p - 1 : ℕ) : ℤ) - w)
            (((x3p + y3p - 1 : ℕ) : ℤ) - w))) →
      z ≤ (gap2Q w bstar 2 : ℤ) - 1 - w ∨
      (z ≤ (x2 : ℤ) + gap2Q w bstar 4 - 1 - w ∧ z ≤ (x2 : ℤ) + y3p - 1 - w) ∨
      (z ≤ (y2 : ℤ) + gap2Q w bstar 4 - 1 - w ∧ z ≤ (y2 : ℤ) + x3p - 1 - w) ∨
      z ≤ (x3p : ℤ) + y3p - 1 - w := by
    intro z hz
    clear hmid hD_bd h1 h2 h3 h3' hd1 hb4
    rcases le_max_iff.mp hz with h | h
    · exact Or.inl h
    · rcases le_max_iff.mp h with h | h
      · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
      · rcases le_max_iff.mp h with h | h
        · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
        · by_cases h0 : x3p + y3p = 0
          · exact Or.inl (by omega)
          · exact Or.inr (Or.inr (Or.inr (by omega)))
  have hD_le5 : δ D - (w : ℤ) ≤ max ((gap2Q w bstar 2 : ℤ) - 1 - w)
      (max (((x2 + min (gap2Q w bstar 4) y3p - 1 : ℕ) : ℤ) - w)
        (max (((y2 + min (gap2Q w bstar 4) x3p - 1 : ℕ) : ℤ) - w)
          (((x3p + y3p - 1 : ℕ) : ℤ) - w))) := by
    have h4le : 4 ≤ D - 1 := Nat.le_sub_one_of_lt (lt_of_lt_of_le (by decide : 4 < 5) hD)
    have hqDm1 : gap2Q w bstar (D - 1) ≤ gap2Q w bstar 4 := gap2Q_anti w bstar h4le
    have hmy : min (gap2Q w bstar (D - 1)) y3p ≤ min (gap2Q w bstar 4) y3p := min_le_min hqDm1 le_rfl
    have hmx : min (gap2Q w bstar (D - 1)) x3p ≤ min (gap2Q w bstar 4) x3p := min_le_min hqDm1 le_rfl
    clear hmid h1 h2 h3 h3' hd1 hb4 hD_ch_of_le
    refine le_trans hD_bd (max_le (le_max_left _ _) (max_le ?_ (max_le ?_ ?_)))
    · exact le_trans (by omega) (le_trans (le_max_left _ _) (le_max_right _ _))
    · exact le_trans (by omega) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    · exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  rw [a2iii_Icc_1_D_split hD]
  by_cases hD5 : D = 5
  · subst hD5
    rw [show (5 - 1 : ℕ) = 4 by rfl, Finset.Icc_self, Finset.sum_singleton]
    have hcore := gap2_a2iii_sub1_yle_core_bstar1 hD hw hb1 hq2 hq3 hq4 hx2D hs hsw hfit ht htw hy2q hbig
      hx3_x2 hx3_q3 hy3_y2 hy3_q3 hmb
      (δ 1 - (w : ℤ)) (δ 2 - (w : ℤ)) (δ 3 - (w : ℤ)) (δ 4 - (w : ℤ)) (δ 5 - (w : ℤ))
      hd1 h2 h3' hb4 (hD_ch_of_le _ hD_le5)
    linarith
  · have hD6 : 6 ≤ D := Nat.succ_le_of_lt (lt_of_le_of_ne hD (Ne.symm hD5))
    rw [a2iii_Icc_4_split hD6, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have h6_sum : ∑ h ∈ Finset.Icc 6 (D - 1), (δ h - (w : ℤ)) ≤ 0 := by
      refine Finset.sum_nonpos (fun h hh => ?_)
      have hh1 := (Finset.mem_Icc.mp hh).1; have hh2 := (Finset.mem_Icc.mp hh).2
      have h5le : 5 ≤ h - 1 := Nat.le_sub_one_of_lt (lt_of_lt_of_le (by decide : 5 < 6) hh1)
      have hqh : gap2Q w bstar (h - 1) ≤ gap2Q w bstar 5 := gap2Q_anti w bstar h5le
      have hmy : min (gap2Q w bstar (h - 1)) y3p ≤ gap2Q w bstar 5 := le_trans (min_le_left _ _) hqh
      have hmx : min (gap2Q w bstar (h - 1)) x3p ≤ gap2Q w bstar 5 := le_trans (min_le_left _ _) hqh
      have hm := hmid h (Finset.mem_Icc.mpr ⟨le_trans (by decide : 4 ≤ 6) hh1, hh2⟩)
      clear hmid hD_bd h1 h2 h3 h3' hd1 hb4 hD_ch_of_le hD_le5
      refine le_trans hm (max_le (by omega) (max_le (by omega) (max_le (by omega) ?_)))
      split_ifs <;> omega
    have hD0 : δ D - (w : ℤ) ≤ 0 := by
      have h5le : 5 ≤ D - 1 := Nat.le_sub_one_of_lt (lt_of_lt_of_le (by decide : 5 < 6) hD6)
      have hqDm1 : gap2Q w bstar (D - 1) ≤ gap2Q w bstar 5 := gap2Q_anti w bstar h5le
      have hmy : min (gap2Q w bstar (D - 1)) y3p ≤ gap2Q w bstar 5 := le_trans (min_le_left _ _) hqDm1
      have hmx : min (gap2Q w bstar (D - 1)) x3p ≤ gap2Q w bstar 5 := le_trans (min_le_left _ _) hqDm1
      clear hmid h1 h2 h3 h3' hd1 hb4 hD_ch_of_le hD_le5 h6_sum
      refine le_trans hD_bd (max_le (by omega) (max_le (by omega) (max_le (by omega) (by omega))))
    have h5D_le : (δ 5 - (w : ℤ)) + (δ D - (w : ℤ)) ≤ max ((gap2Q w bstar 2 : ℤ) - 1 - w)
        (max (((x2 + min (gap2Q w bstar 4) y3p - 1 : ℕ) : ℤ) - w)
          (max (((y2 + min (gap2Q w bstar 4) x3p - 1 : ℕ) : ℤ) - w)
            (((x3p + y3p - 1 : ℕ) : ℤ) - w))) := by
      have h5le : 5 ≤ D - 1 := Nat.le_sub_one_of_lt (lt_of_lt_of_le (by decide : 5 < 6) hD6)
      have h5 := hmid 5 (Finset.mem_Icc.mpr ⟨by decide, h5le⟩)
      simp only [show (5 - 1 : ℕ) = 4 by rfl, ↓reduceIte] at h5
      rcases le_max_iff.mp h5 with h5m1 | h5r
      · linarith [hD_le5]
      · exact le_trans (by linarith) (le_max_right _ _)
    have hcore := gap2_a2iii_sub1_yle_core_bstar1 hD hw hb1 hq2 hq3 hq4 hx2D hs hsw hfit ht htw hy2q hbig
      hx3_x2 hx3_q3 hy3_y2 hy3_q3 hmb
      (δ 1 - (w : ℤ)) (δ 2 - (w : ℤ)) (δ 3 - (w : ℤ)) (δ 4 - (w : ℤ)) ((δ 5 - (w : ℤ)) + (δ D - (w : ℤ)))
      hd1 h2 h3' hb4 (hD_ch_of_le _ h5D_le)
    linarith

private lemma a2iii_sub1_tail_bound {D w bstar : ℕ}
    (hD : 8 ≤ D) (hw : D + 1 ≤ w) (hb : 3 * bstar ≤ D - 1) :
    let e6 : ℤ := ((gap2Q w bstar 2 + gap2Q w bstar 5 - 1 - w : ℕ) : ℤ)
    let e7 : ℤ := ((gap2Q w bstar 2 + gap2Q w bstar 6 - 1 - w : ℕ) : ℤ)
    let e8 : ℤ := ((gap2Q w bstar 2 + gap2Q w bstar 7 - 1 - w : ℕ) : ℤ)
    let e9 : ℤ := ((gap2Q w bstar 2 + gap2Q w bstar 8 - 1 - w : ℕ) : ℤ)
    let e10 : ℤ := ((gap2Q w bstar 2 + gap2Q w bstar 9 - 1 - w : ℕ) : ℤ)
    let tail : ℤ := (if 7 ≤ D then e6 else 0) + (if 8 ≤ D then e7 else 0) +
      (if 9 ≤ D then e8 else 0) + (if 10 ≤ D then e9 else 0) +
      (if 11 ≤ D then e10 else 0) - ((D - 11 : ℕ) : ℤ)
    tail ≤ 1 ∧ 5 * tail ≤ -9 * (bstar : ℤ) + 55 := by
  intro e6 e7 e8 e9 e10 tail
  have hq2 := gap2Q_mul_le w bstar 2
  have hq5 := gap2Q_mul_le w bstar 5
  have hq6 := gap2Q_mul_le w bstar 6
  have hq7 := gap2Q_mul_le w bstar 7
  have hq8 := gap2Q_mul_le w bstar 8
  have hq9 := gap2Q_mul_le w bstar 9
  by_cases hD10 : D ≤ 10
  · have hb3 : bstar ≤ 3 := by omega
    have h70 : e7 = 0 := by dsimp only [e7]; omega
    have h80 : e8 = 0 := by dsimp only [e8]; omega
    have h90 : e9 = 0 := by dsimp only [e9]; omega
    have h100 : e10 = 0 := by dsimp only [e10]; omega
    have h6_1 : e6 ≤ 1 := by dsimp only [e6]; omega
    dsimp only [tail]
    simp only [show 7 ≤ D by omega, h70, h80, h90, h100, show D - 11 = 0 by omega,
      ite_self, Nat.cast_zero, add_zero, sub_zero, ↓reduceIte]
    exact ⟨h6_1, by linarith⟩
  · push Not at hD10
    have h := a2iii_tail_6_10_le_one hD10 hw hb
    dsimp only [tail]
    simp only [show 7 ≤ D by omega, show 8 ≤ D by omega, show 9 ≤ D by omega,
      show 10 ≤ D by omega, show 11 ≤ D by omega, ↓reduceIte]
    exact ⟨h.1, by linarith [h.2]⟩

set_option maxHeartbeats 800000 in
private lemma a2iii_sub1_sum_4_le {D w bstar x2 y2 x3p y3p : ℕ}
    (hD : 8 ≤ D) (hw : D + 1 ≤ w) (hb : 3 * bstar ≤ D - 1)
    (hx2q : x2 ≤ gap2Q w bstar 2) (hy2q : y2 ≤ gap2Q w bstar 2)
    (hx3_q3 : x3p ≤ gap2Q w bstar 3) (hy3_q3 : y3p ≤ gap2Q w bstar 3)
    (δ : ℕ → ℤ)
    (hmid : ∀ h ∈ Finset.Icc 4 (D - 1),
      δ h - (w : ℤ) ≤ max (-1 : ℤ)
        (max (((x2 + min (gap2Q w bstar (h - 1)) y3p - 1 : ℕ) : ℤ) - w)
          (max (((y2 + min (gap2Q w bstar (h - 1)) x3p - 1 : ℕ) : ℤ) - w)
            (if h = 5 then (((x3p + y3p - 1 : ℕ) : ℤ) - w)
             else if h = 6 then max (((min x3p (gap2Q w bstar 4) + y3p - 1 : ℕ) : ℤ) - w)
               (((x3p + min y3p (gap2Q w bstar 4) - 1 : ℕ) : ℤ) - w)
             else -1)))) :
    ∃ tail : ℤ, (tail ≤ 1 ∧ 5 * tail ≤ -9 * (bstar : ℤ) + 55) ∧
      ∑ h ∈ Finset.Icc 4 (D - 1), (δ h - (w : ℤ)) ≤ (δ 4 - (w : ℤ)) + (δ 5 - (w : ℤ)) + tail := by
  have hq34 := a2iii_q3_add_q4_le (bstar := bstar) (le_trans (by decide : 6 ≤ 9) (le_trans (Nat.succ_le_succ hD) hw))
  have hD5 : 5 ≤ D := le_trans (by decide : 5 ≤ 8) hD
  have h11 : ∀ h ∈ Finset.Icc 11 (D - 1), δ h - (w : ℤ) ≤ -1 := fun h hh => by
    have hh1 := (Finset.mem_Icc.mp hh).1; have hh2 := (Finset.mem_Icc.mp hh).2
    have hD11 : 11 ≤ D := Nat.le_of_lt (Nat.lt_of_le_of_lt hh1 (Nat.lt_of_le_of_lt hh2 (Nat.sub_lt (lt_of_lt_of_le (by decide) hD) (by decide))))
    have hqh : gap2Q w bstar (h - 1) ≤ gap2Q w bstar 10 := gap2Q_anti w bstar (Nat.le_sub_one_of_lt (lt_of_lt_of_le (by decide : 10 < 11) hh1))
    have hq210 := a2iii_q2_add_q10_le_w hD11 hw hb
    have hm := hmid h (Finset.mem_Icc.mpr ⟨le_trans (by decide : 4 ≤ 11) hh1, hh2⟩)
    clear hmid
    refine le_trans hm (max_le le_rfl (max_le (by omega) (max_le (by omega) ?_)))
    split_ifs <;> omega
  have htail := a2iii_sum_Icc_4_split hD5 (fun h => δ h - (w : ℤ)) h11
  have hstep : ∀ k (hk : 6 ≤ k) (hkD : k ≤ D - 1),
      δ k - (w : ℤ) ≤ ((gap2Q w bstar 2 + gap2Q w bstar (k - 1) - 1 - w : ℕ) : ℤ) := fun k hk hkD => by
    have hm := hmid k (Finset.mem_Icc.mpr ⟨le_trans (by decide : 4 ≤ 6) hk, hkD⟩)
    have hne5 : ¬(k = 5) := by omega
    simp only [hne5, ↓reduceIte] at hm
    clear hmid h11 htail
    refine le_trans hm (max_le (by omega) (max_le (by omega) (max_le (by omega) ?_)))
    split_ifs with h6
    · subst h6; simp only [show (6 - 1 : ℕ) = 5 by rfl]; refine max_le (by omega) (by omega)
    · omega
  have h410 := a2iii_sum_Icc_4_10_bound hD5 (fun h => δ h - (w : ℤ))
    (δ 4 - (w : ℤ)) (δ 5 - (w : ℤ))
    ((gap2Q w bstar 2 + gap2Q w bstar 5 - 1 - w : ℕ) : ℤ)
    ((gap2Q w bstar 2 + gap2Q w bstar 6 - 1 - w : ℕ) : ℤ)
    ((gap2Q w bstar 2 + gap2Q w bstar 7 - 1 - w : ℕ) : ℤ)
    ((gap2Q w bstar 2 + gap2Q w bstar 8 - 1 - w : ℕ) : ℤ)
    ((gap2Q w bstar 2 + gap2Q w bstar 9 - 1 - w : ℕ) : ℤ)
    (fun _ => le_rfl) (fun _ => le_rfl)
    (fun hh => hstep 6 le_rfl hh) (fun hh => hstep 7 (by decide) hh)
    (fun hh => hstep 8 (by decide) hh) (fun hh => hstep 9 (by decide) hh)
    (fun hh => hstep 10 (by decide) hh)
  simp only [le_trans (by decide : 6 ≤ 8) hD, ↓reduceIte] at h410
  refine ⟨_, a2iii_sub1_tail_bound hD hw hb, by linarith⟩

set_option maxHeartbeats 600000 in
/-- **Case A2-III Subcase III.1 (`y_2 ≤ q_2`, `w + 1 < x_2 + y_2`, `D ≥ 8`, `3 * b* ≤ D - 1`)**. -/
theorem gap2_a2iii_sub1_yle_large {D w bstar s t x2 y2 x3p y3p mb : ℕ}
    (hD : 8 ≤ D) (hw : D + 1 ≤ w) (hb : 3 * bstar ≤ D - 1)
    (hx2D : D - 1 ≤ x2) (hs : x2 ≤ s) (hsw : s ≤ w) (hfit : 2 * s + x2 + x3p ≤ 2 * w + 1)
    (ht : y2 ≤ t) (htw : t ≤ w) (hy2q : y2 ≤ gap2Q w bstar 2) (hbig : w + 1 < x2 + y2)
    (hx3 : x3p ≤ min x2 (gap2Q w bstar 3)) (hy3 : y3p ≤ min y2 (gap2Q w bstar 3))
    (hmb : 3 * mb ≤ 2 * w + 1 + (t - y2))
    (δ : ℕ → ℤ)
    (h1 : δ 1 - (w : ℤ) ≤ (max s t : ℤ) - 1 - w)
    (h2 : δ 2 - (w : ℤ) ≤ (mb : ℤ) - w ∨
      (w - s + D ≤ x2 + 1 ∧ t + x2 ≤ s + y2 ∧ δ 2 - (w : ℤ) ≤ (w : ℤ) - s + 1 - x2))
    (h3 : (δ 3 - (w : ℤ) ≤ ((x2 + y2 - 1 : ℕ) : ℤ) - w ∧
        δ 3 - (w : ℤ) ≤ ((x2 + y2 - 1 : ℕ) : ℤ) - ((y3p - (2 * w + 2 - (2 * s + x2)) : ℕ) : ℤ) - w ∧
        (1 ≤ x3p → δ 3 - (w : ℤ) ≤ ((x2 + y2 - 1 : ℕ) : ℤ) - ((x3p + t - mb - 1 : ℕ) : ℤ) - w)) ∨
      δ 3 - (w : ℤ) ≤ (mb : ℤ) - w ∨
      (w - s + D ≤ x2 + 1 ∧ δ 3 - (w : ℤ) ≤ (w : ℤ) - s + 1 - x2 - x3p))
    (hmid : ∀ h ∈ Finset.Icc 4 (D - 1),
      δ h - (w : ℤ) ≤ max (-1 : ℤ)
        (max (((x2 + min (gap2Q w bstar (h - 1)) y3p - 1 : ℕ) : ℤ) - w)
          (max (((y2 + min (gap2Q w bstar (h - 1)) x3p - 1 : ℕ) : ℤ) - w)
            (if h = 5 then (((x3p + y3p - 1 : ℕ) : ℤ) - w)
             else if h = 6 then max (((min x3p (gap2Q w bstar 4) + y3p - 1 : ℕ) : ℤ) - w)
               (((x3p + min y3p (gap2Q w bstar 4) - 1 : ℕ) : ℤ) - w)
             else -1))))
    (hD_bd : δ D - (w : ℤ) ≤ max ((gap2Q w bstar 2 : ℤ) - 1 - w)
      (min (((gap2Q w bstar 3 + gap2Q w bstar 6 - 1 : ℕ) : ℤ) - w) (((x3p + y3p - 1 : ℕ) : ℤ) - w))) :
    ∑ h ∈ Finset.Icc 1 D, (δ h - (w : ℤ)) ≤ 0 := by
  have hq2 := gap2Q_mul_le w bstar 2
  have hq3 := gap2Q_mul_le w bstar 3
  have hq4 := gap2Q_mul_le w bstar 4
  have hq6 := gap2Q_mul_le w bstar 6
  have hfit2 : 2 * s + x2 ≤ 2 * w + 1 := Nat.le_trans (Nat.le_add_right _ _) hfit
  have hx2q : x2 ≤ gap2Q w bstar 2 := a2iii_x2_le_q2 hs hfit2
  have hx3_x2 : x3p ≤ x2 := le_trans hx3 (min_le_left _ _)
  have hx3_q3 : x3p ≤ gap2Q w bstar 3 := le_trans hx3 (min_le_right _ _)
  have hy3_y2 : y3p ≤ y2 := le_trans hy3 (min_le_left _ _)
  have hy3_q3 : y3p ≤ gap2Q w bstar 3 := le_trans hy3 (min_le_right _ _)
  have h3' : (δ 3 - (w : ℤ) ≤ (x2 : ℤ) + y2 - 1 - w ∧
      δ 3 - (w : ℤ) ≤ (x2 : ℤ) + y2 - 1 - ((y3p - (2 * w + 2 - (2 * s + x2)) : ℕ) : ℤ) - w ∧
      (1 ≤ x3p → δ 3 - (w : ℤ) ≤ (x2 : ℤ) + y2 - 1 - ((x3p + t - mb - 1 : ℕ) : ℤ) - w)) ∨
      δ 3 - (w : ℤ) ≤ (mb : ℤ) - w ∨
      (w - s + D ≤ x2 + 1 ∧ δ 3 - (w : ℤ) ≤ (w : ℤ) - s + 1 - x2 - x3p) := by
    rcases h3 with ⟨a, b, c⟩ | h | h
    · left; refine ⟨by clear hmid hD_bd h1 h2; omega, by clear hmid hD_bd h1 h2; omega,
        fun hx => by have := c hx; clear hmid hD_bd h1 h2; omega⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hD5 : 5 ≤ D := le_trans (by decide : 5 ≤ 8) hD
  rw [a2iii_Icc_1_D_split hD5]
  obtain ⟨tail, htail_bd, hsum_split⟩ := a2iii_sub1_sum_4_le hD hw hb hx2q hy2q hx3_q3 hy3_q3 δ hmid
  have hd1 : (δ 1 - (w : ℤ) ≤ (s : ℤ) - 1 - w ∧ t ≤ s) ∨ (δ 1 - (w : ℤ) ≤ (t : ℤ) - 1 - w ∧ s ≤ t) := by
    by_cases hst : t ≤ s
    · left; refine ⟨?_, hst⟩; have hm : (max s t : ℤ) = (s : ℤ) := max_eq_left (Int.ofNat_le.mpr hst); rwa [hm] at h1
    · right; refine ⟨?_, le_of_not_ge hst⟩; have hm : (max s t : ℤ) = (t : ℤ) := max_eq_right (Int.ofNat_le.mpr (le_of_not_ge hst)); rwa [hm] at h1
  have hb4 : δ 4 - (w : ℤ) ≤ -1 ∨ δ 4 - (w : ℤ) ≤ (x2 : ℤ) + y3p - 1 - w ∨ δ 4 - (w : ℤ) ≤ (y2 : ℤ) + x3p - 1 - w := by
    have h4le : 4 ≤ D - 1 := Nat.le_sub_one_of_lt (lt_of_lt_of_le (by decide : 4 < 8) hD)
    have hm := hmid 4 (Finset.mem_Icc.mpr ⟨le_rfl, h4le⟩)
    simp only [show (4 - 1 : ℕ) = 3 by rfl, show ¬(4 = 5) by decide, show ¬(4 = 6) by decide, ↓reduceIte] at hm
    clear hmid hD_bd h1 h2 h3 h3' hsum_split htail_bd hd1
    rcases le_max_iff.mp hm with h | h
    · exact Or.inl h
    · rcases le_max_iff.mp h with h | h
      · exact Or.inr (Or.inl (by omega))
      · rcases le_max_iff.mp h with h | h
        · exact Or.inr (Or.inr (by omega))
        · exact Or.inl h
  have hb5 : δ 5 - (w : ℤ) ≤ -1 ∨
      (δ 5 - (w : ℤ) ≤ (x2 : ℤ) + gap2Q w bstar 4 - 1 - w ∧ δ 5 - (w : ℤ) ≤ (x2 : ℤ) + y3p - 1 - w) ∨
      (δ 5 - (w : ℤ) ≤ (y2 : ℤ) + gap2Q w bstar 4 - 1 - w ∧ δ 5 - (w : ℤ) ≤ (y2 : ℤ) + x3p - 1 - w) ∨
      δ 5 - (w : ℤ) ≤ (x3p : ℤ) + y3p - 1 - w := by
    have h5le : 5 ≤ D - 1 := Nat.le_sub_one_of_lt (lt_of_lt_of_le (by decide : 5 < 8) hD)
    have hm := hmid 5 (Finset.mem_Icc.mpr ⟨by decide, h5le⟩)
    simp only [show (5 - 1 : ℕ) = 4 by rfl, ↓reduceIte] at hm
    clear hmid hD_bd h1 h2 h3 h3' hsum_split htail_bd hd1 hb4
    rcases le_max_iff.mp hm with h | h
    · exact Or.inl h
    · rcases le_max_iff.mp h with h | h
      · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
      · rcases le_max_iff.mp h with h | h
        · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
        · by_cases h0 : x3p + y3p = 0
          · exact Or.inl (by omega)
          · exact Or.inr (Or.inr (Or.inr (by omega)))
  have hbD_u : δ D - (w : ℤ) ≤ (gap2Q w bstar 2 : ℤ) - 1 - w ∨
      (δ D - (w : ℤ) ≤ (gap2Q w bstar 3 : ℤ) + gap2Q w bstar 6 - 1 - w ∧ δ D - (w : ℤ) ≤ (x3p : ℤ) + y3p - 1 - w) := by
    clear hmid h1 h2 h3 h3' hsum_split htail_bd hd1 hb4 hb5
    rcases le_max_iff.mp hD_bd with h | h
    · exact Or.inl h
    · by_cases h0 : x3p + y3p = 0
      · exact Or.inl (by omega)
      · exact Or.inr ⟨by omega, by omega⟩
  have hcore : (δ 1 - (w : ℤ)) + (δ 2 - (w : ℤ)) + (δ 3 - (w : ℤ)) + (δ 4 - (w : ℤ)) + (δ 5 - (w : ℤ)) + tail + (δ D - (w : ℤ)) ≤ 0 := by
    rcases h3' with h3_22 | h3_alt
    · rcases h2 with h2_mb | ⟨hws2, htx2, h2_iso⟩
      · exact gap2_a2iii_sub1_yle_core_large_h2_mb hD hw hb hq2 hq3 hq4 hq6 hx2D hs hsw hfit
          ht htw hy2q hbig hx3_x2 hx3_q3 hy3_y2 hy3_q3 hmb
          (δ 1 - (w : ℤ)) (δ 2 - (w : ℤ)) (δ 3 - (w : ℤ)) (δ 4 - (w : ℤ)) (δ 5 - (w : ℤ)) (δ D - (w : ℤ)) tail
          hd1 h2_mb h3_22 hb4 hb5 htail_bd.1 htail_bd.2 hbD_u
      · exact gap2_a2iii_sub1_yle_core_large_h2_iso hD hw hb hq2 hq3 hq4 hq6 hx2D hs hsw hfit
          ht htw hy2q hbig hx3_x2 hx3_q3 hy3_y2 hy3_q3 hmb
          (δ 1 - (w : ℤ)) (δ 2 - (w : ℤ)) (δ 3 - (w : ℤ)) (δ 4 - (w : ℤ)) (δ 5 - (w : ℤ)) (δ D - (w : ℤ)) tail
          hd1 hws2 htx2 h2_iso h3_22 hb4 hb5 htail_bd.1 htail_bd.2 hbD_u
    · exact gap2_a2iii_sub1_yle_core_large_alt hD hw hb hq2 hq3 hq4 hq6 hx2D hs hsw hfit
        ht htw hy2q hbig hx3_x2 hx3_q3 hy3_y2 hy3_q3 hmb
        (δ 1 - (w : ℤ)) (δ 2 - (w : ℤ)) (δ 3 - (w : ℤ)) (δ 4 - (w : ℤ)) (δ 5 - (w : ℤ)) (δ D - (w : ℤ)) tail
        hd1 h2 h3_alt hb4 hb5 htail_bd.1 htail_bd.2 hbD_u
  linarith

/-! ### 4. Subcase III.2 when `b₁ = 3`, `Ma = 1`, `b* ≤ 1` (ALL `D ≥ 5`, ZERO Bonus!) -/

set_option maxHeartbeats 800000 in
private lemma gap2_a2iii_b1_3_ma1_core_le {w bstar q2 q3 s t x2 x3 x4 x5 y2 y3p mb : ℕ}
    (hw : 6 ≤ w) (hb1 : bstar ≤ 1)
    (hq2 : 3 * q2 ≤ 2 * w + 1 + bstar) (hq3 : 4 * q3 ≤ 2 * w + 1 + bstar)
    (hs : x2 ≤ s) (hsw : s ≤ w) (hx3 : x3 ≤ x2) (hx4 : x4 ≤ x3) (hx5 : x5 ≤ x4)
    (hfit : 2 * s + x2 + x3 + x4 + x5 ≤ 2 * w + 1)
    (ht : y2 ≤ t) (htw : t ≤ w) (hy2q : y2 ≤ q2) (hy3_y2 : y3p ≤ y2) (hy3_q3 : y3p ≤ q3)
    (hmb : 3 * mb ≤ 2 * w + 1 + (t - y2))
    (d1 d2 d3 d4 d5 dD : ℤ)
    (hd1 : d1 ≤ -1)
    (h23 : ((d2 ≤ (s : ℤ) + y2 - 1 - w ∧ d2 ≤ (w : ℤ) - s + 1 - x2 - x3 - x4) ∧
        ((d3 ≤ (x2 : ℤ) + y2 - 1 - w ∧
          d3 ≤ (x2 : ℤ) + y2 - 1 - ((y3p - (2 * w + 2 - (2 * s + x2 + x3 + x4)) : ℕ) : ℤ) - w ∧
          (1 ≤ x3 → d3 ≤ (x2 : ℤ) + y2 - 1 - ((x3 + t - mb - 1 : ℕ) : ℤ) - w)) ∨
         (1 ≤ x3 ∧ d3 ≤ (mb : ℤ) - w) ∨ (x2 + y2 ≤ t ∧ d3 ≤ -1))) ∨
      (s + y2 ≤ x2 + t ∧ ((1 ≤ x2 ∧ d2 ≤ (mb : ℤ) - w) ∨ (x2 = 0 ∧ d2 ≤ -1)) ∧
        d3 ≤ (s : ℤ) + y3p - 1 - w ∧ d3 ≤ (w : ℤ) - s + 1 - x2 - x3 - x4))
    (hd4 : d4 ≤ -1 ∨ d4 ≤ (x3 : ℤ) + y2 - 1 - w ∨ d4 ≤ (x2 : ℤ) + y3p - 1 - w)
    (hd5D : (d5 = 0 ∧ (dD ≤ (x4 : ℤ) + y2 - 1 - w ∨ dD ≤ (x3 : ℤ) + y3p - 1 - w)) ∨
      ((d5 ≤ -1 ∨ d5 ≤ (x4 : ℤ) + y2 - 1 - w ∨ d5 ≤ (x3 : ℤ) + y3p - 1 - w) ∧
       (dD ≤ (x5 : ℤ) + y2 - 1 - w ∨ dD ≤ (x4 : ℤ) + y3p - 1 - w))) :
    d1 + d2 + d3 + d4 + d5 + dD ≤ 0 := by
  have hw' : (6 : ℤ) ≤ w := by exact_mod_cast hw
  have hb1' : (bstar : ℤ) ≤ 1 := by exact_mod_cast hb1
  have hq2' : 3 * (q2 : ℤ) ≤ 2 * w + 1 + bstar := by exact_mod_cast hq2
  have hq3' : 4 * (q3 : ℤ) ≤ 2 * w + 1 + bstar := by exact_mod_cast hq3
  have hs' : (x2 : ℤ) ≤ s := by exact_mod_cast hs
  have hsw' : (s : ℤ) ≤ w := by exact_mod_cast hsw
  have hx3' : (x3 : ℤ) ≤ x2 := by exact_mod_cast hx3
  have hx4' : (x4 : ℤ) ≤ x3 := by exact_mod_cast hx4
  have hx5' : (x5 : ℤ) ≤ x4 := by exact_mod_cast hx5
  have hfit' : 2 * (s : ℤ) + x2 + x3 + x4 + x5 ≤ 2 * w + 1 := by exact_mod_cast hfit
  have ht' : (y2 : ℤ) ≤ t := by exact_mod_cast ht
  have htw' : (t : ℤ) ≤ w := by exact_mod_cast htw
  have hy2q' : (y2 : ℤ) ≤ q2 := by exact_mod_cast hy2q
  have hy3_y2' : (y3p : ℤ) ≤ y2 := by exact_mod_cast hy3_y2
  have hy3_q3' : (y3p : ℤ) ≤ q3 := by exact_mod_cast hy3_q3
  have hmb' : 3 * (mb : ℤ) ≤ 2 * w + 1 + t - y2 := by
    have h1' : (3 * mb : ℤ) ≤ ((2 * w + 1 + (t - y2) : ℕ) : ℤ) := by exact_mod_cast hmb
    push_cast [Nat.cast_sub ht] at h1'; linarith
  have hx5_nn : (0 : ℤ) ≤ x5 := Nat.cast_nonneg _
  have hy3_nn : (0 : ℤ) ≤ y3p := Nat.cast_nonneg _
  have hb_nn : (0 : ℤ) ≤ bstar := Nat.cast_nonneg _
  have h23' : ((d2 ≤ (s : ℤ) + y2 - 1 - w ∧ d2 ≤ (w : ℤ) - s + 1 - x2 - x3 - x4) ∧
      ((d3 ≤ (x2 : ℤ) + y2 - 1 - w ∧
        (d3 ≤ (x2 : ℤ) + y2 - 1 - (y3p - (2 * w + 2 - (2 * s + x2 + x3 + x4))) - w ∨
          (y3p : ℤ) ≤ 2 * w + 2 - (2 * s + x2 + x3 + x4)) ∧
        ((x3 : ℤ) = 0 ∨ d3 ≤ (x2 : ℤ) + y2 - x3 - t + mb - w ∨ (x3 : ℤ) + t ≤ mb)) ∨
       d3 ≤ (mb : ℤ) - w ∨ ((x2 : ℤ) + y2 ≤ t ∧ d3 ≤ -1))) ∨
      ((s : ℤ) + y2 ≤ x2 + t ∧ (d2 ≤ (mb : ℤ) - w ∨ ((x2 : ℤ) = 0 ∧ d2 ≤ -1)) ∧
        d3 ≤ (s : ℤ) + y3p - 1 - w ∧ d3 ≤ (w : ℤ) - s + 1 - x2 - x3 - x4) := by
    rcases h23 with ⟨⟨h2a, h2b⟩, ⟨h30, h3a, h3b⟩ | ⟨_, h3m⟩ | ⟨hxy, h3m⟩⟩ | ⟨hopt, h2c, h3a, h3b⟩
    · left; refine ⟨⟨h2a, h2b⟩, Or.inl ⟨h30, ?_, ?_⟩⟩
      · by_cases hpa : 2 * w + 2 - (2 * s + x2 + x3 + x4) ≤ y3p
        · left
          have hsub : ((y3p - (2 * w + 2 - (2 * s + x2 + x3 + x4)) : ℕ) : ℤ) =
              (y3p : ℤ) - (2 * w + 2 - (2 * s + x2 + x3 + x4)) := by
            rw [Nat.cast_sub hpa, Nat.cast_sub (by omega : 2 * s + x2 + x3 + x4 ≤ 2 * w + 2)]; push_cast; ring
          linarith
        · right
          have h1' : (y3p : ℤ) ≤ ((2 * w + 2 - (2 * s + x2 + x3 + x4) : ℕ) : ℤ) := by
            exact_mod_cast (le_of_not_ge hpa)
          rw [Nat.cast_sub (by omega : 2 * s + x2 + x3 + x4 ≤ 2 * w + 2)] at h1'; push_cast at h1'; linarith
      · by_cases hx0 : x3 = 0
        · exact Or.inl (by exact_mod_cast hx0)
        · have h3bv := h3b (by omega)
          by_cases hsub : mb + 1 ≤ x3 + t
          · right; left
            have heq : ((x3 + t - mb - 1 : ℕ) : ℤ) = (x3 : ℤ) + t - mb - 1 := by
              rw [show x3 + t - mb - 1 = (x3 + t) - (mb + 1) by omega, Nat.cast_sub hsub]; push_cast; ring
            linarith
          · right; right
            have h1' : ((x3 + t : ℕ) : ℤ) ≤ (mb : ℤ) := by exact_mod_cast (show x3 + t ≤ mb by omega)
            push_cast at h1'; linarith
    · exact Or.inl ⟨⟨h2a, h2b⟩, Or.inr (Or.inl h3m)⟩
    · exact Or.inl ⟨⟨h2a, h2b⟩, Or.inr (Or.inr ⟨by exact_mod_cast hxy, h3m⟩)⟩
    · right; refine ⟨by exact_mod_cast hopt, ?_, h3a, h3b⟩
      rcases h2c with ⟨_, h⟩ | ⟨h0, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨by exact_mod_cast h0, h⟩
  clear hw hb1 hq2 hq3 hs hsw hx3 hx4 hx5 hfit ht htw hy2q hy3_y2 hy3_q3 hmb h23
  rcases hd5D with ⟨rfl, hD_c⟩ | ⟨h5_c, hD_c⟩
  · rcases h23' with ⟨⟨h2a, h2b⟩, ⟨h30, h3a, h3b⟩ | h3m | ⟨hxy, h3m⟩⟩ | ⟨hopt, h2c, h3a, h3b⟩
    · rcases h3a with h3a | h3a <;> rcases h3b with hx0 | h3b | h3b <;>
        rcases hd4 with h4 | h4 | h4 <;> rcases hD_c with hDv | hDv <;> linarith
    · rcases hd4 with h4 | h4 | h4 <;> rcases hD_c with hDv | hDv <;> linarith
    · rcases hd4 with h4 | h4 | h4 <;> rcases hD_c with hDv | hDv <;> linarith
    · rcases h2c with h2 | ⟨hx0, h2⟩ <;> rcases hd4 with h4 | h4 | h4 <;> rcases hD_c with hDv | hDv <;> linarith
  · rcases h23' with ⟨⟨h2a, h2b⟩, ⟨h30, h3a, h3b⟩ | h3m | ⟨hxy, h3m⟩⟩ | ⟨hopt, h2c, h3a, h3b⟩
    · rcases h3a with h3a | h3a <;> rcases h3b with hx0 | h3b | h3b <;>
        rcases hd4 with h4 | h4 | h4 <;> rcases h5_c with h5 | h5 | h5 <;> rcases hD_c with hDv | hDv <;> linarith
    · rcases hd4 with h4 | h4 | h4 <;> rcases h5_c with h5 | h5 | h5 <;> rcases hD_c with hDv | hDv <;> linarith
    · rcases hd4 with h4 | h4 | h4 <;> rcases h5_c with h5 | h5 | h5 <;> rcases hD_c with hDv | hDv <;> linarith
    · rcases h2c with h2 | ⟨hx0, h2⟩ <;> rcases hd4 with h4 | h4 | h4 <;>
        rcases h5_c with h5 | h5 | h5 <;> rcases hD_c with hDv | hDv <;> linarith

private lemma gap2_a2iii_b1_3_ma1_core_gt {w bstar q2 q3 s x2 x3 x4 y3p mb : ℕ}
    (hw : 6 ≤ w) (hb1 : bstar ≤ 1)
    (hq2 : 3 * q2 ≤ 2 * w + 1 + bstar) (hq2_lo : 2 * w + 1 + bstar ≤ 3 * q2 + 2)
    (hq3 : 4 * q3 ≤ 2 * w + 1 + bstar)
    (hs : x2 ≤ s) (hsw : s ≤ w) (hx3 : x3 ≤ x2) (hx4 : x4 ≤ x3)
    (hfit : 2 * s + x2 + x3 + x4 ≤ 2 * w + 1)
    (hy3_q3 : y3p ≤ q3) (hmb : 3 * mb ≤ 3 * w - q2)
    (d1 d2 d3 d4 d5 : ℤ)
    (hd1 : d1 ≤ -1)
    (h23 : (d2 ≤ (q2 : ℤ) - w ∧ d3 ≤ -1) ∨
      (s + q2 + 1 ≤ x2 + w ∧ ((1 ≤ x2 ∧ d2 ≤ (mb : ℤ) - w) ∨ (x2 = 0 ∧ d2 ≤ -1)) ∧
        d3 ≤ (s : ℤ) + y3p - 1 - w ∧ d3 ≤ (w : ℤ) - s + 1 - x2 - x3 - x4))
    (hd4 : d4 ≤ -1 ∨ d4 ≤ (x2 : ℤ) + y3p - 1 - w)
    (hd5 : d5 ≤ -1 ∨ d5 ≤ (x3 : ℤ) + y3p - 1 - w) :
    d1 + d2 + d3 + d4 + d5 ≤ 0 := by
  have hw' : (6 : ℤ) ≤ w := by exact_mod_cast hw
  have hb1' : (bstar : ℤ) ≤ 1 := by exact_mod_cast hb1
  have hq2' : 3 * (q2 : ℤ) ≤ 2 * w + 1 + bstar := by exact_mod_cast hq2
  have hq2_lo' : 2 * (w : ℤ) + 1 + bstar ≤ 3 * q2 + 2 := by exact_mod_cast hq2_lo
  have hq3' : 4 * (q3 : ℤ) ≤ 2 * w + 1 + bstar := by exact_mod_cast hq3
  have hs' : (x2 : ℤ) ≤ s := by exact_mod_cast hs
  have hsw' : (s : ℤ) ≤ w := by exact_mod_cast hsw
  have hx3' : (x3 : ℤ) ≤ x2 := by exact_mod_cast hx3
  have hx4' : (x4 : ℤ) ≤ x3 := by exact_mod_cast hx4
  have hfit' : 2 * (s : ℤ) + x2 + x3 + x4 ≤ 2 * w + 1 := by exact_mod_cast hfit
  have hy3_q3' : (y3p : ℤ) ≤ q3 := by exact_mod_cast hy3_q3
  have hmb' : 3 * (mb : ℤ) ≤ 3 * w - q2 := by
    have hq2w : q2 ≤ 3 * w := by omega
    have h1' : (3 * mb : ℤ) ≤ ((3 * w - q2 : ℕ) : ℤ) := by exact_mod_cast hmb
    push_cast [Nat.cast_sub hq2w] at h1'; linarith
  have hx4_nn : (0 : ℤ) ≤ x4 := Nat.cast_nonneg _
  have hy3_nn : (0 : ℤ) ≤ y3p := Nat.cast_nonneg _
  have hb_nn : (0 : ℤ) ≤ bstar := Nat.cast_nonneg _
  have h23' : (d2 ≤ (q2 : ℤ) - w ∧ d3 ≤ -1) ∨
      ((s : ℤ) + q2 + 1 ≤ x2 + w ∧ (d2 ≤ (mb : ℤ) - w ∨ ((x2 : ℤ) = 0 ∧ d2 ≤ -1)) ∧
        d3 ≤ (s : ℤ) + y3p - 1 - w ∧ d3 ≤ (w : ℤ) - s + 1 - x2 - x3 - x4) := by
    rcases h23 with h | ⟨hopt, h2c, h3a, h3b⟩
    · exact Or.inl h
    · right; refine ⟨by exact_mod_cast hopt, ?_, h3a, h3b⟩
      rcases h2c with ⟨_, h⟩ | ⟨h0, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨by exact_mod_cast h0, h⟩
  clear hw hb1 hq2 hq2_lo hq3 hs hsw hx3 hx4 hfit hy3_q3 hmb h23
  rcases h23' with ⟨h2, h3⟩ | ⟨hopt, h2c, h3a, h3b⟩
  · rcases hd4 with h4 | h4 <;> rcases hd5 with h5 | h5 <;> linarith
  · rcases h2c with h2 | ⟨hx0, h2⟩ <;> rcases hd4 with h4 | h4 <;> rcases hd5 with h5 | h5 <;> linarith

/-- **Case A2-III Subcase III.2 (`b₁ = 3`, `Ma = 1`, `b* ≤ 1`, `y_2 ≤ q_2`)**:
handles ALL `D ≥ 5, w ≥ D + 1`, ZERO Bonus! -/
theorem gap2_a2iii_sub2_b1_3_ma1_le {D w bstar s t x2 x3 x4 x5 y2 y3p mb : ℕ}
    (hD : 5 ≤ D) (hw : D + 1 ≤ w) (hb1 : bstar ≤ 1)
    (hs : x2 ≤ s) (hsw : s ≤ w) (hx3 : x3 ≤ x2) (hx4 : x4 ≤ x3) (hx5 : x5 ≤ x4)
    (hfit : 2 * s + x2 + x3 + x4 + x5 ≤ 2 * w + 1)
    (ht : y2 ≤ t) (htw : t ≤ w) (hy2q : y2 ≤ gap2Q w bstar 2)
    (hy3_y2 : y3p ≤ y2) (hy3_q3 : y3p ≤ gap2Q w bstar 3)
    (hmb : 3 * mb ≤ 2 * w + 1 + (t - y2))
    (δ : ℕ → ℤ)
    (h1 : δ 1 - (w : ℤ) ≤ -1)
    (h23 : ((δ 2 - (w : ℤ) ≤ (s : ℤ) + y2 - 1 - w ∧ δ 2 - (w : ℤ) ≤ (w : ℤ) - s + 1 - x2 - x3 - x4) ∧
        ((δ 3 - (w : ℤ) ≤ (x2 : ℤ) + y2 - 1 - w ∧
          δ 3 - (w : ℤ) ≤ (x2 : ℤ) + y2 - 1 - ((y3p - (2 * w + 2 - (2 * s + x2 + x3 + x4)) : ℕ) : ℤ) - w ∧
          (1 ≤ x3 → δ 3 - (w : ℤ) ≤ (x2 : ℤ) + y2 - 1 - ((x3 + t - mb - 1 : ℕ) : ℤ) - w)) ∨
         (1 ≤ x3 ∧ δ 3 - (w : ℤ) ≤ (mb : ℤ) - w) ∨ (x2 + y2 ≤ t ∧ δ 3 - (w : ℤ) ≤ -1))) ∨
      (s + y2 ≤ x2 + t ∧ ((1 ≤ x2 ∧ δ 2 - (w : ℤ) ≤ (mb : ℤ) - w) ∨ (x2 = 0 ∧ δ 2 - (w : ℤ) ≤ -1)) ∧
        δ 3 - (w : ℤ) ≤ (s : ℤ) + y3p - 1 - w ∧ δ 3 - (w : ℤ) ≤ (w : ℤ) - s + 1 - x2 - x3 - x4))
    (h4 : δ 4 - (w : ℤ) ≤ -1 ∨ δ 4 - (w : ℤ) ≤ (x3 : ℤ) + y2 - 1 - w ∨ δ 4 - (w : ℤ) ≤ (x2 : ℤ) + y3p - 1 - w)
    (h5 : 6 ≤ D → (δ 5 - (w : ℤ) ≤ -1 ∨ δ 5 - (w : ℤ) ≤ (x4 : ℤ) + y2 - 1 - w ∨ δ 5 - (w : ℤ) ≤ (x3 : ℤ) + y3p - 1 - w))
    (h6 : ∀ h ∈ Finset.Icc 6 (D - 1), δ h - (w : ℤ) ≤ -1)
    (hD_bd : (D = 5 ∧ (δ 5 - (w : ℤ) ≤ (x4 : ℤ) + y2 - 1 - w ∨ δ 5 - (w : ℤ) ≤ (x3 : ℤ) + y3p - 1 - w)) ∨
      (6 ≤ D ∧ (δ D - (w : ℤ) ≤ (x5 : ℤ) + y2 - 1 - w ∨ δ D - (w : ℤ) ≤ (x4 : ℤ) + y3p - 1 - w))) :
    ∑ h ∈ Finset.Icc 1 D, (δ h - (w : ℤ)) ≤ 0 := by
  have hq2 := gap2Q_mul_le w bstar 2
  have hq3 := gap2Q_mul_le w bstar 3
  rw [a2iii_Icc_1_D_split hD]
  rcases hD_bd with ⟨rfl, h5D⟩ | ⟨hD6, h6D⟩
  · rw [show (5 - 1 : ℕ) = 4 by rfl, Finset.Icc_self, Finset.sum_singleton]
    have hcore := gap2_a2iii_b1_3_ma1_core_le (by omega) hb1 hq2 hq3 hs hsw hx3 hx4 hx5 hfit
      ht htw hy2q hy3_y2 hy3_q3 hmb
      (δ 1 - (w : ℤ)) (δ 2 - (w : ℤ)) (δ 3 - (w : ℤ)) (δ 4 - (w : ℤ)) 0 (δ 5 - (w : ℤ))
      h1 h23 h4 (Or.inl ⟨rfl, h5D⟩)
    linarith
  · have hU : Finset.Icc 4 (D - 1) = insert 4 (insert 5 (Finset.Icc 6 (D - 1))) := by
      ext h; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hU, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have h6s : ∑ h ∈ Finset.Icc 6 (D - 1), (δ h - (w : ℤ)) ≤ 0 :=
      Finset.sum_nonpos (fun h hh => le_trans (h6 h hh) (by decide))
    have hcore := gap2_a2iii_b1_3_ma1_core_le (by omega) hb1 hq2 hq3 hs hsw hx3 hx4 hx5 hfit
      ht htw hy2q hy3_y2 hy3_q3 hmb
      (δ 1 - (w : ℤ)) (δ 2 - (w : ℤ)) (δ 3 - (w : ℤ)) (δ 4 - (w : ℤ)) (δ 5 - (w : ℤ)) (δ D - (w : ℤ))
      h1 h23 h4 (Or.inr ⟨h5 hD6, h6D⟩)
    linarith

/-- **Case A2-III Subcase III.2 (`b₁ = 3`, `Ma = 1`, `b* ≤ 1`, `y_2 > q_2`)**:
handles ALL `D ≥ 5, w ≥ D + 1`, ZERO Bonus! -/
theorem gap2_a2iii_sub2_b1_3_ma1_gt {D w bstar s x2 x3 x4 y3p mb : ℕ}
    (hD : 5 ≤ D) (hw : D + 1 ≤ w) (hb1 : bstar ≤ 1)
    (hs : x2 ≤ s) (hsw : s ≤ w) (hx3 : x3 ≤ x2) (hx4 : x4 ≤ x3)
    (hfit : 2 * s + x2 + x3 + x4 ≤ 2 * w + 1)
    (hy3_q3 : y3p ≤ gap2Q w bstar 3) (hmb : 3 * mb ≤ 3 * w - gap2Q w bstar 2)
    (δ : ℕ → ℤ)
    (h1 : δ 1 - (w : ℤ) ≤ -1)
    (h23 : (δ 2 - (w : ℤ) ≤ (gap2Q w bstar 2 : ℤ) - w ∧ δ 3 - (w : ℤ) ≤ -1) ∨
      (s + gap2Q w bstar 2 + 1 ≤ x2 + w ∧ ((1 ≤ x2 ∧ δ 2 - (w : ℤ) ≤ (mb : ℤ) - w) ∨ (x2 = 0 ∧ δ 2 - (w : ℤ) ≤ -1)) ∧
        δ 3 - (w : ℤ) ≤ (s : ℤ) + y3p - 1 - w ∧ δ 3 - (w : ℤ) ≤ (w : ℤ) - s + 1 - x2 - x3 - x4))
    (h4 : δ 4 - (w : ℤ) ≤ -1 ∨ δ 4 - (w : ℤ) ≤ (x2 : ℤ) + y3p - 1 - w)
    (h5 : δ 5 - (w : ℤ) ≤ -1 ∨ δ 5 - (w : ℤ) ≤ (x3 : ℤ) + y3p - 1 - w)
    (h6 : ∀ h ∈ Finset.Icc 6 D, δ h - (w : ℤ) ≤ -1) :
    ∑ h ∈ Finset.Icc 1 D, (δ h - (w : ℤ)) ≤ 0 := by
  have hq2 := gap2Q_mul_le w bstar 2
  have hq2_lo := a2iii_q2_lower w bstar
  have hq3 := gap2Q_mul_le w bstar 3
  have hU : Finset.Icc 1 D = insert 1 (insert 2 (insert 3 (insert 4 (insert 5 (Finset.Icc 6 D))))) := by
    ext h; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hU, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  have h6s : ∑ h ∈ Finset.Icc 6 D, (δ h - (w : ℤ)) ≤ 0 :=
    Finset.sum_nonpos (fun h hh => le_trans (h6 h hh) (by decide))
  have hcore := gap2_a2iii_b1_3_ma1_core_gt (by omega) hb1 hq2 hq2_lo hq3 hs hsw hx3 hx4 hfit
    hy3_q3 hmb (δ 1 - (w : ℤ)) (δ 2 - (w : ℤ)) (δ 3 - (w : ℤ)) (δ 4 - (w : ℤ)) (δ 5 - (w : ℤ))
    h1 h23 h4 h5
  linarith

end Erdos561
