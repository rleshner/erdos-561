module

public import Erdos561.Gap2.Core.Gap2LPDual

@[expose] public section

open Finset

namespace Erdos561

private lemma q2_add_q10_le_w {D w bstar : ℕ} (hD : 11 ≤ D) (hw : D + 1 ≤ w)
    (hb : 3 * bstar ≤ D - 1) :
    gap2Q w bstar 2 + gap2Q w bstar 10 ≤ w := by
  have hq2 := gap2Q_mul_le w bstar 2
  have hq10 := gap2Q_mul_le w bstar 10
  omega

private lemma q2_add_q5_le_w_of_bstar1 {w bstar : ℕ} (hb : bstar ≤ 1) :
    gap2Q w bstar 2 + gap2Q w bstar 5 ≤ w + 1 := by
  have hq2 := gap2Q_mul_le w bstar 2
  have hq5 := gap2Q_mul_le w bstar 5
  omega

private lemma q3_add_q3_le_w_of_bstar1 {w bstar : ℕ} (hb : bstar ≤ 1) :
    gap2Q w bstar 3 + gap2Q w bstar 3 ≤ w + 1 := by
  have hq3 := gap2Q_mul_le w bstar 3
  omega

private lemma sum_Icc_le_neg_card {a b : ℕ} {f : ℕ → ℤ}
    (hf : ∀ h ∈ Finset.Icc a b, f h ≤ -1) :
    ∑ h ∈ Finset.Icc a b, f h ≤ -((Finset.Icc a b).card : ℤ) := by
  calc ∑ h ∈ Finset.Icc a b, f h
      ≤ ∑ _h ∈ Finset.Icc a b, (-1 : ℤ) := Finset.sum_le_sum hf
    _ = -((Finset.Icc a b).card : ℤ) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

private lemma gap2_Icc_1_D_split {D : ℕ} (hD : 5 ≤ D) (f : ℕ → ℤ) :
    ∑ h ∈ Finset.Icc 1 D, f h = f 1 + f 2 + f 3 + (∑ h ∈ Finset.Icc 4 (D - 1), f h) + f D := by
  have h1 : Finset.Icc 1 D = insert 1 (insert 2 (insert 3 (insert D (Finset.Icc 4 (D - 1))))) := by
    ext h; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [h1, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
      Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega)]
  ring

private lemma gap2_sum_Icc_4_split {D : ℕ} (hD : 5 ≤ D) (f : ℕ → ℤ)
    (h11 : ∀ h ∈ Finset.Icc 11 (D - 1), f h ≤ -1) :
    ∑ h ∈ Finset.Icc 4 (D - 1), f h ≤
      (∑ h ∈ Finset.Icc 4 (min (D - 1) 10), f h) - ((D - 11 : ℕ) : ℤ) := by
  by_cases hD11 : D ≤ 11
  · have hm : min (D - 1) 10 = D - 1 := Nat.min_eq_left (by omega)
    have hz : D - 11 = 0 := by omega
    rw [hm, hz]; simp
  · push Not at hD11
    have hm : min (D - 1) 10 = 10 := Nat.min_eq_right (by omega)
    rw [hm]
    have hsp : ∑ h ∈ Finset.Icc 4 (D - 1), f h =
        (∑ h ∈ Finset.Icc 4 10, f h) + ∑ h ∈ Finset.Icc 11 (D - 1), f h := by
      have hU : Finset.Icc 4 (D - 1) = Finset.Icc 4 10 ∪ Finset.Icc 11 (D - 1) := by
        ext h; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdj : Disjoint (Finset.Icc 4 10) (Finset.Icc 11 (D - 1)) :=
        Finset.disjoint_left.mpr (fun h h1 h2 => by simp only [Finset.mem_Icc] at h1 h2; omega)
      rw [hU, Finset.sum_union hdj]
    have htail := sum_Icc_le_neg_card h11
    rw [Nat.card_Icc, show D - 1 + 1 - 11 = D - 11 by omega] at htail
    linarith

private lemma gap2_sum_Icc_4_10_bound {D : ℕ} (hD : 5 ≤ D) (f : ℕ → ℤ)
    (b4 b5 b6 b7 b8 b9 b10 : ℤ)
    (h4 : 4 ≤ D - 1 → f 4 ≤ b4) (h5 : 5 ≤ D - 1 → f 5 ≤ b5)
    (h6 : 6 ≤ D - 1 → f 6 ≤ b6) (h7 : 7 ≤ D - 1 → f 7 ≤ b7)
    (h8 : 8 ≤ D - 1 → f 8 ≤ b8) (h9 : 9 ≤ D - 1 → f 9 ≤ b9)
    (h10 : 10 ≤ D - 1 → f 10 ≤ b10) :
    ∑ h ∈ Finset.Icc 4 (min (D - 1) 10), f h ≤
      b4 + (if 6 ≤ D then b5 else 0) + (if 7 ≤ D then b6 else 0) +
      (if 8 ≤ D then b7 else 0) + (if 9 ≤ D then b8 else 0) +
      (if 10 ≤ D then b9 else 0) + (if 11 ≤ D then b10 else 0) := by
  have hcons : ∀ a b : ℕ, a ≤ b → ∑ h ∈ Finset.Icc a b, f h = f a + ∑ h ∈ Finset.Icc (a + 1) b, f h := by
    intro a b hab
    have hU : Finset.Icc a b = insert a (Finset.Icc (a + 1) b) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hU, Finset.sum_insert (by simp)]
  by_cases hD5 : D = 5
  · subst hD5; simp only [show min (5 - 1) 10 = 4 by decide, Finset.Icc_self, Finset.sum_singleton]
    have := h4 (by omega); simp; linarith
  · by_cases hD6 : D = 6
    · subst hD6; rw [show min (6 - 1) 10 = 5 by decide, hcons 4 5 (by decide), Finset.Icc_self, Finset.sum_singleton]
      have := h4 (by omega); have := h5 (by omega); simp; linarith
    · by_cases hD7 : D = 7
      · subst hD7; rw [show min (7 - 1) 10 = 6 by decide, hcons 4 6 (by decide), hcons 5 6 (by decide),
            Finset.Icc_self, Finset.sum_singleton]
        have := h4 (by omega); have := h5 (by omega); have := h6 (by omega); simp; linarith
      · by_cases hD8 : D = 8
        · subst hD8; rw [show min (8 - 1) 10 = 7 by decide, hcons 4 7 (by decide), hcons 5 7 (by decide),
              hcons 6 7 (by decide), Finset.Icc_self, Finset.sum_singleton]
          have := h4 (by omega); have := h5 (by omega); have := h6 (by omega); have := h7 (by omega)
          simp; linarith
        · by_cases hD9 : D = 9
          · subst hD9; rw [show min (9 - 1) 10 = 8 by decide, hcons 4 8 (by decide), hcons 5 8 (by decide),
                hcons 6 8 (by decide), hcons 7 8 (by decide), Finset.Icc_self, Finset.sum_singleton]
            have := h4 (by omega); have := h5 (by omega); have := h6 (by omega)
            have := h7 (by omega); have := h8 (by omega); simp; linarith
          · by_cases hD10 : D = 10
            · subst hD10; rw [show min (10 - 1) 10 = 9 by decide, hcons 4 9 (by decide), hcons 5 9 (by decide),
                  hcons 6 9 (by decide), hcons 7 9 (by decide), hcons 8 9 (by decide),
                  Finset.Icc_self, Finset.sum_singleton]
              have := h4 (by omega); have := h5 (by omega); have := h6 (by omega)
              have := h7 (by omega); have := h8 (by omega); have := h9 (by omega); simp; linarith
            · have hD11 : 11 ≤ D := by omega
              rw [show min (D - 1) 10 = 10 by omega, hcons 4 10 (by decide), hcons 5 10 (by decide),
                  hcons 6 10 (by decide), hcons 7 10 (by decide), hcons 8 10 (by decide),
                  hcons 9 10 (by decide), Finset.Icc_self, Finset.sum_singleton]
              have := h4 (by omega); have := h5 (by omega); have := h6 (by omega)
              have := h7 (by omega); have := h8 (by omega); have := h9 (by omega); have := h10 (by omega)
              simp [show 6 ≤ D by omega, show 7 ≤ D by omega, show 8 ≤ D by omega,
                    show 9 ≤ D by omega, show 10 ≤ D by omega, hD11]; linarith

/-- Clean linear upper bound on the tail sum `e6 + e7 + e8 + e9 + e10 - (D - 11)` for `D ≥ 11`. -/
private lemma gap2_tail_6_10_bound {D w bstar : ℕ}
    (hD : 11 ≤ D) (hw : D + 1 ≤ w) (hb : 3 * bstar ≤ D - 1) :
    5 * (((gap2Q w bstar 2 + gap2Q w bstar 5 - 1 - w : ℕ) : ℤ) +
      ((gap2Q w bstar 2 + gap2Q w bstar 6 - 1 - w : ℕ) : ℤ) +
      ((gap2Q w bstar 2 + gap2Q w bstar 7 - 1 - w : ℕ) : ℤ) +
      ((gap2Q w bstar 2 + gap2Q w bstar 8 - 1 - w : ℕ) : ℤ) +
      ((gap2Q w bstar 2 + gap2Q w bstar 9 - 1 - w : ℕ) : ℤ) - ((D - 11 : ℕ) : ℤ)) ≤
    -9 * (bstar : ℤ) + 55 := by
  have hq2 := gap2Q_mul_le w bstar 2
  have hq5 := gap2Q_mul_le w bstar 5
  have hq6 := gap2Q_mul_le w bstar 6
  have hq7 := gap2Q_mul_le w bstar 7
  have hq8 := gap2Q_mul_le w bstar 8
  have hq9 := gap2Q_mul_le w bstar 9
  set e6 : ℤ := ((gap2Q w bstar 2 + gap2Q w bstar 5 - 1 - w : ℕ) : ℤ)
  set e7 : ℤ := ((gap2Q w bstar 2 + gap2Q w bstar 6 - 1 - w : ℕ) : ℤ)
  set e8 : ℤ := ((gap2Q w bstar 2 + gap2Q w bstar 7 - 1 - w : ℕ) : ℤ)
  set e9 : ℤ := ((gap2Q w bstar 2 + gap2Q w bstar 8 - 1 - w : ℕ) : ℤ)
  set e10 : ℤ := ((gap2Q w bstar 2 + gap2Q w bstar 9 - 1 - w : ℕ) : ℤ)
  have h6 : 2 * e6 ≤ (bstar : ℤ) + 1 := by dsimp only [e6]; omega
  have h7 : 21 * e7 ≤ 7 * (bstar : ℤ) := by dsimp only [e7]; omega
  have h8 : 24 * e8 ≤ 5 * (bstar : ℤ) := by dsimp only [e8]; omega
  have h9 : 9 * e9 ≤ (bstar : ℤ) := by dsimp only [e9]; omega
  have h10 : 30 * e10 ≤ (bstar : ℤ) := by dsimp only [e10]; omega
  have hD_b : (3 : ℤ) * bstar - 10 ≤ ((D - 11 : ℕ) : ℤ) := by omega
  omega

/-- Combined bound on `e6 + ... + e10 - (D - 11)` for `D ≥ 11`: `≤ 1`, `≤ -b* + 11`, AND `5 * (...) ≤ -9 * b* + 55`! -/
private lemma gap2_tail_6_10_le_one {D w bstar : ℕ}
    (hD : 11 ≤ D) (hw : D + 1 ≤ w) (hb : 3 * bstar ≤ D - 1) :
    ((gap2Q w bstar 2 + gap2Q w bstar 5 - 1 - w : ℕ) : ℤ) +
    ((gap2Q w bstar 2 + gap2Q w bstar 6 - 1 - w : ℕ) : ℤ) +
    ((gap2Q w bstar 2 + gap2Q w bstar 7 - 1 - w : ℕ) : ℤ) +
    ((gap2Q w bstar 2 + gap2Q w bstar 8 - 1 - w : ℕ) : ℤ) +
    ((gap2Q w bstar 2 + gap2Q w bstar 9 - 1 - w : ℕ) : ℤ) - ((D - 11 : ℕ) : ℤ) ≤ 1 ∧
    5 * (((gap2Q w bstar 2 + gap2Q w bstar 5 - 1 - w : ℕ) : ℤ) +
      ((gap2Q w bstar 2 + gap2Q w bstar 6 - 1 - w : ℕ) : ℤ) +
      ((gap2Q w bstar 2 + gap2Q w bstar 7 - 1 - w : ℕ) : ℤ) +
      ((gap2Q w bstar 2 + gap2Q w bstar 8 - 1 - w : ℕ) : ℤ) +
      ((gap2Q w bstar 2 + gap2Q w bstar 9 - 1 - w : ℕ) : ℤ) - ((D - 11 : ℕ) : ℤ)) ≤
      -9 * (bstar : ℤ) + 55 := by
  refine ⟨?_, gap2_tail_6_10_bound hD hw hb⟩
  have hq2 := gap2Q_mul_le w bstar 2
  have hq5 := gap2Q_mul_le w bstar 5
  have hq6 := gap2Q_mul_le w bstar 6
  have hq7 := gap2Q_mul_le w bstar 7
  have hq8 := gap2Q_mul_le w bstar 8
  have hq9 := gap2Q_mul_le w bstar 9
  set e6 : ℤ := ((gap2Q w bstar 2 + gap2Q w bstar 5 - 1 - w : ℕ) : ℤ)
  set e7 : ℤ := ((gap2Q w bstar 2 + gap2Q w bstar 6 - 1 - w : ℕ) : ℤ)
  set e8 : ℤ := ((gap2Q w bstar 2 + gap2Q w bstar 7 - 1 - w : ℕ) : ℤ)
  set e9 : ℤ := ((gap2Q w bstar 2 + gap2Q w bstar 8 - 1 - w : ℕ) : ℤ)
  set e10 : ℤ := ((gap2Q w bstar 2 + gap2Q w bstar 9 - 1 - w : ℕ) : ℤ)
  have h6 : 2 * e6 ≤ (bstar : ℤ) + 1 := by dsimp only [e6]; omega
  have h7 : 21 * e7 ≤ 7 * (bstar : ℤ) := by dsimp only [e7]; omega
  have h8 : 24 * e8 ≤ 5 * (bstar : ℤ) := by dsimp only [e8]; omega
  have h9 : 9 * e9 ≤ (bstar : ℤ) := by dsimp only [e9]; omega
  have h10 : 30 * e10 ≤ (bstar : ℤ) := by dsimp only [e10]; omega
  by_cases hb4 : bstar ≤ 4
  · have hz : e7 = 0 ∧ e8 = 0 ∧ e9 = 0 ∧ e10 = 0 := by dsimp only [e7, e8, e9, e10]; omega
    omega
  · by_cases hb7 : bstar ≤ 7
    · have hz : e8 = 0 ∧ e9 = 0 ∧ e10 = 0 := by dsimp only [e8, e9, e10]; omega
      omega
    · have hD_b : (3 : ℤ) * bstar - 10 ≤ ((D - 11 : ℕ) : ℤ) := by omega
      omega

/-! ### 1. Case 1: `max(x_2, y_2) > q_2` -/

set_option maxHeartbeats 400000 in
/-- **Case A2-II Subcase 1 (`max(x_2, y_2) > q_2`)**: works for ALL `D ≥ 5, w ≥ D + 1`,
`3 * b* ≤ D - 1`, and `D ≤ 7 → b* ≤ 1`, even allowing `-1` at every `h ≥ 4`! -/
theorem gap2_a2ii_case1 {D w bstar m2 : ℕ}
    (hD : 5 ≤ D) (hw : D + 1 ≤ w) (hb : 3 * bstar ≤ D - 1) (hb7 : D ≤ 7 → bstar ≤ 1)
    (hm2_pos : 1 ≤ m2) (hm2_le : m2 ≤ gap2Q w bstar 2)
    (δ : ℕ → ℤ)
    (h1 : δ 1 - (w : ℤ) ≤ -1)
    (h2 : δ 2 - (w : ℤ) ≤ -(((m2 - 1) / 3 : ℕ) : ℤ))
    (h3 : δ 3 - (w : ℤ) ≤ max (-(((m2 - 1) / 3 : ℕ) : ℤ)) ((gap2Q w bstar 2 : ℤ) - w))
    (hge4 : ∀ h ∈ Finset.Icc 4 D,
      δ h - (w : ℤ) ≤ max (if m2 = 1 then (0 : ℤ) else -1)
        (max (((m2 + gap2Q w bstar (h - 1) - 1 : ℕ) : ℤ) - w)
          (if h = 5 then (((min m2 (gap2Q w bstar 3) + gap2Q w bstar 3 - 1 : ℕ) : ℤ) - w)
           else if h = 6 then max (((min m2 (gap2Q w bstar 3) + gap2Q w bstar 4 - 1 : ℕ) : ℤ) - w)
             (((min m2 (gap2Q w bstar 4) + gap2Q w bstar 3 - 1 : ℕ) : ℤ) - w)
           else -1))) :
    ∑ h ∈ Finset.Icc 1 D, (δ h - (w : ℤ)) ≤ 0 := by
  have hq2 := gap2Q_mul_le w bstar 2
  have hq3 := gap2Q_mul_le w bstar 3
  have hq4 := gap2Q_mul_le w bstar 4
  have hq5 := gap2Q_mul_le w bstar 5
  have hq6 := gap2Q_mul_le w bstar 6
  have hq7 := gap2Q_mul_le w bstar 7
  have hq8 := gap2Q_mul_le w bstar 8
  have hq9 := gap2Q_mul_le w bstar 9
  by_cases hsmall : m2 + gap2Q w bstar 3 ≤ w
  · have h3_0 : δ 3 - (w : ℤ) ≤ 0 := le_trans h3 (max_le (by omega) (by omega))
    have h4_0 : ∀ h ∈ Finset.Icc 4 D, δ h - (w : ℤ) ≤ 0 := fun h hh => by
      have hh4 := (Finset.mem_Icc.mp hh).1
      have hqh : gap2Q w bstar (h - 1) ≤ gap2Q w bstar 3 := gap2Q_anti w bstar (by omega)
      have hq43 : gap2Q w bstar 4 ≤ gap2Q w bstar 3 := gap2Q_anti w bstar (by omega)
      refine le_trans (hge4 h hh) (max_le ?_ (max_le (by omega) ?_))
      · by_cases hm : m2 = 1 <;> simp [hm]
      · split_ifs with h5 h6
        · omega
        · exact max_le (by omega) (by omega)
        · omega
    have hsp : Finset.Icc 1 D = insert 1 (insert 2 (insert 3 (Finset.Icc 4 D))) := by
      ext h; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsp, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
        Finset.sum_insert (by simp)]
    have hsum4 := Finset.sum_nonpos h4_0
    omega
  · push Not at hsmall
    have hm2_ge2 : 2 ≤ m2 := by omega
    have hif_m2 : (if m2 = 1 then (0 : ℤ) else -1) = -1 := by split_ifs <;> omega
    have hq34 : gap2Q w bstar 3 + gap2Q w bstar 4 ≤ gap2Q w bstar 2 + gap2Q w bstar 5 := by
      unfold gap2Q; omega
    have h11 : ∀ h ∈ Finset.Icc 11 D, δ h - (w : ℤ) ≤ -1 := fun h hh => by
      have hh1 := (Finset.mem_Icc.mp hh).1; have hh2 := (Finset.mem_Icc.mp hh).2
      have hD11 : 11 ≤ D := by omega
      have hqh : gap2Q w bstar (h - 1) ≤ gap2Q w bstar 10 := gap2Q_anti w bstar (by omega)
      have hq210 := q2_add_q10_le_w hD11 hw hb
      have hg := hge4 h (Finset.mem_Icc.mpr ⟨by omega, hh2⟩)
      rw [hif_m2] at hg
      refine le_trans hg (max_le le_rfl (max_le (by omega) ?_))
      split_ifs with h5 h6 <;> omega
    rw [gap2_Icc_1_D_split hD]
    have htail := gap2_sum_Icc_4_split hD (fun h => δ h - (w : ℤ)) (fun h hh =>
      h11 h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, le_trans (Finset.mem_Icc.mp hh).2 (Nat.sub_le D 1)⟩))
    set e4 : ℤ := ((m2 + gap2Q w bstar 3 - 1 - w : ℕ) : ℤ)
    set e5a : ℤ := ((m2 + gap2Q w bstar 4 - 1 - w : ℕ) : ℤ)
    set e5b : ℤ := ((min m2 (gap2Q w bstar 3) + gap2Q w bstar 3 - 1 - w : ℕ) : ℤ)
    set e5 : ℤ := max e5a e5b
    set e6 : ℤ := ((gap2Q w bstar 2 + gap2Q w bstar 5 - 1 - w : ℕ) : ℤ)
    set e7 : ℤ := ((gap2Q w bstar 2 + gap2Q w bstar 6 - 1 - w : ℕ) : ℤ)
    set e8 : ℤ := ((gap2Q w bstar 2 + gap2Q w bstar 7 - 1 - w : ℕ) : ℤ)
    set e9 : ℤ := ((gap2Q w bstar 2 + gap2Q w bstar 8 - 1 - w : ℕ) : ℤ)
    set e10 : ℤ := ((gap2Q w bstar 2 + gap2Q w bstar 9 - 1 - w : ℕ) : ℤ)
    have h4_bd : 4 ≤ D - 1 → δ 4 - (w : ℤ) ≤ e4 := fun hh => by
      have hg := hge4 4 (Finset.mem_Icc.mpr ⟨by decide, le_trans hh (Nat.sub_le D 1)⟩)
      rw [hif_m2] at hg; simp only [show (4 - 1 : ℕ) = 3 by rfl, show ¬(4 = 5) by decide, show ¬(4 = 6) by decide, ↓reduceIte] at hg
      dsimp only [e4]; omega
    have h5_bd : 5 ≤ D → δ 5 - (w : ℤ) ≤ e5 := fun hh => by
      have hg := hge4 5 (Finset.mem_Icc.mpr ⟨by decide, hh⟩)
      rw [hif_m2] at hg; simp only [show (5 - 1 : ℕ) = 4 by rfl, ↓reduceIte] at hg
      dsimp only [e5, e5a, e5b]; omega
    have h6_bd : 6 ≤ D → δ 6 - (w : ℤ) ≤ e6 := fun hh => by
      have hg := hge4 6 (Finset.mem_Icc.mpr ⟨by decide, hh⟩)
      rw [hif_m2] at hg; simp only [show (6 - 1 : ℕ) = 5 by rfl, show ¬(6 = 5) by decide, ↓reduceIte] at hg
      dsimp only [e6]
      refine le_trans hg (max_le (by omega) (max_le (by omega) (max_le (by omega) (by omega))))
    have h7_bd : 7 ≤ D → δ 7 - (w : ℤ) ≤ e7 := fun hh => by
      have hg := hge4 7 (Finset.mem_Icc.mpr ⟨by decide, hh⟩)
      rw [hif_m2] at hg; simp only [show (7 - 1 : ℕ) = 6 by rfl, show ¬(7 = 5) by decide, show ¬(7 = 6) by decide, ↓reduceIte] at hg
      dsimp only [e7]; omega
    have h8_bd : 8 ≤ D → δ 8 - (w : ℤ) ≤ e8 := fun hh => by
      have hg := hge4 8 (Finset.mem_Icc.mpr ⟨by decide, hh⟩)
      rw [hif_m2] at hg; simp only [show (8 - 1 : ℕ) = 7 by rfl, show ¬(8 = 5) by decide, show ¬(8 = 6) by decide, ↓reduceIte] at hg
      dsimp only [e8]; omega
    have h9_bd : 9 ≤ D → δ 9 - (w : ℤ) ≤ e9 := fun hh => by
      have hg := hge4 9 (Finset.mem_Icc.mpr ⟨by decide, hh⟩)
      rw [hif_m2] at hg; simp only [show (9 - 1 : ℕ) = 8 by rfl, show ¬(9 = 5) by decide, show ¬(9 = 6) by decide, ↓reduceIte] at hg
      dsimp only [e9]; omega
    have h10_bd : 10 ≤ D → δ 10 - (w : ℤ) ≤ e10 := fun hh => by
      have hg := hge4 10 (Finset.mem_Icc.mpr ⟨by decide, hh⟩)
      rw [hif_m2] at hg; simp only [show (10 - 1 : ℕ) = 9 by rfl, show ¬(10 = 5) by decide, show ¬(10 = 6) by decide, ↓reduceIte] at hg
      dsimp only [e10]; omega
    have h410 := gap2_sum_Icc_4_10_bound hD (fun h => δ h - (w : ℤ)) e4 e5 e6 e7 e8 e9 e10
      h4_bd (fun hh => h5_bd (le_trans hh (Nat.sub_le D 1))) (fun hh => h6_bd (le_trans hh (Nat.sub_le D 1)))
      (fun hh => h7_bd (le_trans hh (Nat.sub_le D 1))) (fun hh => h8_bd (le_trans hh (Nat.sub_le D 1)))
      (fun hh => h9_bd (le_trans hh (Nat.sub_le D 1))) (fun hh => h10_bd (le_trans hh (Nat.sub_le D 1)))
    have hD5_le : D = 5 → δ D - (w : ℤ) ≤ e5 := fun h => by subst h; exact h5_bd le_rfl
    have hD6_le : D = 6 → δ D - (w : ℤ) ≤ e6 := fun h => by subst h; exact h6_bd le_rfl
    have hD7_le : D = 7 → δ D - (w : ℤ) ≤ e7 := fun h => by subst h; exact h7_bd le_rfl
    have hD8_le : D = 8 → δ D - (w : ℤ) ≤ -1 := fun h => by
      subst h; have hg := hge4 8 (Finset.mem_Icc.mpr ⟨by decide, le_rfl⟩)
      rw [hif_m2] at hg; simp only [show (8 - 1 : ℕ) = 7 by rfl, show ¬(8 = 5) by decide, show ¬(8 = 6) by decide, ↓reduceIte] at hg
      have : gap2Q w bstar 2 + gap2Q w bstar 7 ≤ w := by omega
      omega
    have hD9_le : D = 9 → δ D - (w : ℤ) ≤ -1 := fun h => by
      subst h; have hg := hge4 9 (Finset.mem_Icc.mpr ⟨by decide, le_rfl⟩)
      rw [hif_m2] at hg; simp only [show (9 - 1 : ℕ) = 8 by rfl, show ¬(9 = 5) by decide, show ¬(9 = 6) by decide, ↓reduceIte] at hg
      have : gap2Q w bstar 2 + gap2Q w bstar 8 ≤ w := by omega
      omega
    have hD10_le : D = 10 → δ D - (w : ℤ) ≤ -1 := fun h => by
      subst h; have hg := hge4 10 (Finset.mem_Icc.mpr ⟨by decide, le_rfl⟩)
      rw [hif_m2] at hg; simp only [show (10 - 1 : ℕ) = 9 by rfl, show ¬(10 = 5) by decide, show ¬(10 = 6) by decide, ↓reduceIte] at hg
      have : gap2Q w bstar 2 + gap2Q w bstar 9 ≤ w := by omega
      omega
    have hD11_le : 11 ≤ D → δ D - (w : ℤ) ≤ -1 := fun h => h11 D (Finset.mem_Icc.mpr ⟨h, le_rfl⟩)
    clear hge4 h11 h4_bd h5_bd h6_bd h7_bd h8_bd h9_bd h10_bd
    have he4_bd : e4 ≤ (m2 : ℤ) + gap2Q w bstar 3 - 1 - w ∧ 12 * e4 ≤ 2 * (w : ℤ) + 7 * bstar - 5 := by
      clear h410 htail h1 h2 h3; dsimp only [e4]; omega
    have he5_bd : e5 = 0 ∨ (e5 ≤ (m2 : ℤ) + gap2Q w bstar 4 - 1 - w ∧ 15 * e5 ≤ (w : ℤ) + 8 * bstar - 7) ∨
        (e5 ≤ (m2 : ℤ) + gap2Q w bstar 3 - 1 - w ∧ 2 * e5 ≤ (bstar : ℤ)) := by
      clear h410 htail h1 h2 h3
      dsimp only [e5]
      rcases max_choice e5a e5b with h | h <;> rw [h]
      · by_cases hz : e5a = 0
        · exact Or.inl hz
        · right; left; dsimp only [e5a] at hz ⊢; omega
      · by_cases hz : e5b = 0
        · exact Or.inl hz
        · right; right; dsimp only [e5b] at hz ⊢; omega
    have hs3 : δ 3 - (w : ℤ) ≤ -(((m2 - 1) / 3 : ℕ) : ℤ) ∨ δ 3 - (w : ℤ) ≤ (gap2Q w bstar 2 : ℤ) - w :=
      le_max_iff.mp h3
    have hsum_bd : (δ 1 - (w : ℤ)) + (δ 2 - (w : ℤ)) + (δ 3 - (w : ℤ)) +
        (∑ h ∈ Finset.Icc 4 (D - 1), (δ h - (w : ℤ))) + (δ D - (w : ℤ)) ≤
        (δ 1 - (w : ℤ)) + (δ 2 - (w : ℤ)) + (δ 3 - (w : ℤ)) +
        e4 + e5 + (if D = 5 then 0 else if D = 6 then e6 else if D = 7 then e6 + e7
          else if D = 8 then e6 + e7 - 1 else if D = 9 then e6 + e7 + e8 - 1
          else if D = 10 then e6 + e7 + e8 + e9 - 1
          else e6 + e7 + e8 + e9 + e10 - ((D - 11 : ℕ) : ℤ) + (-1)) := by
      by_cases hD10 : D ≤ 10
      · have hcase : D = 5 ∨ D = 6 ∨ D = 7 ∨ D = 8 ∨ D = 9 ∨ D = 10 := by omega
        rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl
        · have := hD5_le rfl
          simp only [show ¬(6 ≤ 5) by decide, show ¬(7 ≤ 5) by decide, show ¬(8 ≤ 5) by decide,
            show ¬(9 ≤ 5) by decide, show ¬(10 ≤ 5) by decide, show ¬(11 ≤ 5) by decide,
            show (5 - 11 : ℕ) = 0 by decide, ↓reduceIte] at h410 htail ⊢; linarith
        · have := hD6_le rfl
          simp only [show 6 ≤ 6 by decide, show ¬(7 ≤ 6) by decide, show ¬(8 ≤ 6) by decide,
            show ¬(9 ≤ 6) by decide, show ¬(10 ≤ 6) by decide, show ¬(11 ≤ 6) by decide,
            show (6 - 11 : ℕ) = 0 by decide, show ¬(6 = 5) by decide, ↓reduceIte] at h410 htail ⊢; linarith
        · have := hD7_le rfl
          simp only [show 6 ≤ 7 by decide, show 7 ≤ 7 by decide, show ¬(8 ≤ 7) by decide,
            show ¬(9 ≤ 7) by decide, show ¬(10 ≤ 7) by decide, show ¬(11 ≤ 7) by decide,
            show (7 - 11 : ℕ) = 0 by decide, show ¬(7 = 5) by decide, show ¬(7 = 6) by decide, ↓reduceIte] at h410 htail ⊢; linarith
        · have := hD8_le rfl
          simp only [show 6 ≤ 8 by decide, show 7 ≤ 8 by decide, show 8 ≤ 8 by decide,
            show ¬(9 ≤ 8) by decide, show ¬(10 ≤ 8) by decide, show ¬(11 ≤ 8) by decide,
            show (8 - 11 : ℕ) = 0 by decide, show ¬(8 = 5) by decide, show ¬(8 = 6) by decide,
            show ¬(8 = 7) by decide, ↓reduceIte] at h410 htail ⊢; linarith
        · have := hD9_le rfl
          simp only [show 6 ≤ 9 by decide, show 7 ≤ 9 by decide, show 8 ≤ 9 by decide,
            show 9 ≤ 9 by decide, show ¬(10 ≤ 9) by decide, show ¬(11 ≤ 9) by decide,
            show (9 - 11 : ℕ) = 0 by decide, show ¬(9 = 5) by decide, show ¬(9 = 6) by decide,
            show ¬(9 = 7) by decide, show ¬(9 = 8) by decide, ↓reduceIte] at h410 htail ⊢; linarith
        · have := hD10_le rfl
          simp only [show 6 ≤ 10 by decide, show 7 ≤ 10 by decide, show 8 ≤ 10 by decide,
            show 9 ≤ 10 by decide, show 10 ≤ 10 by decide, show ¬(11 ≤ 10) by decide,
            show (10 - 11 : ℕ) = 0 by decide, show ¬(10 = 5) by decide, show ¬(10 = 6) by decide,
            show ¬(10 = 7) by decide, show ¬(10 = 8) by decide, show ¬(10 = 9) by decide, ↓reduceIte] at h410 htail ⊢; linarith
      · push Not at hD10
        have := hD11_le hD10
        simp only [show 6 ≤ D by omega, show 7 ≤ D by omega, show 8 ≤ D by omega,
          show 9 ≤ D by omega, show 10 ≤ D by omega, show 11 ≤ D by omega,
          show ¬(D = 5) by omega, show ¬(D = 6) by omega, show ¬(D = 7) by omega,
          show ¬(D = 8) by omega, show ¬(D = 9) by omega, show ¬(D = 10) by omega, ↓reduceIte] at h410 ⊢
        linarith
    set T : ℤ := if D = 5 then 0 else if D = 6 then e6 else if D = 7 then e6 + e7
        else if D = 8 then e6 + e7 - 1 else if D = 9 then e6 + e7 + e8 - 1
        else if D = 10 then e6 + e7 + e8 + e9 - 1
        else e6 + e7 + e8 + e9 + e10 - ((D - 11 : ℕ) : ℤ) + (-1)
    have hT_bd : (D ≤ 7 ∧ T = 0 ∧ bstar ≤ 1) ∨ (8 ≤ D ∧ D ≤ 10 ∧ T ≤ 0 ∧ 3 * bstar ≤ D - 1) ∨
        (11 ≤ D ∧ T ≤ 0 ∧ 5 * T ≤ -9 * (bstar : ℤ) + 50) := by
      clear h410 htail hsum_bd hD5_le hD6_le hD7_le hD8_le hD9_le hD10_le hD11_le h1 h2 h3 hs3 he4_bd he5_bd
      by_cases hD7 : D ≤ 7
      · left; refine ⟨hD7, ?_, hb7 hD7⟩
        have hb1 := hb7 hD7
        have h60 : e6 = 0 := by dsimp only [e6]; omega
        have h70 : e7 = 0 := by dsimp only [e7]; omega
        dsimp only [T]; split_ifs <;> omega
      · by_cases hD10 : D ≤ 10
        · right; left; refine ⟨by omega, hD10, ?_, hb⟩
          have h61 : e6 ≤ 1 := by dsimp only [e6]; omega
          have h70 : e7 = 0 := by dsimp only [e7]; omega
          have h80 : e8 = 0 := by dsimp only [e8]; omega
          have h90 : e9 = 0 := by dsimp only [e9]; omega
          have h100 : e10 = 0 := by dsimp only [e10]; omega
          dsimp only [T]; split_ifs <;> omega
        · right; right; refine ⟨by omega, ?_⟩
          have ⟨ht1, ht2⟩ := gap2_tail_6_10_le_one (by omega) hw hb
          dsimp only [T]
          simp only [show ¬(D = 5) by omega, show ¬(D = 6) by omega, show ¬(D = 7) by omega,
            show ¬(D = 8) by omega, show ¬(D = 9) by omega, show ¬(D = 10) by omega, ↓reduceIte]
          exact ⟨by linarith, by linarith⟩
    have hd1 : δ 1 - (w : ℤ) ≤ -1 := h1
    have hd2 : δ 2 - (w : ℤ) ≤ -(((m2 - 1) / 3 : ℕ) : ℤ) := h2
    refine le_trans hsum_bd ?_
    clear h410 htail hsum_bd hD5_le hD6_le hD7_le hD8_le hD9_le hD10_le hD11_le h1 h2 h3 hq5 hq6 hq7 hq8 hq9 hq34
    revert he4_bd he5_bd hT_bd
    generalize e4 = E4; generalize e5 = E5; generalize T = ET
    intro he4_bd he5_bd hT_bd
    rcases hT_bd with ⟨_, hT0, hb1⟩ | ⟨hD8, hD10, hT1, _⟩ | ⟨hD11, hT0, hTb⟩ <;>
      rcases he5_bd with h50 | ⟨h5m, h5w⟩ | ⟨h5m, h5b⟩ <;> rcases hs3 with h3a | h3b <;> omega

/-! ### 2. Case 2a: `x_2 ≤ q_2`, `y_2 ≤ q_2`, `δ_3 ≠ (2, 2)` -/

set_option maxHeartbeats 400000 in
/-- **Case A2-II Subcase 2a (`x_2 ≤ q_2, y_2 ≤ q_2`, `δ_3` not achieved by `(2, 2)`)**:
works for ALL `D ≥ 5, w ≥ D + 1`, `3 * b* ≤ D - 1`, `D ≤ 7 → b* ≤ 1`! -/
theorem gap2_a2ii_case2a {D w bstar m2 : ℕ}
    (hD : 5 ≤ D) (hw : D + 1 ≤ w) (hb : 3 * bstar ≤ D - 1) (hb7 : D ≤ 7 → bstar ≤ 1)
    (hm2_le : m2 ≤ gap2Q w bstar 2) (hm2_big : w + 1 < m2 + gap2Q w bstar 2)
    (δ : ℕ → ℤ)
    (h1 : δ 1 - (w : ℤ) ≤ -1)
    (h2 : δ 2 - (w : ℤ) ≤ -(((m2 - 1) / 3 : ℕ) : ℤ))
    (h3 : δ 3 - (w : ℤ) ≤ -(((m2 - 1) / 3 : ℕ) : ℤ))
    (hmid : ∀ h ∈ Finset.Icc 4 (D - 1),
      δ h - (w : ℤ) ≤ max (-1 : ℤ)
        (max (((min m2 (gap2Q w bstar (h - 1)) + gap2Q w bstar 2 - 1 : ℕ) : ℤ) - w)
          (if h = 5 then (((min m2 (gap2Q w bstar 3) + gap2Q w bstar 3 - 1 : ℕ) : ℤ) - w)
           else if h = 6 then (((gap2Q w bstar 3 + gap2Q w bstar 4 - 1 : ℕ) : ℤ) - w)
           else -1)))
    (hD_bd : (bstar ≤ 1 ∧ δ D - (w : ℤ) ≤ max ((gap2Q w bstar 2 : ℤ) - 1 - w)
        (max (((min m2 (gap2Q w bstar (D - 1)) + gap2Q w bstar 2 - 1 : ℕ) : ℤ) - w)
          (((min m2 (gap2Q w bstar 3) + gap2Q w bstar 3 - 1 : ℕ) : ℤ) - w))) ∨
      (8 ≤ D ∧ δ D - (w : ℤ) ≤ max ((gap2Q w bstar 2 : ℤ) - 1 - w)
        (((gap2Q w bstar 3 + gap2Q w bstar (D - 2) - 1 : ℕ) : ℤ) - w))) :
    ∑ h ∈ Finset.Icc 1 D, (δ h - (w : ℤ)) ≤ 0 := by
  have hq2 := gap2Q_mul_le w bstar 2
  have hq3 := gap2Q_mul_le w bstar 3
  have hq4 := gap2Q_mul_le w bstar 4
  have hq5 := gap2Q_mul_le w bstar 5
  have hq6 := gap2Q_mul_le w bstar 6
  have hq7 := gap2Q_mul_le w bstar 7
  have hq8 := gap2Q_mul_le w bstar 8
  have hq9 := gap2Q_mul_le w bstar 9
  have hq34 : gap2Q w bstar 3 + gap2Q w bstar 4 ≤ gap2Q w bstar 2 + gap2Q w bstar 5 := by
    unfold gap2Q; omega
  rw [gap2_Icc_1_D_split hD]
  have h11 : ∀ h ∈ Finset.Icc 11 (D - 1), δ h - (w : ℤ) ≤ -1 := fun h hh => by
    have hh1 := (Finset.mem_Icc.mp hh).1; have hh2 := (Finset.mem_Icc.mp hh).2
    have hD11 : 11 ≤ D := by omega
    have hqh : gap2Q w bstar (h - 1) ≤ gap2Q w bstar 10 := gap2Q_anti w bstar (by omega)
    have hq210 := q2_add_q10_le_w hD11 hw hb
    have hm := hmid h (Finset.mem_Icc.mpr ⟨by omega, hh2⟩)
    refine le_trans hm (max_le le_rfl (max_le (by omega) ?_))
    split_ifs <;> omega
  have htail := gap2_sum_Icc_4_split hD (fun h => δ h - (w : ℤ)) h11
  set e4 : ℤ := ((min m2 (gap2Q w bstar 3) + gap2Q w bstar 2 - 1 - w : ℕ) : ℤ)
  set e5a : ℤ := ((min m2 (gap2Q w bstar 4) + gap2Q w bstar 2 - 1 - w : ℕ) : ℤ)
  set e5b : ℤ := ((min m2 (gap2Q w bstar 3) + gap2Q w bstar 3 - 1 - w : ℕ) : ℤ)
  set e5 : ℤ := max e5a e5b
  set e6 : ℤ := ((gap2Q w bstar 2 + gap2Q w bstar 5 - 1 - w : ℕ) : ℤ)
  set e7 : ℤ := ((gap2Q w bstar 2 + gap2Q w bstar 6 - 1 - w : ℕ) : ℤ)
  set e8 : ℤ := ((gap2Q w bstar 2 + gap2Q w bstar 7 - 1 - w : ℕ) : ℤ)
  set e9 : ℤ := ((gap2Q w bstar 2 + gap2Q w bstar 8 - 1 - w : ℕ) : ℤ)
  set e10 : ℤ := ((gap2Q w bstar 2 + gap2Q w bstar 9 - 1 - w : ℕ) : ℤ)
  have h410 := gap2_sum_Icc_4_10_bound hD (fun h => δ h - (w : ℤ)) e4 e5 e6 e7 e8 e9 e10
    (fun hh => by have hm := hmid 4 (Finset.mem_Icc.mpr ⟨by decide, hh⟩); simp only [show (4 - 1 : ℕ) = 3 by rfl, show ¬(4 = 5) by decide, show ¬(4 = 6) by decide, ↓reduceIte] at hm; dsimp only [e4]; omega)
    (fun hh => by have hm := hmid 5 (Finset.mem_Icc.mpr ⟨by decide, hh⟩); simp only [show (5 - 1 : ℕ) = 4 by rfl, ↓reduceIte] at hm; dsimp only [e5, e5a, e5b]; omega)
    (fun hh => by have hm := hmid 6 (Finset.mem_Icc.mpr ⟨by decide, hh⟩); simp only [show (6 - 1 : ℕ) = 5 by rfl, show ¬(6 = 5) by decide, ↓reduceIte] at hm; dsimp only [e6]; omega)
    (fun hh => by have hm := hmid 7 (Finset.mem_Icc.mpr ⟨by decide, hh⟩); simp only [show (7 - 1 : ℕ) = 6 by rfl, show ¬(7 = 5) by decide, show ¬(7 = 6) by decide, ↓reduceIte] at hm; dsimp only [e7]; omega)
    (fun hh => by have hm := hmid 8 (Finset.mem_Icc.mpr ⟨by decide, hh⟩); simp only [show (8 - 1 : ℕ) = 7 by rfl, show ¬(8 = 5) by decide, show ¬(8 = 6) by decide, ↓reduceIte] at hm; dsimp only [e8]; omega)
    (fun hh => by have hm := hmid 9 (Finset.mem_Icc.mpr ⟨by decide, hh⟩); simp only [show (9 - 1 : ℕ) = 8 by rfl, show ¬(9 = 5) by decide, show ¬(9 = 6) by decide, ↓reduceIte] at hm; dsimp only [e9]; omega)
    (fun hh => by have hm := hmid 10 (Finset.mem_Icc.mpr ⟨by decide, hh⟩); simp only [show (10 - 1 : ℕ) = 9 by rfl, show ¬(10 = 5) by decide, show ¬(10 = 6) by decide, ↓reduceIte] at hm; dsimp only [e10]; omega)
  clear hmid h11
  rcases hD_bd with ⟨hb1, hD_le⟩ | ⟨hD8, hD_le⟩
  · have hqDm1 : gap2Q w bstar (D - 1) ≤ gap2Q w bstar 4 := gap2Q_anti w bstar (Nat.le_sub_one_of_lt (lt_of_lt_of_le (by decide : 4 < 5) hD))
    have hmDm1 : min m2 (gap2Q w bstar (D - 1)) ≤ min m2 (gap2Q w bstar 4) := min_le_min le_rfl hqDm1
    have h60 : e6 = 0 := by clear h410 htail hD_le h1 h2 h3; dsimp only [e6]; omega
    have h70 : e7 = 0 := by clear h410 htail hD_le h1 h2 h3; dsimp only [e7]; omega
    have h80 : e8 = 0 := by clear h410 htail hD_le h1 h2 h3; dsimp only [e8]; omega
    have h90 : e9 = 0 := by clear h410 htail hD_le h1 h2 h3; dsimp only [e9]; omega
    have h100 : e10 = 0 := by clear h410 htail hD_le h1 h2 h3; dsimp only [e10]; omega
    have h5b0 : e5b = 0 := by clear h410 htail hD_le h1 h2 h3; dsimp only [e5b]; omega
    have hD_le' : δ D - (w : ℤ) ≤ max ((gap2Q w bstar 2 : ℤ) - 1 - w) (max e5a 0) := by
      clear h410 htail h1 h2 h3
      refine le_trans hD_le (max_le (le_max_left _ _) (max_le ?_ ?_))
      · exact le_trans (by dsimp only [e5a]; omega) (le_trans (le_max_left _ _) (le_max_right _ _))
      · exact le_trans (by omega) (le_trans (le_max_right _ _) (le_max_right _ _))
    have hD_le6 : 6 ≤ D → δ D - (w : ℤ) ≤ 0 := fun hD6 => by
      clear h410 htail h1 h2 h3
      have hqDm1' : gap2Q w bstar (D - 1) ≤ gap2Q w bstar 5 := gap2Q_anti w bstar (Nat.le_sub_one_of_lt (lt_of_lt_of_le (by decide : 5 < 6) hD6))
      have hmDm1' : min m2 (gap2Q w bstar (D - 1)) ≤ gap2Q w bstar 5 := le_trans (min_le_right _ _) hqDm1'
      have hq25 := q2_add_q5_le_w_of_bstar1 (w := w) hb1
      have hq33 := q3_add_q3_le_w_of_bstar1 (w := w) hb1
      refine le_trans hD_le (max_le (by omega) (max_le (by omega) (by omega)))
    have h5_eq : e5 = e5a := by clear h410 htail hD_le h1 h2 h3; dsimp only [e5]; omega
    have he4_le : e4 ≤ (m2 : ℤ) + gap2Q w bstar 2 - 1 - w ∧ 12 * e4 ≤ 2 * (w : ℤ) + 7 * bstar - 5 := by
      clear h410 htail hD_le hD_le' hD_le6 h1 h2 h3; dsimp only [e4]; omega
    have he5a_le : e5a = 0 ∨ (e5a ≤ (m2 : ℤ) + gap2Q w bstar 2 - 1 - w ∧ 15 * e5a ≤ (w : ℤ) + 8 * bstar - 7) := by
      clear h410 htail hD_le hD_le' hD_le6 h1 h2 h3
      by_cases hz : e5a = 0; · exact Or.inl hz
      · right; dsimp only [e5a] at hz ⊢; omega
    rw [h5_eq, h60, h70, h80, h90, h100] at h410
    by_cases hD6 : 6 ≤ D
    · have hD6' := hD_le6 hD6
      have h410' : ∑ h ∈ Finset.Icc 4 (min (D - 1) 10), (δ h - (w : ℤ)) ≤ e4 + e5a := by
        simp only [hD6, ↓reduceIte] at h410; split_ifs at h410 <;> linarith
      have hfin : (δ 1 - (w : ℤ)) + (δ 2 - (w : ℤ)) + (δ 3 - (w : ℤ)) +
          (∑ h ∈ Finset.Icc 4 (D - 1), (δ h - (w : ℤ))) + (δ D - (w : ℤ)) ≤
          (δ 1 - (w : ℤ)) + (δ 2 - (w : ℤ)) + (δ 3 - (w : ℤ)) + e4 + e5a + (δ D - (w : ℤ)) := by linarith
      refine le_trans hfin ?_
      clear h410 h410' htail hD_le hD_le' hD_le6 hfin hq4 hq5 hq6 hq7 hq8 hq9 hq34 h60 h70 h80 h90 h100 h5b0 h5_eq hqDm1 hmDm1
      revert he4_le he5a_le; generalize e4 = E4; generalize e5a = E5a; intro he4_le he5a_le
      rcases he5a_le with h50 | ⟨h5m, h5w⟩ <;> omega
    · have h410' : ∑ h ∈ Finset.Icc 4 (min (D - 1) 10), (δ h - (w : ℤ)) ≤ e4 := by
        simp only [hD6, show ¬(7 ≤ D) by omega, show ¬(8 ≤ D) by omega,
          show ¬(9 ≤ D) by omega, show ¬(10 ≤ D) by omega, show ¬(11 ≤ D) by omega, ↓reduceIte] at h410
        linarith
      have hfin : (δ 1 - (w : ℤ)) + (δ 2 - (w : ℤ)) + (δ 3 - (w : ℤ)) +
          (∑ h ∈ Finset.Icc 4 (D - 1), (δ h - (w : ℤ))) + (δ D - (w : ℤ)) ≤
          (δ 1 - (w : ℤ)) + (δ 2 - (w : ℤ)) + (δ 3 - (w : ℤ)) + e4 + (δ D - (w : ℤ)) := by linarith
      refine le_trans hfin ?_
      clear h410 h410' htail hD_le hD_le6 hfin hq4 hq5 hq6 hq7 hq8 hq9 hq34 h60 h70 h80 h90 h100 h5b0 h5_eq hqDm1 hmDm1
      revert hD_le' he4_le he5a_le; generalize e4 = E4; generalize e5a = E5a; intro hD_le' he4_le he5a_le
      rcases le_max_iff.mp hD_le' with hDa | hDbc
      · rcases he5a_le with h50 | ⟨h5m, h5w⟩ <;> omega
      · rcases le_max_iff.mp hDbc with hDb | hDc <;> rcases he5a_le with h50 | ⟨h5m, h5w⟩ <;> omega
  · have hqDm2 : gap2Q w bstar (D - 2) ≤ gap2Q w bstar 6 := gap2Q_anti w bstar (Nat.le_sub_of_add_le (by omega))
    have hD_le' : δ D - (w : ℤ) ≤ max ((gap2Q w bstar 2 : ℤ) - 1 - w) (((gap2Q w bstar 3 + gap2Q w bstar 6 - 1 : ℕ) : ℤ) - w) :=
      le_trans hD_le (max_le (le_max_left _ _) (le_trans (by omega) (le_max_right _ _)))
    have hD_ch : δ D - (w : ℤ) ≤ (gap2Q w bstar 2 : ℤ) - 1 - w ∨
        δ D - (w : ℤ) ≤ ((gap2Q w bstar 3 + gap2Q w bstar 6 - 1 : ℕ) : ℤ) - w := le_max_iff.mp hD_le'
    have he4_bd : e4 ≤ (m2 : ℤ) + gap2Q w bstar 2 - 1 - w ∧ 12 * e4 ≤ 2 * (w : ℤ) + 7 * bstar - 5 := by
      clear h410 htail hD_le hD_le' hD_ch h1 h2 h3; dsimp only [e4]; omega
    have he5_bd : e5 = 0 ∨ (e5 ≤ (m2 : ℤ) + gap2Q w bstar 2 - 1 - w ∧ 15 * e5 ≤ (w : ℤ) + 8 * bstar - 7) ∨
        (e5 ≤ (m2 : ℤ) + gap2Q w bstar 3 - 1 - w ∧ 2 * e5 ≤ (bstar : ℤ)) := by
      clear h410 htail hD_le hD_le' hD_ch h1 h2 h3
      dsimp only [e5]
      rcases max_choice e5a e5b with h | h <;> rw [h]
      · by_cases hz : e5a = 0; · exact Or.inl hz
        · right; left; dsimp only [e5a] at hz ⊢; omega
      · by_cases hz : e5b = 0; · exact Or.inl hz
        · right; right; dsimp only [e5b] at hz ⊢; omega
    by_cases hD10 : D ≤ 10
    · have h70 : e7 = 0 := by clear h410 htail hD_le hD_le' hD_ch h1 h2 h3 he4_bd he5_bd; dsimp only [e7]; omega
      have h80 : e8 = 0 := by clear h410 htail hD_le hD_le' hD_ch h1 h2 h3 he4_bd he5_bd; dsimp only [e8]; omega
      have h90 : e9 = 0 := by clear h410 htail hD_le hD_le' hD_ch h1 h2 h3 he4_bd he5_bd; dsimp only [e9]; omega
      have h100 : e10 = 0 := by clear h410 htail hD_le hD_le' hD_ch h1 h2 h3 he4_bd he5_bd; dsimp only [e10]; omega
      have h6_1 : e6 ≤ 1 := by clear h410 htail hD_le hD_le' hD_ch h1 h2 h3 he4_bd he5_bd; dsimp only [e6]; omega
      have h410' : ∑ h ∈ Finset.Icc 4 (min (D - 1) 10), (δ h - (w : ℤ)) ≤ e4 + e5 + e6 := by
        simp only [show 6 ≤ D by omega, show 7 ≤ D by omega, show 8 ≤ D by omega,
          h70, h80, h90, h100, ↓reduceIte] at h410
        split_ifs at h410 <;> linarith
      have hfin : (δ 1 - (w : ℤ)) + (δ 2 - (w : ℤ)) + (δ 3 - (w : ℤ)) +
          (∑ h ∈ Finset.Icc 4 (D - 1), (δ h - (w : ℤ))) + (δ D - (w : ℤ)) ≤
          (δ 1 - (w : ℤ)) + (δ 2 - (w : ℤ)) + (δ 3 - (w : ℤ)) + e4 + e5 + e6 + (δ D - (w : ℤ)) := by linarith
      refine le_trans hfin ?_
      clear h410 h410' htail hD_le hD_le' hfin hq4 hq5 hq7 hq8 hq9 hq34 h70 h80 h90 h100 hqDm2
      revert he4_bd he5_bd h6_1; generalize e4 = E4; generalize e5 = E5; generalize e6 = E6
      intro he4_bd he5_bd h6_1
      rcases hD_ch with hDa | hDb <;> rcases he5_bd with h50 | h5a | h5b <;> omega
    · push Not at hD10
      have hqDm2_9 : gap2Q w bstar (D - 2) ≤ gap2Q w bstar 9 := gap2Q_anti w bstar (Nat.le_sub_of_add_le (by omega))
      have hD_le9 : δ D - (w : ℤ) ≤ max ((gap2Q w bstar 2 : ℤ) - 1 - w) (((gap2Q w bstar 3 + gap2Q w bstar 9 - 1 : ℕ) : ℤ) - w) :=
        le_trans hD_le (max_le (le_max_left _ _) (le_trans (by omega) (le_max_right _ _)))
      have hD_ch9 : δ D - (w : ℤ) ≤ (gap2Q w bstar 2 : ℤ) - 1 - w ∨
          δ D - (w : ℤ) ≤ ((gap2Q w bstar 3 + gap2Q w bstar 9 - 1 : ℕ) : ℤ) - w := le_max_iff.mp hD_le9
      have ⟨ht1, ht2⟩ := gap2_tail_6_10_le_one hD10 hw hb
      set ET : ℤ := e6 + e7 + e8 + e9 + e10 - ((D - 11 : ℕ) : ℤ)
      have hsum_le : ∑ h ∈ Finset.Icc 4 (D - 1), (δ h - (w : ℤ)) ≤ e4 + e5 + ET := by
        simp only [show 6 ≤ D by omega, show 7 ≤ D by omega, show 8 ≤ D by omega,
          show 9 ≤ D by omega, show 10 ≤ D by omega, show 11 ≤ D by omega, ↓reduceIte] at h410
        dsimp only [ET]; linarith
      have hfin : (δ 1 - (w : ℤ)) + (δ 2 - (w : ℤ)) + (δ 3 - (w : ℤ)) +
          (∑ h ∈ Finset.Icc 4 (D - 1), (δ h - (w : ℤ))) + (δ D - (w : ℤ)) ≤
          (δ 1 - (w : ℤ)) + (δ 2 - (w : ℤ)) + (δ 3 - (w : ℤ)) + e4 + e5 + ET + (δ D - (w : ℤ)) := by linarith
      refine le_trans hfin ?_
      clear h410 htail hsum_le hD_le hD_le' hD_ch hD_le9 hfin hq4 hq5 hq6 hq7 hq8 hq34 hqDm2 hqDm2_9
      revert he4_bd he5_bd ht1 ht2; generalize e4 = E4; generalize e5 = E5; generalize ET = ET'
      intro he4_bd he5_bd ht1 ht2
      rcases hD_ch9 with hDa | hDb <;> rcases he5_bd with h50 | h5a | h5b <;> omega

/-! ### 3. Case 2b: `x_2 ≤ q_2`, `y_2 ≤ q_2`, `δ_3 = (2, 2)` (with `h = 3` `U-4.3` cancellation) -/

set_option maxHeartbeats 400000 in
private lemma gap2_a2ii_case2b_bstar1_half {D w bstar s t x2 y2 x3p y3p ma mb : ℕ}
    (hD : 5 ≤ D) (hw : D + 1 ≤ w) (hb1 : bstar ≤ 1)
    (hs : x2 ≤ s) (hsw : s ≤ w) (ht : y2 ≤ t) (htw : t ≤ w) (hst : t ≤ s)
    (hx2q : x2 ≤ gap2Q w bstar 2) (hy2q : y2 ≤ gap2Q w bstar 2)
    (hbig : w + 1 < x2 + y2)
    (hx3_x2 : x3p ≤ x2) (hx3_q3 : x3p ≤ gap2Q w bstar 3)
    (hy3_y2 : y3p ≤ y2) (hy3_q3 : y3p ≤ gap2Q w bstar 3)
    (hma : 3 * ma ≤ 2 * w + 1 + (s - x2)) (hmb : 3 * mb ≤ 2 * w + 1 + (t - y2))
    (d1 d2 d3 B4 MD : ℤ)
    (h1v : d1 ≤ (s : ℤ) - 1 - w)
    (h2_ch : (d2 ≤ (ma : ℤ) - w ∧ mb ≤ ma) ∨ (d2 ≤ (mb : ℤ) - w ∧ ma ≤ mb))
    (h3_0 : d3 ≤ (x2 : ℤ) + y2 - 1 - w)
    (h3_a : 1 ≤ y3p → d3 ≤ (x2 : ℤ) + y2 - 1 - ((y3p + s - ma - 1 : ℕ) : ℤ) - w)
    (h3_b : 1 ≤ x3p → d3 ≤ (x2 : ℤ) + y2 - 1 - ((x3p + t - mb - 1 : ℕ) : ℤ) - w)
    (hb4_ch : B4 ≤ -1 ∨ B4 ≤ (x2 : ℤ) + y3p - 1 - w ∨ B4 ≤ (y2 : ℤ) + x3p - 1 - w)
    (hD_ch : MD ≤ (gap2Q w bstar 2 : ℤ) - 1 - w ∨
      (MD ≤ (x2 : ℤ) + gap2Q w bstar 4 - 1 - w ∧ MD ≤ (x2 : ℤ) + y3p - 1 - w) ∨
      (MD ≤ (y2 : ℤ) + gap2Q w bstar 4 - 1 - w ∧ MD ≤ (y2 : ℤ) + x3p - 1 - w) ∨
      MD ≤ (x3p : ℤ) + y3p - 1 - w) :
    d1 + d2 + d3 + B4 + MD ≤ 0 := by
  have hq2 := gap2Q_mul_le w bstar 2
  have hq3 := gap2Q_mul_le w bstar 3
  have hq4 := gap2Q_mul_le w bstar 4
  have h3a' : y3p = 0 ∨ d3 ≤ (x2 : ℤ) + y2 - 1 - ((y3p + s - ma - 1 : ℕ) : ℤ) - w := by
    by_cases h : y3p = 0; · exact Or.inl h
    · exact Or.inr (h3_a (by omega))
  have h3b' : x3p = 0 ∨ d3 ≤ (x2 : ℤ) + y2 - 1 - ((x3p + t - mb - 1 : ℕ) : ℤ) - w := by
    by_cases h : x3p = 0; · exact Or.inl h
    · exact Or.inr (h3_b (by omega))
  clear h3_a h3_b
  rcases h2_ch with ⟨h2v, hmab⟩ | ⟨h2v, hmab⟩
  · rcases h3a' with rfl | h3a <;> rcases h3b' with rfl | h3b <;>
      rcases hb4_ch with h4 | h4 | h4 <;> rcases hD_ch with hDv | ⟨hDa, hDb⟩ | ⟨hDa, hDb⟩ | hDv <;> omega
  · rcases h3a' with rfl | h3a <;> rcases h3b' with rfl | h3b <;>
      rcases hb4_ch with h4 | h4 | h4 <;> rcases hD_ch with hDv | ⟨hDa, hDb⟩ | ⟨hDa, hDb⟩ | hDv <;> omega

private lemma gap2_a2ii_case2b_bstar1_core {D w bstar s t x2 y2 x3p y3p ma mb : ℕ}
    (hD : 5 ≤ D) (hw : D + 1 ≤ w) (hb1 : bstar ≤ 1)
    (hs : x2 ≤ s) (hsw : s ≤ w) (ht : y2 ≤ t) (htw : t ≤ w)
    (hx2q : x2 ≤ gap2Q w bstar 2) (hy2q : y2 ≤ gap2Q w bstar 2)
    (hbig : w + 1 < x2 + y2)
    (hx3_x2 : x3p ≤ x2) (hx3_q3 : x3p ≤ gap2Q w bstar 3)
    (hy3_y2 : y3p ≤ y2) (hy3_q3 : y3p ≤ gap2Q w bstar 3)
    (hma : 3 * ma ≤ 2 * w + 1 + (s - x2)) (hmb : 3 * mb ≤ 2 * w + 1 + (t - y2))
    (d1 d2 d3 B4 MD : ℤ)
    (h1_ch : (d1 ≤ (s : ℤ) - 1 - w ∧ t ≤ s) ∨ (d1 ≤ (t : ℤ) - 1 - w ∧ s ≤ t))
    (h2_ch : (d2 ≤ (ma : ℤ) - w ∧ mb ≤ ma) ∨ (d2 ≤ (mb : ℤ) - w ∧ ma ≤ mb))
    (h3_0 : d3 ≤ (x2 : ℤ) + y2 - 1 - w)
    (h3_a : 1 ≤ y3p → d3 ≤ (x2 : ℤ) + y2 - 1 - ((y3p + s - ma - 1 : ℕ) : ℤ) - w)
    (h3_b : 1 ≤ x3p → d3 ≤ (x2 : ℤ) + y2 - 1 - ((x3p + t - mb - 1 : ℕ) : ℤ) - w)
    (hb4_ch : B4 ≤ -1 ∨ B4 ≤ (x2 : ℤ) + y3p - 1 - w ∨ B4 ≤ (y2 : ℤ) + x3p - 1 - w)
    (hD_ch : MD ≤ (gap2Q w bstar 2 : ℤ) - 1 - w ∨
      (MD ≤ (x2 : ℤ) + gap2Q w bstar 4 - 1 - w ∧ MD ≤ (x2 : ℤ) + y3p - 1 - w) ∨
      (MD ≤ (y2 : ℤ) + gap2Q w bstar 4 - 1 - w ∧ MD ≤ (y2 : ℤ) + x3p - 1 - w) ∨
      MD ≤ (x3p : ℤ) + y3p - 1 - w) :
    d1 + d2 + d3 + B4 + MD ≤ 0 := by
  rcases h1_ch with ⟨h1v, hst⟩ | ⟨h1v, hst⟩
  · exact gap2_a2ii_case2b_bstar1_half hD hw hb1 hs hsw ht htw hst hx2q hy2q hbig
      hx3_x2 hx3_q3 hy3_y2 hy3_q3 hma hmb d1 d2 d3 B4 MD h1v h2_ch h3_0 h3_a h3_b hb4_ch hD_ch
  · exact gap2_a2ii_case2b_bstar1_half hD hw hb1 ht htw hs hsw hst hy2q hx2q (by omega)
      hy3_y2 hy3_q3 hx3_x2 hx3_q3 hmb hma d1 d2 d3 B4 MD h1v h2_ch.symm (by omega)
      (fun hx => by have := h3_b hx; omega) (fun hy => by have := h3_a hy; omega)
      (by rcases hb4_ch with h | h | h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h))
      (by rcases hD_ch with h | h | h | h; exact Or.inl h; exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr (by omega))))

/-- **Case A2-II Subcase 2b (`b* ≤ 1`, `D ≥ 5`)**: handles `D ∈ {5, 6, 7}` AND `b₁ = 3` for all `D ≥ 5`! -/
theorem gap2_a2ii_case2b_bstar1 {D w bstar s t x2 y2 x3p y3p ma mb : ℕ}
    (hD : 5 ≤ D) (hw : D + 1 ≤ w) (hb1 : bstar ≤ 1)
    (hs : x2 ≤ s) (hsw : s ≤ w) (ht : y2 ≤ t) (htw : t ≤ w)
    (hx2q : x2 ≤ gap2Q w bstar 2) (hy2q : y2 ≤ gap2Q w bstar 2)
    (hbig : w + 1 < x2 + y2)
    (hx3 : x3p ≤ min x2 (gap2Q w bstar 3)) (hy3 : y3p ≤ min y2 (gap2Q w bstar 3))
    (hma : 3 * ma ≤ 2 * w + 1 + (s - x2)) (hmb : 3 * mb ≤ 2 * w + 1 + (t - y2))
    (δ : ℕ → ℤ)
    (h1 : δ 1 - (w : ℤ) ≤ (max s t : ℤ) - 1 - w)
    (h2 : δ 2 - (w : ℤ) ≤ (max ma mb : ℤ) - w)
    (h3_0 : δ 3 - (w : ℤ) ≤ ((x2 + y2 - 1 : ℕ) : ℤ) - w)
    (h3_a : 1 ≤ y3p → δ 3 - (w : ℤ) ≤ ((x2 + y2 - 1 : ℕ) : ℤ) - ((y3p + s - ma - 1 : ℕ) : ℤ) - w)
    (h3_b : 1 ≤ x3p → δ 3 - (w : ℤ) ≤ ((x2 + y2 - 1 : ℕ) : ℤ) - ((x3p + t - mb - 1 : ℕ) : ℤ) - w)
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
  have hq33 : gap2Q w bstar 3 + gap2Q w bstar 3 ≤ w + 1 := q3_add_q3_le_w_of_bstar1 hb1
  have hq25 : gap2Q w bstar 2 + gap2Q w bstar 5 ≤ w + 1 := q2_add_q5_le_w_of_bstar1 hb1
  have hx3_q3 : x3p ≤ gap2Q w bstar 3 := le_trans hx3 (min_le_right _ _)
  have hy3_q3 : y3p ≤ gap2Q w bstar 3 := le_trans hy3 (min_le_right _ _)
  have hx3_x2 : x3p ≤ x2 := le_trans hx3 (min_le_left _ _)
  have hy3_y2 : y3p ≤ y2 := le_trans hy3 (min_le_left _ _)
  have h3_0' : δ 3 - (w : ℤ) ≤ (x2 : ℤ) + y2 - 1 - w := by
    clear hmid hD_bd h1 h2 h3_a h3_b; omega
  have h3_a' : 1 ≤ y3p → δ 3 - (w : ℤ) ≤ (x2 : ℤ) + y2 - 1 - ((y3p + s - ma - 1 : ℕ) : ℤ) - w := by
    intro hy; have := h3_a hy; clear hmid hD_bd h1 h2 h3_0 h3_a h3_b; omega
  have h3_b' : 1 ≤ x3p → δ 3 - (w : ℤ) ≤ (x2 : ℤ) + y2 - 1 - ((x3p + t - mb - 1 : ℕ) : ℤ) - w := by
    intro hx; have := h3_b hx; clear hmid hD_bd h1 h2 h3_0 h3_a h3_b; omega
  rw [gap2_Icc_1_D_split hD]
  have h1_ch : (δ 1 - (w : ℤ) ≤ (s : ℤ) - 1 - w ∧ t ≤ s) ∨ (δ 1 - (w : ℤ) ≤ (t : ℤ) - 1 - w ∧ s ≤ t) := by
    by_cases hst : t ≤ s
    · left; refine ⟨?_, hst⟩
      have hm : (max s t : ℤ) = (s : ℤ) := max_eq_left (Int.ofNat_le.mpr hst)
      rwa [hm] at h1
    · right; refine ⟨?_, le_of_not_ge hst⟩
      have hm : (max s t : ℤ) = (t : ℤ) := max_eq_right (Int.ofNat_le.mpr (le_of_not_ge hst))
      rwa [hm] at h1
  have h2_ch : (δ 2 - (w : ℤ) ≤ (ma : ℤ) - w ∧ mb ≤ ma) ∨ (δ 2 - (w : ℤ) ≤ (mb : ℤ) - w ∧ ma ≤ mb) := by
    by_cases hmab : mb ≤ ma
    · left; refine ⟨?_, hmab⟩
      have hm : (max ma mb : ℤ) = (ma : ℤ) := max_eq_left (Int.ofNat_le.mpr hmab)
      rwa [hm] at h2
    · right; refine ⟨?_, le_of_not_ge hmab⟩
      have hm : (max ma mb : ℤ) = (mb : ℤ) := max_eq_right (Int.ofNat_le.mpr (le_of_not_ge hmab))
      rwa [hm] at h2
  have hb4_ch : δ 4 - (w : ℤ) ≤ -1 ∨ δ 4 - (w : ℤ) ≤ (x2 : ℤ) + y3p - 1 - w ∨ δ 4 - (w : ℤ) ≤ (y2 : ℤ) + x3p - 1 - w := by
    have hm := hmid 4 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    simp only [show (4 - 1 : ℕ) = 3 by rfl, show ¬(4 = 5) by decide, ↓reduceIte] at hm
    rcases le_max_iff.mp hm with h | h
    · exact Or.inl h
    · rcases le_max_iff.mp h with h | h
      · exact Or.inr (Or.inl (by clear hmid hD_bd h1 h2 h3_0 h3_a h3_b h1_ch h2_ch; omega))
      · rcases le_max_iff.mp h with h | h
        · exact Or.inr (Or.inr (by clear hmid hD_bd h1 h2 h3_0 h3_a h3_b h1_ch h2_ch; omega))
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
    clear hmid hD_bd h1 h2 h3_0 h3_a h3_b h1_ch h2_ch hb4_ch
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
    have hqDm1 : gap2Q w bstar (D - 1) ≤ gap2Q w bstar 4 := gap2Q_anti w bstar (by omega)
    have hmy : min (gap2Q w bstar (D - 1)) y3p ≤ min (gap2Q w bstar 4) y3p := min_le_min hqDm1 le_rfl
    have hmx : min (gap2Q w bstar (D - 1)) x3p ≤ min (gap2Q w bstar 4) x3p := min_le_min hqDm1 le_rfl
    clear hmid h1 h2 h3_0 h3_a h3_b h1_ch h2_ch hb4_ch hD_ch_of_le
    refine le_trans hD_bd (max_le (le_max_left _ _) (max_le ?_ (max_le ?_ ?_)))
    · exact le_trans (by omega) (le_trans (le_max_left _ _) (le_max_right _ _))
    · exact le_trans (by omega) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    · exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  by_cases hD5 : D = 5
  · subst hD5
    rw [show (5 - 1 : ℕ) = 4 by rfl, Finset.Icc_self, Finset.sum_singleton]
    exact gap2_a2ii_case2b_bstar1_core hD hw hb1 hs hsw ht htw hx2q hy2q hbig
      hx3_x2 hx3_q3 hy3_y2 hy3_q3 hma hmb
      (δ 1 - (w : ℤ)) (δ 2 - (w : ℤ)) (δ 3 - (w : ℤ)) (δ 4 - (w : ℤ)) (δ 5 - (w : ℤ))
      h1_ch h2_ch h3_0' h3_a' h3_b'
      hb4_ch (hD_ch_of_le _ hD_le5)
  · have hD6 : 6 ≤ D := by omega
    have hU : Finset.Icc 4 (D - 1) = insert 4 (insert 5 (Finset.Icc 6 (D - 1))) := by
      ext h; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hU, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have h6_sum : ∑ h ∈ Finset.Icc 6 (D - 1), (δ h - (w : ℤ)) ≤ 0 := by
      refine Finset.sum_nonpos (fun h hh => ?_)
      have hh1 := (Finset.mem_Icc.mp hh).1; have hh2 := (Finset.mem_Icc.mp hh).2
      have hqh : gap2Q w bstar (h - 1) ≤ gap2Q w bstar 5 := gap2Q_anti w bstar (by omega)
      have hmy : min (gap2Q w bstar (h - 1)) y3p ≤ gap2Q w bstar 5 := le_trans (min_le_left _ _) hqh
      have hmx : min (gap2Q w bstar (h - 1)) x3p ≤ gap2Q w bstar 5 := le_trans (min_le_left _ _) hqh
      have hm := hmid h (Finset.mem_Icc.mpr ⟨by omega, hh2⟩)
      clear hmid hD_bd h1 h2 h3_0 h3_a h3_b h1_ch h2_ch hb4_ch hD_ch_of_le hD_le5
      refine le_trans hm (max_le (by omega) (max_le (by omega) (max_le (by omega) ?_)))
      split_ifs <;> omega
    have hD0 : δ D - (w : ℤ) ≤ 0 := by
      have hqDm1 : gap2Q w bstar (D - 1) ≤ gap2Q w bstar 5 := gap2Q_anti w bstar (by omega)
      have hmy : min (gap2Q w bstar (D - 1)) y3p ≤ gap2Q w bstar 5 := le_trans (min_le_left _ _) hqDm1
      have hmx : min (gap2Q w bstar (D - 1)) x3p ≤ gap2Q w bstar 5 := le_trans (min_le_left _ _) hqDm1
      clear hmid h1 h2 h3_0 h3_a h3_b h1_ch h2_ch hb4_ch hD_ch_of_le hD_le5 h6_sum
      refine le_trans hD_bd (max_le (by omega) (max_le (by omega) (max_le (by omega) (by omega))))
    have h5D_le : (δ 5 - (w : ℤ)) + (δ D - (w : ℤ)) ≤ max ((gap2Q w bstar 2 : ℤ) - 1 - w)
        (max (((x2 + min (gap2Q w bstar 4) y3p - 1 : ℕ) : ℤ) - w)
          (max (((y2 + min (gap2Q w bstar 4) x3p - 1 : ℕ) : ℤ) - w)
            (((x3p + y3p - 1 : ℕ) : ℤ) - w))) := by
      have h5 := hmid 5 (Finset.mem_Icc.mpr ⟨by decide, by omega⟩)
      simp only [show (5 - 1 : ℕ) = 4 by rfl, ↓reduceIte] at h5
      rcases le_max_iff.mp h5 with h5m1 | h5r
      · linarith [hD_le5]
      · exact le_trans (by linarith) (le_max_right _ _)
    have hcore := gap2_a2ii_case2b_bstar1_core hD hw hb1 hs hsw ht htw hx2q hy2q hbig
      hx3_x2 hx3_q3 hy3_y2 hy3_q3 hma hmb
      (δ 1 - (w : ℤ)) (δ 2 - (w : ℤ)) (δ 3 - (w : ℤ)) (δ 4 - (w : ℤ)) ((δ 5 - (w : ℤ)) + (δ D - (w : ℤ)))
      h1_ch h2_ch h3_0' h3_a' h3_b'
      hb4_ch (hD_ch_of_le _ h5D_le)
    linarith

set_option maxHeartbeats 400000 in
/-- One-sided (`t ≤ s`) pure-linear arithmetic core for Case 2b (`D ≥ 8, 3 * b* ≤ D - 1`). -/
private lemma gap2_a2ii_case2b_large_half {D w bstar q2 q3 q4 q6 s t x2 y2 x3p y3p ma mb : ℕ}
    (hD : 8 ≤ D) (hw : D + 1 ≤ w) (hb : 3 * bstar ≤ D - 1)
    (hq2 : 3 * q2 ≤ 2 * w + 1 + bstar) (hq3 : 4 * q3 ≤ 2 * w + 1 + bstar)
    (hq4 : 5 * q4 ≤ 2 * w + 1 + bstar) (hq6 : 7 * q6 ≤ 2 * w + 1 + bstar)
    (hq2_le : q2 ≤ q3 + q6)
    (hs : x2 ≤ s) (hsw : s ≤ w) (ht : y2 ≤ t) (htw : t ≤ w) (hst : t ≤ s)
    (hx2q : x2 ≤ q2) (hy2q : y2 ≤ q2) (hbig : w + 1 < x2 + y2)
    (hx3_x2 : x3p ≤ x2) (hx3_q3 : x3p ≤ q3)
    (hy3_y2 : y3p ≤ y2) (hy3_q3 : y3p ≤ q3)
    (hma : 3 * ma ≤ 2 * w + 1 + (s - x2)) (hmb : 3 * mb ≤ 2 * w + 1 + (t - y2))
    (d1 d2 d3 b4 b5 bD tail : ℤ)
    (h1 : d1 ≤ (s : ℤ) - 1 - w)
    (hd2 : (d2 ≤ (ma : ℤ) - w ∧ mb ≤ ma) ∨ (d2 ≤ (mb : ℤ) - w ∧ ma ≤ mb))
    (hd3_0 : d3 ≤ (x2 : ℤ) + y2 - 1 - w)
    (hd3_a : 1 ≤ y3p → d3 ≤ (x2 : ℤ) + y2 - 1 - ((y3p + s - ma - 1 : ℕ) : ℤ) - w)
    (hd3_b : 1 ≤ x3p → d3 ≤ (x2 : ℤ) + y2 - 1 - ((x3p + t - mb - 1 : ℕ) : ℤ) - w)
    (hb4 : b4 ≤ -1 ∨ b4 ≤ (x2 : ℤ) + y3p - 1 - w ∨ b4 ≤ (y2 : ℤ) + x3p - 1 - w)
    (hb5 : b5 ≤ -1 ∨ (b5 ≤ (x2 : ℤ) + q4 - 1 - w ∧ b5 ≤ (x2 : ℤ) + y3p - 1 - w) ∨
      (b5 ≤ (y2 : ℤ) + q4 - 1 - w ∧ b5 ≤ (y2 : ℤ) + x3p - 1 - w) ∨
      b5 ≤ (x3p : ℤ) + y3p - 1 - w)
    (hbD : bD ≤ (q2 : ℤ) - 1 - w ∨ (bD ≤ (q3 : ℤ) + q6 - 1 - w ∧ bD ≤ (x3p : ℤ) + y3p - 1 - w))
    (htail_le : tail ≤ 1 ∧ 5 * tail ≤ -9 * (bstar : ℤ) + 55) :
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
  have hq2_le' : (q2 : ℤ) ≤ q3 + q6 := by exact_mod_cast hq2_le
  have hs' : (x2 : ℤ) ≤ s := by exact_mod_cast hs
  have hsw' : (s : ℤ) ≤ w := by exact_mod_cast hsw
  have ht' : (y2 : ℤ) ≤ t := by exact_mod_cast ht
  have htw' : (t : ℤ) ≤ w := by exact_mod_cast htw
  have hst' : (t : ℤ) ≤ s := by exact_mod_cast hst
  have hx2q' : (x2 : ℤ) ≤ q2 := by exact_mod_cast hx2q
  have hy2q' : (y2 : ℤ) ≤ q2 := by exact_mod_cast hy2q
  have hbig' : (w : ℤ) + 2 ≤ x2 + y2 := by
    have h1' : (w + 2 : ℤ) ≤ ((x2 + y2 : ℕ) : ℤ) := by exact_mod_cast hbig
    push_cast at h1'; linarith
  have hx3_x2' : (x3p : ℤ) ≤ x2 := by exact_mod_cast hx3_x2
  have hx3_q3' : (x3p : ℤ) ≤ q3 := by exact_mod_cast hx3_q3
  have hy3_y2' : (y3p : ℤ) ≤ y2 := by exact_mod_cast hy3_y2
  have hy3_q3' : (y3p : ℤ) ≤ q3 := by exact_mod_cast hy3_q3
  have hma' : 3 * (ma : ℤ) ≤ 2 * w + 1 + s - x2 := by
    have h1' : (3 * ma : ℤ) ≤ ((2 * w + 1 + (s - x2) : ℕ) : ℤ) := by exact_mod_cast hma
    push_cast [Nat.cast_sub hs] at h1'; linarith
  have hmb' : 3 * (mb : ℤ) ≤ 2 * w + 1 + t - y2 := by
    have h1' : (3 * mb : ℤ) ≤ ((2 * w + 1 + (t - y2) : ℕ) : ℤ) := by exact_mod_cast hmb
    push_cast [Nat.cast_sub ht] at h1'; linarith
  have hx3_nn : (0 : ℤ) ≤ x3p := Nat.cast_nonneg _
  have hy3_nn : (0 : ℤ) ≤ y3p := Nat.cast_nonneg _
  have hb_nn : (0 : ℤ) ≤ bstar := Nat.cast_nonneg _
  have ⟨htail1, htail2⟩ := htail_le
  clear hD hw hb hq2 hq3 hq4 hq6 hq2_le hs hsw ht htw hst hx2q hy2q hbig hx3_x2 hx3_q3 hy3_y2 hy3_q3 hma hmb htail_le
  by_cases hy0 : y3p = 0
  · by_cases hx0 : x3p = 0
    · subst hy0; subst hx0
      simp only [Nat.cast_zero] at hx3_x2' hx3_q3' hy3_y2' hy3_q3' hb4 hb5 hbD
      have hb4' : b4 ≤ -1 := by rcases hb4 with h | h | h <;> linarith
      have hb5' : b5 ≤ -1 := by rcases hb5 with h | ⟨_, h⟩ | ⟨_, h⟩ | h <;> linarith
      have hbD' : bD ≤ (q2 : ℤ) - 1 - w := by rcases hbD with h | ⟨_, h⟩ <;> linarith
      rcases hd2 with ⟨h2, hmab⟩ | ⟨h2, hmab⟩ <;> linarith
    · have h3b := hd3_b (by omega)
      have h3b_lin : d3 ≤ (x2 : ℤ) + y2 - x3p - t + mb - w ∨ (x3p : ℤ) + t ≤ mb := by omega
      subst hy0
      simp only [Nat.cast_zero] at hy3_y2' hy3_q3' hb4 hb5 hbD
      have hb4' : b4 ≤ -1 ∨ b4 ≤ (y2 : ℤ) + x3p - 1 - w := by
        rcases hb4 with h | h | h
        · exact Or.inl h
        · exact Or.inl (by linarith)
        · exact Or.inr h
      have hb5' : b5 ≤ -1 ∨ (b5 ≤ (y2 : ℤ) + q4 - 1 - w ∧ b5 ≤ (y2 : ℤ) + x3p - 1 - w) := by
        rcases hb5 with h | ⟨_, h⟩ | h | h
        · exact Or.inl h
        · exact Or.inl (by linarith)
        · exact Or.inr h
        · exact Or.inl (by linarith)
      have hbD' : bD ≤ (q2 : ℤ) - 1 - w := by
        rcases hbD with h | ⟨_, h⟩ <;> linarith
      clear hb4 hb5 hbD hd3_a hd3_b h3b
      have hd2' : (d2 ≤ (ma : ℤ) - w ∧ (mb : ℤ) ≤ ma) ∨ (d2 ≤ (mb : ℤ) - w ∧ (ma : ℤ) ≤ mb) := by
        rcases hd2 with ⟨h2, h⟩ | ⟨h2, h⟩
        · exact Or.inl ⟨h2, by exact_mod_cast h⟩
        · exact Or.inr ⟨h2, by exact_mod_cast h⟩
      rcases hd2' with ⟨h2, hmab⟩ | ⟨h2, hmab⟩ <;>
        rcases h3b_lin with h3b' | h3b' <;> rcases hb4' with h4 | h4 <;>
        rcases hb5' with h5 | ⟨h5a, h5b⟩ <;> linarith
  · by_cases hx0 : x3p = 0
    · have h3a := hd3_a (by omega)
      have h3a_lin : d3 ≤ (x2 : ℤ) + y2 - y3p - s + ma - w ∨ (y3p : ℤ) + s ≤ ma := by omega
      subst hx0
      simp only [Nat.cast_zero] at hx3_x2' hx3_q3' hb4 hb5 hbD
      have hb4' : b4 ≤ -1 ∨ b4 ≤ (x2 : ℤ) + y3p - 1 - w := by
        rcases hb4 with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact Or.inl (by linarith)
      have hb5' : b5 ≤ -1 ∨ (b5 ≤ (x2 : ℤ) + q4 - 1 - w ∧ b5 ≤ (x2 : ℤ) + y3p - 1 - w) := by
        rcases hb5 with h | h | ⟨_, h⟩ | h
        · exact Or.inl h
        · exact Or.inr h
        · exact Or.inl (by linarith)
        · exact Or.inl (by linarith)
      have hbD' : bD ≤ (q2 : ℤ) - 1 - w := by
        rcases hbD with h | ⟨_, h⟩ <;> linarith
      clear hb4 hb5 hbD hd3_a hd3_b h3a
      have hd2' : (d2 ≤ (ma : ℤ) - w ∧ (mb : ℤ) ≤ ma) ∨ (d2 ≤ (mb : ℤ) - w ∧ (ma : ℤ) ≤ mb) := by
        rcases hd2 with ⟨h2, h⟩ | ⟨h2, h⟩
        · exact Or.inl ⟨h2, by exact_mod_cast h⟩
        · exact Or.inr ⟨h2, by exact_mod_cast h⟩
      rcases hd2' with ⟨h2, hmab⟩ | ⟨h2, hmab⟩ <;>
        rcases h3a_lin with h3a' | h3a' <;> rcases hb4' with h4 | h4 <;>
        rcases hb5' with h5 | ⟨h5a, h5b⟩ <;> linarith
    · have h3a := hd3_a (by omega)
      have h3b := hd3_b (by omega)
      have h3a_lin : d3 ≤ (x2 : ℤ) + y2 - y3p - s + ma - w ∨ (y3p : ℤ) + s ≤ ma := by omega
      have h3b_lin : d3 ≤ (x2 : ℤ) + y2 - x3p - t + mb - w ∨ (x3p : ℤ) + t ≤ mb := by omega
      have hbD' : bD ≤ (q3 : ℤ) + q6 - 1 - w := by
        rcases hbD with h | ⟨h, _⟩ <;> linarith
      clear hbD hd3_a hd3_b h3a h3b
      have hd2' : (d2 ≤ (ma : ℤ) - w ∧ (mb : ℤ) ≤ ma) ∨ (d2 ≤ (mb : ℤ) - w ∧ (ma : ℤ) ≤ mb) := by
        rcases hd2 with ⟨h2, h⟩ | ⟨h2, h⟩
        · exact Or.inl ⟨h2, by exact_mod_cast h⟩
        · exact Or.inr ⟨h2, by exact_mod_cast h⟩
      rcases hd2' with ⟨h2, hmab⟩ | ⟨h2, hmab⟩ <;>
        rcases h3a_lin with h3a' | h3a' <;> rcases h3b_lin with h3b' | h3b' <;>
        rcases hb4 with h4 | h4 | h4 <;> rcases hb5 with h5 | ⟨h5a, h5b⟩ | ⟨h5a, h5b⟩ | h5 <;> linarith

/-- Core pure-linear arithmetic step for Case 2b (`D ≥ 8, 3 * b* ≤ D - 1`). -/
private lemma gap2_a2ii_case2b_large_core {D w bstar s t x2 y2 x3p y3p ma mb : ℕ}
    (hD : 8 ≤ D) (hw : D + 1 ≤ w) (hb : 3 * bstar ≤ D - 1)
    (hs : x2 ≤ s) (hsw : s ≤ w) (ht : y2 ≤ t) (htw : t ≤ w)
    (hx2q : x2 ≤ gap2Q w bstar 2) (hy2q : y2 ≤ gap2Q w bstar 2)
    (hbig : w + 1 < x2 + y2)
    (hx3_x2 : x3p ≤ x2) (hx3_q3 : x3p ≤ gap2Q w bstar 3)
    (hy3_y2 : y3p ≤ y2) (hy3_q3 : y3p ≤ gap2Q w bstar 3)
    (hma : 3 * ma ≤ 2 * w + 1 + (s - x2)) (hmb : 3 * mb ≤ 2 * w + 1 + (t - y2))
    (d1 d2 d3 b4 b5 bD tail : ℤ)
    (hd1 : d1 ≤ (s : ℤ) - 1 - w ∧ t ≤ s ∨ d1 ≤ (t : ℤ) - 1 - w ∧ s ≤ t)
    (hd2 : d2 ≤ (ma : ℤ) - w ∧ mb ≤ ma ∨ d2 ≤ (mb : ℤ) - w ∧ ma ≤ mb)
    (hd3_0 : d3 ≤ (x2 : ℤ) + y2 - 1 - w)
    (hd3_a : 1 ≤ y3p → d3 ≤ (x2 : ℤ) + y2 - 1 - ((y3p + s - ma - 1 : ℕ) : ℤ) - w)
    (hd3_b : 1 ≤ x3p → d3 ≤ (x2 : ℤ) + y2 - 1 - ((x3p + t - mb - 1 : ℕ) : ℤ) - w)
    (hb4 : b4 ≤ -1 ∨ b4 ≤ (x2 : ℤ) + y3p - 1 - w ∨ b4 ≤ (y2 : ℤ) + x3p - 1 - w)
    (hb5 : b5 ≤ -1 ∨ (b5 ≤ (x2 : ℤ) + gap2Q w bstar 4 - 1 - w ∧ b5 ≤ (x2 : ℤ) + y3p - 1 - w) ∨
      (b5 ≤ (y2 : ℤ) + gap2Q w bstar 4 - 1 - w ∧ b5 ≤ (y2 : ℤ) + x3p - 1 - w) ∨
      b5 ≤ (x3p : ℤ) + y3p - 1 - w)
    (hbD : bD ≤ (gap2Q w bstar 2 : ℤ) - 1 - w ∨
      (bD ≤ (gap2Q w bstar 3 : ℤ) + gap2Q w bstar 6 - 1 - w ∧ bD ≤ (x3p : ℤ) + y3p - 1 - w))
    (htail_le : tail ≤ 1 ∧ 5 * tail ≤ -9 * (bstar : ℤ) + 55) :
    d1 + d2 + d3 + b4 + b5 + tail + bD ≤ 0 := by
  have hq2 := gap2Q_mul_le w bstar 2
  have hq3 := gap2Q_mul_le w bstar 3
  have hq4 := gap2Q_mul_le w bstar 4
  have hq6 := gap2Q_mul_le w bstar 6
  have hq2_le : gap2Q w bstar 2 ≤ gap2Q w bstar 3 + gap2Q w bstar 6 := by
    unfold gap2Q; omega
  rcases hd1 with ⟨h1, hst⟩ | ⟨h1, hst⟩
  · exact gap2_a2ii_case2b_large_half hD hw hb hq2 hq3 hq4 hq6 hq2_le
      hs hsw ht htw hst hx2q hy2q hbig hx3_x2 hx3_q3 hy3_y2 hy3_q3 hma hmb
      d1 d2 d3 b4 b5 bD tail h1 hd2 hd3_0 hd3_a hd3_b hb4 hb5 hbD htail_le
  · exact gap2_a2ii_case2b_large_half hD hw hb hq2 hq3 hq4 hq6 hq2_le
      ht htw hs hsw hst hy2q hx2q (by omega) hy3_y2 hy3_q3 hx3_x2 hx3_q3 hmb hma
      d1 d2 d3 b4 b5 bD tail h1 hd2.symm (by omega)
      (fun hx => by have := hd3_b hx; omega) (fun hy => by have := hd3_a hy; omega)
      (by rcases hb4 with h | h | h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h))
      (by rcases hb5 with h | h | h | h; exact Or.inl h; exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr (by omega))))
      (by rcases hbD with h | ⟨ha, hb'⟩; exact Or.inl h; exact Or.inr ⟨ha, by omega⟩)
      htail_le

set_option maxHeartbeats 400000 in
/-- **Case A2-II Subcase 2b (`D ≥ 8, b₁ ≥ 4, 3 * b* ≤ D - 1`)**: handles ALL `b*`! -/
theorem gap2_a2ii_case2b_large {D w bstar s t x2 y2 x3p y3p ma mb : ℕ}
    (hD : 8 ≤ D) (hw : D + 1 ≤ w) (hb : 3 * bstar ≤ D - 1)
    (hs : x2 ≤ s) (hsw : s ≤ w) (ht : y2 ≤ t) (htw : t ≤ w)
    (hx2q : x2 ≤ gap2Q w bstar 2) (hy2q : y2 ≤ gap2Q w bstar 2)
    (hbig : w + 1 < x2 + y2)
    (hx3 : x3p ≤ min x2 (gap2Q w bstar 3)) (hy3 : y3p ≤ min y2 (gap2Q w bstar 3))
    (hma : 3 * ma ≤ 2 * w + 1 + (s - x2)) (hmb : 3 * mb ≤ 2 * w + 1 + (t - y2))
    (δ : ℕ → ℤ)
    (h1 : δ 1 - (w : ℤ) ≤ (max s t : ℤ) - 1 - w)
    (h2 : δ 2 - (w : ℤ) ≤ (max ma mb : ℤ) - w)
    (h3_0 : δ 3 - (w : ℤ) ≤ ((x2 + y2 - 1 : ℕ) : ℤ) - w)
    (h3_a : 1 ≤ y3p → δ 3 - (w : ℤ) ≤ ((x2 + y2 - 1 : ℕ) : ℤ) - ((y3p + s - ma - 1 : ℕ) : ℤ) - w)
    (h3_b : 1 ≤ x3p → δ 3 - (w : ℤ) ≤ ((x2 + y2 - 1 : ℕ) : ℤ) - ((x3p + t - mb - 1 : ℕ) : ℤ) - w)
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
  have hq5 := gap2Q_mul_le w bstar 5
  have hq6 := gap2Q_mul_le w bstar 6
  have hq7 := gap2Q_mul_le w bstar 7
  have hq8 := gap2Q_mul_le w bstar 8
  have hq9 := gap2Q_mul_le w bstar 9
  have hq34 : gap2Q w bstar 3 + gap2Q w bstar 4 ≤ gap2Q w bstar 2 + gap2Q w bstar 5 := by
    unfold gap2Q; omega
  have hx3_x2 : x3p ≤ x2 := le_trans hx3 (min_le_left _ _)
  have hx3_q3 : x3p ≤ gap2Q w bstar 3 := le_trans hx3 (min_le_right _ _)
  have hy3_y2 : y3p ≤ y2 := le_trans hy3 (min_le_left _ _)
  have hy3_q3 : y3p ≤ gap2Q w bstar 3 := le_trans hy3 (min_le_right _ _)
  have h3_0' : δ 3 - (w : ℤ) ≤ (x2 : ℤ) + y2 - 1 - w := by
    clear hmid hD_bd h1 h2 h3_a h3_b; omega
  have h3_a' : 1 ≤ y3p → δ 3 - (w : ℤ) ≤ (x2 : ℤ) + y2 - 1 - ((y3p + s - ma - 1 : ℕ) : ℤ) - w := by
    intro hy; have := h3_a hy; clear hmid hD_bd h1 h2 h3_0 h3_a h3_b; omega
  have h3_b' : 1 ≤ x3p → δ 3 - (w : ℤ) ≤ (x2 : ℤ) + y2 - 1 - ((x3p + t - mb - 1 : ℕ) : ℤ) - w := by
    intro hx; have := h3_b hx; clear hmid hD_bd h1 h2 h3_0 h3_a h3_b; omega
  rw [gap2_Icc_1_D_split (by omega : 5 ≤ D)]
  have h11 : ∀ h ∈ Finset.Icc 11 (D - 1), δ h - (w : ℤ) ≤ -1 := fun h hh => by
    have hh1 := (Finset.mem_Icc.mp hh).1; have hh2 := (Finset.mem_Icc.mp hh).2
    have hD11 : 11 ≤ D := Nat.le_of_lt (Nat.lt_of_le_of_lt hh1 (Nat.lt_of_le_of_lt hh2 (Nat.sub_lt (by omega) (by decide))))
    have hqh : gap2Q w bstar (h - 1) ≤ gap2Q w bstar 10 := gap2Q_anti w bstar (by omega)
    have hq210 := q2_add_q10_le_w hD11 hw hb
    have hm := hmid h (Finset.mem_Icc.mpr ⟨by omega, hh2⟩)
    clear hmid hD_bd h1 h2 h3_0 h3_a h3_b h3_0' h3_a' h3_b'
    refine le_trans hm (max_le le_rfl (max_le (by omega) (max_le (by omega) ?_)))
    split_ifs <;> omega
  have htail := gap2_sum_Icc_4_split (by omega : 5 ≤ D) (fun h => δ h - (w : ℤ)) h11
  set e6 : ℤ := ((gap2Q w bstar 2 + gap2Q w bstar 5 - 1 - w : ℕ) : ℤ)
  set e7 : ℤ := ((gap2Q w bstar 2 + gap2Q w bstar 6 - 1 - w : ℕ) : ℤ)
  set e8 : ℤ := ((gap2Q w bstar 2 + gap2Q w bstar 7 - 1 - w : ℕ) : ℤ)
  set e9 : ℤ := ((gap2Q w bstar 2 + gap2Q w bstar 8 - 1 - w : ℕ) : ℤ)
  set e10 : ℤ := ((gap2Q w bstar 2 + gap2Q w bstar 9 - 1 - w : ℕ) : ℤ)
  have h410 := gap2_sum_Icc_4_10_bound (by omega : 5 ≤ D) (fun h => δ h - (w : ℤ))
    (δ 4 - (w : ℤ)) (δ 5 - (w : ℤ)) e6 e7 e8 e9 e10
    (fun _ => le_rfl) (fun _ => le_rfl)
    (fun hh => by have hm := hmid 6 (Finset.mem_Icc.mpr ⟨by decide, hh⟩); simp only [show (6 - 1 : ℕ) = 5 by rfl, show ¬(6 = 5) by decide, ↓reduceIte] at hm; clear hmid hD_bd h1 h2 h3_0 h3_a h3_b h3_0' h3_a' h3_b' h11 htail; dsimp only [e6]; omega)
    (fun hh => by have hm := hmid 7 (Finset.mem_Icc.mpr ⟨by decide, hh⟩); simp only [show (7 - 1 : ℕ) = 6 by rfl, show ¬(7 = 5) by decide, show ¬(7 = 6) by decide, ↓reduceIte] at hm; clear hmid hD_bd h1 h2 h3_0 h3_a h3_b h3_0' h3_a' h3_b' h11 htail; dsimp only [e7]; omega)
    (fun hh => by have hm := hmid 8 (Finset.mem_Icc.mpr ⟨by decide, hh⟩); simp only [show (8 - 1 : ℕ) = 7 by rfl, show ¬(8 = 5) by decide, show ¬(8 = 6) by decide, ↓reduceIte] at hm; clear hmid hD_bd h1 h2 h3_0 h3_a h3_b h3_0' h3_a' h3_b' h11 htail; dsimp only [e8]; omega)
    (fun hh => by have hm := hmid 9 (Finset.mem_Icc.mpr ⟨by decide, hh⟩); simp only [show (9 - 1 : ℕ) = 8 by rfl, show ¬(9 = 5) by decide, show ¬(9 = 6) by decide, ↓reduceIte] at hm; clear hmid hD_bd h1 h2 h3_0 h3_a h3_b h3_0' h3_a' h3_b' h11 htail; dsimp only [e9]; omega)
    (fun hh => by have hm := hmid 10 (Finset.mem_Icc.mpr ⟨by decide, hh⟩); simp only [show (10 - 1 : ℕ) = 9 by rfl, show ¬(10 = 5) by decide, show ¬(10 = 6) by decide, ↓reduceIte] at hm; clear hmid hD_bd h1 h2 h3_0 h3_a h3_b h3_0' h3_a' h3_b' h11 htail; dsimp only [e10]; omega)
  -- Bound the tail `(∑_{6..D-1})` by a single scalar `tail` satisfying `tail ≤ 1 ∧ tail ≤ -b* + 11`!
  set tail : ℤ := (if 7 ≤ D then e6 else 0) + (if 8 ≤ D then e7 else 0) +
      (if 9 ≤ D then e8 else 0) + (if 10 ≤ D then e9 else 0) +
      (if 11 ≤ D then e10 else 0) - ((D - 11 : ℕ) : ℤ)
  have htail_bd : tail ≤ 1 ∧ 5 * tail ≤ -9 * (bstar : ℤ) + 55 := by
    clear hmid hD_bd h1 h2 h3_0 h3_a h3_b h3_0' h3_a' h3_b' h11 htail h410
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
      have h := gap2_tail_6_10_le_one hD10 hw hb
      dsimp only [tail]
      simp only [show 7 ≤ D by omega, show 8 ≤ D by omega, show 9 ≤ D by omega,
        show 10 ≤ D by omega, show 11 ≤ D by omega, ↓reduceIte]
      exact ⟨h.1, h.2⟩
  have hsum_split : ∑ h ∈ Finset.Icc 4 (D - 1), (δ h - (w : ℤ)) ≤ (δ 4 - (w : ℤ)) + (δ 5 - (w : ℤ)) + tail := by
    simp only [show 6 ≤ D by omega, ↓reduceIte] at h410
    dsimp only [tail]; linarith
  have hd1 : δ 1 - (w : ℤ) ≤ (s : ℤ) - 1 - w ∧ t ≤ s ∨ δ 1 - (w : ℤ) ≤ (t : ℤ) - 1 - w ∧ s ≤ t := by
    by_cases hst : t ≤ s
    · left; refine ⟨?_, hst⟩
      have hm : (max s t : ℤ) = (s : ℤ) := max_eq_left (Int.ofNat_le.mpr hst)
      rwa [hm] at h1
    · right; refine ⟨?_, le_of_not_ge hst⟩
      have hm : (max s t : ℤ) = (t : ℤ) := max_eq_right (Int.ofNat_le.mpr (le_of_not_ge hst))
      rwa [hm] at h1
  have hd2 : δ 2 - (w : ℤ) ≤ (ma : ℤ) - w ∧ mb ≤ ma ∨ δ 2 - (w : ℤ) ≤ (mb : ℤ) - w ∧ ma ≤ mb := by
    by_cases hmab : mb ≤ ma
    · left; refine ⟨?_, hmab⟩
      have hm : (max ma mb : ℤ) = (ma : ℤ) := max_eq_left (Int.ofNat_le.mpr hmab)
      rwa [hm] at h2
    · right; refine ⟨?_, le_of_not_ge hmab⟩
      have hm : (max ma mb : ℤ) = (mb : ℤ) := max_eq_right (Int.ofNat_le.mpr (le_of_not_ge hmab))
      rwa [hm] at h2
  have hb4 : δ 4 - (w : ℤ) ≤ -1 ∨ δ 4 - (w : ℤ) ≤ (x2 : ℤ) + y3p - 1 - w ∨ δ 4 - (w : ℤ) ≤ (y2 : ℤ) + x3p - 1 - w := by
    have h4le : 4 ≤ D - 1 := Nat.le_sub_one_of_lt (lt_of_lt_of_le (by decide : 4 < 8) hD)
    have hm := hmid 4 (Finset.mem_Icc.mpr ⟨le_rfl, h4le⟩)
    simp only [show (4 - 1 : ℕ) = 3 by rfl, show ¬(4 = 5) by decide, show ¬(4 = 6) by decide, ↓reduceIte] at hm
    clear hmid hD_bd h1 h2 h3_0 h3_a h3_b h3_0' h3_a' h3_b' h11 htail h410 hsum_split htail_bd hd1 hd2 e6 e7 e8 e9 e10 tail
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
    clear hmid hD_bd h1 h2 h3_0 h3_a h3_b h3_0' h3_a' h3_b' h11 htail h410 hsum_split htail_bd hd1 hd2 hb4 e6 e7 e8 e9 e10 tail
    rcases le_max_iff.mp hm with h | h
    · exact Or.inl h
    · rcases le_max_iff.mp h with h | h
      · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
      · rcases le_max_iff.mp h with h | h
        · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
        · by_cases h0 : x3p + y3p = 0
          · exact Or.inl (by omega)
          · exact Or.inr (Or.inr (Or.inr (by omega)))
  have hbD : δ D - (w : ℤ) ≤ (gap2Q w bstar 2 : ℤ) - 1 - w ∨
      (δ D - (w : ℤ) ≤ (gap2Q w bstar 3 : ℤ) + gap2Q w bstar 6 - 1 - w ∧ δ D - (w : ℤ) ≤ (x3p : ℤ) + y3p - 1 - w) := by
    clear hmid h1 h2 h3_0 h3_a h3_b h3_0' h3_a' h3_b' h11 htail h410 hsum_split htail_bd hd1 hd2 hb4 hb5 e6 e7 e8 e9 e10 tail
    rcases le_max_iff.mp hD_bd with h | h
    · exact Or.inl h
    · by_cases h0 : x3p + y3p = 0
      · exact Or.inl (by omega)
      · exact Or.inr ⟨by omega, by omega⟩
  have hcore := gap2_a2ii_case2b_large_core hD hw hb hs hsw ht htw hx2q hy2q hbig
    hx3_x2 hx3_q3 hy3_y2 hy3_q3 hma hmb
    (δ 1 - (w : ℤ)) (δ 2 - (w : ℤ)) (δ 3 - (w : ℤ)) (δ 4 - (w : ℤ)) (δ 5 - (w : ℤ)) (δ D - (w : ℤ)) tail
    hd1 hd2 h3_0' h3_a' h3_b'
    hb4 hb5 hbD htail_bd
  linarith

end Erdos561
