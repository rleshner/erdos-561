module

public import Erdos561.Gap2.Arith.Gap2CaseIIFitBdryArith2

@[expose] public section

namespace Erdos561

/-- `D ≥ 34` core for `18 * (D / 2 - 1)` (`9 * 18 * 393264 = 63708768 > 63000000`). -/
private lemma fitBdry_yD_zero_D34_core18 {D w b Bonus B_hi Ustar : ℕ}
    (hD34 : 34 ≤ D) (h3b : 3 * b < D) (hD2w : D ≤ 2 * w) (_hBonus1 : 1 ≤ Bonus)
    (hBhi : 2 * B_hi ≤ (b + 1) * b)
    (hUstar : 1000000 * Ustar ≤ 417649 * (2 * w + 1) + 50421 * b) :
    (D / 2 - 1) * (w + 1 + b) + 2 * B_hi ≤
      18 * (D / 2 - 1) * (w + 1 - Ustar) + (D / 2 + 1) * Bonus + D / 2 := by
  set m := D / 2
  have hm17 : 17 ≤ m := by omega
  have hcU : 164702 * w + 582351 ≤ 1000000 * (w + 1 - Ustar) + 50421 * b := by omega
  have hBb_mw : 9 * (2 * B_hi) ≤ 6 * ((m - 1) * w) := by
    have h1' : 3 * (2 * B_hi) ≤ 3 * (m - 1) * b :=
      calc 3 * (2 * B_hi) ≤ 3 * ((b + 1) * b) := Nat.mul_le_mul_left 3 hBhi
        _ = (3 * b + 3) * b := by ring
        _ ≤ 3 * (m - 1) * b := Nat.mul_le_mul_right b (by omega)
    calc 9 * (2 * B_hi) = 3 * (3 * (2 * B_hi)) := by ring
      _ ≤ 3 * (3 * (m - 1) * b) := Nat.mul_le_mul_left 3 h1'
      _ = 3 * (m - 1) * (3 * b) := by ring
      _ ≤ 3 * (m - 1) * (2 * w) := Nat.mul_le_mul_left _ (by omega)
      _ = 6 * ((m - 1) * w) := by ring
  have hmb_mw : 3 * ((m - 1) * b) ≤ 2 * ((m - 1) * w) :=
    calc 3 * ((m - 1) * b) = (m - 1) * (3 * b) := by ring
      _ ≤ (m - 1) * (2 * w) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * ((m - 1) * w) := by ring
  have h1 := Nat.mul_le_mul_left (18 * (m - 1)) hcU
  have h1'' : 18 * 393264 * ((m - 1) * w) + 18 * 1747053 * (m - 1) ≤
      3000000 * (18 * (m - 1) * (w + 1 - Ustar)) := by
    have h3 := Nat.mul_le_mul_left 3 h1
    have hA : 3 * (18 * (m - 1) * (164702 * w + 582351)) =
        18 * 494106 * ((m - 1) * w) + 18 * 1747053 * (m - 1) := by ring
    have hB : 3 * (18 * (m - 1) * (1000000 * (w + 1 - Ustar) + 50421 * b)) =
        3000000 * (18 * (m - 1) * (w + 1 - Ustar)) + 18 * 50421 * (3 * ((m - 1) * b)) := by ring
    have hC : 18 * 50421 * (3 * ((m - 1) * b)) ≤ 18 * 100842 * ((m - 1) * w) := by
      have := Nat.mul_le_mul_left (18 * 50421) hmb_mw; linarith
    rw [hA, hB] at h3
    linarith
  have hLHS_bound : 9 * ((m - 1) * (w + 1 + b) + 2 * B_hi) ≤
      21 * ((m - 1) * w) + 9 * (m - 1) := by
    have hA : 9 * ((m - 1) * (w + 1 + b)) = 9 * ((m - 1) * w) + 9 * (m - 1) + 3 * (3 * ((m - 1) * b)) := by ring
    linarith
  have h0_mw : 0 ≤ (m - 1) * w := Nat.zero_le _
  have hfinal : 3000000 * (9 * ((m - 1) * (w + 1 + b) + 2 * B_hi)) ≤
      3000000 * (9 * (18 * (m - 1) * (w + 1 - Ustar))) := by
    have hstep1 : 3000000 * (9 * ((m - 1) * (w + 1 + b) + 2 * B_hi)) ≤
        63000000 * ((m - 1) * w) + 27000000 * (m - 1) := by linarith
    have hstep2 : 9 * (18 * 393264 * ((m - 1) * w) + 18 * 1747053 * (m - 1)) ≤
        3000000 * (9 * (18 * (m - 1) * (w + 1 - Ustar))) := by linarith
    linarith
  have hfin' := Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_left hfinal (by omega)) (by omega)
  omega

set_option maxHeartbeats 1200000 in
/-- `18 ≤ D ≤ 35` core for `(D / 2) * (D / 2 - 1)` (independent of `M, W2, X, UK2`). -/
private lemma fitBdry_yD_zero_D18_35_core {D w b Bonus B_hi Ustar : ℕ}
    (hD18 : 18 ≤ D) (hD35 : D ≤ 35) (h3b : 3 * b < D) (hDb_par : (D - b) % 2 = 0)
    (hD2w : D ≤ 2 * w) (hBonus1 : 1 ≤ Bonus)
    (hBhi : 2 * B_hi ≤ (b + 1) * b)
    (hUstar : 1000000 * Ustar ≤ 417649 * (2 * w + 1) + 50421 * b) :
    (D / 2 - 1) * (w + 1 + b) + 2 * B_hi ≤
      (D / 2) * (D / 2 - 1) * (w + 1 - Ustar) + (D / 2 + 1) * Bonus + D / 2 := by
  have hcU : 164702 * w + 582351 ≤ 1000000 * (w + 1 - Ustar) + 50421 * b := by omega
  set dU := w + 1 - Ustar
  change 164702 * w + 582351 ≤ 1000000 * dU + 50421 * b at hcU
  change (D / 2 - 1) * (w + 1 + b) + 2 * B_hi ≤ (D / 2) * (D / 2 - 1) * dU + (D / 2 + 1) * Bonus + D / 2
  clear_value dU
  clear hUstar
  have hb_hi : b ≤ 11 := by omega
  interval_cases D <;> interval_cases b <;>
    (try { exfalso; clear hcU; omega }) <;>
    (norm_num at hBhi ⊢; linarith)

set_option maxHeartbeats 800000 in
private lemma fitBdry_yD_zero_M_8_13
    {D M w b s X W2 nK2 B2 dD Ustar UK2 capK2 Bonus B_hi : ℕ}
    (hD8 : 8 ≤ D) (hD13 : D ≤ 13) (_hw3 : 3 ≤ w) (h3b : 3 * b < D) (hDb_par : (D - b) % 2 = 0)
    (hD2w : D ≤ 2 * w) (_hs1 : 1 ≤ s) (hs_le : s ≤ w)
    (hM_lo : D / 2 + 1 ≤ M) (hM_hi : M ≤ D - 2)
    (hDnK2 : D * nK2 ≤ 2 * W2) (hB2 : B2 ≤ ((D - 1) / 3) * nK2) (hnB : nK2 + B2 ≤ W2)
    (hBonus : 1 + nK2 ≤ Bonus)
    (hUstar : 1000000 * Ustar ≤ 417649 * (2 * w + 1) + 50421 * b)
    (hUK2 : 1000000 * UK2 ≤ 417649 * (2 * W2 + nK2) + 50421 * B2)
    (_hcapK2_le : capK2 ≤ W2)
    (hcapK2_D : (D + 1) * capK2 ≤ 2 * W2 + nK2 + B2)
    (hdom_fail : s ≤ Ustar + UK2 + X)
    (_hdD_le : dD ≤ W2 + X)
    (hdD_cap : s ≤ Ustar ∨ W2 + X ≤ dD + (X - min X (s - 1 - Ustar)) + capK2)
    (hBhi : 2 * B_hi ≤ (b + 1) * b) :
    (2 * (D / 2 - 1) * (w + 1 - s) +
        min (2 * (M - D / 2) * (w + 1 - s)) ((M - D / 2) * (w + 1 - s) + B_hi) ≤
        (D - 1) * (w + 1 - s) + dD + Bonus) ∨
      ((D / 2 - 1) * (2 * W2 + nK2 + B2 + w + 1 + (w + 1 - s) + X + b) +
        2 * (M - D / 2 + 1) * (W2 + X) +
        2 * ((M - D / 2) * (w + 1 - s) + B_hi) ≤
        (D / 2 + 1) * (M * (W2 + X) + (D - 1) * (w + 1 - s) + Bonus) + 2 * dD + D / 2) := by
  by_contra hnot; push Not at hnot
  rcases hnot with ⟨hnot_u, hnot_b⟩
  set c := w + 1 - s
  have hc1 : 1 ≤ c := by omega
  set U_hi := min (2 * (M - D / 2) * c) ((M - D / 2) * c + B_hi)
  have hmin1 : U_hi ≤ 2 * (M - D / 2) * c := Nat.min_le_left ..
  have hmin2 : U_hi ≤ (M - D / 2) * c + B_hi := Nat.min_le_right ..
  change (D - 1) * c + dD + Bonus < 2 * (D / 2 - 1) * c + U_hi at hnot_u
  clear_value U_hi
  have hc_def : c + s = w + 1 := by omega
  clear_value c
  have hb_hi : b ≤ 4 := by omega
  rcases hdD_cap with hs_le_U | hcap
  · interval_cases D <;> interval_cases b <;>
      (try { exfalso; clear hUstar hUK2 hnot_u hnot_b; omega }) <;>
      interval_cases M <;>
      (norm_num at hB2 hcapK2_D hBhi hmin1 hmin2 hnot_u hnot_b; linarith)
  · by_cases hX_ge : s - 1 - Ustar ≤ X
    · have hminX : min X (s - 1 - Ustar) = s - 1 - Ustar := Nat.min_eq_right hX_ge
      rw [hminX] at hcap
      have hcap' : W2 + s ≤ dD + Ustar + 1 + capK2 := by clear hUstar hUK2 hnot_u hnot_b; omega
      clear hcap hminX hX_ge
      interval_cases D <;> interval_cases b <;>
        (try { exfalso; clear hUstar hUK2 hnot_u hnot_b; omega }) <;>
        interval_cases M <;>
        (norm_num at hB2 hcapK2_D hBhi hmin1 hmin2 hnot_u hnot_b; linarith)
    · have hminX : min X (s - 1 - Ustar) = X := Nat.min_eq_left (by clear hUstar hUK2 hnot_u hnot_b; omega)
      rw [hminX] at hcap
      have hcap' : W2 + X ≤ dD + capK2 := by clear hUstar hUK2 hnot_u hnot_b; omega
      have hX_lt : X + Ustar + 2 ≤ s := by clear hUstar hUK2 hnot_u hnot_b; omega
      clear hcap hminX hX_ge
      interval_cases D <;> interval_cases b <;>
        (try { exfalso; clear hUstar hUK2 hnot_u hnot_b; omega }) <;>
        interval_cases M <;>
        (norm_num at hB2 hcapK2_D hBhi hmin1 hmin2 hnot_u hnot_b; linarith)

set_option maxHeartbeats 1600000 in
private lemma fitBdry_yD_zero_M_14_17
    {D M w b s X W2 nK2 B2 dD Ustar UK2 capK2 Bonus B_hi : ℕ}
    (hD14 : 14 ≤ D) (hD17 : D ≤ 17) (_hw3 : 3 ≤ w) (h3b : 3 * b < D) (hDb_par : (D - b) % 2 = 0)
    (hD2w : D ≤ 2 * w) (_hs1 : 1 ≤ s) (hs_le : s ≤ w)
    (hM_lo : D / 2 + 1 ≤ M) (hM_hi : M ≤ D - 2)
    (hDnK2 : D * nK2 ≤ 2 * W2) (hB2 : B2 ≤ ((D - 1) / 3) * nK2) (hnB : nK2 + B2 ≤ W2)
    (hBonus : 1 + nK2 ≤ Bonus)
    (hUstar : 1000000 * Ustar ≤ 417649 * (2 * w + 1) + 50421 * b)
    (hUK2 : 1000000 * UK2 ≤ 417649 * (2 * W2 + nK2) + 50421 * B2)
    (_hcapK2_le : capK2 ≤ W2)
    (hcapK2_D : (D + 1) * capK2 ≤ 2 * W2 + nK2 + B2)
    (hdom_fail : s ≤ Ustar + UK2 + X)
    (_hdD_le : dD ≤ W2 + X)
    (hdD_cap : s ≤ Ustar ∨ W2 + X ≤ dD + (X - min X (s - 1 - Ustar)) + capK2)
    (hBhi : 2 * B_hi ≤ (b + 1) * b) :
    (2 * (D / 2 - 1) * (w + 1 - s) +
        min (2 * (M - D / 2) * (w + 1 - s)) ((M - D / 2) * (w + 1 - s) + B_hi) ≤
        (D - 1) * (w + 1 - s) + dD + Bonus) ∨
      ((D / 2 - 1) * (2 * W2 + nK2 + B2 + w + 1 + (w + 1 - s) + X + b) +
        2 * (M - D / 2 + 1) * (W2 + X) +
        2 * ((M - D / 2) * (w + 1 - s) + B_hi) ≤
        (D / 2 + 1) * (M * (W2 + X) + (D - 1) * (w + 1 - s) + Bonus) + 2 * dD + D / 2) := by
  by_contra hnot; push Not at hnot
  rcases hnot with ⟨hnot_u, hnot_b⟩
  set c := w + 1 - s
  have hc1 : 1 ≤ c := by omega
  set U_hi := min (2 * (M - D / 2) * c) ((M - D / 2) * c + B_hi)
  have hmin1 : U_hi ≤ 2 * (M - D / 2) * c := Nat.min_le_left ..
  have hmin2 : U_hi ≤ (M - D / 2) * c + B_hi := Nat.min_le_right ..
  change (D - 1) * c + dD + Bonus < 2 * (D / 2 - 1) * c + U_hi at hnot_u
  clear_value U_hi
  have hc_def : c + s = w + 1 := by omega
  clear_value c
  have hb_hi : b ≤ 5 := by omega
  rcases hdD_cap with hs_le_U | hcap
  · interval_cases D <;> interval_cases b <;>
      (try { exfalso; clear hUstar hUK2 hnot_u hnot_b; omega }) <;>
      interval_cases M <;>
      (norm_num at hB2 hcapK2_D hBhi hmin1 hmin2 hnot_u hnot_b; linarith)
  · by_cases hX_ge : s - 1 - Ustar ≤ X
    · have hminX : min X (s - 1 - Ustar) = s - 1 - Ustar := Nat.min_eq_right hX_ge
      rw [hminX] at hcap
      have hcap' : W2 + s ≤ dD + Ustar + 1 + capK2 := by clear hUstar hUK2 hnot_u hnot_b; omega
      clear hcap hminX hX_ge
      interval_cases D <;> interval_cases b <;>
        (try { exfalso; clear hUstar hUK2 hnot_u hnot_b; omega }) <;>
        interval_cases M <;>
        (norm_num at hB2 hcapK2_D hBhi hmin1 hmin2 hnot_u hnot_b; linarith)
    · have hminX : min X (s - 1 - Ustar) = X := Nat.min_eq_left (by clear hUstar hUK2 hnot_u hnot_b; omega)
      rw [hminX] at hcap
      have hcap' : W2 + X ≤ dD + capK2 := by clear hUstar hUK2 hnot_u hnot_b; omega
      have hX_lt : X + Ustar + 2 ≤ s := by clear hUstar hUK2 hnot_u hnot_b; omega
      clear hcap hminX hX_ge
      interval_cases D <;> interval_cases b <;>
        (try { exfalso; clear hUstar hUK2 hnot_u hnot_b; omega }) <;>
        interval_cases M <;>
        (norm_num at hB2 hcapK2_D hBhi hmin1 hmin2 hnot_u hnot_b; linarith)

/-- For any `D ≥ 5` and `D / 2 + 1 ≤ M ≤ D - 2`, either the `U`-bound + maxcut budget holds
(`ok_u`) or the truncated `b`-packing budget holds (`ok_b`). -/
theorem fitBdry_k0_bothFit_yD_zero_M_or_U_arith
    {D M w b s X W2 nK2 B2 dD Ustar UK2 capK2 Bonus B_hi : ℕ}
    (hD5 : 5 ≤ D) (hw3 : 3 ≤ w) (h3b : 3 * b < D) (hDb_par : (D - b) % 2 = 0)
    (hD2w : D ≤ 2 * w) (_hs1 : 1 ≤ s) (hs_le : s ≤ w)
    (hM_lo : D / 2 + 1 ≤ M) (hM_hi : M ≤ D - 2)
    (hDnK2 : D * nK2 ≤ 2 * W2) (hB2 : B2 ≤ ((D - 1) / 3) * nK2) (_hB2_6 : D = 6 → B2 = 0) (_hnB : nK2 + B2 ≤ W2)
    (hBonus : 1 + nK2 ≤ Bonus)
    (hUstar : 1000000 * Ustar ≤ 417649 * (2 * w + 1) + 50421 * b)
    (hUK2 : 1000000 * UK2 ≤ 417649 * (2 * W2 + nK2) + 50421 * B2)
    (hcapK2_le : capK2 ≤ W2)
    (hcapK2_D : (D + 1) * capK2 ≤ 2 * W2 + nK2 + B2)
    (hdom_fail : s ≤ Ustar + UK2 + X)
    (hdD_le : dD ≤ W2 + X)
    (hdD_cap : s ≤ Ustar ∨ W2 + X ≤ dD + (X - min X (s - 1 - Ustar)) + capK2)
    (hBhi : 2 * B_hi ≤ (b + 1) * b) :
    (2 * (D / 2 - 1) * (w + 1 - s) +
        min (2 * (M - D / 2) * (w + 1 - s)) ((M - D / 2) * (w + 1 - s) + B_hi) ≤
        (D - 1) * (w + 1 - s) + dD + Bonus) ∨
      ((D / 2 - 1) * (2 * W2 + nK2 + B2 + w + 1 + (w + 1 - s) + X + b) +
        2 * (M - D / 2 + 1) * (W2 + X) +
        2 * ((M - D / 2) * (w + 1 - s) + B_hi) ≤
        (D / 2 + 1) * (M * (W2 + X) + (D - 1) * (w + 1 - s) + Bonus) + 2 * dD + D / 2) := by
  by_cases hD7 : D ≤ 7
  · left
    set c := w + 1 - s
    have hmin : min (2 * (M - D / 2) * c) ((M - D / 2) * c + B_hi) ≤ (M - D / 2) * c + B_hi :=
      Nat.min_le_right ..
    clear hUstar hUK2
    have hb_hi : b ≤ 2 := by omega
    interval_cases D <;> interval_cases M <;> interval_cases b <;> omega
  · by_cases hD13 : D ≤ 13
    · exact fitBdry_yD_zero_M_8_13 (Nat.gt_of_not_le hD7) hD13 hw3 h3b hDb_par hD2w _hs1 hs_le
        hM_lo hM_hi hDnK2 hB2 _hnB hBonus hUstar hUK2 hcapK2_le hcapK2_D hdom_fail hdD_le hdD_cap hBhi
    · by_cases hD17 : D ≤ 17
      · exact fitBdry_yD_zero_M_14_17 (Nat.gt_of_not_le hD13) hD17 hw3 h3b hDb_par hD2w _hs1 hs_le
          hM_lo hM_hi hDnK2 hB2 _hnB hBonus hUstar hUK2 hcapK2_le hcapK2_D hdom_fail hdD_le hdD_cap hBhi
      · right
        set c := w + 1 - s
        set m := D / 2
        set k := min m 18
        have hD18 : 18 ≤ D := Nat.gt_of_not_le hD17
        have hm9 : 9 ≤ m := by dsimp only [m]; clear hUstar hUK2; omega
        have hk9 : 9 ≤ k := by dsimp only [k]; clear hUstar hUK2; omega
        have hk_le_m : k ≤ m := Nat.min_le_left ..
        have hk_p1_M : k + 1 ≤ M := by clear hUstar hUK2; omega
        have h3B2 : 3 * B2 ≤ 2 * W2 := by
          have h1 : 3 * B2 ≤ D * nK2 :=
            calc 3 * B2 ≤ 3 * (((D - 1) / 3) * nK2) := Nat.mul_le_mul_left 3 hB2
              _ = (3 * ((D - 1) / 3)) * nK2 := by ring
              _ ≤ D * nK2 := Nat.mul_le_mul_right nK2 (by clear hUstar hUK2; omega)
          clear hUstar hUK2; omega
        have hknK2 : k * nK2 ≤ W2 := by
          have : 2 * k ≤ D := by dsimp only [k, m]; clear hUstar hUK2; omega
          have hle := le_trans (Nat.mul_le_mul_right nK2 this) hDnK2
          have : 2 * (k * nK2) = (2 * k) * nK2 := by ring
          clear hUstar hUK2; omega
        have hW2_k : nK2 + B2 + k * UK2 ≤ (k + 1) * W2 := by
          have hmul := Nat.mul_le_mul_left k hUK2
          have hA : k * (1000000 * UK2) = 1000000 * (k * UK2) := by ring
          have hB : k * (417649 * (2 * W2 + nK2) + 50421 * B2) =
              835298 * (k * W2) + 417649 * (k * nK2) + 50421 * B2 * k := by ring
          have h3kB2 : 3 * (B2 * k) ≤ 2 * (k * W2) := by
            calc 3 * (B2 * k) = k * (3 * B2) := by ring
              _ ≤ k * (2 * W2) := Nat.mul_le_mul_left k h3B2
              _ = 2 * (k * W2) := by ring
          have h9W : 9 * W2 ≤ k * W2 := Nat.mul_le_mul_right W2 hk9
          have hk1W : (k + 1) * W2 = k * W2 + W2 := by ring
          have hnK_W : 9 * nK2 ≤ W2 := le_trans (Nat.mul_le_mul_right nK2 hk9) hknK2
          rw [hA, hB] at hmul
          linarith
        have hW2_M : (m - 1) * (nK2 + B2 + k * UK2) ≤ (m - 1) * M * W2 := by
          calc (m - 1) * (nK2 + B2 + k * UK2)
              ≤ (m - 1) * ((k + 1) * W2) := Nat.mul_le_mul_left _ hW2_k
            _ ≤ (m - 1) * (M * W2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right W2 hk_p1_M)
            _ = (m - 1) * M * W2 := by ring
        have hW2_coeff : 2 * (m - 1) + 2 * (M - m + 1) + (m - 1) * M = (m + 1) * M := by
          zify [show 1 ≤ m by clear hUstar hUK2; omega, show m ≤ M by clear hUstar hUK2; omega]; ring
        have hX_coeff : (m - 1) + 2 * (M - m + 1) + k * (m - 1) ≤ (m + 1) * M := by
          have h1 : (m - 1) + 2 * (M - m + 1) + k * (m - 1) ≤ (m - 1) + 2 * (M - m + 1) + m * (m - 1) :=
            Nat.add_le_add_left (Nat.mul_le_mul_right (m - 1) hk_le_m) _
          have h2 : (m - 1) + 2 * (M - m + 1) + m * (m - 1) ≤ (m + 1) * M := by
            have : (m - 1) * (m + 1) ≤ (m - 1) * M :=
              Nat.mul_le_mul_left (m - 1) (by clear hUstar hUK2; omega)
            have h3 : (m - 1) * M + 2 * M = (m + 1) * M := by
              zify [show 1 ≤ m by clear hUstar hUK2; omega]; ring
            have h4 : (m - 1) * (m + 1) = m * (m - 1) + (m - 1) := by ring
            clear hUstar hUK2; omega
          exact le_trans h1 h2
        have hc_coeff : (m - 1) + 2 * (M - m) + k * (m - 1) ≤ (m + 1) * (D - 1) := by
          have h1 : (k + 1) * (m - 1) ≤ (m + 1) * (m - 1) :=
            Nat.mul_le_mul_right (m - 1) (by clear hUstar hUK2; omega)
          have h2 : (m + 1) * (m - 1) + 2 * (M - m) ≤ (m + 1) * (D - 1) := by
            have hle : m - 1 + (M - m) ≤ D - 1 := by clear hUstar hUK2; omega
            have h3 : (m + 1) * (m - 1) + (m + 1) * (M - m) ≤ (m + 1) * (D - 1) := by
              rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ hle
            have h4 : 2 * (M - m) ≤ (m + 1) * (M - m) :=
              Nat.mul_le_mul_right _ (by clear hUstar hUK2; omega)
            clear hUstar hUK2; omega
          have h3 : (m - 1) + 2 * (M - m) + k * (m - 1) = (k + 1) * (m - 1) + 2 * (M - m) := by ring
          clear hUstar hUK2; omega
        have hdomk : k * (m - 1) * (w + 1 - Ustar) ≤
            k * (m - 1) * c + k * (m - 1) * UK2 + k * (m - 1) * X := by
          have hmul := Nat.mul_le_mul_left (k * (m - 1)) hdom_fail
          have hcs : k * (m - 1) * (w + 1) = k * (m - 1) * c + k * (m - 1) * s := by
            rw [← Nat.mul_add]; congr 1; clear hUstar hUK2; omega
          by_cases hUw : Ustar ≤ w + 1
          · have : k * (m - 1) * (w + 1 - Ustar) + k * (m - 1) * Ustar = k * (m - 1) * (w + 1) := by
              rw [← Nat.mul_add, Nat.sub_add_cancel hUw]
            linarith
          · have : w + 1 - Ustar = 0 := by clear hUstar hUK2; omega
            rw [this, mul_zero]; exact Nat.zero_le _
        have hBonus1 : 1 ≤ Bonus := by clear hUstar hUK2; omega
        have hcore : (m - 1) * (w + 1 + b) + 2 * B_hi ≤
            k * (m - 1) * (w + 1 - Ustar) + (m + 1) * Bonus + m := by
          by_cases hD35 : D ≤ 35
          · have hk_eq : k = m := Nat.min_eq_left (by dsimp only [m]; clear hUstar hUK2; omega)
            rw [hk_eq]
            exact fitBdry_yD_zero_D18_35_core hD18 hD35 h3b hDb_par hD2w hBonus1 hBhi hUstar
          · have hD36 : 36 ≤ D := Nat.gt_of_not_le hD35
            have hk_eq : k = 18 := Nat.min_eq_right (by dsimp only [m]; clear hUstar hUK2; omega)
            rw [hk_eq]
            exact fitBdry_yD_zero_D34_core18 (by clear hUstar hUK2; omega) h3b hD2w hBonus1 hBhi hUstar
        have hW2_mul := congrArg (· * W2) hW2_coeff
        have hX_mul := Nat.mul_le_mul_right X hX_coeff
        have hc_mul := Nat.mul_le_mul_right c hc_coeff
        have h0_MW2 : 0 ≤ (m - 1) * M * W2 := Nat.zero_le _
        have hkUK : (m - 1) * (nK2 + B2 + k * UK2) = (m - 1) * nK2 + (m - 1) * B2 + k * (m - 1) * UK2 := by ring
        rw [hkUK] at hW2_M
        linarith

end Erdos561
