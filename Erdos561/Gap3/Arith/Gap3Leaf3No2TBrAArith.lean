module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace Erdos561

/-- Closes `M = D - h_min = 1` (including ALL `D = 4`):
`W_{h_min} + W_D + W ≤ 2 * Δ + ec`. -/
lemma br2A_M1_close {D W ec Δ w_star r Whmin WD : ℕ}
    (hD : 4 ≤ D) (hec : D * W ≤ 2 * ec)
    (hWhmin : Whmin + r + 1 ≤ Δ + w_star)
    (hWD : WD + w_star + 1 ≤ Δ + W) :
    Whmin + WD + W ≤ 2 * Δ + ec := by
  have h4W : 4 * W ≤ 2 * ec := le_trans (Nat.mul_le_mul_right W hD) hec
  omega

/-- Pure `ℕ`/`ℤ` contradiction for `m_P = 1` (`b = 0, j_P = 1`) via `ok1`. -/
private lemma br2A_contra_m1 {D h_min W ec w_star δ A_pos S Ks_sum : ℕ}
    (hD : 5 ≤ D) (hmin3 : 3 ≤ h_min) (hW1 : 1 ≤ W) (hec : D * W ≤ 2 * ec)
    (hA_lb : w_star + ec + S + 2 ≤ A_pos + 2 * W)
    (hKs_lb : A_pos + (δ + 1) ≤ Ks_sum + S)
    (hKs_ub : (1 + h_min) * Ks_sum ≤ 2 * w_star + D - 1) :
    False := by
  have h4Ks : 4 * Ks_sum ≤ 2 * w_star + D - 1 :=
    le_trans (Nat.mul_le_mul_right _ (by omega)) hKs_ub
  have h1 : 4 * (w_star + ec + 3) ≤ 4 * Ks_sum + 8 * W := by omega
  have h3 : (2 * D - 8) * 1 ≤ (2 * D - 8) * W := Nat.mul_le_mul_left _ hW1
  have h4 : 2 * (D * W) = (2 * D - 8) * W + 8 * W := by
    rw [← Nat.mul_assoc, ← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  omega

/-- Pure `ℕ`/`ℤ` contradiction for `m_P = 2, b = 0` (`j_P = 2`) via `ok1`. -/
private lemma br2A_contra_m2_b0 {D h_min W ec w_star δ A_pos S Ks_sum : ℕ}
    (hD : 5 ≤ D) (hmin3 : 3 ≤ h_min) (hW1 : 1 ≤ W) (hec : D * W ≤ 2 * ec)
    (hA_lb : w_star + ec + S + 2 ≤ A_pos + 2 * W)
    (hKs_lb : A_pos + 2 * (δ + 1) ≤ Ks_sum + S)
    (hKs_ub : (2 + h_min) * Ks_sum ≤ 2 * (2 * w_star + D - 1)) :
    False := by
  have h5Ks : 5 * Ks_sum ≤ 2 * (2 * w_star + D - 1) :=
    le_trans (Nat.mul_le_mul_right _ (by omega)) hKs_ub
  have h1 : 10 * (w_star + ec + 4) ≤ 10 * Ks_sum + 20 * W := by omega
  have h3 : (5 * D - 20) * 1 ≤ (5 * D - 20) * W := Nat.mul_le_mul_left _ hW1
  have h4 : 5 * (D * W) = (5 * D - 20) * W + 20 * W := by
    rw [← Nat.mul_assoc, ← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  omega

/-- Pure `ℕ`/`ℤ` contradiction for `m_P = 2, b = 1` (`j_P = 1`) via `ok1`. -/
private lemma br2A_contra_m2_b1 {D h_min W ec W2 r w_star δ A_pos S Ks_sum : ℕ}
    (hD : 5 ≤ D) (hmin3 : 3 ≤ h_min) (hec : D * W ≤ 2 * ec)
    (hw_lb : W + r + 1 ≤ w_star)
    (hb_W : W2 + r + 2 ≤ W)
    (hA_lb : w_star + ec + S + 2 ≤ A_pos + 2 * W)
    (hKs_lb : A_pos + (δ + 1) + (W2 + r + 1) ≤ Ks_sum + S + W)
    (hKs_ub : (1 + h_min) * Ks_sum ≤ 2 * w_star + D - 1) :
    False := by
  have h4Ks : 4 * Ks_sum ≤ 2 * w_star + D - 1 :=
    le_trans (Nat.mul_le_mul_right _ (by omega)) hKs_ub
  have hW2 : 2 ≤ W := by omega
  have h3 : (2 * D - 10) * 2 ≤ (2 * D - 10) * W := Nat.mul_le_mul_left _ hW2
  have h4 : 2 * (D * W) = (2 * D - 10) * W + 10 * W := by
    rw [← Nat.mul_assoc, ← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  omega

/-- Pure `ℕ`/`ℤ` contradiction for `m_P ≥ 3, b = 0` via `ok3` + `H_t * m_P - H_0`. -/
private lemma br2A_contra_m3_b0 {D h_min m_P W ec W1 r w_star δ A_pos S Kr_sum : ℕ}
    (hmin3 : 3 ≤ h_min) (hm3 : 3 ≤ m_P) (hmp_le : m_P + h_min ≤ D)
    (hW1 : 1 ≤ W) (hec : D * W ≤ 2 * ec)
    (hw_lb : W + r + 1 ≤ w_star)
    (ht_ub : w_star + 1 ≤ δ + W1 + r + W)
    (hA_lb : w_star + ec + S + 2 ≤ A_pos + 2 * W)
    (hA_ub : A_pos + m_P * (r + δ + 1) ≤ m_P * w_star)
    (hKr_lb : A_pos + m_P * (W1 + δ + 1) ≤ Kr_sum + S)
    (hKr_ub : (m_P + h_min) * Kr_sum ≤ m_P * (2 * w_star + 4 * W1 + D - 1)) :
    False := by
  have hsub1 : 1 ≤ 2 * w_star + 4 * W1 + D := by omega
  zify [hsub1] at hmin3 hm3 hmp_le hW1 hec hw_lb ht_ub hA_lb hA_ub hKr_lb hKr_ub
  set m : ℤ := (m_P : ℤ)
  set h : ℤ := (h_min : ℤ)
  set Dz : ℤ := (D : ℤ)
  set Wz : ℤ := (W : ℤ)
  set ecz : ℤ := (ec : ℤ)
  set W1z : ℤ := (W1 : ℤ)
  set rz : ℤ := (r : ℤ)
  set wz : ℤ := (w_star : ℤ)
  set δz : ℤ := (δ : ℤ)
  set Az : ℤ := (A_pos : ℤ)
  set Sz : ℤ := (S : ℤ)
  set Krz : ℤ := (Kr_sum : ℤ)
  have h1 : m * (wz + 1) ≤ m * (δz + W1z + rz + Wz) :=
    mul_le_mul_of_nonneg_left ht_ub (by linarith)
  have hS_nn : (0 : ℤ) ≤ Sz := Nat.cast_nonneg S
  have hδ_nn : (0 : ℤ) ≤ δz := Nat.cast_nonneg δ
  have hr_nn : (0 : ℤ) ≤ rz := Nat.cast_nonneg r
  have hW1_lb : wz + ecz + 2 - (m + 2) * Wz + 2 * m ≤ m * W1z := by linarith
  have hKr_s : wz + ecz + 2 - 2 * Wz + m * (W1z + 1) ≤ Krz := by nlinarith
  have hmul_Kr : (m + h) * (wz + ecz + 2 - 2 * Wz + m * (W1z + 1)) ≤
      m * (2 * wz + 4 * W1z + Dz - 1) :=
    le_trans (mul_le_mul_of_nonneg_left hKr_s (by linarith)) hKr_ub
  have hmul_W1 : (m + h - 4) * (wz + ecz + 2 - (m + 2) * Wz + 2 * m) ≤ (m + h - 4) * (m * W1z) :=
    mul_le_mul_of_nonneg_left hW1_lb (by linarith)
  have h2ec : (2 * m + 2 * h - 4) * (Dz * Wz) ≤ (2 * m + 2 * h - 4) * (2 * ecz) :=
    mul_le_mul_of_nonneg_left hec (by linarith)
  set a : ℤ := m - 3
  set c : ℤ := h - 3
  set d : ℤ := Dz - m - h
  set e : ℤ := Wz - 1
  set f : ℤ := wz - Wz - 1
  have hd : 0 ≤ d := by linarith
  have hf : 0 ≤ f := by linarith
  have hpos : 0 < 74 + 32 * a + 6 * a * c + 2 * a * c * e + 2 * a * d * e + 2 * a * e + 4 * a^2 +
      34 * c + 2 * c * d + 2 * c * d * e + 10 * c * e + 4 * c * f + 2 * c^2 + 2 * c^2 * e +
      2 * d + 8 * d * e + 8 * e + 4 * f := by positivity
  linarith

private lemma poly_b1_pos {m h Dz Wz wz : ℤ}
    (hm3 : 3 ≤ m) (hh3 : 3 ≤ h) (hD : m + h ≤ Dz) (hW : 2 ≤ Wz) (hw : Wz + 1 ≤ wz) :
    0 < 2 * ((m - 1) * ((m + h) * (wz + 3 - 3 * Wz + (m - 1)) - m * (2 * wz + Dz - 1)) +
      ((m + h) * (m - 1) - 4 * m) * (wz + 3 - (m + 2) * Wz + 2 * (m - 1))) +
      ((m - 1) * (m + h) + ((m + h) * (m - 1) - 4 * m)) * (Dz * Wz) := by
  have ha : 0 ≤ m - 3 := by linarith
  have hc : 0 ≤ h - 3 := by linarith
  have hd : 0 ≤ Dz - m - h := by linarith
  have he : 0 ≤ Wz - 2 := by linarith
  have hf : 0 ≤ wz - Wz - 1 := by linarith
  generalize ha_eq : m - 3 = a at ha
  generalize hc_eq : h - 3 = c at hc
  generalize hd_eq : Dz - m - h = d at hd
  generalize he_eq : Wz - 2 = e at he
  generalize hf_eq : wz - Wz - 1 = f at hf
  have hm_eq : m = a + 3 := by linarith
  have hh_eq : h = c + 3 := by linarith
  have hD_eq : Dz = a + c + d + 6 := by linarith
  have hW_eq : Wz = e + 2 := by linarith
  have hw_eq : wz = e + f + 3 := by linarith
  rw [hm_eq, hh_eq, hD_eq, hW_eq, hw_eq]
  have heq : 2 * ((a + 3 - 1) * ((a + 3 + (c + 3)) * (e + f + 3 + 3 - 3 * (e + 2) + (a + 3 - 1)) -
        (a + 3) * (2 * (e + f + 3) + (a + c + d + 6) - 1)) +
      ((a + 3 + (c + 3)) * (a + 3 - 1) - 4 * (a + 3)) *
        (e + f + 3 + 3 - (a + 3 + 2) * (e + 2) + 2 * (a + 3 - 1))) +
      ((a + 3 - 1) * (a + 3 + (c + 3)) + ((a + 3 + (c + 3)) * (a + 3 - 1) - 4 * (a + 3))) *
        ((a + c + d + 6) * (e + 2)) =
      (60 + 102 * a + 54 * a * c + 4 * a * c * d + 2 * a * c * d * e + 12 * a * c * e +
        4 * a * c * f + 4 * a * c^2 + 2 * a * c^2 * e) +
      (14 * a * d + 12 * a * d * e + 4 * a * f + 36 * a^2 + 8 * a^2 * c + 2 * a^2 * c * e +
        2 * a^2 * d + 2 * a^2 * d * e + 4 * a^3) +
      (68 * c + 8 * c * d + 4 * c * d * e + 12 * c * e + 8 * c * f + 8 * c^2 +
        4 * c^2 * e + 12 * d + 12 * d * e) := by ring
  rw [heq]
  have hp1 : 0 < 60 + 102 * a + 54 * a * c + 4 * a * c * d + 2 * a * c * d * e + 12 * a * c * e +
      4 * a * c * f + 4 * a * c^2 + 2 * a * c^2 * e := by positivity
  have hp2 : 0 ≤ 14 * a * d + 12 * a * d * e + 4 * a * f + 36 * a^2 + 8 * a^2 * c + 2 * a^2 * c * e +
      2 * a^2 * d + 2 * a^2 * d * e + 4 * a^3 := by positivity
  have hp3 : 0 ≤ 68 * c + 8 * c * d + 4 * c * d * e + 12 * c * e + 8 * c * f + 8 * c^2 +
      4 * c^2 * e + 12 * d + 12 * d * e := by positivity
  linarith only [hp1, hp2, hp3]

/-- Pure `ℕ`/`ℤ` contradiction for `m_P ≥ 3, b = 1` (`j_P = m_P - 1 ≥ 2`) via `ok3 * j_P` + `K1 * (H_t * j_P - H_0)`. -/
private lemma br2A_contra_m3_b1 {D h_min m_P W ec W1 W2 r w_star δ A_pos S Kr_sum : ℕ}
    (hmin3 : 3 ≤ h_min) (hm3 : 3 ≤ m_P) (hmp_le : m_P + h_min ≤ D)
    (hec : D * W ≤ 2 * ec)
    (hw_lb : W + r + 1 ≤ w_star)
    (ht_ub : w_star + 1 ≤ δ + W1 + r + W)
    (hb_W : W2 + r + 2 ≤ W)
    (hA_lb : w_star + ec + S + 2 ≤ A_pos + 2 * W)
    (hA_ub : A_pos + (m_P - 1) * (r + δ + 1) + (W2 + r + 1) ≤ (m_P - 1) * w_star + W)
    (hKr_lb : A_pos + (m_P - 1) * (W1 + δ + 1) + (W2 + r + 1) ≤ Kr_sum + S + W)
    (hKr_ub : (m_P + h_min) * Kr_sum ≤ m_P * (2 * w_star + 4 * W1 + D - 1)) :
    False := by
  have hsub1 : 1 ≤ 2 * w_star + 4 * W1 + D := by omega
  have hm1 : 1 ≤ m_P := by omega
  zify [hsub1, hm1] at hmin3 hm3 hmp_le hec hw_lb ht_ub hb_W hA_lb hA_ub hKr_lb hKr_ub
  set m : ℤ := (m_P : ℤ)
  set h : ℤ := (h_min : ℤ)
  set j : ℤ := m - 1
  set Dz : ℤ := (D : ℤ)
  set Wz : ℤ := (W : ℤ)
  set ecz : ℤ := (ec : ℤ)
  set W1z : ℤ := (W1 : ℤ)
  set W2z : ℤ := (W2 : ℤ)
  set rz : ℤ := (r : ℤ)
  set wz : ℤ := (w_star : ℤ)
  set δz : ℤ := (δ : ℤ)
  set Az : ℤ := (A_pos : ℤ)
  set Sz : ℤ := (S : ℤ)
  set Krz : ℤ := (Kr_sum : ℤ)
  have hj_pos : (0 : ℤ) ≤ j := by linarith
  have hS_nn : (0 : ℤ) ≤ Sz := Nat.cast_nonneg S
  have hδ_nn : (0 : ℤ) ≤ δz := Nat.cast_nonneg δ
  have hW2_nn : (0 : ℤ) ≤ W2z := Nat.cast_nonneg W2
  have hr_nn : (0 : ℤ) ≤ rz := Nat.cast_nonneg r
  have h1 : j * (wz + 1) ≤ j * (δz + W1z + rz + Wz) := mul_le_mul_of_nonneg_left ht_ub hj_pos
  have hW1_lb : wz + ecz + 3 - (m + 2) * Wz + 2 * j ≤ j * W1z := by linarith
  have hKr_s : wz + ecz + 3 - 3 * Wz + j * (W1z + 1) ≤ Krz := by nlinarith
  have hmul_Kr : (m + h) * (wz + ecz + 3 - 3 * Wz + j * (W1z + 1)) ≤
      m * (2 * wz + 4 * W1z + Dz - 1) :=
    le_trans (mul_le_mul_of_nonneg_left hKr_s (by linarith)) hKr_ub
  set K1 : ℤ := (m + h) * j - 4 * m
  have hK1_nn : 0 ≤ K1 := by
    have heq : K1 = (m - 3)^2 + (m - 3) * (h - 3) + 4 * (m - 3) + 2 * (h - 3) := by
      dsimp only [K1, j]; ring
    rw [heq]; positivity
  have hmul_j : j * ((m + h) * (wz + ecz + 3 - 3 * Wz + j * (W1z + 1))) ≤
      j * (m * (2 * wz + 4 * W1z + Dz - 1)) :=
    mul_le_mul_of_nonneg_left hmul_Kr hj_pos
  have hmul_W1 : K1 * (wz + ecz + 3 - (m + 2) * Wz + 2 * j) ≤ K1 * (j * W1z) :=
    mul_le_mul_of_nonneg_left hW1_lb hK1_nn
  have hcoeff_ec : 0 ≤ j * (m + h) + K1 := by nlinarith
  have h2ec : (j * (m + h) + K1) * (Dz * Wz) ≤ (j * (m + h) + K1) * (2 * ecz) :=
    mul_le_mul_of_nonneg_left hec hcoeff_ec
  have h2comb : 2 * (j * ((m + h) * (wz + 3 - 3 * Wz + j) - m * (2 * wz + Dz - 1)) +
      K1 * (wz + 3 - (m + 2) * Wz + 2 * j)) + (j * (m + h) + K1) * (Dz * Wz) ≤ 0 := by
    linarith
  have hpos : 0 < 2 * (j * ((m + h) * (wz + 3 - 3 * Wz + j) - m * (2 * wz + Dz - 1)) +
      K1 * (wz + 3 - (m + 2) * Wz + 2 * j)) + (j * (m + h) + K1) * (Dz * Wz) :=
    poly_b1_pos hm3 hmin3 hmp_le (by linarith) (by linarith)
  linarith only [h2comb, hpos]

/-- Pure `ℕ`/`ℤ` contradiction for `m_P ≥ 3, b ≥ 2` via `ok3` alone (drops `W1, δ, W2, r`). -/
private lemma br2A_contra_m3_b2 {D h_min m_P b j_P W ec W1 W2 r w_star δ A_pos S Kr_sum : ℕ}
    (hmin3 : 3 ≤ h_min) (hm3 : 3 ≤ m_P) (hmp_le : m_P + h_min ≤ D)
    (hj : j_P + b = m_P) (hj1 : 1 ≤ j_P) (hb2 : 2 ≤ b)
    (hec : D * W ≤ 2 * ec)
    (hw_lb : W + r + 1 ≤ w_star)
    (hb_W : W2 + r + 2 ≤ W)
    (hA_lb : w_star + ec + S + 2 ≤ A_pos + 2 * W)
    (hKr_lb : A_pos + j_P * (W1 + δ + 1) + (b - 1) * (W1 + w_star + W2 + 1) + (W2 + r + 1) ≤
      Kr_sum + S + b * W)
    (hKr_ub : (m_P + h_min) * Kr_sum ≤ m_P * (2 * w_star + 4 * W1 + D - 1)) :
    False := by
  have hsub1 : 1 ≤ 2 * w_star + 4 * W1 + D := by omega
  have hb1 : 1 ≤ b := by omega
  zify [hsub1, hb1] at hmin3 hm3 hmp_le hj hj1 hb2 hec hw_lb hb_W hA_lb hKr_lb hKr_ub
  set m : ℤ := (m_P : ℤ)
  set h : ℤ := (h_min : ℤ)
  set bz : ℤ := (b : ℤ)
  set jz : ℤ := (j_P : ℤ)
  set Dz : ℤ := (D : ℤ)
  set Wz : ℤ := (W : ℤ)
  set ecz : ℤ := (ec : ℤ)
  set W1z : ℤ := (W1 : ℤ)
  set W2z : ℤ := (W2 : ℤ)
  set rz : ℤ := (r : ℤ)
  set wz : ℤ := (w_star : ℤ)
  set δz : ℤ := (δ : ℤ)
  set Az : ℤ := (A_pos : ℤ)
  set Sz : ℤ := (S : ℤ)
  set Krz : ℤ := (Kr_sum : ℤ)
  have hδ_nn : (0 : ℤ) ≤ δz := Nat.cast_nonneg δ
  have hW1_nn : (0 : ℤ) ≤ W1z := Nat.cast_nonneg W1
  have hW2_nn : (0 : ℤ) ≤ W2z := Nat.cast_nonneg W2
  have hr_nn : (0 : ℤ) ≤ rz := Nat.cast_nonneg r
  have hKr_s : (m - 1) * W1z + bz * wz + ecz + 2 + m - (bz + 2) * Wz ≤ Krz := by
    nlinarith
  have hmul_Kr : (m + h) * ((m - 1) * W1z + bz * wz + ecz + 2 + m - (bz + 2) * Wz) ≤
      m * (2 * wz + 4 * W1z + Dz - 1) :=
    le_trans (mul_le_mul_of_nonneg_left hKr_s (by linarith)) hKr_ub
  have hK1_nn : 0 ≤ (m + h) * (m - 1) - 4 * m := by
    have heq : (m + h) * (m - 1) - 4 * m = (m - 3)^2 + (m - 3) * (h - 3) + 4 * (m - 3) + 2 * (h - 3) := by ring
    rw [heq]; positivity
  have hdrop_W1 : (m + h) * (bz * wz + ecz + 2 + m - (bz + 2) * Wz) ≤ m * (2 * wz + Dz - 1) := by
    have hW1_term : 0 ≤ ((m + h) * (m - 1) - 4 * m) * W1z := mul_nonneg hK1_nn hW1_nn
    linarith
  have h2ec : (m + h) * (Dz * Wz) ≤ (m + h) * (2 * ecz) :=
    mul_le_mul_of_nonneg_left hec (by linarith)
  have h2comb : 2 * ((m + h) * (bz * wz + 2 + m - (bz + 2) * Wz) - m * (2 * wz + Dz - 1)) +
      (m + h) * (Dz * Wz) ≤ 0 := by linarith
  set u : ℤ := jz - 1
  set v : ℤ := bz - 2
  set c : ℤ := h - 3
  set d : ℤ := Dz - m - h
  set e : ℤ := Wz - 2
  set f : ℤ := wz - Wz - 1
  have hd : 0 ≤ d := by linarith
  have he : 0 ≤ e := by linarith
  have hf : 0 ≤ f := by linarith
  have hpoly : 2 * ((m + h) * (bz * wz + 2 + m - (bz + 2) * Wz) - m * (2 * wz + Dz - 1)) +
      (m + h) * (Dz * Wz) =
      42 + 24 * c + 2 * c * d + c * d * e + 8 * c * e + 2 * c * e * u + 2 * c * e * v +
      4 * c * f + 2 * c * f * v + 4 * c * u + 6 * c * v + 2 * c^2 + c^2 * e +
      6 * d + 6 * d * e + d * e * u + d * e * v + 4 * e * u + 2 * e * u * v + e * u^2 +
      4 * e * v + e * v^2 + 12 * f + 2 * f * u * v + 12 * f * v + 2 * f * v^2 +
      14 * u + 6 * u * v + 2 * u^2 + 26 * v + 4 * v^2 := by
    have hb_eq : bz = v + 2 := by linarith
    have hm_eq : m = u + v + 3 := by linarith
    have hh_eq : h = c + 3 := by linarith
    have hD_eq : Dz = u + v + c + d + 6 := by linarith
    have hW_eq : Wz = e + 2 := by linarith
    have hw_eq : wz = e + f + 3 := by linarith
    rw [hm_eq, hh_eq, hb_eq, hD_eq, hW_eq, hw_eq]; ring
  have hpos : 0 < 42 + 24 * c + 2 * c * d + c * d * e + 8 * c * e + 2 * c * e * u + 2 * c * e * v +
      4 * c * f + 2 * c * f * v + 4 * c * u + 6 * c * v + 2 * c^2 + c^2 * e +
      6 * d + 6 * d * e + d * e * u + d * e * v + 4 * e * u + 2 * e * u * v + e * u^2 +
      4 * e * v + e * v^2 + 12 * f + 2 * f * u * v + 12 * f * v + 2 * f * v^2 +
      14 * u + 6 * u * v + 2 * u^2 + 26 * v + 4 * v^2 := by positivity
  linarith only [h2comb, hpoly, hpos]

/-- **Branch 2A, Step 4**:
closes ALL `D ≥ 5, 3 ≤ h_min, 1 ≤ m_P ≤ D - h_min, 0 ≤ b < m_P` unconditionally! -/
theorem br2A_step4_contra {D h_min m_P b j_P W ec W1 W2 r w_star δ A_pos S Ks_sum Kr_sum : ℕ}
    (hD : 5 ≤ D) (hmin3 : 3 ≤ h_min) (hmp1 : 1 ≤ m_P) (hmp_le : m_P + h_min ≤ D)
    (hj : j_P + b = m_P) (hj1 : 1 ≤ j_P)
    (hW1 : 1 ≤ W) (hec : D * W ≤ 2 * ec)
    (hw_lb : W + r + 1 ≤ w_star)
    (ht_ub : w_star + 1 ≤ δ + W1 + r + W)
    (hb_W : 1 ≤ b → W2 + r + 2 ≤ W)
    (hA_lb : w_star + ec + S + 2 ≤ A_pos + 2 * W)
    (hA_ub : A_pos + j_P * (r + δ + 1) + b * (W2 + r + 1) ≤ j_P * w_star + b * W)
    (hKs_lb : A_pos + j_P * (δ + 1) + b * (W2 + r + 1) ≤ Ks_sum + S + b * W)
    (hKs_ub : (j_P + h_min) * Ks_sum ≤ j_P * (2 * w_star + D - 1))
    (hKr_lb_b0 : b = 0 → A_pos + m_P * (W1 + δ + 1) ≤ Kr_sum + S)
    (hKr_lb_b1 : 1 ≤ b →
      A_pos + j_P * (W1 + δ + 1) + (b - 1) * (W1 + w_star + W2 + 1) + (W2 + r + 1) ≤
        Kr_sum + S + b * W)
    (hKr_ub : (m_P + h_min) * Kr_sum ≤ m_P * (2 * w_star + 4 * W1 + D - 1)) :
    False := by
  by_cases hm1 : m_P = 1
  · have hb0 : b = 0 := by omega
    have hj1eq : j_P = 1 := by omega
    subst hm1 hb0 hj1eq
    simp only [one_mul, zero_mul, add_zero] at hKs_lb hKs_ub
    exact br2A_contra_m1 hD hmin3 hW1 hec hA_lb hKs_lb hKs_ub
  · by_cases hm2 : m_P = 2
    · by_cases hb0 : b = 0
      · have hj2 : j_P = 2 := by omega
        subst hm2 hb0 hj2
        simp only [zero_mul, add_zero] at hKs_lb hKs_ub
        exact br2A_contra_m2_b0 hD hmin3 hW1 hec hA_lb hKs_lb hKs_ub
      · have hb1 : b = 1 := by omega
        have hj1eq : j_P = 1 := by omega
        subst hm2 hb1 hj1eq
        simp only [one_mul] at hKs_lb hKs_ub
        exact br2A_contra_m2_b1 hD hmin3 hec hw_lb (hb_W le_rfl) hA_lb hKs_lb hKs_ub
    · have hm3 : 3 ≤ m_P := by omega
      by_cases hb0 : b = 0
      · have hjeq : j_P = m_P := by omega
        subst hb0 hjeq
        simp only [zero_mul, add_zero] at hA_ub
        exact br2A_contra_m3_b0 hmin3 hm3 hmp_le hW1 hec hw_lb ht_ub hA_lb hA_ub (hKr_lb_b0 rfl) hKr_ub
      · by_cases hb1 : b = 1
        · have hjeq : j_P = m_P - 1 := by omega
          have hKr1 := hKr_lb_b1 (by omega)
          subst hb1 hjeq
          simp only [one_mul, Nat.sub_self, zero_mul, add_zero] at hA_ub hKr1
          exact br2A_contra_m3_b1 hmin3 hm3 hmp_le hec hw_lb ht_ub (hb_W le_rfl) hA_lb hA_ub hKr1 hKr_ub
        · have hb2 : 2 ≤ b := by omega
          exact br2A_contra_m3_b2 hmin3 hm3 hmp_le hj hj1 hb2 hec hw_lb (hb_W (by omega))
            hA_lb (hKr_lb_b1 (by omega)) hKr_ub

end Erdos561
