module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Erdos561

/-! Numerical bounds for the partition of the layers into three classes.
They apply with either the ordinary edge credit or the minimum-component credit. -/

lemma gap3_highdeg_nonempty_rows {D k m s' t' cb2 Wtop w_star budget eH eHR Sa' : ℕ}
    (hk : 1 ≤ k) (hkm : k + m ≤ D - 1)
    (hnot_full : ¬ (k = 1 ∧ m = D - 2))
    (hs' : s' ≤ w_star) (ht' : t' ≤ w_star) (ht'_pos : 1 ≤ t')
    (hcb2_t' : cb2 ≤ t')
    (hW_cb2 : Wtop + (cb2 - 1) ≤ budget)
    (hSa' : Sa' ≤ 2 * w_star + eHR) (heH : 2 * (t' - 1) + eHR ≤ eH) :
    Sa' + s' + m * (s' - 1) + (D - k - m) * (t' - 1) + k * (cb2 - 1) + Wtop ≤
      D * w_star + budget + eH := by
  have h1 : m * (s' - 1) ≤ m * w_star := Nat.mul_le_mul_left _ (by omega)
  by_cases hd2 : 2 ≤ D - k - m
  · have hd_sp : (D - k - m) * (t' - 1) = 2 * (t' - 1) + (D - k - m - 2) * (t' - 1) := by
      have heq : D - k - m = 2 + (D - k - m - 2) := by omega
      conv_lhs => rw [heq, Nat.add_mul]
    have hk_sp : k * (cb2 - 1) = (cb2 - 1) + (k - 1) * (cb2 - 1) := by
      have heq : k = 1 + (k - 1) := by omega
      conv_lhs => rw [heq, Nat.add_mul, one_mul]
    have h2 : (D - k - m - 2) * (t' - 1) ≤ (D - k - m - 2) * w_star := Nat.mul_le_mul_left _ (by omega)
    have h3 : (k - 1) * (cb2 - 1) ≤ (k - 1) * w_star := Nat.mul_le_mul_left _ (by omega)
    have hwD : 2 * w_star + w_star + m * w_star + (D - k - m - 2) * w_star + (k - 1) * w_star = D * w_star := by
      have heq : 2 + 1 + m + (D - k - m - 2) + (k - 1) = D := by omega
      calc _ = (2 + 1 + m + (D - k - m - 2) + (k - 1)) * w_star := by ring
        _ = D * w_star := by rw [heq]
    linarith only [hd_sp, hk_sp, h1, h2, h3, hwD, hSa', hs', heH, hW_cb2]
  · have hk2 : 2 ≤ k := by omega
    have hd1 : D - k - m = 1 := by omega
    rw [hd1, one_mul]
    have hk_sp : k * (cb2 - 1) = (cb2 - 1) + (cb2 - 1) + (k - 2) * (cb2 - 1) := by
      have heq : k = 1 + 1 + (k - 2) := by omega
      conv_lhs => rw [heq, Nat.add_mul, Nat.add_mul, one_mul]
    have h3 : (k - 2) * (cb2 - 1) ≤ (k - 2) * w_star := Nat.mul_le_mul_left _ (by omega)
    have hwD : 2 * w_star + w_star + m * w_star + (k - 2) * w_star = D * w_star := by
      have heq : 2 + 1 + m + (k - 2) = D := by omega
      calc _ = (2 + 1 + m + (k - 2)) * w_star := by ring
        _ = D * w_star := by rw [heq]
    have hcb_le_t : cb2 - 1 ≤ t' - 1 := by omega
    linarith only [hk_sp, h1, h3, hwD, hSa', hs', heH, hcb_le_t, hW_cb2]

lemma gap3_small_tau_nonempty_rows {D k m s' t' cb2 Wtop w_star budget eH tau Sa' : ℕ}
    (hD : 4 ≤ D) (hk : 1 ≤ k) (hkm : k + m ≤ D - 1)
    (hs' : s' ≤ w_star) (hs'_pos : 1 ≤ s') (ht' : t' ≤ w_star) (ht'_pos : 1 ≤ t')
    (hcb2_t' : cb2 ≤ t')
    (hW_cb2_pos : 1 ≤ cb2 → Wtop + cb2 ≤ budget)
    (hW_le_min : Wtop ≤ budget)
    (htau_eH : tau ≤ eH)
    (hiso : Sa' + s' + t' ≤ 2 * w_star + 2 + tau) :
    Sa' + s' + m * (s' - 1) + (D - k - m) * (t' - 1) + k * (cb2 - 1) + Wtop ≤
      D * w_star + budget + eH := by
  have hd1 : (D - k - m) * (t' - 1) = (t' - 1) + (D - k - m - 1) * (t' - 1) := by
    have heq : D - k - m = 1 + (D - k - m - 1) := by omega
    conv_lhs => rw [heq, Nat.add_mul, one_mul]
  have hk1 : k * (cb2 - 1) = (cb2 - 1) + (k - 1) * (cb2 - 1) := by
    have heq : k = 1 + (k - 1) := by omega
    conv_lhs => rw [heq, Nat.add_mul, one_mul]
  have h1 : m * (s' - 1) + m ≤ m * w_star := by
    calc m * (s' - 1) + m = m * ((s' - 1) + 1) := by rw [Nat.mul_add, mul_one]
      _ = m * s' := by rw [Nat.sub_add_cancel hs'_pos]
      _ ≤ m * w_star := Nat.mul_le_mul_left _ hs'
  have h2 : (D - k - m - 1) * (t' - 1) + (D - k - m - 1) ≤ (D - k - m - 1) * w_star := by
    calc (D - k - m - 1) * (t' - 1) + (D - k - m - 1) = (D - k - m - 1) * ((t' - 1) + 1) := by rw [Nat.mul_add, mul_one]
      _ = (D - k - m - 1) * t' := by rw [Nat.sub_add_cancel ht'_pos]
      _ ≤ (D - k - m - 1) * w_star := Nat.mul_le_mul_left _ ht'
  have h3 : (k - 1) * (cb2 - 1) ≤ (k - 1) * w_star := Nat.mul_le_mul_left _ (by omega)
  have hwD : 2 * w_star + m * w_star + (D - k - m - 1) * w_star + (k - 1) * w_star = D * w_star := by
    have heq : 2 + m + (D - k - m - 1) + (k - 1) = D := by omega
    calc 2 * w_star + m * w_star + (D - k - m - 1) * w_star + (k - 1) * w_star
        = (2 + m + (D - k - m - 1) + (k - 1)) * w_star := by ring
      _ = D * w_star := by rw [heq]
  have ht_sub : (t' - 1) + 1 = t' := Nat.sub_add_cancel ht'_pos
  by_cases hcb : 1 ≤ cb2
  · have hcb_sub : (cb2 - 1) + 1 = cb2 := Nat.sub_add_cancel hcb
    have hWcb := hW_cb2_pos hcb
    linarith only [hd1, hk1, h1, h2, h3, hwD, ht_sub, hcb_sub, hWcb, hiso, htau_eH]
  · have hcb0 : cb2 - 1 = 0 := by omega
    rw [hcb0] at hk1 h3 ⊢
    have hD2 : 1 ≤ m + (D - k - m - 1) ∨ 2 ≤ k := by omega
    rcases hD2 with hge1 | hk2
    · linarith only [hd1, hk1, h1, h2, h3, hwD, ht_sub, hW_le_min, hiso, htau_eH, hge1]
    · have h3' : (k - 1) * 0 + 1 ≤ (k - 1) * w_star := by
        simp only [mul_zero, zero_add]; exact le_trans (by omega) (Nat.mul_le_mul_left (k - 1) (by omega : 1 ≤ w_star))
      linarith only [hd1, hk1, h1, h2, h3', hwD, ht_sub, hW_le_min, hiso, htau_eH]

lemma gap3_lowdeg_two_rows {D m k s' t' cb2 Wtop w_star budget eH eHR k2 Sa' : ℕ}
    (hk : 2 ≤ k) (hkm : k + m ≤ D - 1)
    (hs' : s' ≤ w_star) (ht' : t' ≤ w_star) (ht'_pos : 1 ≤ t')
    (hcb2_t' : cb2 ≤ t') (hcb2_k2 : cb2 ≤ k2)
    (hW_cb2 : Wtop + (cb2 - 1) ≤ budget)
    (hSa' : Sa' ≤ 2 * w_star + eHR) (heH : (t' - 1) + k2 + eHR ≤ eH) :
    Sa' + s' + m * (s' - 1) + (D - k - m) * (t' - 1) + k * (cb2 - 1) + Wtop ≤
      D * w_star + budget + eH := by
  have h1 : m * (s' - 1) ≤ m * w_star := Nat.mul_le_mul_left m (by omega)
  have h2 : (D - k - m) * (t' - 1) = (t' - 1) + (D - k - m - 1) * (t' - 1) := by
    have heq : D - k - m = 1 + (D - k - m - 1) := by omega
    conv_lhs => rw [heq, Nat.add_mul, one_mul]
  have h3 : (D - k - m - 1) * (t' - 1) ≤ (D - k - m - 1) * w_star := Nat.mul_le_mul_left _ (by omega)
  have h4 : k * (cb2 - 1) ≤ (k - 2) * w_star + (cb2 - 1) + cb2 := by
    have hka : k * (cb2 - 1) = (k - 2) * (cb2 - 1) + 2 * (cb2 - 1) := by
      have heq : k = (k - 2) + 2 := by omega
      conv_lhs => rw [heq, Nat.add_mul]
    have hkb : (k - 2) * (cb2 - 1) ≤ (k - 2) * w_star := Nat.mul_le_mul_left _ (by omega)
    omega
  have hsum_w : 2 * w_star + w_star + m * w_star + (D - k - m - 1) * w_star + (k - 2) * w_star = D * w_star := by
    have heq : 2 + 1 + m + (D - k - m - 1) + (k - 2) = D := by omega
    calc 2 * w_star + w_star + m * w_star + (D - k - m - 1) * w_star + (k - 2) * w_star
        = (2 + 1 + m + (D - k - m - 1) + (k - 2)) * w_star := by ring
      _ = D * w_star := by rw [heq]
  linarith only [h1, h2, h3, h4, hsum_w, hs', hcb2_k2, hW_cb2, hSa', heH]

lemma gap3_lowdeg_small_matching_rows {D m k s' t' cb2 Wtop w_star e_const eH k2 Sa' : ℕ}
    (hD : 3 ≤ D) (hk : 1 ≤ k) (hkm : k + m ≤ D - 1)
    (hs' : s' ≤ w_star) (ht' : t' ≤ w_star) (ht'_pos : 1 ≤ t')
    (hcb2_t' : cb2 ≤ t') (hcb2_pos : 1 ≤ cb2) (hW_ec : Wtop ≤ e_const)
    (hiso : Sa' + s' + cb2 ≤ 2 * w_star + 2 + k2) (heH : k2 + t' ≤ eH) :
    Sa' + s' + m * (s' - 1) + (D - k - m) * (t' - 1) + k * (cb2 - 1) + Wtop ≤
      D * w_star + e_const + eH := by
  have hm_add : m * (s' - 1) + m ≤ m * w_star := by
    by_cases hs0 : 1 ≤ s'
    · calc m * (s' - 1) + m = m * ((s' - 1) + 1) := by rw [Nat.mul_add, mul_one]
        _ = m * s' := by rw [Nat.sub_add_cancel hs0]
        _ ≤ m * w_star := Nat.mul_le_mul_left m hs'
    · have hs'0 : s' = 0 := by omega
      subst hs'0; simp only [Nat.zero_sub, mul_zero, zero_add]
      exact Nat.le_mul_of_pos_right m (by omega)
  have h2 : (D - k - m) * (t' - 1) = (t' - 1) + (D - k - m - 1) * (t' - 1) := by
    have heq : D - k - m = 1 + (D - k - m - 1) := by omega
    conv_lhs => rw [heq, Nat.add_mul, one_mul]
  have h3 : (D - k - m - 1) * (t' - 1) + (D - k - m - 1) ≤ (D - k - m - 1) * w_star := by
    calc (D - k - m - 1) * (t' - 1) + (D - k - m - 1)
        = (D - k - m - 1) * ((t' - 1) + 1) := by rw [Nat.mul_add, mul_one]
      _ = (D - k - m - 1) * t' := by rw [Nat.sub_add_cancel ht'_pos]
      _ ≤ (D - k - m - 1) * w_star := Nat.mul_le_mul_left _ ht'
  have h4 : k * (cb2 - 1) = (cb2 - 1) + (k - 1) * (cb2 - 1) := by
    have heq : k = 1 + (k - 1) := by omega
    conv_lhs => rw [heq, Nat.add_mul, one_mul]
  have h5 : (k - 1) * (cb2 - 1) + (k - 1) ≤ (k - 1) * w_star := by
    calc (k - 1) * (cb2 - 1) + (k - 1)
        = (k - 1) * ((cb2 - 1) + 1) := by rw [Nat.mul_add, mul_one]
      _ = (k - 1) * cb2 := by rw [Nat.sub_add_cancel hcb2_pos]
      _ ≤ (k - 1) * w_star := Nat.mul_le_mul_left _ (by omega)
  have hsum_w : 2 * w_star + m * w_star + (D - k - m - 1) * w_star + (k - 1) * w_star = D * w_star := by
    have heq : 2 + m + (D - k - m - 1) + (k - 1) = D := by omega
    calc 2 * w_star + m * w_star + (D - k - m - 1) * w_star + (k - 1) * w_star
        = (2 + m + (D - k - m - 1) + (k - 1)) * w_star := by ring
      _ = D * w_star := by rw [heq]
  have hsub_t' : (t' - 1) + 1 = t' := Nat.sub_add_cancel ht'_pos
  have hsub_cb : (cb2 - 1) + 1 = cb2 := Nat.sub_add_cancel hcb2_pos
  have hD_ge : 1 ≤ m + (D - k - m - 1) + (k - 1) := by omega
  linarith

end Erdos561
