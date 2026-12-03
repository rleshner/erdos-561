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

namespace Erdos561

/-- Tight `+ 3` Theorem 3.3 at `D - 1 ≥ 4`: `Ma * s + Mb * t + Sa + Sb ≤ (D - 1) * w + e + 3`. -/
lemma gap2_thm33_tight_Dsub1 {D w s t Sa Sb e Ma Mb : ℕ}
    (hD : 5 ≤ D) (hs : s ≤ w) (ht : t ≤ w) (hst : w + 2 ≤ s + t)
    (hSa : Sa + s ≤ 2 * w + 1) (hSb : Sb + t ≤ 2 * w + 1)
    (hSa_e : Sa + s + t ≤ 2 * w + 2 + e) (hSb_e : Sb + s + t ≤ 2 * w + 2 + e)
    (hMa : Ma ≤ D - 3) (hMb : Mb ≤ D - 3) (hMsum : Ma + Mb ≤ D - 2) :
    Ma * s + Mb * t + Sa + Sb ≤ (D - 1) * w + e + 3 := by
  set D' := D - 1
  have hD'4 : 4 ≤ D' := by omega
  have hMa' : Ma ≤ D' - 2 := by omega
  have hMb' : Mb ≤ D' - 2 := by omega
  have hMsum' : Ma + Mb ≤ D' - 1 := by omega
  by_cases hew : w ≤ e
  · by_cases hMa0 : Ma = 0
    · subst hMa0
      have h1 : Mb * t ≤ (D' - 2) * w := Nat.mul_le_mul hMb' ht
      have h2 : (D' - 2) * w + 2 * w = D' * w := by
        calc (D' - 2) * w + 2 * w = (D' - 2 + 2) * w := (Nat.add_mul ..).symm
          _ = D' * w := by rw [Nat.sub_add_cancel (by omega)]
      nlinarith
    · by_cases hMb0 : Mb = 0
      · subst hMb0
        have h1 : Ma * s ≤ (D' - 2) * w := Nat.mul_le_mul hMa' hs
        have h2 : (D' - 2) * w + 2 * w = D' * w := by
          calc (D' - 2) * w + 2 * w = (D' - 2 + 2) * w := (Nat.add_mul ..).symm
            _ = D' * w := by rw [Nat.sub_add_cancel (by omega)]
        nlinarith
      · have h1 : (Ma - 1) * s + (Mb - 1) * t ≤ (D' - 3) * w := by
          calc (Ma - 1) * s + (Mb - 1) * t ≤ (Ma - 1) * w + (Mb - 1) * w :=
                Nat.add_le_add (Nat.mul_le_mul_left _ hs) (Nat.mul_le_mul_left _ ht)
            _ = ((Ma - 1) + (Mb - 1)) * w := (Nat.add_mul ..).symm
            _ ≤ (D' - 3) * w := Nat.mul_le_mul_right _ (by omega)
        have hMs : Ma * s = (Ma - 1) * s + s := by
          conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ Ma by omega), Nat.add_mul, one_mul]
        have hMt : Mb * t = (Mb - 1) * t + t := by
          conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ Mb by omega), Nat.add_mul, one_mul]
        have hDw : (D' - 3) * w + 3 * w = D' * w := by
          calc (D' - 3) * w + 3 * w = (D' - 3 + 3) * w := (Nat.add_mul ..).symm
            _ = D' * w := by rw [Nat.sub_add_cancel (by omega)]
        omega
  · push Not at hew
    by_cases hMa0 : Ma = 0
    · subst hMa0
      by_cases hMb0 : Mb = 0
      · subst hMb0
        have : 3 * w ≤ D' * w := Nat.mul_le_mul_right w (by omega)
        omega
      · have hMt : Mb * t = (Mb - 1) * t + t := by
          conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ Mb by omega), Nat.add_mul, one_mul]
        have h1 : (Mb - 1) * t ≤ (D' - 3) * w := Nat.mul_le_mul (by omega) ht
        have hDw : (D' - 3) * w + 3 * w = D' * w := by
          calc (D' - 3) * w + 3 * w = (D' - 3 + 3) * w := (Nat.add_mul ..).symm
            _ = D' * w := by rw [Nat.sub_add_cancel (by omega)]
        omega
    · by_cases hMb0 : Mb = 0
      · subst hMb0
        have hMs : Ma * s = (Ma - 1) * s + s := by
          conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ Ma by omega), Nat.add_mul, one_mul]
        have h1 : (Ma - 1) * s ≤ (D' - 3) * w := Nat.mul_le_mul (by omega) hs
        have hDw : (D' - 3) * w + 3 * w = D' * w := by
          calc (D' - 3) * w + 3 * w = (D' - 3 + 3) * w := (Nat.add_mul ..).symm
            _ = D' * w := by rw [Nat.sub_add_cancel (by omega)]
        omega
      · by_cases hMa1 : Ma = 1
        · subst hMa1
          by_cases hMb1 : Mb = 1
          · subst hMb1
            have : 4 * w ≤ D' * w := Nat.mul_le_mul_right w (by omega)
            omega
          · have hMt : Mb * t = (Mb - 2) * t + 2 * t := by
              conv_lhs => rw [← Nat.sub_add_cancel (show 2 ≤ Mb by omega), Nat.add_mul]
            have h1 : (Mb - 2) * t ≤ (D' - 4) * w := Nat.mul_le_mul (by omega) ht
            have hDw : (D' - 4) * w + 4 * w = D' * w := by
              calc (D' - 4) * w + 4 * w = (D' - 4 + 4) * w := (Nat.add_mul ..).symm
                _ = D' * w := by rw [Nat.sub_add_cancel (by omega)]
            omega
        · by_cases hMb1 : Mb = 1
          · subst hMb1
            have hMs : Ma * s = (Ma - 2) * s + 2 * s := by
              conv_lhs => rw [← Nat.sub_add_cancel (show 2 ≤ Ma by omega), Nat.add_mul]
            have h1 : (Ma - 2) * s ≤ (D' - 4) * w := Nat.mul_le_mul (by omega) hs
            have hDw : (D' - 4) * w + 4 * w = D' * w := by
              calc (D' - 4) * w + 4 * w = (D' - 4 + 4) * w := (Nat.add_mul ..).symm
                _ = D' * w := by rw [Nat.sub_add_cancel (by omega)]
            omega
          · have hD'5 : 5 ≤ D' := by omega
            have hMs : Ma * s = (Ma - 2) * s + 2 * s := by
              conv_lhs => rw [← Nat.sub_add_cancel (show 2 ≤ Ma by omega), Nat.add_mul]
            have hMt : Mb * t = (Mb - 2) * t + 2 * t := by
              conv_lhs => rw [← Nat.sub_add_cancel (show 2 ≤ Mb by omega), Nat.add_mul]
            have h1 : (Ma - 2) * s + (Mb - 2) * t ≤ (D' - 5) * w := by
              calc (Ma - 2) * s + (Mb - 2) * t ≤ (Ma - 2) * w + (Mb - 2) * w :=
                    Nat.add_le_add (Nat.mul_le_mul_left _ hs) (Nat.mul_le_mul_left _ ht)
                _ = ((Ma - 2) + (Mb - 2)) * w := (Nat.add_mul ..).symm
                _ ≤ (D' - 5) * w := Nat.mul_le_mul_right _ (by omega)
            have hDw : (D' - 5) * w + 5 * w = D' * w := by
              calc (D' - 5) * w + 5 * w = (D' - 5 + 5) * w := (Nat.add_mul ..).symm
                _ = D' * w := by rw [Nat.sub_add_cancel (by omega)]
            omega

/-- Arithmetic closure for `k = 0, bothFit, 1 ≤ W_D ≤ Δ, u_h = 1 (∀ h ∈ Icc 1 D)` when `1 ≤ y_D`.
Combines `Fin 7` full dominating set + 4-threshold partial dominating set + max-cut + vertex packing. -/
lemma fitBdry_k0_bothFit_yD_pos_arith {D w b s yD S_lo S_hi B_hi z2 Z_hi : ℕ}
    (hD5 : 5 ≤ D) (_hw3 : 3 ≤ w) (h3b : 3 * b < D) (hDb_par : (D - b) % 2 = 0)
    (hD2w : D ≤ 2 * w) (_hs1 : 1 ≤ s) (hs_le : s ≤ w)
    (hyD1 : 1 ≤ yD) (h6yD : 6 * yD ≤ 2 * w + 1)
    (hdom : 1000000 * s ≤ 417649 * (2 * w + 1) + 50421 * b)
    (hpdom : 360 * s + 360 * yD ≤ 149 * (2 * w + 1) + 48 * b + 360)
    (hpack : (D / 2 + 1) * S_lo + (D / 2 - 1) * (S_hi + yD) ≤
      (D / 2 - 1) * (w + 1 + (w + 1 - s) + b + z2))
    (hmaxcut : S_hi ≤ (D - 1 - D / 2) * (w + 1 - s) + B_hi + Z_hi)
    (hBhi : 2 * B_hi ≤ (b + 1) * b) :
    S_lo + S_hi + yD ≤ (D - 1) * (w + 1 - s) + z2 + Z_hi := by
  set c := w + 1 - s
  set m := D / 2
  have hm2 : 2 ≤ m := by omega
  have hcm1 : 1 ≤ c := by omega
  have hcore : (m + 1) * (S_lo + S_hi + yD) ≤
      (m - 1) * (w + 1 + c + b + z2) + 2 * (S_hi + yD) := by
    have h1 : (m + 1) * (S_lo + S_hi + yD) =
        ((m + 1) * S_lo + (m - 1) * (S_hi + yD)) + 2 * (S_hi + yD) := by
      have hm_eq : m + 1 = (m - 1) + 2 := by omega
      calc (m + 1) * (S_lo + S_hi + yD)
          = (m + 1) * S_lo + ((m - 1) + 2) * (S_hi + yD) := by rw [← hm_eq]; ring
        _ = ((m + 1) * S_lo + (m - 1) * (S_hi + yD)) + 2 * (S_hi + yD) := by ring
    omega
  have hsub : (m + 1) * (S_lo + S_hi + yD) ≤
      (m - 1) * (w + 1 + c + b) + 2 * ((D - 1 - m) * c + B_hi + yD) + (m - 1) * z2 + 2 * Z_hi := by
    have h2 : 2 * S_hi ≤ 2 * ((D - 1 - m) * c + B_hi + Z_hi) := Nat.mul_le_mul_left 2 hmaxcut
    have h3 : (m - 1) * (w + 1 + c + b + z2) = (m - 1) * (w + 1 + c + b) + (m - 1) * z2 := by ring
    have h4 : 2 * ((D - 1 - m) * c + B_hi + Z_hi) + 2 * yD =
        2 * ((D - 1 - m) * c + B_hi + yD) + 2 * Z_hi := by ring
    omega
  have hcoeff : (m + 1) * (D - 1) = (m - 1) + 2 * (D - 1 - m) + ((m - 1) * D + 2) := by
    zify [show 1 ≤ D by omega, show 1 ≤ m by omega, show m ≤ D - 1 by omega]; ring
  suffices hmain : (m - 1) * (w + 1 + b) + 2 * B_hi + 2 * yD ≤ ((m - 1) * D + 2) * c + m by
    have hz_le : (m - 1) * z2 + 2 * Z_hi ≤ (m + 1) * (z2 + Z_hi) := by
      rw [Nat.mul_add]
      exact Nat.add_le_add (Nat.mul_le_mul_right z2 (by omega)) (Nat.mul_le_mul_right Z_hi (by omega))
    have hrhs : (m + 1) * ((D - 1) * c + z2 + Z_hi) + m =
        ((m - 1) * c + 2 * ((D - 1 - m) * c) + ((m - 1) * D + 2) * c + m) + (m + 1) * (z2 + Z_hi) := by
      calc (m + 1) * ((D - 1) * c + z2 + Z_hi) + m
          = ((m + 1) * (D - 1)) * c + m + (m + 1) * (z2 + Z_hi) := by ring
        _ = ((m - 1) + 2 * (D - 1 - m) + ((m - 1) * D + 2)) * c + m + (m + 1) * (z2 + Z_hi) := by rw [hcoeff]
        _ = ((m - 1) * c + 2 * ((D - 1 - m) * c) + ((m - 1) * D + 2) * c + m) + (m + 1) * (z2 + Z_hi) := by ring
    have hexp : (m - 1) * (w + 1 + c + b) + 2 * ((D - 1 - m) * c + B_hi + yD) =
        (m - 1) * c + 2 * ((D - 1 - m) * c) + ((m - 1) * (w + 1 + b) + 2 * B_hi + 2 * yD) := by ring
    have hfin : (m + 1) * (S_lo + S_hi + yD) ≤ (m + 1) * ((D - 1) * c + z2 + Z_hi) + m := by omega
    have hdiv : S_lo + S_hi + yD ≤ ((m + 1) * ((D - 1) * c + z2 + Z_hi) + m) / (m + 1) :=
      (Nat.le_div_iff_mul_le (by omega : 0 < m + 1)).mpr (by rw [mul_comm]; exact hfin)
    have hdiv_eq : ((m + 1) * ((D - 1) * c + z2 + Z_hi) + m) / (m + 1) = (D - 1) * c + z2 + Z_hi := by
      rw [Nat.mul_add_div (by omega : 0 < m + 1), Nat.div_eq_of_lt (by omega : m < m + 1), add_zero]
    omega
  clear hpack hmaxcut hcore hsub hcoeff S_lo S_hi z2 Z_hi
  have hc_dom : 164702 * w + 582351 ≤ 1000000 * c + 50421 * b := by omega
  have hc_pdom : 62 * w + 360 * yD ≤ 360 * c + 149 + 48 * b := by omega
  by_cases hD5eq : D = 5
  · subst hD5eq
    have hb1 : b = 1 := by omega
    subst hb1
    have hm_eq : m = 2 := by omega
    rw [hm_eq]
    have hBhi1 : 2 * B_hi ≤ 2 := by simpa using hBhi
    by_cases hw13 : w ≤ 13 <;> omega
  · by_cases hD6eq : D = 6
    · subst hD6eq
      have hb0 : b = 0 := by omega
      subst hb0
      have hm_eq : m = 3 := by omega
      rw [hm_eq]
      have hBhi0 : B_hi = 0 := by simpa using hBhi
      by_cases hw10 : w ≤ 10 <;> omega
    · by_cases hD7eq : D = 7
      · subst hD7eq
        have hb1 : b = 1 := by omega
        subst hb1
        have hm_eq : m = 3 := by omega
        rw [hm_eq]
        have hBhi1 : 2 * B_hi ≤ 2 := by simpa using hBhi
        by_cases hw10 : w ≤ 10 <;> omega
      · have hD8 : 8 ≤ D := by omega
        have hm4 : 4 ≤ m := by omega
        have h2yD_le : 3 * (2 * yD) ≤ 2 * w + 1 := by omega
        have h1 : 164702 * ((m - 1) * D + 2) * w + 582351 * ((m - 1) * D + 2) ≤
            1000000 * (((m - 1) * D + 2) * c) + 50421 * ((m - 1) * D + 2) * b := by
          have := Nat.mul_le_mul_left ((m - 1) * D + 2) hc_dom
          nlinarith
        by_cases hD18 : D ≤ 18
        · have hBhi_D : 2 * B_hi ≤ ((D - 1) / 3 + 1) * ((D - 1) / 3) :=
            le_trans hBhi (Nat.mul_le_mul (by omega) (by omega))
          have hm_def : m = D / 2 := rfl
          rw [hm_def] at *
          clear hm_def m hdom hpdom hc_pdom _hs1 hs_le hyD1 h6yD hDb_par hcm1 hBhi h1 hm2 hm4
          interval_cases D <;> omega
        · have hD19 : 19 ≤ D := by omega
          have hm9 : 9 ≤ m := by omega
          have hBb_mw : 9 * (2 * B_hi) ≤ 6 * (m - 1) * w := by
            have h1' : 3 * (2 * B_hi) ≤ 3 * (m - 1) * b :=
              calc 3 * (2 * B_hi) ≤ 3 * ((b + 1) * b) := Nat.mul_le_mul_left 3 hBhi
                _ = (3 * b + 3) * b := by ring
                _ ≤ 3 * (m - 1) * b := Nat.mul_le_mul_right b (by omega)
            have h2' : 3 * b ≤ 2 * w := by omega
            calc 9 * (2 * B_hi) = 3 * (3 * (2 * B_hi)) := by ring
              _ ≤ 3 * (3 * (m - 1) * b) := Nat.mul_le_mul_left 3 h1'
              _ = 3 * (m - 1) * (3 * b) := by ring
              _ ≤ 3 * (m - 1) * (2 * w) := Nat.mul_le_mul_left _ h2'
              _ = 6 * (m - 1) * w := by ring
          have hmb_mw : 3 * ((m - 1) * b) ≤ 2 * (m - 1) * w :=
            calc 3 * ((m - 1) * b) = (m - 1) * (3 * b) := by ring
              _ ≤ (m - 1) * (2 * w) := Nat.mul_le_mul_left _ (by omega)
              _ = 2 * (m - 1) * w := by ring
          have hDb_mw : 3 * (((m - 1) * D + 2) * b) ≤ 2 * (((m - 1) * D + 2) * w) :=
            calc 3 * (((m - 1) * D + 2) * b) = ((m - 1) * D + 2) * (3 * b) := by ring
              _ ≤ ((m - 1) * D + 2) * (2 * w) := Nat.mul_le_mul_left _ (by omega)
              _ = 2 * (((m - 1) * D + 2) * w) := by ring
          have h19m_base : 19 * (m - 1) ≤ (m - 1) * D := by
            rw [mul_comm 19]; exact Nat.mul_le_mul_left (m - 1) hD19
          have h19m : 19 * (m - 1) * w ≤ (m - 1) * D * w :=
            Nat.mul_le_mul_right w h19m_base
          have h1' : 3 * (164702 * ((m - 1) * D + 2) * w + 582351 * ((m - 1) * D + 2)) ≤
              3 * (1000000 * (((m - 1) * D + 2) * c)) + 50421 * (3 * (((m - 1) * D + 2) * b)) := by
            have := Nat.mul_le_mul_left 3 h1
            linarith
          have h1'' : 393264 * (((m - 1) * D + 2) * w) + 1747053 * ((m - 1) * D + 2) ≤
              3000000 * (((m - 1) * D + 2) * c) := by
            have hA : 3 * (164702 * ((m - 1) * D + 2) * w) = 494106 * (((m - 1) * D + 2) * w) := by ring
            have hB : 50421 * (2 * (((m - 1) * D + 2) * w)) = 100842 * (((m - 1) * D + 2) * w) := by ring
            have hC : 50421 * (3 * (((m - 1) * D + 2) * b)) ≤ 100842 * (((m - 1) * D + 2) * w) := by
              rw [← hB]; exact Nat.mul_le_mul_left 50421 hDb_mw
            linarith
          have hLHS_bound : 9 * ((m - 1) * (w + 1 + b) + 2 * B_hi + 2 * yD) ≤
              21 * ((m - 1) * w) + 9 * (m - 1) + 6 * w + 3 := by
            have hA : 9 * ((m - 1) * (w + 1 + b)) = 9 * ((m - 1) * w) + 9 * (m - 1) + 3 * (3 * ((m - 1) * b)) := by ring
            have hB : 9 * (2 * yD) = 3 * (3 * (2 * yD)) := by ring
            linarith
          -- Directly multiply by 3000000 without division!
          have hD_exp : ((m - 1) * D + 2) * w = (m - 1) * D * w + 2 * w := by ring
          have h19mw : 19 * ((m - 1) * w) ≤ (m - 1) * D * w := by
            simpa [Nat.mul_assoc] using h19m
          have hfinal : 3000000 * (9 * ((m - 1) * (w + 1 + b) + 2 * B_hi + 2 * yD)) ≤
              3000000 * (9 * (((m - 1) * D + 2) * c + m)) := by
            have hstep1 : 3000000 * (9 * ((m - 1) * (w + 1 + b) + 2 * B_hi + 2 * yD)) ≤
                63000000 * ((m - 1) * w) + 27000000 * (m - 1) + 18000000 * w + 9000000 := by linarith
            have hstep2 : 9 * (393264 * (((m - 1) * D + 2) * w) + 1747053 * ((m - 1) * D + 2)) ≤
                3000000 * (9 * (((m - 1) * D + 2) * c)) := by linarith
            have hstep3 : 19 * (m - 1) ≤ (m - 1) * D := h19m_base
            have h8w : 8 * w ≤ (m - 1) * w := Nat.mul_le_mul_right w (by omega)
            linarith
          exact Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_left hfinal (by omega)) (by omega)

/-- Per-component domination-vs-packing inequality for `K ∈ Ks₂` at `D = 5` (`b_K ≤ 1, 3 ≤ w_K`). -/
lemma fitBdry_K2_per_comp_D5 {wK bK UK : ℕ} (hw3 : 3 ≤ wK) (hb1 : bK ≤ 1)
    (hUK : 1000000 * UK ≤ 417649 * (2 * wK + 1) + 50421 * bK) :
    61 * UK ≤ 10 * (4 * wK + 1 + 2 * (wK - (2 * wK + 1 + bK) / 6)) := by
  by_cases hw20 : wK ≤ 20
  · interval_cases wK <;> omega
  · omega

/-- Auxiliary `D ≥ 9` core bound for `fitBdry_k0_bothFit_yD_zero_arith`. -/
private lemma fitBdry_yD_zero_D9_core {D w b Ustar Bonus B_hi : ℕ}
    (hD9 : 9 ≤ D) (h3b : 3 * b < D) (hD2w : D ≤ 2 * w) (hBonus1 : 1 ≤ Bonus)
    (hBhi : 2 * B_hi ≤ (b + 1) * b)
    (hcU : 164702 * w + 582351 ≤ 1000000 * (w + 1 - Ustar) + 50421 * b) :
    (D / 2 - 1) * (w + 1 + b) + 2 * B_hi ≤
      (D / 2 - 1) * (D - 2) * (w + 1 - Ustar) + (D / 2 + 1) * Bonus + D / 2 := by
  by_cases hD20 : D ≤ 20
  · have hb_le : b ≤ (D - 1) / 3 := by omega
    have hBhi_D : 2 * B_hi ≤ ((D - 1) / 3 + 1) * ((D - 1) / 3) :=
      le_trans hBhi (Nat.mul_le_mul (by omega) (by omega))
    clear hBhi
    interval_cases D <;> linarith
  · set m := D / 2
    have hD21 : 21 ≤ D := by omega
    have hm10 : 10 ≤ m := by omega
    have hBb_mw : 9 * (2 * B_hi) ≤ 6 * (m - 1) * w := by
      have h1' : 3 * (2 * B_hi) ≤ 3 * (m - 1) * b :=
        calc 3 * (2 * B_hi) ≤ 3 * ((b + 1) * b) := Nat.mul_le_mul_left 3 hBhi
          _ = (3 * b + 3) * b := by ring
          _ ≤ 3 * (m - 1) * b := Nat.mul_le_mul_right b (by omega)
      calc 9 * (2 * B_hi) = 3 * (3 * (2 * B_hi)) := by ring
        _ ≤ 3 * (3 * (m - 1) * b) := Nat.mul_le_mul_left 3 h1'
        _ = 3 * (m - 1) * (3 * b) := by ring
        _ ≤ 3 * (m - 1) * (2 * w) := Nat.mul_le_mul_left _ (by omega)
        _ = 6 * (m - 1) * w := by ring
    have hmb_mw : 3 * ((m - 1) * b) ≤ 2 * (m - 1) * w :=
      calc 3 * ((m - 1) * b) = (m - 1) * (3 * b) := by ring
        _ ≤ (m - 1) * (2 * w) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * (m - 1) * w := by ring
    have hDb_mw : 3 * ((m - 1) * (D - 2) * b) ≤ 2 * ((m - 1) * (D - 2) * w) :=
      calc 3 * ((m - 1) * (D - 2) * b) = (m - 1) * (D - 2) * (3 * b) := by ring
        _ ≤ (m - 1) * (D - 2) * (2 * w) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * ((m - 1) * (D - 2) * w) := by ring
    have h19m : 19 * (m - 1) ≤ (m - 1) * (D - 2) := by
      rw [mul_comm 19]; exact Nat.mul_le_mul_left (m - 1) (by omega)
    have h19mw : 19 * ((m - 1) * w) ≤ (m - 1) * (D - 2) * w := by
      have := Nat.mul_le_mul_right w h19m; linarith
    have h1 := Nat.mul_le_mul_left ((m - 1) * (D - 2)) hcU
    have h1'' : 393264 * ((m - 1) * (D - 2) * w) + 1747053 * ((m - 1) * (D - 2)) ≤
        3000000 * ((m - 1) * (D - 2) * (w + 1 - Ustar)) := by
      have h3 := Nat.mul_le_mul_left 3 h1
      have hA : 3 * ((m - 1) * (D - 2) * (164702 * w + 582351)) =
          494106 * ((m - 1) * (D - 2) * w) + 1747053 * ((m - 1) * (D - 2)) := by ring
      have hB : 3 * ((m - 1) * (D - 2) * (1000000 * (w + 1 - Ustar) + 50421 * b)) =
          3000000 * ((m - 1) * (D - 2) * (w + 1 - Ustar)) + 50421 * (3 * ((m - 1) * (D - 2) * b)) := by ring
      have hC : 50421 * (3 * ((m - 1) * (D - 2) * b)) ≤ 100842 * ((m - 1) * (D - 2) * w) := by
        have := Nat.mul_le_mul_left 50421 hDb_mw; linarith
      linarith
    have hLHS_bound : 9 * ((m - 1) * (w + 1 + b) + 2 * B_hi) ≤
        21 * ((m - 1) * w) + 9 * (m - 1) := by
      have hA : 9 * ((m - 1) * (w + 1 + b)) = 9 * ((m - 1) * w) + 9 * (m - 1) + 3 * (3 * ((m - 1) * b)) := by ring
      linarith
    have hfinal : 3000000 * (9 * ((m - 1) * (w + 1 + b) + 2 * B_hi)) ≤
        3000000 * (9 * ((m - 1) * (D - 2) * (w + 1 - Ustar))) := by
      have hstep1 : 3000000 * (9 * ((m - 1) * (w + 1 + b) + 2 * B_hi)) ≤
          63000000 * ((m - 1) * w) + 27000000 * (m - 1) := by linarith
      have hstep2 : 9 * (393264 * ((m - 1) * (D - 2) * w) + 1747053 * ((m - 1) * (D - 2))) ≤
          3000000 * (9 * ((m - 1) * (D - 2) * (w + 1 - Ustar))) := by linarith
      linarith
    have hfin' := Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_left hfinal (by omega)) (by omega)
    omega

/-- Arithmetic closure for `k = 0, bothFit, 1 ≤ W_D ≤ Δ, u_h = 1 (∀ h ∈ Icc 1 D)` when `y_D = 0`.
Uses full dominating sets on `K*` and every `K ∈ Ks₂`, `ctx.Bonus ≥ 1 + nK2`, plus exact `X` and `Ks₂`
dropped-star savings. Proves `SumY ≤ (D - 1) * (W2 + X + c) + Bonus + Z_lo + Z_hi`. -/
lemma fitBdry_k0_bothFit_yD_zero_arith
    {D w b s X W2 nK2 B2 dD Ustar UK2 capK2 Bonus SumY B_hi Z_lo Z_hi : ℕ}
    (hD5 : 5 ≤ D) (hw3 : 3 ≤ w) (h3b : 3 * b < D) (hDb_par : (D - b) % 2 = 0)
    (hD2w : D ≤ 2 * w) (_hs1 : 1 ≤ s) (hs_le : s ≤ w)
    (hDnK2 : D * nK2 ≤ 2 * W2) (hB2 : B2 ≤ ((D - 1) / 3) * nK2) (hB2_6 : D = 6 → B2 = 0) (hnB : nK2 + B2 ≤ W2)
    (hBonus : 1 + nK2 ≤ Bonus)
    (hUstar : 1000000 * Ustar ≤ 417649 * (2 * w + 1) + 50421 * b)
    (hUK2_5 : D = 5 → 61 * UK2 ≤ 10 * (4 * W2 + nK2 + 2 * (W2 - capK2)))
    (hUK2_6 : 6 ≤ D → 1000000 * UK2 ≤ 417649 * (2 * W2 + nK2) + 50421 * B2)
    (hcapK2_le : capK2 ≤ W2)
    (hcapK2_D : (D + 1) * capK2 ≤ 2 * W2 + nK2 + B2)
    (hdom_fail : s ≤ Ustar + UK2 + X)
    (hdD_le : dD ≤ W2 + X)
    (hdD_cap : s ≤ Ustar ∨ W2 + X ≤ dD + (X - min X (s - 1 - Ustar)) + capK2)
    (hSumY : (D / 2 + 1) * SumY ≤
      (D / 2 - 1) * (2 * W2 + nK2 + B2 + w + 1 + (w + 1 - s) + X + b) +
      2 * (D - D / 2) * (W2 + X) +
      2 * ((D - 1 - D / 2) * (w + 1 - s) + B_hi) - 2 * dD +
      (D / 2 + 1) * (Z_lo + Z_hi))
    (hBhi : 2 * B_hi ≤ (b + 1) * b) :
    SumY ≤ (D - 1) * (W2 + X + (w + 1 - s)) + Bonus + Z_lo + Z_hi := by
  set c := w + 1 - s
  set m := D / 2
  have hm2 : 2 ≤ m := by omega
  have hcm1 : 1 ≤ c := by omega
  have hcoeff_W2 : (m + 1) * (D - 1) = (m - 1) * 2 + 2 * (D - m) + (m - 1) * (D - 1) := by
    zify [show 1 ≤ D by omega, show 1 ≤ m by omega, show m ≤ D by omega]; ring
  have hcoeff_X : (m + 1) * (D - 1) = (m - 1) + 2 * (D - m) + (m - 1) * D := by
    zify [show 1 ≤ D by omega, show 1 ≤ m by omega, show m ≤ D by omega]; ring
  have hcoeff_c : (m + 1) * (D - 1) = (m - 1) + 2 * (D - 1 - m) + ((m - 1) * D + 2) := by
    zify [show 1 ≤ D by omega, show 1 ≤ m by omega, show m ≤ D - 1 by omega]; ring
  suffices hmain : (m - 1) * (w + 1 + b + nK2 + B2) + 2 * B_hi ≤
      ((m - 1) * D + 2) * c + (m - 1) * (D - 1) * W2 + (m - 1) * D * X + 2 * dD + (m + 1) * Bonus + m by
    have h1 : (m + 1) * ((D - 1) * (W2 + X + c) + Bonus + Z_lo + Z_hi) + m =
        ((m - 1) * (2 * W2 + c + X) + 2 * (D - m) * (W2 + X) + 2 * ((D - 1 - m) * c) +
         ((m - 1) * D + 2) * c + (m - 1) * (D - 1) * W2 + (m - 1) * D * X + (m + 1) * Bonus + m) +
        (m + 1) * (Z_lo + Z_hi) := by
      have hw2' : (m + 1) * (D - 1) * W2 = ((m - 1) * 2 + 2 * (D - m) + (m - 1) * (D - 1)) * W2 :=
        congrArg (· * W2) hcoeff_W2
      have hx' : (m + 1) * (D - 1) * X = ((m - 1) + 2 * (D - m) + (m - 1) * D) * X :=
        congrArg (· * X) hcoeff_X
      have hc' : (m + 1) * (D - 1) * c = ((m - 1) + 2 * (D - 1 - m) + ((m - 1) * D + 2)) * c :=
        congrArg (· * c) hcoeff_c
      calc (m + 1) * ((D - 1) * (W2 + X + c) + Bonus + Z_lo + Z_hi) + m
          = (m + 1) * (D - 1) * W2 + (m + 1) * (D - 1) * X + (m + 1) * (D - 1) * c +
            (m + 1) * Bonus + m + (m + 1) * (Z_lo + Z_hi) := by ring
        _ = ((m - 1) * 2 + 2 * (D - m) + (m - 1) * (D - 1)) * W2 +
            ((m - 1) + 2 * (D - m) + (m - 1) * D) * X +
            ((m - 1) + 2 * (D - 1 - m) + ((m - 1) * D + 2)) * c +
            (m + 1) * Bonus + m + (m + 1) * (Z_lo + Z_hi) := by rw [hw2', hx', hc']
        _ = ((m - 1) * (2 * W2 + c + X) + 2 * (D - m) * (W2 + X) + 2 * ((D - 1 - m) * c) +
             ((m - 1) * D + 2) * c + (m - 1) * (D - 1) * W2 + (m - 1) * D * X + (m + 1) * Bonus + m) +
            (m + 1) * (Z_lo + Z_hi) := by ring
    have hexp : (m - 1) * (2 * W2 + nK2 + B2 + w + 1 + c + X + b) +
        2 * (D - m) * (W2 + X) + 2 * ((D - 1 - m) * c + B_hi) =
        ((m - 1) * (2 * W2 + c + X) + 2 * (D - m) * (W2 + X) + 2 * ((D - 1 - m) * c)) +
        ((m - 1) * (w + 1 + b + nK2 + B2) + 2 * B_hi) := by ring
    have hfin : (m + 1) * SumY ≤ (m + 1) * ((D - 1) * (W2 + X + c) + Bonus + Z_lo + Z_hi) + m := by omega
    have hdiv : SumY ≤ ((m + 1) * ((D - 1) * (W2 + X + c) + Bonus + Z_lo + Z_hi) + m) / (m + 1) :=
      (Nat.le_div_iff_mul_le (by omega : 0 < m + 1)).mpr (by rw [mul_comm]; exact hfin)
    have hdiv_eq : ((m + 1) * ((D - 1) * (W2 + X + c) + Bonus + Z_lo + Z_hi) + m) / (m + 1) =
        (D - 1) * (W2 + X + c) + Bonus + Z_lo + Z_hi := by
      rw [Nat.mul_add_div (by omega : 0 < m + 1), Nat.div_eq_of_lt (by omega : m < m + 1), add_zero]
    omega
  clear hSumY hcoeff_W2 hcoeff_X hcoeff_c SumY Z_lo Z_hi
  have hc_def : c + s = w + 1 := by omega
  by_cases hD5eq : D = 5
  · subst hD5eq
    have hb1 : b = 1 := by omega
    subst hb1
    have hm_eq : m = 2 := by omega
    rw [hm_eq]
    have hUK2 := hUK2_5 rfl
    have hB2_le : B2 ≤ nK2 := by simpa using hB2
    have hBhi1 : 2 * B_hi ≤ 2 := by simpa using hBhi
    rcases hdD_cap with hs_le_U | hcap
    · linarith
    · by_cases hX_ge : s - 1 - Ustar ≤ X
      · have hmin : min X (s - 1 - Ustar) = s - 1 - Ustar := Nat.min_eq_right hX_ge
        rw [hmin] at hcap
        have hcap' : W2 + s ≤ dD + Ustar + 1 + capK2 := by omega
        have hW2c : (W2 - capK2) + capK2 = W2 := Nat.sub_add_cancel hcapK2_le
        linarith
      · have hmin : min X (s - 1 - Ustar) = X := Nat.min_eq_left (by omega)
        rw [hmin] at hcap
        have hcap' : W2 + X ≤ dD + capK2 := by omega
        have hW2c : (W2 - capK2) + capK2 = W2 := Nat.sub_add_cancel hcapK2_le
        linarith
  · have hD6 : 6 ≤ D := by omega
    have hUK2 := hUK2_6 hD6
    have hm3 : 3 ≤ m := by omega
    by_cases hD6eq : D = 6
    · subst hD6eq
      have hb0 : b = 0 := by omega
      subst hb0
      have hm_eq : m = 3 := by omega
      rw [hm_eq]
      have hB2_0 : B2 = 0 := hB2_6 rfl
      subst hB2_0
      have hBhi0 : B_hi = 0 := by simpa using hBhi
      rcases hdD_cap with hs_le_U | hcap
      · linarith
      · by_cases hX_ge : s - 1 - Ustar ≤ X
        · have hmin : min X (s - 1 - Ustar) = s - 1 - Ustar := Nat.min_eq_right hX_ge
          rw [hmin] at hcap
          have hcap' : W2 + s ≤ dD + Ustar + 1 + capK2 := by omega
          linarith
        · have hmin : min X (s - 1 - Ustar) = X := Nat.min_eq_left (by omega)
          rw [hmin] at hcap
          have hcap' : W2 + X ≤ dD + capK2 := by omega
          linarith
    · by_cases hD7eq : D = 7
      · subst hD7eq
        have hb1 : b = 1 := by omega
        subst hb1
        have hm_eq : m = 3 := by omega
        rw [hm_eq]
        have hB2_le : B2 ≤ 2 * nK2 := by simpa using hB2
        have hBhi1 : 2 * B_hi ≤ 2 := by simpa using hBhi
        rcases hdD_cap with hs_le_U | hcap
        · linarith
        · by_cases hX_ge : s - 1 - Ustar ≤ X
          · have hmin : min X (s - 1 - Ustar) = s - 1 - Ustar := Nat.min_eq_right hX_ge
            rw [hmin] at hcap
            have hcap' : W2 + s ≤ dD + Ustar + 1 + capK2 := by omega
            linarith
          · have hmin : min X (s - 1 - Ustar) = X := Nat.min_eq_left (by omega)
            rw [hmin] at hcap
            have hcap' : W2 + X ≤ dD + capK2 := by omega
            linarith
      · by_cases hD8eq : D = 8
        · subst hD8eq
          have hb2 : b ≤ 2 := by omega
          have hm_eq : m = 4 := by omega
          rw [hm_eq]
          have hB2_le : B2 ≤ 2 * nK2 := by simpa using hB2
          have hBhi_le : 2 * B_hi ≤ 6 := le_trans hBhi (Nat.mul_le_mul (show b + 1 ≤ 3 by omega) (show b ≤ 2 by omega))
          rcases hdD_cap with hs_le_U | hcap
          · linarith
          · by_cases hX_ge : s - 1 - Ustar ≤ X
            · have hmin : min X (s - 1 - Ustar) = s - 1 - Ustar := Nat.min_eq_right hX_ge
              rw [hmin] at hcap
              have hcap' : W2 + s ≤ dD + Ustar + 1 + capK2 := by omega
              linarith
            · have hmin : min X (s - 1 - Ustar) = X := Nat.min_eq_left (by omega)
              rw [hmin] at hcap
              have hcap' : W2 + X ≤ dD + capK2 := by omega
              linarith
        · have hD9 : 9 ≤ D := by omega
          have hm4 : 4 ≤ m := by omega
          have hW2_cancel : (m - 1) * (nK2 + B2) + (m - 1) * (D - 2) * UK2 ≤ (m - 1) * (D - 1) * W2 := by
            have h1 : 1000000 * ((D - 2) * UK2) ≤ 835298 * ((D - 2) * W2) + 417649 * ((D - 2) * nK2) + 50421 * ((D - 2) * B2) := by
              have hmul := Nat.mul_le_mul_left (D - 2) hUK2
              have hA : (D - 2) * (1000000 * UK2) = 1000000 * ((D - 2) * UK2) := by ring
              have hB : (D - 2) * (417649 * (2 * W2 + nK2) + 50421 * B2) =
                  835298 * ((D - 2) * W2) + 417649 * ((D - 2) * nK2) + 50421 * ((D - 2) * B2) := by ring
              linarith
            have h2 : (D - 2) * nK2 ≤ 2 * W2 :=
              le_trans (Nat.mul_le_mul_right nK2 (by omega : D - 2 ≤ D)) hDnK2
            have h3 : 3 * B2 ≤ D * nK2 :=
              calc 3 * B2 ≤ 3 * ((D - 1) / 3 * nK2) := Nat.mul_le_mul_left 3 hB2
                _ = 3 * ((D - 1) / 3) * nK2 := by ring
                _ ≤ D * nK2 := Nat.mul_le_mul_right nK2 (by omega)
            have h4 : 3 * B2 ≤ 2 * W2 := by omega
            have h4' : 3 * ((D - 2) * B2) ≤ 2 * ((D - 2) * W2) :=
              calc 3 * ((D - 2) * B2) = (D - 2) * (3 * B2) := by ring
                _ ≤ (D - 2) * (2 * W2) := Nat.mul_le_mul_left (D - 2) h4
                _ = 2 * ((D - 2) * W2) := by ring
            have h7W : 7 * W2 ≤ (D - 2) * W2 := Nat.mul_le_mul_right W2 (by omega)
            have hDw : (D - 1) * W2 = (D - 2) * W2 + W2 := by
              conv_lhs => rw [show D - 1 = (D - 2) + 1 by omega, Nat.add_mul, one_mul]
            have h5 : (D - 2) * UK2 + nK2 + B2 ≤ (D - 1) * W2 := by linarith
            have h6 := Nat.mul_le_mul_left (m - 1) h5
            have hA : (m - 1) * ((D - 2) * UK2 + nK2 + B2) = (m - 1) * (nK2 + B2) + (m - 1) * (D - 2) * UK2 := by ring
            have hB : (m - 1) * ((D - 1) * W2) = (m - 1) * (D - 1) * W2 := by ring
            linarith
          have hdom_mul : (m - 1) * (D - 2) * s ≤
              (m - 1) * (D - 2) * Ustar + (m - 1) * (D - 2) * UK2 + (m - 1) * (D - 2) * X := by
            have := Nat.mul_le_mul_left ((m - 1) * (D - 2)) hdom_fail
            linarith
          have hc_ge : (m - 1) * (D - 2) * (w + 1 - Ustar) ≤
              ((m - 1) * D + 2) * c + (m - 1) * (D - 2) * UK2 + (m - 1) * (D - 2) * X := by
            have h1 : (m - 1) * (D - 2) ≤ (m - 1) * D + 2 :=
              le_trans (Nat.mul_le_mul_left (m - 1) (by omega : D - 2 ≤ D)) (Nat.le_add_right _ 2)
            have h2 : (m - 1) * (D - 2) * c ≤ ((m - 1) * D + 2) * c := Nat.mul_le_mul_right c h1
            have h3 : (m - 1) * (D - 2) * (w + 1) = (m - 1) * (D - 2) * c + (m - 1) * (D - 2) * s := by
              rw [← Nat.mul_add]; congr 1; omega
            by_cases hUw : Ustar ≤ w + 1
            · have : (m - 1) * (D - 2) * (w + 1 - Ustar) + (m - 1) * (D - 2) * Ustar =
                  (m - 1) * (D - 2) * (w + 1) := by
                rw [← Nat.mul_add, Nat.sub_add_cancel hUw]
              omega
            · have : w + 1 - Ustar = 0 := by omega
              rw [this, mul_zero]; exact Nat.zero_le _
          have hX_ge : (m - 1) * (D - 2) * X ≤ (m - 1) * D * X :=
            Nat.mul_le_mul_right X (Nat.mul_le_mul_left (m - 1) (by omega))
          suffices hcore : (m - 1) * (w + 1 + b) + 2 * B_hi ≤
              (m - 1) * (D - 2) * (w + 1 - Ustar) + (m + 1) * Bonus + m by
            have hdist : (m - 1) * (w + 1 + b + nK2 + B2) = (m - 1) * (w + 1 + b) + (m - 1) * (nK2 + B2) := by ring
            omega
          have hBonus1 : 1 ≤ Bonus := by omega
          clear hW2_cancel hdom_mul hc_ge hX_ge hUK2 hUK2_5 hUK2_6 hDnK2 hB2 hB2_6 hnB hBonus hcapK2_le hcapK2_D hdom_fail hdD_le hdD_cap W2 nK2 B2 dD UK2 capK2 X
          have hUw_le : Ustar ≤ w := by omega
          have hcU : 164702 * w + 582351 ≤ 1000000 * (w + 1 - Ustar) + 50421 * b := by omega
          exact fitBdry_yD_zero_D9_core hD9 h3b hD2w hBonus1 hBhi hcU

end Erdos561
