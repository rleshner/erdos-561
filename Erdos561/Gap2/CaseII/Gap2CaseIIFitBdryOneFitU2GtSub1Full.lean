module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOneFitU2GtSub1

public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

private lemma s11_no_sub_f {w_star b_star x2 y2 tau11 : ℕ}
    (hx2_le : x2 ≤ 2 * w_star + 1)
    (hS11 : x2 ≤ tau11 ∨ 3 * y2 ≤ (2 * w_star + 1 - (x2 - 1 - tau11)) + (b_star - (x2 - 1 - tau11))) :
    x2 ≤ tau11 + 1 ∨
    (tau11 + 2 ≤ x2 ∧ 3 * y2 + 2 * x2 ≤ 2 * w_star + b_star + 3 + 2 * tau11) ∨
    (b_star + tau11 + 2 ≤ x2 ∧ 3 * y2 + x2 ≤ 2 * w_star + 2 + tau11) := by
  by_cases h1 : x2 ≤ tau11 + 1
  · exact Or.inl h1
  · rcases hS11 with hle | hy
    · exact Or.inl (by omega)
    · by_cases h2 : x2 ≤ b_star + tau11 + 1
      · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inr ⟨by omega, by omega⟩)

private lemma nat_sub1_ge {a b : ℕ} (ha : 1 ≤ a) (h : b < 2 * (a - 1)) : b + 2 < 2 * a := by omega
private lemma nat_two_sub1_le {a c : ℕ} (ha : 1 ≤ a) (h : 2 * (a - 1) ≤ c) : 2 * a ≤ c + 2 := by omega
private lemma nat_sub1_le_add {s z2 : ℕ} (h : s - 1 ≤ z2) : s ≤ z2 + 1 := by omega
private lemma nat_sub1_acc1 {s t y2 z2 S4 ktri w_star e0 : ℕ}
    (hs : 1 ≤ s) (hsZ : s - 1 ≤ z2)
    (h : 2 * (s + t - 1) + (y2 - (z2 - (s - 1))) + S4 + 2 * ktri ≤ 2 * w_star + 1 + 2 * (e0 + z2)) :
    2 * (s + t) + y2 + s + S4 + 2 * ktri ≤ 2 * w_star + 4 + 2 * e0 + 3 * z2 ∧
    2 * (s + t) + S4 + 2 * ktri ≤ 2 * w_star + 3 + 2 * e0 + 2 * z2 := by omega
private lemma nat_sub1_acc3 {s t y2 z2 S4 ktri w_star e0 : ℕ}
    (hs : 1 ≤ s) (hsZ : s - 1 ≤ z2)
    (h : s + t - 1 + 2 * (y2 - (z2 - (s - 1))) + S4 + ktri ≤ 2 * w_star + 1 + e0 + z2) :
    s + t + 2 * y2 + 2 * s + S4 + ktri ≤ 2 * w_star + 4 + e0 + 3 * z2 ∧
    s + t + S4 + ktri ≤ 2 * w_star + 2 + e0 + z2 := by omega
private lemma nat_sub1_acc3_lt {s t y2 z2 S4 ktri w_star e0 : ℕ}
    (hs : 1 ≤ s)
    (h : s + t - 1 + 2 * y2 + S4 + ktri ≤ 2 * w_star + 1 + e0 + z2) :
    s + t + 2 * y2 + S4 + ktri ≤ 2 * w_star + 2 + e0 + z2 := by omega
private lemma nat_sub_add_le {a b c d : ℕ} (h : a + (b - c) ≤ d) : a + b ≤ d + c := by omega
private lemma nat_acc1_y3 {s t y2 y3 z2 z3 S4 ktri w_star e0 : ℕ}
    (hs : 1 ≤ s) (hsZ : s - 1 ≤ z2)
    (h : 2 * (s + t - 1) + (y2 - (z2 - (s - 1))) + (y3 - z3) + S4 + 2 * ktri ≤ 2 * w_star + 1 + 2 * (e0 + z2)) :
    2 * (s + t) + y2 + s + y3 + S4 + 2 * ktri ≤ 2 * w_star + 4 + 2 * e0 + 3 * z2 + z3 ∧
    2 * (s + t) + y3 + S4 + 2 * ktri ≤ 2 * w_star + 3 + 2 * e0 + 2 * z2 + z3 := by
  have h' : 2 * (s + t - 1) + (y2 - (z2 - (s - 1))) + ((y3 - z3) + S4) + 2 * ktri ≤
      2 * w_star + 1 + 2 * (e0 + z2) := by linarith only [h]
  obtain ⟨ha, hb⟩ := nat_sub1_acc1 hs hsZ h'
  have ha' : (2 * (s + t) + y2 + s + S4 + 2 * ktri) + (y3 - z3) ≤ 2 * w_star + 4 + 2 * e0 + 3 * z2 := by
    linarith only [ha]
  have hb' : (2 * (s + t) + S4 + 2 * ktri) + (y3 - z3) ≤ 2 * w_star + 3 + 2 * e0 + 2 * z2 := by
    linarith only [hb]
  have ha'' := nat_sub_add_le ha'
  have hb'' := nat_sub_add_le hb'
  exact ⟨by linarith only [ha''], by linarith only [hb'']⟩
private lemma nat_acc3_y3 {s t y2 y3 z2 z3 S4 ktri w_star e0 : ℕ}
    (hs : 1 ≤ s) (hsZ : s - 1 ≤ z2)
    (h : s + t - 1 + 2 * (y2 - (z2 - (s - 1))) + (y3 - z3) + S4 + ktri ≤ 2 * w_star + 1 + e0 + z2) :
    s + t + 2 * y2 + 2 * s + y3 + S4 + ktri ≤ 2 * w_star + 4 + e0 + 3 * z2 + z3 ∧
    s + t + y3 + S4 + ktri ≤ 2 * w_star + 2 + e0 + z2 + z3 := by
  have h' : s + t - 1 + 2 * (y2 - (z2 - (s - 1))) + ((y3 - z3) + S4) + ktri ≤
      2 * w_star + 1 + e0 + z2 := by linarith only [h]
  obtain ⟨ha, hb⟩ := nat_sub1_acc3 hs hsZ h'
  have ha' : (s + t + 2 * y2 + 2 * s + S4 + ktri) + (y3 - z3) ≤ 2 * w_star + 4 + e0 + 3 * z2 := by
    linarith only [ha]
  have hb' : (s + t + S4 + ktri) + (y3 - z3) ≤ 2 * w_star + 2 + e0 + z2 := by
    linarith only [hb]
  have ha'' := nat_sub_add_le ha'
  have hb'' := nat_sub_add_le hb'
  exact ⟨by linarith only [ha''], by linarith only [hb'']⟩

/-- Arithmetic core for `M_2 \ {3} ≠ ∅` (`hf2_ss`, `b* < 2*(s-1)`):
`f 2 + f 3 + ∑_{M_2 \ {3}} f(h) ≤ 3 * y₂ - 2 * w* - 3`, `s + x₂ + x₃ ≤ w*`, `w* + 2 ≤ x₃ + y₂`, `x₃ ≤ x₂`. -/
lemma sub1_M2_ge2_arith
    (w_star b_star s t x2 x3 y2 B e0 z2 z3 tau11 Etri ktri S4 Z4 Y4 T4c : ℕ)
    (h3b : 3 * b_star ≤ 2 * w_star) (hB2 : 2 ≤ B)
    (hx2_le_s : x2 ≤ s) (hx3_le_x2 : x3 ≤ x2) (hs_Ea : s + x2 + x3 ≤ w_star)
    (hb_lt : b_star < 2 * (s - 1))
    (hy2_q2 : 3 * y2 ≤ 2 * w_star + 1 + b_star)
    (hx3_y2 : w_star + 2 ≤ x3 + y2)
    (hY4_le : Y4 ≤ S4 + Z4)
    (hT4 : (Y4 = 0 ∧ S4 = 0 ∧ Z4 = 0) ∨
      (5 * Y4 ≤ 2 * w_star + 1 + b_star ∧ T4c + s = w_star + 1) ∨
      2 * w_star + 2 ≤ T4c + 2 * s)
    (hS11 : x2 ≤ tau11 ∨ 3 * y2 ≤ (2 * w_star + 1 - (x2 - 1 - tau11)) + (b_star - (x2 - 1 - tau11)))
    (h2tau : 2 * tau11 ≤ z2 + z3 + Etri)
    (hktri_or : ktri = Etri ∨ 2 * (s - 1) ≤ 2 * ktri + 2 * z3 + b_star)
    (hx2_le_z2 : x2 ≤ z2)
    (hacc1 : 2 * (s + t - 1) + (y2 - (z2 - min (s - 1) z2)) + S4 + 2 * ktri ≤ 2 * w_star + 1 + 2 * (e0 + z2))
    (hacc3 : s + t - 1 + 2 * (y2 - (z2 - min (s - 1) z2)) + S4 + ktri ≤ 2 * w_star + 1 + e0 + z2)
    (hf : e0 + 2 * z2 + z3 + Z4 + B + 3 * w_star + 3 + T4c < (s + t - 1) + 3 * y2 + Y4) :
    False := by
  have hs_pos : 1 ≤ s := by linarith only [hx3_y2, hy2_q2, h3b, hx3_le_x2, hx2_le_s]
  have hb_lt' : b_star + 2 < 2 * s := nat_sub1_ge hs_pos hb_lt
  have hktri_or' : ktri = Etri ∨ 2 * s ≤ 2 * ktri + 2 * z3 + b_star + 2 :=
    hktri_or.imp id (nat_two_sub1_le hs_pos)
  have hf' : e0 + 2 * z2 + z3 + Z4 + B + 3 * w_star + 4 + T4c < (s + t) + 3 * y2 + Y4 := by
    have : s + t - 1 + 1 = s + t := Nat.sub_add_cancel (by linarith only [hs_pos])
    linarith only [hf, this]
  have hS11' := s11_no_sub_f (by linarith only [hs_Ea]) hS11
  by_cases hsZ : s - 1 ≤ z2
  · rw [min_eq_left hsZ] at hacc1 hacc3
    obtain ⟨h1a, h1b⟩ := nat_sub1_acc1 hs_pos hsZ hacc1
    obtain ⟨h3a, h3b'⟩ := nat_sub1_acc3 hs_pos hsZ hacc3
    have hz_ge : s ≤ z2 + 1 := nat_sub1_le_add hsZ
    rcases hT4 with ⟨rfl, rfl, rfl⟩ | ⟨hY4_q4, hTc1⟩ | hTc2
    · rcases hS11' with hle_tau | ⟨_, hy2_1⟩ | ⟨_, hy2_2⟩
      · rcases hktri_or' with rfl | hktri_b
        · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hs_Ea, hb_lt', hy2_q2, hx3_y2,
            hle_tau, h2tau, hx2_le_z2, h1a, h1b, h3a, h3b', hz_ge, hf']
        · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hs_Ea, hb_lt', hy2_q2, hx3_y2,
            hle_tau, h2tau, hktri_b, hx2_le_z2, h1a, h1b, h3a, h3b', hz_ge, hf']
      · rcases hktri_or' with rfl | hktri_b
        · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hs_Ea, hb_lt', hy2_q2, hx3_y2,
            hy2_1, h2tau, hx2_le_z2, h1a, h1b, h3a, h3b', hz_ge, hf']
        · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hs_Ea, hb_lt', hy2_q2, hx3_y2,
            hy2_1, h2tau, hktri_b, hx2_le_z2, h1a, h1b, h3a, h3b', hz_ge, hf']
      · rcases hktri_or' with rfl | hktri_b
        · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hs_Ea, hb_lt', hy2_q2, hx3_y2,
            hy2_2, h2tau, hx2_le_z2, h1a, h1b, h3a, h3b', hz_ge, hf']
        · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hs_Ea, hb_lt', hy2_q2, hx3_y2,
            hy2_2, h2tau, hktri_b, hx2_le_z2, h1a, h1b, h3a, h3b', hz_ge, hf']
    · rcases hS11' with hle_tau | ⟨_, hy2_1⟩ | ⟨_, hy2_2⟩
      · rcases hktri_or' with rfl | hktri_b
        · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hs_Ea, hb_lt', hy2_q2, hx3_y2, hY4_le, hY4_q4, hTc1,
            hle_tau, h2tau, hx2_le_z2, h1a, h1b, h3a, h3b', hz_ge, hf']
        · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hs_Ea, hb_lt', hy2_q2, hx3_y2, hY4_le, hY4_q4, hTc1,
            hle_tau, h2tau, hktri_b, hx2_le_z2, h1a, h1b, h3a, h3b', hz_ge, hf']
      · rcases hktri_or' with rfl | hktri_b
        · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hs_Ea, hb_lt', hy2_q2, hx3_y2, hY4_le, hY4_q4, hTc1,
            hy2_1, h2tau, hx2_le_z2, h1a, h1b, h3a, h3b', hz_ge, hf']
        · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hs_Ea, hb_lt', hy2_q2, hx3_y2, hY4_le, hY4_q4, hTc1,
            hy2_1, h2tau, hktri_b, hx2_le_z2, h1a, h1b, h3a, h3b', hz_ge, hf']
      · rcases hktri_or' with rfl | hktri_b
        · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hs_Ea, hb_lt', hy2_q2, hx3_y2, hY4_le, hY4_q4, hTc1,
            hy2_2, h2tau, hx2_le_z2, h1a, h1b, h3a, h3b', hz_ge, hf']
        · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hs_Ea, hb_lt', hy2_q2, hx3_y2, hY4_le, hY4_q4, hTc1,
            hy2_2, h2tau, hktri_b, hx2_le_z2, h1a, h1b, h3a, h3b', hz_ge, hf']
    · linarith only [h3b, hB2, hx3_le_x2, hs_Ea, hy2_q2, hx3_y2, hY4_le, hTc2, h3a, h3b', hz_ge, hf']
  · have hmin : min (s - 1) z2 = z2 := min_eq_right (le_of_not_ge hsZ)
    rw [hmin, Nat.sub_self, Nat.sub_zero] at hacc3
    have h3 := nat_sub1_acc3_lt hs_pos hacc3
    linarith only [h3b, hB2, hx3_le_x2, hs_Ea, hy2_q2, hx3_y2, hY4_le, hx2_le_z2, h3, hf']

/-- Arithmetic core for `M_ge3 ≠ ∅` (`w* + 2 ≤ x₂ + y₃`, forcing `b* < 2 * x₂`). -/
lemma sub1_Mge3_arith
    (w_star b_star s t x2 y2 y3 y4 B e0 z2 z3 tau11 Etri ktri S4 Z4 Y4 T4c f2 f3 f4 f5 : ℕ)
    (h3b : 3 * b_star ≤ 2 * w_star) (hB2 : 2 ≤ B)
    (hx2_pos : 1 ≤ x2) (hx2_le_s : x2 ≤ s) (hsEa : s + x2 ≤ w_star)
    (ht_gt : w_star + 1 ≤ t) (hb_lt : b_star < 2 * (s - 1))
    (hy2_q2 : 3 * y2 ≤ 2 * w_star + 1 + b_star)
    (hy3_q3 : 4 * y3 ≤ 2 * w_star + 1 + b_star)
    (hy4_q4 : 5 * y4 ≤ 2 * w_star + 1 + b_star)
    (hw_x2y3 : w_star + 2 ≤ x2 + y3)
    (hY4_le : Y4 ≤ S4 + Z4)
    (hT4c_or : Y4 = 0 ∨ w_star + 1 ≤ s + T4c)
    (hS11 : x2 ≤ tau11 ∨ 3 * y2 ≤ (2 * w_star + 1 - (x2 - 1 - tau11)) + (b_star - (x2 - 1 - tau11)))
    (h2tau : 2 * tau11 ≤ z2 + z3 + Etri)
    (hktri_or : ktri = Etri ∨ 2 * (s - 1) ≤ 2 * ktri + 2 * z3 + b_star)
    (hf2_le : f2 + w_star + 1 ≤ s + y2 ∨ (f2 ≤ z2 ∧ f2 + w_star + 1 ≤ t + x2))
    (hf3_le : f3 + w_star + 1 ≤ x2 + y2)
    (hf4_uv : f4 + w_star + 1 ≤ x2 + y3) (hf4_z3 : f4 ≤ z3)
    (hf5_le : f5 = 0 ∨ f5 + w_star + 1 ≤ x2 + y4)
    (hZt3 : 2 * t + 2 * x2 + y3 + S4 ≤ 2 * w_star + 3 + 2 * z2 + z3)
    (hacc1 : 2 * (s + t - 1) + (y2 - (z2 - min (s - 1) z2)) + S4 + 2 * ktri ≤ 2 * w_star + 1 + 2 * (e0 + z2))
    (hacc3 : s + t - 1 + 2 * (y2 - (z2 - min (s - 1) z2)) + S4 + ktri ≤ 2 * w_star + 1 + e0 + z2)
    (hfe' : z2 + z3 + Z4 + B + T4c < f2 + f3 + f4 + f5 + Y4)
    (hfs' : e0 + 2 * z2 + z3 + Z4 + B + w_star + 1 + T4c < s + t + f2 + f3 + f4 + f5 + Y4) :
    False := by
  have hs_pos : 1 ≤ s := le_trans hx2_pos hx2_le_s
  have hb_lt' : b_star + 2 < 2 * s := nat_sub1_ge hs_pos hb_lt
  have hktri_or' : ktri = Etri ∨ 2 * s ≤ 2 * ktri + 2 * z3 + b_star + 2 :=
    hktri_or.imp id (nat_two_sub1_le hs_pos)
  have hS11' := s11_no_sub_f (by linarith only [hsEa]) hS11
  by_cases hsZ : s - 1 ≤ z2
  · rw [min_eq_left hsZ] at hacc1 hacc3
    obtain ⟨h1a, h1b⟩ := nat_sub1_acc1 hs_pos hsZ hacc1
    obtain ⟨h3a, h3b'⟩ := nat_sub1_acc3 hs_pos hsZ hacc3
    have hz_ge : s ≤ z2 + 1 := nat_sub1_le_add hsZ
    rcases hf2_le with hf2_ss | ⟨hf2_z, hf2_21⟩
    · rcases hf5_le with rfl | hf5''
      · rcases hT4c_or with rfl | hTc
        · rcases hS11' with hle_tau | ⟨_, hy2_1⟩ | ⟨_, hy2_2⟩
          · rcases hktri_or' with rfl | hktri_b
            · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hb_lt', hy2_q2, hy3_q3, hw_x2y3,
                hle_tau, h2tau, hf2_ss, hf3_le, hf4_uv, hf4_z3, hZt3, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
            · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hb_lt', hy2_q2, hy3_q3, hw_x2y3,
                hle_tau, h2tau, hktri_b, hf2_ss, hf3_le, hf4_uv, hf4_z3, hZt3, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
          · rcases hktri_or' with rfl | hktri_b
            · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hb_lt', hy2_q2, hy3_q3, hw_x2y3,
                hy2_1, h2tau, hf2_ss, hf3_le, hf4_uv, hf4_z3, hZt3, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
            · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hb_lt', hy2_q2, hy3_q3, hw_x2y3,
                hy2_1, h2tau, hktri_b, hf2_ss, hf3_le, hf4_uv, hf4_z3, hZt3, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
          · rcases hktri_or' with rfl | hktri_b
            · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hb_lt', hy2_q2, hy3_q3, hw_x2y3,
                hy2_2, h2tau, hf2_ss, hf3_le, hf4_uv, hf4_z3, hZt3, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
            · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hb_lt', hy2_q2, hy3_q3, hw_x2y3,
                hy2_2, h2tau, hktri_b, hf2_ss, hf3_le, hf4_uv, hf4_z3, hZt3, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
        · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hw_x2y3, hY4_le, hTc,
            hf2_ss, hf3_le, hf4_uv, hf4_z3, hZt3, h3a, h3b', hfe', hfs']
      · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hy4_q4, hw_x2y3, hY4_le,
          hf2_ss, hf3_le, hf4_uv, hf4_z3, hf5'', hZt3, h3a, h3b', hfe', hfs']
    · rcases hf5_le with rfl | hf5''
      · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hw_x2y3, hY4_le,
          hf2_z, hf2_21, hf3_le, hf4_uv, hf4_z3, hZt3, h3a, h3b', hfe', hfs']
      · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hy4_q4, hw_x2y3, hY4_le,
          hf2_z, hf2_21, hf3_le, hf4_uv, hf4_z3, hf5'', hZt3, h3a, h3b', hfe', hfs']
  · have hmin : min (s - 1) z2 = z2 := min_eq_right (le_of_not_ge hsZ)
    rw [hmin, Nat.sub_self, Nat.sub_zero] at hacc3
    have h3 := nat_sub1_acc3_lt hs_pos hacc3
    rcases hf2_le with hf2_ss | ⟨hf2_z, hf2_21⟩
    · rcases hf5_le with rfl | hf5''
      · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hw_x2y3, hY4_le,
          hf2_ss, hf3_le, hf4_uv, hf4_z3, hZt3, h3, hfe', hfs']
      · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hy4_q4, hw_x2y3, hY4_le,
          hf2_ss, hf3_le, hf4_uv, hf4_z3, hf5'', hZt3, h3, hfe', hfs']
    · rcases hf5_le with rfl | hf5''
      · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hw_x2y3, hY4_le,
          hf2_z, hf2_21, hf3_le, hf4_uv, hf4_z3, hZt3, h3, hfe', hfs']
      · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hy4_q4, hw_x2y3, hY4_le,
          hf2_z, hf2_21, hf3_le, hf4_uv, hf4_z3, hf5'', hZt3, h3, hfe', hfs']

private lemma nat_Z_unif_split {t w_star x2 y3 z3 S4 z2 b_star : ℕ}
    (ht_gt : w_star + 1 ≤ t) (hx2_pos : 1 ≤ x2)
    (hZ_unif : 2 * (t - w_star + x2 - 1) + (y3 - z3) + S4 ≤ 2 * z2 + 1 + (b_star - 2 * (x2 - 1))) :
    (2 * t + 2 * x2 + y3 + S4 ≤ 2 * w_star + 3 + 2 * z2 + z3) ∨
    (2 * x2 ≤ b_star + 2 ∧ 2 * t + 4 * x2 + y3 + S4 ≤ 2 * w_star + 5 + b_star + 2 * z2 + z3) := by
  by_cases hbx : 2 * (x2 - 1) ≤ b_star
  · right; exact ⟨by omega, by omega⟩
  · left; omega

/-- Arithmetic core for `¬ hf2_ss` (`IsZOCovered ctx 2`, `3 ≤ h₀`, `w* + 2 ≤ s + y₃`, `M_ge3 = ∅`, `M_2 \ {3} = ∅`). -/
lemma sub1_ZO2_m1_arith
    (w_star b_star s t x2 y2 y3 B e0 z2 z3 tau11 Etri ktri S4 Z4 Y4 T4c f2 f_mid : ℕ)
    (h3b : 3 * b_star ≤ 2 * w_star) (hB2 : 2 ≤ B)
    (hx2_pos : 1 ≤ x2) (hx2_le_s : x2 ≤ s) (hsEa : s + x2 ≤ w_star)
    (ht_gt : w_star + 1 ≤ t) (hb_lt : b_star < 2 * (s - 1))
    (hy2_q2 : 3 * y2 ≤ 2 * w_star + 1 + b_star)
    (hy3_q3 : 4 * y3 ≤ 2 * w_star + 1 + b_star)
    (hw_sy3 : w_star + 2 ≤ s + y3)
    (hY4_le : Y4 ≤ S4 + Z4)
    (hT4 : (Y4 = 0 ∧ S4 = 0 ∧ Z4 = 0) ∨
      (5 * Y4 ≤ 2 * w_star + 1 + b_star ∧ T4c + s = w_star + 1) ∨
      2 * w_star + 2 ≤ T4c + 2 * s)
    (hS11 : x2 ≤ tau11 ∨ 3 * y2 ≤ (2 * w_star + 1 - (x2 - 1 - tau11)) + (b_star - (x2 - 1 - tau11)))
    (h2tau : 2 * tau11 ≤ z2 + z3 + Etri)
    (hktri_or : ktri = Etri ∨ 2 * (s - 1) ≤ 2 * ktri + 2 * z3 + b_star)
    (hf2_z : f2 ≤ z2) (hf2_21 : f2 + w_star + 1 ≤ t + x2)
    (hfm1 : f_mid + w_star + 1 ≤ x2 + y2)
    (hZ_unif : 2 * (t - w_star + x2 - 1) + (y3 - z3) + S4 ≤ 2 * z2 + 1 + (b_star - 2 * (x2 - 1)))
    (hacc1 : 2 * (s + t - 1) + (y2 - (z2 - min (s - 1) z2)) + (y3 - z3) + S4 + 2 * ktri ≤
      2 * w_star + 1 + 2 * (e0 + z2))
    (hacc3 : s + t - 1 + 2 * (y2 - (z2 - min (s - 1) z2)) + (y3 - z3) + S4 + ktri ≤
      2 * w_star + 1 + e0 + z2)
    (hfe' : z2 + z3 + Z4 + B + T4c < f2 + f_mid + Y4)
    (hfs' : e0 + 2 * z2 + z3 + Z4 + B + w_star + 1 + T4c < s + t + f2 + f_mid + Y4) :
    False := by
  have hs_pos : 1 ≤ s := le_trans hx2_pos hx2_le_s
  have hb_lt' : b_star + 2 < 2 * s := nat_sub1_ge hs_pos hb_lt
  have hktri_or' : ktri = Etri ∨ 2 * s ≤ 2 * ktri + 2 * z3 + b_star + 2 :=
    hktri_or.imp id (nat_two_sub1_le hs_pos)
  have hS11' := s11_no_sub_f (by linarith only [hsEa]) hS11
  have hZu := nat_Z_unif_split ht_gt hx2_pos hZ_unif
  by_cases hsZ : s - 1 ≤ z2
  · rw [min_eq_left hsZ] at hacc1 hacc3
    obtain ⟨h1a, h1b⟩ := nat_acc1_y3 hs_pos hsZ hacc1
    obtain ⟨h3a, h3b'⟩ := nat_acc3_y3 hs_pos hsZ hacc3
    have hz_ge : s ≤ z2 + 1 := nat_sub1_le_add hsZ
    rcases hZu with hZu1 | ⟨h2x_b, hZu2⟩
    · rcases hT4 with ⟨rfl, rfl, rfl⟩ | ⟨hY4_q4, hTc1⟩ | hTc2
      · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hw_sy3,
          hf2_z, hf2_21, hfm1, hZu1, h1a, h1b, h3a, h3b', hfe', hfs']
      · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hw_sy3,
          hY4_le, hY4_q4, hTc1, hf2_z, hf2_21, hfm1, hZu1, h1a, h1b, h3a, h3b', hfe', hfs']
      · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hw_sy3,
          hY4_le, hTc2, hf2_z, hf2_21, hfm1, hZu1, h1a, h1b, h3a, h3b', hfe', hfs']
    · rcases hT4 with ⟨rfl, rfl, rfl⟩ | ⟨hY4_q4, hTc1⟩ | hTc2
      · rcases hS11' with hle_tau | ⟨_, hy2_1⟩ | ⟨hbx_gt, _⟩
        · rcases hktri_or' with rfl | hktri_b
          · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hb_lt', hy2_q2, hy3_q3, hw_sy3,
              hle_tau, h2tau, hf2_z, hf2_21, hfm1, hZu2, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
          · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hb_lt', hy2_q2, hy3_q3, hw_sy3,
              hle_tau, h2tau, hktri_b, hf2_z, hf2_21, hfm1, hZu2, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
        · rcases hktri_or' with rfl | hktri_b
          · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hb_lt', hy2_q2, hy3_q3, hw_sy3,
              hy2_1, h2tau, hf2_z, hf2_21, hfm1, hZu2, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
          · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hb_lt', hy2_q2, hy3_q3, hw_sy3,
              hy2_1, h2tau, hktri_b, hf2_z, hf2_21, hfm1, hZu2, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
        · linarith only [h2x_b, hbx_gt]
      · rcases hS11' with hle_tau | ⟨_, hy2_1⟩ | ⟨hbx_gt, _⟩
        · rcases hktri_or' with rfl | hktri_b
          · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hb_lt', hy2_q2, hy3_q3, hw_sy3,
              hY4_le, hY4_q4, hTc1, hle_tau, h2tau, hf2_z, hf2_21, hfm1, hZu2, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
          · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hb_lt', hy2_q2, hy3_q3, hw_sy3,
              hY4_le, hY4_q4, hTc1, hle_tau, h2tau, hktri_b, hf2_z, hf2_21, hfm1, hZu2, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
        · rcases hktri_or' with rfl | hktri_b
          · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hb_lt', hy2_q2, hy3_q3, hw_sy3,
              hY4_le, hY4_q4, hTc1, hy2_1, h2tau, hf2_z, hf2_21, hfm1, hZu2, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
          · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hb_lt', hy2_q2, hy3_q3, hw_sy3,
              hY4_le, hY4_q4, hTc1, hy2_1, h2tau, hktri_b, hf2_z, hf2_21, hfm1, hZu2, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
        · linarith only [h2x_b, hbx_gt]
      · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hw_sy3,
          hY4_le, hTc2, hf2_z, hf2_21, hfm1, hZu2, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
  · have hmin : min (s - 1) z2 = z2 := min_eq_right (le_of_not_ge hsZ)
    rw [hmin, Nat.sub_self, Nat.sub_zero] at hacc3
    have h3' : s + t - 1 + 2 * y2 + ((y3 - z3) + S4) + ktri ≤ 2 * w_star + 1 + e0 + z2 := by
      linarith only [hacc3]
    have h3 := nat_sub1_acc3_lt hs_pos h3'
    have h3a' : (s + t + 2 * y2 + S4 + ktri) + (y3 - z3) ≤ 2 * w_star + 2 + e0 + z2 := by linarith only [h3]
    have h3y := nat_sub_add_le h3a'
    linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hw_sy3,
      hY4_le, hf2_z, hf2_21, hfm1, h3y, hfe', hfs']

/-- Arithmetic core for `¬ hf2_ss` (`IsZOCovered ctx 2`, `3 ≤ h₀`, `w* + 2 ≤ s + y₃`, `M_ge3 = ∅`, `M_2 \ {3} ≠ ∅`),
using the direct `E_a`-sum bound `f_mid + s + w* + 2 ≤ 2 * y₂` (keeping `z3` on the LHS). -/
lemma sub1_ZO2_m2_arith
    (w_star b_star s t x2 x3 y2 y3 B e0 z2 z3 tau11 Etri ktri S4 Z4 Y4 T4c f2 f_mid : ℕ)
    (h3b : 3 * b_star ≤ 2 * w_star) (hB2 : 2 ≤ B)
    (hx2_pos : 1 ≤ x2) (hx2_le_s : x2 ≤ s) (hx3_le_x2 : x3 ≤ x2) (hsEa : s + x2 + x3 ≤ w_star)
    (ht_gt : w_star + 1 ≤ t) (hb_lt : b_star < 2 * (s - 1))
    (hy2_q2 : 3 * y2 ≤ 2 * w_star + 1 + b_star)
    (hy3_q3 : 4 * y3 ≤ 2 * w_star + 1 + b_star)
    (hw_sy3 : w_star + 2 ≤ s + y3) (hw_x3y2 : w_star + 2 ≤ x3 + y2)
    (hY4_le : Y4 ≤ S4 + Z4)
    (hT4 : (Y4 = 0 ∧ S4 = 0 ∧ Z4 = 0) ∨
      (5 * Y4 ≤ 2 * w_star + 1 + b_star ∧ T4c + s = w_star + 1) ∨
      2 * w_star + 2 ≤ T4c + 2 * s)
    (hS11 : x2 ≤ tau11 ∨ 3 * y2 ≤ (2 * w_star + 1 - (x2 - 1 - tau11)) + (b_star - (x2 - 1 - tau11)))
    (h2tau : 2 * tau11 ≤ z2 + z3 + Etri)
    (hktri_or : ktri = Etri ∨ 2 * (s - 1) ≤ 2 * ktri + 2 * z3 + b_star)
    (hf2_z : f2 ≤ z2) (hf2_21 : f2 + w_star + 1 ≤ t + x2)
    (hfm2 : f_mid + s + w_star + 2 ≤ 2 * y2)
    (hZ_unif : 2 * (t - w_star + x2 - 1) + (y3 - z3) + S4 ≤ 2 * z2 + 1 + (b_star - 2 * (x2 - 1)))
    (hacc1 : 2 * (s + t - 1) + (y2 - (z2 - min (s - 1) z2)) + (y3 - z3) + S4 + 2 * ktri ≤
      2 * w_star + 1 + 2 * (e0 + z2))
    (hacc3 : s + t - 1 + 2 * (y2 - (z2 - min (s - 1) z2)) + (y3 - z3) + S4 + ktri ≤
      2 * w_star + 1 + e0 + z2)
    (hfe' : z2 + z3 + Z4 + B + T4c < f2 + f_mid + Y4)
    (hfs' : e0 + 2 * z2 + z3 + Z4 + B + w_star + 1 + T4c < s + t + f2 + f_mid + Y4) :
    False := by
  have hs_pos : 1 ≤ s := le_trans hx2_pos hx2_le_s
  have hb_lt' : b_star + 2 < 2 * s := nat_sub1_ge hs_pos hb_lt
  have hktri_or' : ktri = Etri ∨ 2 * s ≤ 2 * ktri + 2 * z3 + b_star + 2 :=
    hktri_or.imp id (nat_two_sub1_le hs_pos)
  have hS11' := s11_no_sub_f (by linarith only [hsEa]) hS11
  have hZu := nat_Z_unif_split ht_gt hx2_pos hZ_unif
  by_cases hsZ : s - 1 ≤ z2
  · rw [min_eq_left hsZ] at hacc1 hacc3
    obtain ⟨h1a, h1b⟩ := nat_acc1_y3 hs_pos hsZ hacc1
    obtain ⟨h3a, h3b'⟩ := nat_acc3_y3 hs_pos hsZ hacc3
    have hz_ge : s ≤ z2 + 1 := nat_sub1_le_add hsZ
    rcases hZu with hZu1 | ⟨h2x_b, hZu2⟩
    · rcases hT4 with ⟨rfl, rfl, rfl⟩ | ⟨hY4_q4, hTc1⟩ | hTc2
      · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hsEa, ht_gt, hy2_q2, hy3_q3, hw_sy3, hw_x3y2,
          hf2_z, hf2_21, hfm2, hZu1, h1a, h1b, h3a, h3b', hfe', hfs']
      · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hsEa, ht_gt, hy2_q2, hy3_q3, hw_sy3, hw_x3y2,
          hY4_le, hY4_q4, hTc1, hf2_z, hf2_21, hfm2, hZu1, h1a, h1b, h3a, h3b', hfe', hfs']
      · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hsEa, ht_gt, hy2_q2, hy3_q3, hw_sy3, hw_x3y2,
          hY4_le, hTc2, hf2_z, hf2_21, hfm2, hZu1, h1a, h1b, h3a, h3b', hfe', hfs']
    · rcases hT4 with ⟨rfl, rfl, rfl⟩ | ⟨hY4_q4, hTc1⟩ | hTc2
      · rcases hS11' with hle_tau | ⟨_, hy2_1⟩ | ⟨hbx_gt, _⟩
        · rcases hktri_or' with rfl | hktri_b
          · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hsEa, ht_gt, hb_lt', hy2_q2, hy3_q3, hw_sy3, hw_x3y2,
              h2x_b, hle_tau, h2tau, hf2_z, hf2_21, hfm2, hZu2, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
          · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hsEa, ht_gt, hb_lt', hy2_q2, hy3_q3, hw_sy3, hw_x3y2,
              h2x_b, hle_tau, h2tau, hktri_b, hf2_z, hf2_21, hfm2, hZu2, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
        · rcases hktri_or' with rfl | hktri_b
          · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hsEa, ht_gt, hb_lt', hy2_q2, hy3_q3, hw_sy3, hw_x3y2,
              h2x_b, hy2_1, h2tau, hf2_z, hf2_21, hfm2, hZu2, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
          · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hsEa, ht_gt, hb_lt', hy2_q2, hy3_q3, hw_sy3, hw_x3y2,
              h2x_b, hy2_1, h2tau, hktri_b, hf2_z, hf2_21, hfm2, hZu2, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
        · linarith only [h2x_b, hbx_gt]
      · rcases hS11' with hle_tau | ⟨_, hy2_1⟩ | ⟨hbx_gt, _⟩
        · rcases hktri_or' with rfl | hktri_b
          · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hsEa, ht_gt, hb_lt', hy2_q2, hy3_q3, hw_sy3, hw_x3y2,
              h2x_b, hY4_le, hY4_q4, hTc1, hle_tau, h2tau, hf2_z, hf2_21, hfm2, hZu2, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
          · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hsEa, ht_gt, hb_lt', hy2_q2, hy3_q3, hw_sy3, hw_x3y2,
              h2x_b, hY4_le, hY4_q4, hTc1, hle_tau, h2tau, hktri_b, hf2_z, hf2_21, hfm2, hZu2, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
        · rcases hktri_or' with rfl | hktri_b
          · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hsEa, ht_gt, hb_lt', hy2_q2, hy3_q3, hw_sy3, hw_x3y2,
              h2x_b, hY4_le, hY4_q4, hTc1, hy2_1, h2tau, hf2_z, hf2_21, hfm2, hZu2, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
          · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hsEa, ht_gt, hb_lt', hy2_q2, hy3_q3, hw_sy3, hw_x3y2,
              h2x_b, hY4_le, hY4_q4, hTc1, hy2_1, h2tau, hktri_b, hf2_z, hf2_21, hfm2, hZu2, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
        · linarith only [h2x_b, hbx_gt]
      · rcases hS11' with hle_tau | ⟨_, hy2_1⟩ | ⟨hbx_gt, _⟩
        · rcases hktri_or' with rfl | hktri_b
          · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hsEa, ht_gt, hb_lt', hy2_q2, hy3_q3, hw_sy3, hw_x3y2,
              h2x_b, hY4_le, hTc2, hle_tau, h2tau, hf2_z, hf2_21, hfm2, hZu2, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
          · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hsEa, ht_gt, hb_lt', hy2_q2, hy3_q3, hw_sy3, hw_x3y2,
              h2x_b, hY4_le, hTc2, hle_tau, h2tau, hktri_b, hf2_z, hf2_21, hfm2, hZu2, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
        · rcases hktri_or' with rfl | hktri_b
          · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hsEa, ht_gt, hb_lt', hy2_q2, hy3_q3, hw_sy3, hw_x3y2,
              h2x_b, hY4_le, hTc2, hy2_1, h2tau, hf2_z, hf2_21, hfm2, hZu2, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
          · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hsEa, ht_gt, hb_lt', hy2_q2, hy3_q3, hw_sy3, hw_x3y2,
              h2x_b, hY4_le, hTc2, hy2_1, h2tau, hktri_b, hf2_z, hf2_21, hfm2, hZu2, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
        · linarith only [h2x_b, hbx_gt]
  · have hmin : min (s - 1) z2 = z2 := min_eq_right (le_of_not_ge hsZ)
    rw [hmin, Nat.sub_self, Nat.sub_zero] at hacc3
    have h3' : s + t - 1 + 2 * y2 + ((y3 - z3) + S4) + ktri ≤ 2 * w_star + 1 + e0 + z2 := by
      linarith only [hacc3]
    have h3 := nat_sub1_acc3_lt hs_pos h3'
    have h3a' : (s + t + 2 * y2 + S4 + ktri) + (y3 - z3) ≤ 2 * w_star + 2 + e0 + z2 := by linarith only [h3]
    have h3y := nat_sub_add_le h3a'
    linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hsEa, ht_gt, hy2_q2, hy3_q3, hw_sy3, hw_x3y2,
      hY4_le, hf2_z, hf2_21, hfm2, h3y, hfe', hfs']

end Erdos561
