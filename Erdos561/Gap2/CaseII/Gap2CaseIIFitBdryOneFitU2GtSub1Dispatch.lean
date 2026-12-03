module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOneFitU2GtSub1Bge

public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

lemma tauAB_le_of_le_d {N : ℕ} (H : SimpleGraph (Fin N)) {α₁ α₂ β₁ β₂ : ℕ}
    (hα : α₁ ≤ α₂) (hβ : β₁ ≤ β₂) : tauAB H α₂ β₂ ≤ tauAB H α₁ β₁ := by
  obtain ⟨S, ⟨R, hR, hRdeg, hBdeg⟩, hcard⟩ := exists_min_tauAB H α₁ β₁
  rw [← hcard]
  exact Nat.sInf_le ⟨S, rfl, ⟨R, hR, fun v => le_trans (hRdeg v) hα, fun v => le_trans (hBdeg v) hβ⟩⟩

lemma nat_T4_cases {D Y4 S4 Z4 T4c w_star b_star s : ℕ} {y : ℕ → ℕ}
    (T4 : Finset ℕ) (_hT4_sub : T4 ⊆ Finset.Icc 4 D)
    (hY4_eq : Y4 = ∑ h ∈ T4, y h)
    (hy4_q4 : 5 * y 4 ≤ 2 * w_star + 1 + b_star)
    (hy_ant : ∀ h ∈ T4, y h ≤ y 4)
    (hT4c_eq : T4c = T4.card * (w_star + 1 - s))
    (hs_le : s ≤ w_star)
    (hS4_0 : T4 = ∅ → S4 = 0 ∧ Z4 = 0) :
    (Y4 = 0 ∧ S4 = 0 ∧ Z4 = 0) ∨
    (5 * Y4 ≤ 2 * w_star + 1 + b_star ∧ T4c + s = w_star + 1) ∨
    2 * w_star + 2 ≤ T4c + 2 * s := by
  by_cases h0 : T4 = ∅
  · obtain ⟨hS0, hZ0⟩ := hS4_0 h0
    rw [h0, Finset.sum_empty] at hY4_eq
    exact Or.inl ⟨hY4_eq, hS0, hZ0⟩
  · by_cases h1 : T4.card = 1
    · obtain ⟨h, rfl⟩ := Finset.card_eq_one.mp h1
      rw [Finset.sum_singleton] at hY4_eq
      rw [Finset.card_singleton, one_mul] at hT4c_eq
      have hyh := hy_ant h (Finset.mem_singleton_self h)
      exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · have hge2 : 2 ≤ T4.card := by
        have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0); omega
      have h2mul : 2 * (w_star + 1 - s) ≤ T4.card * (w_star + 1 - s) := Nat.mul_le_mul_right _ hge2
      exact Or.inr (Or.inr (by omega))

private lemma nat_sub_add_le_d {a b c d : ℕ} (h : a + (b - c) ≤ d) : a + b ≤ d + c := by omega

private lemma nat_acc1_base_d {s t y2 z2 S4 ktri w_star e0 : ℕ}
    (hs : 1 ≤ s) (hsZ : s - 1 ≤ z2)
    (h : 2 * (s + t - 1) + (y2 - (z2 - (s - 1))) + S4 + 2 * ktri ≤ 2 * w_star + 1 + 2 * (e0 + z2)) :
    2 * (s + t) + y2 + s + S4 + 2 * ktri ≤ 2 * w_star + 4 + 2 * e0 + 3 * z2 ∧
    2 * (s + t) + S4 + 2 * ktri ≤ 2 * w_star + 3 + 2 * e0 + 2 * z2 := by omega

private lemma nat_acc3_base_d {s t y2 z2 S4 ktri w_star e0 : ℕ}
    (hs : 1 ≤ s) (hsZ : s - 1 ≤ z2)
    (h : s + t - 1 + 2 * (y2 - (z2 - (s - 1))) + S4 + ktri ≤ 2 * w_star + 1 + e0 + z2) :
    s + t + 2 * y2 + 2 * s + S4 + ktri ≤ 2 * w_star + 4 + e0 + 3 * z2 ∧
    s + t + S4 + ktri ≤ 2 * w_star + 2 + e0 + z2 := by omega

private lemma nat_acc3_lt_base_d {s t y2 z2 S4 ktri w_star e0 : ℕ}
    (hs : 1 ≤ s) (h : s + t - 1 + 2 * y2 + S4 + ktri ≤ 2 * w_star + 1 + e0 + z2) :
    s + t + 2 * y2 + S4 + ktri ≤ 2 * w_star + 2 + e0 + z2 := by omega

private lemma nat_acc1_y3_d {s t y2 y3 z2 z3 S4 ktri w_star e0 : ℕ}
    (hs : 1 ≤ s) (hsZ : s - 1 ≤ z2)
    (h : 2 * (s + t - 1) + (y2 - (z2 - (s - 1))) + (y3 - z3) + S4 + 2 * ktri ≤ 2 * w_star + 1 + 2 * (e0 + z2)) :
    2 * (s + t) + y2 + s + y3 + S4 + 2 * ktri ≤ 2 * w_star + 4 + 2 * e0 + 3 * z2 + z3 ∧
    2 * (s + t) + y3 + S4 + 2 * ktri ≤ 2 * w_star + 3 + 2 * e0 + 2 * z2 + z3 ∧
    2 * (s + t) + y2 + s + S4 + 2 * ktri ≤ 2 * w_star + 4 + 2 * e0 + 3 * z2 ∧
    2 * (s + t) + S4 + 2 * ktri ≤ 2 * w_star + 3 + 2 * e0 + 2 * z2 := by
  have h' : 2 * (s + t - 1) + (y2 - (z2 - (s - 1))) + ((y3 - z3) + S4) + 2 * ktri ≤
      2 * w_star + 1 + 2 * (e0 + z2) := by linarith only [h]
  obtain ⟨ha, hb⟩ := nat_acc1_base_d hs hsZ h'
  have ha1 : (2 * (s + t) + y2 + s + S4 + 2 * ktri) + (y3 - z3) ≤ 2 * w_star + 4 + 2 * e0 + 3 * z2 := by linarith only [ha]
  have hb1 : (2 * (s + t) + S4 + 2 * ktri) + (y3 - z3) ≤ 2 * w_star + 3 + 2 * e0 + 2 * z2 := by linarith only [hb]
  have ha' := nat_sub_add_le_d ha1
  have hb' := nat_sub_add_le_d hb1
  exact ⟨by linarith only [ha'], by linarith only [hb'], by linarith only [ha], by linarith only [hb]⟩

private lemma nat_acc3_y3_d {s t y2 y3 z2 z3 S4 ktri w_star e0 : ℕ}
    (hs : 1 ≤ s) (hsZ : s - 1 ≤ z2)
    (h : s + t - 1 + 2 * (y2 - (z2 - (s - 1))) + (y3 - z3) + S4 + ktri ≤ 2 * w_star + 1 + e0 + z2) :
    s + t + 2 * y2 + 2 * s + y3 + S4 + ktri ≤ 2 * w_star + 4 + e0 + 3 * z2 + z3 ∧
    s + t + y3 + S4 + ktri ≤ 2 * w_star + 2 + e0 + z2 + z3 ∧
    s + t + 2 * y2 + 2 * s + S4 + ktri ≤ 2 * w_star + 4 + e0 + 3 * z2 ∧
    s + t + S4 + ktri ≤ 2 * w_star + 2 + e0 + z2 := by
  have h' : s + t - 1 + 2 * (y2 - (z2 - (s - 1))) + ((y3 - z3) + S4) + ktri ≤
      2 * w_star + 1 + e0 + z2 := by linarith only [h]
  obtain ⟨ha, hb⟩ := nat_acc3_base_d hs hsZ h'
  have ha1 : (s + t + 2 * y2 + 2 * s + S4 + ktri) + (y3 - z3) ≤ 2 * w_star + 4 + e0 + 3 * z2 := by linarith only [ha]
  have hb1 : (s + t + S4 + ktri) + (y3 - z3) ≤ 2 * w_star + 2 + e0 + z2 := by linarith only [hb]
  have ha' := nat_sub_add_le_d ha1
  have hb' := nat_sub_add_le_d hb1
  exact ⟨by linarith only [ha'], by linarith only [hb'], by linarith only [ha], by linarith only [hb]⟩

private lemma nat_acc3_y3_lt_d {s t y2 y3 z2 z3 S4 ktri w_star e0 : ℕ}
    (hs : 1 ≤ s)
    (h : s + t - 1 + 2 * y2 + (y3 - z3) + S4 + ktri ≤ 2 * w_star + 1 + e0 + z2) :
    s + t + 2 * y2 + y3 + S4 + ktri ≤ 2 * w_star + 2 + e0 + z2 + z3 ∧
    s + t + 2 * y2 + S4 + ktri ≤ 2 * w_star + 2 + e0 + z2 := by
  have h' : s + t - 1 + 2 * y2 + ((y3 - z3) + S4) + ktri ≤ 2 * w_star + 1 + e0 + z2 := by linarith only [h]
  have h1 := nat_acc3_lt_base_d hs h'
  have h1' : (s + t + 2 * y2 + S4 + ktri) + (y3 - z3) ≤ 2 * w_star + 2 + e0 + z2 := by linarith only [h1]
  have h2 := nat_sub_add_le_d h1'
  exact ⟨by linarith only [h2], by linarith only [h1]⟩

lemma nat_zt3_no_sub {t w_star x2 y3 z3 S4 z2 : ℕ}
    (ht : w_star + 1 ≤ t) (hx : 1 ≤ x2)
    (h : 2 * (t - w_star + x2 - 1) + (y3 - z3) + S4 ≤ 2 * z2 + 1) :
    2 * t + 2 * x2 + y3 + S4 ≤ 2 * w_star + 3 + 2 * z2 + z3 ∧
    2 * t + 2 * x2 + S4 ≤ 2 * w_star + 3 + 2 * z2 := by omega

private lemma sub1_Mge3_gen_hsZ
    (w_star b_star s t x2 x3 y2 y3 y4 B e0 z2 z3 ktri S4 Z4 Y4 T4c f2 f3 f4 f5 fM : ℕ)
    (h3b : 3 * b_star + 1 ≤ 2 * w_star) (hB2 : 2 ≤ B)
    (hx2_pos : 1 ≤ x2) (hx2_le_s : x2 ≤ s) (hsEa : s + x2 + x3 ≤ w_star)
    (ht_gt : w_star + 1 ≤ t)
    (hy2_q2 : 3 * y2 ≤ 2 * w_star + 1 + b_star)
    (hy3_q3 : 4 * y3 ≤ 2 * w_star + 1 + b_star)
    (hy4_q4 : 5 * y4 ≤ 2 * w_star + 1 + b_star)
    (hy3_le_y2 : y3 ≤ y2) (hy4_le_y3 : y4 ≤ y3)
    (hw_x2y3 : w_star + 2 ≤ x2 + y3)
    (hY4_le : Y4 ≤ S4 + Z4) (hz3_le_z2 : z3 ≤ z2)
    (hY4_T4c : 5 * Y4 ≤ 8 * T4c)
    (hT4c_or : Y4 = 0 ∨ w_star + 1 ≤ s + T4c)
    (hf2_le : f2 + w_star + 1 ≤ s + y2 ∨ (f2 ≤ z2 ∧ f2 + w_star + 1 ≤ t + x2))
    (hf3_le : f3 + w_star + 1 ≤ x2 + y2 ∨ f3 + w_star + 1 ≤ s + y3 ∨ (f3 ≤ z3 ∧ f3 + w_star + 1 ≤ x3 + t ∧ (f2 + w_star + 1 ≤ s + y2 ∨ (w_star + 2 ≤ s + y4 ∧ w_star + 1 ≤ s + T4c))))
    (hf4_uv : f4 + w_star + 1 ≤ x2 + y3) (hf4_z3 : f4 ≤ z3)
    (hf5_le : f5 = 0 ∨ f5 + w_star + 1 ≤ x2 + y4)
    (hfM_le : fM = 0 ∨ (fM + s + x2 + 1 ≤ y2 ∧ s + x2 + x3 ≤ w_star ∧ x3 ≤ x2))
    (hx3_le_x2 : x3 ≤ x2)
    (hZt3 : 2 * t + 2 * x2 + y3 + S4 ≤ 2 * w_star + 3 + 2 * z2 + z3)
    (hZt3b : 2 * t + 2 * x2 + S4 ≤ 2 * w_star + 3 + 2 * z2)
    (hsZ : s - 1 ≤ z2)
    (hacc1 : 2 * (s + t - 1) + (y2 - (z2 - (s - 1))) + (y3 - z3) + S4 + 2 * ktri ≤
      2 * w_star + 1 + 2 * (e0 + z2))
    (hacc3 : s + t - 1 + 2 * (y2 - (z2 - (s - 1))) + (y3 - z3) + S4 + ktri ≤
      2 * w_star + 1 + e0 + z2)
    (hfe' : z2 + z3 + Z4 + B + T4c < f2 + f3 + f4 + f5 + fM + Y4)
    (hfs' : e0 + 2 * z2 + z3 + Z4 + B + w_star + 1 + T4c < s + t + f2 + f3 + f4 + f5 + fM + Y4) :
    False := by
  have hs_pos : 1 ≤ s := le_trans hx2_pos hx2_le_s
  obtain ⟨h1a, h1b, h1d, h1c⟩ := nat_acc1_y3_d hs_pos hsZ hacc1
  obtain ⟨h3a, h3b', h3d, h3c⟩ := nat_acc3_y3_d hs_pos hsZ hacc3
  have hz_ge : s ≤ z2 + 1 := by omega
  rcases hf2_le with hf2_ss | ⟨hf2_z, hf2_21⟩
  · rcases hf3_le with hf3_22 | hf3_13 | ⟨hf3_z3, hf3_31, _⟩
    · rcases hf5_le with rfl | hf5''
      · rcases hfM_le with rfl | ⟨hfM', hsx3, _⟩
        · rcases hT4c_or with hY0 | hTc
          · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hw_x2y3,
              hY0, hf2_ss, hf3_22, hf4_uv, hf4_z3, hZt3, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
          · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hw_x2y3,
              hY4_le, hTc, hf2_ss, hf3_22, hf4_uv, hf4_z3, hZt3, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
        · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hw_x2y3,
            hY4_le, hf2_ss, hf3_22, hf4_uv, hf4_z3, hfM', hsx3, hZt3, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
      · rcases hfM_le with rfl | ⟨hfM', hsx3, _⟩
        · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hy4_q4, hw_x2y3,
            hY4_le, hf2_ss, hf3_22, hf4_uv, hf4_z3, hf5'', hZt3, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
        · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hy4_q4, hw_x2y3,
            hY4_le, hf2_ss, hf3_22, hf4_uv, hf4_z3, hf5'', hfM', hsx3, hZt3, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
    · rcases hf5_le with rfl | hf5''
      · rcases hfM_le with rfl | ⟨hfM', hsx3, _⟩
        · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hw_x2y3,
            hY4_le, hf2_ss, hf3_13, hf4_uv, hf4_z3, hZt3, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
        · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hw_x2y3,
            hY4_le, hf2_ss, hf3_13, hf4_uv, hf4_z3, hfM', hsx3, hZt3, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
      · rcases hfM_le with rfl | ⟨hfM', hsx3, _⟩
        · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hy4_q4, hw_x2y3,
            hY4_le, hf2_ss, hf3_13, hf4_uv, hf4_z3, hf5'', hZt3, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
        · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hy4_q4, hw_x2y3,
            hY4_le, hf2_ss, hf3_13, hf4_uv, hf4_z3, hf5'', hfM', hsx3, hZt3, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
    · rcases hf5_le with rfl | hf5''
      · rcases hfM_le with rfl | ⟨hfM', hsx3, _⟩
        · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hw_x2y3, hx3_le_x2, hz3_le_z2,
            hY4_le, hf2_ss, hf3_z3, hf3_31, hf4_uv, hf4_z3, hZt3, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
        · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hw_x2y3, hx3_le_x2, hz3_le_z2,
            hY4_le, hf2_ss, hf3_z3, hf3_31, hf4_uv, hf4_z3, hfM', hsx3, hZt3, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
      · rcases hfM_le with rfl | ⟨hfM', hsx3, _⟩
        · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hy4_q4, hw_x2y3, hx3_le_x2, hz3_le_z2,
            hY4_le, hf2_ss, hf3_z3, hf3_31, hf4_uv, hf4_z3, hf5'', hZt3, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
        · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hy4_q4, hw_x2y3, hx3_le_x2, hz3_le_z2,
            hY4_le, hf2_ss, hf3_z3, hf3_31, hf4_uv, hf4_z3, hf5'', hfM', hsx3, hZt3, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
  · rcases hf3_le with hf3_22 | hf3_13 | ⟨hf3_z3, hf3_31, hsy4_or⟩
    · rcases hf5_le with rfl | hf5''
      · rcases hfM_le with rfl | ⟨hfM', hsx3, _⟩
        · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hw_x2y3,
            hY4_le, hf2_z, hf2_21, hf3_22, hf4_uv, hf4_z3, hZt3, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
        · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hw_x2y3,
            hY4_le, hf2_z, hf2_21, hf3_22, hf4_uv, hf4_z3, hfM', hsx3, hZt3, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
      · rcases hfM_le with rfl | ⟨hfM', hsx3, _⟩
        · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hy4_q4, hw_x2y3,
            hY4_le, hf2_z, hf2_21, hf3_22, hf4_uv, hf4_z3, hf5'', hZt3, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
        · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hy4_q4, hw_x2y3,
            hY4_le, hf2_z, hf2_21, hf3_22, hf4_uv, hf4_z3, hf5'', hfM', hsx3, hZt3, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
    · rcases hf5_le with rfl | hf5''
      · rcases hfM_le with rfl | ⟨hfM', hsx3, _⟩
        · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hw_x2y3,
            hY4_le, hf2_z, hf2_21, hf3_13, hf4_uv, hf4_z3, hZt3, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
        · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hw_x2y3,
            hY4_le, hf2_z, hf2_21, hf3_13, hf4_uv, hf4_z3, hfM', hsx3, hZt3, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
      · rcases hfM_le with rfl | ⟨hfM', hsx3, _⟩
        · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hy4_q4, hw_x2y3,
            hY4_le, hf2_z, hf2_21, hf3_13, hf4_uv, hf4_z3, hf5'', hZt3, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
        · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hy4_q4, hw_x2y3,
            hY4_le, hf2_z, hf2_21, hf3_13, hf4_uv, hf4_z3, hf5'', hfM', hsx3, hZt3, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
    · rcases hsy4_or with hf2_ss | ⟨hw_sy4, hTc⟩
      · rcases hf5_le with rfl | hf5''
        · rcases hfM_le with rfl | ⟨hfM', hsx3, _⟩
          · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hw_x2y3, hx3_le_x2, hz3_le_z2,
              hY4_le, hf2_ss, hf3_z3, hf3_31, hf4_uv, hf4_z3, hZt3, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
          · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hw_x2y3, hx3_le_x2, hz3_le_z2,
              hY4_le, hf2_ss, hf3_z3, hf3_31, hf4_uv, hf4_z3, hfM', hsx3, hZt3, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
        · rcases hfM_le with rfl | ⟨hfM', hsx3, _⟩
          · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hy4_q4, hw_x2y3, hx3_le_x2, hz3_le_z2,
              hY4_le, hf2_ss, hf3_z3, hf3_31, hf4_uv, hf4_z3, hf5'', hZt3, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
          · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hy4_q4, hw_x2y3, hx3_le_x2, hz3_le_z2,
              hY4_le, hf2_ss, hf3_z3, hf3_31, hf4_uv, hf4_z3, hf5'', hfM', hsx3, hZt3, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
      · rcases hf5_le with rfl | hf5''
        · rcases hfM_le with rfl | ⟨hfM', hsx3, _⟩
          · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hy4_q4, hy3_le_y2, hy4_le_y3, hw_x2y3, hw_sy4, hTc, hx3_le_x2, hz3_le_z2,
              hY4_le, hY4_T4c, hf2_z, hf2_21, hf3_z3, hf3_31, hf4_uv, hf4_z3, hZt3, hZt3b, h1a, h1b, h1c, h1d, h3a, h3b', h3c, h3d, hz_ge, hfe', hfs']
          · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hy4_q4, hy3_le_y2, hy4_le_y3, hw_x2y3, hw_sy4, hTc, hx3_le_x2, hz3_le_z2,
              hY4_le, hY4_T4c, hf2_z, hf2_21, hf3_z3, hf3_31, hf4_uv, hf4_z3, hfM', hsx3, hZt3, hZt3b, h1a, h1b, h1c, h1d, h3a, h3b', h3c, h3d, hz_ge, hfe', hfs']
        · rcases hfM_le with rfl | ⟨hfM', hsx3, _⟩
          · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hy4_q4, hy3_le_y2, hy4_le_y3, hw_x2y3, hw_sy4, hTc, hx3_le_x2, hz3_le_z2,
              hY4_le, hY4_T4c, hf2_z, hf2_21, hf3_z3, hf3_31, hf4_uv, hf4_z3, hf5'', hZt3, hZt3b, h1a, h1b, h1c, h1d, h3a, h3b', h3c, h3d, hz_ge, hfe', hfs']
          · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hy4_q4, hy3_le_y2, hy4_le_y3, hw_x2y3, hw_sy4, hTc, hx3_le_x2, hz3_le_z2,
              hY4_le, hY4_T4c, hf2_z, hf2_21, hf3_z3, hf3_31, hf4_uv, hf4_z3, hf5'', hfM', hsx3, hZt3, hZt3b, h1a, h1b, h1c, h1d, h3a, h3b', h3c, h3d, hz_ge, hfe', hfs']

private lemma sub1_Mge3_gen_lt
    (w_star b_star s t x2 x3 y2 y3 y4 B e0 z2 z3 ktri S4 Z4 Y4 T4c f2 f3 f4 f5 fM : ℕ)
    (h3b : 3 * b_star + 1 ≤ 2 * w_star) (hB2 : 2 ≤ B)
    (hx2_pos : 1 ≤ x2) (hx2_le_s : x2 ≤ s) (hsEa : s + x2 + x3 ≤ w_star)
    (ht_gt : w_star + 1 ≤ t)
    (hy2_q2 : 3 * y2 ≤ 2 * w_star + 1 + b_star)
    (hy3_q3 : 4 * y3 ≤ 2 * w_star + 1 + b_star)
    (hy4_q4 : 5 * y4 ≤ 2 * w_star + 1 + b_star)
    (hy3_le_y2 : y3 ≤ y2) (hy4_le_y3 : y4 ≤ y3)
    (hw_x2y3 : w_star + 2 ≤ x2 + y3)
    (hY4_le : Y4 ≤ S4 + Z4) (hz3_le_z2 : z3 ≤ z2)
    (hf2_le : f2 + w_star + 1 ≤ s + y2 ∨ (f2 ≤ z2 ∧ f2 + w_star + 1 ≤ t + x2))
    (hf3_le : f3 + w_star + 1 ≤ x2 + y2 ∨ f3 + w_star + 1 ≤ s + y3 ∨ (f3 ≤ z3 ∧ f3 + w_star + 1 ≤ x3 + t ∧ (f2 + w_star + 1 ≤ s + y2 ∨ (w_star + 2 ≤ s + y4 ∧ w_star + 1 ≤ s + T4c))))
    (hf4_uv : f4 + w_star + 1 ≤ x2 + y3) (hf4_z3 : f4 ≤ z3)
    (hf5_le : f5 = 0 ∨ f5 + w_star + 1 ≤ x2 + y4)
    (hfM_le : fM = 0 ∨ (fM + s + x2 + 1 ≤ y2 ∧ s + x2 + x3 ≤ w_star ∧ x3 ≤ x2))
    (hx3_le_x2 : x3 ≤ x2)
    (hZt3 : 2 * t + 2 * x2 + y3 + S4 ≤ 2 * w_star + 3 + 2 * z2 + z3)
    (hZt3b : 2 * t + 2 * x2 + S4 ≤ 2 * w_star + 3 + 2 * z2)
    (hacc3 : s + t - 1 + 2 * y2 + (y3 - z3) + S4 + ktri ≤ 2 * w_star + 1 + e0 + z2)
    (hfe' : z2 + z3 + Z4 + B + T4c < f2 + f3 + f4 + f5 + fM + Y4)
    (hfs' : e0 + 2 * z2 + z3 + Z4 + B + w_star + 1 + T4c < s + t + f2 + f3 + f4 + f5 + fM + Y4) :
    False := by
  have hs_pos : 1 ≤ s := le_trans hx2_pos hx2_le_s
  obtain ⟨h3, h3c⟩ := nat_acc3_y3_lt_d hs_pos hacc3
  rcases hf2_le with hf2_ss | ⟨hf2_z, hf2_21⟩
  · rcases hf3_le with hf3_22 | hf3_13 | ⟨hf3_z3, hf3_31, _⟩
    · rcases hf5_le with rfl | hf5''
      · rcases hfM_le with rfl | ⟨hfM', hsx3, _⟩
        · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hw_x2y3,
            hY4_le, hf2_ss, hf3_22, hf4_uv, hf4_z3, hZt3, h3, hfe', hfs']
        · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hw_x2y3,
            hY4_le, hf2_ss, hf3_22, hf4_uv, hf4_z3, hfM', hsx3, hZt3, h3, hfe', hfs']
      · rcases hfM_le with rfl | ⟨hfM', hsx3, _⟩
        · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hy4_q4, hw_x2y3,
            hY4_le, hf2_ss, hf3_22, hf4_uv, hf4_z3, hf5'', hZt3, h3, hfe', hfs']
        · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hy4_q4, hw_x2y3,
            hY4_le, hf2_ss, hf3_22, hf4_uv, hf4_z3, hf5'', hfM', hsx3, hZt3, h3, hfe', hfs']
    · rcases hf5_le with rfl | hf5''
      · rcases hfM_le with rfl | ⟨hfM', hsx3, _⟩
        · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hw_x2y3,
            hY4_le, hf2_ss, hf3_13, hf4_uv, hf4_z3, hZt3, h3, hfe', hfs']
        · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hw_x2y3,
            hY4_le, hf2_ss, hf3_13, hf4_uv, hf4_z3, hfM', hsx3, hZt3, h3, hfe', hfs']
      · rcases hfM_le with rfl | ⟨hfM', hsx3, _⟩
        · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hy4_q4, hw_x2y3,
            hY4_le, hf2_ss, hf3_13, hf4_uv, hf4_z3, hf5'', hZt3, h3, hfe', hfs']
        · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hy4_q4, hw_x2y3,
            hY4_le, hf2_ss, hf3_13, hf4_uv, hf4_z3, hf5'', hfM', hsx3, hZt3, h3, hfe', hfs']
    · rcases hf5_le with rfl | hf5''
      · rcases hfM_le with rfl | ⟨hfM', hsx3, _⟩
        · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hw_x2y3, hx3_le_x2, hz3_le_z2,
            hY4_le, hf2_ss, hf3_z3, hf3_31, hf4_uv, hf4_z3, hZt3, h3, hfe', hfs']
        · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hw_x2y3, hx3_le_x2, hz3_le_z2,
            hY4_le, hf2_ss, hf3_z3, hf3_31, hf4_uv, hf4_z3, hfM', hsx3, hZt3, h3, hfe', hfs']
      · rcases hfM_le with rfl | ⟨hfM', hsx3, _⟩
        · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hy4_q4, hw_x2y3, hx3_le_x2, hz3_le_z2,
            hY4_le, hf2_ss, hf3_z3, hf3_31, hf4_uv, hf4_z3, hf5'', hZt3, h3, hfe', hfs']
        · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hy4_q4, hw_x2y3, hx3_le_x2, hz3_le_z2,
            hY4_le, hf2_ss, hf3_z3, hf3_31, hf4_uv, hf4_z3, hf5'', hfM', hsx3, hZt3, h3, hfe', hfs']
  · rcases hf3_le with hf3_22 | hf3_13 | ⟨hf3_z3, hf3_31, hsy4_or⟩
    · rcases hf5_le with rfl | hf5''
      · rcases hfM_le with rfl | ⟨hfM', hsx3, _⟩
        · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hw_x2y3,
            hY4_le, hf2_z, hf2_21, hf3_22, hf4_uv, hf4_z3, hZt3, h3, hfe', hfs']
        · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hw_x2y3,
            hY4_le, hf2_z, hf2_21, hf3_22, hf4_uv, hf4_z3, hfM', hsx3, hZt3, h3, hfe', hfs']
      · rcases hfM_le with rfl | ⟨hfM', hsx3, _⟩
        · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hy4_q4, hw_x2y3,
            hY4_le, hf2_z, hf2_21, hf3_22, hf4_uv, hf4_z3, hf5'', hZt3, h3, hfe', hfs']
        · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hy4_q4, hw_x2y3,
            hY4_le, hf2_z, hf2_21, hf3_22, hf4_uv, hf4_z3, hf5'', hfM', hsx3, hZt3, h3, hfe', hfs']
    · rcases hf5_le with rfl | hf5''
      · rcases hfM_le with rfl | ⟨hfM', hsx3, _⟩
        · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hw_x2y3,
            hY4_le, hf2_z, hf2_21, hf3_13, hf4_uv, hf4_z3, hZt3, h3, hfe', hfs']
        · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hw_x2y3,
            hY4_le, hf2_z, hf2_21, hf3_13, hf4_uv, hf4_z3, hfM', hsx3, hZt3, h3, hfe', hfs']
      · rcases hfM_le with rfl | ⟨hfM', hsx3, _⟩
        · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hy4_q4, hw_x2y3,
            hY4_le, hf2_z, hf2_21, hf3_13, hf4_uv, hf4_z3, hf5'', hZt3, h3, hfe', hfs']
        · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hy4_q4, hw_x2y3,
            hY4_le, hf2_z, hf2_21, hf3_13, hf4_uv, hf4_z3, hf5'', hfM', hsx3, hZt3, h3, hfe', hfs']
    · rcases hsy4_or with hf2_ss | ⟨hw_sy4, _⟩
      · rcases hf5_le with rfl | hf5''
        · rcases hfM_le with rfl | ⟨hfM', hsx3, _⟩
          · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hw_x2y3, hx3_le_x2, hz3_le_z2, hY4_le, hf2_ss, hf3_z3, hf3_31, hf4_uv, hf4_z3, hZt3, h3, hfe', hfs']
          · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hw_x2y3, hx3_le_x2, hz3_le_z2, hY4_le, hf2_ss, hf3_z3, hf3_31, hf4_uv, hf4_z3, hfM', hsx3, hZt3, h3, hfe', hfs']
        · rcases hfM_le with rfl | ⟨hfM', hsx3, _⟩
          · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hy4_q4, hw_x2y3, hx3_le_x2, hz3_le_z2, hY4_le, hf2_ss, hf3_z3, hf3_31, hf4_uv, hf4_z3, hf5'', hZt3, h3, hfe', hfs']
          · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hy4_q4, hw_x2y3, hx3_le_x2, hz3_le_z2, hY4_le, hf2_ss, hf3_z3, hf3_31, hf4_uv, hf4_z3, hf5'', hfM', hsx3, hZt3, h3, hfe', hfs']
      · rcases hf5_le with rfl | hf5''
        · rcases hfM_le with rfl | ⟨hfM', hsx3, _⟩
          · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hy4_q4, hy3_le_y2, hy4_le_y3, hw_x2y3, hw_sy4, hx3_le_x2, hz3_le_z2, hY4_le, hf2_z, hf2_21, hf3_z3, hf3_31, hf4_uv, hf4_z3, hZt3, hZt3b, h3, h3c, hfe', hfs']
          · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hy4_q4, hy3_le_y2, hy4_le_y3, hw_x2y3, hw_sy4, hx3_le_x2, hz3_le_z2, hY4_le, hf2_z, hf2_21, hf3_z3, hf3_31, hf4_uv, hf4_z3, hfM', hsx3, hZt3, hZt3b, h3, h3c, hfe', hfs']
        · rcases hfM_le with rfl | ⟨hfM', hsx3, _⟩
          · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hy4_q4, hy3_le_y2, hy4_le_y3, hw_x2y3, hw_sy4, hx3_le_x2, hz3_le_z2, hY4_le, hf2_z, hf2_21, hf3_z3, hf3_31, hf4_uv, hf4_z3, hf5'', hZt3, hZt3b, h3, h3c, hfe', hfs']
          · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hy4_q4, hy3_le_y2, hy4_le_y3, hw_x2y3, hw_sy4, hx3_le_x2, hz3_le_z2, hY4_le, hf2_z, hf2_21, hf3_z3, hf3_31, hf4_uv, hf4_z3, hf5'', hfM', hsx3, hZt3, hZt3b, h3, h3c, hfe', hfs']

lemma sub1_Mge3_gen_arith
    (w_star b_star s t x2 x3 y2 y3 y4 B e0 z2 z3 ktri S4 Z4 Y4 T4c f2 f3 f4 f5 fM : ℕ)
    (h3b : 3 * b_star + 1 ≤ 2 * w_star) (hB2 : 2 ≤ B)
    (hx2_pos : 1 ≤ x2) (hx2_le_s : x2 ≤ s) (hsEa : s + x2 + x3 ≤ w_star)
    (ht_gt : w_star + 1 ≤ t)
    (hy2_q2 : 3 * y2 ≤ 2 * w_star + 1 + b_star)
    (hy3_q3 : 4 * y3 ≤ 2 * w_star + 1 + b_star)
    (hy4_q4 : 5 * y4 ≤ 2 * w_star + 1 + b_star)
    (hy3_le_y2 : y3 ≤ y2) (hy4_le_y3 : y4 ≤ y3)
    (hw_x2y3 : w_star + 2 ≤ x2 + y3)
    (hY4_le : Y4 ≤ S4 + Z4) (hz3_le_z2 : z3 ≤ z2)
    (hY4_T4c : 5 * Y4 ≤ 8 * T4c)
    (hT4c_or : Y4 = 0 ∨ w_star + 1 ≤ s + T4c)
    (hf2_le : f2 + w_star + 1 ≤ s + y2 ∨ (f2 ≤ z2 ∧ f2 + w_star + 1 ≤ t + x2))
    (hf3_le : f3 + w_star + 1 ≤ x2 + y2 ∨ f3 + w_star + 1 ≤ s + y3 ∨ (f3 ≤ z3 ∧ f3 + w_star + 1 ≤ x3 + t ∧ (f2 + w_star + 1 ≤ s + y2 ∨ (w_star + 2 ≤ s + y4 ∧ w_star + 1 ≤ s + T4c))))
    (hf4_le : f4 = 0 ∨ (f4 + w_star + 1 ≤ x2 + y3 ∧ f4 ≤ z3))
    (hf5_le : f5 = 0 ∨ f5 + w_star + 1 ≤ x2 + y4)
    (hfM_le : fM = 0 ∨ (fM + s + x2 + 1 ≤ y2 ∧ s + x2 + x3 ≤ w_star ∧ x3 ≤ x2))
    (hx3_le_x2 : x3 ≤ x2)
    (hZt3 : 2 * t + 2 * x2 + y3 + S4 ≤ 2 * w_star + 3 + 2 * z2 + z3)
    (hZt3b : 2 * t + 2 * x2 + S4 ≤ 2 * w_star + 3 + 2 * z2)
    (hacc1 : 2 * (s + t - 1) + (y2 - (z2 - min (s - 1) z2)) + (y3 - z3) + S4 + 2 * ktri ≤
      2 * w_star + 1 + 2 * (e0 + z2))
    (hacc3 : s + t - 1 + 2 * (y2 - (z2 - min (s - 1) z2)) + (y3 - z3) + S4 + ktri ≤
      2 * w_star + 1 + e0 + z2)
    (hfe' : z2 + z3 + Z4 + B + T4c < f2 + f3 + f4 + f5 + fM + Y4)
    (hfs' : e0 + 2 * z2 + z3 + Z4 + B + w_star + 1 + T4c < s + t + f2 + f3 + f4 + f5 + fM + Y4) :
    False := by
  have hf4_uv : f4 + w_star + 1 ≤ x2 + y3 := by rcases hf4_le with rfl | ⟨h, _⟩; linarith only [hw_x2y3]; exact h
  have hf4_z3 : f4 ≤ z3 := by rcases hf4_le with rfl | ⟨_, h⟩; exact Nat.zero_le _; exact h
  by_cases hsZ : s - 1 ≤ z2
  · rw [min_eq_left hsZ] at hacc1 hacc3
    exact sub1_Mge3_gen_hsZ w_star b_star s t x2 x3 y2 y3 y4 B e0 z2 z3 ktri S4 Z4 Y4 T4c f2 f3 f4 f5 fM
      h3b hB2 hx2_pos hx2_le_s hsEa ht_gt hy2_q2 hy3_q3 hy4_q4 hy3_le_y2 hy4_le_y3 hw_x2y3 hY4_le hz3_le_z2 hY4_T4c hT4c_or
      hf2_le hf3_le hf4_uv hf4_z3 hf5_le hfM_le hx3_le_x2 hZt3 hZt3b hsZ hacc1 hacc3 hfe' hfs'
  · rw [min_eq_right (le_of_not_ge hsZ), Nat.sub_self, Nat.sub_zero] at hacc3
    exact sub1_Mge3_gen_lt w_star b_star s t x2 x3 y2 y3 y4 B e0 z2 z3 ktri S4 Z4 Y4 T4c f2 f3 f4 f5 fM
      h3b hB2 hx2_pos hx2_le_s hsEa ht_gt hy2_q2 hy3_q3 hy4_q4 hy3_le_y2 hy4_le_y3 hw_x2y3 hY4_le hz3_le_z2
      hf2_le hf3_le hf4_uv hf4_z3 hf5_le hfM_le hx3_le_x2 hZt3 hZt3b hacc3 hfe' hfs'

private lemma nat_Z_unif_d {t w_star x2 y3 z3 S4 z2 b_star : ℕ}
    (ht : w_star + 1 ≤ t) (hx : 1 ≤ x2)
    (h : 2 * (t - w_star + x2 - 1) + (y3 - z3) + S4 ≤ 2 * z2 + 1 + (b_star - 2 * (x2 - 1))) :
    (2 * t + 2 * x2 + y3 + S4 ≤ 2 * w_star + 3 + 2 * z2 + z3 ∧
      2 * t + 2 * x2 + S4 ≤ 2 * w_star + 3 + 2 * z2) ∨
    (2 * x2 ≤ b_star + 2 ∧
      2 * t + 4 * x2 + y3 + S4 ≤ 2 * w_star + 5 + b_star + 2 * z2 + z3 ∧
      2 * t + 4 * x2 + S4 ≤ 2 * w_star + 5 + b_star + 2 * z2) := by
  by_cases hbx : 2 * (x2 - 1) ≤ b_star
  · right; exact ⟨by omega, by omega, by omega⟩
  · left; exact ⟨by omega, by omega⟩

/-- Handles `M_ge3 = ∅`, `M₂₄ ≠ ∅` when `f 3` is NOT `(2, 2)` (`f 3 + w* + 1 ≤ s + y₃` or `f 3 ≤ z 3 ∧ f 3 + w* + 1 ≤ x₃ + t`). -/
lemma sub1_M24_f3other_arith {P : Prop}
    (w_star b_star s t x2 x3 y2 y3 y4 B e0 z2 z3 ktri S4 Z4 Y4 T4c f2 f3 fM : ℕ)
    (h3b : 3 * b_star + 1 ≤ 2 * w_star) (hB2 : 2 ≤ B)
    (hx2_pos : 1 ≤ x2) (hx2_le_s : x2 ≤ s) (hx3_le_x2 : x3 ≤ x2) (hsEa : s + x2 + x3 ≤ w_star)
    (ht_gt : w_star + 1 ≤ t) (hy2_q2 : 3 * y2 ≤ 2 * w_star + 1 + b_star)
    (hy3_q3 : 4 * y3 ≤ 2 * w_star + 1 + b_star) (hy4_q4 : 5 * y4 ≤ 2 * w_star + 1 + b_star)
    (hy3_le_y2 : y3 ≤ y2) (hy4_le_y3 : y4 ≤ y3)
    (hw_x3y2 : w_star + 2 ≤ x3 + y2)
    (hY4_le : Y4 ≤ S4 + Z4) (hY4_T4c : 5 * Y4 ≤ 12 * T4c) (hx2_le_z2 : x2 ≤ z2) (hz3_le_z2 : z3 ≤ z2)
    (hZ_unif : 2 * (t - w_star + x2 - 1) + (y3 - z3) + S4 ≤ 2 * z2 + 1 + (b_star - 2 * (x2 - 1)))
    (hf2_le : f2 + w_star + 1 ≤ s + y2 ∨ (f2 ≤ z2 ∧ f2 + w_star + 1 ≤ t + x2))
    (hf3_le : f3 + w_star + 1 ≤ s + y3 ∨ (P ∧ f3 ≤ z3 ∧ f3 + w_star + 1 ≤ x3 + t ∧ (f2 + w_star + 1 ≤ s + y2 ∨ w_star + 2 ≤ s + y4)))
    (hfM : fM + s + x2 + 1 ≤ y2)
    (hacc1 : 2 * (s + t - 1) + (y2 - (z2 - min (s - 1) z2)) + (y3 - z3) + S4 + 2 * ktri ≤
      2 * w_star + 1 + 2 * (e0 + z2))
    (hacc3 : s + t - 1 + 2 * (y2 - (z2 - min (s - 1) z2)) + (y3 - z3) + S4 + ktri ≤
      2 * w_star + 1 + e0 + z2)
    (hfe' : z2 + z3 + Z4 + B + T4c < f2 + f3 + fM + Y4)
    (hfs' : e0 + 2 * z2 + z3 + Z4 + B + w_star + 1 + T4c < s + t + f2 + f3 + fM + Y4)
    (hzo23_open : P → ¬ (f2 + w_star + 1 ≤ s + y2) → s - 1 ≤ z2 → False) :
    False := by
  have hs_pos : 1 ≤ s := le_trans hx2_pos hx2_le_s
  have hZu := nat_Z_unif_d ht_gt hx2_pos hZ_unif
  by_cases hsZ : s - 1 ≤ z2
  · rw [min_eq_left hsZ] at hacc1 hacc3
    obtain ⟨h1a, h1b, h1d, h1c⟩ := nat_acc1_y3_d hs_pos hsZ hacc1
    obtain ⟨h3a, h3b', h3d, h3c⟩ := nat_acc3_y3_d hs_pos hsZ hacc3
    have hz_ge : s ≤ z2 + 1 := by omega
    rcases hf2_le with hf2_ss | ⟨hf2_z, hf2_21⟩
    · rcases hf3_le with hf3_13 | ⟨_, hf3_z3, hf3_31, _⟩
      · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hsEa, ht_gt, hy2_q2, hy3_q3, hy3_le_y2, hw_x3y2,
          hY4_le, hx2_le_z2, hf2_ss, hf3_13, hfM, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
      · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hsEa, ht_gt, hy2_q2, hy3_q3, hy3_le_y2, hw_x3y2,
          hY4_le, hY4_T4c, hx2_le_z2, hz3_le_z2, hf2_ss, hf3_z3, hf3_31, hfM, h1a, h1b, h1c, h1d, h3a, h3b', h3c, h3d, hz_ge, hfe', hfs']
    · rcases hf3_le with hf3_13 | ⟨hP, hf3_z3, hf3_31, hsy4_or⟩
      · rcases hZu with ⟨hZu1, _⟩ | ⟨_, hZu2, _⟩
        · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hsEa, ht_gt, hy2_q2, hy3_q3, hy3_le_y2, hw_x3y2,
            hY4_le, hY4_T4c, hx2_le_z2, hZu1, hf2_z, hf2_21, hf3_13, hfM, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
        · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hsEa, ht_gt, hy2_q2, hy3_q3, hy3_le_y2, hw_x3y2,
            hY4_le, hY4_T4c, hx2_le_z2, hZu2, hf2_z, hf2_21, hf3_13, hfM, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
      · rcases hsy4_or with hf2_ss | _
        · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hsEa, ht_gt, hy2_q2, hy3_q3, hy3_le_y2, hw_x3y2,
            hY4_le, hY4_T4c, hx2_le_z2, hz3_le_z2, hf2_ss, hf3_z3, hf3_31, hfM, h1a, h1b, h1c, h1d, h3a, h3b', h3c, h3d, hz_ge, hfe', hfs']
        · by_cases hf2_ss : f2 + w_star + 1 ≤ s + y2
          · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hsEa, ht_gt, hy2_q2, hy3_q3, hy3_le_y2, hw_x3y2,
              hY4_le, hY4_T4c, hx2_le_z2, hz3_le_z2, hf2_ss, hf3_z3, hf3_31, hfM, h1a, h1b, h1c, h1d, h3a, h3b', h3c, h3d, hz_ge, hfe', hfs']
          · exact hzo23_open hP hf2_ss hsZ
  · have hmin : min (s - 1) z2 = z2 := min_eq_right (le_of_not_ge hsZ)
    rw [hmin, Nat.sub_self, Nat.sub_zero] at hacc3
    obtain ⟨h3, h3c⟩ := nat_acc3_y3_lt_d hs_pos hacc3
    rcases hf2_le with hf2_ss | ⟨hf2_z, hf2_21⟩
    · rcases hf3_le with hf3_13 | ⟨_, hf3_z3, hf3_31, _⟩
      · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hsEa, ht_gt, hy2_q2, hy3_q3, hy3_le_y2, hw_x3y2,
          hY4_le, hx2_le_z2, hf2_ss, hf3_13, hfM, h3, hfe', hfs']
      · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hsEa, ht_gt, hy2_q2, hy3_q3, hy3_le_y2, hw_x3y2,
          hY4_le, hx2_le_z2, hz3_le_z2, hf2_ss, hf3_z3, hf3_31, hfM, h3, h3c, hfe', hfs']
    · rcases hf3_le with hf3_13 | ⟨_, hf3_z3, hf3_31, hsy4_or⟩
      · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hsEa, ht_gt, hy2_q2, hy3_q3, hy3_le_y2, hw_x3y2,
          hY4_le, hx2_le_z2, hf2_z, hf2_21, hf3_13, hfM, h3, hfe', hfs']
      · rcases hsy4_or with hf2_ss | hw_sy4
        · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hsEa, ht_gt, hy2_q2, hy3_q3, hy3_le_y2, hw_x3y2,
            hY4_le, hx2_le_z2, hz3_le_z2, hf2_ss, hf3_z3, hf3_31, hfM, h3, h3c, hfe', hfs']
        · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hsEa, ht_gt, hy2_q2, hy3_q3, hy4_q4, hy3_le_y2, hy4_le_y3, hw_x3y2, hw_sy4,
            hY4_le, hx2_le_z2, hz3_le_z2, hf2_z, hf2_21, hf3_z3, hf3_31, hfM, h3, h3c, hfe', hfs']

end Erdos561
