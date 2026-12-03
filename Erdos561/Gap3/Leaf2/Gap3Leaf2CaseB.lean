module

public import Erdos561.Gap3.Leaf2.Gap3Leaf2Dom
public import Erdos561.Gap3.Leaf2.Gap3Leaf2RegimeIIB

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

private lemma div2_le' {a b : ℕ} (h : 2 * a ≤ 2 * b) : a ≤ b := by omega
private lemma div4_le' {a b : ℕ} (h : 4 * a ≤ 4 * b) : a ≤ b := by omega

/-- Pure `ℕ`/Finset arithmetic engine for Subcase B.3c (`ax - 1 < S_card`). -/
private lemma u1_caseB_subcase_B3c
    {D w_star r ax s' t U_card nu tau1 eH2 S_card cD_A : ℕ}
    {F : Finset (List ℕ × List ℕ)} {b_x : List ℕ} {C_T : Finset ℕ} {Us' : ℕ → ℕ}
    (hD : 4 ≤ D) (hrU : 1 ≤ r + U_card) (hs' : 1 ≤ s') (hbt_ge2 : 2 ≤ t)
    (hax_pos : 1 ≤ ax) (hax_le : ax ≤ w_star)
    (hUs3 : Us' 3 = U_card) (hUsD : Us' D = 0)
    (hCT_sub : C_T ⊆ Finset.Icc 3 D) (h3_in_CT : 3 ∈ C_T)
    (hCT_gt : ∀ h ∈ C_T, w_star + r < ax + countGe b_x h - 1)
    (hWh_out : ∀ h ∈ Finset.Icc 3 D \ C_T, layerW F h ≤ (w_star + r) + Us' h)
    (hWh_in : ∀ h ∈ C_T, layerW F h ≤ ax + countGe b_x h - 1)
    (hcbx_le2 : ∀ h, 2 ≤ h → countGe b_x h ≤ (w_star + r + s' - ax) + 1)
    (hW1 : layerW F 1 ≤ (w_star + r + s') + t - 1)
    (hW2_tau : layerW F 2 ≤ (w_star + r) + U_card + tau1)
    (hs'_le_Utau : s' ≤ U_card + tau1)
    (htau_le_nu : tau1 ≤ nu)
    (hH2_nt : nu + tau1 ≤ eH2)
    (hstar_exp : 2 * (w_star - ax) + 3 * s' + 2 * r + 2 * t + (∑ h ∈ Finset.Icc 3 D, countGe b_x h) ≤
      w_star + 1 + U_card + nu)
    (hS_bound : 5 * S_card ≤ 4 * w_star + 3)
    (hS_mid : ¬ S_card ≤ ax - 1)
    (hcD_pos : 1 ≤ countGe b_x D)
    (hWD_bx : layerW F D ≤ ax + countGe b_x D - 1)
    (hcD_le_rA : countGe b_x D ≤ r + cD_A)
    (hA_part : 2 * cD_A ≤ 4 * w_star + 3 - 5 * (ax - 1)) :
    layerW F 1 + layerW F 2 + (∑ h ∈ Finset.Icc 3 D, layerW F h) ≤
      D * (w_star + r) + 2 * U_card + (∑ h ∈ Finset.Icc 3 D, Us' h) + eH2 := by
  set Δ := w_star + r
  have hΔ_def : Δ = w_star + r := rfl
  set g := w_star - ax
  have hax_g : ax + g = w_star := Nat.add_sub_of_le hax_le
  have hax1 : (ax - 1) + 1 = ax := Nat.sub_add_cancel hax_pos
  have ht1 : (t - 1) + 1 = t := Nat.sub_add_cancel (le_trans (by decide : 1 ≤ 2) hbt_ge2)
  have hsum_3D_split : ∑ h ∈ Finset.Icc 3 D, layerW F h =
      (∑ h ∈ Finset.Icc 3 (D - 1), layerW F h) + layerW F D := by
    have hsp : Finset.Icc 3 D = insert D (Finset.Icc 3 (D - 1)) := by ext x; simp; omega
    rw [hsp, Finset.sum_insert (by simp; omega), add_comm]
  have hsum_Us_split : ∑ h ∈ Finset.Icc 3 D, Us' h = ∑ h ∈ Finset.Icc 3 (D - 1), Us' h := by
    have hsp : Finset.Icc 3 D = insert D (Finset.Icc 3 (D - 1)) := by ext x; simp; omega
    rw [hsp, Finset.sum_insert (by simp; omega), hUsD, zero_add]
  have hD_mul3 : D * Δ = 3 * Δ + (D - 3) * Δ := by
    have hD3 : 3 + (D - 3) = D := by omega
    calc D * Δ = (3 + (D - 3)) * Δ := by rw [hD3]
      _ = 3 * Δ + (D - 3) * Δ := Nat.add_mul ..
  have hD_mul2 : D * Δ = 2 * Δ + (D - 2) * Δ := by
    have hD2 : 2 + (D - 2) = D := by omega
    calc D * Δ = (2 + (D - 2)) * Δ := by rw [hD2]
      _ = 2 * Δ + (D - 2) * Δ := Nat.add_mul ..
  set C_T' := C_T.erase D
  have h3_in_CT' : 3 ∈ C_T' := Finset.mem_erase.mpr ⟨by omega, h3_in_CT⟩
  have hCT'_sub : C_T' ⊆ Finset.Icc 3 (D - 1) := fun h hh => by
    have h1 := hCT_sub (Finset.mem_of_mem_erase hh)
    have hne := Finset.ne_of_mem_erase hh
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp h1).1, by have := (Finset.mem_Icc.mp h1).2; omega⟩
  have hCT'_le : C_T'.card ≤ D - 3 := by
    have := Finset.card_le_card hCT'_sub; rw [Nat.card_Icc] at this; omega
  have hmul_sub' : ((D - 3) - C_T'.card) * Δ + C_T'.card * Δ = (D - 3) * Δ := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hCT'_le]
  have hUs_split' : (∑ h ∈ Finset.Icc 3 (D - 1) \ C_T', Us' h) + ∑ h ∈ C_T', Us' h =
      ∑ h ∈ Finset.Icc 3 (D - 1), Us' h := by
    rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hCT'_sub]
  have hUs_CT'_ge : U_card ≤ ∑ h ∈ C_T', Us' h := by
    rw [← hUs3]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) h3_in_CT'
  have hsum_3Dm1_part : ∑ h ∈ Finset.Icc 3 (D - 1), layerW F h ≤
      ((D - 3) - C_T'.card) * Δ + (∑ h ∈ Finset.Icc 3 (D - 1) \ C_T', Us' h) + ∑ h ∈ C_T', layerW F h := by
    have hunion : (Finset.Icc 3 (D - 1) \ C_T') ∪ C_T' = Finset.Icc 3 (D - 1) := Finset.sdiff_union_of_subset hCT'_sub
    conv_lhs => rw [← hunion, Finset.sum_union Finset.sdiff_disjoint]
    have h1 : ∑ h ∈ Finset.Icc 3 (D - 1) \ C_T', layerW F h ≤
        ((D - 3) - C_T'.card) * Δ + ∑ h ∈ Finset.Icc 3 (D - 1) \ C_T', Us' h := by
      have hle : ∑ h ∈ Finset.Icc 3 (D - 1) \ C_T', layerW F h ≤
          ∑ h ∈ Finset.Icc 3 (D - 1) \ C_T', (Δ + Us' h) :=
        Finset.sum_le_sum (fun h hh => by
          have hI : h ∈ Finset.Icc 3 D := Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_sdiff.mp hh).1).1,
            le_trans (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hh).1).2 (by omega)⟩
          have hnotC : h ∉ C_T := fun hC => (Finset.mem_sdiff.mp hh).2 (Finset.mem_erase.mpr ⟨by
            have := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hh).1).2; omega, hC⟩)
          exact hWh_out h (Finset.mem_sdiff.mpr ⟨hI, hnotC⟩))
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.card_sdiff,
          Finset.inter_eq_left.mpr hCT'_sub, Nat.card_Icc] at hle
      have hc : D - 1 + 1 - 3 = D - 3 := by omega
      rwa [hc] at hle
    exact Nat.add_le_add_right h1 _
  have hw_le_5g : w_star ≤ 5 * g + 3 := by linarith only [hS_bound, hax_g, hS_mid, hax1]
  have h2cD_le : 2 * countGe b_x D + w_star ≤ 2 * r + 5 * g + 8 := by
    have h5m_lt : 5 * (ax - 1) ≤ 4 * w_star + 3 := by linarith only [hS_bound, hS_mid]
    have h1 : 4 * w_star + 3 - 5 * (ax - 1) + 5 * (ax - 1) = 4 * w_star + 3 := Nat.sub_add_cancel h5m_lt
    linarith only [hcD_le_rA, hA_part, h1, hax_g, hax1]
  have h2WD : 2 * layerW F D + w_star ≤ 2 * Δ + 3 * g + 6 := by
    have hWD1 : layerW F D + 1 ≤ ax + countGe b_x D := by
      have hpos : 1 ≤ ax + countGe b_x D := Nat.le_add_right_of_le hax_pos
      have := Nat.sub_add_cancel hpos
      linarith only [hWD_bx, this]
    linarith only [hWD1, h2cD_le, hax_g, hΔ_def]
  have hW1_le : layerW F 1 ≤ Δ + s' + (t - 1) := by
    have h1 : 1 ≤ (w_star + r + s') + t := by linarith only [hbt_ge2]
    have h2 := Nat.sub_add_cancel h1
    linarith only [hW1, h2, ht1, hΔ_def]
  by_cases hk3 : 3 ≤ C_T.card
  · have hCT_le : C_T.card ≤ D - 2 := by
      have := Finset.card_le_card hCT_sub; rw [Nat.card_Icc] at this; omega
    have hmul_sub2 : ((D - 2) - C_T.card) * Δ + C_T.card * Δ = (D - 2) * Δ := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hCT_le]
    have hUs_split2 : (∑ h ∈ Finset.Icc 3 D \ C_T, Us' h) + ∑ h ∈ C_T, Us' h =
        ∑ h ∈ Finset.Icc 3 D, Us' h := by
      rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hCT_sub]
    have hsum_3D_part : ∑ h ∈ Finset.Icc 3 D, layerW F h ≤
        ((D - 2) - C_T.card) * Δ + (∑ h ∈ Finset.Icc 3 D \ C_T, Us' h) + ∑ h ∈ C_T, layerW F h := by
      have hunion : (Finset.Icc 3 D \ C_T) ∪ C_T = Finset.Icc 3 D := Finset.sdiff_union_of_subset hCT_sub
      conv_lhs => rw [← hunion, Finset.sum_union Finset.sdiff_disjoint]
      have h1 : ∑ h ∈ Finset.Icc 3 D \ C_T, layerW F h ≤
          ((D - 2) - C_T.card) * Δ + ∑ h ∈ Finset.Icc 3 D \ C_T, Us' h := by
        have hle : ∑ h ∈ Finset.Icc 3 D \ C_T, layerW F h ≤
            ∑ h ∈ Finset.Icc 3 D \ C_T, (Δ + Us' h) :=
          Finset.sum_le_sum (fun h hh => hWh_out h hh)
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.card_sdiff,
            Finset.inter_eq_left.mpr hCT_sub, Nat.card_Icc] at hle
        have hc : D + 1 - 3 = D - 2 := by omega
        rwa [hc] at hle
      exact Nat.add_le_add_right h1 _
    have hstar_all : (∑ h ∈ C_T, layerW F h) + C_T.card * (g + r + 1) + 2 * g + 3 * s' + 2 * r + 2 * t ≤
        C_T.card * Δ + w_star + 1 + U_card + nu := by
      have hsub_sum : ∑ h ∈ C_T, countGe b_x h ≤ ∑ h ∈ Finset.Icc 3 D, countGe b_x h :=
        Finset.sum_le_sum_of_subset hCT_sub
      have hpt : ∀ h ∈ C_T, layerW F h + (g + r + 1) ≤ Δ + countGe b_x h := fun h hh => by
        have h1 := hWh_in h hh
        have hpos : 1 ≤ ax + countGe b_x h := Nat.le_add_right_of_le hax_pos
        have h2 := Nat.sub_add_cancel hpos
        linarith only [h1, h2, hax_g, hΔ_def]
      have hs := Finset.sum_le_sum hpt
      have hsL : ∑ h ∈ C_T, (layerW F h + (g + r + 1)) = (∑ h ∈ C_T, layerW F h) + C_T.card * (g + r + 1) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
      have hsR : ∑ h ∈ C_T, (Δ + countGe b_x h) = C_T.card * Δ + ∑ h ∈ C_T, countGe b_x h := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
      rw [hsL, hsR] at hs
      linarith only [hs, hsub_sum, hstar_exp]
    have h3gr : 3 * (g + r + 1) ≤ C_T.card * (g + r + 1) := Nat.mul_le_mul_right _ hk3
    have hUs_CT_nn : 0 ≤ ∑ h ∈ C_T, Us' h := Nat.zero_le _
    rw [hD_mul2, ← hmul_sub2, ← hUs_split2]
    linarith only [hW1_le, hW2_tau, hsum_3D_part, hstar_all, h3gr, hw_le_5g, hH2_nt, ht1, hs', hbt_ge2, hUs_CT_nn]
  · -- `C_T.card ≤ 2`
    have hW1_2 : 2 * layerW F 1 ≤ 2 * Δ + 2 * s' + 2 * (t - 1) := by linarith only [hW1_le]
    have hW2_2 : 2 * layerW F 2 ≤ 2 * Δ + 2 * U_card + 2 * tau1 := by linarith only [hW2_tau]
    have hs'_le_Unu : s' ≤ U_card + nu := le_trans hs'_le_Utau (Nat.add_le_add_left htau_le_nu _)
    have h2e : 2 * nu + 2 * tau1 ≤ 2 * eH2 := by linarith only [hH2_nt]
    have hCT'_s' : ∑ h ∈ C_T', layerW F h ≤ C_T'.card * Δ + C_T'.card * s' := by
      calc ∑ h ∈ C_T', layerW F h
          ≤ ∑ _h ∈ C_T', (Δ + s') := Finset.sum_le_sum (fun h hh => by
            have h1 := hWh_in h (Finset.mem_of_mem_erase hh)
            have h2 := hcbx_le2 h (le_trans (by decide : 2 ≤ 3) (Finset.mem_Icc.mp (hCT_sub (Finset.mem_of_mem_erase hh))).1)
            have hpos1 : 1 ≤ ax + countGe b_x h := Nat.le_add_right_of_le hax_pos
            have hsub1 := Nat.sub_add_cancel hpos1
            have hsub2 : ax ≤ Δ + s' := by linarith only [hax_le, hΔ_def]
            have hsub3 := Nat.sub_add_cancel hsub2
            linarith only [h1, h2, hsub1, hsub3])
        _ = C_T'.card * (Δ + s') := by rw [Finset.sum_const, smul_eq_mul]
        _ = C_T'.card * Δ + C_T'.card * s' := Nat.mul_add ..
    rw [hsum_3D_split, hsum_Us_split, hD_mul3, ← hmul_sub', ← hUs_split']
    by_cases hD_in : D ∈ C_T
    · have hCT'1 : C_T'.card = 1 := by
        have h1 : C_T'.card + 1 = C_T.card := by
          have := Finset.card_erase_add_one hD_in; simpa [C_T'] using this
        have h2 : 1 ≤ C_T'.card := Finset.card_pos.mpr ⟨3, h3_in_CT'⟩
        omega
      have hcb3 : g + r + 2 ≤ countGe b_x 3 := by
        have h1 := hCT_gt 3 h3_in_CT
        have hpos : 1 ≤ ax + countGe b_x 3 := Nat.le_add_right_of_le hax_pos
        have h2 := Nat.sub_add_cancel hpos
        linarith only [h1, h2, hax_g, hΔ_def]
      have hcbD : g + r + 2 ≤ countGe b_x D := by
        have h1 := hCT_gt D hD_in
        have hpos : 1 ≤ ax + countGe b_x D := Nat.le_add_right_of_le hax_pos
        have h2 := Nat.sub_add_cancel hpos
        linarith only [h1, h2, hax_g, hΔ_def]
      have hsum_3D_ge : countGe b_x 3 + countGe b_x D ≤ ∑ h ∈ Finset.Icc 3 D, countGe b_x h := by
        have hsub2 : ({3, D} : Finset ℕ) ⊆ Finset.Icc 3 D := fun x hx => by
          rcases Finset.mem_insert.mp hx with rfl | h2
          · exact hCT_sub h3_in_CT
          · rw [Finset.mem_singleton.mp h2]; exact hCT_sub hD_in
        have h1 := Finset.sum_le_sum_of_subset (f := fun h => countGe b_x h) hsub2
        rwa [Finset.sum_pair (by omega : (3 : ℕ) ≠ D)] at h1
      have h4g_star : 4 * g + 3 * s' + 4 * r + 2 * t + 3 ≤ w_star + U_card + nu := by
        linarith only [hstar_exp, hcb3, hcbD, hsum_3D_ge]
      have h1s' : C_T'.card * s' = s' := by rw [hCT'1, one_mul]
      have h2goal : 2 * (layerW F 1 + layerW F 2 + ((∑ h ∈ Finset.Icc 3 (D - 1), layerW F h) + layerW F D)) ≤
          2 * (3 * Δ + (((D - 3) - C_T'.card) * Δ + C_T'.card * Δ) + 2 * U_card +
            ((∑ h ∈ Finset.Icc 3 (D - 1) \ C_T', Us' h) + ∑ h ∈ C_T', Us' h) + eH2) := by
        linarith only [hW1_2, hW2_2, hsum_3Dm1_part, hCT'_s', h1s', hUs_CT'_ge,
          h2WD, h4g_star, h2e, hs'_le_Unu, ht1, hrU]
      exact div2_le' h2goal
    · have hD_not_CT' : D ∉ C_T' := Finset.notMem_erase D C_T
      have hsum_plus_D : (∑ h ∈ C_T', countGe b_x h) + countGe b_x D ≤ ∑ h ∈ Finset.Icc 3 D, countGe b_x h := by
        have hsub : insert D C_T' ⊆ Finset.Icc 3 D := Finset.insert_subset
          (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) (Finset.Subset.trans (Finset.erase_subset D C_T) hCT_sub)
        have h1 := Finset.sum_le_sum_of_subset (f := fun h => countGe b_x h) hsub
        rw [Finset.sum_insert hD_not_CT', add_comm] at h1; exact h1
      by_cases hCT'1 : C_T'.card = 1
      · have hcb3 : g + r + 2 ≤ countGe b_x 3 := by
          have h1 := hCT_gt 3 h3_in_CT
          have hpos : 1 ≤ ax + countGe b_x 3 := Nat.le_add_right_of_le hax_pos
          have h2 := Nat.sub_add_cancel hpos
          linarith only [h1, h2, hax_g, hΔ_def]
        have hsum_3 : countGe b_x 3 ≤ ∑ h ∈ C_T', countGe b_x h :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) h3_in_CT'
        have h3g_star : 3 * g + 3 * s' + 3 * r + 2 * t + 2 ≤ w_star + U_card + nu := by
          linarith only [hstar_exp, hcb3, hsum_3, hsum_plus_D, hcD_pos]
        have h1s' : C_T'.card * s' = s' := by rw [hCT'1, one_mul]
        have h2goal : 2 * (layerW F 1 + layerW F 2 + ((∑ h ∈ Finset.Icc 3 (D - 1), layerW F h) + layerW F D)) ≤
            2 * (3 * Δ + (((D - 3) - C_T'.card) * Δ + C_T'.card * Δ) + 2 * U_card +
              ((∑ h ∈ Finset.Icc 3 (D - 1) \ C_T', Us' h) + ∑ h ∈ C_T', Us' h) + eH2) := by
          linarith only [hW1_2, hW2_2, hsum_3Dm1_part, hCT'_s', h1s', hUs_CT'_ge,
            h2WD, h3g_star, h2e, hs'_le_Unu, ht1, hrU]
        exact div2_le' h2goal
      · have hCT'2 : C_T'.card = 2 := by
          have h1 : C_T'.card ≤ C_T.card := Finset.card_le_card (Finset.erase_subset D C_T)
          have h2 : 1 ≤ C_T'.card := Finset.card_pos.mpr ⟨3, h3_in_CT'⟩
          omega
        have hstar_CT'2 : (∑ h ∈ C_T', layerW F h) + 4 * g + 4 * r + 3 + 3 * s' + 2 * t ≤
            C_T'.card * Δ + w_star + 1 + U_card + nu := by
          have hpt : ∀ h ∈ C_T', layerW F h + (g + r + 1) ≤ Δ + countGe b_x h := fun h hh => by
            have h1 := hWh_in h (Finset.mem_of_mem_erase hh)
            have hpos : 1 ≤ ax + countGe b_x h := Nat.le_add_right_of_le hax_pos
            have h2 := Nat.sub_add_cancel hpos
            linarith only [h1, h2, hax_g, hΔ_def]
          have hs := Finset.sum_le_sum hpt
          have hsL : ∑ h ∈ C_T', (layerW F h + (g + r + 1)) = (∑ h ∈ C_T', layerW F h) + C_T'.card * (g + r + 1) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
          have hsR : ∑ h ∈ C_T', (Δ + countGe b_x h) = C_T'.card * Δ + ∑ h ∈ C_T', countGe b_x h := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
          have h2gr : C_T'.card * (g + r + 1) = 2 * g + 2 * r + 2 := by rw [hCT'2]; ring
          rw [hsL, hsR, h2gr] at hs
          linarith only [hs, hsum_plus_D, hstar_exp, hcD_pos]
        have h2s' : C_T'.card * s' = 2 * s' := by rw [hCT'2]
        have h2goal : 2 * (layerW F 1 + layerW F 2 + ((∑ h ∈ Finset.Icc 3 (D - 1), layerW F h) + layerW F D)) ≤
            2 * (3 * Δ + (((D - 3) - C_T'.card) * Δ + C_T'.card * Δ) + 2 * U_card +
              ((∑ h ∈ Finset.Icc 3 (D - 1) \ C_T', Us' h) + ∑ h ∈ C_T', Us' h) + eH2) := by
          linarith only [hW1_2, hW2_2, hsum_3Dm1_part, hCT'_s', h2s', hstar_CT'2, hUs_CT'_ge,
            h2WD, h2e, hs'_le_Unu, ht1, hrU]
        exact div2_le' h2goal

/-- Pure `ℕ`/Finset arithmetic engine for Regime B (`1 ≤ r + U_card`) of Regime II Case B. -/
private lemma u1_caseB_nonempty_arith
    {D w_star r ax s' t U_card nu tau1 eH2 S_card cD_A : ℕ}
    {F : Finset (List ℕ × List ℕ)} {a_top b_x : List ℕ} {C_T : Finset ℕ} {Us' : ℕ → ℕ}
    (hD : 4 ≤ D) (hrU : 1 ≤ r + U_card) (hs' : 1 ≤ s') (hbt_ge2 : 2 ≤ t)
    (hax_pos : 1 ≤ ax) (hax_le : ax ≤ w_star)
    (hUs3 : Us' 3 = U_card) (hUsD : Us' D = 0)
    (hCT_sub : C_T ⊆ Finset.Icc 3 D) (h3_in_CT : 3 ∈ C_T)
    (hCT_gt : ∀ h ∈ C_T, w_star + r < ax + countGe b_x h - 1)
    (hWh_out : ∀ h ∈ Finset.Icc 3 D \ C_T, layerW F h ≤ (w_star + r) + Us' h)
    (hWh_in : ∀ h ∈ C_T, layerW F h ≤ ax + countGe b_x h - 1)
    (he_ub : ∀ h ∈ Finset.Icc 3 D, countGe b_x h ≤ r + Us' h + 2 * (w_star - ax + 1))
    (hcbx_le2 : ∀ h, 2 ≤ h → countGe b_x h ≤ (w_star + r + s' - ax) + 1)
    (hW1 : layerW F 1 ≤ (w_star + r + s') + t - 1)
    (hW2_tau : layerW F 2 ≤ (w_star + r) + U_card + tau1)
    (hWD_char : layerW F D ≤ max (max t (countGe a_top 3))
      (if countGe b_x D = 0 then 0 else ax + countGe b_x D - 1))
    (hs'_le_Utau : s' ≤ U_card + tau1)
    (htau_le_nu : tau1 ≤ nu)
    (hH2_nt : nu + tau1 ≤ eH2)
    (hc3_a : 2 * (w_star + r + s') + 2 * countGe a_top 3 ≤ (2 * w_star + 1) + 4 * r + 4 * U_card + eH2)
    (hc3_le_s : countGe a_top 3 ≤ w_star + r + s')
    (hstar_exp : 2 * (w_star - ax) + 3 * s' + 2 * r + 2 * t + (∑ h ∈ Finset.Icc 3 D, countGe b_x h) ≤
      w_star + 1 + U_card + nu)
    (hS_bound : 5 * S_card ≤ 4 * w_star + 3)
    (hcD_S_full : S_card + r ≤ ax - 1 → countGe b_x D = 0)
    (hcD_S_mid : S_card ≤ ax - 1 → ax - 1 < S_card + r → countGe b_x D ≤ r - (ax - 1 - S_card))
    (hcD_le_rA : countGe b_x D ≤ r + cD_A)
    (hA_part : 2 * cD_A ≤ 4 * w_star + 3 - 5 * (ax - 1)) :
    layerW F 1 + layerW F 2 + (∑ h ∈ Finset.Icc 3 D, layerW F h) ≤
      D * (w_star + r) + 2 * U_card + (∑ h ∈ Finset.Icc 3 D, Us' h) + eH2 := by
  set Δ := w_star + r
  have hΔ_def : Δ = w_star + r := rfl
  set g := w_star - ax
  have hax_g : ax + g = w_star := Nat.add_sub_of_le hax_le
  have hsum_3D_split : ∑ h ∈ Finset.Icc 3 D, layerW F h =
      (∑ h ∈ Finset.Icc 3 (D - 1), layerW F h) + layerW F D := by
    have hsp : Finset.Icc 3 D = insert D (Finset.Icc 3 (D - 1)) := by ext x; simp; omega
    rw [hsp, Finset.sum_insert (by simp; omega), add_comm]
  have hsum_Us_split : ∑ h ∈ Finset.Icc 3 D, Us' h = ∑ h ∈ Finset.Icc 3 (D - 1), Us' h := by
    have hsp : Finset.Icc 3 D = insert D (Finset.Icc 3 (D - 1)) := by ext x; simp; omega
    rw [hsp, Finset.sum_insert (by simp; omega), hUsD, zero_add]
  have hD_mul3 : D * Δ = 3 * Δ + (D - 3) * Δ := by
    have hD3 : 3 + (D - 3) = D := by omega
    calc D * Δ = (3 + (D - 3)) * Δ := by rw [hD3]
      _ = 3 * Δ + (D - 3) * Δ := Nat.add_mul ..
  set C_T' := C_T.erase D
  have h3_in_CT' : 3 ∈ C_T' := Finset.mem_erase.mpr ⟨by omega, h3_in_CT⟩
  have hCT'_sub : C_T' ⊆ Finset.Icc 3 (D - 1) := fun h hh => by
    have h1 := hCT_sub (Finset.mem_of_mem_erase hh)
    have hne := Finset.ne_of_mem_erase hh
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp h1).1, by have := (Finset.mem_Icc.mp h1).2; omega⟩
  have hCT'_le : C_T'.card ≤ D - 3 := by
    have := Finset.card_le_card hCT'_sub; rw [Nat.card_Icc] at this; omega
  have hmul_sub' : ((D - 3) - C_T'.card) * Δ + C_T'.card * Δ = (D - 3) * Δ := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hCT'_le]
  have hUs_split' : (∑ h ∈ Finset.Icc 3 (D - 1) \ C_T', Us' h) + ∑ h ∈ C_T', Us' h =
      ∑ h ∈ Finset.Icc 3 (D - 1), Us' h := by
    rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hCT'_sub]
  have hUs_CT'_ge : U_card ≤ ∑ h ∈ C_T', Us' h := by
    rw [← hUs3]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) h3_in_CT'
  have hsum_3Dm1_part : ∑ h ∈ Finset.Icc 3 (D - 1), layerW F h ≤
      ((D - 3) - C_T'.card) * Δ + (∑ h ∈ Finset.Icc 3 (D - 1) \ C_T', Us' h) + ∑ h ∈ C_T', layerW F h := by
    have hunion : (Finset.Icc 3 (D - 1) \ C_T') ∪ C_T' = Finset.Icc 3 (D - 1) := Finset.sdiff_union_of_subset hCT'_sub
    conv_lhs => rw [← hunion, Finset.sum_union Finset.sdiff_disjoint]
    have h1 : ∑ h ∈ Finset.Icc 3 (D - 1) \ C_T', layerW F h ≤
        ((D - 3) - C_T'.card) * Δ + ∑ h ∈ Finset.Icc 3 (D - 1) \ C_T', Us' h := by
      have hle : ∑ h ∈ Finset.Icc 3 (D - 1) \ C_T', layerW F h ≤
          ∑ h ∈ Finset.Icc 3 (D - 1) \ C_T', (Δ + Us' h) :=
        Finset.sum_le_sum (fun h hh => by
          have hI : h ∈ Finset.Icc 3 D := Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_sdiff.mp hh).1).1,
            le_trans (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hh).1).2 (by omega)⟩
          have hnotC : h ∉ C_T := fun hC => (Finset.mem_sdiff.mp hh).2 (Finset.mem_erase.mpr ⟨by
            have := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hh).1).2; omega, hC⟩)
          exact hWh_out h (Finset.mem_sdiff.mpr ⟨hI, hnotC⟩))
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.card_sdiff,
          Finset.inter_eq_left.mpr hCT'_sub, Nat.card_Icc] at hle
      have hc : D - 1 + 1 - 3 = D - 3 := by omega
      rwa [hc] at hle
    exact Nat.add_le_add_right h1 _
  have hhe_CT' : ∑ h ∈ C_T', layerW F h ≤ C_T'.card * Δ + (∑ h ∈ C_T', Us' h) + C_T'.card * (g + 1) := by
    have hpt : ∀ h ∈ C_T', layerW F h ≤ Δ + Us' h + (g + 1) := fun h hh => by
      have h1 := hWh_in h (Finset.mem_of_mem_erase hh)
      have h2 := he_ub h (hCT_sub (Finset.mem_of_mem_erase hh))
      omega
    have hs := Finset.sum_le_sum hpt
    have hsR : ∑ h ∈ C_T', (Δ + Us' h + (g + 1)) = C_T'.card * Δ + (∑ h ∈ C_T', Us' h) + C_T'.card * (g + 1) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
          smul_eq_mul, smul_eq_mul]
    rwa [hsR] at hs
  have hstar_CT' : (∑ h ∈ C_T', layerW F h) + C_T'.card * (g + r + 1) + 2 * g + 3 * s' + 2 * r + 2 * t ≤
      C_T'.card * Δ + w_star + 1 + U_card + nu := by
    have hsub_sum : ∑ h ∈ C_T', countGe b_x h ≤ ∑ h ∈ Finset.Icc 3 D, countGe b_x h :=
      Finset.sum_le_sum_of_subset (Finset.Subset.trans (Finset.erase_subset D C_T) hCT_sub)
    have hpt : ∀ h ∈ C_T', layerW F h + (g + r + 1) ≤ Δ + countGe b_x h := fun h hh => by
      have h1 := hWh_in h (Finset.mem_of_mem_erase hh); omega
    have hs := Finset.sum_le_sum hpt
    have hsL : ∑ h ∈ C_T', (layerW F h + (g + r + 1)) = (∑ h ∈ C_T', layerW F h) + C_T'.card * (g + r + 1) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    have hsR : ∑ h ∈ C_T', (Δ + countGe b_x h) = C_T'.card * Δ + ∑ h ∈ C_T', countGe b_x h := by
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    rw [hsL, hsR] at hs
    linarith only [hs, hsub_sum, hstar_exp]
  have hsum_3Dm1_2x : 2 * (∑ h ∈ Finset.Icc 3 (D - 1), layerW F h) + (∑ h ∈ C_T', Us' h) +
      2 * g + 3 * s' + 2 * r + 2 * t ≤
      2 * ((D - 3) * Δ) + 2 * (∑ h ∈ Finset.Icc 3 (D - 1), Us' h) + w_star + 1 + U_card + nu := by
    have hmul_gr : C_T'.card * (g + 1) ≤ C_T'.card * (g + r + 1) := Nat.mul_le_mul_left _ (by omega)
    linarith only [hsum_3Dm1_part, hmul_sub', hUs_split', hhe_CT', hstar_CT', hmul_gr]
  have hWD_cases : layerW F D ≤ t ∨ layerW F D ≤ countGe a_top 3 ∨
      (1 ≤ countGe b_x D ∧ layerW F D ≤ ax + countGe b_x D - 1) := by
    rcases le_max_iff.mp hWD_char with h1 | h2
    · rcases le_max_iff.mp h1 with h1a | h1b
      · exact Or.inl h1a
      · exact Or.inr (Or.inl h1b)
    · by_cases hcD0 : countGe b_x D = 0
      · rw [if_pos hcD0] at h2; left; omega
      · rw [if_neg hcD0] at h2; exact Or.inr (Or.inr ⟨by omega, h2⟩)
  have ht1 : (t - 1) + 1 = t := by omega
  rcases hWD_cases with hWD_t | hWD_cD1 | ⟨hcD_pos, hWD_bx⟩
  · -- **Case B.1**: `layerW F D ≤ t`
    have hcb3_lb : g + r + 2 ≤ countGe b_x 3 := by have := hCT_gt 3 h3_in_CT; omega
    have hcb3_sum : countGe b_x 3 ≤ ∑ h ∈ Finset.Icc 3 D, countGe b_x h :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (hCT_sub h3_in_CT)
    have h2t_ub : 2 * t + 1 ≤ w_star + U_card + nu := by
      linarith only [hstar_exp, hcb3_lb, hcb3_sum]
    rw [hsum_3D_split, hsum_Us_split, hD_mul3]
    have h2goal : 2 * (layerW F 1 + layerW F 2 + ((∑ h ∈ Finset.Icc 3 (D - 1), layerW F h) + layerW F D)) ≤
        2 * (3 * Δ + (D - 3) * Δ + 2 * U_card + (∑ h ∈ Finset.Icc 3 (D - 1), Us' h) + eH2) := by
      have h1 : 2 * layerW F 1 ≤ 2 * Δ + 2 * s' + 2 * (t - 1) := by omega
      have h2 : 2 * layerW F 2 ≤ 2 * Δ + 2 * U_card + 2 * tau1 := by omega
      have h4 : 2 * layerW F D ≤ 2 * t := by omega
      have h2w : 2 * w_star ≤ 2 * Δ := by omega
      linarith only [h1, h2, hsum_3Dm1_2x, h4, h2t_ub, hH2_nt, h2w, ht1, hUs_CT'_ge]
    exact div2_le' h2goal
  · -- **Case B.2**: `layerW F D ≤ countGe a_top 3`
    have h2WD_e : 2 * layerW F D + 2 * s' ≤ 2 * r + 1 + 4 * U_card + eH2 := by
      linarith only [hWD_cD1, hc3_a, hΔ_def]
    have h2WD_s : 2 * layerW F D ≤ 2 * Δ + 2 * s' := by linarith only [hWD_cD1, hc3_le_s]
    have h4WD : 4 * layerW F D ≤ 2 * Δ + 2 * r + 1 + 4 * U_card + eH2 := by
      linarith only [h2WD_e, h2WD_s]
    rw [hsum_3D_split, hsum_Us_split, hD_mul3]
    have h4goal : 4 * (layerW F 1 + layerW F 2 + ((∑ h ∈ Finset.Icc 3 (D - 1), layerW F h) + layerW F D)) ≤
        4 * (3 * Δ + (D - 3) * Δ + 2 * U_card + (∑ h ∈ Finset.Icc 3 (D - 1), Us' h) + eH2) := by
      have h1 : 4 * layerW F 1 ≤ 4 * Δ + 4 * s' + 4 * (t - 1) := by omega
      have h2 : 4 * layerW F 2 ≤ 4 * Δ + 4 * U_card + 4 * tau1 := by omega
      have h4e : 4 * tau1 + 2 * nu + eH2 ≤ 4 * eH2 := by linarith only [htau_le_nu, hH2_nt]
      linarith only [h1, h2, hsum_3Dm1_2x, h4WD, hUs_CT'_ge, h4e, ht1, hΔ_def]
    exact div4_le' h4goal
  · -- **Case B.3**: `1 ≤ countGe b_x D` and `layerW F D ≤ ax + countGe b_x D - 1`
    by_cases hS_full : S_card + r ≤ ax - 1
    · exact absurd (hcD_S_full hS_full) (by omega)
    · by_cases hS_mid : S_card ≤ ax - 1
      · -- **Subcase B.3b**: `S_card ≤ ax - 1 < S_card + r`
        have hcD_ub := hcD_S_mid hS_mid (by omega)
        set d := w_star - S_card
        have hd_pos : 1 ≤ d := by omega
        have hd_le_rg : d ≤ r + g := by omega
        have hw_le_5d : w_star ≤ 5 * d + 3 := by omega
        have hWD_drop : layerW F D + d ≤ Δ := by omega
        have hD_not_CT : D ∉ C_T := fun hDC => by
          have h1 := hCT_gt D hDC; omega
        have hCT_eq' : C_T' = C_T := Finset.erase_eq_of_notMem hD_not_CT
        have hUs_CT_ge : U_card ≤ ∑ h ∈ C_T, Us' h := by rwa [← hCT_eq']
        have hsum_3Dm1_CT : ∑ h ∈ Finset.Icc 3 (D - 1), layerW F h ≤
            ((D - 3) - C_T.card) * Δ + (∑ h ∈ Finset.Icc 3 (D - 1) \ C_T, Us' h) + ∑ h ∈ C_T, layerW F h := by
          rwa [hCT_eq'] at hsum_3Dm1_part
        have hmul_sub_CT : ((D - 3) - C_T.card) * Δ + C_T.card * Δ = (D - 3) * Δ := by
          rwa [hCT_eq'] at hmul_sub'
        have hUs_split_CT : (∑ h ∈ Finset.Icc 3 (D - 1) \ C_T, Us' h) + ∑ h ∈ C_T, Us' h =
            ∑ h ∈ Finset.Icc 3 (D - 1), Us' h := by
          rwa [hCT_eq'] at hUs_split'
        have hstar_CT : (∑ h ∈ C_T, layerW F h) + C_T.card * (g + r + 1) + 2 * g + 3 * s' + 2 * r + 2 * t ≤
            C_T.card * Δ + w_star + 1 + U_card + nu := by
          rwa [hCT_eq'] at hstar_CT'
        have hW1_le : layerW F 1 ≤ Δ + s' + (t - 1) := by omega
        rw [hsum_3D_split, hsum_Us_split, hD_mul3, ← hmul_sub_CT, ← hUs_split_CT]
        by_cases hk2 : 2 ≤ C_T.card
        · have h2rg : 2 * (g + r + 1) ≤ C_T.card * (g + r + 1) := Nat.mul_le_mul_right _ hk2
          linarith only [hW1_le, hW2_tau, hsum_3Dm1_CT, hstar_CT, hWD_drop,
            h2rg, hd_le_rg, hw_le_5d, hH2_nt, ht1, hs', hbt_ge2, hUs_CT_ge]
        · have hk1 : C_T.card = 1 := by
            have hpos : 1 ≤ C_T.card := Finset.card_pos.mpr ⟨3, h3_in_CT⟩
            omega
          by_cases h2st : 2 * s' + t ≤ d + 1
          · have hCT_s' : ∑ h ∈ C_T, layerW F h ≤ C_T.card * Δ + s' := by
              have hCT_eq3 : C_T = {3} := Finset.card_eq_one.mp hk1 |> fun ⟨x, hx⟩ => by
                have : 3 = x := Finset.mem_singleton.mp (hx ▸ h3_in_CT); rw [hx, ← this]
              rw [hCT_eq3, Finset.sum_singleton, Finset.card_singleton, one_mul]
              have h1 := hWh_in 3 h3_in_CT; have h2 := hcbx_le2 3 (by decide); omega
            linarith only [hW1_le, hW2_tau, hsum_3Dm1_CT, hCT_s', hWD_drop,
              h2st, hH2_nt, ht1, hUs_CT_ge]
          · have h1rg : 1 * (g + r + 1) = C_T.card * (g + r + 1) := by rw [hk1]
            linarith only [hW1_le, hW2_tau, hsum_3Dm1_CT, hstar_CT, hWD_drop,
              h1rg, hd_le_rg, hw_le_5d, h2st, hH2_nt, ht1, hUs_CT_ge]
      · -- **Subcase B.3c**: `ax - 1 < S_card`
        exact u1_caseB_subcase_B3c hD hrU hs' hbt_ge2 hax_pos hax_le hUs3 hUsD hCT_sub h3_in_CT
          hCT_gt hWh_out hWh_in hcbx_le2 hW1 hW2_tau hs'_le_Utau htau_le_nu hH2_nt
          hstar_exp hS_bound hS_mid hcD_pos hWD_bx hcD_le_rA hA_part

/-- Helper: Any `D`-star of `b_x` in `G \ R` where `R` covers all edges touching `X'` (`X' ⊆ X`) and
gives `R.degree v ≥ 1` for every `v ∈ K_star \ A_RK` MUST either contain a vertex of `X \ X'`
or be centered in `A_RK`. Hence `countGe b_x D ≤ (X \ X').card + A_RK.card`. -/
private lemma countGe_D_le_sdiff_X_add_A {N D : ℕ} (hD : 4 ≤ D)
    {G R : SimpleGraph (Fin N)} {K_star X X' A_RK : Finset (Fin N)}
    (hK : OddDegDComp G D K_star)
    (hHdeg : ∀ v : Fin N, (deleteVertsEdges (delIntEdges G K_star) X).degree v ≤ D - 1)
    (hR_le : R ≤ G)
    (hR_X' : ∀ x y, G.Adj x y → (x ∈ X' ∨ y ∈ X') → R.Adj x y)
    (hR_K : ∀ v ∈ K_star, v ∉ A_RK → ∃ w, R.Adj v w)
    {b : List ℕ} (c : (starForestL b).Copy (G \ R)) :
    countGe b D ≤ (X \ X').card + A_RK.card := by
  let J_D := (Finset.univ : Finset (Fin b.length)).filter (fun j => D ≤ b[j])
  let starV : Fin b.length → Finset (Fin N) := fun j =>
    (Finset.univ : Finset (Fin (b[j] + 1))).image (fun l => c ⟨j, l⟩)
  let J_X := J_D.filter (fun j => (starV j ∩ (X \ X')).Nonempty)
  let J_A := J_D \ J_X
  have hJX_le : J_X.card ≤ (X \ X').card := by
    have hdisj : ∀ i ∈ J_X, ∀ j ∈ J_X, i ≠ j → Disjoint (starV i ∩ (X \ X')) (starV j ∩ (X \ X')) :=
      fun i _ j _ hij => Finset.disjoint_left.mpr (fun w hw1 hw2 => by
        rcases Finset.mem_image.mp (Finset.mem_inter.mp hw1).1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_inter.mp hw2).1 with ⟨_, _, hEq⟩
        exact hij (congrArg Sigma.fst (c.injective hEq)).symm)
    calc J_X.card = ∑ _j ∈ J_X, 1 := by simp
      _ ≤ ∑ j ∈ J_X, (starV j ∩ (X \ X')).card := Finset.sum_le_sum (fun j hj =>
          Finset.card_pos.mpr (Finset.mem_filter.mp hj).2)
      _ = (J_X.biUnion (fun j => starV j ∩ (X \ X'))).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (X \ X').card := Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_right))
  have hJA_le : J_A.card ≤ A_RK.card := by
    have hsub : J_A.image (fun j => c ⟨j, 0⟩) ⊆ A_RK := fun v hv => by
      rcases Finset.mem_image.mp hv with ⟨j, hj, rfl⟩
      have hjD : D ≤ b[j] := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hj).1).2
      have hnot_XX' : ∀ k : Fin (b[j] + 1), c ⟨j, k⟩ ∉ X \ X' := fun k hk =>
        (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hj).1,
          ⟨c ⟨j, k⟩, Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩, hk⟩⟩⟩)
      have hdeg_B : D ≤ (G \ R).degree (c ⟨j, 0⟩) := by
        have hsubN : (Finset.univ : Finset (Fin b[j])).image (fun l => c ⟨j, l.succ⟩) ⊆
            (G \ R).neighborFinset (c ⟨j, 0⟩) := fun w hw => by
          rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
          exact (mem_neighborFinset ..).mpr (c.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) j l))
        have hinj : Function.Injective (fun l : Fin b[j] => c ⟨j, l.succ⟩) := fun l₁ l₂ h =>
          Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2)
        have hc := Finset.card_le_card hsubN
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
            (G \ R).card_neighborFinset_eq_degree] at hc
        exact le_trans hjD hc
      have hnotX : ∀ k : Fin (b[j] + 1), c ⟨j, k⟩ ∉ X := fun k hk => by
        have hnotX' : c ⟨j, k⟩ ∉ X' := fun hk' => by
          refine Fin.cases ?_ (fun l => ?_) k hk'
          · intro h0'
            let l0 : Fin b[j] := ⟨0, by omega⟩
            have hadj := c.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) j l0)
            exact hadj.2 (hR_X' _ _ hadj.1 (Or.inl h0'))
          · intro hl'
            have hadj := c.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) j l)
            exact hadj.2 (hR_X' _ _ hadj.1 (Or.inr hl'))
        exact hnot_XX' k (Finset.mem_sdiff.mpr ⟨hk, hnotX'⟩)
      have hc0K : c ⟨j, 0⟩ ∈ K_star := by
        by_contra hnotK
        have hsubH : (Finset.univ : Finset (Fin b[j])).image (fun l => c ⟨j, l.succ⟩) ⊆
            (deleteVertsEdges (delIntEdges G K_star) X).neighborFinset (c ⟨j, 0⟩) := fun w hw => by
          rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
          have hadj := c.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) j l)
          exact (mem_neighborFinset ..).mpr ⟨(delIntEdges_adj ..).mpr ⟨hadj.1, fun h => hnotK h.1⟩,
            hnotX 0, hnotX l.succ⟩
        have hinj : Function.Injective (fun l : Fin b[j] => c ⟨j, l.succ⟩) := fun l₁ l₂ h =>
          Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2)
        have hc := Finset.card_le_card hsubH
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
            (deleteVertsEdges (delIntEdges G K_star) X).card_neighborFinset_eq_degree] at hc
        have hle := hHdeg (c ⟨j, 0⟩); omega
      by_contra hnotA
      obtain ⟨w0, hw0⟩ := hR_K (c ⟨j, 0⟩) hc0K hnotA
      have hRpos : 1 ≤ R.degree (c ⟨j, 0⟩) := by
        rw [← R.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨w0, (mem_neighborFinset ..).mpr hw0⟩
      have hdisj : Disjoint (R.neighborFinset (c ⟨j, 0⟩)) ((G \ R).neighborFinset (c ⟨j, 0⟩)) :=
        Finset.disjoint_left.mpr (fun w hw1 hw2 => ((mem_neighborFinset ..).mp hw2).2 ((mem_neighborFinset ..).mp hw1))
      have hsubG : R.neighborFinset (c ⟨j, 0⟩) ∪ (G \ R).neighborFinset (c ⟨j, 0⟩) ⊆ G.neighborFinset (c ⟨j, 0⟩) := fun w hw => by
        rcases Finset.mem_union.mp hw with h1 | h2
        · exact (mem_neighborFinset ..).mpr (hR_le ((mem_neighborFinset ..).mp h1))
        · exact (mem_neighborFinset ..).mpr ((mem_neighborFinset ..).mp h2).1
      have hc := Finset.card_le_card hsubG
      rw [Finset.card_union_of_disjoint hdisj, R.card_neighborFinset_eq_degree,
          (G \ R).card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree, hK.hdeg_G _ hc0K] at hc
      omega
    have hinj : Function.Injective (fun j : Fin b.length => c ⟨j, 0⟩) := fun j₁ j₂ h =>
      congrArg Sigma.fst (c.injective h)
    have hc := Finset.card_le_card hsub
    rwa [Finset.card_image_of_injective _ hinj] at hc
  have hpart : J_A.card + J_X.card = J_D.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ J_D)
  have hcnt : countGe b D = J_D.card := countGe_eq_card_fin b D
  omega

/-- **Regime II Case B — Regime B (`X ≠ ∅ ∨ Us 3 ≠ ∅`)**. -/
theorem gap3_leaf2_u1_caseB_nonempty {N D : ℕ} (hD : 4 ≤ D)
    {G : SimpleGraph (Fin N)}
    {F : Finset (List ℕ × List ℕ)} (hF_val : IsValidFam F)
    (hArr_F : ArrowsFam G F)
    {K_star X : Finset (Fin N)} (hK : OddDegDComp G D K_star)
    (hHdeg : ∀ v : Fin N, (deleteVertsEdges (delIntEdges G K_star) X).degree v ≤ D - 1)
    {Us : ℕ → Finset (Fin N)}
    (hUs_deg : ∀ h ∈ Finset.Icc 3 D, ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (if h ≤ D - 1 then Us h else ∅)).degree w ≤ h - 1)
    {a_top b_top a_x b_x : List ℕ}
    (hmem_top : (a_top, b_top) ∈ F) (hmem_x : (a_x, b_x) ∈ F)
    (ha_top_D : a_top[0]'(isValidSeq_length_pos (hF_val _ hmem_top).1) = D)
    (hb_top_2 : b_top[0]'(isValidSeq_length_pos (hF_val _ hmem_top).2) = 2)
    (hb_x_leD : ∀ i : Fin b_x.length, b_x[i] ≤ D)
    (hbt_ge2 : 2 ≤ b_top.length)
    (hax_le : a_x.length ≤ K_star.card / 2)
    (hbx_len : a_x.length + b_x.length = a_top.length + b_top.length)
    (hcbx2 : countGe b_x 2 = (a_top.length - a_x.length) + 1)
    (hW1 : layerW F 1 ≤ a_top.length + b_top.length - 1)
    (hW2_tau : layerW F 2 ≤ K_star.card / 2 + X.card + (Us 3).card +
      tauK (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us 3)) 1)
    {C_T : Finset ℕ} (hCT_sub : C_T ⊆ Finset.Icc 3 D) (h3_in_CT : 3 ∈ C_T)
    (hCT_gt : ∀ h ∈ C_T, K_star.card / 2 + X.card < a_x.length + countGe b_x h - 1)
    (hWh_out : ∀ h ∈ Finset.Icc 3 D \ C_T,
      layerW F h ≤ K_star.card / 2 + X.card + (if h ≤ D - 1 then (Us h).card else 0))
    (hWh_in : ∀ h ∈ C_T, layerW F h ≤ a_x.length + countGe b_x h - 1)
    (hWD_char : layerW F D ≤ max (max b_top.length (countGe a_top 3))
      (if countGe b_x D = 0 then 0 else a_x.length + countGe b_x D - 1))
    (hcaseB : X.card + (Us 3).card +
      matchingNum (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us 3)) <
      a_x.length - 1)
    (hXU_ne : ¬ (X = ∅ ∧ Us 3 = ∅)) :
    layerW F 1 + layerW F 2 + (∑ h ∈ Finset.Icc 3 D, layerW F h) ≤
      D * (K_star.card / 2 + X.card) + 2 * (Us 3).card +
        (∑ h ∈ Finset.Icc 3 (D - 1), (Us h).card) +
        (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us 3)).edgeSet.ncard := by
  set w_star := K_star.card / 2
  set r := X.card
  set U := Us 3
  set H_2 := deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) U
  have hK_card : K_star.card = 2 * w_star + 1 := by have := oddDegDComp_card_eq hK; omega
  have hH2_deg2 : ∀ v : Fin N, H_2.degree v ≤ 2 := fun v => by
    have h1 := hUs_deg 3 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) v
    rw [if_pos (by omega : 3 ≤ D - 1)] at h1; exact h1
  have hrU_pos : 1 ≤ r + U.card := by
    by_contra h0
    exact hXU_ne ⟨Finset.card_eq_zero.mp (by omega), Finset.card_eq_zero.mp (by omega)⟩
  have hs_gt : w_star + r < a_top.length := by
    have h1 := hCT_gt 3 h3_in_CT
    have h2 := ns_countGe_antitone b_x (show 2 ≤ 3 by decide)
    omega
  set s' := a_top.length - (w_star + r)
  have hs'_pos : 1 ≤ s' := Nat.sub_pos_of_lt hs_gt
  have hs_eq : a_top.length = w_star + r + s' := by omega
  obtain ⟨hstar_bx, he_ub⟩ := u1_caseB_bx_star_and_he_ub hD hK hUs_deg
    (hF_val _ hmem_x).1 (hF_val _ hmem_x).2 hb_x_leD (hArr_F _ hmem_x) hax_le hcaseB
  change 2 * b_x.length + countGe b_x 2 + (∑ h ∈ Finset.Icc 3 D, countGe b_x h) +
      (a_x.length - 1 - (r + U.card + matchingNum H_2)) ≤ 2 * w_star + 1 at hstar_bx
  change ∀ h ∈ Finset.Icc 3 D,
      countGe b_x h ≤ r + (if h ≤ D - 1 then (Us h).card else 0) + 2 * (w_star - a_x.length + 1) at he_ub
  have ha_split := a_top_deg2_matching_split_bounds hD hH2_deg2 (hF_val _ hmem_top).1 (hF_val _ hmem_top).2
    ha_top_D (le_of_eq hb_top_2.symm) (hArr_F _ hmem_top)
  have ha_c3 := a_top_deg2_c3_edges_bound hH2_deg2 (hF_val _ hmem_top).1 (hF_val _ hmem_top).2
    (le_of_eq hb_top_2.symm) (hArr_F _ hmem_top)
  have hs'_le_Utau : s' ≤ U.card + tauK H_2 1 := by
    have h1 := ha_split.1; rw [if_neg hXU_ne] at h1
    change 2 * a_top.length + 0 ≤ K_star.card + 2 * r + 2 * U.card + 2 * tauK H_2 1 at h1
    omega
  have htau_le_nu : tauK H_2 1 ≤ matchingNum H_2 := deg_le_two_tauK1_le_matchingNum hH2_deg2
  have hH2_nt : matchingNum H_2 + tauK H_2 1 ≤ H_2.edgeSet.ncard := matchingNum_add_tauK_one_le_edges H_2
  -- Extract dominating set `S` of `K_star` (`5 * S.card ≤ 4 * w_star + 3`) and partial cover `R_K`:
  obtain ⟨S, hS_sub, hS_card, hS_dom⟩ := oddDegDComp_domination_two_fifths hD hK
  -- The dominating set and the deleted vertices bound the number of degree-D blue stars.
  have hcD_of_SX' : ∀ (X' : Finset (Fin N)), S.card + X'.card ≤ a_x.length - 1 →
      countGe b_x D ≤ (X \ X').card := fun X' hSX'_le => by
    let R_SX : SimpleGraph (Fin N) :=
      { Adj := fun x y => G.Adj x y ∧ ((x ∈ K_star ∧ y ∈ K_star ∧ (x ∈ S ∨ y ∈ S)) ∨ x ∈ X' ∨ y ∈ X')
        symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by
          rcases h2 with ⟨hK1, hK2, hS⟩ | hx | hy
          · exact Or.inl ⟨hK2, hK1, hS.symm⟩
          · exact Or.inr (Or.inr hx)
          · exact Or.inr (Or.inl hy)⟩⟩
        loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
    have hR_le : R_SX ≤ G := fun _ _ h => h.1
    have hR_nu : matchingNum R_SX < a_x.length := by
      obtain ⟨M, hMle, hMdeg, hMc⟩ := hasMatchingOfSize_matchingNum R_SX
      have hsub : M.edgeFinset ⊆ (S ∪ X').biUnion (fun v => (M.neighborFinset v).image (fun w => s(v, w))) := by
        intro e he; induction e using Sym2.ind with | _ x y =>
        have hMxy := mem_edgeFinset.mp he
        have hor : x ∈ S ∪ X' ∨ y ∈ S ∪ X' := by
          rcases (hMle hMxy).2 with ⟨_, _, hx | hy⟩ | hx | hy
          · exact Or.inl (Finset.mem_union_left _ hx)
          · exact Or.inr (Finset.mem_union_left _ hy)
          · exact Or.inl (Finset.mem_union_right _ hx)
          · exact Or.inr (Finset.mem_union_right _ hy)
        rcases hor with hx | hy
        · exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image.mpr ⟨y, (mem_neighborFinset ..).mpr hMxy, rfl⟩⟩
        · exact Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_image.mpr ⟨x, (mem_neighborFinset ..).mpr hMxy.symm, Sym2.eq_swap⟩⟩
      have hcov : ((S ∪ X').biUnion (fun v => (M.neighborFinset v).image (fun w => s(v, w)))).card ≤ (S ∪ X').card :=
        Finset.card_biUnion_le.trans (by
          calc ∑ v ∈ S ∪ X', ((M.neighborFinset v).image (fun w => s(v, w))).card
              ≤ ∑ v ∈ S ∪ X', (M.neighborFinset v).card := Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
            _ ≤ ∑ _v ∈ S ∪ X', 1 := Finset.sum_le_sum (fun v _ => by rw [M.card_neighborFinset_eq_degree]; exact hMdeg v)
            _ = (S ∪ X').card := by simp)
      have hc := le_trans (Finset.card_le_card hsub) (le_trans hcov (Finset.card_union_le S X'))
      have hMe : M.edgeFinset.card = M.edgeSet.ncard := by rw [← M.coe_edgeFinset, Set.ncard_coe_finset]
      omega
    have hcB_ex : starForestL b_x ⊑ G \ R_SX := by
      rcases hArr_F _ hmem_x R_SX hR_le with hred | hblue
      · exact absurd hred (not_copy_starForest_of_matchingNum_lt (hF_val _ hmem_x).1 hR_nu)
      · exact hblue
    obtain ⟨cB⟩ := hcB_ex
    have hR_K : ∀ v ∈ K_star, v ∉ (∅ : Finset (Fin N)) → ∃ w, R_SX.Adj v w := fun v hv _ => by
      rcases hS_dom v hv with hvS | ⟨s, hsS, hsv⟩
      · have hK_ge2 : 2 ≤ K_star.card := by omega
        obtain ⟨u, hu, w, hw, huw⟩ := hK.hconn {v} (K_star.erase v)
          (by rw [Finset.singleton_union, Finset.insert_erase hv])
          (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase v K_star))
          (Finset.singleton_nonempty v)
          (Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hv]; omega))
        have huv : u = v := Finset.mem_singleton.mp hu
        subst huv
        exact ⟨w, huw, Or.inl ⟨hv, Finset.mem_of_mem_erase hw, Or.inl hvS⟩⟩
      · exact ⟨s, hsv.symm, Or.inl ⟨hv, hS_sub hsS, Or.inr hsS⟩⟩
    have hbd := countGe_D_le_sdiff_X_add_A (A_RK := ∅) hD hK hHdeg hR_le
      (fun _ _ hGxy hor => ⟨hGxy, Or.inr hor⟩) hR_K cB
    simpa only [Finset.card_empty, add_zero] using hbd
  -- Partial cover `R_K` for `countGe b_x D ≤ r + A_RK.card`:
  obtain ⟨R_K, hRK_le, hRK_nu, _, hRK_part⟩ := oddDegDComp_partial_cover_bound hD hK (a_x.length - 1)
  have hRK_le_G : R_K ≤ G := fun _ _ h => (hRK_le h).2.2
  have hcB_RK : starForestL b_x ⊑ G \ R_K := by
    rcases hArr_F _ hmem_x R_K hRK_le_G with hred | hblue
    · exact absurd hred (not_copy_starForest_of_matchingNum_lt (hF_val _ hmem_x).1
        (lt_of_le_of_lt hRK_nu (Nat.sub_lt (isValidSeq_length_pos (hF_val _ hmem_x).1) Nat.one_pos)))
    · exact hblue
  obtain ⟨cB_RK⟩ := hcB_RK
  set A_RK := K_star.filter (fun v => R_K.degree v = 0)
  have hcD_le_rA : countGe b_x D ≤ r + A_RK.card := by
    have hbd := countGe_D_le_sdiff_X_add_A (X' := ∅) (A_RK := A_RK) hD hK hHdeg hRK_le_G
      (fun _ _ _ hor => by simp at hor)
      (fun v hv hnotA => by
        have hne : R_K.degree v ≠ 0 := fun h0 => hnotA (Finset.mem_filter.mpr ⟨hv, h0⟩)
        have hpos : 0 < (R_K.neighborFinset v).card := by
          rw [R_K.card_neighborFinset_eq_degree]; exact Nat.pos_of_ne_zero hne
        obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
        exact ⟨w, (mem_neighborFinset ..).mp hw⟩) cB_RK
    simpa only [Finset.sdiff_empty] using hbd
  let Us' : ℕ → ℕ := fun h => if h ≤ D - 1 then (Us h).card else 0
  have hsum_Us'_eq : ∑ h ∈ Finset.Icc 3 D, Us' h = ∑ h ∈ Finset.Icc 3 (D - 1), (Us h).card := by
    have hsp : Finset.Icc 3 D = insert D (Finset.Icc 3 (D - 1)) := by ext x; simp; omega
    rw [hsp, Finset.sum_insert (by simp; omega)]
    have hD0 : Us' D = 0 := if_neg (by omega)
    rw [hD0, zero_add]
    exact Finset.sum_congr rfl (fun h hh => if_pos (Finset.mem_Icc.mp hh).2)
  rw [← hsum_Us'_eq]
  have hax_pos : 1 ≤ a_x.length := isValidSeq_length_pos (hF_val _ hmem_x).1
  have hax_g : a_x.length + (w_star - a_x.length) = w_star := Nat.add_sub_of_le hax_le
  have hbx_eq : b_x.length = (w_star - a_x.length) + s' + r + b_top.length := by linarith only [hbx_len, hax_g, hs_eq]
  have hcbx2_eq : countGe b_x 2 = (w_star - a_x.length) + s' + r + 1 := by
    have hsub : a_top.length - a_x.length = (w_star - a_x.length) + s' + r :=
      Nat.sub_eq_of_eq_add (by linarith only [hs_eq, hax_g])
    rw [hcbx2, hsub]
  have hdel_eq : (a_x.length - 1 - (r + U.card + matchingNum H_2)) + r + U.card + matchingNum H_2 +
      (w_star - a_x.length) + 1 = w_star := by
    have h1 : (a_x.length - 1 - (r + U.card + matchingNum H_2)) + (r + U.card + matchingNum H_2) = a_x.length - 1 :=
      Nat.sub_add_cancel (le_of_lt hcaseB)
    have h2 : (a_x.length - 1) + 1 = a_x.length := Nat.sub_add_cancel hax_pos
    linarith only [h1, h2, hax_g]
  have h2K1 : 2 * K_star.card + 1 = 4 * w_star + 3 := by linarith only [hK_card]
  exact u1_caseB_nonempty_arith (a_top := a_top) (b_x := b_x) (Us' := Us') (S_card := S.card)
    hD hrU_pos hs'_pos hbt_ge2 hax_pos hax_le
    (if_pos (by omega : 3 ≤ D - 1)) (if_neg (by omega : ¬ D ≤ D - 1))
    hCT_sub h3_in_CT hCT_gt hWh_out hWh_in he_ub
    (fun h hh => by have := ns_countGe_antitone b_x hh; rw [hcbx2, hs_eq] at this; exact this)
    (by rwa [← hs_eq]) hW2_tau hWD_char hs'_le_Utau htau_le_nu hH2_nt
    (by rw [← hs_eq, ← hK_card]; exact ha_c3)
    (by rw [← hs_eq]; exact List.length_filter_le ..)
    (by linarith only [hstar_bx, hbx_eq, hcbx2_eq, hdel_eq])
    (by linarith only [hS_card, h2K1])
    (fun hle => by
      have h0 := hcD_of_SX' X hle
      rw [Finset.sdiff_self, Finset.card_empty] at h0; exact Nat.eq_zero_of_le_zero h0)
    (fun hle hlt => by
      have hsub_le : a_x.length - 1 - S.card ≤ X.card := by omega
      obtain ⟨X', hX'_sub, hX'_card⟩ := Finset.exists_subset_card_eq hsub_le
      have hbd := hcD_of_SX' X' (by omega)
      have hcard_sdiff : (X \ X').card = r - (a_x.length - 1 - S.card) := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hX'_sub, hX'_card]
      rwa [hcard_sdiff] at hbd)
    hcD_le_rA
    (by rw [← h2K1]; exact hRK_part)

/-- With a positive extraction size, the nonempty Case B bound pays the target. -/
theorem gap3_leaf2_u1_caseB_of_pos {N D : ℕ} (hD : 4 ≤ D)
    {G : SimpleGraph (Fin N)}
    {F : Finset (List ℕ × List ℕ)} (hF_val : IsValidFam F) (hell : ellFam F 2 = D + 1)
    (hArr_F : ArrowsFam G F)
    {K_star X : Finset (Fin N)} (hK : OddDegDComp G D K_star)
    (hHdeg : ∀ v : Fin N, (deleteVertsEdges (delIntEdges G K_star) X).degree v ≤ D - 1)
    {Us : ℕ → Finset (Fin N)}
    (hUs_deg : ∀ h ∈ Finset.Icc 3 D, ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (if h ≤ D - 1 then Us h else ∅)).degree w ≤ h - 1)
    (hUs_e : 2 * (Us 3).card + (∑ h ∈ Finset.Icc 3 (D - 1), (Us h).card) +
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us 3)).edgeSet.ncard ≤
      (deleteVertsEdges (delIntEdges G K_star) X).edgeSet.ncard)
    (hG_lb : D * (K_star.card / 2 + X.card) + (D - bdryDef G D K_star) / 2 +
      (deleteVertsEdges (delIntEdges G K_star) X).edgeSet.ncard ≤ G.edgeSet.ncard)
    (hWtop : layerW F (D + 1) ≤ (D - bdryDef G D K_star) / 2)
    {a_top b_top a_x b_x : List ℕ}
    (hmem_top : (a_top, b_top) ∈ F) (hmem_x : (a_x, b_x) ∈ F)
    (ha_top_D : a_top[0]'(isValidSeq_length_pos (hF_val _ hmem_top).1) = D)
    (hb_top_2 : b_top[0]'(isValidSeq_length_pos (hF_val _ hmem_top).2) = 2)
    (hb_x_leD : ∀ i : Fin b_x.length, b_x[i] ≤ D)
    (hbt_ge2 : 2 ≤ b_top.length)
    (hax_le : a_x.length ≤ K_star.card / 2)
    (hbx_len : a_x.length + b_x.length = a_top.length + b_top.length)
    (hcbx2 : countGe b_x 2 = (a_top.length - a_x.length) + 1)
    (hW1 : layerW F 1 ≤ a_top.length + b_top.length - 1)
    (hW2_tau : layerW F 2 ≤ K_star.card / 2 + X.card + (Us 3).card +
      tauK (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us 3)) 1)
    {C_T : Finset ℕ} (hCT_sub : C_T ⊆ Finset.Icc 3 D) (h3_in_CT : 3 ∈ C_T)
    (hCT_gt : ∀ h ∈ C_T, K_star.card / 2 + X.card < a_x.length + countGe b_x h - 1)
    (hWh_out : ∀ h ∈ Finset.Icc 3 D \ C_T,
      layerW F h ≤ K_star.card / 2 + X.card + (if h ≤ D - 1 then (Us h).card else 0))
    (hWh_in : ∀ h ∈ C_T, layerW F h ≤ a_x.length + countGe b_x h - 1)
    (hWD_char : layerW F D ≤ max (max b_top.length (countGe a_top 3))
      (if countGe b_x D = 0 then 0 else a_x.length + countGe b_x D - 1))
    (hcaseB : X.card + (Us 3).card +
      matchingNum (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us 3)) <
      a_x.length - 1) (hX_pos : 0 < X.card) :
    targetLFam F ≤ G.edgeSet.ncard := by
  have hLF_eq : targetLFam F = layerW F 1 + layerW F 2 + (∑ h ∈ Finset.Icc 3 D, layerW F h) + layerW F (D + 1) := by
    rw [targetLFam_eq_sum_layerW_D hF_val hell]
    have hsp1 : Finset.Icc 1 (D + 1) = insert (D + 1) (Finset.Icc 1 D) := by ext x; simp; omega
    have hsp2 : Finset.Icc 1 D = insert 1 (insert 2 (Finset.Icc 3 D)) := by ext x; simp; omega
    rw [hsp1, Finset.sum_insert (by simp), hsp2, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    omega
  have hX_ne := Finset.card_pos.mp hX_pos
  have hmain := gap3_leaf2_u1_caseB_nonempty hD hF_val hArr_F hK hHdeg hUs_deg
    hmem_top hmem_x ha_top_D hb_top_2 hb_x_leD hbt_ge2 hax_le hbx_len hcbx2
    hW1 hW2_tau hCT_sub h3_in_CT hCT_gt hWh_out hWh_in hWD_char hcaseB
    (fun h => hX_ne.ne_empty h.1)
  linarith only [hLF_eq, hmain, hUs_e, hG_lb, hWtop]

end Erdos561
