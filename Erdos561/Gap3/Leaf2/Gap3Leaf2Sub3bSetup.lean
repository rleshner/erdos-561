module

public import Erdos561.Gap3.Core.Gap3CaseIICHelpers
public import Erdos561.Gap3.Leaf2.Gap3Leaf2Sub3Common

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-- Setup lemma for Subgoal 3b: proves `sp` bounds, `T_A.Nonempty`, `T_A ⊆ Icc 3 (D - 1)`,
trapped `(c3, t)` bounds, `hTA_gt`, and `EA`/`ET` relations. -/
theorem sub3b_setup
    {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d x₀ x_star : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hx₀S : x₀ ∈ S) (hx_S : x_star ∈ S)
    {a_top b_top : List ℕ} (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (hmem_x : (n.drop x_star, m.drop (d - x_star)) ∈ shiftFam n m d S 0)
    (ha_eq : a_top = n.drop x₀) (hb_eq : b_top = m.drop (d - x₀))
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    (hcaD1 : countGe a_top D = 1) (hcb2 : countGe b_top 2 = 1)
    {K_star X : Finset (Fin N)}
    (hArr_F' : ArrowsFam (deleteVertsEdges (delIntEdges G K_star) X)
      (shiftFam n m (d + (K_star.card / 2 + X.card)) (finsetAdd S (achievableSet [K_star] X)) 0))
    {Us : ℕ → Finset (Fin N)}
    (hUs_deg_3D : ∀ h ∈ Finset.Icc 3 D, ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (if h ≤ D - 1 then Us h else ∅)).degree w ≤ h - 1)
    (hc2_le_Δ : countGe a_top 2 ≤ K_star.card / 2 + X.card)
    (hax_le : (n.drop x_star).length ≤ K_star.card / 2)
    (hx_max' : ∀ y ∈ S, x₀ < y → (n.drop y, m.drop (d - y)) ∈ shiftFam n m d S 0 →
      (n.drop y).length ≤ K_star.card / 2 → y ≤ x_star)
    (hcbx2 : countGe (m.drop (d - x_star)) 2 = (a_top.length - (n.drop x_star).length) + 1)
    (hChitT : ∃ h ∈ Finset.Icc 3 D,
      max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1)) < layerW (shiftFam n m d S 0) h ∧
      (K_star.card / 2 + X.card) +
        layerW (shiftFam n m (d + (K_star.card / 2 + X.card)) (finsetAdd S (achievableSet [K_star] X)) 0) h <
        layerW (shiftFam n m d S 0) h)
    (hnot_out : ¬ ∀ h ∈ Finset.Icc 3 D \
      (Finset.Icc 3 D).filter (fun h =>
        K_star.card / 2 + X.card < (n.drop x_star).length + countGe (m.drop (d - x_star)) h - 1 ∧
        layerW (shiftFam n m d S 0) h ≤ (n.drop x_star).length + countGe (m.drop (d - x_star)) h - 1),
      layerW (shiftFam n m d S 0) h ≤ K_star.card / 2 + X.card + (if h ≤ D - 1 then (Us h).card else 0)) :
    let F := shiftFam n m d S 0
    let w := K_star.card / 2; let r := X.card; let Δ := w + r
    let H_2 := deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us 3)
    let Us' : ℕ → ℕ := fun h => if h ≤ D - 1 then (Us h).card else 0
    let C_T := (Finset.Icc 3 D).filter (fun h =>
      Δ + Us' h < layerW F h ∧ layerW F h ≤ (n.drop x_star).length + countGe (m.drop (d - x_star)) h - 1)
    let T_A := (Finset.Icc 3 D \ C_T).filter (fun h => Δ + Us' h < layerW F h)
    (a_top.length ≤ Δ + (Us 3).card + tauK H_2 1) ∧
    (Δ < a_top.length) ∧
    (T_A.Nonempty ∧ T_A ⊆ Finset.Icc 3 (D - 1)) ∧
    (∀ h ∈ T_A, layerW F h ≤ countGe a_top h + b_top.length - 1) ∧
    (∀ h ∈ T_A, 1 + r + (Us h).card < countGe a_top h) ∧
    (r < countGe a_top 3 ∧ r < b_top.length ∧ b_top.length ≤ w ∧ w + r + 2 ≤ countGe a_top 3 + b_top.length) ∧
    (1 ≤ ∑ h ∈ T_A, (layerW F h - Δ - Us' h) ∧
      1 ≤ ∑ h ∈ T_A, (countGe a_top h - 1 - r - (Us h).card) ∧
      (∑ h ∈ T_A, (layerW F h - Δ - Us' h)) + w ≤ b_top.length + ∑ h ∈ T_A, (countGe a_top h - 1 - r - (Us h).card)) := by
  intro F w r Δ H_2 Us' C_T T_A
  set H := deleteVertsEdges (delIntEdges G K_star) X
  set F' := shiftFam n m (d + Δ) (finsetAdd S (achievableSet [K_star] X)) 0
  have hF_val : IsValidFam F := isValidFam_shiftFam hn hm d S 0
  have ha_val : IsValidSeq a_top := (hF_val _ hmem).1
  have hb_val : IsValidSeq b_top := (hF_val _ hmem).2
  have hF'_val : IsValidFam F' := isValidFam_shiftFam hn hm (d + Δ) (finsetAdd S (achievableSet [K_star] X)) 0
  have hW2_F' : layerW F' 2 ≤ (Us 3).card + tauK H_2 1 := by
    have h1 := layerW_two_le_tauK1 hF'_val hArr_F'
    have h2 := tauK_one_le_add_deleteVertsEdges H (Us 3)
    change layerW F' 2 ≤ tauK H 1 at h1; change tauK H 1 ≤ (Us 3).card + tauK H_2 1 at h2
    linarith only [h1, h2]
  have ha_len_le : a_top.length ≤ Δ + (Us 3).card + tauK H_2 1 := by
    by_cases hle : a_top.length ≤ Δ; · linarith only [hle]
    push Not at hle
    have hc1 : countGe a_top 1 = a_top.length := ns_countGe_one_eq_length ha_val
    have hdrop := sub3_layerW_drop_of_achievable hn hm hS hmem (h := 2) (u := 1) (v := 2)
      (by decide) le_rfl (by decide) (by decide) (sub3_delta_mem_achievable K_star X)
      (by rw [hc1]; exact hle) (by rw [hcb2, Nat.sub_self]; exact Nat.zero_lt_one)
    rw [hc1, hcb2] at hdrop; change a_top.length + 1 - 1 ≤ Δ + layerW F' 2 at hdrop
    clear * - hdrop hW2_F'; omega
  have hWh_cases := sub3_Wh_cases (D := D) hn hm hS hx₀S hx_S hmem hmem_x ha_eq hb_eq hb2 hcb2 hax_le hx_max'
  have hsp_pos : Δ < a_top.length := by
    rcases hChitT with ⟨h₀, hh₀I, hh₀C, hh₀T⟩
    change max (countGe a_top h₀ + b_top.length - 1) (countGe a_top (h₀ - 1)) < layerW F h₀ at hh₀C
    change Δ + layerW F' h₀ < layerW F h₀ at hh₀T
    rcases hWh_cases h₀ hh₀I with h1 | h2 | h3
    · change layerW F h₀ ≤ countGe a_top 2 at h1; clear * - h1 hh₀T hc2_le_Δ; omega
    · change layerW F h₀ ≤ countGe a_top h₀ + b_top.length - 1 at h2; clear * - h2 hh₀C; omega
    · change layerW F h₀ ≤ (n.drop x_star).length + countGe (m.drop (d - x_star)) h₀ - 1 at h3
      have hcb_le := ns_countGe_antitone (m.drop (d - x_star)) (show 2 ≤ h₀ by have := (Finset.mem_Icc.mp hh₀I).1; clear * - this; omega)
      clear * - h3 hh₀T hcb_le hcbx2 hax_le; omega
  have hF'_le_Us : ∀ h ∈ Finset.Icc 3 D, layerW F' h ≤ Us' h := fun h hh => by
    have hdic := layerW_F'_dichotomy (W_h := if h ≤ D - 1 then Us h else ∅) hn hm hS hArr_F'
      hx₀S hb_val ha_eq hb_eq hb2 hcb2 (Finset.mem_Icc.mp hh).1 (hUs_deg_3D h hh)
    rcases hdic with h1 | h2
    · have hEq : (if h ≤ D - 1 then Us h else ∅).card = Us' h := by dsimp only [Us']; split_ifs <;> simp
      change layerW F' h ≤ _ at h1; linarith only [h1, hEq]
    · have hca_le := ns_countGe_antitone a_top (show 2 ≤ h - 1 by have := (Finset.mem_Icc.mp hh).1; clear * - this; omega)
      change Δ + layerW F' h ≤ max (countGe a_top (h - 1)) (countGe a_top 2 - 1) at h2
      clear * - h2 hca_le hc2_le_Δ; omega
  have hTA_ne : T_A.Nonempty := by
    push Not at hnot_out
    rcases hnot_out with ⟨h₁, hh₁_sd, hgt⟩
    rcases Finset.mem_sdiff.mp hh₁_sd with ⟨hh₁I, hh₁_not⟩
    refine ⟨h₁, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hh₁I, fun hC => hh₁_not ?_⟩, hgt⟩⟩
    rcases (Finset.mem_filter.mp hC).2 with ⟨h1, h2⟩
    exact Finset.mem_filter.mpr ⟨hh₁I, by clear * - h1 h2; omega, h2⟩
  have hTA_ub : ∀ h ∈ T_A, layerW F h ≤ countGe a_top h + b_top.length - 1 := fun h hh => by
    rcases Finset.mem_filter.mp hh with ⟨hsd, hgt⟩
    rcases Finset.mem_sdiff.mp hsd with ⟨hhI, hnotCT⟩
    have hnot_ax : (n.drop x_star).length + countGe (m.drop (d - x_star)) h - 1 < layerW F h := by
      by_contra hle; push Not at hle; exact hnotCT (Finset.mem_filter.mpr ⟨hhI, hgt, hle⟩)
    rcases hWh_cases h hhI with h1 | h2 | h3
    · change layerW F h ≤ countGe a_top 2 at h1; clear * - h1 hgt hc2_le_Δ; omega
    · exact h2
    · change layerW F h ≤ (n.drop x_star).length + countGe (m.drop (d - x_star)) h - 1 at h3; linarith only [h3, hnot_ax]
  have hTA_trap : ∀ h ∈ T_A,
      r < countGe a_top h ∧ countGe a_top h ≤ w ∧ r < b_top.length ∧ b_top.length ≤ w := fun h hh => by
    have hhI : h ∈ Finset.Icc 3 D := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hh).1).1
    have hgt : Δ + Us' h < layerW F h := (Finset.mem_filter.mp hh).2
    have hub := hTA_ub h hh
    have hF'h := hF'_le_Us h hhI
    have hca_pos : 1 ≤ countGe a_top h := le_trans (le_of_eq hcaD1.symm) (ns_countGe_antitone a_top (Finset.mem_Icc.mp hhI).2)
    have hbt_pos : 1 ≤ b_top.length := isValidSeq_length_pos hb_val
    have htr := single_K_trapped_bounds (K_star := K_star) (X := X) hca_pos hbt_pos
      (by clear * - hgt hub; omega) (fun y hyA hya hyb => by
        have hc1b : countGe b_top 1 = b_top.length := ns_countGe_one_eq_length hb_val
        have hdrop := sub3_layerW_drop_of_achievable hn hm hS hmem (h := h) (u := h) (v := 1)
          (by have := (Finset.mem_Icc.mp hhI).1; clear * - this; omega)
          (by have := (Finset.mem_Icc.mp hhI).1; clear * - this; omega) le_rfl
          (by have := (Finset.mem_Icc.mp hhI).1; clear * - this; omega) hyA hya (by rw [hc1b]; exact hyb)
        rw [hc1b] at hdrop; change countGe a_top h + b_top.length - 1 ≤ Δ + layerW F' h at hdrop
        clear * - hdrop hgt hub hF'h; omega)
    exact ⟨htr.1, htr.2.1, htr.2.2.1, htr.2.2.2⟩
  have hTA_sub_D1 : T_A ⊆ Finset.Icc 3 (D - 1) := fun h hh => by
    have hhI : h ∈ Finset.Icc 3 D := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hh).1).1
    have hneD : h ≠ D := fun hEq => by
      have hhD : D ∈ T_A := hEq ▸ hh
      have hgt : Δ + Us' D < layerW F D := (Finset.mem_filter.mp hhD).2
      have hub := hTA_ub D hhD; rw [hcaD1] at hub
      have htw := (hTA_trap D hhD).2.2.2
      clear * - hgt hub htw; omega
    rcases Finset.mem_Icc.mp hhI with ⟨h3, hleD⟩
    exact Finset.mem_Icc.mpr ⟨h3, (Nat.le_sub_iff_add_le ((by decide : 1 ≤ 4).trans hD)).2
      (Nat.succ_le_of_lt (lt_of_le_of_ne hleD hneD))⟩
  have hTA_gt : ∀ h ∈ T_A, 1 + r + (Us h).card < countGe a_top h := fun h hh => by
    have hgt : Δ + Us' h < layerW F h := (Finset.mem_filter.mp hh).2
    have hD1 : h ≤ D - 1 := (Finset.mem_Icc.mp (hTA_sub_D1 hh)).2
    have hu : Us' h = (Us h).card := if_pos hD1
    have hub := hTA_ub h hh; have htw := (hTA_trap h hh).2.2.2
    clear * - hgt hu hub htw; omega
  have ⟨h0, hh0⟩ := hTA_ne
  have htrap0 := hTA_trap h0 hh0
  have hc3_ge0 : countGe a_top h0 ≤ countGe a_top 3 := ns_countGe_antitone a_top (Finset.mem_Icc.mp (hTA_sub_D1 hh0)).1
  have hgt0 : Δ + Us' h0 < layerW F h0 := (Finset.mem_filter.mp hh0).2
  have hub0 := hTA_ub h0 hh0
  have htr_c3t : r < countGe a_top 3 ∧ r < b_top.length ∧ b_top.length ≤ w ∧ w + r + 2 ≤ countGe a_top 3 + b_top.length :=
    ⟨by clear * - htrap0 hc3_ge0; omega, htrap0.2.2.1, htrap0.2.2.2, by clear * - hgt0 hub0 hc3_ge0; omega⟩
  have hEA_pos : 1 ≤ ∑ h ∈ T_A, (layerW F h - Δ - Us' h) := by
    have h1 := Finset.single_le_sum (f := fun h => layerW F h - Δ - Us' h) (fun _ _ => Nat.zero_le _) hh0
    exact le_trans (by clear * - hgt0; omega) h1
  have hET_pos : 1 ≤ ∑ h ∈ T_A, (countGe a_top h - 1 - r - (Us h).card) := by
    have h1 := Finset.single_le_sum (f := fun h => countGe a_top h - 1 - r - (Us h).card) (fun _ _ => Nat.zero_le _) hh0
    have h2 := hTA_gt h0 hh0
    exact le_trans (by clear * - h2; omega) h1
  have hEA_ET : (∑ h ∈ T_A, (layerW F h - Δ - Us' h)) + w ≤ b_top.length + ∑ h ∈ T_A, (countGe a_top h - 1 - r - (Us h).card) := by
    have hpt : ∀ h ∈ T_A, (layerW F h - Δ - Us' h) + (w - b_top.length) ≤ countGe a_top h - 1 - r - (Us h).card := fun h hh => by
      have hD1 : h ≤ D - 1 := (Finset.mem_Icc.mp (hTA_sub_D1 hh)).2
      have hu : Us' h = (Us h).card := if_pos hD1
      have hgt : Δ + Us' h < layerW F h := (Finset.mem_filter.mp hh).2
      have hub := hTA_ub h hh; have htw := htr_c3t.2.2.1
      clear * - hu hgt hub htw; omega
    have hsum := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hsum
    have hmul : w - b_top.length ≤ T_A.card * (w - b_top.length) :=
      Nat.le_mul_of_pos_left _ (Finset.card_pos.mpr hTA_ne)
    have htw := htr_c3t.2.2.1
    clear * - hsum hmul htw; omega
  exact ⟨ha_len_le, hsp_pos, ⟨hTA_ne, hTA_sub_D1⟩, hTA_ub, hTA_gt, htr_c3t, ⟨hEA_pos, hET_pos, hEA_ET⟩⟩

end Erdos561
