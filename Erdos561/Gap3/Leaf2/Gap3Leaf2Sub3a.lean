module

public import Erdos561.Gap3.Core.Gap3CaseIICHelpers
public import Erdos561.Gap3.Arith.Gap3Leaf2Sub3aArith
public import Erdos561.Gap3.Leaf2.Gap3Leaf2Sub3Blue
public import Erdos561.Gap3.Leaf2.Gap3Leaf2Sub3Common

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-- Initial `W_2`, `(c_2, t)` trapped bounds, and `Δ < a_top.length` for Subgoal 3a. -/
private lemma sub3a_setup
    {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d x₀ x_star : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hx₀S : x₀ ∈ S) (hx_S : x_star ∈ S)
    {a_top b_top : List ℕ} (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (hmem_x : (n.drop x_star, m.drop (d - x_star)) ∈ shiftFam n m d S 0)
    (ha_eq : a_top = n.drop x₀) (hb_eq : b_top = m.drop (d - x₀))
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    (hcaD1 : countGe a_top D = 1) (hcb2 : countGe b_top 2 = 1) (hbt_ge2 : 2 ≤ b_top.length)
    (hW2_max : layerW (shiftFam n m d S 0) 2 ≤ max (countGe a_top 2 + b_top.length - 1) a_top.length)
    {K_star X : Finset (Fin N)}
    (hArr_F' : ArrowsFam (deleteVertsEdges (delIntEdges G K_star) X)
      (shiftFam n m (d + (K_star.card / 2 + X.card)) (finsetAdd S (achievableSet [K_star] X)) 0))
    {U : Finset (Fin N)}
    (hax_le : (n.drop x_star).length ≤ K_star.card / 2)
    (hx_max' : ∀ y ∈ S, x₀ < y → (n.drop y, m.drop (d - y)) ∈ shiftFam n m d S 0 →
      (n.drop y).length ≤ K_star.card / 2 → y ≤ x_star)
    (hcbx2 : countGe (m.drop (d - x_star)) 2 = (a_top.length - (n.drop x_star).length) + 1)
    (hChitT : ∃ h ∈ Finset.Icc 3 D,
      max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1)) < layerW (shiftFam n m d S 0) h ∧
      (K_star.card / 2 + X.card) +
        layerW (shiftFam n m (d + (K_star.card / 2 + X.card)) (finsetAdd S (achievableSet [K_star] X)) 0) h <
        layerW (shiftFam n m d S 0) h)
    (hW2_gt : K_star.card / 2 + X.card + U.card +
      tauK (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) U) 1 <
      layerW (shiftFam n m d S 0) 2) :
    let F := shiftFam n m d S 0
    let w := K_star.card / 2; let r := X.card; let Δ := w + r
    let H_2 := deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) U
    (a_top.length ≤ Δ + U.card + tauK H_2 1) ∧
    (layerW F 2 ≤ countGe a_top 2 + b_top.length - 1) ∧
    (r < countGe a_top 2 ∧ countGe a_top 2 ≤ w ∧ r < b_top.length ∧ b_top.length ≤ w) ∧
    (Δ < a_top.length) := by
  intro F w r Δ H_2
  set H := deleteVertsEdges (delIntEdges G K_star) X
  set F' := shiftFam n m (d + Δ) (finsetAdd S (achievableSet [K_star] X)) 0
  have hF_val : IsValidFam F := isValidFam_shiftFam hn hm d S 0
  have ha_val := (hF_val _ hmem).1; have hb_val := (hF_val _ hmem).2
  have hF'_val : IsValidFam F' := isValidFam_shiftFam hn hm (d + Δ) (finsetAdd S (achievableSet [K_star] X)) 0
  change layerW F 2 ≤ max (countGe a_top 2 + b_top.length - 1) a_top.length at hW2_max
  change Δ + U.card + tauK H_2 1 < layerW F 2 at hW2_gt
  have hW2_F' : layerW F' 2 ≤ U.card + tauK H_2 1 := by
    have h1 := layerW_two_le_tauK1 hF'_val hArr_F'
    have h2 := tauK_one_le_add_deleteVertsEdges H U
    change layerW F' 2 ≤ tauK H 1 at h1; change tauK H 1 ≤ U.card + tauK H_2 1 at h2; omega
  have ha_len_le : a_top.length ≤ Δ + U.card + tauK H_2 1 := by
    by_cases hle : a_top.length ≤ Δ
    · omega
    · push Not at hle
      have hc1 : countGe a_top 1 = a_top.length := ns_countGe_one_eq_length ha_val
      have hdrop := sub3_layerW_drop_of_achievable hn hm hS hmem (h := 2) (u := 1) (v := 2)
        (by omega) le_rfl (by omega) (by omega) (sub3_delta_mem_achievable K_star X)
        (by rw [hc1]; exact hle) (by omega)
      rw [hc1, hcb2] at hdrop; change a_top.length + 1 - 1 ≤ Δ + layerW F' 2 at hdrop; omega
  have hW2_c2t : layerW F 2 ≤ countGe a_top 2 + b_top.length - 1 := by omega
  have hc2_pos : 1 ≤ countGe a_top 2 := by
    have := ns_countGe_antitone a_top (show 2 ≤ D by omega); omega
  have hc2t_tr : r < countGe a_top 2 ∧ countGe a_top 2 ≤ w ∧ r < b_top.length ∧ b_top.length ≤ w := by
    have htr := single_K_trapped_bounds (K_star := K_star) (X := X)
      hc2_pos (show 1 ≤ b_top.length by omega)
      (show w + r < countGe a_top 2 + b_top.length - 1 by omega)
      (fun y hyA hya hyb => by
        have hc1b : countGe b_top 1 = b_top.length := ns_countGe_one_eq_length hb_val
        have hdrop := sub3_layerW_drop_of_achievable hn hm hS hmem (h := 2) (u := 2) (v := 1)
          (by omega) (by omega) le_rfl (by omega) hyA hya (by rw [hc1b]; exact hyb)
        rw [hc1b] at hdrop; change countGe a_top 2 + b_top.length - 1 ≤ Δ + layerW F' 2 at hdrop; omega)
    exact ⟨htr.1, htr.2.1, htr.2.2.1, htr.2.2.2⟩
  have hWh_cases := sub3_Wh_cases (D := D) hn hm hS hx₀S hx_S hmem hmem_x ha_eq hb_eq hb2 hcb2 hax_le hx_max'
  have hsp_pos : Δ < a_top.length := by
    rcases hChitT with ⟨h₀, hh₀I, hh₀C, hh₀T⟩
    change max (countGe a_top h₀ + b_top.length - 1) (countGe a_top (h₀ - 1)) < layerW F h₀ at hh₀C
    change Δ + layerW F' h₀ < layerW F h₀ at hh₀T
    rcases hWh_cases h₀ hh₀I with h1 | h2 | h3
    · change layerW F h₀ ≤ countGe a_top 2 at h1; omega
    · change layerW F h₀ ≤ countGe a_top h₀ + b_top.length - 1 at h2; omega
    · change layerW F h₀ ≤ (n.drop x_star).length + countGe (m.drop (d - x_star)) h₀ - 1 at h3
      have hcb_le : countGe (m.drop (d - x_star)) h₀ ≤ countGe (m.drop (d - x_star)) 2 :=
        ns_countGe_antitone _ (by have := (Finset.mem_Icc.mp hh₀I).1; omega)
      omega
  exact ⟨ha_len_le, hW2_c2t, hc2t_tr, hsp_pos⟩

/-- Pure-`ℕ` Case 1+A dispatcher for Subgoal 3a (closes `3 ∈ C_T`, `3 ∈ T_A`, `3 ∉ C_T ∪ T_A`). -/
private lemma sub3a_dispatch_case1A
    {w r sp t c2 c3 g U e nu tau1 nu_out b2 bdef Dm2 slack cb3 eb3 EC EA UA Sca W3 : ℕ}
    {C_T T_A : Finset ℕ}
    (hD2 : 2 ≤ Dm2) (hsp : 1 ≤ sp) (hEC : 1 ≤ EC)
    (hg : g + 1 ≤ w) (hsp_le : sp ≤ U + tau1)
    (hc2_lo : r + 1 ≤ c2) (hc2_hi : c2 ≤ w) (ht_lo : r + 1 ≤ t) (ht_hi : t ≤ w)
    (hUt : U + tau1 + 2 + r ≤ t)
    (hc3_le : c3 ≤ c2) (hc3_pos : 1 ≤ c3) (htau_nu : tau1 ≤ nu) (hnt : nu + tau1 ≤ e) (he_ub : e ≤ nu + 2 * tau1)
    (hnu_out_le : nu_out ≤ nu) (hnu_bd : nu ≤ nu_out + b2) (he_lo_out : nu_out + b2 ≤ e) (he_ub_out : e ≤ b2 + nu_out + 2 * tau1)
    (hb2_bdef : b2 ≤ bdef) (hbdef_Dm2 : bdef ≤ Dm2) (hslack : Dm2 ≤ 2 * slack + bdef)
    (hnuG : nu_out + 2 ≤ r + sp + t) (hcase1A : w ≤ g + 1 + r + U + nu)
    (heb3_def : eb3 = cb3 - r - U)
    (hdisj : Disjoint C_T T_A)
    (hHC : sp + t + tau1 + EC + (if 3 ∈ C_T then g + 1 else 0) ≤ U + e + 1)
    (hHC_nu : sp + t + EC + (if 3 ∈ C_T then g + 1 else 0) ≤ U + nu + 2)
    (hreg4 :
      (w - g - 1 ≥ r + U ∧ w - g - 1 ≤ r + U + nu_out ∧
        (3 ∈ C_T → 2 * sp + 2 * t + 2 * EC + 2 * g + 2 * r ≤ 3 + b2 + 2 * nu_out) ∧
        (3 ∉ C_T → 2 * sp + 2 * t + 2 * cb3 + 2 * EC + r ≤ 5 + 2 * U + b2 + 2 * nu_out)) ∨
      (w - g - 1 > r + U + nu_out ∧
        (3 ∈ C_T → 2 * sp + 2 * t + 3 * r + 3 * g + 2 * EC + U ≤ w + nu_out + b2) ∧
        (3 ∉ C_T → 2 * sp + 2 * t + 2 * r + g + 2 * cb3 + 2 * EC ≤ w + U + nu_out + b2 + 2)) ∨
      (w - g - 1 ≥ r ∧ w - g - 1 < r + U ∧
        (3 ∈ C_T → 2 * sp + 2 * t + 2 * EC + 2 * w ≤ 3 + 2 * U + b2 + 2 * nu_out) ∧
        (3 ∉ C_T →
          2 * sp + 2 * t + 2 * eb3 + 2 * EC + r ≤ 3 + 2 * U + b2 + 2 * nu_out ∧
          2 * sp + 2 * t + 2 * cb3 + 2 * w + 2 * EC ≤ 5 + 2 * g + r + 4 * U + b2 + 2 * nu_out)) ∨
      (w - g - 1 < r ∧
        (3 ∈ C_T → 2 * sp + 2 * t + 2 * EC + 2 * w ≤ 3 + 2 * U + b2 + 2 * nu_out) ∧
        (3 ∉ C_T → 2 * sp + 2 * t + 2 * eb3 + 2 * EC + (w - g - 1) ≤ 3 + 2 * U + b2 + 2 * nu_out)))
    (hatop_1A : (c2 + Sca + sp + 2 * t ≤ w + r + 2 * U + e + 2 ∧ nu + t ≤ r + U + e + 1 ∧ c3 + Sca ≤ 2 * w + 1) ∨
      (c2 + Sca + sp + t ≤ r + 2 * U + e + 1 ∧ tau1 + t ≤ r + U + e + 1 ∧ 2 * c2 + Sca ≤ 2 * w + 1))
    (hTA_bounds : (T_A = ∅ → EA = 0 ∧ UA = 0 ∧ c3 + Dm2 ≤ Sca + 1) ∧
      (T_A.Nonempty → 1 ≤ EA ∧
        (3 ∈ T_A → EA + UA + Dm2 + w + r ≤ t + Sca ∧ U ≤ UA ∧ w + r + U + 2 ≤ c3 + t) ∧
        (3 ∉ T_A → EA + UA + Dm2 + c3 + w + r ≤ t + Sca + 1)))
    (hW3 : W3 ≤ c2 ∨ W3 + 1 ≤ c3 + t ∨ W3 + g + 1 ≤ w + cb3) :
    (3 ∈ C_T ∨ 3 ∈ T_A → sp + 2 * t + c2 + EC + EA ≤ w + r + 2 * U + e + slack + 2) ∧
    (3 ∉ C_T → 3 ∉ T_A → sp + 2 * t + c2 + W3 + EC + EA ≤ 2 * w + 2 * r + 3 * U + e + slack + 2) := by
  have hwg : g + 1 + (w - g - 1) = w := by rw [Nat.sub_sub]; exact Nat.add_sub_of_le hg
  have hcb_eb : cb3 ≤ r + U + eb3 := by clear * - heb3_def; omega
  have heb_cb : eb3 ≤ cb3 := by clear * - heb3_def; omega
  have hreg_not_fn : 3 ∉ C_T →
      (r + U + g + 1 ≤ w ∧ w ≤ g + 1 + r + U + nu_out ∧ 2 * sp + 2 * t + 2 * cb3 + 2 * EC + r ≤ 5 + 2 * U + b2 + 2 * nu_out) ∨
      (r + U + nu_out + g + 2 ≤ w ∧ 2 * sp + 2 * t + 2 * r + g + 2 * cb3 + 2 * EC ≤ w + U + nu_out + b2 + 2) ∨
      (r + g + 1 ≤ w ∧ w ≤ g + r + U ∧ 2 * sp + 2 * t + 2 * eb3 + 2 * EC + r ≤ 3 + 2 * U + b2 + 2 * nu_out ∧
        2 * sp + 2 * t + 2 * cb3 + 2 * w + 2 * EC ≤ 5 + 2 * g + r + 4 * U + b2 + 2 * nu_out) ∨
      (w ≤ g + r ∧ 2 * sp + 2 * t + 2 * eb3 + 2 * EC + (w - g - 1) ≤ 3 + 2 * U + b2 + 2 * nu_out) := fun h3C => by
    rcases hreg4 with ⟨h1, h2, _, h4⟩ | ⟨h1, _, h3⟩ | ⟨h1, h2, _, h4⟩ | ⟨h1, _, h3⟩
    · exact Or.inl ⟨by linarith only [hwg, h1], by linarith only [hwg, h2], h4 h3C⟩
    · exact Or.inr (Or.inl ⟨by linarith only [hwg, h1], h3 h3C⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by linarith only [hwg, h1], by linarith only [hwg, h2], (h4 h3C).1, (h4 h3C).2⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by linarith only [hwg, h1], h3 h3C⟩))
  constructor
  · intro h3in
    rcases h3in with h3C | h3A
    · rw [if_pos h3C] at hHC hHC_nu
      have hTA_disj : (EA = 0 ∧ UA = 0 ∧ c3 + Dm2 ≤ Sca + 1) ∨ (1 ≤ EA ∧ EA + UA + Dm2 + c3 + w + r ≤ t + Sca + 1) := by
        by_cases hTAe : T_A = ∅
        · exact Or.inl (hTA_bounds.1 hTAe)
        · have hp := hTA_bounds.2 (Finset.nonempty_iff_ne_empty.mpr hTAe)
          exact Or.inr ⟨hp.1, hp.2.2 (Finset.disjoint_left.mp hdisj h3C)⟩
      have hreg_in : (r + U + g + 1 ≤ w ∧ w ≤ g + 1 + r + U + nu_out ∧ 2 * sp + 2 * t + 2 * EC + 2 * g + 2 * r ≤ 3 + b2 + 2 * nu_out) ∨
          (r + U + nu_out + g + 2 ≤ w ∧ 2 * sp + 2 * t + 3 * r + 3 * g + 2 * EC + U ≤ w + nu_out + b2) ∨
          (r + g + 1 ≤ w ∧ w ≤ g + r + U ∧ 2 * sp + 2 * t + 2 * EC + 2 * w ≤ 3 + 2 * U + b2 + 2 * nu_out) ∨
          (w ≤ g + r ∧ 2 * sp + 2 * t + 2 * EC + 2 * w ≤ 3 + 2 * U + b2 + 2 * nu_out) := by
        rcases hreg4 with ⟨h1, h2, h3, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, h3, _⟩ | ⟨h1, h2, _⟩
        · exact Or.inl ⟨by linarith only [hwg, h1], by linarith only [hwg, h2], h3 h3C⟩
        · exact Or.inr (Or.inl ⟨by linarith only [hwg, h1], h2 h3C⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨by linarith only [hwg, h1], by linarith only [hwg, h2], h3 h3C⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨by linarith only [hwg, h1], h2 h3C⟩))
      exact sub3a_case1A_arith_inCT hD2 hsp hEC hg hsp_le hc2_lo hc2_hi ht_lo ht_hi hUt hc3_le hc3_pos
        htau_nu hnt he_ub hnu_out_le hnu_bd he_lo_out he_ub_out hb2_bdef hbdef_Dm2 hslack hnuG hcase1A
        (by linarith only [hHC]) (by linarith only [hHC_nu]) hatop_1A hTA_disj hreg_in
    · have h3C : 3 ∉ C_T := Finset.disjoint_right.mp hdisj h3A
      rw [if_neg h3C, add_zero] at hHC hHC_nu
      have hp := hTA_bounds.2 ⟨3, h3A⟩; have h3p := hp.2.1 h3A
      exact sub3a_case1A_arith_notCT_inTA hD2 hsp hEC hg hsp_le hc2_lo hc2_hi ht_lo ht_hi hUt hc3_le hc3_pos
        htau_nu hnt he_ub hnu_out_le hnu_bd he_lo_out he_ub_out hb2_bdef hbdef_Dm2 hslack hnuG hcase1A
        hHC hHC_nu hcb_eb heb_cb hatop_1A hp.1 h3p.1 h3p.2.1 h3p.2.2 (hreg_not_fn h3C)
  · intro h3C h3A
    rw [if_neg h3C, add_zero] at hHC hHC_nu
    have hreg_not := hreg_not_fn h3C
    rcases hatop_1A with ⟨hA1, hA2, hA3⟩ | ⟨hA1, hA2, hA3⟩
    · by_cases hTAe : T_A = ∅
      · rcases hTA_bounds.1 hTAe with ⟨hEA0, _, hT1⟩; rw [hEA0, add_zero]
        exact sub3a_case1A_arith_notCT_notTA_full_empty hD2 hsp hEC hg hsp_le hc2_lo hc2_hi ht_lo ht_hi hUt
          hc3_le hc3_pos htau_nu hnt he_ub hnu_out_le hnu_bd he_lo_out he_ub_out hb2_bdef hbdef_Dm2 hslack hnuG
          hcase1A hHC hHC_nu hcb_eb heb_cb hA1 hA2 hA3 hT1 hW3 hreg_not
      · have hp := hTA_bounds.2 (Finset.nonempty_iff_ne_empty.mpr hTAe)
        exact sub3a_case1A_arith_notCT_notTA_full_ne hD2 hsp hEC hg hsp_le hc2_lo hc2_hi ht_lo ht_hi hUt
          hc3_le hc3_pos htau_nu hnt he_ub hnu_out_le hnu_bd he_lo_out he_ub_out hb2_bdef hbdef_Dm2 hslack hnuG
          hcase1A hHC hHC_nu hcb_eb heb_cb hA1 hA2 hA3 hp.1 (hp.2.2 h3A) hW3 hreg_not
    · by_cases hTAe : T_A = ∅
      · rcases hTA_bounds.1 hTAe with ⟨hEA0, _, hT1⟩; rw [hEA0, add_zero]
        exact sub3a_case1A_arith_notCT_notTA_match_empty hD2 hsp hEC hg hsp_le hc2_lo hc2_hi ht_lo ht_hi hUt
          hc3_le hc3_pos htau_nu hnt he_ub hnu_out_le hnu_bd he_lo_out he_ub_out hb2_bdef hbdef_Dm2 hslack hnuG
          hcase1A hHC hHC_nu hcb_eb heb_cb hA1 hA2 hA3 hT1 hW3 hreg_not
      · have hp := hTA_bounds.2 (Finset.nonempty_iff_ne_empty.mpr hTAe)
        exact sub3a_case1A_arith_notCT_notTA_match_ne hD2 hsp hEC hg hsp_le hc2_lo hc2_hi ht_lo ht_hi hUt
          hc3_le hc3_pos htau_nu hnt he_ub hnu_out_le hnu_bd he_lo_out he_ub_out hb2_bdef hbdef_Dm2 hslack hnuG
          hcase1A hHC hHC_nu hcb_eb heb_cb hA1 hA2 hA3 hp.1 (hp.2.2 h3A) hW3 hreg_not

/-- **Gap 3 Leaf 2 Subgoal 3a** (`C_hit ∩ T ≠ ∅`, `Δ + |U| + τ₁ < W_2`). -/
theorem gap3_leaf2_sub3a
    {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d x₀ x_star : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hx₀S : x₀ ∈ S) (hx_S : x_star ∈ S)
    (hG : ArrowsFam G (shiftFam n m d S 0)) (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    {a_top b_top : List ℕ} (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (hmem_x : (n.drop x_star, m.drop (d - x_star)) ∈ shiftFam n m d S 0)
    (ha_eq : a_top = n.drop x₀) (hb_eq : b_top = m.drop (d - x₀))
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    (hcaD1 : countGe a_top D = 1) (hcb2 : countGe b_top 2 = 1) (hbt_ge2 : 2 ≤ b_top.length)
    (hnu_ab : matchingNum G ≤ a_top.length + b_top.length - 2)
    (hW1_eq : layerW (shiftFam n m d S 0) 1 = a_top.length + b_top.length - 1)
    (hW2_max : layerW (shiftFam n m d S 0) 2 ≤ max (countGe a_top 2 + b_top.length - 1) a_top.length)
    {K_star X : Finset (Fin N)} (hK : OddDegDComp G D K_star)
    (hnuK : matchingNum (inducedOn G K_star) = K_star.card / 2)
    (hG_lb : D * (K_star.card / 2 + X.card) + (D - bdryDef G D K_star) / 2 +
      (deleteVertsEdges (delIntEdges G K_star) X).edgeSet.ncard ≤ G.edgeSet.ncard)
    (hWtop : layerW (shiftFam n m d S 0) (D + 1) ≤ (D - bdryDef G D K_star) / 2)
    (hW1' : layerW (shiftFam n m d S 0) (D + 1) ≤ 1)
    (hArr_F' : ArrowsFam (deleteVertsEdges (delIntEdges G K_star) X)
      (shiftFam n m (d + (K_star.card / 2 + X.card)) (finsetAdd S (achievableSet [K_star] X)) 0))
    {Us : ℕ → Finset (Fin N)}
    (hUs_deg_3D : ∀ h ∈ Finset.Icc 3 D, ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (if h ≤ D - 1 then Us h else ∅)).degree w ≤ h - 1)
    (hUs_e : 2 * (Us 3).card + (∑ h ∈ Finset.Icc 3 (D - 1), (Us h).card) +
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us 3)).edgeSet.ncard ≤
      (deleteVertsEdges (delIntEdges G K_star) X).edgeSet.ncard)
    (hax_le : (n.drop x_star).length ≤ K_star.card / 2)
    (hx_max' : ∀ y ∈ S, x₀ < y → (n.drop y, m.drop (d - y)) ∈ shiftFam n m d S 0 →
      (n.drop y).length ≤ K_star.card / 2 → y ≤ x_star)
    (hbx_len : (n.drop x_star).length + (m.drop (d - x_star)).length = a_top.length + b_top.length)
    (hcbx2 : countGe (m.drop (d - x_star)) 2 = (a_top.length - (n.drop x_star).length) + 1)
    (hbx_leD : ∀ i : Fin (m.drop (d - x_star)).length, (m.drop (d - x_star))[i] ≤ D)
    (hChitT : ∃ h ∈ Finset.Icc 3 D,
      max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1)) < layerW (shiftFam n m d S 0) h ∧
      (K_star.card / 2 + X.card) +
        layerW (shiftFam n m (d + (K_star.card / 2 + X.card)) (finsetAdd S (achievableSet [K_star] X)) 0) h <
        layerW (shiftFam n m d S 0) h)
    (hW2_gt : K_star.card / 2 + X.card + (Us 3).card +
      tauK (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us 3)) 1 <
      layerW (shiftFam n m d S 0) 2) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  set F := shiftFam n m d S 0
  set w := K_star.card / 2; set r := X.card; set Δ := w + r
  set H := deleteVertsEdges (delIntEdges G K_star) X
  set U := Us 3; set H_2 := deleteVertsEdges H U; set H_out := deleteVertsEdges H_2 K_star
  set a_x := n.drop x_star; set b_x := m.drop (d - x_star)
  have hΔ : Δ = w + r := rfl
  have hF_val : IsValidFam F := isValidFam_shiftFam hn hm d S 0
  have ha_val := (hF_val _ hmem).1; have hb_val := (hF_val _ hmem).2
  have hax_val := (hF_val _ hmem_x).1; have hbx_val := (hF_val _ hmem_x).2
  have hH2_deg2 : ∀ v : Fin N, H_2.degree v ≤ 2 := fun v => by
    have h := hUs_deg_3D 3 (Finset.mem_Icc.mpr ⟨le_rfl, by linarith only [hD]⟩) v
    rw [if_pos (Nat.le_sub_of_add_le hD)] at h; exact h
  obtain ⟨ha_len_le, hW2_c2t, hc2t_tr, hsp_pos⟩ :=
    sub3a_setup hD hn hm hS hx₀S hx_S hmem hmem_x ha_eq hb_eq hb2 hcaD1 hcb2 hbt_ge2 hW2_max
      hArr_F' hax_le hx_max' hcbx2 hChitT hW2_gt
  change a_top.length ≤ Δ + U.card + tauK H_2 1 at ha_len_le
  change layerW F 2 ≤ countGe a_top 2 + b_top.length - 1 at hW2_c2t
  change r < countGe a_top 2 ∧ countGe a_top 2 ≤ w ∧ r < b_top.length ∧ b_top.length ≤ w at hc2t_tr
  change Δ < a_top.length at hsp_pos
  have hWh_cases := sub3_Wh_cases (D := D) hn hm hS hx₀S hx_S hmem hmem_x ha_eq hb_eq hb2 hcb2 hax_le hx_max'
  change Δ + U.card + tauK H_2 1 < layerW F 2 at hW2_gt
  change layerW F 1 = a_top.length + b_top.length - 1 at hW1_eq
  change layerW F (D + 1) ≤ (D - bdryDef G D K_star) / 2 at hWtop
  change layerW F (D + 1) ≤ 1 at hW1'
  let Us' : ℕ → ℕ := fun h => if h ≤ D - 1 then (Us h).card else 0
  let C_T := (Finset.Icc 3 D).filter (fun h => Δ + Us' h < layerW F h ∧ layerW F h ≤ a_x.length + countGe b_x h - 1)
  let T_A := (Finset.Icc 3 D \ C_T).filter (fun h => Δ + Us' h < layerW F h)
  have hCT_sub : C_T ⊆ Finset.Icc 3 D := Finset.filter_subset ..
  have hTA_sub : T_A ⊆ Finset.Icc 3 D := Subset.trans (Finset.filter_subset ..) Finset.sdiff_subset
  have hCT_TA_disj : Disjoint C_T T_A :=
    Finset.disjoint_left.mpr (fun h hh1 hh2 => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hh2).1).2 hh1)
  have hCT_gt : ∀ h ∈ C_T, w + r + (if h ≤ D - 1 then (Us h).card else 0) < a_x.length + countGe b_x h - 1 := fun h hh => by
    rcases (Finset.mem_filter.mp hh).2 with ⟨h1, h2⟩; dsimp only [Us', Δ] at h1; exact lt_of_lt_of_le h1 h2
  have hTA_ub : ∀ h ∈ T_A, layerW F h ≤ countGe a_top h + b_top.length - 1 := fun h hh => by
    rcases Finset.mem_filter.mp hh with ⟨hsd, hgt⟩
    rcases Finset.mem_sdiff.mp hsd with ⟨hhI, hnotCT⟩
    have hnot_ax : a_x.length + countGe b_x h - 1 < layerW F h := by
      by_contra hle; push Not at hle; exact hnotCT (Finset.mem_filter.mpr ⟨hhI, hgt, hle⟩)
    rcases hWh_cases h hhI with h1 | h2 | h3
    · change layerW F h ≤ countGe a_top 2 at h1; linarith only [h1, hgt, hΔ, hc2t_tr.2.1]
    · exact h2
    · change layerW F h ≤ a_x.length + countGe b_x h - 1 at h3; linarith only [h3, hnot_ax]
  set sp := a_top.length - Δ; set t := b_top.length; set c2 := countGe a_top 2; set c3 := countGe a_top 3
  set g := w - a_x.length; set U_c := U.card; set e := H_2.edgeSet.ncard; set nu := matchingNum H_2
  set tau1 := tauK H_2 1; set nu_out := matchingNum H_out; set b2 := bdryEdgeCount H_2 K_star
  set bdef := bdryDef G D K_star; set Dm2 := D - 2; set slack := (D - bdef) / 2 - layerW F (D + 1)
  set cb3 := countGe b_x 3; set eb3 := cb3 - r - U_c
  set EC := ∑ h ∈ C_T, (a_x.length + countGe b_x h - 1 - Δ - Us' h)
  set EA := ∑ h ∈ T_A, (layerW F h - Δ - Us' h)
  set UA := ∑ h ∈ T_A, Us' h
  set Sca := ∑ h ∈ Finset.Icc 3 D, countGe a_top h
  have hax_pos : 1 ≤ a_x.length := isValidSeq_length_pos hax_val
  have hsp_add : sp + w + r = a_top.length := by
    have : sp + Δ = a_top.length := Nat.sub_add_cancel (le_of_lt hsp_pos); linarith only [this, hΔ]
  have hW2_add : layerW F 2 + 1 ≤ c2 + t := by
    have h1 : (c2 + t - 1) + 1 = c2 + t := Nat.sub_add_cancel (by linarith only [hc2t_tr.1])
    linarith only [hW2_c2t, h1]
  have hUt : U_c + tau1 + 2 + r ≤ t := by linarith only [hW2_gt, hW2_add, hΔ, hc2t_tr.2.1]
  have hU_le_t' : U.card ≤ b_top.length - X.card - 1 := by
    have ht_sub : (t - r - 1) + r + 1 = t := by clear * - hc2t_tr; omega
    linarith only [hUt, ht_sub]
  obtain ⟨⟨htau_nu, hnt, he_ub⟩, ⟨hnu_out_le, hnu_bd, he_lo_out, he_ub_out⟩,
    ⟨hb2_bdef, hbdef_Dm2, hslack, hnuG⟩, hatop_B⟩ :=
    sub3_graph_bounds hD ha_val hb_val haD hbt_ge2 (hG _ hmem) hnu_ab hK hnuK hH2_deg2 hWtop hW1'
      hsp_pos hc2t_tr.2.2.1 hU_le_t'
  change tau1 ≤ nu at htau_nu; change nu + tau1 ≤ e at hnt; change e ≤ nu + 2 * tau1 at he_ub
  change nu_out ≤ nu at hnu_out_le; change nu ≤ nu_out + b2 at hnu_bd
  change nu_out + b2 ≤ e at he_lo_out; change e ≤ b2 + nu_out + 2 * tau1 at he_ub_out
  change b2 ≤ bdef at hb2_bdef; change bdef ≤ Dm2 at hbdef_Dm2
  change Dm2 ≤ 2 * slack + bdef at hslack; change nu_out + 2 ≤ r + sp + t at hnuG
  change (c2 + Sca + sp + 2 * t ≤ w + r + 2 * U_c + e + 2 ∧
          c2 + Sca + 2 * sp + 4 * t ≤ 2 * r + 4 * U_c + 2 * e + 5 ∧
          2 * t ≤ 2 * r + 2 * U_c + e + 2 ∧ nu + t ≤ r + U_c + e + 1 ∧ c3 + Sca ≤ 2 * w + 1) ∨
         (c2 + Sca + sp + t ≤ r + 2 * U_c + e + 1 ∧
          tau1 + t ≤ r + U_c + e + 1 ∧ 2 * c2 + Sca ≤ 2 * w + 1) at hatop_B
  have hca_ge1 : ∀ h ∈ Finset.Icc 3 D, 1 ≤ countGe a_top h := fun h hh =>
    le_trans (le_of_eq hcaD1.symm) (ns_countGe_antitone a_top (Finset.mem_Icc.mp hh).2)
  have hc3_le : c3 ≤ c2 := ns_countGe_antitone a_top (by decide)
  have hc3_pos : 1 ≤ c3 := hca_ge1 3 (Finset.mem_Icc.mpr ⟨le_rfl, by linarith only [hD]⟩)
  have hcb3_ub : cb3 ≤ sp + r + g + 1 := by
    have h1 : cb3 ≤ countGe b_x 2 := ns_countGe_antitone b_x (by decide)
    change countGe b_x 2 = (a_top.length - a_x.length) + 1 at hcbx2
    have h3 : g + a_x.length = w := Nat.sub_add_cancel hax_le
    have h5 : (a_top.length - a_x.length) + a_x.length = a_top.length := Nat.sub_add_cancel (by linarith only [hsp_add, h3])
    linarith only [h1, hcbx2, hsp_add, h3, h5]
  have hTA_bounds := sub3_TA_sum_bounds hD hc2t_tr.2.2.2 hTA_sub hca_ge1
    (fun h hh => (Finset.mem_filter.mp hh).2) hTA_ub
  have h3D_bounds := sub3_sum_3D_bounds (Δ := Δ) hD hCT_sub hTA_sub hCT_TA_disj
    (fun h hh => (Finset.mem_filter.mp hh).2.2)
    (fun h hh hC hA => by by_contra hgt; push Not at hgt; exact hA (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hh, hC⟩, hgt⟩))
  have hLF_eq : targetLFam F = layerW F 1 + layerW F 2 + (∑ h ∈ Finset.Icc 3 D, layerW F h) + layerW F (D + 1) := by
    rw [targetLFam_eq_sum_layerW_D hF_val hell,
        show Finset.Icc 1 (D + 1) = insert (D + 1) (Finset.Icc 1 D) by clear * - hD; ext x; simp; omega, Finset.sum_insert (by simp),
        show Finset.Icc 1 D = insert 1 (insert 2 (Finset.Icc 3 D)) by clear * - hD; ext x; simp; omega,
        Finset.sum_insert (by simp), Finset.sum_insert (by simp)]; ring
  have hsum_Us_eq : ∑ h ∈ Finset.Icc 3 D, Us' h = ∑ h ∈ Finset.Icc 3 (D - 1), (Us h).card := by
    have hsp : Finset.Icc 3 D = insert D (Finset.Icc 3 (D - 1)) := by clear * - hD; ext x; simp; omega
    have hD_not_mem : D ∉ Finset.Icc 3 (D - 1) := by
      simp only [Finset.mem_Icc, not_and, not_le]; intro _; exact Nat.sub_lt (by linarith only [hD]) Nat.zero_lt_one
    have hUsD : Us' D = 0 := if_neg (by intro hle; exact Nat.not_lt.mpr hle (Nat.sub_lt (by linarith only [hD]) Nat.zero_lt_one))
    rw [hsp, Finset.sum_insert hD_not_mem, hUsD, zero_add]
    exact Finset.sum_congr rfl (fun h hh => if_pos (Finset.mem_Icc.mp hh).2)
  have hUs3_eq : Us' 3 = U_c := if_pos (Nat.le_sub_of_add_le hD)
  have hD_mul : D * Δ = 2 * Δ + Dm2 * Δ := by
    calc D * Δ = (2 + Dm2) * Δ := by rw [Nat.add_sub_of_le (by linarith only [hD])]
      _ = 2 * Δ + Dm2 * Δ := Nat.add_mul ..
  have hD_mul3 : D * Δ = 3 * Δ + (D - 3) * Δ := by
    calc D * Δ = (3 + (D - 3)) * Δ := by rw [Nat.add_sub_of_le (by linarith only [hD])]
      _ = 3 * Δ + (D - 3) * Δ := Nat.add_mul ..
  have hG_lb' : D * Δ + (D - bdef) / 2 + (2 * U_c + (∑ h ∈ Finset.Icc 3 D, Us' h) + e) ≤ G.edgeSet.ncard := by
    rw [hsum_Us_eq]; linarith only [hG_lb, hUs_e]
  have hW1_add : layerW F 1 + 1 = w + r + sp + t := by
    have h2 : (a_top.length + t - 1) + 1 = a_top.length + t := Nat.sub_add_cancel (by linarith only [hbt_ge2])
    linarith only [hW1_eq, h2, hsp_add]
  have hslack_add : layerW F (D + 1) + slack = (D - bdef) / 2 := Nat.add_sub_of_le hWtop
  have hclose_std : sp + 2 * t + c2 + EC + EA ≤ w + r + 2 * U_c + e + slack + 2 → targetLFam F ≤ G.edgeSet.ncard := fun hcore => by
    have h4 := h3D_bounds.1; change _ ≤ Dm2 * Δ + _ + EC + EA at h4
    linarith only [hLF_eq, hG_lb', hD_mul, hW1_add, hW2_add, hslack_add, h4, hcore, hΔ]
  have hclose_W3 : 3 ∉ C_T → 3 ∉ T_A →
      sp + 2 * t + c2 + layerW F 3 + EC + EA ≤ 2 * w + 2 * r + 3 * U_c + e + slack + 2 →
      targetLFam F ≤ G.edgeSet.ncard := fun h3nC h3nA hcore => by
    have h4 := h3D_bounds.2 h3nC h3nA; rw [hUs3_eq] at h4; change _ + U_c ≤ (D - 3) * Δ + _ + _ + EC + EA at h4
    linarith only [hLF_eq, hG_lb', hD_mul3, hW1_add, hW2_add, hslack_add, h4, hcore, hΔ]
  have hTA_bounds' : (T_A = ∅ → EA = 0 ∧ UA = 0 ∧ c3 + Dm2 ≤ Sca + 1) ∧
      (T_A.Nonempty → 1 ≤ EA ∧
        (3 ∈ T_A → EA + UA + Dm2 + w + r ≤ t + Sca ∧ U_c ≤ UA ∧ w + r + U_c + 2 ≤ c3 + t) ∧
        (3 ∉ T_A → EA + UA + Dm2 + c3 + w + r ≤ t + Sca + 1)) := by
    rw [← hUs3_eq]; exact hTA_bounds
  by_cases hCT_empty : C_T = ∅
  · apply hclose_std
    have hEC0 : EC = 0 := by simp [EC, hCT_empty]
    have hEA_le : EA ≤ Sca := by
      by_cases hTAe : T_A = ∅
      · have h1 := (hTA_bounds'.1 hTAe).1; linarith only [h1]
      · have hp := hTA_bounds'.2 (Finset.nonempty_iff_ne_empty.mpr hTAe)
        by_cases h3A : 3 ∈ T_A
        · have h1 := (hp.2.1 h3A).1; linarith only [h1, hc2t_tr.2.2.2]
        · have h1 := hp.2.2 h3A; linarith only [h1, hc2t_tr.2.2.2, hc3_pos]
    rcases hatop_B with ⟨h1, _, _, _, _⟩ | ⟨h1, _, _⟩
    · linarith only [h1, hEC0, hEA_le]
    · linarith only [h1, hc2t_tr.2.2.2, hEC0, hEA_le]
  have hCT_ne : C_T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hCT_empty
  have hEC_pos : 1 ≤ EC := by
    obtain ⟨h0, hh0⟩ := hCT_ne
    have h1 := Finset.single_le_sum (f := fun h => a_x.length + countGe b_x h - 1 - Δ - Us' h) (fun _ _ => Nat.zero_le _) hh0
    have hgt := hCT_gt h0 hh0; change Δ + Us' h0 < a_x.length + countGe b_x h0 - 1 at hgt
    have hpos : 1 ≤ a_x.length + countGe b_x h0 - 1 - Δ - Us' h0 := by rw [Nat.sub_sub]; exact Nat.sub_pos_of_lt hgt
    change _ ≤ EC at h1; exact le_trans hpos h1
  have hD2 : 2 ≤ Dm2 := Nat.le_sub_of_add_le hD
  have hsp1 : 1 ≤ sp := Nat.sub_pos_of_lt hsp_pos
  have hg1 : g + 1 ≤ w := by have : g + a_x.length = w := Nat.sub_add_cancel hax_le; linarith only [this, hax_pos]
  have hsp_le : sp ≤ U_c + tau1 := Nat.sub_le_iff_le_add'.mpr (by linarith only [ha_len_le, hΔ])
  have hW3 : layerW F 3 ≤ c2 ∨ layerW F 3 + 1 ≤ c3 + t ∨ layerW F 3 + g + 1 ≤ w + cb3 := by
    rcases hWh_cases 3 (Finset.mem_Icc.mpr ⟨le_rfl, by linarith only [hD]⟩) with h1 | h2 | h3
    · exact Or.inl h1
    · right; left; have h2' : c3 + t - 1 + 1 = c3 + t := Nat.sub_add_cancel (by linarith only [hc3_pos]); linarith only [h2, h2']
    · right; right; change layerW F 3 ≤ a_x.length + cb3 - 1 at h3
      have h1 : g + a_x.length = w := Nat.sub_add_cancel hax_le
      have h2' : a_x.length + cb3 - 1 + 1 = a_x.length + cb3 := Nat.sub_add_cancel (by linarith only [hax_pos])
      linarith only [h3, h1, h2']
  by_cases hcase1A : a_x.length - 1 ≤ r + U_c + nu
  · obtain ⟨hHC, hHC_nu, hreg4⟩ := leaf2_case1A_Hout_bounds hD hK hUs_deg_3D hax_val hbx_val
      hbx_leD (hG _ hmem_x) hax_le hbx_len hsp_pos hcase1A hCT_sub hCT_ne hCT_gt
    have hatop_1A : (c2 + Sca + sp + 2 * t ≤ w + r + 2 * U_c + e + 2 ∧ nu + t ≤ r + U_c + e + 1 ∧ c3 + Sca ≤ 2 * w + 1) ∨
        (c2 + Sca + sp + t ≤ r + 2 * U_c + e + 1 ∧ tau1 + t ≤ r + U_c + e + 1 ∧ 2 * c2 + Sca ≤ 2 * w + 1) := by
      rcases hatop_B with ⟨h1, _, _, h4, h5⟩ | ⟨h1, h2, h3⟩; exact Or.inl ⟨h1, h4, h5⟩; exact Or.inr ⟨h1, h2, h3⟩
    have hcase1A' : w ≤ g + 1 + r + U_c + nu := by
      have h1 : g + a_x.length = w := Nat.sub_add_cancel hax_le
      have h2' : a_x.length - 1 + 1 = a_x.length := Nat.sub_add_cancel hax_pos
      linarith only [h1, h2', hcase1A]
    have hdisp := sub3a_dispatch_case1A hD2 hsp1 hEC_pos hg1 hsp_le hc2t_tr.1 hc2t_tr.2.1
      hc2t_tr.2.2.1 hc2t_tr.2.2.2 hUt hc3_le hc3_pos htau_nu hnt he_ub hnu_out_le hnu_bd he_lo_out he_ub_out
      hb2_bdef hbdef_Dm2 hslack hnuG hcase1A' rfl hCT_TA_disj hHC hHC_nu hreg4 hatop_1A hTA_bounds' hW3
    by_cases h3C : 3 ∈ C_T
    · exact hclose_std (hdisp.1 (Or.inl h3C))
    · by_cases h3A : 3 ∈ T_A
      · exact hclose_std (hdisp.1 (Or.inr h3A))
      · exact hclose_W3 h3C h3A (hdisp.2 h3C h3A)
  · push Not at hcase1A
    have hcaseB' : r + g + U_c + nu + 2 ≤ w := by
      have h1 : g + a_x.length = w := Nat.sub_add_cancel hax_le
      have h2' : a_x.length - 1 + 1 = a_x.length := Nat.sub_add_cancel hax_pos
      linarith only [h1, h2', hcase1A]
    have hB := leaf2_caseB_star_exp_bound hD hK hUs_deg_3D hax_val hbx_val hbx_leD (hG _ hmem_x)
      hax_le hbx_len hcbx2 hsp_pos hcase1A hCT_sub hCT_ne hCT_gt
    change (3 ∈ C_T → 2 * g + 3 * sp + 3 * r + 2 * t + 2 * EC ≤ w + 1 + nu) ∧
           (3 ∉ C_T → 2 * g + 3 * sp + 3 * r + 2 * t + cb3 + 2 * EC ≤ w + 1 + U_c + nu) at hB
    by_cases h3C : 3 ∈ C_T
    · apply hclose_std
      have hTA_disj : (EA = 0 ∧ UA = 0 ∧ c3 + Dm2 ≤ Sca + 1) ∨ (1 ≤ EA ∧ EA + UA + Dm2 + c3 + w + r ≤ t + Sca + 1) := by
        by_cases hTAe : T_A = ∅
        · exact Or.inl (hTA_bounds'.1 hTAe)
        · have hp := hTA_bounds'.2 (Finset.nonempty_iff_ne_empty.mpr hTAe)
          exact Or.inr ⟨hp.1, hp.2.2 (Finset.disjoint_left.mp hCT_TA_disj h3C)⟩
      have hres := sub3a_caseB_arith (W3 := w + r + U_c) hD2 hsp1 hEC_pos hg1 hsp_le
        hc2t_tr.1 hc2t_tr.2.1 hc2t_tr.2.2.1 hc2t_tr.2.2.2 hUt hc3_le hc3_pos hcb3_ub
        htau_nu hnt he_ub hnu_out_le hnu_bd he_lo_out he_ub_out hb2_bdef hbdef_Dm2 hslack
        hnuG hcaseB' hatop_B (Or.inl ⟨hB.1 h3C, le_rfl, hTA_disj⟩)
      linarith only [hres]
    · by_cases h3A : 3 ∈ T_A
      · apply hclose_std
        have hp := hTA_bounds'.2 ⟨3, h3A⟩; have h3p := hp.2.1 h3A
        have hres := sub3a_caseB_arith (W3 := w + r + U_c) hD2 hsp1 hEC_pos hg1 hsp_le
          hc2t_tr.1 hc2t_tr.2.1 hc2t_tr.2.2.1 hc2t_tr.2.2.2 hUt hc3_le hc3_pos hcb3_ub
          htau_nu hnt he_ub hnu_out_le hnu_bd he_lo_out he_ub_out hb2_bdef hbdef_Dm2 hslack
          hnuG hcaseB' hatop_B (Or.inr (Or.inl ⟨hB.2 h3C, le_rfl, hp.1, h3p.1, h3p.2.1, h3p.2.2⟩))
        linarith only [hres]
      · apply hclose_W3 h3C h3A
        have hTA_disj : (EA = 0 ∧ UA = 0 ∧ c3 + Dm2 ≤ Sca + 1) ∨ (1 ≤ EA ∧ EA + UA + Dm2 + c3 + w + r ≤ t + Sca + 1) := by
          by_cases hTAe : T_A = ∅
          · exact Or.inl (hTA_bounds'.1 hTAe)
          · have hp := hTA_bounds'.2 (Finset.nonempty_iff_ne_empty.mpr hTAe)
            exact Or.inr ⟨hp.1, hp.2.2 h3A⟩
        exact sub3a_caseB_arith hD2 hsp1 hEC_pos hg1 hsp_le
          hc2t_tr.1 hc2t_tr.2.1 hc2t_tr.2.2.1 hc2t_tr.2.2.2 hUt hc3_le hc3_pos hcb3_ub
          htau_nu hnt he_ub hnu_out_le hnu_bd he_lo_out he_ub_out hb2_bdef hbdef_Dm2 hslack
          hnuG hcaseB' hatop_B (Or.inr (Or.inr ⟨hB.2 h3C, hW3, hTA_disj⟩))

end Erdos561
