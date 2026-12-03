module

public import Erdos561.Gap3.Leaf3.Gap3Leaf3ChitBrABr2

public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

private lemma nat_frac_div_ub {W la cb B : ℕ}
    (hla : 1 ≤ la) (h1 : W ≤ la + cb - 1) (h2 : la ≤ B - (cb - 1) / 2) :
    W ≤ B + cb / 2 := by
  omega

lemma brA_Cbr_sum_div2_ub {N D : ℕ} (hD : 5 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    {a_top b_top : List ℕ} (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint) (hK2 : 2 ≤ Ks.length)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X : Finset (Fin N)} {Us : ℕ → Finset (Fin N)}
    (hUdeg : ∀ v ∈ Finset.Icc 2 D, ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) (Us v)).degree w ≤ v - 1)
    {K_max : Finset (Fin N)} (hKm : K_max ∈ Ks) (hKmax : ∀ K ∈ Ks, K.card / 2 ≤ K_max.card / 2)
    (hca2_Δ : countGe a_top 2 ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card)
    {C C_big C_br : Finset ℕ} (hC_sub : C ⊆ Finset.Icc 3 D)
    (hCbig_eq : C_big = C.filter (fun h =>
      (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card < layerW (shiftFam n m d S 0) h))
    (hCbig_sub : C_big ⊆ Finset.Icc 3 (D - 1))
    (hChit_cond : ∀ h ∈ C,
      max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1) + countGe b_top 2 - 1) <
        layerW (shiftFam n m d S 0) h)
    (hCbr_sub_big : C_br ⊆ C_big)
    (hCbr_nbig : ∀ h ∈ C_br, ¬ ChitHu1BigAt D G n m d S Ks X Us K_max h)
    (hbr_pos : ∃ h ∈ C_br, ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) + (Us h).card <
      layerW (shiftFam n m d S 0) h) :
    (∀ y ∈ S, (n.drop y, m.drop (d - y)) ∈ shiftFam n m d S 0 →
      ((Ks.erase K_max).map (fun K => (K.card - 1) / 2)).sum + X.card + 1 ≤ (n.drop y).length) ∧
    ∃ S_cb : ℕ,
      (∑ h ∈ C_br, (layerW (shiftFam n m d S 0) h -
        (((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) + (Us h).card)) ≤ S_cb) ∧
      2 * S_cb ≤ 2 * (K_max.card / 2) + D - 7 := by
  obtain ⟨h₀, hh₀_br, hh₀_gt⟩ := hbr_pos
  have hne : C_br.Nonempty := ⟨h₀, hh₀_br⟩
  have hCbr_sub : C_br ⊆ Finset.Icc 3 (D - 1) := Finset.Subset.trans hCbr_sub_big hCbig_sub
  have hspec : ∀ h ∈ C_br,
      ¬ ChitHu1BigAt D G n m d S Ks X Us K_max h ∧
      ∃ x ∈ S, (n.drop x, m.drop (d - x)) ∈ shiftFam n m d S 0 ∧
        1 ≤ countGe (m.drop (d - x)) h ∧
        layerW (shiftFam n m d S 0) h ≤ (n.drop x).length + countGe (m.drop (d - x)) h - 1 := by
    intro h hh
    have hh_big := hCbr_sub_big hh
    have hf := Finset.mem_filter.mp (hCbig_eq ▸ hh_big)
    obtain ⟨x, hxS, u, v, _, _, _, huv, hpx, _, hcv, hWh_le, hWh_au, _⟩ :=
      chit_layer_sharp_dichotomy (by omega) hn hm hS hG hmem haD hb2 hnd hdisj hK2 hcomp
        hUdeg hKm hKmax (hC_sub hf.1) (hChit_cond h hf.1)
    have hu1 : u = 1 := by
      by_contra hne'; have := ns_countGe_antitone a_top (by omega : 2 ≤ u); omega
    have hv_eq : v = h := by omega
    subst u v
    rw [ns_countGe_one_eq_length ((isValidFam_shiftFam hn hm d S 0 _ hpx).1)] at hWh_le
    exact ⟨hCbr_nbig h hh, x, hxS, hpx, hcv, hWh_le⟩
  set h₁ := C_br.min' hne
  have hh₁_mem : h₁ ∈ C_br := Finset.min'_mem C_br hne
  obtain ⟨hnbig₁, x₁, hx₁S, hpx₁, hcv₁, hWh₁⟩ := hspec h₁ hh₁_mem
  have hh₁_gt := (Finset.mem_filter.mp (hCbig_eq ▸ hCbr_sub_big hh₁_mem)).2
  have hforb : ∀ y ∈ S, (n.drop y, m.drop (d - y)) ∈ shiftFam n m d S 0 →
      ((Ks.erase K_max).map (fun K => (K.card - 1) / 2)).sum + X.card + 1 ≤ (n.drop y).length :=
    fun y hyS hpy => chit_u1_forbids_a_le_er (by omega) hn hm hS hG hnd hdisj hK2 hcomp hUdeg hKm hKmax
      (hCbr_sub hh₁_mem) hx₁S hpx₁ hcv₁ hWh₁ hh₁_gt hnbig₁ hyS hpy
  obtain ⟨x_max, _, hpx_max, hprops, hbud⟩ :=
    chit_Iu1_vertex_budget_le (by omega) hn hm hS hG hnd hdisj hK2 hcomp hUdeg hKm hKmax
      hCbr_sub hne hspec
  set F := shiftFam n m d S 0
  set Δ := (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card
  set a_m := n.drop x_max
  set b_m := m.drop (d - x_max)
  have hF_val := isValidFam_shiftFam hn hm d S 0
  have ha_mv : IsValidSeq a_m := (hF_val _ hpx_max).1
  have hb_mv : IsValidSeq b_m := (hF_val _ hpx_max).2
  have hArr_m := hG _ hpx_max
  have hKm_c := hcomp K_max hKm
  have hKm_hb := hKm_c.hb_le
  have hKm_D := oddDegDComp_two_mul_w_ge_D hKm_c
  have hKm_odd := oddDegDComp_card_eq hKm_c
  have hKm_bud : K_max.card + bdryDef G D K_max ≤ 2 * (K_max.card / 2) + D - 1 := by omega
  have hper_h : ∀ h ∈ C_br, layerW F h ≤ Δ + (Us h).card + (countGe b_m h) / 2 := by
    intro h hh
    have hhI := Finset.mem_Icc.mp (hCbr_sub hh)
    obtain ⟨hcb_pos, hWh_le, hcb_bud⟩ := hprops h hh
    have hcb_le_card : countGe b_m h ≤ K_max.card := by
      have h4 : 4 * countGe b_m h ≤ (h + 1) * countGe b_m h := Nat.mul_le_mul_right _ (by omega)
      change (h + 1) * countGe b_m h ≤ K_max.card + bdryDef G D K_max at hcb_bud
      omega
    have hfrac := brA_fractional_Kmax_split (by omega : 2 ≤ h) hnd hdisj hcomp hKm
      (hUdeg h (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) ha_mv hb_mv hArr_m hcb_pos hcb_le_card
    exact nat_frac_div_ub (isValidSeq_length_pos ha_mv) hWh_le hfrac
  set S_cb := ∑ h ∈ C_br, (countGe b_m h) / 2
  have h2S_le : 2 * S_cb ≤ ∑ h ∈ C_br, countGe b_m h := by
    dsimp only [S_cb]; rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun h _ => Nat.mul_div_le (countGe b_m h) 2
  have hh₁_I := Finset.mem_Icc.mp (hCbr_sub hh₁_mem)
  have hcb₀_ge2 : 2 ≤ countGe b_m h₀ := by
    have hp0 := hper_h h₀ hh₀_br
    dsimp only [F, Δ] at hh₀_gt hp0; omega
  have hcb₁_ge2 : 2 ≤ countGe b_m h₁ :=
    le_trans hcb₀_ge2 (ns_countGe_antitone b_m (Finset.min'_le C_br h₀ hh₀_br))
  have h6_le : 6 ≤ h₁ * countGe b_m h₁ := by nlinarith only [hh₁_I.1, hcb₁_ge2]
  have hbud_m : h₁ * countGe b_m h₁ + ∑ h ∈ C_br, countGe b_m h ≤ K_max.card + bdryDef G D K_max := hbud
  have hScb_ub : 2 * S_cb ≤ 2 * (K_max.card / 2) + D - 7 := by
    have hle := le_trans hbud_m hKm_bud
    have hKm2 : 5 ≤ 2 * (K_max.card / 2) := by omega
    linarith only [h2S_le, h6_le, hle, hD, hKm2,
      Nat.sub_add_cancel (show 7 ≤ 2 * (K_max.card / 2) + D by omega),
      Nat.sub_add_cancel (show 1 ≤ 2 * (K_max.card / 2) + D by omega)]
  refine ⟨hforb, S_cb, ?_, hScb_ub⟩
  calc ∑ h ∈ C_br, (layerW F h - (Δ + (Us h).card))
      ≤ ∑ h ∈ C_br, (countGe b_m h) / 2 := Finset.sum_le_sum fun h hh => by
          have := hper_h h hh; omega
    _ = S_cb := rfl

private lemma brA_err_sum_W3_local {D W ec e3 e4 e5 e6 : ℕ}
    (hD : 5 ≤ D) (hW3 : 3 ≤ W) (hDW : D * W ≤ 2 * ec)
    (he3 : 2 * e3 ≤ D - 3) (he4 : 10 * e4 ≤ 3 * D - 4)
    (he5 : 6 * e5 ≤ D - 2) (he6 : 14 * e6 ≤ D - 4) :
    2 * W - 1 + (e3 + e4 + e5 + e6) ≤ ec := by
  have h2 : (D - 4) * 3 ≤ (D - 4) * W := Nat.mul_le_mul_left (D - 4) hW3
  have h3 : (D - 4) * W + 4 * W = D * W := by zify [show 4 ≤ D by omega]; ring
  omega

private lemma brA_err_sum_W2_local {D ec e3 e4 e5 e6 : ℕ}
    (hD : 5 ≤ D) (hDe : D ≤ ec)
    (he3 : 2 * e3 ≤ D - 3) (he4 : 10 * e4 ≤ 3 * D - 4)
    (he5 : 6 * e5 ≤ D - 2) (he6 : 14 * e6 ≤ D - 4) :
    (e3 = 0 → 3 + (e3 + e4 + e5 + e6) ≤ ec) ∧
    (e6 = 0 → 3 + (e3 + e4 + e5 + e6) ≤ ec) ∧
    (8 * e3 ≤ 3 * D - 28 → 7 ≤ D → 3 + (e3 + e4 + e5 + e6) ≤ ec) := by
  refine ⟨fun h0 => by subst h0; omega, fun h0 => by subst h0; omega, fun h36 hD7 => ?_⟩
  omega

lemma brA_Csh_err_sum_le {N D : ℕ} (hD : 5 ≤ D)
    {G : SimpleGraph (Fin N)} (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint) (hK2 : 2 ≤ Ks.length)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X : Finset (Fin N)} {Us : ℕ → Finset (Fin N)}
    (hUdeg3 : ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) (Us 3)).degree w ≤ 2)
    {K_max : Finset (Fin N)} (hKm : K_max ∈ Ks) (hKmax : ∀ K ∈ Ks, K.card / 2 ≤ K_max.card / 2)
    {W : ℕ} (hW2 : 2 ≤ W)
    (hWtop_2e : D * W ≤ 2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    {C_sh : Finset ℕ} (hCsh_sub : C_sh ⊆ Finset.Icc 3 (D - 1))
    (hCsh_big : ∀ h ∈ C_sh, ChitHu1BigAt D G n m d S Ks X Us K_max h) :
    let F := shiftFam n m d S 0
    let Δ := (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card
    (∑ h ∈ C_sh, ((layerW F h - Δ) - (Us h).card)) + (2 * W - 1) ≤
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum := by
  intro F Δ
  set e_const := (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum
  have hKmD : D ≤ 2 * (K_max.card / 2) := oddDegDComp_two_mul_w_ge_D (hcomp K_max hKm)
  let errOf : ℕ → ℕ := fun h => if h ∈ C_sh then (layerW F h - Δ) - (Us h).card else 0
  have herr_ge7 : ∀ h, 7 ≤ h → errOf h = 0 := fun h hh7 => by
    dsimp only [errOf]; split_ifs with hh
    · rcases hCsh_big h hh with hneg | ⟨_, _, W_blue, _, _, _, _, hKm_Wb, hbud, hle⟩
      · dsimp only [F, Δ] at *; omega
      · have h7 := (chit_no2T_err_bounds (by omega) (by omega : 3 ≤ h) (by omega) hbud).2.2.2.2 hh7
        dsimp only [F, Δ] at *; omega
    · rfl
  have herr3 : 2 * errOf 3 ≤ D - 3 := by
    dsimp only [errOf]; split_ifs with hh
    · rcases hCsh_big 3 hh with hneg | ⟨_, _, W_blue, _, _, _, _, hKm_Wb, hbud, hle⟩
      · dsimp only [F, Δ] at *; omega
      · have h3 := (chit_no2T_err_bounds (by omega) (by omega : 3 ≤ 3) (by omega) hbud).1 rfl
        dsimp only [F, Δ] at *; omega
    · omega
  have herr4 : 10 * errOf 4 ≤ 3 * D - 4 := by
    dsimp only [errOf]; split_ifs with hh
    · rcases hCsh_big 4 hh with hneg | ⟨_, _, W_blue, _, _, _, _, hKm_Wb, hbud, hle⟩
      · dsimp only [F, Δ] at *; omega
      · have h4 := (chit_no2T_err_bounds (by omega) (by omega : 3 ≤ 4) (by omega) hbud).2.1 rfl
        dsimp only [F, Δ] at *; omega
    · omega
  have herr5 : 6 * errOf 5 ≤ D - 2 := by
    dsimp only [errOf]; split_ifs with hh
    · rcases hCsh_big 5 hh with hneg | ⟨_, _, W_blue, _, _, _, _, hKm_Wb, hbud, hle⟩
      · dsimp only [F, Δ] at *; omega
      · have h5 := (chit_no2T_err_bounds (by omega) (by omega : 3 ≤ 5) (by omega) hbud).2.2.1 rfl
        dsimp only [F, Δ] at *; omega
    · omega
  have herr6 : 14 * errOf 6 ≤ D - 4 := by
    dsimp only [errOf]; split_ifs with hh
    · rcases hCsh_big 6 hh with hneg | ⟨_, _, W_blue, _, _, _, _, hKm_Wb, hbud, hle⟩
      · dsimp only [F, Δ] at *; omega
      · have h6 := (chit_no2T_err_bounds (by omega) (by omega : 3 ≤ 6) (by omega) hbud).2.2.2.1 rfl
        dsimp only [F, Δ] at *; omega
    · omega
  set E_err := errOf 3 + errOf 4 + errOf 5 + errOf 6
  have hsum_le : ∑ h ∈ C_sh, ((layerW F h - Δ) - (Us h).card) ≤ E_err := by
    have h1 : ∑ h ∈ C_sh, ((layerW F h - Δ) - (Us h).card) = ∑ h ∈ C_sh, errOf h :=
      Finset.sum_congr rfl fun h hh => by dsimp only [errOf]; rw [if_pos hh]
    rw [h1, ← Finset.sum_filter_ne_zero (s := C_sh)]
    have hsub : C_sh.filter (fun h => errOf h ≠ 0) ⊆ ({3, 4, 5, 6} : Finset ℕ) := fun h hh => by
      rcases Finset.mem_filter.mp hh with ⟨hhC, hne⟩
      have hlt7 : h < 7 := by by_contra hge; exact hne (herr_ge7 h (not_lt.mp hge))
      have hhI := Finset.mem_Icc.mp (hCsh_sub hhC)
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    have h3456 : ∑ h ∈ ({3, 4, 5, 6} : Finset ℕ), errOf h = E_err := by
      rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_pair (by omega)]
      dsimp only [E_err]; ring
    exact le_trans (Finset.sum_le_sum_of_subset hsub) (le_of_eq h3456)
  have hW_ec : 2 * W - 1 + E_err ≤ e_const := by
    by_cases hW3 : 3 ≤ W
    · exact brA_err_sum_W3_local hD hW3 hWtop_2e herr3 herr4 herr5 herr6
    · have hWeq2 : W = 2 := by omega
      have hDe : D ≤ e_const := by rw [hWeq2] at hWtop_2e; omega
      have hw2 := brA_err_sum_W2_local hD hDe herr3 herr4 herr5 herr6
      rw [show 2 * W - 1 = 3 by omega]
      by_cases he3_0 : errOf 3 = 0
      · exact hw2.1 he3_0
      · by_cases he6_0 : errOf 6 = 0
        · exact hw2.2.1 he6_0
        · have h3C : 3 ∈ C_sh := by by_contra hn; dsimp only [errOf] at he3_0; rw [if_neg hn] at he3_0; exact he3_0 rfl
          have h6C : 6 ∈ C_sh := by by_contra hn; dsimp only [errOf] at he6_0; rw [if_neg hn] at he6_0; exact he6_0 rfl
          have hD7 : 7 ≤ D := by have := (Finset.mem_Icc.mp (hCsh_sub h6C)).2; omega
          rcases hCsh_big 3 h3C with hneg3 | ⟨x₃, hx₃, _, hpx₃, hcv₃, hW3_la, hbig3, _, _, _⟩
          · dsimp only [errOf, F, Δ] at he3_0 hneg3; rw [if_pos h3C] at he3_0; omega
          · rcases hCsh_big 6 h6C with hneg6 | ⟨x₆, hx₆, Wb₆, hpx₆, _, _, _, hKm_Wb₆, _, hle6⟩
            · dsimp only [errOf, F, Δ] at he6_0 hneg6; rw [if_pos h6C] at he6_0; omega
            · have hcb6_ge : K_max.card / 2 + 2 ≤ countGe (m.drop (d - x₆)) 6 := by
                dsimp only [errOf, F, Δ] at he6_0 hle6; rw [if_pos h6C] at he6_0; omega
              have h36' : 8 * errOf 3 ≤ 3 * D - 28 := by
                have hb := chit_h3_h6_deg_pack_bound hD7 hdeg hn hm hS hG hnd hdisj hK2 hcomp
                  hUdeg3 hKm hKmax hx₃ hx₆ hpx₃ hpx₆ hW3_la hcv₃ hbig3 hcb6_ge
                dsimp only [errOf, F, Δ]; rw [if_pos h3C]; exact hb
              exact hw2.2.2 h36' hD7
  omega

end Erdos561
