module

public import Erdos561.Gap3.Arith.Gap3Leaf3ChitNo2TArith
public import Erdos561.Gap3.Leaf3.Gap3Leaf3ChitNo2TDichot

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

lemma chit_ge_delta_drop_er {N D : ℕ} {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hFne : (shiftFam n m d S 0).Nonempty)
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X : Finset (Fin N)}
    {K_max : Finset (Fin N)} (hKm : K_max ∈ Ks) (hKmax : ∀ K ∈ Ks, K.card / 2 ≤ K_max.card / 2)
    {h : ℕ} (hh : 1 ≤ h)
    (hWh_ge : ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) ≤
      layerW (shiftFam n m d S 0) h) :
    let Ks_er := Ks.erase K_max
    let Δ_er := (Ks_er.map (fun K => (K.card - 1) / 2)).sum + X.card
    let F_er := shiftFam n m (d + Δ_er) (finsetAdd S (achievableSet Ks_er X)) 0
    layerW (shiftFam n m d S 0) h ≤ Δ_er + layerW F_er h := by
  intro Ks_er Δ_er F_er
  by_contra hlt; push Not at hlt
  have hnd_er : Ks_er.Nodup := hnd.erase K_max
  have hodd_er : ∀ K ∈ Ks_er, Odd K.card := fun K hK => (hcomp K (List.mem_of_mem_erase hK)).hodd
  obtain ⟨K₂, hK₂_er, _, hW_le⟩ :=
    trapped_layer_gap_ub hn hm hS hFne hnd_er hodd_er hh hlt
  have hK₂_le : K₂.card / 2 ≤ K_max.card / 2 := hKmax K₂ (List.mem_of_mem_erase hK₂_er)
  have hperm : Ks.Perm (K_max :: Ks_er) := List.perm_cons_erase hKm
  have hsum := (hperm.map (fun K => (K.card - 1) / 2)).sum_eq
  rw [List.map_cons, List.sum_cons] at hsum
  have hodd_max := oddDegDComp_card_eq (hcomp K_max hKm)
  omega

lemma chit_noChit_br2B_hmin_false {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    {a_top b_top : List ℕ} (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X : Finset (Fin N)}
    {h_min : ℕ} (hhmin_I : h_min ∈ Finset.Icc 3 (D - 1))
    (hhmin_lt : ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
      layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
        (finsetAdd S (achievableSet Ks X)) 0) h_min <
      layerW (shiftFam n m d S 0) h_min)
    (hWhmin_ge : ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
      layerW (shiftFam n m d S 0) (D + 1) ≤ layerW (shiftFam n m d S 0) h_min)
    (hnoChit : layerW (shiftFam n m d S 0) h_min ≤
      max (countGe a_top h_min + b_top.length - 1) (countGe a_top (h_min - 1) + countGe b_top 2 - 1))
    (hbr2B : countGe a_top h_min + b_top.length - 1 < countGe a_top (h_min - 1) + countGe b_top 2 - 1) :
    False := by
  set F := shiftFam n m d S 0
  set w_tot := (Ks.map (fun K => (K.card - 1) / 2)).sum
  set Δ := w_tot + X.card
  set F' := shiftFam n m (d + Δ) (finsetAdd S (achievableSet Ks X)) 0
  set W := layerW F (D + 1)
  have hF_val := isValidFam_shiftFam hn hm d S 0
  have ha_v : IsValidSeq a_top := (hF_val _ hmem).1
  have hb_v : IsValidSeq b_top := (hF_val _ hmem).2
  have hw_eq : (Ks.map (fun K => K.card / 2)).sum = w_tot := by
    congr 1; exact List.map_congr_left fun K hK => by have := oddDegDComp_card_eq (hcomp K hK); omega
  have hcaD_pos : 1 ≤ countGe a_top D :=
    Nat.succ_le_of_lt ((getElem_ge_iff_lt_countGe ha_v.2.2 (isValidSeq_length_pos ha_v) D).mp (by omega))
  have hcb2_pos : 1 ≤ countGe b_top 2 :=
    Nat.succ_le_of_lt ((getElem_ge_iff_lt_countGe hb_v.2.2 (isValidSeq_length_pos hb_v) 2).mp (by omega))
  have hWtop_ge : countGe a_top D + countGe b_top 2 - 1 ≤ W :=
    (shiftFam_layerW_upper_k0 (by omega) hn hm hS hmem haD hb2).2.2.2
  have hcb2_le_W : countGe b_top 2 ≤ W := by omega
  rw [max_eq_right (le_of_lt hbr2B)] at hnoChit
  have hhmin_I' := Finset.mem_Icc.mp hhmin_I
  have hca_le_Δ : countGe a_top (h_min - 1) ≤ Δ := by
    by_contra hgt; push Not at hgt
    have hΔA : Δ ∈ achievableSet Ks X := mem_achievableSet_iff.mpr
      ⟨Ks.toFinset, Finset.Subset.rfl, X.card, le_rfl, by rw [List.sum_toFinset _ hnd, hw_eq]⟩
    have hdrop := layerW_drop_of_achievable_k0 hn hm hS hmem hnd
      (fun K hK => (hcomp K hK).hodd) hΔA (h := h_min) (u := h_min - 1) (v := 2)
      (by omega) (by omega) hgt (by change Δ - Δ < countGe b_top 2; omega)
    change countGe a_top (h_min - 1) + countGe b_top 2 - 1 ≤ Δ + layerW F' h_min at hdrop
    omega
  omega

lemma chit_all_u1_big_close {N D : ℕ} (hD : 4 ≤ D)
    {G : SimpleGraph (Fin N)} (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hK2 : 2 ≤ Ks.length) (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (hWtop_2e : D * layerW (shiftFam n m d S 0) (D + 1) ≤
      2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    {X : Finset (Fin N)} {Us : ℕ → Finset (Fin N)}
    (hUdeg3 : ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) (Us 3)).degree w ≤ 2)
    {K_max : Finset (Fin N)} (hKm : K_max ∈ Ks) (hKmax : ∀ K ∈ Ks, K.card / 2 ≤ K_max.card / 2)
    {h_min : ℕ} (hhmin_I : h_min ∈ Finset.Icc 3 (D - 1))
    (hW2 : 2 ≤ layerW (shiftFam n m d S 0) (D + 1))
    (hA_lb : (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum +
      (∑ h ∈ Finset.Icc h_min (D - 1), (Us h).card) + X.card + 2 ≤
      (∑ h ∈ (Finset.Icc h_min (D - 1)).filter
        (fun h => (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card < layerW (shiftFam n m d S 0) h),
        (layerW (shiftFam n m d S 0) h -
          ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))) +
      layerW (shiftFam n m d S 0) (D + 1))
    (hu1_big : ∀ h ∈ (Finset.Icc h_min (D - 1)).filter
        (fun h => (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card < layerW (shiftFam n m d S 0) h),
      layerW (shiftFam n m d S 0) h + 1 ≤
        ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) + (Us h).card ∨
      ∃ x ∈ S, ∃ W_blue : ℕ,
        (n.drop x, m.drop (d - x)) ∈ shiftFam n m d S 0 ∧
        1 ≤ countGe (m.drop (d - x)) h ∧
        layerW (shiftFam n m d S 0) h ≤ (n.drop x).length + countGe (m.drop (d - x)) h - 1 ∧
        K_max.card + bdryDef G D K_max < (h + 1) * countGe (m.drop (d - x)) h ∧
        K_max.card / 2 ≤ W_blue ∧
        (h + 1) * countGe (m.drop (d - x)) h ≤ 4 * W_blue + 2 * D - 2 ∧
        layerW (shiftFam n m d S 0) h -
          ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) ≤
          (Us h).card + (countGe (m.drop (d - x)) h - 1 - W_blue)) :
    False := by
  set F := shiftFam n m d S 0
  set w_tot := (Ks.map (fun K => (K.card - 1) / 2)).sum
  set e_const := (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum
  set Δ := w_tot + X.card
  set W := layerW F (D + 1)
  set I_pos := (Finset.Icc h_min (D - 1)).filter (fun h => Δ < layerW F h)
  set S_peel := ∑ h ∈ Finset.Icc h_min (D - 1), (Us h).card
  set A_pos := ∑ h ∈ I_pos, (layerW F h - Δ)
  have hKmD : D ≤ 2 * (K_max.card / 2) := oddDegDComp_two_mul_w_ge_D (hcomp K_max hKm)
  let errOf (h : ℕ) : ℕ :=
    if h ∈ I_pos then (layerW F h - Δ) - (Us h).card else 0
  have herr_I : ∀ h ∈ I_pos, layerW F h - Δ ≤ (Us h).card + errOf h := fun h hh => by
    dsimp only [errOf]; rw [if_pos hh]; omega
  have herr_ge7 : ∀ h, 7 ≤ h → errOf h = 0 := fun h hh7 => by
    dsimp only [errOf]
    split_ifs with hhI
    · rcases hu1_big h hhI with hneg | ⟨x, _, W_blue, _, _, _, _, hKm_Wb, hbud, hle⟩
      · omega
      · have hWbD : D ≤ 2 * W_blue := by omega
        have h7 := (chit_no2T_err_bounds hD (by omega : 3 ≤ h) hWbD hbud).2.2.2.2 hh7
        omega
    · rfl
  have herr_3 : errOf 3 ≤ (D - 3) / 2 := by
    dsimp only [errOf]; split_ifs with hhI
    · rcases hu1_big 3 hhI with hneg | ⟨x, _, W_blue, _, _, _, _, hKm_Wb, hbud, hle⟩
      · omega
      · have h3 := (chit_no2T_err_bounds hD (by omega : 3 ≤ 3) (by omega) hbud).1 rfl
        omega
    · omega
  have herr_4 : 10 * errOf 4 ≤ 3 * D - 14 := by
    dsimp only [errOf]; split_ifs with hhI
    · rcases hu1_big 4 hhI with hneg | ⟨x, _, W_blue, _, _, _, _, hKm_Wb, hbud, hle⟩
      · omega
      · have h4 := (chit_no2T_err_bounds hD (by omega : 3 ≤ 4) (by omega) hbud).2.1 rfl
        omega
    · omega
  have herr_5 : 6 * errOf 5 ≤ D - 8 := by
    dsimp only [errOf]; split_ifs with hhI
    · rcases hu1_big 5 hhI with hneg | ⟨x, _, W_blue, _, _, _, _, hKm_Wb, hbud, hle⟩
      · omega
      · have h5 := (chit_no2T_err_bounds hD (by omega : 3 ≤ 5) (by omega) hbud).2.2.1 rfl
        omega
    · omega
  have herr_6 : 14 * errOf 6 ≤ D - 18 := by
    dsimp only [errOf]; split_ifs with hhI
    · rcases hu1_big 6 hhI with hneg | ⟨x, _, W_blue, _, _, _, _, hKm_Wb, hbud, hle⟩
      · omega
      · have h6 := (chit_no2T_err_bounds hD (by omega : 3 ≤ 6) (by omega) hbud).2.2.2.1 rfl
        omega
    · omega
  have hI_sub : I_pos ⊆ Finset.Icc h_min (D - 1) := Finset.filter_subset ..
  have hhmin_I' := Finset.mem_Icc.mp hhmin_I
  have hA_sum : A_pos ≤ S_peel + (errOf 3 + errOf 4 + errOf 5 + errOf 6) := by
    have h1 : A_pos ≤ ∑ h ∈ I_pos, ((Us h).card + errOf h) := Finset.sum_le_sum herr_I
    rw [Finset.sum_add_distrib] at h1
    have hS1 : ∑ h ∈ I_pos, (Us h).card ≤ S_peel :=
      Finset.sum_le_sum_of_subset hI_sub
    have hsub_36 : ∀ h ∈ I_pos, errOf h ≠ 0 → h ∈ ({3, 4, 5, 6} : Finset ℕ) := fun h hhI hne => by
      have hhI' := Finset.mem_Icc.mp (hI_sub hhI)
      have hlt7 : h < 7 := by by_contra hge; push Not at hge; exact hne (herr_ge7 h hge)
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    have hS2 : ∑ h ∈ I_pos, errOf h ≤ ∑ h ∈ ({3, 4, 5, 6} : Finset ℕ), errOf h := by
      rw [← Finset.sum_filter_ne_zero (s := I_pos)]
      exact Finset.sum_le_sum_of_subset (fun h hh => hsub_36 h (Finset.mem_filter.mp hh).1 (Finset.mem_filter.mp hh).2)
    have h3456 : ∑ h ∈ ({3, 4, 5, 6} : Finset ℕ), errOf h =
        errOf 3 + errOf 4 + errOf 5 + errOf 6 := by
      rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_pair (by omega)]; ring
    omega
  have herr_lb : e_const + X.card + 2 ≤ errOf 3 + errOf 4 + errOf 5 + errOf 6 + W := by
    change e_const + S_peel + X.card + 2 ≤ A_pos + W at hA_lb
    omega
  by_cases hW3 : 3 ≤ W
  · have hW3_ub := chit_no2T_err_sum_W3 hD hW3 hWtop_2e herr_3 herr_4 herr_5 herr_6
    omega
  · have hW_eq2 : W = 2 := by omega
    have hDe : D ≤ e_const := by
      change D * W ≤ 2 * e_const at hWtop_2e
      rw [hW_eq2] at hWtop_2e; omega
    by_cases he3_0 : errOf 3 = 0
    · have hW2 := (chit_no2T_err_sum_W2_drop hD herr_3 herr_4 herr_5 herr_6).1
      omega
    · by_cases he6_0 : errOf 6 = 0
      · have hW2 := (chit_no2T_err_sum_W2_drop hD herr_3 herr_4 herr_5 herr_6).2.1
        omega
      · have h3I : 3 ∈ I_pos := by
          by_contra hnot; dsimp only [errOf] at he3_0; rw [if_neg hnot] at he3_0; exact he3_0 rfl
        have h6I : 6 ∈ I_pos := by
          by_contra hnot; dsimp only [errOf] at he6_0; rw [if_neg hnot] at he6_0; exact he6_0 rfl
        have hD7 : 7 ≤ D := by have := (Finset.mem_Icc.mp (hI_sub h6I)).2; omega
        rcases hu1_big 3 h3I with hneg | ⟨x₃, hx₃S, W_b3, hpx₃, hcv3, hW3_le, hbig3, _, _, hle3⟩
        · dsimp only [errOf] at he3_0; rw [if_pos h3I] at he3_0; omega
        rcases hu1_big 6 h6I with hneg | ⟨x₆, hx₆S, W_b6, hpx₆, _, _, _, hKm_Wb6, _, hle6⟩
        · dsimp only [errOf] at he6_0; rw [if_pos h6I] at he6_0; omega
        have he6_pos : 1 ≤ errOf 6 := Nat.pos_of_ne_zero he6_0
        have hcv6_big : K_max.card / 2 + 2 ≤ countGe (m.drop (d - x₆)) 6 := by
          dsimp only [errOf] at he6_pos; rw [if_pos h6I] at he6_pos; omega
        have h36 := chit_h3_h6_deg_pack_bound hD7 hdeg hn hm hS hG hnd hdisj hK2 hcomp hUdeg3
          hKm hKmax hx₃S hx₆S hpx₃ hpx₆ hW3_le hcv3 hbig3 hcv6_big
        have he3_eq : errOf 3 = layerW F 3 - Δ - (Us 3).card := by
          dsimp only [errOf]; rw [if_pos h3I]
        dsimp only at h36
        have h36' : 8 * errOf 3 ≤ 3 * D - 28 := by rw [he3_eq]; exact h36
        have hW2 := (chit_no2T_err_sum_W2_drop hD herr_3 herr_4 herr_5 herr_6).2.2 h36'
        omega


end Erdos561
