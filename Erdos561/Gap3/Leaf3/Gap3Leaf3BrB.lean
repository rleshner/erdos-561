module

public import Erdos561.Gap3.Leaf3.Gap3Leaf3BrBHelpers
public import Erdos561.Gap3.Leaf3.Gap3Leaf3BrBStep1

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

private lemma nat_mul_split_D {D k Δ : ℕ} (hD : 4 ≤ D) (hk : k ≤ D - 2) :
    2 * Δ + (D - 2 - k) * Δ + k * Δ = D * Δ := by
  rw [← Nat.add_mul, ← Nat.add_mul]; congr 1; omega

private lemma nat_mul_split_D1 {D k x : ℕ} (hD : 4 ≤ D) (hk : k ≤ D - 2) :
    x + (D - 2 - k) * x = (D - 1 - k) * x := by
  have h1 : D - 1 - k = 1 + (D - 2 - k) := by omega
  rw [h1, Nat.add_mul, one_mul]

private lemma brB_large_WD1_combine
    {LF S1D W1 W2 SM SL Wv Δv ws wms spv tpv cb2v extv
     D_v k_v ec_v ecsub_v p_v kdrop eH eG : ℕ}
    (hLF : LF = S1D + Wv)
    (hS1D : S1D = W1 + W2 + SM + SL)
    (hW1 : W1 + ws + 1 = Δv + spv + tpv)
    (hW2 : W2 + wms + 1 = Δv + cb2v)
    (hSM : SM + (D_v - 2 - k_v) * wms ≤ (D_v - 2 - k_v) * Δv + (D_v - 2 - k_v) * (cb2v - 2))
    (hSL : SL + kdrop ≤ k_v * Δv)
    (hsave : ws + (k_v - 1) * cb2v + (p_v - 2) * (ecsub_v - Wv + 1) ≤ kdrop)
    (hpeel : tpv + cb2v + spv + extv ≤ 2 * ws + 1 + eH)
    (harith : (D_v - 2 - k_v) * (cb2v - 2) + Wv ≤
      (D_v - 1 - k_v) * wms + 1 + extv + (k_v - 1) * cb2v + (p_v - 2) * (ecsub_v - Wv + 1) + ec_v)
    (hD_Δ : 2 * Δv + (D_v - 2 - k_v) * Δv + k_v * Δv = D_v * Δv)
    (hws_D : wms + (D_v - 2 - k_v) * wms = (D_v - 1 - k_v) * wms)
    (hG : D_v * Δv + ec_v + eH ≤ eG) :
    LF ≤ eG := by
  linarith only [hLF, hS1D, hW1, hW2, hSM, hSL, hsave, hpeel, harith, hD_Δ, hws_D, hG]

/-- **Complete Unconditional Closure of Gap 3 Leaf 3 Branch (3)**:
`D ≥ 4`, `|Ks| ≥ 2`, `k = 0`, `1 ∉ T(Ks)`, `C_hit = ∅`, `2 ∈ T(Ks)`, `c_b(2) ≥ 2`,
and `W_2 = s + c_b(2) - 1 > c_a(2) + t - 1`! -/
theorem gap3_leaf3_d4_multi_K_2inT_noChit_brB {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    (a_top b_top : List ℕ) (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    (hcb2_ge2 : 2 ≤ countGe b_top 2)
    (hbrB : countGe a_top 2 + b_top.length - 1 < a_top.length + countGe b_top 2 - 1)
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hK2 : 2 ≤ Ks.length) (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (he_del : G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard)
    (hWtop_2e : D * layerW (shiftFam n m d S 0) (D + 1) ≤
      2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    (X : Finset (Fin N))
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (h1_hit : ∃ y ∈ achievableSet Ks X, y < a_top.length ∧
      ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) - y < b_top.length)
    (h2_trap : ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
      layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
        (finsetAdd S (achievableSet Ks X)) 0) 2 <
      layerW (shiftFam n m d S 0) 2)
    (hno_Chit : ∀ h ∈ Finset.Icc 3 D,
      layerW (shiftFam n m d S 0) h ≤
        max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1) + countGe b_top 2 - 1)) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  set F := shiftFam n m d S 0
  set w_tot := (Ks.map (fun K => (K.card - 1) / 2)).sum
  set e_const := (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum
  set Δ := w_tot + X.card
  set F' := shiftFam n m (d + Δ) (finsetAdd S (achievableSet Ks X)) 0
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  have hF_val := isValidFam_shiftFam hn hm d S 0
  have ha_v : IsValidSeq a_top := (hF_val _ hmem).1
  have hb_v : IsValidSeq b_top := (hF_val _ hmem).2
  have hArr_ab := hG (a_top, b_top) hmem
  have hb_le2 : ∀ i : Fin b_top.length, b_top[i] ≤ 2 := fun i => by
    have h1 : b_top[i] ≤ b_top[0]'(isValidSeq_length_pos hb_v) :=
      isValidSeq_antitone hb_v (show (⟨0, isValidSeq_length_pos hb_v⟩ : Fin b_top.length) ≤ i from Fin.mk_le_mk.mpr (Nat.zero_le _))
    omega
  have hw_eq : (Ks.map (fun K => K.card / 2)).sum = w_tot := by
    congr 1; refine List.map_congr_left (fun K hK => by have := oddDegDComp_card_eq (hcomp K hK); omega)
  obtain ⟨hW1_eq, hW2_eq, _, hWtop_ge⟩ := shiftFam_layerW_upper_k0 (by omega) hn hm hS hmem haD hb2
  change layerW F 1 = a_top.length + b_top.length - 1 at hW1_eq
  change layerW F 2 = max (countGe a_top 2 + b_top.length - 1) (a_top.length + countGe b_top 2 - 1) at hW2_eq
  change countGe a_top D + countGe b_top 2 - 1 ≤ layerW F (D + 1) at hWtop_ge
  have hW2_val : layerW F 2 = a_top.length + countGe b_top 2 - 1 := by
    rw [hW2_eq]; exact max_eq_right (le_of_lt hbrB)
  have hcaD_pos : 1 ≤ countGe a_top D :=
    Nat.succ_le_of_lt ((getElem_ge_iff_lt_countGe ha_v.2.2 (isValidSeq_length_pos ha_v) D).mp (by omega))
  have hWD1_ge2 : 2 ≤ layerW F (D + 1) := by omega
  have hLF_sum : targetLFam F = (∑ h ∈ Finset.Icc 1 D, layerW F h) + layerW F (D + 1) := by
    rw [targetLFam_eq_sum_layerW_D hF_val hell,
        show Finset.Icc 1 (D + 1) = insert (D + 1) (Finset.Icc 1 D) by ext x; simp; omega,
        Finset.sum_insert (by simp), add_comm]
  have htrapB : ∀ z ∈ achievableSet Ks X, z < countGe b_top 2 →
      ((Ks.map (fun K => K.card / 2)).sum + X.card) - z < a_top.length → False := by
    intro z hz hzb hza
    have hz_le : z ≤ (Ks.map (fun K => K.card / 2)).sum + X.card := achievableSet_le_delta hnd hz
    have hyA : ((Ks.map (fun K => K.card / 2)).sum + X.card) - z ∈ achievableSet Ks X :=
      (achievableSet_symm hnd hz_le).mp hz
    have hdrop := layerW_drop_of_achievable_k0 hn hm hS hmem hnd (fun K hK => (hcomp K hK).hodd)
      hyA (h := 2) (u := 1) (v := 2) (by omega) (by omega)
      (by rw [ns_countGe_one_eq_length ha_v]; exact hza) (by omega)
    rw [ns_countGe_one_eq_length ha_v] at hdrop
    change a_top.length + countGe b_top 2 - 1 ≤ Δ + layerW F' 2 at hdrop; omega
  have h1_hit_sym : ∃ z ∈ achievableSet Ks X, z < b_top.length ∧
      ((Ks.map (fun K => K.card / 2)).sum + X.card) - z < a_top.length := by
    obtain ⟨y, hyA, hya, hyb⟩ := h1_hit
    have hy_le := achievableSet_le_delta hnd hyA
    exact ⟨((Ks.map (fun K => K.card / 2)).sum + X.card) - y,
      (achievableSet_symm hnd hy_le).mp hyA, by omega, by omega⟩
  obtain ⟨K_star, hK_mem, Ks₂, hKs₂_sub, _, hW2r_lt, hcb2_le, ht_gt, hW1r_lt, hs_le⟩ :=
    exists_gap_partition_tight_upper hnd (by omega : 1 ≤ countGe b_top 2)
      (isValidSeq_length_pos ha_v) (by omega) htrapB h1_hit_sym
  set Ks₁ := (Ks.toFinset.erase K_star) \ Ks₂
  set W₂ := ∑ K ∈ Ks₂, K.card / 2
  set W₁ := ∑ K ∈ Ks₁, K.card / 2
  set w_star := K_star.card / 2
  set s := a_top.length
  set t := b_top.length
  set Δ' := W₁ + W₂ + X.card
  have hΔ_split : Δ = W₁ + W₂ + X.card + w_star := by
    have hsum_all : ∑ K ∈ Ks.toFinset, K.card / 2 = w_tot := by rw [List.sum_toFinset _ hnd, hw_eq]
    have herase : w_star + ∑ K ∈ Ks.toFinset.erase K_star, K.card / 2 = w_tot := by
      rw [← hsum_all]; exact Finset.add_sum_erase Ks.toFinset (fun K => K.card / 2) (List.mem_toFinset.mpr hK_mem)
    have hpart : W₁ + W₂ = ∑ K ∈ Ks.toFinset.erase K_star, K.card / 2 := Finset.sum_sdiff hKs₂_sub
    omega
  have hG_lb : D * Δ + e_const + H.edgeSet.ncard ≤ G.edgeSet.ncard := by
    have hmul : D * Δ = D * w_tot + D * X.card := Nat.mul_add D w_tot X.card
    dsimp only [Δ, w_tot, e_const, H] at he_del he_X hmul ⊢; omega
  -- **STEP 1**: `Δ' < t`
  by_cases hΔ'_lt_t : Δ' < t
  · exact brB_step1_t_gt_delta_prime hD hn hm hS hG hell hIH a_top b_top hmem haD hb2 hcb2_ge2
      hW2_val hno_Chit Ks hnd hdisj hK2 hcomp hWtop_2e X he_X K_star hK_mem Ks₂ hKs₂_sub
      hW2r_lt hW1r_lt hΔ'_lt_t
  -- **STEP 2**: `t ≤ Δ'`!
  push Not at hΔ'_lt_t
  set sp := s - (W₁ + X.card)
  set tp := t - W₂
  set cb2p := countGe b_top 2 - W₂
  set extra := min (sp - 1) (cb2p - 1)
  have hW1r_lt' : W₁ + X.card < s := hW1r_lt
  have hs_le' : s ≤ W₁ + w_star := hs_le
  have hW2r_lt' : W₂ + X.card < countGe b_top 2 := hW2r_lt
  have hcb2_le' : countGe b_top 2 ≤ W₂ + w_star := hcb2_le
  have ht_gt' : W₂ + w_star < t := ht_gt
  have hpeel := symm_peeled_forest_bound ha_v hb_v hb_le2 hArr_ab hcomp hK_mem hKs₂_sub (X := X)
    (by dsimp only [Ks₁, W₁, s] at hW1r_lt'; omega)
    (by dsimp only [Ks₁, W₁, w_star, s] at hs_le'; omega)
    (by dsimp only [W₂] at hW2r_lt'; omega)
    (by dsimp only [W₂, w_star] at hcb2_le'; omega)
    (by dsimp only [W₂, w_star, t] at ht_gt'; omega)
  change tp + cb2p + sp + extra ≤ 2 * w_star + 1 + H.edgeSet.ncard at hpeel
  have hca2_le_s : countGe a_top 2 ≤ s := List.length_filter_le ..
  have hcb2_le_t : countGe b_top 2 ≤ t := List.length_filter_le ..
  have hmid_ub : ∀ h ∈ Finset.Icc 3 D, layerW F h + (w_star - sp) ≤ Δ + (cb2p - 2) := fun h hh =>
    brB_mid_ub_nat (hno_Chit h hh) (ns_countGe_antitone a_top (by have := (Finset.mem_Icc.mp hh).1; omega))
      (ns_countGe_antitone a_top (by have := (Finset.mem_Icc.mp hh).1; omega))
      hca2_le_s hcb2_le_t hbrB hΔ_split rfl rfl hW1r_lt' hs_le' hW2r_lt'
  have hW1_bd : layerW F 1 + w_star + 1 = Δ + sp + tp := by
    have : s = W₁ + X.card + sp := by dsimp only [sp]; omega
    have : t = W₂ + tp := by dsimp only [tp]; omega
    have : 1 ≤ s + t := by omega
    omega
  have hW2_bd : layerW F 2 + (w_star - sp) + 1 = Δ + cb2p := by
    have : s = W₁ + X.card + sp := by dsimp only [sp]; omega
    have : countGe b_top 2 = W₂ + cb2p := by dsimp only [cb2p]; omega
    have : sp ≤ w_star := by dsimp only [sp]; omega
    have : 1 ≤ s + countGe b_top 2 := by omega
    omega
  by_cases hW4 : layerW F (D + 1) ≤ 4
  · have hWD_ub : layerW F D + w_star ≤ Δ + max (layerW F (D + 1) - cb2p) (2 * cb2p - 3 - (w_star - sp)) :=
      brB_WD_ub_nat (hno_Chit D (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))
        (ns_countGe_antitone a_top (by omega)) hbrB hWtop_ge hcaD_pos hcb2_ge2
        hΔ'_lt_t rfl hΔ_split rfl rfl rfl hW1r_lt' hs_le' hW2r_lt' ht_gt'
    have hsum_3Dm1 : (∑ h ∈ Finset.Icc 3 (D - 1), layerW F h) + (D - 3) * (w_star - sp) ≤
        (D - 3) * Δ + (D - 3) * (cb2p - 2) := by
      have hcard : (Finset.Icc 3 (D - 1)).card = D - 3 := by rw [Nat.card_Icc]; omega
      have h1 : ∑ h ∈ Finset.Icc 3 (D - 1), (layerW F h + (w_star - sp)) ≤
          ∑ _h ∈ Finset.Icc 3 (D - 1), (Δ + (cb2p - 2)) :=
        Finset.sum_le_sum (fun h hh =>
          hmid_ub h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; omega⟩))
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, hcard, smul_eq_mul, smul_eq_mul, Nat.mul_add] at h1
      exact h1
    have hsum_1D : ∑ h ∈ Finset.Icc 1 D, layerW F h =
        layerW F 1 + layerW F 2 + (∑ h ∈ Finset.Icc 3 (D - 1), layerW F h) + layerW F D := by
      have hset : Finset.Icc 1 D = insert 1 (insert 2 (insert D (Finset.Icc 3 (D - 1)))) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hset, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
          Finset.sum_insert (by simp; omega)]; ring
    have hcb2p_le_ws : cb2p ≤ w_star := Nat.sub_le_of_le_add (by linarith only [hcb2_le'])
    have hcb2p_ge1 : 1 ≤ cb2p := Nat.le_sub_of_add_le' (by linarith only [hW2r_lt'])
    have hcb2_le_W : countGe b_top 2 ≤ layerW F (D + 1) :=
      le_trans (Nat.le_sub_of_add_le (by linarith only [hcaD_pos])) hWtop_ge
    have hcb2p_le_W : cb2p ≤ layerW F (D + 1) := le_trans (Nat.sub_le _ _) hcb2_le_W
    have hsp_ge1 : 1 ≤ sp := Nat.le_sub_of_add_le' (by linarith only [hW1r_lt'])
    have hsp_le_ws : sp ≤ w_star := Nat.sub_le_of_le_add (by linarith only [hs_le'])
    have harith := brB_small_WD1_arith (extra := extra) hD hWD1_ge2 hW4 hcb2p_ge1 hcb2p_le_W hsp_ge1 hsp_le_ws hcb2p_le_ws rfl hWtop_2e
    have hD_Δ : 3 * Δ + (D - 3) * Δ = D * Δ := by rw [← Nat.add_mul]; congr 1; omega
    have hws_D : (w_star - sp) + (D - 3) * (w_star - sp) = (D - 2) * (w_star - sp) := by
      have hD2 : D - 2 = 1 + (D - 3) := by omega
      rw [hD2, Nat.add_mul, one_mul]
    linarith only [hLF_sum, hsum_1D, hW1_bd, hW2_bd, hsum_3Dm1, hWD_ub, hpeel, harith, hD_Δ, hws_D, hG_lb]
  · push Not at hW4
    set W := layerW F (D + 1)
    set p := if W = 5 then (if 6 ≤ D then 3 else 2) else W / 2
    have hW_le_len : W ≤ Ks.length := by
      have : D * W ≤ D * Ks.length := le_trans hWtop_2e (two_mul_econst_le_D_mul_len G D Ks)
      exact Nat.le_of_mul_le_mul_left this (by omega)
    have hp_ge2 : 2 ≤ p := by dsimp only [p]; split_ifs <;> omega
    have hp_lt : p < Ks.length := by
      have : p < W := by dsimp only [p]; split_ifs <;> omega
      omega
    obtain ⟨Ks_sub, Ks_drop, hnd_s, hdisj_s, hlen_s, hlen_d, hsub_m, hdrop_m, hge_w, hsum_f, hcov⟩ :=
      exists_top_p_erase p Ks hnd hdisj hp_lt
    have hne_s : Ks_sub ≠ [] := by intro h; subst h; simp at hlen_s; omega
    obtain ⟨K_rem, hKrem_mem, hKrem_max⟩ := exists_max_mem Ks_sub hne_s (fun K => K.card / 2)
    set w_rem := K_rem.card / 2
    set w_sub := (Ks_sub.map (fun K => (K.card - 1) / 2)).sum
    set w_drop := (Ks_drop.map (fun K => (K.card - 1) / 2)).sum
    set ec_sub := (Ks_sub.map (fun K => (D - bdryDef G D K) / 2)).sum
    set ec_drop := (Ks_drop.map (fun K => (D - bdryDef G D K) / 2)).sum
    set Δ_sub := w_sub + X.card
    have hw_sub_eq : (Ks_sub.map (fun K => K.card / 2)).sum = w_sub := by
      congr 1; refine List.map_congr_left (fun K hK => by have := oddDegDComp_card_eq (hcomp K (hsub_m K hK)); omega)
    have hw_drop_eq : (Ks_drop.map (fun K => K.card / 2)).sum = w_drop := by
      congr 1; refine List.map_congr_left (fun K hK => by have := oddDegDComp_card_eq (hcomp K (hdrop_m K hK)); omega)
    have hΔ_eq_sum : Δ = Δ_sub + w_drop := by
      have := hsum_f (fun K => (K.card - 1) / 2); dsimp only [Δ, w_tot, Δ_sub, w_sub, w_drop] at *; omega
    have hec_eq_sum : e_const = ec_sub + ec_drop := hsum_f (fun K => (D - bdryDef G D K) / 2)
    have hec_drop_ub : 2 * ec_drop ≤ D * p := by
      have := two_mul_econst_le_D_mul_len G D Ks_drop; rw [hlen_d] at this; exact this
    have hec_sub_lb : D * (W - p) ≤ 2 * ec_sub := by
      have hmul : D * (W - p) + D * p = D * W := by rw [← Nat.mul_add, Nat.sub_add_cancel (by dsimp only [p]; split_ifs <;> omega)]
      linarith only [hWtop_2e, hec_eq_sum, hec_drop_ub, hmul]
    have hec_sub_geW : W ≤ ec_sub := by
      have h1 : 2 * W ≤ D * (W - p) := by
        dsimp only [p]
        split_ifs with h1 h2
        · rw [h1]; omega
        · rw [h1]; omega
        · have : 4 * (W - W / 2) ≤ D * (W - W / 2) := Nat.mul_le_mul_right _ hD; omega
      omega
    have hw_drop_lb : w_star + (p - 2) * w_rem + w_rem ≤ w_drop := by
      have hall_ge : ∀ K ∈ Ks_drop, w_rem ≤ K.card / 2 := fun K hK => hge_w K hK K_rem hKrem_mem
      rcases hcov K_star hK_mem with hKs_in | hKd_in
      · have hws_le : w_star ≤ w_rem := hKrem_max K_star hKs_in
        have hp_wrem : p * w_rem ≤ w_drop := by
          rw [← hw_drop_eq]
          have h1 : (Ks_drop.map (fun _ => w_rem)).sum ≤ (Ks_drop.map (fun K => K.card / 2)).sum :=
            List.sum_le_sum hall_ge
          simp only [List.map_const', List.sum_replicate, smul_eq_mul, hlen_d] at h1; exact h1
        have hpmul : w_rem + (p - 2) * w_rem + w_rem = p * w_rem := by
          have : 1 + (p - 2) + 1 = p := by omega
          calc w_rem + (p - 2) * w_rem + w_rem = (1 + (p - 2) + 1) * w_rem := by ring
            _ = p * w_rem := by rw [this]
        linarith only [hws_le, hp_wrem, hpmul]
      · have hperm := List.perm_cons_erase hKd_in
        have hsplit : w_drop = w_star + ((Ks_drop.erase K_star).map (fun K => K.card / 2)).sum := by
          rw [← hw_drop_eq]
          have := (hperm.map (fun K => K.card / 2)).sum_eq
          simp only [List.map_cons, List.sum_cons] at this; exact this
        have hlen_er : (Ks_drop.erase K_star).length = p - 1 := by
          rw [List.length_erase_of_mem hKd_in, hlen_d]
        have hrest : (p - 1) * w_rem ≤ ((Ks_drop.erase K_star).map (fun K => K.card / 2)).sum := by
          have h1 : ((Ks_drop.erase K_star).map (fun _ => w_rem)).sum ≤
              ((Ks_drop.erase K_star).map (fun K => K.card / 2)).sum :=
            List.sum_le_sum (fun K hK => hall_ge K (List.mem_of_mem_erase hK))
          simp only [List.map_const', List.sum_replicate, smul_eq_mul, hlen_er] at h1; exact h1
        have hpmul : (p - 2) * w_rem + w_rem = (p - 1) * w_rem := by
          have : (p - 2) + 1 = p - 1 := by omega
          calc (p - 2) * w_rem + w_rem = ((p - 2) + 1) * w_rem := by ring
            _ = (p - 1) * w_rem := by rw [this]
        linarith only [hsplit, hrest, hpmul]
    set F_sub := shiftFam n m (d + Δ_sub) (finsetAdd S (achievableSet Ks_sub X)) 0
    set L_low := (Finset.Icc 1 D).filter (fun h => layerW F h ≤ Δ_sub + w_rem)
    have hhi_drop : ∀ h ∈ (Finset.Icc 1 D) \ L_low, layerW F h ≤ Δ_sub + layerW F_sub h := by
      intro h hh
      rcases Finset.mem_sdiff.mp hh with ⟨hI, hnotL⟩
      have hgt : Δ_sub + w_rem < layerW F h := by
        by_contra hle; push Not at hle; exact hnotL (Finset.mem_filter.mpr ⟨hI, hle⟩)
      exact max_gap_layerW_drop_noChit hD hn hm hS hmem haD hb2 hno_Chit hnd_s
        (fun K hK => hcomp K (hsub_m K hK)) hKrem_max hI hgt
    by_cases hIH_ok : (∑ h ∈ L_low, (layerW F h - Δ_sub)) + W ≤ ec_sub
    · have hsum_Fsub_le : ∑ h ∈ Finset.Icc 1 D, layerW F_sub h ≤ targetLFam F_sub :=
        sum_layerW_Icc_le_targetLFam_l3 (isValidFam_shiftFam hn hm (d + Δ_sub) (finsetAdd S (achievableSet Ks_sub X)) 0) D
      have hcardD : (Finset.Icc 1 D).card = D := by rw [Nat.card_Icc]; omega
      have hL_sub : L_low ⊆ Finset.Icc 1 D := Finset.filter_subset ..
      have hsplitF := Finset.sum_sdiff (f := fun h => layerW F h) hL_sub
      have hsplitR := Finset.sum_sdiff (f := fun h => Δ_sub + layerW F_sub h) hL_sub
      have hR_tot : ∑ h ∈ Finset.Icc 1 D, (Δ_sub + layerW F_sub h) = D * Δ_sub + ∑ h ∈ Finset.Icc 1 D, layerW F_sub h := by
        rw [Finset.sum_add_distrib, Finset.sum_const, hcardD, smul_eq_mul]
      have hhi_sum := Finset.sum_le_sum hhi_drop
      have hlo_sum : ∑ h ∈ L_low, layerW F h ≤ (∑ h ∈ L_low, Δ_sub) + ∑ h ∈ L_low, (layerW F h - Δ_sub) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum (fun _ _ => by omega)
      have hlo_R : ∑ h ∈ L_low, Δ_sub ≤ ∑ h ∈ L_low, (Δ_sub + layerW F_sub h) :=
        Finset.sum_le_sum (fun _ _ => Nat.le_add_right ..)
      have hΔsub_pos : 1 ≤ w_sub + X.card := by
        have hge3 := (hcomp K_rem (hsub_m K_rem hKrem_mem)).hge
        have hle : (K_rem.card - 1) / 2 ≤ w_sub :=
          List.le_sum_of_mem (xs := Ks_sub.map (fun K => (K.card - 1) / 2))
            (List.mem_map.mpr ⟨K_rem, hKrem_mem, rfl⟩)
        omega
      refine multi_K_sum_drop_IH_close (by omega) hn hm hS hG hell hIH hnd_s hdisj_s hsub_m hcomp he_X
        hΔsub_pos ?_
      change targetLFam F ≤ D * Δ_sub + ec_sub + targetLFam F_sub
      linarith only [hLF_sum, hsplitF, hsplitR, hR_tot, hhi_sum, hlo_sum, hlo_R, hIH_ok, hsum_Fsub_le]
    · push Not at hIH_ok
      set k_low := L_low.card
      have hL_sub3 : L_low ⊆ Finset.Icc 3 D := by
        intro h hh
        have hI := (Finset.mem_filter.mp hh).1
        have hle := (Finset.mem_filter.mp hh).2
        have hhI := Finset.mem_Icc.mp hI
        have hΔsub_le : Δ_sub + w_rem ≤ Δ := by
          rw [hΔ_eq_sum]; exact Nat.add_le_add_left (le_trans (Nat.le_add_left w_rem _) hw_drop_lb) Δ_sub
        have hW2_le_W1 : layerW F 2 ≤ layerW F 1 := by
          rw [hW2_val, hW1_eq]
          exact Nat.sub_le_sub_right (Nat.add_le_add_left hcb2_le_t s) 1
        have h1ne : h ≠ 1 := by intro h1; subst h1; linarith only [hle, hΔsub_le, hW2_le_W1, h2_trap]
        have h2ne : h ≠ 2 := by intro h2; subst h2; linarith only [hle, hΔsub_le, h2_trap]
        exact Finset.mem_Icc.mpr ⟨by omega, hhI.2⟩
      have hk_le : k_low ≤ D - 2 := by
        have := Finset.card_le_card hL_sub3; rw [Nat.card_Icc] at this; omega
      have hlo_wrem : ∑ h ∈ L_low, (layerW F h - Δ_sub) ≤ k_low * w_rem := by
        calc ∑ h ∈ L_low, (layerW F h - Δ_sub)
            ≤ ∑ _h ∈ L_low, w_rem := Finset.sum_le_sum (fun h hh => by have := (Finset.mem_filter.mp hh).2; omega)
          _ = k_low * w_rem := by rw [Finset.sum_const, smul_eq_mul]
      have hk_wrem : ec_sub - W + 1 ≤ k_low * w_rem := by omega
      have hk1 : 1 ≤ k_low := by
        by_contra h0; push Not at h0; have : k_low = 0 := by omega
        rw [this, zero_mul] at hk_wrem; omega
      set M_mid := (Finset.Icc 3 D) \ L_low
      have hM_card : M_mid.card = D - 2 - k_low := by
        have h1 := Finset.card_sdiff_add_card_eq_card hL_sub3
        rw [Nat.card_Icc] at h1
        change M_mid.card + k_low = D + 1 - 3 at h1
        have hD2 : D + 1 - 3 = D - 2 := by
          have := Nat.sub_add_cancel (le_trans (by decide : 2 ≤ 4) hD)
          exact Nat.sub_eq_of_eq_add (by linarith only [this])
        exact Nat.eq_sub_of_add_eq (by linarith only [h1, hD2])
      have hsum_lo : (∑ h ∈ L_low, layerW F h) + k_low * (w_drop - w_rem) ≤ k_low * Δ := by
        have hwr_le : w_rem ≤ w_drop := le_trans (Nat.le_add_left w_rem _) hw_drop_lb
        have hsub_eq : w_rem + (w_drop - w_rem) = w_drop := Nat.add_sub_of_le hwr_le
        have h1 : ∑ h ∈ L_low, (layerW F h + (w_drop - w_rem)) ≤ ∑ _h ∈ L_low, Δ :=
          Finset.sum_le_sum (fun h hh => by
            have hle := (Finset.mem_filter.mp hh).2
            calc layerW F h + (w_drop - w_rem)
                ≤ (Δ_sub + w_rem) + (w_drop - w_rem) := Nat.add_le_add_right hle _
              _ = Δ_sub + (w_rem + (w_drop - w_rem)) := Nat.add_assoc ..
              _ = Δ := by rw [hsub_eq, ← hΔ_eq_sum])
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul] at h1
        exact h1
      have hsum_mid : (∑ h ∈ M_mid, layerW F h) + (D - 2 - k_low) * (w_star - sp) ≤
          (D - 2 - k_low) * Δ + (D - 2 - k_low) * (cb2p - 2) := by
        have h1 : ∑ h ∈ M_mid, (layerW F h + (w_star - sp)) ≤ ∑ _h ∈ M_mid, (Δ + (cb2p - 2)) :=
          Finset.sum_le_sum (fun h hh => hmid_ub h (Finset.sdiff_subset hh))
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, hM_card, smul_eq_mul, smul_eq_mul, Nat.mul_add] at h1
        exact h1
      have hsum_1D : ∑ h ∈ Finset.Icc 1 D, layerW F h =
          layerW F 1 + layerW F 2 + (∑ h ∈ M_mid, layerW F h) + (∑ h ∈ L_low, layerW F h) := by
        have h1 : ∑ h ∈ Finset.Icc 1 D, layerW F h = layerW F 1 + layerW F 2 + ∑ h ∈ Finset.Icc 3 D, layerW F h := by
          have hIcc : Finset.Icc 1 D = insert 1 (insert 2 (Finset.Icc 3 D)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]; ring
        have h2 := Finset.sum_sdiff (f := fun h => layerW F h) hL_sub3
        change (∑ h ∈ M_mid, layerW F h) + ∑ h ∈ L_low, layerW F h = ∑ h ∈ Finset.Icc 3 D, layerW F h at h2
        linarith only [h1, h2]
      have hcb2p_le_ws : cb2p ≤ w_star := Nat.sub_le_of_le_add (by linarith only [hcb2_le'])
      have hcb2p_ge1 : 1 ≤ cb2p := Nat.le_sub_of_add_le' (by linarith only [hW2r_lt'])
      have hcb2_le_W : countGe b_top 2 ≤ W :=
        le_trans (Nat.le_sub_of_add_le (by linarith only [hcaD_pos])) hWtop_ge
      have hcb2p_le_W : cb2p ≤ W := le_trans (Nat.sub_le _ _) hcb2_le_W
      have hsp_ge1 : 1 ≤ sp := Nat.le_sub_of_add_le' (by linarith only [hW1r_lt'])
      have hsp_le_ws : sp ≤ w_star := Nat.sub_le_of_le_add (by linarith only [hs_le'])
      have hsave_lb : w_star + (k_low - 1) * cb2p + (p - 2) * (ec_sub - W + 1) ≤ k_low * (w_drop - w_rem) := by
        have h1 : k_low * (w_star + (p - 2) * w_rem) ≤ k_low * (w_drop - w_rem) :=
          Nat.mul_le_mul_left k_low (Nat.le_sub_of_add_le hw_drop_lb)
        have h2 : k_low * (w_star + (p - 2) * w_rem) = w_star + (k_low - 1) * w_star + (p - 2) * (k_low * w_rem) := by
          have hk_eq : k_low = 1 + (k_low - 1) := (Nat.add_sub_of_le hk1).symm
          calc k_low * (w_star + (p - 2) * w_rem)
              = k_low * w_star + (p - 2) * (k_low * w_rem) := by ring
            _ = (1 + (k_low - 1)) * w_star + (p - 2) * (k_low * w_rem) := by rw [← hk_eq]
            _ = w_star + (k_low - 1) * w_star + (p - 2) * (k_low * w_rem) := by ring
        have h3 : (k_low - 1) * cb2p ≤ (k_low - 1) * w_star := Nat.mul_le_mul_left _ hcb2p_le_ws
        have h4 : (p - 2) * (ec_sub - W + 1) ≤ (p - 2) * (k_low * w_rem) := Nat.mul_le_mul_left _ hk_wrem
        calc w_star + (k_low - 1) * cb2p + (p - 2) * (ec_sub - W + 1)
            ≤ w_star + (k_low - 1) * w_star + (p - 2) * (k_low * w_rem) :=
              Nat.add_le_add (Nat.add_le_add_left h3 w_star) h4
          _ = k_low * (w_star + (p - 2) * w_rem) := h2.symm
          _ ≤ k_low * (w_drop - w_rem) := h1
      have harith := brB_large_WD1_arith (extra := extra) hD hW4 hcb2p_ge1 hcb2p_le_W hsp_ge1 hsp_le_ws hcb2p_le_ws
        rfl hWtop_2e rfl hec_sub_lb hk1 hk_le
      exact brB_large_WD1_combine hLF_sum hsum_1D hW1_bd hW2_bd hsum_mid hsum_lo
        hsave_lb hpeel harith (nat_mul_split_D hD hk_le) (nat_mul_split_D1 hD hk_le) hG_lb

end Erdos561
