module

public import Erdos561.Gap3.Core.Gap3CaseIISub12
public import Erdos561.Gap3.Leaf3.Gap3Leaf3No2TBrB
public import Erdos561.Gap3.Arith.Gap3Leaf3No2TBrAArith
public import Erdos561.Gap3.Leaf3.Gap3Leaf3No2TBrAGraph
public import Erdos561.Gap3.Leaf3.Gap3Leaf3No2TBrASteps

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-- Pure `ℕ` combiner closing Step 3 when `A_pos + W_D + W ≤ Δ + e_const + S`. -/
private lemma br2A_step3_close_nat {LF Slo Smid WD W Δ e_const S H_e G_e h_min D A_pos : ℕ}
    (hmin3 : 3 ≤ h_min) (hmin_le : h_min ≤ D - 1)
    (hLF : LF = Slo + Smid + WD + W)
    (hlo : Slo + S ≤ (h_min - 1) * Δ + H_e)
    (hmid : Smid ≤ (D - h_min) * Δ + A_pos)
    (hclose : A_pos + WD + W ≤ Δ + e_const + S)
    (hGe : D * Δ + e_const + H_e ≤ G_e) :
    LF ≤ G_e := by
  have hDsplit : (h_min - 1) * Δ + (D - h_min) * Δ + Δ = D * Δ := by
    rw [← Nat.add_mul, ← Nat.add_one_mul, show h_min - 1 + (D - h_min) + 1 = D by omega]
  linarith only [hLF, hlo, hmid, hclose, hGe, hDsplit]

/-- Pure `ℕ` combiner for `hKr_lb_b1` (avoids `whnf` on `set` terms). -/
private lemma br2A_kr_b1_combine {A_P A_B Kr_P Kr_B S_P S_B j_P b W1 W2 w_star δ r W : ℕ}
    (hb1 : 1 ≤ b) (hr_le : r ≤ W1 + w_star)
    (hP : A_P + j_P * (W1 + δ + 1) ≤ Kr_P + S_P)
    (hB : A_B + b * (W1 + W2 + w_star + 1) ≤ Kr_B + S_B + (W1 + w_star - r) + b * W) :
    (A_P + A_B) + j_P * (W1 + δ + 1) + (b - 1) * (W1 + w_star + W2 + 1) + (W2 + r + 1) ≤
      (Kr_P + Kr_B) + (S_P + S_B) + b * W := by
  have h1 : (b - 1) * (W1 + w_star + W2 + 1) + (W2 + r + 1) + (W1 + w_star - r) =
      b * (W1 + W2 + w_star + 1) := by
    have hsplit : b * (W1 + W2 + w_star + 1) =
        (b - 1) * (W1 + W2 + w_star + 1) + (W1 + W2 + w_star + 1) := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel hb1]
    have hcomm : W1 + w_star + W2 + 1 = W1 + W2 + w_star + 1 := by omega
    rw [hsplit, hcomm]; omega
  linarith only [hP, hB, h1]

/-- **Complete Unconditional Closure of Gap 3 Leaf 3 Branch 2A**:
`D ≥ 4`, `|Ks| ≥ 2`, `k = 0`, `1 ∉ T(Ks)`, `2 ∉ T(Ks)`, `C_hit = ∅`,
`h_min = min T(Ks) ∈ [3, D - 1]`, and `c_a(h_min - 1) + c_b(2) - 1 ≤ c_a(h_min) + t - 1`! -/
theorem gap3_leaf3_d4_multi_K_no2T_noChit_br2A {N D : ℕ} (hD : 4 ≤ D)
    {G : SimpleGraph (Fin N)} (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S_set : Finset ℕ}
    (hS : ∀ x ∈ S_set, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S_set 0))
    (hell : ellFam (shiftFam n m d S_set 0) 2 = D + 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S_set 0)))
    {a_top b_top : List ℕ} (hmem : (a_top, b_top) ∈ shiftFam n m d S_set 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S_set 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S_set 0 _ hmem).2) = 2)
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hK2 : 2 ≤ Ks.length) (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (he_del : G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard)
    (hWtop_2e : D * layerW (shiftFam n m d S_set 0) (D + 1) ≤
      2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    {X : Finset (Fin N)}
    (hHdeg : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks) X).degree v ≤ D - 1)
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (h1_hit : ∃ y ∈ achievableSet Ks X, y < a_top.length ∧
      ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) - y < b_top.length)
    (hWD_bd : layerW (shiftFam n m d S_set 0) D + X.card + 1 ≤
      (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card)
    (hEr : ∀ K ∈ Ks, layerW (shiftFam n m d S_set 0) (D + 1) ≤
        ((Ks.erase K).map (fun K' => (D - bdryDef G D K') / 2)).sum →
      ∃ h' ∈ Finset.Icc 1 D,
        (((Ks.erase K).map (fun K' => (K'.card - 1) / 2)).sum + X.card) +
          layerW (shiftFam n m (d + (((Ks.erase K).map (fun K' => (K'.card - 1) / 2)).sum + X.card))
            (finsetAdd S_set (achievableSet (Ks.erase K) X)) 0) h' <
          layerW (shiftFam n m d S_set 0) h')
    (hno_Chit : ∀ h ∈ Finset.Icc 3 D,
      layerW (shiftFam n m d S_set 0) h ≤
        max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1) + countGe b_top 2 - 1))
    {h_min : ℕ} (hmin_ge3 : 3 ≤ h_min) (hmin_le : h_min ≤ D - 1)
    (hmin_lt : ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
        layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
          (finsetAdd S_set (achievableSet Ks X)) 0) h_min <
        layerW (shiftFam n m d S_set 0) h_min)
    (hlo_drop : ∀ h ∈ Finset.Icc 1 (h_min - 1),
      layerW (shiftFam n m d S_set 0) h ≤
        ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
        layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
          (finsetAdd S_set (achievableSet Ks X)) 0) h)
    (hbr2A : countGe a_top (h_min - 1) + countGe b_top 2 - 1 ≤
      countGe a_top h_min + b_top.length - 1) :
    targetLFam (shiftFam n m d S_set 0) ≤ G.edgeSet.ncard := by
  set F := shiftFam n m d S_set 0
  set w_tot := (Ks.map (fun K => (K.card - 1) / 2)).sum
  set e_const := (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum
  set Δ := w_tot + X.card
  set F' := shiftFam n m (d + Δ) (finsetAdd S_set (achievableSet Ks X)) 0
  set W := layerW F (D + 1)
  have hF_val := isValidFam_shiftFam hn hm d S_set 0
  have ha_v : IsValidSeq a_top := (hF_val _ hmem).1
  have hb_v : IsValidSeq b_top := (hF_val _ hmem).2
  have hw_eq : (Ks.map (fun K => K.card / 2)).sum = w_tot := by
    congr 1; refine List.map_congr_left (fun K hK => by have := oddDegDComp_card_eq (hcomp K hK); omega)
  have hcg_anti : ∀ {l : List ℕ} {x y : ℕ}, x ≤ y → countGe l y ≤ countGe l x := fun hle => by
    rw [countGe_eq_card_fin, countGe_eq_card_fin]
    exact Finset.card_le_card (fun i hi => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, le_trans hle (Finset.mem_filter.mp hi).2⟩)
  have hcaD_pos : 1 ≤ countGe a_top D :=
    Nat.succ_le_of_lt ((getElem_ge_iff_lt_countGe ha_v.2.2 (isValidSeq_length_pos ha_v) D).mp (by omega))
  have hcb2_pos : 1 ≤ countGe b_top 2 :=
    Nat.succ_le_of_lt ((getElem_ge_iff_lt_countGe hb_v.2.2 (isValidSeq_length_pos hb_v) 2).mp (by omega))
  have hWtop_ge : countGe a_top D + countGe b_top 2 - 1 ≤ W :=
    (shiftFam_layerW_upper_k0 (by omega) hn hm hS hmem haD hb2).2.2.2
  have hcb2_le_W : countGe b_top 2 ≤ W := le_trans (Nat.le_sub_of_add_le (by linarith only [hcaD_pos])) hWtop_ge
  have hW_pos : 1 ≤ W := le_trans hcb2_pos hcb2_le_W
  have hWhmin_ub : layerW F h_min ≤ countGe a_top h_min + b_top.length - 1 := by
    have h1 := hno_Chit h_min (Finset.mem_Icc.mpr ⟨hmin_ge3, by omega⟩)
    rwa [max_eq_left hbr2A] at h1
  -- Step 1: Tight gap partition at `h_min`, and reduce to `Δ + (W - 1) < layerW F h_min`
  have hcb1 : countGe b_top 1 = b_top.length := by
    rw [countGe_eq_card_fin]
    have hEq : (Finset.univ : Finset (Fin b_top.length)).filter (fun i => 1 ≤ b_top[i]) = Finset.univ :=
      Finset.filter_true_of_mem (fun i _ => isValidSeq_pos hb_v i)
    rw [hEq, Finset.card_univ, Fintype.card_fin]
  have htrap_hmin : ∀ y ∈ achievableSet Ks X, y < countGe a_top h_min →
      ((Ks.map (fun K => K.card / 2)).sum + X.card) - y < b_top.length → False := by
    intro y hyA hya hyb
    have h1 := layerW_drop_of_achievable_k0 hn hm hS hmem hnd (fun K hK => (hcomp K hK).hodd)
      hyA (h := h_min) (u := h_min) (v := 1) (by omega) (by omega) hya (by rw [hcb1]; omega)
    rw [hcb1] at h1
    change countGe a_top h_min + b_top.length - 1 ≤ Δ + layerW F' h_min at h1; omega
  obtain ⟨K_star, hK_mem, Ks₁, hKs₁_sub, hw_r2, hW1_lt, hca_le, _, hW2_lt, hb_le⟩ :=
    exists_gap_partition_tight_upper hnd (le_trans hcaD_pos (hcg_anti (by omega)))
      (isValidSeq_length_pos hb_v) (by rw [hw_eq]; omega) htrap_hmin
      (by rcases h1_hit with ⟨y, hy, h1, h2⟩; exact ⟨y, hy, h1, by rw [hw_eq]; exact h2⟩)
  by_cases hsmall : layerW F h_min ≤ Δ + (W - 1)
  · exact gap3_leaf3_d4_multi_K_no2T_noChit_small_whmin hD hn hm hS hG hell hIH hmem haD hb2
      hnd hdisj hK2 hcomp hWtop_2e he_X hWD_bd hno_Chit hmin_ge3 hmin_le hmin_lt hlo_drop hsmall
  push Not at hsmall
  set Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
  set w_star := K_star.card / 2
  set W₁ := ∑ K ∈ Ks₁, K.card / 2
  set W₂ := ∑ K ∈ Ks₂, K.card / 2
  have hwtot_eq : W₁ + W₂ + w_star = w_tot := by
    have h1 : W₂ + W₁ = ∑ K ∈ Ks.toFinset.erase K_star, K.card / 2 := Finset.sum_sdiff hKs₁_sub
    have h2 : w_star + ∑ K ∈ Ks.toFinset.erase K_star, K.card / 2 = ∑ K ∈ Ks.toFinset, K.card / 2 :=
      Finset.add_sum_erase Ks.toFinset (fun K => K.card / 2) (List.mem_toFinset.mpr hK_mem)
    rw [List.sum_toFinset _ hnd, hw_eq] at h2; omega
  have hw_er_eq : ((Ks.erase K_star).map (fun K' => (K'.card - 1) / 2)).sum = W₁ + W₂ := by
    have hperm : Ks.Perm (K_star :: Ks.erase K_star) := List.perm_cons_erase hK_mem
    have hsum := (hperm.map (fun K => (K.card - 1) / 2)).sum_eq
    rw [List.map_cons, List.sum_cons] at hsum
    have hodd := oddDegDComp_card_eq (hcomp K_star hK_mem)
    change w_tot = (K_star.card - 1) / 2 + _ at hsum; omega
  -- Step 2: `hEr K_star` gives `b_top.length ≤ Δ' + W - 1` and `W_D ≤ Δ' + W - 1`!
  obtain ⟨hb_ub, hWD_ub⟩ := hEr_Kstar_bounds hD hmin_ge3 hmin_le hn hm hS hmem haD hb2
    hnd hK2 hcomp hWtop_2e hno_Chit hbr2A hsmall hEr hK_mem hKs₁_sub hW1_lt hW2_lt
  rw [hw_er_eq] at hb_ub hWD_ub
  change b_top.length ≤ W₁ + W₂ + X.card + W - 1 at hb_ub
  change layerW F D ≤ W₁ + W₂ + X.card + W - 1 at hWD_ub
  have hΔ_eq : Δ = W₁ + W₂ + w_star + X.card := by dsimp only [Δ]; omega
  have hw_lb : W + X.card + 1 ≤ w_star := by omega
  have hLF_sum : targetLFam F = (∑ h ∈ Finset.Icc 1 D, layerW F h) + W := by
    have h1 := targetLFam_eq_sum_layerW (isValidFam_shiftFam hn hm d S_set 0)
    rw [hell, Finset.sum_Icc_succ_top (by omega)] at h1; exact h1
  have hΔ_pos : 1 ≤ w_tot + X.card := by omega
  -- Step 2b: Close `h_min = D - 1` (covers ALL `D = 4`!) directly via `Ks`-self IH!
  by_cases hM1 : h_min = D - 1
  · refine multi_K_sum_drop_IH_close (by omega) hn hm hS hG hell hIH hnd hdisj
      (fun _ h => h) hcomp he_X hΔ_pos ?_
    change targetLFam F ≤ D * Δ + e_const + targetLFam F'
    have hsplit1D : Finset.Icc 1 D = Finset.Icc 1 (h_min - 1) ∪ {h_min, D} := by
      ext h; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; omega
    have hdisj1 : Disjoint (Finset.Icc 1 (h_min - 1)) {h_min, D} := Finset.disjoint_left.mpr (fun h h1 h2 => by
      have := (Finset.mem_Icc.mp h1).2; simp only [Finset.mem_insert, Finset.mem_singleton] at h2; omega)
    have hsum_F := Finset.sum_union hdisj1 (f := fun h => layerW F h)
    rw [← hsplit1D, Finset.sum_pair (by omega : h_min ≠ D)] at hsum_F
    have hlo_s : ∑ h ∈ Finset.Icc 1 (h_min - 1), layerW F h ≤
        (h_min - 1) * Δ + ∑ h ∈ Finset.Icc 1 (h_min - 1), layerW F' h := by
      have h1 : ∑ h ∈ Finset.Icc 1 (h_min - 1), layerW F h ≤
          ∑ h ∈ Finset.Icc 1 (h_min - 1), (Δ + layerW F' h) := Finset.sum_le_sum hlo_drop
      rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
          show h_min - 1 + 1 - 1 = h_min - 1 by omega, smul_eq_mul] at h1; exact h1
    have hF'_le : ∑ h ∈ Finset.Icc 1 (h_min - 1), layerW F' h ≤ targetLFam F' :=
      le_trans (Finset.sum_le_sum_of_subset (fun h hh =>
        Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; omega⟩))
        (sum_layerW_Icc_le_targetLFam_l3 (isValidFam_shiftFam hn hm (d + Δ) _ 0) D)
    have hM1_cl := br2A_M1_close hD hWtop_2e (Δ := Δ) (w_star := w_star) (r := X.card)
      (Whmin := layerW F h_min) (WD := layerW F D) (by omega) (by omega)
    have hDmul : (h_min - 1) * Δ + 2 * Δ = D * Δ := by
      rw [← Nat.add_mul, show h_min - 1 + 2 = D by omega]
    linarith only [hLF_sum, hsum_F, hlo_s, hF'_le, hM1_cl, hDmul]
  -- Now `5 ≤ D` and `h_min + 2 ≤ D`!
  have hD5 : 5 ≤ D := by omega
  have hmin_le2 : h_min + 2 ≤ D := by omega
  -- Step 3: Greedy downward peeling of `H` + `F_low_all` IH
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  obtain ⟨Us, _, _, _, hUdeg, hUe⟩ := greedy_peel_downwards H (h_min := h_min) (d_hi := D - 1)
    (by omega) (by omega) hHdeg
  have hUdegD : ∀ h ∈ Finset.Icc h_min D, ∀ v : Fin N, (deleteVertsEdges H (Us h)).degree v ≤ h - 1 := by
    intro h hh; exact hUdeg h (by have := Finset.mem_Icc.mp hh; exact Finset.mem_Icc.mpr ⟨this.1, by omega⟩)
  have hlo_peel := peel_low_layers_bound hD hmin_ge3 hmin_le hn hm hS hG hell hIH hnd hdisj hcomp
    hΔ_pos hlo_drop hUe
  set S_peel := ∑ h ∈ Finset.Icc h_min (D - 1), (Us h).card
  set I_pos := (Finset.Icc h_min (D - 1)).filter (fun h => Δ < layerW F h)
  set A_pos := ∑ h ∈ I_pos, (layerW F h - Δ)
  have hsplit_1D : ∑ h ∈ Finset.Icc 1 D, layerW F h =
      (∑ h ∈ Finset.Icc 1 (h_min - 1), layerW F h) + (∑ h ∈ Finset.Icc h_min (D - 1), layerW F h) + layerW F D := by
    have hU : Finset.Icc 1 (D - 1) = Finset.Icc 1 (h_min - 1) ∪ Finset.Icc h_min (D - 1) := by
      ext h; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hd : Disjoint (Finset.Icc 1 (h_min - 1)) (Finset.Icc h_min (D - 1)) :=
      Finset.disjoint_left.mpr (fun h h1 h2 => by
        have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega)
    have h1 : ∑ h ∈ Finset.Icc 1 (D - 1), layerW F h =
        (∑ h ∈ Finset.Icc 1 (h_min - 1), layerW F h) + ∑ h ∈ Finset.Icc h_min (D - 1), layerW F h := by
      rw [hU, Finset.sum_union hd]
    have h2 : Finset.Icc 1 D = insert D (Finset.Icc 1 (D - 1)) := by
      ext h; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h2, Finset.sum_insert (by simp; omega), h1]; ring
  have hmid_ub : ∑ h ∈ Finset.Icc h_min (D - 1), layerW F h ≤ (D - h_min) * Δ + A_pos := by
    have h1 : ∑ h ∈ Finset.Icc h_min (D - 1), layerW F h ≤
        ∑ h ∈ Finset.Icc h_min (D - 1), (Δ + (layerW F h - Δ)) :=
      Finset.sum_le_sum (fun _ _ => by omega)
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
        show D - 1 + 1 - h_min = D - h_min by omega, smul_eq_mul] at h1
    have h2 : ∑ h ∈ Finset.Icc h_min (D - 1), (layerW F h - Δ) = A_pos := by
      dsimp only [A_pos, I_pos]
      rw [Finset.sum_subset (Finset.filter_subset ..)]
      intro h hh hnot
      have : layerW F h ≤ Δ := by by_contra hgt; push Not at hgt; exact hnot (Finset.mem_filter.mpr ⟨hh, hgt⟩)
      omega
    rwa [h2] at h1
  have hGe_lb : D * Δ + e_const + H.edgeSet.ncard ≤ G.edgeSet.ncard := by
    have hDmul : D * Δ = D * w_tot + D * X.card := Nat.mul_add ..
    linarith only [he_del, he_X, hDmul]
  by_cases hclose3 : A_pos + layerW F D + W ≤ Δ + e_const + S_peel
  · exact br2A_step3_close_nat hmin_ge3 hmin_le (by linarith only [hLF_sum, hsplit_1D])
      hlo_peel hmid_ub hclose3 hGe_lb
  push Not at hclose3
  -- Step 4: Extract `c : (starForestL a_top).Copy (delIntEdgesList G Ks₂_list)` and close via `br2A_step4_contra`!
  exfalso
  have hA_lb : w_star + e_const + S_peel + 2 ≤ A_pos + 2 * W := by omega
  set Ks₂_list := Ks.filter (fun K => decide (K ∈ Ks₂))
  have hnd2 : Ks₂_list.Nodup := hnd.filter _
  have hdisj2 : Ks₂_list.Pairwise Disjoint := hdisj.filter _
  have hKs2_toF : Ks₂_list.toFinset = Ks₂ := by
    ext K; simp only [Ks₂_list, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.mp (Finset.erase_subset K_star Ks.toFinset (Finset.sdiff_subset h)), h⟩⟩
  have hW2_list : (Ks₂_list.map (fun K => K.card / 2)).sum = W₂ := by
    rw [← List.sum_toFinset _ hnd2, hKs2_toF]
  obtain ⟨c⟩ := exists_copy_a_in_del_Ks2 hb_v (hG _ hmem) hnd2 hdisj2 (by omega)
  have ha_leD : ∀ i : Fin a_top.length, a_top[i] ≤ D := fun i => by
    by_cases hi0 : i.val = 0
    · have : i = ⟨0, isValidSeq_length_pos ha_v⟩ := Fin.ext hi0
      rw [this]; exact le_of_eq haD
    · have hpw := (List.pairwise_iff_getElem.mp ha_v.2.2) 0 i.val (isValidSeq_length_pos ha_v) i.isLt (by omega)
      exact le_trans hpw (le_of_eq haD)
  have hdisj_all : ∀ K1 ∈ Ks.toFinset, ∀ K2 ∈ Ks.toFinset, K1 ≠ K2 → Disjoint K1 K2 := by
    have hL : ∀ K1 ∈ Ks, ∀ K2 ∈ Ks, K1 ≠ K2 → Disjoint K1 K2 := by
      clear * - hdisj
      induction hdisj with
      | nil => simp
      | cons h _ ih =>
        intro K1 h1 K2 h2 hne; simp only [List.mem_cons] at h1 h2
        rcases h1 with rfl | h1 <;> rcases h2 with rfl | h2
        · exact absurd rfl hne
        · exact h K2 h2
        · exact (h K1 h1).symm
        · exact ih K1 h1 K2 h2 hne
    exact fun K1 h1 K2 h2 hne => hL K1 (List.mem_toFinset.mp h1) K2 (List.mem_toFinset.mp h2) hne
  have hR_cov_s : ∀ x y, (delIntEdgesList G Ks₂_list).Adj x y →
      (∃ K ∈ ({K_star} : Finset (Finset (Fin N))), x ∈ K ∧ y ∈ K) ∨
      (∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K) ∨ x ∈ X ∨ y ∈ X ∨ H.Adj x y := by
    intro x y hadj
    rw [delIntEdgesList_adj_iff_l3] at hadj
    by_cases hx : x ∈ X
    · exact Or.inr (Or.inr (Or.inl hx))
    · by_cases hy : y ∈ X
      · exact Or.inr (Or.inr (Or.inr (Or.inl hy)))
      · by_cases hK : ∃ K ∈ Ks, x ∈ K ∧ y ∈ K
        · rcases hK with ⟨K, hKmem, hxK, hyK⟩
          by_cases hEq : K = K_star
          · exact Or.inl ⟨K_star, Finset.mem_singleton_self _, hEq ▸ hxK, hEq ▸ hyK⟩
          · by_cases h1 : K ∈ Ks₁
            · exact Or.inr (Or.inl ⟨K, h1, hxK, hyK⟩)
            · exfalso
              have h2 : K ∈ Ks₂ := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hEq, List.mem_toFinset.mpr hKmem⟩, h1⟩
              exact hadj.2 K (List.mem_toFinset.mp (hKs2_toF ▸ h2)) ⟨hxK, hyK⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inr
            ⟨(delIntEdgesList_adj_iff_l3 G Ks x y).mpr ⟨hadj.1, fun K hK' hxy => hK ⟨K, hK', hxy⟩⟩, hx, hy⟩)))
  have hR_cov_r : ∀ x y, (delIntEdgesList G Ks₂_list).Adj x y →
      (∃ K ∈ insert K_star Ks₁, x ∈ K ∧ y ∈ K) ∨
      (∃ K ∈ (∅ : Finset (Finset (Fin N))), x ∈ K ∧ y ∈ K) ∨ x ∈ X ∨ y ∈ X ∨ H.Adj x y := fun x y hadj => by
    rcases hR_cov_s x y hadj with ⟨K, hK, h1, h2⟩ | ⟨K, hK, h1, h2⟩ | hx | hy | hH
    · exact Or.inl ⟨K, by rw [Finset.mem_singleton.mp hK]; exact Finset.mem_insert_self .., h1, h2⟩
    · exact Or.inl ⟨K, Finset.mem_insert_of_mem hK, h1, h2⟩
    · exact Or.inr (Or.inr (Or.inl hx))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hy)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr hH)))
  have hKs1_in : ∀ K ∈ Ks₁, K ∈ Ks.toFinset := fun K hK => Finset.erase_subset K_star Ks.toFinset (hKs₁_sub hK)
  have hKstar_not1 : K_star ∉ Ks₁ := fun h => (Finset.mem_erase.mp (hKs₁_sub h)).1 rfl
  obtain ⟨k_s, hks_bud, hks_lb⟩ := multi_K_forced_absorb_bound hD hmin_ge3 hmin_le (delIntEdgesList_le G Ks₂_list)
    hdeg (K_in := {K_star}) (K_out := Ks₁)
    (fun K1 h1 K2 h2 hne => absurd (by rw [Finset.mem_singleton.mp h1, Finset.mem_singleton.mp h2]) hne)
    (fun K1 h1 K2 h2 hne => hdisj_all K1 (hKs1_in K1 h1) K2 (hKs1_in K2 h2) hne)
    hUdegD hR_cov_s ha_v ha_leD c
  obtain ⟨k_r, hkr_bud, hkr_lb⟩ := multi_K_forced_absorb_bound hD hmin_ge3 hmin_le (delIntEdgesList_le G Ks₂_list)
    hdeg (K_in := insert K_star Ks₁) (K_out := ∅)
    (fun K1 h1 K2 h2 hne => hdisj_all K1 (by rcases Finset.mem_insert.mp h1 with rfl | h1'; exact List.mem_toFinset.mpr hK_mem; exact hKs1_in K1 h1')
      K2 (by rcases Finset.mem_insert.mp h2 with rfl | h2'; exact List.mem_toFinset.mpr hK_mem; exact hKs1_in K2 h2') hne)
    (fun _ h => by simp at h)
    hUdegD hR_cov_r ha_v ha_leD c
  -- Partition `I_pos = P_pos ∪ B_pos`
  set B_pos := I_pos.filter (fun h => countGe a_top h + b_top.length - 1 < countGe a_top (h - 1) + countGe b_top 2 - 1)
  set P_pos := I_pos \ B_pos
  have hB_sub_I : B_pos ⊆ I_pos := Finset.filter_subset ..
  have hP_sub_I : P_pos ⊆ I_pos := Finset.sdiff_subset
  have hI_sub : I_pos ⊆ Finset.Icc h_min (D - 1) := Finset.filter_subset ..
  have hPB_disj : Disjoint P_pos B_pos := Finset.sdiff_disjoint
  have hPB_union : P_pos ∪ B_pos = I_pos := Finset.sdiff_union_of_subset hB_sub_I
  have hcard_PB : P_pos.card + B_pos.card = I_pos.card := by
    rw [← Finset.card_union_of_disjoint hPB_disj, hPB_union]
  have hhmin_P : h_min ∈ P_pos := Finset.mem_sdiff.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hmin_le⟩, by omega⟩,
      fun hB => by have := (Finset.mem_filter.mp hB).2; omega⟩
  have hj1 : 1 ≤ P_pos.card := Finset.card_pos.mpr ⟨h_min, hhmin_P⟩
  have hmp_le : I_pos.card + h_min ≤ D := by
    have h1 := Finset.card_le_card hI_sub; rw [Nat.card_Icc] at h1; omega
  set δ := W₂ + w_star - b_top.length
  have hδ_eq : b_top.length + δ = W₂ + w_star := Nat.add_sub_of_le hb_le
  have hA_split : A_pos = (∑ h ∈ P_pos, (layerW F h - Δ)) + ∑ h ∈ B_pos, (layerW F h - Δ) := by
    dsimp only [A_pos]; rw [← hPB_union, Finset.sum_union hPB_disj]
  have hP_pt : ∀ h ∈ P_pos, (layerW F h - Δ) + (X.card + δ + 1) ≤ w_star ∧
      (layerW F h - Δ) + (W₁ + X.card + δ + 1) ≤ countGe a_top h := fun h hh => by
    have hI := hP_sub_I hh
    have hIcc := Finset.mem_Icc.mp (hI_sub hI)
    have hgtΔ : Δ < layerW F h := (Finset.mem_filter.mp hI).2
    have hnotB : ¬ (countGe a_top h + b_top.length - 1 < countGe a_top (h - 1) + countGe b_top 2 - 1) :=
      fun hlt => (Finset.mem_sdiff.mp hh).2 (Finset.mem_filter.mpr ⟨hI, hlt⟩)
    have hup := hno_Chit h (Finset.mem_Icc.mpr ⟨le_trans hmin_ge3 hIcc.1, le_trans hIcc.2 (Nat.sub_le D 1)⟩)
    rw [max_eq_left (not_lt.mp hnotB)] at hup
    have hca_h : countGe a_top h ≤ countGe a_top h_min := hcg_anti hIcc.1
    have h1 : (layerW F h - Δ) + (W₁ + X.card + δ + 1) ≤ countGe a_top h := by
      have hsub : (layerW F h - Δ) + Δ = layerW F h := Nat.sub_add_cancel (le_of_lt hgtΔ)
      have hb1 : 1 ≤ countGe a_top h + b_top.length := by
        have := isValidSeq_length_pos hb_v; linarith only [this]
      have hsub2 : countGe a_top h + b_top.length - 1 + 1 = countGe a_top h + b_top.length :=
        Nat.sub_add_cancel hb1
      linarith only [hsub, hsub2, hup, hΔ_eq, hδ_eq]
    exact ⟨by linarith only [h1, hca_h, hca_le], h1⟩
  have hB_pt : ∀ h ∈ B_pos, h_min < h ∧ (layerW F h - Δ) + (W₂ + X.card + 1) ≤ W ∧
      (layerW F h - Δ) + (W₁ + W₂ + w_star + 1) ≤ (countGe a_top (h - 1) - X.card) + W := fun h hh => by
    have hI := hB_sub_I hh
    have hIcc := Finset.mem_Icc.mp (hI_sub hI)
    have hlt := (Finset.mem_filter.mp hh).2
    have hgtΔ : Δ < layerW F h := (Finset.mem_filter.mp hI).2
    have hne : h ≠ h_min := fun hEq => by subst hEq; exact not_lt.mpr hbr2A hlt
    have hgt_m : h_min < h := lt_of_le_of_ne hIcc.1 hne.symm
    have hup := hno_Chit h (Finset.mem_Icc.mpr ⟨le_trans hmin_ge3 hIcc.1, le_trans hIcc.2 (Nat.sub_le D 1)⟩)
    rw [max_eq_right (le_of_lt hlt)] at hup
    have hca_h1 : countGe a_top (h - 1) ≤ countGe a_top h_min := hcg_anti (Nat.le_sub_one_of_lt hgt_m)
    have hsub : (layerW F h - Δ) + Δ = layerW F h := Nat.sub_add_cancel (le_of_lt hgtΔ)
    have hsub2 : countGe a_top (h - 1) + countGe b_top 2 - 1 + 1 = countGe a_top (h - 1) + countGe b_top 2 :=
      Nat.sub_add_cancel (by linarith only [hcb2_pos])
    have hr_le_c : X.card ≤ countGe a_top (h - 1) := by
      linarith only [hgtΔ, hup, hsub2, hcb2_le_W, hΔ_eq, hw_lb]
    have hsub3 : (countGe a_top (h - 1) - X.card) + X.card = countGe a_top (h - 1) :=
      Nat.sub_add_cancel hr_le_c
    refine ⟨hgt_m,
      by linarith only [hsub, hsub2, hup, hcb2_le_W, hΔ_eq, hca_h1, hca_le],
      by linarith only [hsub, hsub2, hsub3, hup, hcb2_le_W, hΔ_eq]⟩
  have hb_W : 1 ≤ B_pos.card → W₂ + X.card + 2 ≤ W := fun hpos => by
    obtain ⟨h, hh⟩ := Finset.card_pos.mp hpos
    have hgtΔ : Δ < layerW F h := (Finset.mem_filter.mp (hB_sub_I hh)).2
    have hpt := (hB_pt h hh).2.1
    have h1 : 1 ≤ layerW F h - Δ := Nat.sub_pos_of_lt hgtΔ
    linarith only [hpt, h1]
  have hA_ub : A_pos + P_pos.card * (X.card + δ + 1) + B_pos.card * (W₂ + X.card + 1) ≤
      P_pos.card * w_star + B_pos.card * W := by
    have hPsum : (∑ h ∈ P_pos, (layerW F h - Δ)) + P_pos.card * (X.card + δ + 1) ≤ P_pos.card * w_star := by
      have h1 := Finset.sum_le_sum (fun h hh => (hP_pt h hh).1)
      rwa [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul] at h1
    have hBsum : (∑ h ∈ B_pos, (layerW F h - Δ)) + B_pos.card * (W₂ + X.card + 1) ≤ B_pos.card * W := by
      have h1 := Finset.sum_le_sum (fun h hh => (hB_pt h hh).2.1)
      rwa [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul] at h1
    linarith only [hA_split, hPsum, hBsum]
  have hS_sub : ∀ T ⊆ Finset.Icc h_min (D - 1), ∑ h ∈ T, (Us h).card ≤ S_peel := fun T hT =>
    Finset.sum_le_sum_of_subset hT
  have hKs_lb : A_pos + P_pos.card * (δ + 1) + B_pos.card * (W₂ + X.card + 1) ≤
      (∑ h ∈ P_pos, k_s h) + S_peel + B_pos.card * W := by
    have hPsum : (∑ h ∈ P_pos, (layerW F h - Δ)) + P_pos.card * (δ + 1) ≤
        (∑ h ∈ P_pos, k_s h) + ∑ h ∈ P_pos, (Us h).card := by
      have h1 : ∑ h ∈ P_pos, ((layerW F h - Δ) + (δ + 1)) ≤ ∑ h ∈ P_pos, (k_s h + (Us h).card) :=
        Finset.sum_le_sum (fun h hh => by
          have h2 := (hP_pt h hh).2
          have hIcc := Finset.mem_Icc.mp (hI_sub (hP_sub_I hh))
          have h3 := hks_lb h (Finset.mem_Icc.mpr ⟨hIcc.1, le_trans hIcc.2 (Nat.sub_le D 1)⟩)
          change countGe a_top h ≤ k_s h + W₁ + X.card + (Us h).card at h3
          linarith only [h2, h3])
      have h1L : ∑ h ∈ P_pos, ((layerW F h - Δ) + (δ + 1)) =
          (∑ h ∈ P_pos, (layerW F h - Δ)) + P_pos.card * (δ + 1) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
      have h1R : ∑ h ∈ P_pos, (k_s h + (Us h).card) =
          (∑ h ∈ P_pos, k_s h) + ∑ h ∈ P_pos, (Us h).card := Finset.sum_add_distrib
      linarith only [h1, h1L, h1R]
    have hBsum : (∑ h ∈ B_pos, (layerW F h - Δ)) + B_pos.card * (W₂ + X.card + 1) ≤ B_pos.card * W := by
      have h1 := Finset.sum_le_sum (fun h hh => (hB_pt h hh).2.1)
      rwa [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul] at h1
    have hSP := hS_sub P_pos (Subset.trans hP_sub_I hI_sub)
    linarith only [hA_split, hPsum, hBsum, hSP]
  have hKs_ub : (P_pos.card + h_min) * (∑ h ∈ P_pos, k_s h) ≤ P_pos.card * (2 * w_star + D - 1) := by
    have h1 := hks_bud P_pos (Subset.trans hP_sub_I hI_sub)
    rw [Finset.sum_singleton] at h1
    exact le_trans h1 (Nat.mul_le_mul_left _ (oddDegDComp_budget_le (le_trans (by decide : 2 ≤ 4) hD) (hcomp K_star hK_mem)))
  have hKr_ub : (I_pos.card + h_min) * (∑ h ∈ I_pos, k_r h) ≤ I_pos.card * (2 * w_star + 4 * W₁ + D - 1) := by
    have h1 := hkr_bud I_pos hI_sub
    have h2 := oddDegDComp_red_budget_le (le_trans (by decide : 2 ≤ 4) hD) hKstar_not1 (hcomp K_star hK_mem)
      (fun K hK => hcomp K (List.mem_toFinset.mp (hKs1_in K hK)))
    exact le_trans h1 (Nat.mul_le_mul_left _ h2)
  have hKr_P : (∑ h ∈ P_pos, (layerW F h - Δ)) + P_pos.card * (W₁ + δ + 1) ≤
      (∑ h ∈ P_pos, k_r h) + ∑ h ∈ P_pos, (Us h).card := by
    have h1 : ∑ h ∈ P_pos, ((layerW F h - Δ) + (W₁ + δ + 1)) ≤ ∑ h ∈ P_pos, (k_r h + (Us h).card) :=
      Finset.sum_le_sum (fun h hh => by
        have h2 := (hP_pt h hh).2
        have hIcc := Finset.mem_Icc.mp (hI_sub (hP_sub_I hh))
        have h3 := hkr_lb h (Finset.mem_Icc.mpr ⟨hIcc.1, le_trans hIcc.2 (Nat.sub_le D 1)⟩)
        simp only [Finset.sum_empty, add_zero] at h3
        linarith only [h2, h3])
    have h1L : ∑ h ∈ P_pos, ((layerW F h - Δ) + (W₁ + δ + 1)) =
        (∑ h ∈ P_pos, (layerW F h - Δ)) + P_pos.card * (W₁ + δ + 1) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    have h1R : ∑ h ∈ P_pos, (k_r h + (Us h).card) =
        (∑ h ∈ P_pos, k_r h) + ∑ h ∈ P_pos, (Us h).card := Finset.sum_add_distrib
    linarith only [h1, h1L, h1R]
  have hKr_lb_b0 : B_pos.card = 0 → A_pos + I_pos.card * (W₁ + δ + 1) ≤ (∑ h ∈ I_pos, k_r h) + S_peel := fun hb0 => by
    have hB0 : B_pos = ∅ := Finset.card_eq_zero.mp hb0
    have hPI : P_pos = I_pos := by rw [← hPB_union, hB0, Finset.union_empty]
    rw [← hPI]; dsimp only [A_pos]; rw [← hPI]
    exact le_trans hKr_P (Nat.add_le_add_left (hS_sub P_pos (Subset.trans hP_sub_I hI_sub)) _)
  have hKr_lb_b1 : 1 ≤ B_pos.card →
      A_pos + P_pos.card * (W₁ + δ + 1) + (B_pos.card - 1) * (W₁ + w_star + W₂ + 1) + (W₂ + X.card + 1) ≤
        (∑ h ∈ I_pos, k_r h) + S_peel + B_pos.card * W := fun hb1 => by
    have hBne : B_pos.Nonempty := Finset.card_pos.mp hb1
    set g : ℕ → ℕ := fun h => countGe a_top h - X.card
    have hg_anti : ∀ {x y}, x ≤ y → g y ≤ g x := fun hle => Nat.sub_le_sub_right (hcg_anti hle) _
    have hB_in3D : B_pos ⊆ Finset.Icc 3 D := fun h hh => by
      have hIcc := Finset.mem_Icc.mp (hI_sub (hB_sub_I hh))
      exact Finset.mem_Icc.mpr ⟨le_trans hmin_ge3 hIcc.1, le_trans hIcc.2 (Nat.sub_le D 1)⟩
    have htel := telescoping_antitone_sub_le hg_anti hB_in3D hBne
    have hmin_ge : h_min ≤ B_pos.min' hBne - 1 :=
      Nat.le_sub_one_of_lt (hB_pt (B_pos.min' hBne) (Finset.min'_mem B_pos hBne)).1
    have htel_ub : ∑ h ∈ B_pos, (g (h - 1) - g h) ≤ W₁ + w_star - X.card := by
      have h1 : g (B_pos.min' hBne - 1) ≤ g h_min := hg_anti hmin_ge
      have h2 : g h_min ≤ W₁ + w_star - X.card := Nat.sub_le_sub_right hca_le _
      exact le_trans htel (le_trans (Nat.sub_le _ _) (le_trans h1 h2))
    have hKr_B : (∑ h ∈ B_pos, (layerW F h - Δ)) + B_pos.card * (W₁ + W₂ + w_star + 1) ≤
        (∑ h ∈ B_pos, k_r h) + (∑ h ∈ B_pos, (Us h).card) + (W₁ + w_star - X.card) + B_pos.card * W := by
      have h1 : ∑ h ∈ B_pos, ((layerW F h - Δ) + (W₁ + W₂ + w_star + 1)) ≤
          ∑ h ∈ B_pos, (k_r h + (Us h).card + (g (h - 1) - g h) + W) :=
        Finset.sum_le_sum (fun h hh => by
          have hpt := (hB_pt h hh).2.2
          have hIcc := Finset.mem_Icc.mp (hI_sub (hB_sub_I hh))
          have h3 := hkr_lb h (Finset.mem_Icc.mpr ⟨hIcc.1, le_trans hIcc.2 (Nat.sub_le D 1)⟩)
          simp only [Finset.sum_empty, add_zero] at h3
          have hanti_h : g h ≤ g (h - 1) := hg_anti (Nat.sub_le h 1)
          have hsub_g : g h + (g (h - 1) - g h) = g (h - 1) := Nat.add_sub_of_le hanti_h
          have hgh_le : g h ≤ k_r h + (Us h).card := by
            dsimp only [g]; exact Nat.sub_le_iff_le_add.mpr (by linarith only [h3])
          linarith only [hpt, hsub_g, hgh_le])
      have h1L : ∑ h ∈ B_pos, ((layerW F h - Δ) + (W₁ + W₂ + w_star + 1)) =
          (∑ h ∈ B_pos, (layerW F h - Δ)) + B_pos.card * (W₁ + W₂ + w_star + 1) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
      have h1R : ∑ h ∈ B_pos, (k_r h + (Us h).card + (g (h - 1) - g h) + W) =
          (∑ h ∈ B_pos, k_r h) + (∑ h ∈ B_pos, (Us h).card) + (∑ h ∈ B_pos, (g (h - 1) - g h)) + B_pos.card * W := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
      linarith only [h1, h1L, h1R, htel_ub]
    have hKr_sum : ∑ h ∈ I_pos, k_r h = (∑ h ∈ P_pos, k_r h) + ∑ h ∈ B_pos, k_r h := by
      rw [← hPB_union, Finset.sum_union hPB_disj]
    have hS_PB : (∑ h ∈ P_pos, (Us h).card) + (∑ h ∈ B_pos, (Us h).card) ≤ S_peel := by
      rw [← Finset.sum_union hPB_disj, hPB_union]; exact hS_sub I_pos hI_sub
    have hcomb := br2A_kr_b1_combine hb1 (by linarith only [hw_lb]) hKr_P hKr_B
    linarith only [hcomb, hA_split, hKr_sum, hS_PB]
  have ht_ub : w_star + 1 ≤ δ + W₁ + X.card + W := by
    have h1 : W₁ + W₂ + X.card + W - 1 + 1 = W₁ + W₂ + X.card + W :=
      Nat.sub_add_cancel (by linarith only [hW_pos])
    linarith only [hb_ub, hδ_eq, h1]
  exact br2A_step4_contra hD5 hmin_ge3 (by linarith only [hj1, hcard_PB]) hmp_le hcard_PB hj1 hW_pos
    hWtop_2e hw_lb ht_ub hb_W hA_lb hA_ub hKs_lb hKs_ub hKr_lb_b0 hKr_lb_b1 hKr_ub

end Erdos561
