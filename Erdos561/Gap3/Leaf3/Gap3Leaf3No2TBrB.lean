module

public import Mathlib.Algebra.BigOperators.Intervals
public import Erdos561.Gap3.Leaf3.Gap3Leaf3
public import Erdos561.Gap3.Leaf3.Gap3Leaf3Common

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-- Pure `ℕ` parameter bounds in Case 2 of Branch 2B (`e_const < (D - 3) * (W - 1) + W`). -/
private lemma br2B_case2_params {D W p ec ec_sub : ℕ}
    (hD : 4 ≤ D) (hW2 : 2 ≤ W) (hcase : ec < (D - 3) * (W - 1) + W)
    (hec : D * W ≤ 2 * ec)
    (hp : p = if W ≤ 5 then 2 else W / 2)
    (hec_sub : D * (W - p) ≤ 2 * ec_sub) :
    5 ≤ D ∧ 3 ≤ W ∧ 2 ≤ p ∧ p < W ∧ W ≤ ec_sub := by
  have hD5 : 5 ≤ D := by
    by_contra hlt; have hD4 : D = 4 := by omega
    subst hD4; omega
  have hW3 : 3 ≤ W := by
    by_contra hlt; have hW2eq : W = 2 := by omega
    subst hW2eq; omega
  have hnot53 : ¬ (D = 5 ∧ W = 3) := by
    rintro ⟨rfl, rfl⟩; omega
  have hp_ge2 : 2 ≤ p := by rw [hp]; split_ifs <;> omega
  have hp_ltW : p < W := by rw [hp]; split_ifs <;> omega
  have hW_le_ecs : W ≤ ec_sub := by
    by_cases hW5 : W ≤ 5
    · have hp2 : p = 2 := by simp [hp, hW5]
      subst hp2
      interval_cases W
      · have hD6 : 6 ≤ D := by omega
        omega
      · omega
      · omega
    · have hp_eq : p = W / 2 := by simp [hp, hW5]
      have h2Wp : W ≤ 2 * (W - p) := by omega
      have h5 : 5 * (W - p) ≤ D * (W - p) := Nat.mul_le_mul_right _ hD5
      omega
  exact ⟨hD5, hW3, hp_ge2, hp_ltW, hW_le_ecs⟩

/-- Pure `ℕ` arithmetic closure for Case 2b of Branch 2B. -/
private lemma br2B_large_arith {D W p ec ec_sub k_low M_card : ℕ}
    (hD : 4 ≤ D) (hW2 : 2 ≤ W) (hcase : ec < (D - 3) * (W - 1) + W)
    (hec : D * W ≤ 2 * ec)
    (hp : p = if W ≤ 5 then 2 else W / 2)
    (hec_sub : D * (W - p) ≤ 2 * ec_sub)
    (hk1 : 1 ≤ k_low) (hM_le : M_card + k_low ≤ D - 2) :
    M_card * (W - 1) + W ≤ (p - 1) * (ec_sub - W + 1) + ec := by
  obtain ⟨hD5, hW3, hp_ge2, hp_ltW, hW_le_ecs⟩ :=
    br2B_case2_params hD hW2 hcase hec hp hec_sub
  have hM_le3 : M_card ≤ D - 3 := by omega
  have hM_mul : M_card * (W - 1) ≤ (D - 3) * (W - 1) := Nat.mul_le_mul_right _ hM_le3
  suffices hgoal : (D - 3) * (W - 1) + W ≤ (p - 1) * (ec_sub - W + 1) + ec by
    linarith only [hM_mul, hgoal]
  by_cases hW5 : W ≤ 5
  · have hp2 : p = 2 := by simp [hp, hW5]
    subst hp2
    interval_cases W
    · have hD6 : 6 ≤ D := by
        by_contra hlt; have hD5eq : D = 5 := by omega
        subst hD5eq; omega
      omega
    · omega
    · omega
  ·
    have hp_eq : p = W / 2 := by simp [hp, hW5]
    have hp3 : 3 ≤ p := by omega
    have h2Wp : W ≤ 2 * (W - p) := by omega
    have hsub_lb : (D - 4) * (W - p) + 2 ≤ D * (W - p) - 2 * W + 2 := by
      have hD4 : D * (W - p) = (D - 4) * (W - p) + 4 * (W - p) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      omega
    have hsub_2 : D * (W - p) - 2 * W + 2 ≤ 2 * (ec_sub - W + 1) := by omega
    have hstep1 : 2 * ((D - 4) * (W - p) + 2) ≤ (p - 1) * (2 * (ec_sub - W + 1)) :=
      le_trans (Nat.mul_le_mul_left 2 (le_trans hsub_lb hsub_2))
        (Nat.mul_le_mul_right _ (by omega : 2 ≤ p - 1))
    have hstep2 : (D - 4) * W + 4 ≤ 2 * ((D - 4) * (W - p) + 2) := by
      have h1 : (D - 4) * W ≤ (D - 4) * (2 * (W - p)) := Nat.mul_le_mul_left _ h2Wp
      linarith only [h1]
    have h2lhs : 2 * ((D - 3) * (W - 1) + W) + 2 * D =
        D * W + (D - 4) * W + 6 := by
      zify [show 4 ≤ D by omega, show 3 ≤ D by omega, show 1 ≤ W by omega]; ring
    have h2rhs : 2 * ((p - 1) * (ec_sub - W + 1) + ec) =
        (p - 1) * (2 * (ec_sub - W + 1)) + 2 * ec := by ring
    have h6le : 6 ≤ 4 + 2 * D := by omega
    linarith only [hstep1, hstep2, hec, h2lhs, h2rhs, h6le]

/-- Pure `ℕ` combiner for Case 2b of Branch 2B (avoids `whnf` on `set` terms). -/
private lemma br2B_case2b_combine
    {LF S1D Wv D_v Δ_v SF' M_c k_l p_v w_rem ec_sub_v ec_v : ℕ}
    (hLF : LF = S1D + Wv)
    (hsum : S1D + k_l * ((p_v - 1) * w_rem) ≤ D_v * Δ_v + SF' + M_c * (Wv - 1))
    (hkw : ec_sub_v - Wv + 1 ≤ k_l * w_rem)
    (harith : M_c * (Wv - 1) + Wv ≤ (p_v - 1) * (ec_sub_v - Wv + 1) + ec_v) :
    LF ≤ D_v * Δ_v + ec_v + SF' := by
  have hmul : (p_v - 1) * (ec_sub_v - Wv + 1) ≤ (p_v - 1) * (k_l * w_rem) :=
    Nat.mul_le_mul_left _ hkw
  have hcomm : k_l * ((p_v - 1) * w_rem) = (p_v - 1) * (k_l * w_rem) := by ring
  linarith only [hLF, hsum, hmul, hcomm, harith]

/-- **Generalized Branch 2B Closure (`C_hit`-free)** (`layerW F h_min ≤ Δ + (W - 1)`):
`D ≥ 4`, `|Ks| ≥ 2`, `k = 0`, `1 ∉ T(Ks)`, `2 ∉ T(Ks)`,
`h_min = min T(Ks) ∈ [3, D - 1]`, and `layerW F h_min ≤ Δ + (W - 1)` (NO `C_hit = ∅` assumption)! -/
theorem gap3_leaf3_d4_multi_K_small_whmin {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    {a_top b_top : List ℕ} (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (_hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hK2 : 2 ≤ Ks.length) (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (hWtop_2e : D * layerW (shiftFam n m d S 0) (D + 1) ≤
      2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    {X : Finset (Fin N)}
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (hWD_bd : layerW (shiftFam n m d S 0) D + X.card + 1 ≤
      (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card)
    {h_min : ℕ} (hmin_ge3 : 3 ≤ h_min) (hmin_le : h_min ≤ D - 1)
    (hmin_lt : ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
        layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
          (finsetAdd S (achievableSet Ks X)) 0) h_min <
        layerW (shiftFam n m d S 0) h_min)
    (hlo_drop : ∀ h ∈ Finset.Icc 1 (h_min - 1),
      layerW (shiftFam n m d S 0) h ≤
        ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
        layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
          (finsetAdd S (achievableSet Ks X)) 0) h)
    (hWhmin_ΔW : layerW (shiftFam n m d S 0) h_min ≤
      ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) + (layerW (shiftFam n m d S 0) (D + 1) - 1)) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  set F := shiftFam n m d S 0
  set w_tot := (Ks.map (fun K => (K.card - 1) / 2)).sum
  set e_const := (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum
  set Δ := w_tot + X.card
  set F' := shiftFam n m (d + Δ) (finsetAdd S (achievableSet Ks X)) 0
  set W := layerW F (D + 1)
  have hLF_sum : targetLFam F = (∑ h ∈ Finset.Icc 1 D, layerW F h) + W := by
    have h1 := targetLFam_eq_sum_layerW (isValidFam_shiftFam hn hm d S 0)
    rw [hell, Finset.sum_Icc_succ_top (by omega)] at h1; exact h1
  have hW_ge2 : 2 ≤ W := by omega
  have hWh_hi_ub : ∀ h ∈ Finset.Icc h_min (D - 1), layerW F h ≤ Δ + (W - 1) := fun h hh =>
    le_trans (layerW_antitone_h F (Finset.mem_Icc.mp hh).1) hWhmin_ΔW
  have hΔ_pos : 1 ≤ w_tot + X.card := by
    cases hK : Ks with
    | nil => simp [hK] at hK2
    | cons K0 rest =>
      omega
  have hsum_F'_le : ∑ h ∈ Finset.Icc 1 D, layerW F' h ≤ targetLFam F' :=
    sum_layerW_Icc_le_targetLFam_l3 (isValidFam_shiftFam hn hm (d + Δ) (finsetAdd S (achievableSet Ks X)) 0) D
  have hcardD : (Finset.Icc 1 D).card = D := by rw [Nat.card_Icc]; omega
  -- Step 2: Case 1 (`(D - 3) * (W - 1) + W ≤ e_const`) closes directly via `Ks`-self IH!
  by_cases hcase1 : (D - 3) * (W - 1) + W ≤ e_const
  · refine multi_K_sum_drop_IH_close (by omega) hn hm hS hG hell hIH hnd hdisj
      (fun _ h => h) hcomp he_X hΔ_pos ?_
    change targetLFam F ≤ D * Δ + e_const + targetLFam F'
    set B := Finset.Icc h_min (D - 1)
    have hB_sub : B ⊆ Finset.Icc 1 D := fun h hh =>
      Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, by have := (Finset.mem_Icc.mp hh).2; omega⟩
    have hB_card : B.card ≤ D - 3 := by rw [Nat.card_Icc]; omega
    have hsplitF := Finset.sum_sdiff (f := fun h => layerW F h) hB_sub
    have hsplitR := Finset.sum_sdiff (f := fun h => Δ + layerW F' h) hB_sub
    have hR_tot : ∑ h ∈ Finset.Icc 1 D, (Δ + layerW F' h) = D * Δ + ∑ h ∈ Finset.Icc 1 D, layerW F' h := by
      rw [Finset.sum_add_distrib, Finset.sum_const, hcardD, smul_eq_mul]
    have hout : ∑ h ∈ Finset.Icc 1 D \ B, layerW F h ≤ ∑ h ∈ Finset.Icc 1 D \ B, (Δ + layerW F' h) := by
      refine Finset.sum_le_sum (fun h hh => ?_)
      rcases Finset.mem_sdiff.mp hh with ⟨hI, hnotB⟩
      have hI' := Finset.mem_Icc.mp hI
      by_cases hD_eq : h = D
      · subst hD_eq; omega
      · exact hlo_drop h (Finset.mem_Icc.mpr ⟨hI'.1, by
          by_contra hge; exact hnotB (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)⟩)
    have hin : ∑ h ∈ B, layerW F h ≤ (∑ h ∈ B, (Δ + layerW F' h)) + (D - 3) * (W - 1) := by
      have h1 : ∑ h ∈ B, layerW F h ≤ ∑ h ∈ B, (Δ + layerW F' h + (W - 1)) :=
        Finset.sum_le_sum (fun h hh => by have := hWh_hi_ub h hh; omega)
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at h1
      exact le_trans h1 (Nat.add_le_add_left (Nat.mul_le_mul_right _ hB_card) _)
    linarith only [hLF_sum, hsplitF, hsplitR, hR_tot, hout, hin, hcase1, hsum_F'_le]
  · -- Step 3: Case 2 (`e_const < (D - 3) * (W - 1) + W`): top-`p` erasure!
    push Not at hcase1
    set p := if W ≤ 5 then 2 else W / 2
    have hW_le_len : W ≤ Ks.length := by
      have h1 := two_mul_econst_le_D_mul_len G D Ks
      have h2 : D * W ≤ D * Ks.length := le_trans hWtop_2e h1
      exact Nat.le_of_mul_le_mul_left h2 (by omega)
    have hp_ge2 : 2 ≤ p := by dsimp only [p]; split_ifs <;> omega
    have hp_ltW : p < W := by
      have hW3 : 3 ≤ W := by
        by_contra hlt; have hW2eq : W = 2 := by omega
        rw [hW2eq] at hcase1 hWtop_2e; omega
      dsimp only [p]; split_ifs <;> omega
    have hp_lt : p < Ks.length := lt_of_lt_of_le hp_ltW hW_le_len
    obtain ⟨Ks_sub, Ks_drop, hnd_s, hdisj_s, hlen_s, hlen_d, hsub_m, hdrop_m, hge_w, hsum_f, _⟩ :=
      exists_top_p_erase p Ks hnd hdisj hp_lt
    have hne_s : Ks_sub ≠ [] := by intro h; rw [h] at hlen_s; simp at hlen_s; omega
    obtain ⟨K_rem, hKrem_mem, hKrem_max⟩ := exists_max_mem Ks_sub hne_s (fun K : Finset (Fin N) => K.card / 2)
    set w_rem := K_rem.card / 2
    set w_sub := (Ks_sub.map (fun K => (K.card - 1) / 2)).sum
    set w_drop := (Ks_drop.map (fun K => (K.card - 1) / 2)).sum
    set ec_sub := (Ks_sub.map (fun K => (D - bdryDef G D K) / 2)).sum
    set ec_drop := (Ks_drop.map (fun K => (D - bdryDef G D K) / 2)).sum
    set Δ_sub := w_sub + X.card
    have hw_drop_eq : (Ks_drop.map (fun K => K.card / 2)).sum = w_drop := by
      congr 1; refine List.map_congr_left (fun K hK => by have := oddDegDComp_card_eq (hcomp K (hdrop_m K hK)); omega)
    have hΔ_eq_sum : Δ = Δ_sub + w_drop := by
      have h1 := hsum_f (fun K => (K.card - 1) / 2)
      change w_tot = w_sub + w_drop at h1; dsimp only [Δ, Δ_sub]; omega
    have hec_eq_sum : e_const = ec_sub + ec_drop := hsum_f (fun K => (D - bdryDef G D K) / 2)
    have hec_drop_ub : 2 * ec_drop ≤ D * p := by
      have h1 := two_mul_econst_le_D_mul_len G D Ks_drop
      rwa [hlen_d] at h1
    have hec_sub_lb : D * (W - p) ≤ 2 * ec_sub := by
      have h1 : D * W = D * (W - p) + D * p := by rw [← Nat.mul_add, Nat.sub_add_cancel (le_of_lt hp_ltW)]
      linarith only [hWtop_2e, hec_eq_sum, hec_drop_ub, h1]
    obtain ⟨_, _, _, _, hec_sub_geW⟩ :=
      br2B_case2_params hD hW_ge2 hcase1 hWtop_2e rfl hec_sub_lb
    have hw_drop_lb : p * w_rem ≤ w_drop := by
      rw [← hw_drop_eq]
      have h1 : (Ks_drop.map (fun _ => w_rem)).sum ≤ (Ks_drop.map (fun K => K.card / 2)).sum :=
        List.sum_le_sum (fun K hK => hge_w K hK K_rem hKrem_mem)
      simp only [List.map_const', List.sum_replicate, smul_eq_mul, hlen_d] at h1; exact h1
    set F_sub := shiftFam n m (d + Δ_sub) (finsetAdd S (achievableSet Ks_sub X)) 0
    set L_low := (Finset.Icc 1 D).filter (fun h => layerW F h ≤ Δ_sub + w_rem)
    have hhi_drop : ∀ h ∈ (Finset.Icc 1 D) \ L_low, layerW F h ≤ Δ_sub + layerW F_sub h := by
      intro h hh
      rcases Finset.mem_sdiff.mp hh with ⟨hI, hnotL⟩
      have hgt : Δ_sub + w_rem < layerW F h := by
        by_contra hle; push Not at hle; exact hnotL (Finset.mem_filter.mpr ⟨hI, hle⟩)
      exact max_gap_layerW_drop hn hm hS hnd_s
        (fun K hK => hcomp K (hsub_m K hK)) hKrem_max (Finset.mem_Icc.mp hI).1 hgt
    by_cases hIH_ok : (∑ h ∈ L_low, (layerW F h - Δ_sub)) + W ≤ ec_sub
    · -- Subcase 2a: `Ks_sub` closes immediately via IH!
      have hsum_Fsub_le : ∑ h ∈ Finset.Icc 1 D, layerW F_sub h ≤ targetLFam F_sub :=
        sum_layerW_Icc_le_targetLFam_l3 (isValidFam_shiftFam hn hm (d + Δ_sub) (finsetAdd S (achievableSet Ks_sub X)) 0) D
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
    · -- Subcase 2b: `k_low * w_rem ≥ ec_sub - W + 1`, and `L_low ⊆ Icc (h_min + 1) D` saves `(p - 1) * w_rem` per layer!
      push Not at hIH_ok
      set k_low := L_low.card
      have hp_split : w_rem + (p - 1) * w_rem ≤ w_drop := by
        have h1 : 1 + (p - 1) = p := Nat.add_sub_of_le (le_trans (by decide : 1 ≤ 2) hp_ge2)
        have h2 : w_rem + (p - 1) * w_rem = p * w_rem := by
          calc w_rem + (p - 1) * w_rem = (1 + (p - 1)) * w_rem := by ring
            _ = p * w_rem := by rw [h1]
        rw [h2]; exact hw_drop_lb
      have hΔsub_le : Δ_sub + w_rem ≤ Δ := by
        rw [hΔ_eq_sum]; exact Nat.add_le_add_left (le_trans (Nat.le_add_right w_rem _) hp_split) Δ_sub
      have hL_sub_hi : L_low ⊆ Finset.Icc (h_min + 1) D := by
        intro h hh
        have hI := Finset.mem_Icc.mp (Finset.mem_filter.mp hh).1
        have hle := (Finset.mem_filter.mp hh).2
        refine Finset.mem_Icc.mpr ⟨?_, hI.2⟩
        by_contra hle_m; push Not at hle_m
        have hge : layerW F h_min ≤ layerW F h := layerW_antitone_h F (by omega)
        linarith only [hmin_lt, hge, hle, hΔsub_le]
      have hlo_wrem : ∑ h ∈ L_low, (layerW F h - Δ_sub) ≤ k_low * w_rem := by
        calc ∑ h ∈ L_low, (layerW F h - Δ_sub)
            ≤ ∑ _h ∈ L_low, w_rem := Finset.sum_le_sum (fun h hh => by have := (Finset.mem_filter.mp hh).2; omega)
          _ = k_low * w_rem := by rw [Finset.sum_const, smul_eq_mul]
      have hk_wrem : ec_sub - W + 1 ≤ k_low * w_rem := by
        have h1 : ec_sub - W + 1 ≤ ∑ h ∈ L_low, (layerW F h - Δ_sub) := by
          have := Nat.sub_add_cancel hec_sub_geW; omega
        exact le_trans h1 hlo_wrem
      have hk1 : 1 ≤ k_low := by
        by_contra h0; push Not at h0
        have hk0 : k_low = 0 := Nat.eq_zero_of_le_zero (Nat.lt_one_iff.mp h0 |> le_of_eq)
        rw [hk0, zero_mul] at hk_wrem; exact Nat.not_succ_le_zero _ hk_wrem
      set M_mid := (Finset.Icc h_min (D - 1)) \ L_low
      have hM_disj : Disjoint M_mid L_low := Finset.sdiff_disjoint
      have hML_sub : M_mid ∪ L_low ⊆ Finset.Icc h_min D := by
        intro h hh
        rcases Finset.mem_union.mp hh with hM | hL
        · have hI := Finset.mem_Icc.mp (Finset.sdiff_subset hM)
          exact Finset.mem_Icc.mpr ⟨hI.1, le_trans hI.2 (Nat.sub_le D 1)⟩
        · have hI := Finset.mem_Icc.mp (hL_sub_hi hL)
          exact Finset.mem_Icc.mpr ⟨le_trans (Nat.le_succ h_min) hI.1, hI.2⟩
      have hML_card : M_mid.card + k_low ≤ D - 2 := by
        have h1 := Finset.card_le_card hML_sub
        rw [Finset.card_union_of_disjoint hM_disj, Nat.card_Icc] at h1
        have h2 : D + 1 - h_min ≤ D - 2 := by omega
        exact le_trans h1 h2
      -- Apply `multi_K_sum_drop_IH_close` on ALL of `Ks`!
      refine multi_K_sum_drop_IH_close (by omega) hn hm hS hG hell hIH hnd hdisj
        (fun _ h => h) hcomp he_X hΔ_pos ?_
      change targetLFam F ≤ D * Δ + e_const + targetLFam F'
      have hML_in1D : M_mid ∪ L_low ⊆ Finset.Icc 1 D := fun h hh => by
        have hI := Finset.mem_Icc.mp (hML_sub hh)
        exact Finset.mem_Icc.mpr ⟨le_trans (by decide : 1 ≤ 3) (le_trans hmin_ge3 hI.1), hI.2⟩
      have hsplitF := Finset.sum_sdiff (f := fun h => layerW F h) hML_in1D
      have hsplitR := Finset.sum_sdiff (f := fun h => Δ + layerW F' h) hML_in1D
      have hR_tot : ∑ h ∈ Finset.Icc 1 D, (Δ + layerW F' h) = D * Δ + ∑ h ∈ Finset.Icc 1 D, layerW F' h := by
        rw [Finset.sum_add_distrib, Finset.sum_const, hcardD, smul_eq_mul]
      have hout : ∑ h ∈ Finset.Icc 1 D \ (M_mid ∪ L_low), layerW F h ≤
          ∑ h ∈ Finset.Icc 1 D \ (M_mid ∪ L_low), (Δ + layerW F' h) := by
        refine Finset.sum_le_sum (fun h hh => ?_)
        rcases Finset.mem_sdiff.mp hh with ⟨hI, hnotML⟩
        have hI' := Finset.mem_Icc.mp hI
        by_cases hD_eq : h = D
        · subst hD_eq; omega
        · refine hlo_drop h (Finset.mem_Icc.mpr ⟨hI'.1, ?_⟩)
          by_contra hge
          have hmemB : h ∈ Finset.Icc h_min (D - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          by_cases hL : h ∈ L_low
          · exact hnotML (Finset.mem_union_right _ hL)
          · exact hnotML (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hmemB, hL⟩))
      have hM_sum : ∑ h ∈ M_mid, layerW F h ≤ (∑ h ∈ M_mid, (Δ + layerW F' h)) + M_mid.card * (W - 1) := by
        have h1 : ∑ h ∈ M_mid, layerW F h ≤ ∑ h ∈ M_mid, (Δ + layerW F' h + (W - 1)) :=
          Finset.sum_le_sum (fun h hh => by
            have := hWh_hi_ub h (Finset.sdiff_subset hh)
            exact le_trans this (Nat.add_le_add_right (Nat.le_add_right Δ _) _))
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at h1; exact h1
      have hL_sum : (∑ h ∈ L_low, layerW F h) + k_low * ((p - 1) * w_rem) ≤ ∑ h ∈ L_low, (Δ + layerW F' h) := by
        have h1 : ∑ h ∈ L_low, (layerW F h + (p - 1) * w_rem) ≤ ∑ h ∈ L_low, (Δ + layerW F' h) :=
          Finset.sum_le_sum (fun h hh => by
            have hle := (Finset.mem_filter.mp hh).2
            calc layerW F h + (p - 1) * w_rem
                ≤ (Δ_sub + w_rem) + (p - 1) * w_rem := Nat.add_le_add_right hle _
              _ = Δ_sub + (w_rem + (p - 1) * w_rem) := Nat.add_assoc ..
              _ ≤ Δ_sub + w_drop := Nat.add_le_add_left hp_split Δ_sub
              _ = Δ := hΔ_eq_sum.symm
              _ ≤ Δ + layerW F' h := Nat.le_add_right ..)
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at h1; exact h1
      have hsum_all : (∑ h ∈ Finset.Icc 1 D, layerW F h) + k_low * ((p - 1) * w_rem) ≤
          D * Δ + (∑ h ∈ Finset.Icc 1 D, layerW F' h) + M_mid.card * (W - 1) := by
        have hU_F := Finset.sum_union hM_disj (f := fun h => layerW F h)
        have hU_R := Finset.sum_union hM_disj (f := fun h => Δ + layerW F' h)
        linarith only [hsplitF, hsplitR, hR_tot, hU_F, hU_R, hout, hM_sum, hL_sum]
      have harith := br2B_large_arith hD hW_ge2 hcase1 hWtop_2e rfl hec_sub_lb hk1 hML_card
      exact le_trans
        (br2B_case2b_combine hLF_sum hsum_all hk_wrem harith)
        (Nat.add_le_add_left hsum_F'_le _)

theorem gap3_leaf3_d4_multi_K_no2T_noChit_small_whmin {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    {a_top b_top : List ℕ} (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (_hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hK2 : 2 ≤ Ks.length) (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (hWtop_2e : D * layerW (shiftFam n m d S 0) (D + 1) ≤
      2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    {X : Finset (Fin N)}
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (hWD_bd : layerW (shiftFam n m d S 0) D + X.card + 1 ≤
      (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card)
    (_hno_Chit : ∀ h ∈ Finset.Icc 3 D,
      layerW (shiftFam n m d S 0) h ≤
        max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1) + countGe b_top 2 - 1))
    {h_min : ℕ} (hmin_ge3 : 3 ≤ h_min) (hmin_le : h_min ≤ D - 1)
    (hmin_lt : ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
        layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
          (finsetAdd S (achievableSet Ks X)) 0) h_min <
        layerW (shiftFam n m d S 0) h_min)
    (hlo_drop : ∀ h ∈ Finset.Icc 1 (h_min - 1),
      layerW (shiftFam n m d S 0) h ≤
        ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
        layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
          (finsetAdd S (achievableSet Ks X)) 0) h)
    (hWhmin_ΔW : layerW (shiftFam n m d S 0) h_min ≤
      ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) + (layerW (shiftFam n m d S 0) (D + 1) - 1)) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard :=
  gap3_leaf3_d4_multi_K_small_whmin hD hn hm hS hG hell hIH hmem haD _hb2
    hnd hdisj hK2 hcomp hWtop_2e he_X hWD_bd hmin_ge3 hmin_le hmin_lt hlo_drop hWhmin_ΔW

/-- **Complete Unconditional Closure of Gap 3 Leaf 3 Branch 2B**:
`D ≥ 4`, `|Ks| ≥ 2`, `k = 0`, `1 ∉ T(Ks)`, `2 ∉ T(Ks)`, `C_hit = ∅`,
`h_min = min T(Ks) ∈ [3, D - 1]`, and `c_a(h_min) + t - 1 < c_a(h_min - 1) + c_b(2) - 1`! -/
theorem gap3_leaf3_d4_multi_K_no2T_noChit_br2B {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    {a_top b_top : List ℕ} (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hK2 : 2 ≤ Ks.length) (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (hWtop_2e : D * layerW (shiftFam n m d S 0) (D + 1) ≤
      2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    {X : Finset (Fin N)}
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (hWD_bd : layerW (shiftFam n m d S 0) D + X.card + 1 ≤
      (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card)
    (hno_Chit : ∀ h ∈ Finset.Icc 3 D,
      layerW (shiftFam n m d S 0) h ≤
        max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1) + countGe b_top 2 - 1))
    {h_min : ℕ} (hmin_ge3 : 3 ≤ h_min) (hmin_le : h_min ≤ D - 1)
    (hmin_lt : ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
        layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
          (finsetAdd S (achievableSet Ks X)) 0) h_min <
        layerW (shiftFam n m d S 0) h_min)
    (hlo_drop : ∀ h ∈ Finset.Icc 1 (h_min - 1),
      layerW (shiftFam n m d S 0) h ≤
        ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
        layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
          (finsetAdd S (achievableSet Ks X)) 0) h)
    (hbr2B : countGe a_top h_min + b_top.length - 1 <
      countGe a_top (h_min - 1) + countGe b_top 2 - 1) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  set F := shiftFam n m d S 0
  set w_tot := (Ks.map (fun K => (K.card - 1) / 2)).sum
  set Δ := w_tot + X.card
  set F' := shiftFam n m (d + Δ) (finsetAdd S (achievableSet Ks X)) 0
  set W := layerW F (D + 1)
  have hF_val := isValidFam_shiftFam hn hm d S 0
  have ha_v : IsValidSeq a_top := (hF_val _ hmem).1
  have hb_v : IsValidSeq b_top := (hF_val _ hmem).2
  have hw_eq : (Ks.map (fun K => K.card / 2)).sum = w_tot := by
    congr 1; refine List.map_congr_left (fun K hK => by have := oddDegDComp_card_eq (hcomp K hK); omega)
  have hcaD_pos : 1 ≤ countGe a_top D :=
    Nat.succ_le_of_lt ((getElem_ge_iff_lt_countGe ha_v.2.2 (isValidSeq_length_pos ha_v) D).mp (by omega))
  have hcb2_pos : 1 ≤ countGe b_top 2 :=
    Nat.succ_le_of_lt ((getElem_ge_iff_lt_countGe hb_v.2.2 (isValidSeq_length_pos hb_v) 2).mp (by omega))
  have hWtop_ge : countGe a_top D + countGe b_top 2 - 1 ≤ W :=
    (shiftFam_layerW_upper_k0 (by omega) hn hm hS hmem haD hb2).2.2.2
  have hcb2_le_W : countGe b_top 2 ≤ W :=
    le_trans (Nat.le_sub_of_add_le (by linarith only [hcaD_pos])) hWtop_ge
  have hWhmin_ub : layerW F h_min ≤ countGe a_top (h_min - 1) + countGe b_top 2 - 1 := by
    have h1 := hno_Chit h_min (Finset.mem_Icc.mpr ⟨hmin_ge3, by omega⟩)
    rwa [max_eq_right (le_of_lt hbr2B)] at h1
  have hca_le_Δ : countGe a_top (h_min - 1) ≤ Δ := by
    by_contra hgt; push Not at hgt
    have hΔA : Δ ∈ achievableSet Ks X := mem_achievableSet_iff.mpr
      ⟨Ks.toFinset, Finset.Subset.rfl, X.card, le_rfl, by rw [List.sum_toFinset _ hnd, hw_eq]⟩
    have hdrop := layerW_drop_of_achievable_k0 hn hm hS hmem hnd
      (fun K hK => (hcomp K hK).hodd) hΔA (h := h_min) (u := h_min - 1) (v := 2)
      (by omega) (by omega) hgt (by change Δ - Δ < countGe b_top 2; omega)
    change countGe a_top (h_min - 1) + countGe b_top 2 - 1 ≤ Δ + layerW F' h_min at hdrop
    omega
  exact gap3_leaf3_d4_multi_K_no2T_noChit_small_whmin hD hn hm hS hG hell hIH hmem haD hb2
    hnd hdisj hK2 hcomp hWtop_2e he_X hWD_bd hno_Chit hmin_ge3 hmin_le hmin_lt hlo_drop
    (show layerW F h_min ≤ Δ + (W - 1) by omega)

end Erdos561
