module

public import Erdos561.Gap3.Leaf3.Gap3Leaf3ChitCommon

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-- Pure `ℕ` arithmetic for Branch B when `W ≤ 4`: `(W - 1) + (D - 3) * (W - 2) + (W - 1) ≤ ec`
whenever `D * W ≤ 2 * ec` and `4 ≤ D`. -/
private lemma chit_brB_smallW_arith {D W ec : ℕ} (hD : 4 ≤ D) (hW1 : 1 ≤ W) (hW4 : W ≤ 4)
    (hec : D * W ≤ 2 * ec) :
    (W - 1) + (D - 3) * (W - 2) + (W - 1) ≤ ec := by
  interval_cases W
  · simp
  · simp; omega
  · have : 2 * (2 + (D - 3) * 1 + 2) ≤ 3 * D := by omega
    omega
  · have : 2 * (3 + (D - 3) * 2 + 3) = 4 * D := by omega
    omega

/-- Pure `ℕ` arithmetic for Branch B when `5 ≤ W`:
`(W - 1) + (D - 3) * (W - 2) + W ≤ (p - 1) * (ec_sub - W + 1) + ec`
with `p = if D = 4 then 2 else if W ≤ 5 then 2 else W / 2`. -/
private lemma chit_brB_largeW_arith {D W p ec ec_sub : ℕ}
    (hD : 4 ≤ D) (hW5 : 5 ≤ W) (hec : D * W ≤ 2 * ec)
    (hp : p = if D = 4 then 2 else if W ≤ 5 then 2 else W / 2)
    (hec_sub : D * (W - p) ≤ 2 * ec_sub) :
    2 ≤ p ∧ p < W ∧ W ≤ ec_sub ∧
    (W - 1) + (D - 3) * (W - 2) + W ≤ (p - 1) * (ec_sub - W + 1) + ec := by
  by_cases hD4 : D = 4
  · subst hD4
    have hp2 : p = 2 := by simp [hp]
    subst hp2
    refine ⟨by omega, by omega, by omega, ?_⟩
    omega
  · have hD5 : 5 ≤ D := by omega
    by_cases hW5eq : W = 5
    · subst hW5eq
      have hp2 : p = 2 := by simp [hp, hD4]
      subst hp2
      refine ⟨by omega, by omega, by omega, ?_⟩
      omega
    · have hW6 : 6 ≤ W := by omega
      have hp_eq : p = W / 2 := by simp [hp, hD4, show ¬ W ≤ 5 by omega]
      have hp3 : 3 ≤ p := by omega
      have hp_lt : p < W := by omega
      have h2Wp : W ≤ 2 * (W - p) := by omega
      have h5Wp : 5 * (W - p) ≤ D * (W - p) := Nat.mul_le_mul_right _ hD5
      have hW_le_ecs : W ≤ ec_sub := by omega
      refine ⟨by omega, hp_lt, hW_le_ecs, ?_⟩
      have hsub_lb : (D - 4) * (W - p) + 2 ≤ D * (W - p) - 2 * W + 2 := by
        have hD4s : D * (W - p) = (D - 4) * (W - p) + 4 * (W - p) := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        omega
      have hsub_2 : D * (W - p) - 2 * W + 2 ≤ 2 * (ec_sub - W + 1) := by omega
      have hstep1 : 2 * ((D - 4) * (W - p) + 2) ≤ (p - 1) * (2 * (ec_sub - W + 1)) :=
        le_trans (Nat.mul_le_mul_left 2 (le_trans hsub_lb hsub_2))
          (Nat.mul_le_mul_right _ (by omega : 2 ≤ p - 1))
      have hstep2 : (D - 4) * W + 4 ≤ 2 * ((D - 4) * (W - p) + 2) := by
        have h1 : (D - 4) * W ≤ (D - 4) * (2 * (W - p)) := Nat.mul_le_mul_left _ h2Wp
        linarith only [h1]
      have h2rhs : 2 * ((p - 1) * (ec_sub - W + 1) + ec) =
          (p - 1) * (2 * (ec_sub - W + 1)) + 2 * ec := by ring
      have hclean : 2 * ((W - 1) + (D - 3) * (W - 2) + W) + 4 * D =
          D * W + (D - 4) * W + 2 * W + 10 := by
        zify [show 4 ≤ D by omega, show 3 ≤ D by omega, show 2 ≤ W by omega, show 1 ≤ W by omega]; ring
      by_cases hp3eq : p = 3
      · have hW7 : W ≤ 7 := by omega
        have hstep1' : 2 * ((D - 4) * (W - p) + 2) ≤ (p - 1) * (2 * (ec_sub - W + 1)) := hstep1
        linarith only [hclean, h2rhs, hec, hstep1', hstep2, hD5, hW7]
      · have hp4 : 4 ≤ p := by omega
        have hWp4 : 4 ≤ W - p := by omega
        have hD4_1 : 1 ≤ D - 4 := by omega
        have h1 : (p - 1) * ((D - 4) * (W - p) + 2) ≤ (p - 1) * (2 * (ec_sub - W + 1)) :=
          Nat.mul_le_mul_left _ (le_trans hsub_lb hsub_2)
        have hsplit_p : (p - 1) * ((D - 4) * (W - p) + 2) =
            2 * ((D - 4) * (W - p)) + (p - 3) * ((D - 4) * (W - p)) + 2 * (p - 1) := by
          zify [show 3 ≤ p by omega, show 1 ≤ p by omega]; ring
        have h2 : (D - 4) * W ≤ 2 * ((D - 4) * (W - p)) := by
          have := Nat.mul_le_mul_left (D - 4) h2Wp; linarith only [this]
        have h3 : (p - 3) * 4 ≤ (p - 3) * ((D - 4) * (W - p)) :=
          Nat.mul_le_mul_left _ (by nlinarith only [hD4_1, hWp4])
        have h4 : 2 * W + 10 ≤ (p - 3) * 4 + 2 * (p - 1) + 4 * D := by omega
        linarith only [hclean, h2rhs, hec, h1, hsplit_p, h2, h3, h4]

/-- **Complete `C_hit`-Free Closure of Gap 3 Leaf 3 Branch B**:
`D ≥ 4`, `|Ks| ≥ 2`, `k = 0`, `1 ∉ T(Ks)`, `2 ∈ T(Ks)`, `W_D + r + 1 ≤ Δ`,
`c_a(2) + t - 1 < s + c_b(2) - 1` (works with arbitrary `C_hit`). -/
theorem gap3_leaf3_d4_multi_K_2inT_brB_Chit {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    (a_top b_top : List ℕ) (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    (hbrB : countGe a_top 2 + b_top.length - 1 < a_top.length + countGe b_top 2 - 1)
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hK2 : 2 ≤ Ks.length) (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (hWtop_2e : D * layerW (shiftFam n m d S 0) (D + 1) ≤
      2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    (X : Finset (Fin N))
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (h1_hit : ∃ y ∈ achievableSet Ks X, y < a_top.length ∧
      ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) - y < b_top.length)
    (hWD_bd : layerW (shiftFam n m d S 0) D + X.card + 1 ≤
      (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card)
    (h2_trap : ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
      layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
        (finsetAdd S (achievableSet Ks X)) 0) 2 <
      layerW (shiftFam n m d S 0) 2) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  set F := shiftFam n m d S 0
  set w_tot := (Ks.map (fun K => (K.card - 1) / 2)).sum
  set e_const := (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum
  set Δ := w_tot + X.card
  set F' := shiftFam n m (d + Δ) (finsetAdd S (achievableSet Ks X)) 0
  set W := layerW F (D + 1)
  have hF_val := isValidFam_shiftFam hn hm d S 0
  have ha_v : IsValidSeq a_top := (hF_val _ hmem).1
  have hb_v : IsValidSeq b_top := (hF_val _ hmem).2
  have hw_eq : (Ks.map (fun K => K.card / 2)).sum = w_tot := by
    congr 1; refine List.map_congr_left (fun K hK => by have := oddDegDComp_card_eq (hcomp K hK); omega)
  obtain ⟨hW1_eq, hW2_eq, _, hWtop_ge⟩ := shiftFam_layerW_upper_k0 (by omega) hn hm hS hmem haD hb2
  change layerW F 1 = a_top.length + b_top.length - 1 at hW1_eq
  change layerW F 2 = max (countGe a_top 2 + b_top.length - 1) (a_top.length + countGe b_top 2 - 1) at hW2_eq
  change countGe a_top D + countGe b_top 2 - 1 ≤ W at hWtop_ge
  have hW2_val : layerW F 2 = a_top.length + countGe b_top 2 - 1 := by
    rw [hW2_eq]; exact max_eq_right (le_of_lt hbrB)
  have hcaD_pos : 1 ≤ countGe a_top D :=
    Nat.succ_le_of_lt ((getElem_ge_iff_lt_countGe ha_v.2.2 (isValidSeq_length_pos ha_v) D).mp (by omega))
  have hcb2_pos : 1 ≤ countGe b_top 2 :=
    Nat.succ_le_of_lt ((getElem_ge_iff_lt_countGe hb_v.2.2 (isValidSeq_length_pos hb_v) 2).mp (by omega))
  have hcb2_le_W : countGe b_top 2 ≤ W := by omega
  have hW_pos : 1 ≤ W := by omega
  have hcb2_le_t : countGe b_top 2 ≤ b_top.length := List.length_filter_le ..
  have hca2_lt_s : countGe a_top 2 < a_top.length := by omega
  -- `1 ∉ T(Ks)`: `layerW F 1 ≤ Δ + layerW F' 1`
  have h1_drop : layerW F 1 ≤ Δ + layerW F' 1 := by
    obtain ⟨y, hyA, hya, hyb⟩ := h1_hit
    have hd := layerW_drop_of_achievable_k0 hn hm hS hmem hnd (fun K hK => (hcomp K hK).hodd)
      hyA (h := 1) (u := 1) (v := 1) le_rfl (by omega)
      (by rwa [ns_countGe_one_eq_length ha_v])
      (by rw [ns_countGe_one_eq_length hb_v]; exact hyb)
    rw [ns_countGe_one_eq_length ha_v, ns_countGe_one_eq_length hb_v] at hd
    change a_top.length + b_top.length - 1 ≤ Δ + layerW F' 1 at hd
    omega
  -- `a_top.length ≤ Δ` (since `2 ∈ T(Ks)` and `1 ≤ countGe b_top 2`, else `y = Δ` drops `h = 2`!):
  have hs_le_Δ : a_top.length ≤ Δ := by
    by_contra hgt; push Not at hgt
    have hΔA : Δ ∈ achievableSet Ks X := mem_achievableSet_iff.mpr
      ⟨Ks.toFinset, Finset.Subset.rfl, X.card, le_rfl, by rw [List.sum_toFinset _ hnd, hw_eq]⟩
    have hd := layerW_drop_of_achievable_k0 hn hm hS hmem hnd (fun K hK => (hcomp K hK).hodd)
      hΔA (h := 2) (u := 1) (v := 2) (by omega) (by omega)
      (by rwa [ns_countGe_one_eq_length ha_v]) (by change Δ - Δ < countGe b_top 2; omega)
    rw [ns_countGe_one_eq_length ha_v] at hd
    change a_top.length + countGe b_top 2 - 1 ≤ Δ + layerW F' 2 at hd
    omega
  -- Upper bounds on `layerW F 2`, `layerW F h` (`3 ≤ h ≤ D - 1`), and `layerW F D`:
  have hW2_ub : layerW F 2 ≤ Δ + (W - 1) := by omega
  have hmid_ub : ∀ h ∈ Finset.Icc 3 (D - 1), layerW F h ≤ Δ + (W - 2) := by
    intro h hh
    have hhI := Finset.mem_Icc.mp hh
    by_cases hCh : max (countGe a_top h + b_top.length - 1)
        (countGe a_top (h - 1) + countGe b_top 2 - 1) < layerW F h
    · obtain ⟨_, _, _, _, _, _, u, _, _, _, _, _, _, _, _, _, _, _, _, hWh_ca, _, _⟩ :=
        chit_achiever_props (by omega) hn hm hS hmem haD hb2
          (Finset.mem_Icc.mpr ⟨hhI.1, by omega⟩) hCh
      have hcu_le : countGe a_top u ≤ a_top.length := List.length_filter_le ..
      change layerW F h ≤ countGe a_top u - 1 at hWh_ca
      omega
    · push Not at hCh
      have hca_h : countGe a_top h ≤ countGe a_top 2 := ns_countGe_antitone a_top (by omega)
      have hca_hm1 : countGe a_top (h - 1) ≤ countGe a_top 2 := ns_countGe_antitone a_top (by omega)
      omega
  have hLF_sum : targetLFam F = (∑ h ∈ Finset.Icc 1 D, layerW F h) + W := by
    rw [targetLFam_eq_sum_layerW_D hF_val hell,
        show Finset.Icc 1 (D + 1) = insert (D + 1) (Finset.Icc 1 D) by ext x; simp; omega,
        Finset.sum_insert (by simp), add_comm]
  have hΔ_pos : 1 ≤ Δ := by
    have hK0 : ∃ K ∈ Ks, True := by cases Ks with | nil => simp at hK2 | cons K _ => exact ⟨K, by simp, trivial⟩
    omega
  have hF'_1_le : layerW F' 1 ≤ targetLFam F' := by
    have h1 := sum_layerW_Icc_le_targetLFam_l3 (isValidFam_shiftFam hn hm (d + Δ) (finsetAdd S (achievableSet Ks X)) 0) D
    have hmem1 : 1 ∈ Finset.Icc 1 D := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    exact le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem1) h1
  -- Case 1 (`W ≤ 4`): closes immediately via `Ks`-self IH!
  by_cases hW4 : W ≤ 4
  · refine multi_K_sum_drop_IH_close (by omega) hn hm hS hG hell hIH hnd hdisj
      (fun _ h => h) hcomp he_X hΔ_pos ?_
    change targetLFam F ≤ D * Δ + e_const + targetLFam F'
    have hsum_1D : ∑ h ∈ Finset.Icc 1 D, layerW F h =
        layerW F 1 + layerW F 2 + (∑ h ∈ Finset.Icc 3 (D - 1), layerW F h) + layerW F D := by
      have hset : Finset.Icc 1 D = insert 1 (insert 2 (insert D (Finset.Icc 3 (D - 1)))) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hset, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
          Finset.sum_insert (by simp; omega)]; ring
    have hsum_mid : ∑ h ∈ Finset.Icc 3 (D - 1), layerW F h ≤ (D - 3) * (Δ + (W - 2)) := by
      calc ∑ h ∈ Finset.Icc 3 (D - 1), layerW F h
          ≤ ∑ _h ∈ Finset.Icc 3 (D - 1), (Δ + (W - 2)) := Finset.sum_le_sum hmid_ub
        _ = (D - 3) * (Δ + (W - 2)) := by
            rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, show D - 1 + 1 - 3 = D - 3 by omega]
    have harith := chit_brB_smallW_arith hD hW_pos hW4 hWtop_2e
    have hDmul : 3 * Δ + (D - 3) * Δ = D * Δ := by rw [← Nat.add_mul]; congr 1; omega
    have hmul_mid : (D - 3) * (Δ + (W - 2)) = (D - 3) * Δ + (D - 3) * (W - 2) := Nat.mul_add ..
    have hW_eq : W = (W - 1) + 1 := by omega
    change layerW F D + X.card + 1 ≤ Δ at hWD_bd
    linarith only [hLF_sum, hsum_1D, h1_drop, hW2_ub, hsum_mid, hmul_mid, hWD_bd, harith, hDmul, hF'_1_le, hW_eq]
  · -- Case 2 (`5 ≤ W`): peel `p` largest components (`Ks_drop`) leaving `Ks_sub`!
    push Not at hW4
    set p := if D = 4 then 2 else if W ≤ 5 then 2 else W / 2
    have hW_le_len : W ≤ Ks.length := by
      have : D * W ≤ D * Ks.length := le_trans hWtop_2e (two_mul_econst_le_D_mul_len G D Ks)
      exact Nat.le_of_mul_le_mul_left this (by omega)
    have hp_ge2 : 2 ≤ p := by dsimp only [p]; split_ifs <;> omega
    have hp_lt : p < Ks.length := by dsimp only [p]; split_ifs <;> omega
    obtain ⟨Ks_sub, Ks_drop, hnd_s, hdisj_s, hlen_s, hlen_d, hsub_m, hdrop_m, hge_w, hsum_f, _⟩ :=
      exists_top_p_erase p Ks hnd hdisj hp_lt
    have hsub_ne : Ks_sub ≠ [] := by intro hemp; subst hemp; simp at hlen_s; omega
    obtain ⟨K_rem, hKrem_mem, hKrem_max⟩ := exists_max_mem Ks_sub hsub_ne (fun K => K.card / 2)
    set w_rem := K_rem.card / 2
    set w_drop := (Ks_drop.map (fun K => (K.card - 1) / 2)).sum
    set w_sub := (Ks_sub.map (fun K => (K.card - 1) / 2)).sum
    set Δ_sub := w_sub + X.card
    set ec_sub := (Ks_sub.map (fun K => (D - bdryDef G D K) / 2)).sum
    set ec_drop := (Ks_drop.map (fun K => (D - bdryDef G D K) / 2)).sum
    have hΔ_eq_sum : Δ = Δ_sub + w_drop := by
      have := hsum_f (fun K => (K.card - 1) / 2); dsimp only [Δ, w_tot, Δ_sub, w_sub, w_drop] at *; omega
    have hec_eq_sum : e_const = ec_sub + ec_drop := hsum_f (fun K => (D - bdryDef G D K) / 2)
    have hec_sub_lb : D * (W - p) ≤ 2 * ec_sub := by
      have hd_ub := two_mul_econst_le_D_mul_len G D Ks_drop
      rw [hlen_d] at hd_ub
      have hp_le_W : p ≤ W := by dsimp only [p]; split_ifs <;> omega
      have hDp : D * (W - p) + D * p = D * W := by rw [← Nat.mul_add, Nat.sub_add_cancel hp_le_W]
      change 2 * ec_drop ≤ D * p at hd_ub
      omega
    obtain ⟨_, _, hW_le_ecs, harith⟩ := chit_brB_largeW_arith hD (by omega) hWtop_2e rfl hec_sub_lb
    have hw_drop_eq : (Ks_drop.map (fun K => K.card / 2)).sum = w_drop := by
      congr 1; refine List.map_congr_left (fun K hK => by have := oddDegDComp_card_eq (hcomp K (hdrop_m K hK)); omega)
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
      exact max_gap_layerW_drop hn hm hS hnd_s (fun K hK => hcomp K (hsub_m K hK)) hKrem_max
        (Finset.mem_Icc.mp hI).1 hgt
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
    · -- Subcase 2b: `ec_sub - W + 1 ≤ k_low * w_rem`, close via `Ks`-self IH!
      push Not at hIH_ok
      set k_low := L_low.card
      have hL_sub3 : L_low ⊆ Finset.Icc 3 D := by
        intro h hh
        have hI := (Finset.mem_filter.mp hh).1
        have hle := (Finset.mem_filter.mp hh).2
        have hhI := Finset.mem_Icc.mp hI
        have hΔsub_le : Δ_sub + w_rem ≤ Δ := by
          rw [hΔ_eq_sum]
          have h1 : w_rem ≤ p * w_rem := Nat.le_mul_of_pos_left w_rem (by omega)
          omega
        have hW2_le_W1 : layerW F 2 ≤ layerW F 1 := by
          rw [hW2_val, hW1_eq]
          exact Nat.sub_le_sub_right (Nat.add_le_add_left hcb2_le_t a_top.length) 1
        have h1ne : h ≠ 1 := by intro h1; subst h1; linarith only [hle, hΔsub_le, hW2_le_W1, h2_trap]
        have h2ne : h ≠ 2 := by intro h2; subst h2; linarith only [hle, hΔsub_le, h2_trap]
        exact Finset.mem_Icc.mpr ⟨by omega, hhI.2⟩
      have hlo_wrem : ∑ h ∈ L_low, (layerW F h - Δ_sub) ≤ k_low * w_rem := by
        calc ∑ h ∈ L_low, (layerW F h - Δ_sub)
            ≤ ∑ _h ∈ L_low, w_rem := Finset.sum_le_sum (fun h hh => by have := (Finset.mem_filter.mp hh).2; omega)
          _ = k_low * w_rem := by rw [Finset.sum_const, smul_eq_mul]
      have hk_wrem : ec_sub - W + 1 ≤ k_low * w_rem := by omega
      have hsave_lo : (p - 1) * (ec_sub - W + 1) ≤ k_low * (w_drop - w_rem) := by
        have h1 : (p - 1) * w_rem ≤ w_drop - w_rem := by
          have : p * w_rem = (p - 1) * w_rem + w_rem := by
            rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
          omega
        calc (p - 1) * (ec_sub - W + 1)
            ≤ (p - 1) * (k_low * w_rem) := Nat.mul_le_mul_left _ hk_wrem
          _ = k_low * ((p - 1) * w_rem) := by ring
          _ ≤ k_low * (w_drop - w_rem) := Nat.mul_le_mul_left _ h1
      have hsum_lo : (∑ h ∈ L_low, layerW F h) + k_low * (w_drop - w_rem) ≤ k_low * Δ := by
        have hwr_le : w_rem ≤ w_drop := le_trans (Nat.le_mul_of_pos_left w_rem (by omega)) hw_drop_lb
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
      set M_mid := (Finset.Icc 3 D) \ L_low
      have hM_card_le : M_mid.card + k_low = D - 2 := by
        have h1 := Finset.card_sdiff_add_card_eq_card hL_sub3
        rw [Nat.card_Icc] at h1; change M_mid.card + k_low = D + 1 - 3 at h1; omega
      have hmid_all : ∀ h ∈ M_mid, layerW F h ≤ Δ + (W - 2) := fun h hh => by
        have hI := Finset.mem_Icc.mp (Finset.sdiff_subset hh)
        by_cases hDeq : h = D
        · subst h; change layerW F D + X.card + 1 ≤ Δ at hWD_bd; omega
        · exact hmid_ub h (Finset.mem_Icc.mpr ⟨hI.1, by omega⟩)
      have hk1 : 1 ≤ k_low := by
        by_contra h0; push Not at h0; have : k_low = 0 := by omega
        rw [this, zero_mul] at hk_wrem; omega
      have hM_le_D3 : M_mid.card ≤ D - 3 := by omega
      have hsum_mid : ∑ h ∈ M_mid, layerW F h ≤ M_mid.card * Δ + (D - 3) * (W - 2) := by
        calc ∑ h ∈ M_mid, layerW F h
            ≤ ∑ _h ∈ M_mid, (Δ + (W - 2)) := Finset.sum_le_sum hmid_all
          _ = M_mid.card * Δ + M_mid.card * (W - 2) := by
              rw [Finset.sum_const, smul_eq_mul, Nat.mul_add]
          _ ≤ M_mid.card * Δ + (D - 3) * (W - 2) :=
              Nat.add_le_add_left (Nat.mul_le_mul_right _ hM_le_D3) _
      have hsum_1D : ∑ h ∈ Finset.Icc 1 D, layerW F h =
          layerW F 1 + layerW F 2 + (∑ h ∈ M_mid, layerW F h) + (∑ h ∈ L_low, layerW F h) := by
        have h1 : ∑ h ∈ Finset.Icc 1 D, layerW F h = layerW F 1 + layerW F 2 + ∑ h ∈ Finset.Icc 3 D, layerW F h := by
          have hIcc : Finset.Icc 1 D = insert 1 (insert 2 (Finset.Icc 3 D)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]; ring
        have h2 := Finset.sum_sdiff (f := fun h => layerW F h) hL_sub3
        change (∑ h ∈ M_mid, layerW F h) + ∑ h ∈ L_low, layerW F h = ∑ h ∈ Finset.Icc 3 D, layerW F h at h2
        linarith only [h1, h2]
      have hDmul : Δ + Δ + M_mid.card * Δ + k_low * Δ = D * Δ := by
        have : 1 + 1 + M_mid.card + k_low = D := by omega
        calc Δ + Δ + M_mid.card * Δ + k_low * Δ
            = (1 + 1 + M_mid.card + k_low) * Δ := by ring
          _ = D * Δ := by rw [this]
      refine multi_K_sum_drop_IH_close (by omega) hn hm hS hG hell hIH hnd hdisj
        (fun _ h => h) hcomp he_X hΔ_pos ?_
      change targetLFam F ≤ D * Δ + e_const + targetLFam F'
      change W - 1 + (D - 3) * (W - 2) + W ≤ (p - 1) * (ec_sub - W + 1) + e_const at harith
      linarith only [hLF_sum, hsum_1D, h1_drop, hW2_ub, hsum_mid, hsum_lo, hsave_lo, harith, hDmul, hF'_1_le]

end Erdos561
