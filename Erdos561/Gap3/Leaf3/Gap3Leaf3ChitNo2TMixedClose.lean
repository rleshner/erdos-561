module

public import Erdos561.Gap3.Leaf3.Gap3Leaf3ChitNo2TMixedHelpers
public import Erdos561.Gap3.Leaf3.Gap3Leaf3RemIH

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-- If `h₁ ∈ Icc 3 (D - 1)` fails `ChitHu1BigAt` with a `u = 1` witness `x₁ ∈ S`, then any
`h ∈ Icc h₁ (D - 1)` satisfying `ChitHu1BigAt` has `(layerW F h - Δ) - (Us h).card = 0`. -/
lemma chit_Ibig_err_zero_of_ge_u1 {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hK2 : 2 ≤ Ks.length) (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X : Finset (Fin N)} {Us : ℕ → Finset (Fin N)}
    (hUdeg : ∀ v ∈ Finset.Icc 2 D, ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) (Us v)).degree w ≤ v - 1)
    {K_max : Finset (Fin N)} (hKm : K_max ∈ Ks) (hKmax : ∀ K ∈ Ks, K.card / 2 ≤ K_max.card / 2)
    {h₁ x₁ : ℕ} (hh₁ : h₁ ∈ Finset.Icc 3 (D - 1)) (hx₁S : x₁ ∈ S)
    (hpx₁ : (n.drop x₁, m.drop (d - x₁)) ∈ shiftFam n m d S 0)
    (hcb₁_pos : 1 ≤ countGe (m.drop (d - x₁)) h₁)
    (hWh₁_le : layerW (shiftFam n m d S 0) h₁ ≤ (n.drop x₁).length + countGe (m.drop (d - x₁)) h₁ - 1)
    (hnot_big₁ : ¬ ChitHu1BigAt D G n m d S Ks X Us K_max h₁)
    {h : ℕ} (hh_ge : h₁ ≤ h)
    (hbig_h : ChitHu1BigAt D G n m d S Ks X Us K_max h) :
    (layerW (shiftFam n m d S 0) h -
      ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card)) - (Us h).card = 0 := by
  rcases hbig_h with hle | ⟨x, hxS, W_blue, hpx, _, _, _, hKm_Wb, _, hWh_err⟩
  · omega
  · have hh₁' := Finset.mem_Icc.mp hh₁
    have hbud := chit_u1_small_cb_all_x hD hn hm hS hG hnd hdisj hK2 hcomp hUdeg hKm hKmax
      hh₁ hx₁S hpx₁ hcb₁_pos hWh₁_le hnot_big₁ hxS hpx
    have hcb_le : countGe (m.drop (d - x)) h ≤ countGe (m.drop (d - x)) h₁ :=
      ns_countGe_antitone _ hh_ge
    have h4 : 4 * countGe (m.drop (d - x)) h ≤ (h₁ + 1) * countGe (m.drop (d - x)) h₁ :=
      le_trans (Nat.mul_le_mul_right _ (by omega : 4 ≤ h₁ + 1))
        (Nat.mul_le_mul_left (h₁ + 1) hcb_le)
    have hKm_c := hcomp K_max hKm
    have hKm_odd := oddDegDComp_card_eq hKm_c
    have hKmD := oddDegDComp_two_mul_w_ge_D hKm_c
    have hKm_b := hKm_c.hb_le
    omega

/-- Extends `chit_Iu1_vertex_budget_le` to include an extra witness index `x_extra ∈ S`
(e.g. `x_D` from `D ∈ C_hit`), giving `x_all ≥ x_extra` and the joint vertex budget
`h₁ * countGe b_all h₁ + ∑ h ∈ I_u1, countGe b_all h ≤ K_max.card + bdryDef G D K_max`. -/
lemma chit_Iu1_with_extra_x_budget_le {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hK2 : 2 ≤ Ks.length) (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X : Finset (Fin N)} {Us : ℕ → Finset (Fin N)}
    (hUdeg : ∀ v ∈ Finset.Icc 2 D, ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) (Us v)).degree w ≤ v - 1)
    {K_max : Finset (Fin N)} (hKm : K_max ∈ Ks) (hKmax : ∀ K ∈ Ks, K.card / 2 ≤ K_max.card / 2)
    {I_u1 : Finset ℕ} (hIu1_sub : I_u1 ⊆ Finset.Icc 3 (D - 1)) (hIu1_ne : I_u1.Nonempty)
    (hIu1_spec : ∀ h ∈ I_u1,
      ¬ ChitHu1BigAt D G n m d S Ks X Us K_max h ∧
      ∃ x ∈ S, (n.drop x, m.drop (d - x)) ∈ shiftFam n m d S 0 ∧
        1 ≤ countGe (m.drop (d - x)) h ∧
        layerW (shiftFam n m d S 0) h ≤ (n.drop x).length + countGe (m.drop (d - x)) h - 1)
    {x_extra : ℕ} (hx_extra_S : x_extra ∈ S)
    (hpx_extra : (n.drop x_extra, m.drop (d - x_extra)) ∈ shiftFam n m d S 0) :
    let F := shiftFam n m d S 0
    let h₁ := I_u1.min' hIu1_ne
    ∃ x_all ∈ S,
      x_extra ≤ x_all ∧
      (n.drop x_all, m.drop (d - x_all)) ∈ F ∧
      (∀ h ∈ I_u1, 1 ≤ countGe (m.drop (d - x_all)) h ∧
        layerW F h ≤ (n.drop x_all).length + countGe (m.drop (d - x_all)) h - 1 ∧
        (h + 1) * countGe (m.drop (d - x_all)) h ≤ K_max.card + bdryDef G D K_max) ∧
      h₁ * countGe (m.drop (d - x_all)) h₁ + ∑ h ∈ I_u1, countGe (m.drop (d - x_all)) h ≤
        K_max.card + bdryDef G D K_max := by
  intro F h₁
  obtain ⟨x_max, hx_max_S, hpx_max, hprops_max, hbud_max⟩ :=
    chit_Iu1_vertex_budget_le hD hn hm hS hG hnd hdisj hK2 hcomp hUdeg hKm hKmax
      hIu1_sub hIu1_ne hIu1_spec
  by_cases hle : x_extra ≤ x_max
  · exact ⟨x_max, hx_max_S, hle, hpx_max, hprops_max, hbud_max⟩
  · push Not at hle
    have hh₁_mem : h₁ ∈ I_u1 := Finset.min'_mem I_u1 hIu1_ne
    have hh₁_I := Finset.mem_Icc.mp (hIu1_sub hh₁_mem)
    have hF_val := isValidFam_shiftFam hn hm d S 0
    have hx_ex_d := hS x_extra hx_extra_S
    have hx_m_d := hS x_max hx_max_S
    have ha_ex_v : IsValidSeq (n.drop x_extra) := (hF_val _ hpx_extra).1
    have hb_ex_v : IsValidSeq (m.drop (d - x_extra)) := (hF_val _ hpx_extra).2
    have hdrop : (m.drop (d - x_extra)).drop (x_extra - x_max) = m.drop (d - x_max) := by
      rw [List.drop_drop, show (d - x_extra) + (x_extra - x_max) = d - x_max by omega]
    have hprops_ex : ∀ h ∈ I_u1, 1 ≤ countGe (m.drop (d - x_extra)) h ∧
        layerW F h ≤ (n.drop x_extra).length + countGe (m.drop (d - x_extra)) h - 1 ∧
        (h + 1) * countGe (m.drop (d - x_extra)) h ≤ K_max.card + bdryDef G D K_max := by
      intro h hh
      have hp := hprops_max h hh
      have hcb_eq : countGe (m.drop (d - x_max)) h =
          countGe (m.drop (d - x_extra)) h - (x_extra - x_max) := by
        rw [← hdrop]; exact ns_countGe_drop_antitone hb_ex_v.2.2 (x_extra - x_max) h
      have ha_ex : (n.drop x_extra).length = n.length - x_extra := List.length_drop
      have ha_m : (n.drop x_max).length = n.length - x_max := List.length_drop
      have ha_pos : 1 ≤ (n.drop x_extra).length := isValidSeq_length_pos ha_ex_v
      have hbud := chit_u1_small_cb_all_x hD hn hm hS hG hnd hdisj hK2 hcomp hUdeg hKm hKmax
        (hIu1_sub hh) hx_max_S hpx_max hp.1 hp.2.1 (hIu1_spec h hh).1 hx_extra_S hpx_extra
      dsimp only [F] at hp ⊢
      exact ⟨by omega, by omega, hbud⟩
    refine ⟨x_extra, hx_extra_S, le_rfl, hpx_extra, hprops_ex, ?_⟩
    set b_ex := m.drop (d - x_extra)
    have hsum_vtx : ∑ i ∈ Finset.univ.filter (fun i : Fin b_ex.length => h₁ ≤ b_ex[i]), (b_ex[i] + 1) ≤
        K_max.card + bdryDef G D K_max := by
      by_contra hgt; push Not at hgt
      set Ks_er := Ks.erase K_max
      set X_U := X ∪ Us h₁
      let R : SimpleGraph (Fin N) :=
        { Adj := fun u v => G.Adj u v ∧ ((∃ K ∈ Ks_er, u ∈ K ∧ v ∈ K) ∨ u ∈ X_U ∨ v ∈ X_U)
          symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by
            rcases h2 with ⟨K, hK, hu, hv⟩ | hu | hv
            · exact Or.inl ⟨K, hK, hv, hu⟩
            · exact Or.inr (Or.inr hu)
            · exact Or.inr (Or.inl hv)⟩⟩
          loopless := ⟨fun u h => G.loopless.irrefl u h.1⟩ }
      rcases hG _ hpx_extra R (fun _ _ h => h.1) with ⟨⟨cA⟩⟩ | ⟨⟨cB⟩⟩
      · have hR_cov : ∀ u v, R.Adj u v → (∃ K ∈ Ks_er.toFinset, u ∈ K ∧ v ∈ K) ∨
            u ∈ X ∨ v ∈ X ∨ u ∈ Us h₁ ∨ v ∈ Us h₁ ∨ (⊥ : SimpleGraph (Fin N)).Adj u v := fun _ _ h => by
          rcases h.2 with ⟨K, hK, hu, hv⟩ | hu | hv
          · exact Or.inl ⟨K, List.mem_toFinset.mpr hK, hu, hv⟩
          · rcases Finset.mem_union.mp hu with hx | hu'
            · exact Or.inr (Or.inl hx)
            · exact Or.inr (Or.inr (Or.inr (Or.inl hu')))
          · rcases Finset.mem_union.mp hv with hx | hv'
            · exact Or.inr (Or.inr (Or.inl hx))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hv'))))
        have hla := blue_starForest_le_starCover (Ks₂ := Ks_er.toFinset) (X := X) (U₂ := Us h₁)
          (H₂ := ⊥) ha_ex_v hR_cov cA
        simp only [SimpleGraph.edgeSet_bot, Set.ncard_empty, add_zero] at hla
        have hw_er : ∑ K ∈ Ks_er.toFinset, K.card / 2 =
            (Ks_er.map (fun K => (K.card - 1) / 2)).sum := by
          rw [List.sum_toFinset _ (hnd.erase K_max)]
          congr 1; exact List.map_congr_left fun K hK => by
            have := oddDegDComp_card_eq (hcomp K (List.mem_of_mem_erase hK)); omega
        rw [hw_er] at hla
        have hsum_er : (Ks.map (fun K => (K.card - 1) / 2)).sum =
            (K_max.card - 1) / 2 + (Ks_er.map (fun K => (K.card - 1) / 2)).sum := by
          simpa [Ks_er, List.map_cons, List.sum_cons] using
            ((List.perm_cons_erase hKm).map (fun K => (K.card - 1) / 2)).sum_eq
        have hKm_c := hcomp K_max hKm
        have hKm_odd := oddDegDComp_card_eq hKm_c
        have hKmD := oddDegDComp_two_mul_w_ge_D hKm_c
        have hKm_bud := oddDegDComp_budget_le (by omega) hKm_c
        have h1_p := hprops_ex h₁ hh₁_mem
        have hcb1_lt : countGe b_ex h₁ ≤ K_max.card / 2 - 1 := by
          have h4 : 4 * countGe b_ex h₁ ≤ (h₁ + 1) * countGe b_ex h₁ :=
            Nat.mul_le_mul_right _ (by omega)
          omega
        exact (hIu1_spec h₁ hh₁_mem).1 (Or.inl (by dsimp only [F, b_ex] at h1_p hcb1_lt hla ⊢; omega))
      · have hB_cov : ∀ u v, (G \ R).Adj u v → (u ∈ K_max ∧ v ∈ K_max) ∨
            (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) (Us h₁)).Adj u v := fun u v ⟨hGuv, hnotR⟩ => by
          by_cases hKm_uv : u ∈ K_max ∧ v ∈ K_max
          · exact Or.inl hKm_uv
          · right
            have hu_not : u ∉ X_U := fun hu => hnotR ⟨hGuv, Or.inr (Or.inl hu)⟩
            have hv_not : v ∉ X_U := fun hv => hnotR ⟨hGuv, Or.inr (Or.inr hv)⟩
            rw [Finset.mem_union, not_or] at hu_not hv_not
            refine ⟨⟨(delIntEdgesList_adj_iff_l3 G Ks u v).mpr ⟨hGuv, fun K hK huv => ?_⟩,
              hu_not.1, hv_not.1⟩, hu_not.2, hv_not.2⟩
            by_cases hEq : K = K_max
            · exact hKm_uv (hEq ▸ huv)
            · exact hnotR ⟨hGuv, Or.inl ⟨K, (List.mem_erase_of_ne hEq).mpr hK, huv⟩⟩
        have hdeg_U := hUdeg h₁ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        have packed := star_pack_single_Kmax_vertex_sum (by omega : 2 ≤ h₁) hcomp hKm
          hdeg_U (R := G \ R) hB_cov cB
        dsimp only [b_ex] at hgt packed
        omega
    have hsum_le_vtx : h₁ * countGe b_ex h₁ + ∑ h ∈ I_u1, countGe b_ex h ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin b_ex.length => h₁ ≤ b_ex[i]), (b_ex[i] + 1) := by
      have h1 : ∑ h ∈ I_u1, countGe b_ex h =
          ∑ i ∈ Finset.univ.filter (fun i : Fin b_ex.length => h₁ ≤ b_ex[i]),
            (I_u1.filter (fun h => h ≤ b_ex[i])).card := by
        simp_rw [countGe_eq_card_fin, Finset.card_eq_sum_ones, Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : h₁ ≤ b_ex[i]
        · rw [if_pos hi]
        · rw [if_neg hi]
          refine Finset.sum_eq_zero fun h hh => ?_
          have hle' := Finset.min'_le I_u1 h hh
          rw [if_neg (by omega)]
      rw [h1, countGe_eq_card_fin]
      have h2 : h₁ * (Finset.univ.filter (fun i : Fin b_ex.length => h₁ ≤ b_ex[i])).card =
          ∑ _i ∈ Finset.univ.filter (fun i : Fin b_ex.length => h₁ ≤ b_ex[i]), h₁ := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
      rw [h2, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i hi => ?_
      have hbi : h₁ ≤ b_ex[i] := (Finset.mem_filter.mp hi).2
      have hsub : I_u1.filter (fun h => h ≤ b_ex[i]) ⊆ Finset.Icc h₁ b_ex[i] := fun h hh => by
        have hf := Finset.mem_filter.mp hh
        exact Finset.mem_Icc.mpr ⟨Finset.min'_le I_u1 h hf.1, hf.2⟩
      have hc := Finset.card_le_card hsub
      rw [Nat.card_Icc] at hc
      omega
    exact le_trans hsum_le_vtx hsum_vtx

/-- Unified `Us`-splitting vertex-budget bound for `3 ≤ v_D < h₁ = I_u1.min'`:
by choosing `Us h₁ ⊆ U_R ⊆ Us v_D` of size `min (Us v_D).card (a_all.length - 1 - Δ_er)`
and putting `U_B = Us v_D \ U_R` on the Blue side (`U_B ∩ Us h₁ = ∅`), we get
`(v_D + 1) * (countGe b_all v_D - |U_B|) + ∑ h ∈ I_u1, countGe b_all h ≤ K_max.card + b_max`,
simultaneously covering both the blue-copy (`|U_B| = 0`) and red-copy (`|U_B| > 0`) regimes. -/
lemma chit_vD_lt_h1_split_Us_budget {N D : ℕ} {G : SimpleGraph (Fin N)}
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {K_max : Finset (Fin N)} (hKm : K_max ∈ Ks)
    {X : Finset (Fin N)} {Us : ℕ → Finset (Fin N)}
    (hUdeg : ∀ v ∈ Finset.Icc 2 D, ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) (Us v)).degree w ≤ v - 1)
    {I_u1 : Finset ℕ} (hIu1_sub : I_u1 ⊆ Finset.Icc 3 (D - 1)) (hIu1_ne : I_u1.Nonempty)
    {v_D : ℕ} (hvD3 : 3 ≤ v_D) (hvD_lt : v_D < I_u1.min' hIu1_ne)
    (hUs_sub : Us (I_u1.min' hIu1_ne) ⊆ Us v_D)
    {a_all b_all : List ℕ} (ha : IsValidSeq a_all)
    (hArr : Arrows G (starForestL a_all) (starForestL b_all))
    (ha_gt : ((Ks.erase K_max).map (fun K => (K.card - 1) / 2)).sum + X.card +
      (Us (I_u1.min' hIu1_ne)).card + 1 ≤ a_all.length) :
    let Δ_er := ((Ks.erase K_max).map (fun K => (K.card - 1) / 2)).sum + X.card
    (v_D + 1) * (countGe b_all v_D - (Δ_er + (Us v_D).card + 1 - a_all.length)) +
      (∑ h ∈ I_u1, countGe b_all h) ≤ K_max.card + bdryDef G D K_max := by
  intro Δ_er
  set h₁ := I_u1.min' hIu1_ne
  have hh₁_I := Finset.mem_Icc.mp (hIu1_sub (Finset.min'_mem I_u1 hIu1_ne))
  set Ks_er := Ks.erase K_max
  set k_need := a_all.length - 1 - Δ_er
  set k_extra := min ((Us v_D) \ (Us h₁)).card (k_need - (Us h₁).card)
  obtain ⟨U_ex, hUex_sub, hUex_card⟩ :=
    Finset.exists_subset_card_eq (Nat.min_le_left ((Us v_D) \ (Us h₁)).card (k_need - (Us h₁).card))
  set U_R := Us h₁ ∪ U_ex
  set U_B := Us v_D \ U_R
  have hdisj_ex : Disjoint (Us h₁) U_ex :=
    Disjoint.mono_right hUex_sub Finset.disjoint_sdiff
  have hUR_sub : U_R ⊆ Us v_D :=
    Finset.union_subset hUs_sub (Finset.Subset.trans hUex_sub Finset.sdiff_subset)
  have hUR_card : U_R.card = min (Us v_D).card k_need := by
    have h1 : U_R.card = (Us h₁).card + k_extra := by
      rw [Finset.card_union_of_disjoint hdisj_ex, hUex_card]
    have h2 : ((Us v_D) \ (Us h₁)).card = (Us v_D).card - (Us h₁).card :=
      Finset.card_sdiff_of_subset hUs_sub
    have h3 : (Us h₁).card ≤ (Us v_D).card := Finset.card_le_card hUs_sub
    dsimp only [k_extra, k_need, Δ_er, Ks_er] at h1 h2 ha_gt ⊢
    omega
  have hUB_card : U_B.card = Δ_er + (Us v_D).card + 1 - a_all.length := by
    have h1 : U_B.card = (Us v_D).card - U_R.card := Finset.card_sdiff_of_subset hUR_sub
    dsimp only [k_need, Δ_er, Ks_er] at hUR_card ha_gt h1 ⊢
    omega
  set X_U := X ∪ U_R
  let R : SimpleGraph (Fin N) :=
    { Adj := fun u v => G.Adj u v ∧ ((∃ K ∈ Ks_er, u ∈ K ∧ v ∈ K) ∨ u ∈ X_U ∨ v ∈ X_U)
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by
        rcases h2 with ⟨K, hK, hu, hv⟩ | hu | hv
        · exact Or.inl ⟨K, hK, hv, hu⟩
        · exact Or.inr (Or.inr hu)
        · exact Or.inr (Or.inl hv)⟩⟩
      loopless := ⟨fun u h => G.loopless.irrefl u h.1⟩ }
  rcases hArr R (fun _ _ h => h.1) with ⟨⟨cA⟩⟩ | ⟨⟨cB⟩⟩
  · exfalso
    have hR_cov : ∀ u v, R.Adj u v → (∃ K ∈ Ks_er.toFinset, u ∈ K ∧ v ∈ K) ∨
        u ∈ X ∨ v ∈ X ∨ u ∈ U_R ∨ v ∈ U_R ∨ (⊥ : SimpleGraph (Fin N)).Adj u v := fun _ _ h => by
      rcases h.2 with ⟨K, hK, hu, hv⟩ | hu | hv
      · exact Or.inl ⟨K, List.mem_toFinset.mpr hK, hu, hv⟩
      · rcases Finset.mem_union.mp hu with hx | hu'
        · exact Or.inr (Or.inl hx)
        · exact Or.inr (Or.inr (Or.inr (Or.inl hu')))
      · rcases Finset.mem_union.mp hv with hx | hv'
        · exact Or.inr (Or.inr (Or.inl hx))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hv'))))
    have hla := blue_starForest_le_starCover (Ks₂ := Ks_er.toFinset) (X := X) (U₂ := U_R)
      (H₂ := ⊥) ha hR_cov cA
    simp only [SimpleGraph.edgeSet_bot, Set.ncard_empty, add_zero] at hla
    have hw_er : ∑ K ∈ Ks_er.toFinset, K.card / 2 =
        (Ks_er.map (fun K => (K.card - 1) / 2)).sum := by
      rw [List.sum_toFinset _ (hnd.erase K_max)]
      congr 1; exact List.map_congr_left fun K hK => by
        have := oddDegDComp_card_eq (hcomp K (List.mem_of_mem_erase hK)); omega
    rw [hw_er] at hla
    have hle_k : U_R.card ≤ k_need := hUR_card ▸ Nat.min_le_right ..
    dsimp only [k_need, Δ_er, Ks_er] at hla hle_k ha_gt ⊢
    omega
  · -- Blue copy `cB` of `starForestL b_all` in `G \ R`:
    -- Outside `K_max`: `G \ R ⊆ H_{h₁}` (degree `≤ h₁ - 1`), and outside `K_max ∪ U_B`: `G \ R ⊆ H_{v_D}` (degree `≤ v_D - 1`)!
    set H_h1 := deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) (Us h₁)
    set H_vD := deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) (Us v_D)
    have hB_cov_h1 : ∀ u v, (G \ R).Adj u v → (u ∈ K_max ∧ v ∈ K_max) ∨ H_h1.Adj u v :=
      fun u v ⟨hGuv, hnotR⟩ => by
        by_cases hKm_uv : u ∈ K_max ∧ v ∈ K_max
        · exact Or.inl hKm_uv
        · right
          have hu_not : u ∉ X_U := fun hu => hnotR ⟨hGuv, Or.inr (Or.inl hu)⟩
          have hv_not : v ∉ X_U := fun hv => hnotR ⟨hGuv, Or.inr (Or.inr hv)⟩
          rw [Finset.mem_union, not_or] at hu_not hv_not
          refine ⟨⟨(delIntEdgesList_adj_iff_l3 G Ks u v).mpr ⟨hGuv, fun K hK huv => ?_⟩,
            hu_not.1, hv_not.1⟩, fun h => hu_not.2 (Finset.mem_union_left _ h),
            fun h => hv_not.2 (Finset.mem_union_left _ h)⟩
          by_cases hEq : K = K_max
          · exact hKm_uv (hEq ▸ huv)
          · exact hnotR ⟨hGuv, Or.inl ⟨K, (List.mem_erase_of_ne hEq).mpr hK, huv⟩⟩
    have hB_cov_vD : ∀ u v, (G \ R).Adj u v → (u ∈ K_max ∧ v ∈ K_max) ∨ u ∈ U_B ∨ v ∈ U_B ∨ H_vD.Adj u v :=
      fun u v ⟨hGuv, hnotR⟩ => by
        by_cases hKm_uv : u ∈ K_max ∧ v ∈ K_max
        · exact Or.inl hKm_uv
        · by_cases huB : u ∈ U_B; · exact Or.inr (Or.inl huB)
          by_cases hvB : v ∈ U_B; · exact Or.inr (Or.inr (Or.inl hvB))
          right; right; right
          have hu_not : u ∉ X_U := fun hu => hnotR ⟨hGuv, Or.inr (Or.inl hu)⟩
          have hv_not : v ∉ X_U := fun hv => hnotR ⟨hGuv, Or.inr (Or.inr hv)⟩
          rw [Finset.mem_union, not_or] at hu_not hv_not
          have hu_vD : u ∉ Us v_D := fun h => huB (Finset.mem_sdiff.mpr ⟨h, hu_not.2⟩)
          have hv_vD : v ∉ Us v_D := fun h => hvB (Finset.mem_sdiff.mpr ⟨h, hv_not.2⟩)
          refine ⟨⟨(delIntEdgesList_adj_iff_l3 G Ks u v).mpr ⟨hGuv, fun K hK huv => ?_⟩,
            hu_not.1, hv_not.1⟩, hu_vD, hv_vD⟩
          by_cases hEq : K = K_max
          · exact hKm_uv (hEq ▸ huv)
          · exact hnotR ⟨hGuv, Or.inl ⟨K, (List.mem_erase_of_ne hEq).mpr hK, huv⟩⟩
    have hdeg_h1 := hUdeg h₁ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hdeg_vD := hUdeg v_D (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    set I_vD := Finset.univ.filter (fun i : Fin b_all.length => v_D ≤ b_all[i])
    set I_h1 := Finset.univ.filter (fun i : Fin b_all.length => h₁ ≤ b_all[i])
    set I_UB := I_vD.filter (fun i : Fin b_all.length => ∃ j : Fin (b_all[i] + 1), cB ⟨i, j⟩ ∈ U_B)
    set I_K := I_vD.filter (fun i : Fin b_all.length => cB ⟨i, 0⟩ ∈ K_max)
    have hIh1_sub_IK : I_h1 ⊆ I_K := fun i hi => by
      have hbi : h₁ ≤ b_all[i] := (Finset.mem_filter.mp hi).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, ?_⟩
      by_contra hnot
      have hsub : (Finset.univ : Finset (Fin b_all[i])).image (fun l => cB ⟨i, l.succ⟩) ⊆
          H_h1.neighborFinset (cB ⟨i, 0⟩) := by
        intro w hw; rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
        have hadj : (G \ R).Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) := cB.toHom.map_rel (by
          simp only [starForestL, starForest_adj]
          exact ⟨fun h => by have := congrArg Fin.val (eq_of_heq (Sigma.mk.inj h).2); simp at this,
            trivial, Or.inl rfl⟩)
        rcases hB_cov_h1 _ _ hadj with ⟨hxK, _⟩ | hH
        · exact absurd hxK hnot
        · exact (mem_neighborFinset ..).mpr hH
      have hinj : Function.Injective (fun l : Fin b_all[i] => cB ⟨i, l.succ⟩) := fun l₁ l₂ h => by
        have h2 := eq_of_heq (Sigma.mk.inj (cB.injective h)).2
        exact Fin.ext (by have := congrArg Fin.val h2; simp at this; exact this)
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
          H_h1.card_neighborFinset_eq_degree] at hc
      have hdeg_c : H_h1.degree (cB ⟨i, 0⟩) ≤ h₁ - 1 := hdeg_h1 (cB ⟨i, 0⟩)
      omega
    have hIvD_sub : I_vD ⊆ I_K ∪ I_UB := fun i hi => by
      by_cases hK : cB ⟨i, 0⟩ ∈ K_max
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, hK⟩)
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, ?_⟩)
        by_contra hnoB; push Not at hnoB
        have hbi : v_D ≤ b_all[i] := (Finset.mem_filter.mp hi).2
        have hsub : (Finset.univ : Finset (Fin b_all[i])).image (fun l => cB ⟨i, l.succ⟩) ⊆
            H_vD.neighborFinset (cB ⟨i, 0⟩) := by
          intro w hw; rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
          have hadj : (G \ R).Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) := cB.toHom.map_rel (by
            simp only [starForestL, starForest_adj]
            exact ⟨fun h => by have := congrArg Fin.val (eq_of_heq (Sigma.mk.inj h).2); simp at this,
              trivial, Or.inl rfl⟩)
          rcases hB_cov_vD _ _ hadj with ⟨hxK, _⟩ | huB | hvB | hH
          · exact absurd hxK hK
          · exact absurd huB (hnoB 0)
          · exact absurd hvB (hnoB l.succ)
          · exact (mem_neighborFinset ..).mpr hH
        have hinj : Function.Injective (fun l : Fin b_all[i] => cB ⟨i, l.succ⟩) := fun l₁ l₂ h => by
          have h2 := eq_of_heq (Sigma.mk.inj (cB.injective h)).2
          exact Fin.ext (by have := congrArg Fin.val h2; simp at this; exact this)
        have hc := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
            H_vD.card_neighborFinset_eq_degree] at hc
        have hdeg_c : H_vD.degree (cB ⟨i, 0⟩) ≤ v_D - 1 := hdeg_vD (cB ⟨i, 0⟩)
        omega
    have hIUB_le : I_UB.card ≤ U_B.card := by
      choose fj hfj using fun (i : {i // i ∈ I_UB}) => (Finset.mem_filter.mp i.2).2
      have hinj : Function.Injective (fun i : {i // i ∈ I_UB} => cB ⟨i.1, fj i⟩) := fun _ _ h =>
        Subtype.ext (congrArg Sigma.fst (cB.injective h))
      calc I_UB.card = Fintype.card {i // i ∈ I_UB} := (Fintype.card_coe _).symm
        _ = (Finset.univ.image (fun i : {i // i ∈ I_UB} => cB ⟨i.1, fj i⟩)).card := by
            rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
        _ ≤ U_B.card := Finset.card_le_card fun _ hv => by
            rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩; exact hfj i
    have hIK_card : countGe b_all v_D - U_B.card ≤ I_K.card := by
      have hc1 := Finset.card_le_card hIvD_sub
      have hc2 := Finset.card_union_le I_K I_UB
      rw [← countGe_eq_card_fin b_all v_D] at hc1
      omega
    -- Vertex budget on `I_K`: `∑_{i ∈ I_K} (b_all[i] + 1) ≤ K_max.card + bdryDef G D K_max`:
    let V_in (i : Fin b_all.length) : Finset (Fin N) :=
      (Finset.univ.image (fun j : Fin (b_all[i] + 1) => cB ⟨i, j⟩)).filter (· ∈ K_max)
    let V_out (i : Fin b_all.length) : Finset (Fin N) :=
      (Finset.univ.image (fun j : Fin (b_all[i] + 1) => cB ⟨i, j⟩)).filter (· ∉ K_max)
    have hcard_i : ∀ i : Fin b_all.length, (V_in i).card + (V_out i).card = b_all[i] + 1 := fun i => by
      have h1 := Finset.card_filter_add_card_filter_not
        (s := Finset.univ.image (fun j : Fin (b_all[i] + 1) => cB ⟨i, j⟩)) (p := (· ∈ K_max))
      have hinj : Function.Injective (fun j : Fin (b_all[i] + 1) => cB ⟨i, j⟩) := fun j₁ j₂ h => by
        have h2 := eq_of_heq (Sigma.mk.inj (cB.injective h)).2
        exact Fin.ext (by have := congrArg Fin.val h2; exact this)
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at h1
      exact h1
    have hdisj_in : (I_K : Set (Fin b_all.length)).PairwiseDisjoint V_in := fun i₁ _ i₂ _ hne => by
      change Disjoint (V_in i₁) (V_in i₂)
      rw [Finset.disjoint_left]; intro v hv1 hv2
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hv1).1 with ⟨j₁, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hv2).1 with ⟨j₂, _, heq⟩
      exact hne (congrArg Sigma.fst (cB.injective heq)).symm
    have hsum_in : ∑ i ∈ I_K, (V_in i).card ≤ K_max.card := by
      rw [← Finset.card_biUnion hdisj_in]
      exact Finset.card_le_card fun v hv => by
        rcases Finset.mem_biUnion.mp hv with ⟨i, _, hvi⟩
        exact (Finset.mem_filter.mp hvi).2
    have hsum_out : ∑ i ∈ I_K, (V_out i).card ≤ bdryDef G D K_max := by
      have hbdry_eq : bdryDef G D K_max = ∑ v ∈ K_max, (G.neighborFinset v \ K_max).card := by
        unfold bdryDef
        refine Finset.sum_congr rfl fun v hv => ?_
        have hdegD := (hcomp K_max hKm).hdeg_G v hv
        have hsplit : (G.neighborFinset v ∩ K_max).card + (G.neighborFinset v \ K_max).card =
            (G.neighborFinset v).card := by
          rw [add_comm]; exact Finset.card_sdiff_add_card_inter _ _
        have hdegIn : degIn G K_max v = (G.neighborFinset v ∩ K_max).card := by
          unfold degIn; congr 1; ext u; simp [mem_neighborFinset, and_comm]
        rw [G.card_neighborFinset_eq_degree, hdegD] at hsplit; omega
      rw [hbdry_eq]
      have hcen_inj : Function.Injective (fun i : Fin b_all.length => cB ⟨i, 0⟩) := fun i₁ i₂ h =>
        congrArg Sigma.fst (cB.injective h)
      calc ∑ i ∈ I_K, (V_out i).card
          ≤ ∑ i ∈ I_K, (G.neighborFinset (cB ⟨i, 0⟩) \ K_max).card := by
            refine Finset.sum_le_sum fun i hi => Finset.card_le_card fun w hw => ?_
            have hw_f := Finset.mem_filter.mp hw
            rcases Finset.mem_image.mp hw_f.1 with ⟨j, _, rfl⟩
            refine Finset.mem_sdiff.mpr ⟨(mem_neighborFinset ..).mpr ?_, hw_f.2⟩
            have hj0 : j ≠ 0 := fun h0 => hw_f.2 (h0 ▸ (Finset.mem_filter.mp hi).2)
            exact (cB.toHom.map_rel (by
              simp only [starForestL, starForest_adj]
              exact ⟨fun h => hj0 (eq_of_heq (Sigma.mk.inj h).2).symm, trivial, Or.inl rfl⟩)).1
        _ = ∑ v ∈ I_K.image (fun i => cB ⟨i, 0⟩), (G.neighborFinset v \ K_max).card :=
            (Finset.sum_image (f := fun v => (G.neighborFinset v \ K_max).card)
              fun i₁ _ i₂ _ h => hcen_inj h).symm
        _ ≤ ∑ v ∈ K_max, (G.neighborFinset v \ K_max).card :=
            Finset.sum_le_sum_of_subset fun v hv => by
              rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩; exact (Finset.mem_filter.mp hi).2
    have hsum_vtx : ∑ i ∈ I_K, (b_all[i] + 1) ≤ K_max.card + bdryDef G D K_max := by
      have htot : ∑ i ∈ I_K, (b_all[i] + 1) = (∑ i ∈ I_K, (V_in i).card) + ∑ i ∈ I_K, (V_out i).card := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => (hcard_i i).symm
      omega
    -- Finally bound `(v_D + 1) * I_K.card + ∑ h ∈ I_u1, countGe b_all h ≤ ∑ i ∈ I_K, (b_all[i] + 1)`:
    have hsum_Iu1 : ∑ h ∈ I_u1, countGe b_all h =
        ∑ i ∈ I_K, (I_u1.filter (fun h => h ≤ b_all[i])).card := by
      simp_rw [countGe_eq_card_fin, Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Finset.sum_comm]
      have hsub_u : I_K ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub_u]
      intro i _ hnotK
      refine Finset.sum_eq_zero fun h hh => ?_
      by_cases hle : h ≤ b_all[i]
      · exfalso
        have hh1_le : h₁ ≤ h := Finset.min'_le I_u1 h hh
        exact hnotK (hIh1_sub_IK (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans hh1_le hle⟩))
      · rw [if_neg hle]
    have hle_vtx : (v_D + 1) * I_K.card + ∑ h ∈ I_u1, countGe b_all h ≤
        ∑ i ∈ I_K, (b_all[i] + 1) := by
      rw [hsum_Iu1]
      have h1 : (v_D + 1) * I_K.card = ∑ _i ∈ I_K, (v_D + 1) := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
      rw [h1, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i hi => ?_
      have hbi : v_D ≤ b_all[i] := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
      have hsub : I_u1.filter (fun h => h ≤ b_all[i]) ⊆ Finset.Icc (v_D + 1) b_all[i] := fun h hh => by
        have hf := Finset.mem_filter.mp hh
        have hh1_le := Finset.min'_le I_u1 h hf.1
        exact Finset.mem_Icc.mpr ⟨by omega, hf.2⟩
      have hc := Finset.card_le_card hsub
      rw [Nat.card_Icc] at hc
      omega
    have hmul_le : (v_D + 1) * (countGe b_all v_D - U_B.card) ≤ (v_D + 1) * I_K.card :=
      Nat.mul_le_mul_left (v_D + 1) hIK_card
    rw [← hUB_card]
    exact le_trans (Nat.add_le_add_right hmul_le _) (le_trans hle_vtx hsum_vtx)

end Erdos561

