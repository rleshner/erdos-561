module

public import Erdos561.Gap3.Leaf3.Gap3Leaf3MinKD5
public import Erdos561.Gap3.Leaf3.Gap3SingletonSmallRedCertificate
public import Erdos561.Gap3.Leaf3.Gap3SingletonLargeRedTransition
public import Erdos561.Gap3.Leaf3.Gap3WidthOneComponentExtraction
public import Erdos561.Gap2.CaseII

public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

private lemma singleton_of_erase_ef_eq_zero {N D : ℕ} (hD : 2 ≤ D) {G : SimpleGraph (Fin N)}
    {Ks_min : List (Finset (Fin N))} (hnd : Ks_min.Nodup) (hne : Ks_min ≠ [])
    (hcomp : ∀ K ∈ Ks_min, OddDegDComp G D K)
    (her0 : ∀ K ∈ Ks_min, ((Ks_min.erase K).map (fun K' => (D - bdryDef G D K') / 2)).sum ≤ 0) :
    ∃ K_star, Ks_min = [K_star] := by
  cases Ks_min with
  | nil => exact absurd rfl hne
  | cons K_star L =>
    cases L with
    | nil => exact ⟨K_star, rfl⟩
    | cons K₂ L' =>
      exfalso
      have hne_K : K₂ ≠ K_star := fun h => (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self ..)
      have hK₂_er : K₂ ∈ (K_star :: K₂ :: L').erase K_star :=
        (List.mem_erase_of_ne hne_K).mpr (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have hb₂ := (hcomp K₂ (List.mem_cons_of_mem _ (List.mem_cons_self ..))).hb_le
      have hef_pos : 1 ≤ (D - bdryDef G D K₂) / 2 := by omega
      have hle_sum : (D - bdryDef G D K₂) / 2 ≤
          (((K_star :: K₂ :: L').erase K_star).map (fun K' => (D - bdryDef G D K') / 2)).sum :=
        List.le_sum_of_mem (List.mem_map_of_mem hK₂_er)
      have h0 := her0 K_star (List.mem_cons_self ..)
      omega

private lemma close_w1_single_K_bdry0
    {N D : ℕ} (hD : 5 ≤ D) {G : SimpleGraph (Fin N)} (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S 0)) (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hnu : matchingNum G ≤ lenFam (shiftFam n m d S 0) - 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    (a_top b_top : List ℕ) (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    (hW_eq1 : layerW (shiftFam n m d S 0) (D + 1) = 1)
    (K_star X_min : Finset (Fin N)) (hK : OddDegDComp G D K_star)
    (hb0 : bdryDef G D K_star = 0)
    (hdegH : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G [K_star]) X_min).degree v ≤ D - 1)
    (he_del_min : G.edgeSet.ncard = D * ((K_star.card - 1) / 2) +
      (D - bdryDef G D K_star) / 2 + (delIntEdgesList G [K_star]).edgeSet.ncard)
    (he_X_min : D * X_min.card + (deleteVertsEdges (delIntEdgesList G [K_star]) X_min).edgeSet.ncard ≤
      (delIntEdgesList G [K_star]).edgeSet.ncard)
    (h1_untrap : layerW (shiftFam n m d S 0) 1 ≤ (K_star.card / 2 + X_min.card) +
      layerW (shiftFam n m (d + (K_star.card / 2 + X_min.card))
        (finsetAdd S (achievableSet [K_star] X_min)) 0) 1)
    (hT_ne : ∃ h ∈ Finset.Icc 1 D,
      (K_star.card / 2 + X_min.card) +
        layerW (shiftFam n m (d + (K_star.card / 2 + X_min.card))
          (finsetAdd S (achievableSet [K_star] X_min)) 0) h <
        layerW (shiftFam n m d S 0) h) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  have hD6 : 6 ≤ D := by have hpar := hK.hb_par; rw [hb0, Nat.sub_zero] at hpar; omega
  have hw_eq : (K_star.card - 1) / 2 = K_star.card / 2 := by have := oddDegDComp_card_eq hK; omega
  have hF_val : IsValidFam (shiftFam n m d S 0) := isValidFam_shiftFam hn hm d S 0
  have ha_v : IsValidSeq a_top := (hF_val _ hmem).1
  have hb_v : IsValidSeq b_top := (hF_val _ hmem).2
  let c2 : CaseIICtx :=
    { N := N, D := D, L_bound := targetLFam (shiftFam n m d S 0), α := D - 2, β := 2, need := 1,
      hD5 := hD, hα3 := by omega, hβ2 := le_rfl, hsum := by omega,
      G := G, hdegG := hdeg, n := n, m := m, hn := hn, hm := hm, d := d, k := 0,
      S := S, hS := hS, hG := hG, hIH := hIH,
      Ks := [K_star], hnd := List.nodup_singleton _, hdisj := List.pairwise_singleton ..,
      hne := List.cons_ne_nil _ _,
      hcomp := fun K hKm => by
        rw [List.mem_singleton] at hKm; subst hKm
        exact { toOddDegDComp := hK, hab_lt := by rw [hb0]; omega },
      X := X_min, hdegH := hdegH,
      he_tot := by
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        rw [← hw_eq]
        have hmul : D * ((K_star.card - 1) / 2 + X_min.card) =
            D * ((K_star.card - 1) / 2) + D * X_min.card := Nat.mul_add ..
        omega,
      hF'_lt := by
        have hlt := targetLFam_shiftFam_extract_lt (D := D) (by omega) hn hm hS hell
          (Ks_sub := [K_star]) (List.nodup_singleton _)
          (fun K hKm => by rw [List.mem_singleton] at hKm; subst hKm; exact hK)
          (X := X_min) (by
            have := hK.hge
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
            omega)
        simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hw_eq] using hlt,
      hFsub_lt := fun F_sub hFs hle hArr =>
        targetLFam_lt_of_deg_lt_ell (by omega) hdegH hF_val hFs hArr hell hle,
      hneed_bdry := by simp [hb0],
      hWD1 := by
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hb0,
          max_eq_left (Nat.zero_le 1)]
        exact le_of_eq hW_eq1,
      h1_untrapped := by
        simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] using h1_untrap,
      hT_ne := by
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        rcases hT_ne with ⟨h, hhI, hhlt⟩
        have hh1 := (Finset.mem_Icc.mp hhI).1
        have hhD := (Finset.mem_Icc.mp hhI).2
        have hne1 : h ≠ 1 := fun heq => by subst heq; omega
        exact ⟨h, mem_trappedLayers_iff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hhD⟩, hhlt⟩⟩ }
  have htop : CaseIITopData c2 :=
    { hk0 := rfl, hell := hell, hnu := hnu, hL_eq := rfl,
      hneed_eq := hW_eq1.symm,
      hb_pos_Ks2 := fun h => by
        simp only [c2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hb0] at h; omega,
      hbdry_bonus := fun K hK => by
        have hEq : K = K_star := List.mem_singleton.mp hK
        rw [hEq, hb0]
        exact Nat.zero_le _,
      hbdry3 := fun K hKm => by
        have hEq : K = K_star := List.mem_singleton.mp hKm
        rw [hEq, hb0]; omega,
      hbdry7 := fun K hKm _ => by
        have hEq : K = K_star := List.mem_singleton.mp hKm
        rw [hEq, hb0]; omega,
      hfive_pair := fun _ three _ => by simp [c2] at three,
      hneed_count := fun _ _ => Or.inl (by simp [c2]),
      hneed_omit := fun _ _ two => by simp [c2] at two,
      hsum_bd := by
        dsimp only [CaseIICtx.E_const, c2]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
          List.length_nil, hb0, max_eq_left (Nat.zero_le 1), Nat.sub_zero, add_zero]
        omega,
      hex_top := by
        refine ⟨a_top, b_top, hmem, ?_, ?_, ?_, ?_⟩
        · change 2 ≤ a_top[0]'(isValidSeq_length_pos ha_v); rw [haD]; omega
        · change 2 ≤ b_top[0]'(isValidSeq_length_pos hb_v); rw [hb2]
        · change a_top[0]'(isValidSeq_length_pos ha_v) + b_top[0]'(isValidSeq_length_pos hb_v) = D + 2
          rw [haD, hb2]
        · change 1 ≤ tauAB G (a_top[0]'(isValidSeq_length_pos ha_v) - 1)
            (b_top[0]'(isValidSeq_length_pos hb_v) - 1)
          rw [haD, hb2]
          have hcaD : 1 ≤ countGe a_top D :=
            (getElem_ge_iff_lt_countGe ha_v.2.2 (isValidSeq_length_pos ha_v) D).mp (le_of_eq haD.symm)
          have hcb2 : 1 ≤ countGe b_top 2 :=
            (getElem_ge_iff_lt_countGe hb_v.2.2 (isValidSeq_length_pos hb_v) 2).mp (le_of_eq hb2.symm)
          have htau := tauAB_ge_of_arrows (hG _ hmem) (by omega : 1 ≤ D) (by omega : 1 ≤ 2) hcaD hcb2
          dsimp only at htau; omega }
  have hgoal := gap2_caseII_close c2 htop
  change (∑ h ∈ Finset.Icc 1 D, layerW (shiftFam n m d S 0) h) + 1 ≤ G.edgeSet.ncard at hgoal
  have hLF_sum : targetLFam (shiftFam n m d S 0) =
      (∑ h ∈ Finset.Icc 1 D, layerW (shiftFam n m d S 0) h) + layerW (shiftFam n m d S 0) (D + 1) := by
    rw [targetLFam_eq_sum_layerW_D hF_val hell,
        show Finset.Icc 1 (D + 1) = insert (D + 1) (Finset.Icc 1 D) by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), add_comm]
  linarith only [hgoal, hLF_sum, hW_eq1]

section

variable
    {N D : ℕ} (_hD : 5 ≤ D) {G : SimpleGraph (Fin N)} (_hdeg : ∀ v : Fin N, G.degree v ≤ D)
    {n m : List ℕ} (_hn : IsValidSeq n) (_hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (_hS : ∀ x ∈ S, x ≤ d)
    (_hG : ArrowsFam G (shiftFam n m d S 0)) (_hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (_hnu : matchingNum G ≤ lenFam (shiftFam n m d S 0) - 1)
    (_hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    (a_top b_top : List ℕ) (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (_haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam _hn _hm d S 0 _ hmem).1) = D)
    (_hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam _hn _hm d S 0 _ hmem).2) = 2)
    (_hW_eq1 : layerW (shiftFam n m d S 0) (D + 1) = 1)
    (_hChit : ∃ h ∈ Finset.Icc 3 D,
      max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1) + countGe b_top 2 - 1) <
      layerW (shiftFam n m d S 0) h)
    (K_star X_min : Finset (Fin N)) (_hK : OddDegDComp G D K_star)
    (_hnuK_star : matchingNum (inducedOn G K_star) = (K_star.card - 1) / 2)
    (_hb_pos : 1 ≤ bdryDef G D K_star)
    (_hr_pos : 1 ≤ X_min.card)
    (_hr_lt_w : X_min.card + 2 ≤ K_star.card / 2)
    (_hdegH : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G [K_star]) X_min).degree v ≤ D - 1)
    (_hX_deg : ∀ v ∈ X_min, D ≤ (delIntEdgesList G [K_star]).degree v)
    (_he_del_min : G.edgeSet.ncard = D * ((K_star.card - 1) / 2) +
      (D - bdryDef G D K_star) / 2 + (delIntEdgesList G [K_star]).edgeSet.ncard)
    (_he_X_min : D * X_min.card + (deleteVertsEdges (delIntEdgesList G [K_star]) X_min).edgeSet.ncard ≤
      (delIntEdgesList G [K_star]).edgeSet.ncard)
    (_h1_hit_min : ∃ y ∈ achievableSet [K_star] X_min, y < a_top.length ∧
      (K_star.card / 2 + X_min.card) - y < b_top.length)
    (_hT_ne : ∃ h ∈ Finset.Icc 2 D,
      (K_star.card / 2 + X_min.card) +
        layerW (shiftFam n m (d + (K_star.card / 2 + X_min.card))
          (finsetAdd S (achievableSet [K_star] X_min)) 0) h <
        layerW (shiftFam n m d S 0) h)

include _hD _hdeg _hn _hm _hS _hG _hell _hnu _hIH hmem _haD _hb2 _hW_eq1 _hChit
  _hK _hnuK_star _hb_pos _hr_pos _hr_lt_w _hdegH _hX_deg _he_del_min _he_X_min _h1_hit_min _hT_ne

omit _hb_pos _hr_lt_w _hX_deg _h1_hit_min _hT_ne in
/-- At width one, the singleton shift pays for a red count up to its size. -/
theorem gap3_leaf3_w1_posBdry_small_red
    (hsmall : countGe a_top 2 ≤ K_star.card / 2 + X_min.card) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  have hw : (K_star.card - 1) / 2 = K_star.card / 2 := by
    have := oddDegDComp_card_eq _hK
    omega
  have hcredit : layerW (shiftFam n m d S 0) (D + 1) ≤ (D - bdryDef G D K_star) / 2 := by
    have := _hK.hb_le
    omega
  refine singleton_small_red_independent_certificate (by omega) _hdeg _hn _hm _hS _hG _hell
    _hnu _hIH a_top b_top hmem _haD _hb2 K_star X_min _hK (by rwa [← hw]) _hdegH ?_
    hcredit _hW_eq1.le hsmall ?_ _hr_pos
  · rw [Nat.mul_add, ← hw, _he_del_min]
    change D * ((K_star.card - 1) / 2) + D * X_min.card + (D - bdryDef G D K_star) / 2 +
      (deleteVertsEdges (delIntEdgesList G [K_star]) X_min).edgeSet.ncard ≤ _
    omega
  · obtain ⟨h, hh, hhit⟩ := _hChit
    have hb := (isValidFam_shiftFam _hn _hm d S 0 _ hmem).2
    have hblue : 1 ≤ countGe b_top 2 :=
      (getElem_ge_iff_lt_countGe hb.2.2 (isValidSeq_length_pos hb) 2).mp _hb2.ge
    refine ⟨h, hh, lt_of_le_of_lt (max_le_max_left _ ?_) hhit⟩
    omega

omit _hK _hnuK_star _hb_pos _hr_pos _hr_lt_w _hdegH _hX_deg _he_del_min _he_X_min
    _h1_hit_min _hT_ne in
/-- A component large enough to absorb every red 2-star gives a small-red extraction.
A full-degree vertex in the other component makes the vertex extraction nonempty. -/
private theorem w1_close_large_component
    {K L : Finset (Fin N)} (hk : OddDegDComp G D K) (hl : OddDegDComp G D L)
    (hkl : Disjoint K L) (hmatch : matchingNum (inducedOn G K) = (K.card - 1) / 2)
    (hbig : countGe a_top 2 ≤ K.card / 2) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  obtain ⟨X, hdegX, _, heX⟩ := greedy_deg_extract (delIntEdges G K) D (by omega)
  have hX : 0 < X.card := by
    by_contra! hempty
    have hem : X = ∅ := card_eq_zero.mp (by omega)
    rw [hem, deleteVertsEdges_empty] at hdegX
    obtain ⟨v, hv⟩ := card_pos.mp (show 0 < L.card by have := hl.hge; omega)
    have hvK : v ∉ K := fun hm => (Finset.disjoint_left.mp hkl hm hv)
    have hN : G.neighborFinset v ⊆ (delIntEdges G K).neighborFinset v := by
      intro u hu
      exact (mem_neighborFinset ..).mpr ⟨(mem_neighborFinset ..).mp hu, fun h => hvK h.1⟩
    have hC := Finset.card_le_card hN
    rw [G.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree, hl.hdeg_G v hv] at hC
    have := hdegX v
    omega
  have hw : (K.card - 1) / 2 = K.card / 2 := by have := oddDegDComp_card_eq hk; omega
  have hsum := delIntEdges_edges G K
  rw [oddDegDComp_edges hk, hw] at hsum
  refine singleton_small_red_independent_certificate (by omega) _hdeg _hn _hm _hS _hG _hell
    _hnu _hIH a_top b_top hmem _haD _hb2 K X hk (hmatch.trans hw) hdegX ?_ ?_ _hW_eq1.le
    (by omega) ?_ hX
  · rw [Nat.mul_add]; omega
  · have := hk.hb_le; omega
  · obtain ⟨h, hh, hu⟩ := _hChit
    have hb := (isValidFam_shiftFam _hn _hm d S 0 _ hmem).2
    have hc : 1 ≤ countGe b_top 2 :=
      (getElem_ge_iff_lt_countGe hb.2.2 (isValidSeq_length_pos hb) 2).mp _hb2.ge
    exact ⟨h, hh, lt_of_le_of_lt (max_le_max_left _ (by omega)) hu⟩

omit _hnuK_star _hb_pos _hr_pos _hr_lt_w _hX_deg _h1_hit_min _hT_ne in
/-- The original two disjoint components suffice even when minimization retained only
one. Choose the component extraction after locating the mixed row. -/
theorem gap3_leaf3_w1_large_red_of_two_components
    (hlarge_red : K_star.card / 2 + X_min.card < countGe a_top 2)
    {K L : Finset (Fin N)} (hk : OddDegDComp G D K) (hl : OddDegDComp G D L)
    (hkl : Disjoint K L)
    (hnK : matchingNum (inducedOn G K) = (K.card - 1) / 2)
    (hnL : matchingNum (inducedOn G L) = (L.card - 1) / 2) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  by_cases hbigK : countGe a_top 2 ≤ K.card / 2
  · exact w1_close_large_component _hD _hdeg _hn _hm _hS _hG _hell _hnu _hIH
      a_top b_top hmem _haD _hb2 _hW_eq1 _hChit hk hl hkl hnK hbigK
  by_cases hbigL : countGe a_top 2 ≤ L.card / 2
  · exact w1_close_large_component _hD _hdeg _hn _hm _hS _hG _hell _hnu _hIH
      a_top b_top hmem _haD _hb2 _hW_eq1 _hChit hl hk hkl.symm hnL hbigL
  let H := deleteVertsEdges (delIntEdges G K_star) X_min
  obtain ⟨U, hUD, _, _, hdegU, heU, _⟩ := greedy_peel_downwards_lovasz_exact H
    (h_min := 3) (d_hi := D - 1) le_rfl (by omega) _hdegH
  rw [show D - 1 + 1 = D by omega] at hUD hdegU heU
  rcases w1_large_red_transition _hD _hdeg _hn _hm _hS _hG _hell _hnu a_top b_top hmem
    _haD _hb2 _hW_eq1 _hChit K_star X_min _hK _hdegH _he_del_min _he_X_min hlarge_red
    U hUD hdegU (heU 3 (mem_Icc.mpr ⟨le_rfl, by omega⟩)) with hgoal | hremaining
  · exact hgoal
  · obtain ⟨x₀, hx₀, hax, hbx, g, hg, _, _, _, htrans⟩ := hremaining
    have hf := isValidFam_shiftFam _hn _hm d S 0 _ hmem
    have ht := sub2_t_le_Delta (G := G) (K_star := K_star) (X := X_min) _hdegH hf.1 hf.2 _haD (_hG _ hmem)
    obtain ⟨x, _, _, hmix, hlen, hp, hq, hwg, hlo, hhi, hlast⟩ :=
      w1_transition_rows (by omega) _hdeg _hn _hm _hS hx₀ hax hbx hmem _haD _hb2
        _hW_eq1 _hG _hnu ht hlarge_red (mem_Icc.mp hg).1 htrans
    have close {C E : Finset (Fin N)} (hc : OddDegDComp G D C) (he : OddDegDComp G D E)
        (hce : Disjoint C E) (hord : C.card / 2 ≤ E.card / 2)
        (hsum : C.card / 2 + E.card / 2 < (n.drop x).length) :=
      w1_two_component_frontier_close (by omega : 3 ≤ D) _hn _hm _hS _hG _hell _hIH _hW_eq1
        hmem hmix hc he hce hord hsum (mem_Icc.mp hg).1 (mem_Icc.mp hg).2 hp hq hwg.le
        (fun j hj => ⟨(hlo j hj).1, (hlo j hj).2.le⟩)
        (fun j hj => ⟨(hhi j hj).1, (hhi j hj).2.2.le, (hhi j hj).2.1⟩)
        (fun h => (hlast h).le)
    rcases le_total (K.card / 2) (L.card / 2) with h | h
    · exact close hk hl hkl h (by omega)
    · exact close hl hk hkl.symm h (by omega)

end

theorem gap3_leaf3_chit_w1_close
    {N D : ℕ} (hD : 5 ≤ D) {G : SimpleGraph (Fin N)} (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S 0)) (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hnu : matchingNum G ≤ lenFam (shiftFam n m d S 0) - 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    (a_top b_top : List ℕ) (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    (hW_le1 : layerW (shiftFam n m d S 0) (D + 1) ≤ 1)
    (hChit : ∃ h ∈ Finset.Icc 3 D,
      max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1) + countGe b_top 2 - 1) <
      layerW (shiftFam n m d S 0) h)
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint) (hK2 : 2 ≤ Ks.length)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (hnuK : ∀ K ∈ Ks, matchingNum (inducedOn G K) = (K.card - 1) / 2)
    (hWtop_2e : D * layerW (shiftFam n m d S 0) (D + 1) ≤
      2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  have hF_val := isValidFam_shiftFam hn hm d S 0
  have ha_v : IsValidSeq a_top := (hF_val _ hmem).1
  have hb_v : IsValidSeq b_top := (hF_val _ hmem).2
  have hcaD : 1 ≤ countGe a_top D :=
    (getElem_ge_iff_lt_countGe ha_v.2.2 (isValidSeq_length_pos ha_v) D).mp (le_of_eq haD.symm)
  have hcb2 : 1 ≤ countGe b_top 2 :=
    (getElem_ge_iff_lt_countGe hb_v.2.2 (isValidSeq_length_pos hb_v) 2).mp (le_of_eq hb2.symm)
  have hWtop_ge := (shiftFam_layerW_upper_k0 (by omega : 3 ≤ D) hn hm hS hmem haD hb2).2.2.2
  have hW1 : 1 ≤ layerW (shiftFam n m d S 0) (D + 1) := by omega
  have hW_eq1 : layerW (shiftFam n m d S 0) (D + 1) = 1 := by omega
  refine chit_reduce_to_Ks_min (by omega) hn hm hS hG hell hIH Ks hnd hdisj hK2 hcomp hW1 hWtop_2e ?_
  intro Ks_min X_min hsub_min hnd_min hdisj_min hne_min _hlen_lt hW_le_min her_min hr_ge
    hdegH _hX_deg he_X_min he_del_min _hnot_shift _hT_ne
  have hcomp_min : ∀ K ∈ Ks_min, OddDegDComp G D K := fun K hK => hcomp K (hsub_min.subset hK)
  have hnuK_min : ∀ K ∈ Ks_min, matchingNum (inducedOn G K) = (K.card - 1) / 2 :=
    fun K hK => hnuK K (hsub_min.subset hK)
  by_cases h1_hit_min : ∃ y ∈ achievableSet Ks_min X_min, y < a_top.length ∧
      ((Ks_min.map (fun K => (K.card - 1) / 2)).sum + X_min.card) - y < b_top.length
  · have her0 : ∀ K ∈ Ks_min, ((Ks_min.erase K).map (fun K' => (D - bdryDef G D K') / 2)).sum ≤ 0 := by
      intro K hK; have := her_min K hK; omega
    obtain ⟨K_star, rfl⟩ := singleton_of_erase_ef_eq_zero (by omega) hnd_min hne_min hcomp_min her0
    have hK : OddDegDComp G D K_star := hcomp_min K_star (List.mem_singleton_self _)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at he_del_min
    have hr_pos : 1 ≤ X_min.card := by simp only [List.length_singleton] at hr_ge; omega
    by_cases hsmall : countGe a_top 2 ≤ K_star.card / 2 + X_min.card
    · exact gap3_leaf3_w1_posBdry_small_red hD hdeg hn hm hS hG hell hnu hIH
        a_top b_top hmem haD hb2 hW_eq1 hChit K_star X_min hK
        (hnuK_min K_star (List.mem_singleton_self _)) hr_pos hdegH he_del_min he_X_min hsmall
    · have hpairs : ∃ A ∈ Ks, ∃ B ∈ Ks, Disjoint A B := by
        match Ks with
        | A :: B :: tail =>
          exact ⟨A, by simp, B, by simp, (List.pairwise_cons.mp hdisj).1 _ (by simp)⟩
        | [] | [_] => simp_all
      obtain ⟨A, hA, B, hB, hd⟩ := hpairs
      exact gap3_leaf3_w1_large_red_of_two_components hD hdeg hn hm hS hG hell hnu hIH
        a_top b_top hmem haD hb2 hW_eq1 hChit K_star X_min hK hdegH he_del_min he_X_min
        (by omega) (hcomp A hA) (hcomp B hB) hd (hnuK A hA) (hnuK B hB)
  · push Not at h1_hit_min
    exact gap3_leaf3_minK_case1_close (by omega) hn hm hS hG hell hnu a_top b_top hmem haD hb2
      hChit Ks hnd hWtop_2e Ks_min X_min hsub_min hnd_min hdisj_min hcomp_min hnuK_min
      hW_le_min hr_ge he_del_min he_X_min (fun y hy hya hyb => not_lt_of_ge (h1_hit_min y hy hya) hyb)

end Erdos561
