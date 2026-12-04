module

public import Erdos561.Gap2.Arith.Gap2CaseIIFitBdryArith2
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryBoth
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryPack
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdrySymm

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-! ### 1. First and upper layer bounds -/

lemma fitBdry_W1_le_add_Z_eH0 (ctx : CaseIICtx) (Z : Finset (Fin ctx.N)) :
    layerW ctx.F 1 ≤ ctx.Δ + Z.card + (deleteVertsEdges ctx.H Z).edgeSet.ncard := by
  have hW1_le : layerW ctx.F 1 ≤ ctx.Δ + layerW ctx.F' 1 := ctx.h1_untrapped
  have h1 := layerW_shiftFam_drop_card_le (k := ctx.k) ctx.hn ctx.hm ctx.hS' le_rfl Z.card
  have hH₀_arr : ArrowsFam (deleteVertsEdges ctx.H Z) (shiftFam ctx.n ctx.m (ctx.d + ctx.Δ + Z.card)
      (finsetAdd ctx.S' (Finset.range (Z.card + 1))) ctx.k) :=
    arrowsFam_shiftFam_deleteVertsEdges ctx.hn ctx.hm ctx.hS' ctx.hH_arr Z
  have hS₀ : ∀ x ∈ finsetAdd ctx.S' (Finset.range (Z.card + 1)), x ≤ ctx.d + ctx.Δ + Z.card := by
    intro x hx; rcases mem_finsetAdd_iff.mp hx with ⟨u, hu, v, hv, rfl⟩
    have := ctx.hS' u hu; have := Finset.mem_range.mp hv; omega
  have hL₀ : targetLFam (shiftFam ctx.n ctx.m (ctx.d + ctx.Δ + Z.card)
      (finsetAdd ctx.S' (Finset.range (Z.card + 1))) ctx.k) < ctx.L_bound :=
    lt_of_le_of_lt (targetLFam_shiftFam_full_shift_le ctx.hn ctx.hm ctx.hS' Z.card) ctx.hF'_lt
  have hIH₀ := le_trans (sum_layerW_Icc_le_targetLFam
    (isValidFam_shiftFam ctx.hn ctx.hm _ _ ctx.k) 1) (ctx.hIH le_rfl ctx.hn ctx.hm hS₀ hH₀_arr hL₀)
  have h11 : Finset.Icc 1 1 = {1} := by decide
  rw [h11, Finset.sum_singleton] at hIH₀
  change layerW ctx.F' 1 ≤ _ at h1; omega

/-- Antitone weighted-sum helper: for antitone `f` on `Icc 2 D` (`5 ≤ D`),
`(D/2 + 1) * ∑_{2..D/2} f + (D/2 - 1) * ∑_{D/2+1..D} f ≤ (D/2 - 1) * (3 * f 2 + ∑_{3..D} f)`. -/
lemma antitone_pack_weight_le {D : ℕ} (hD5 : 5 ≤ D) (f : ℕ → ℕ)
    (hanti : ∀ h₁ h₂, 2 ≤ h₁ → h₁ ≤ h₂ → f h₂ ≤ f h₁) :
    (D / 2 + 1) * (∑ h ∈ Finset.Icc 2 (D / 2), f h) +
      (D / 2 - 1) * (∑ h ∈ Finset.Icc (D / 2 + 1) D, f h) ≤
      (D / 2 - 1) * (3 * f 2 + ∑ h ∈ Finset.Icc 3 D, f h) := by
  set m := D / 2
  have hm2 : 2 ≤ m := by omega
  have hSlo_le : ∑ h ∈ Finset.Icc 2 m, f h ≤ (m - 1) * f 2 := by
    calc ∑ h ∈ Finset.Icc 2 m, f h
        ≤ ∑ _ ∈ Finset.Icc 2 m, f 2 := Finset.sum_le_sum (fun h hh => hanti 2 h le_rfl (Finset.mem_Icc.mp hh).1)
      _ = (m - 1) * f 2 := by
          have hm1 : m + 1 - 2 = m - 1 := by omega
          rw [Finset.sum_const, smul_eq_mul, Nat.card_Icc, hm1]
  have hsplit_2D : ∑ h ∈ Finset.Icc 2 D, f h =
      (∑ h ∈ Finset.Icc 2 m, f h) + ∑ h ∈ Finset.Icc (m + 1) D, f h := by
    have hu : Finset.Icc 2 D = Finset.Icc 2 m ∪ Finset.Icc (m + 1) D := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hd : Disjoint (Finset.Icc 2 m) (Finset.Icc (m + 1) D) := by
      rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hu, Finset.sum_union hd]
  have hsplit_23 : ∑ h ∈ Finset.Icc 2 D, f h = f 2 + ∑ h ∈ Finset.Icc 3 D, f h := by
    have hu : Finset.Icc 2 D = insert 2 (Finset.Icc 3 D) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hu, Finset.sum_insert (by simp)]
  have hm_eq : m + 1 = (m - 1) + 2 := by omega
  calc (m + 1) * (∑ h ∈ Finset.Icc 2 m, f h) + (m - 1) * (∑ h ∈ Finset.Icc (m + 1) D, f h)
      = (m - 1) * ((∑ h ∈ Finset.Icc 2 m, f h) + ∑ h ∈ Finset.Icc (m + 1) D, f h) +
          2 * (∑ h ∈ Finset.Icc 2 m, f h) := by rw [hm_eq]; ring
    _ = (m - 1) * (f 2 + ∑ h ∈ Finset.Icc 3 D, f h) + 2 * (∑ h ∈ Finset.Icc 2 m, f h) := by
          rw [← hsplit_2D, hsplit_23]
    _ ≤ (m - 1) * (f 2 + ∑ h ∈ Finset.Icc 3 D, f h) + 2 * ((m - 1) * f 2) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left 2 hSlo_le) _
    _ = (m - 1) * (3 * f 2 + ∑ h ∈ Finset.Icc 3 D, f h) := by ring

/-! ### 2. Max-cut and packing estimates for fitting lists -/

private lemma disjoint_h_stars_in_H_le_tau_blue_rem {N h : ℕ} (hN : 0 < N) (hh : 2 ≤ h)
    {H G' : SimpleGraph (Fin N)} {b : List ℕ} (cB : (starForestL b).Copy G')
    (J : Finset (Fin b.length)) (hge : ∀ i ∈ J, h ≤ b[i])
    (hinH : ∀ i ∈ J, ∀ j : Fin b[i], H.Adj (cB ⟨i, 0⟩) (cB ⟨i, j.succ⟩)) :
    J.card ≤ tauAB H 0 (h - 1) := by
  obtain ⟨U, ⟨R₀, _, hR₀deg, hB₀deg⟩, hUcard⟩ := exists_min_tauAB H 0 (h - 1)
  have hhit : ∀ i ∈ J, ∃ j : Fin (b[i] + 1), cB ⟨i, j⟩ ∈ U := fun i hi => by
    by_contra hall; push Not at hall
    have hsub : (Finset.univ : Finset (Fin b[i])).image (fun j => cB ⟨i, j.succ⟩) ⊆
        (deleteVertsEdges H U \ R₀).neighborFinset (cB ⟨i, 0⟩) := by
      intro y hy; rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
      rw [mem_neighborFinset]
      refine ⟨⟨hinH i hi j, hall 0, hall j.succ⟩, fun hR => ?_⟩
      have hdeg0 := hR₀deg (cB ⟨i, 0⟩)
      have hpos : 0 < R₀.degree (cB ⟨i, 0⟩) := by
        rw [← R₀.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨_, (mem_neighborFinset ..).mpr hR⟩
      omega
    have hc := Finset.card_le_card hsub
    have hinj_l : Function.Injective (fun j : Fin b[i] => cB ⟨i, j.succ⟩) := fun _ _ heq =>
      Fin.succ_injective _ (eq_of_heq (Sigma.mk.inj (cB.injective heq)).2)
    rw [Finset.card_image_of_injective _ hinj_l,
      Finset.card_univ, Fintype.card_fin, (deleteVertsEdges H U \ R₀).card_neighborFinset_eq_degree] at hc
    have hdegB := hB₀deg (cB ⟨i, 0⟩); have hbi := hge i hi; omega
  exact le_trans (card_stars_hitting_set_le_fb hN cB J U hhit) (le_of_eq hUcard)

/-- Truncated max-cut sum bound on `b' = b.drop (w.W₂ + ctx.X.card)` over `Icc (ctx.D / 2 + 1) M`
for any `(a, b) ∈ ctx.F` and `M ∈ Icc (ctx.D / 2 + 1) (ctx.D - 1)`. -/
lemma fitBdry_maxcut_b'_M_sum_ab {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    {a b : List ℕ} (hmem : (a, b) ∈ ctx.F)
    (hs_pos : 1 ≤ (a.drop w.W₁).length)
    (hs_le : (a.drop w.W₁).length ≤ w.w_star)
    {M : ℕ} (hM_lo : ctx.D / 2 + 1 ≤ M) (hM_hi : M ≤ ctx.D - 1)
    (z : ℕ → ℕ) (htau : ∀ h ∈ Finset.Icc 2 ctx.D, tauAB ctx.H 0 (h - 1) ≤ z h) :
    ∃ B_hi : ℕ, 2 * B_hi ≤ (w.b_star + 1) * w.b_star ∧
      ∑ h ∈ Finset.Icc (ctx.D / 2 + 1) M, countGe (b.drop (w.W₂ + ctx.X.card)) h ≤
        (M - ctx.D / 2) * (w.w_star + 1 - (a.drop w.W₁).length) + B_hi +
          ∑ h ∈ Finset.Icc (ctx.D / 2 + 1) M, z h := by
  have hD5 := ctx.hD5
  have hNpos : 0 < ctx.N := by
    have := w.hK_card; have : w.K_star.card ≤ ctx.N := by simpa using Finset.card_le_univ w.K_star
    omega
  have hb_val : IsValidSeq b := (ctx.hF_val (a, b) hmem).2
  set s := (a.drop w.W₁).length
  set c := w.w_star + 1 - s
  set Ks₂ := (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁
  obtain ⟨A, hA_sub, hA_card, hdeg_same⟩ := exists_maxCut_half_both ctx.G w.K_star
  rw [w.hK_card] at hA_card
  unfold degIn at hdeg_same
  obtain ⟨S, hSA, hS_card⟩ := Finset.exists_subset_card_eq (Nat.min_le_left A.card (s - 1))
  let T₀ := A \ S
  have hT₀_card : T₀.card ≤ c := by
    have := Finset.card_sdiff_add_card_eq_card hSA
    dsimp only [c, T₀]; omega
  let R : SimpleGraph (Fin ctx.N) := {
    Adj := fun u v => ctx.G.Adj u v ∧ (
      (∃ K ∈ w.Ks₁, u ∈ K ∧ v ∈ K) ∨
      (u ∈ S ∧ v ∈ w.K_star \ A) ∨ (v ∈ S ∧ u ∈ w.K_star \ A))
    symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by
      rcases h2 with ⟨K, hK, hu, hv⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · exact Or.inl ⟨K, hK, hv, hu⟩
      · exact Or.inr (Or.inr ⟨h1', h2'⟩)
      · exact Or.inr (Or.inl ⟨h1', h2'⟩)⟩⟩
    loopless := ⟨fun x h => ctx.G.loopless.irrefl x h.1⟩
  }
  obtain ⟨cB⟩ := fitBdry_red_vc_gives_blue_ab w hmem hs_pos (R := R) (fun _ _ h => h.1)
    (U_R := S) (by rw [hS_card]; exact Nat.min_le_right ..)
    (fun _ _ ⟨_, h⟩ => by
      rcases h with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h1))
  let J_K2 := Finset.univ.filter (fun i : Fin b.length =>
    ∃ K ∈ Ks₂, ∃ j : Fin b[i], cB ⟨i, 0⟩ ∈ K ∧ cB ⟨i, j.succ⟩ ∈ K)
  let J_X := Finset.univ.filter (fun i : Fin b.length => ∃ j : Fin (b[i] + 1), cB ⟨i, j⟩ ∈ ctx.X)
  have hJK2 : J_K2.card ≤ w.W₂ := card_stars_using_Ks_le_fb cB Ks₂
  have hJX : J_X.card ≤ ctx.X.card :=
    card_stars_hitting_set_le_fb hNpos cB J_X ctx.X (fun _ hi => (Finset.mem_filter.mp hi).2)
  let B_verts := w.K_star.filter (fun v => 1 ≤ (delIntEdgesList ctx.G ctx.Ks).degree v)
  have hBv_card : B_verts.card ≤ w.b_star := by
    calc B_verts.card = ∑ _v ∈ B_verts, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ ∑ v ∈ B_verts, (delIntEdgesList ctx.G ctx.Ks).degree v :=
          Finset.sum_le_sum (fun v hv => (Finset.mem_filter.mp hv).2)
      _ ≤ ∑ v ∈ w.K_star, (delIntEdgesList ctx.G ctx.Ks).degree v :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset ..)
      _ ≤ w.b_star := w.hbstar_deg
  obtain ⟨hdeg_eq_K, _, _, _⟩ := fitBdry_K_deg_props ctx w.hK
  set I_M := Finset.Icc (ctx.D / 2 + 1) M
  set I_bad := I_M.filter (fun h => 2 * h ≤ ctx.D + w.b_star)
  have hper : ∀ h ∈ I_M,
      countGe (b.drop (w.W₂ + ctx.X.card)) h ≤ c + (if 2 * h ≤ ctx.D + w.b_star then w.b_star else 0) + z h := by
    intro h hh
    have hh_Icc : h ∈ Finset.Icc 2 ctx.D := Finset.mem_Icc.mpr
      ⟨by have := (Finset.mem_Icc.mp hh).1; omega, by have := (Finset.mem_Icc.mp hh).2; omega⟩
    have hh2 : 2 ≤ h := (Finset.mem_Icc.mp hh_Icc).1
    have h2h : ctx.D < 2 * h := by have := (Finset.mem_Icc.mp hh).1; omega
    have htz := htau h hh_Icc
    let J_all := Finset.univ.filter (fun i : Fin b.length => h ≤ b[i])
    let J_good := J_all \ (J_X ∪ J_K2)
    have hJg_ge : countGe (b.drop (w.W₂ + ctx.X.card)) h ≤ J_good.card := by
      have h1 := Finset.card_sdiff_add_card_inter J_all (J_X ∪ J_K2)
      have h2 : (J_all ∩ (J_X ∪ J_K2)).card ≤ (J_X ∪ J_K2).card := Finset.card_le_card Finset.inter_subset_right
      have h3 := Finset.card_union_le J_X J_K2
      have hall : J_all.card = countGe b h := (countGe_eq_card_fin b h).symm
      have hdrop : countGe (b.drop (w.W₂ + ctx.X.card)) h = countGe b h - (w.W₂ + ctx.X.card) :=
        ns_countGe_drop_antitone hb_val.2.2 (w.W₂ + ctx.X.card) h
      dsimp only [J_good]; omega
    let HitSet : Finset (Fin ctx.N) := if 2 * h ≤ ctx.D + w.b_star then T₀ ∪ B_verts else T₀
    let J_T := J_good.filter (fun i => ∃ j : Fin (b[i] + 1), cB ⟨i, j⟩ ∈ HitSet)
    let J_H := J_good \ J_T
    have hJT_card : J_T.card ≤ c + (if 2 * h ≤ ctx.D + w.b_star then w.b_star else 0) := by
      have h1 := card_stars_hitting_set_le_fb hNpos cB J_T HitSet (fun _ hi => (Finset.mem_filter.mp hi).2)
      dsimp only [HitSet] at h1
      split_ifs at h1 ⊢
      · have hu := Finset.card_union_le T₀ B_verts; omega
      · omega
    have hJH_out : ∀ i ∈ J_H, cB ⟨i, 0⟩ ∉ w.K_star := by
      intro i hi h0K
      have hig := (Finset.mem_sdiff.mp hi).1
      have hbi_ge : h ≤ b[i] := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hig).1).2
      have hnotHit : ∀ j : Fin (b[i] + 1), cB ⟨i, j⟩ ∉ HitSet := fun j hj =>
        (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨hig, j, hj⟩)
      have hnotT : ∀ j : Fin (b[i] + 1), cB ⟨i, j⟩ ∉ T₀ := fun j hj => by
        apply hnotHit j; dsimp only [HitSet]; split_ifs
        · exact Finset.mem_union_left _ hj
        · exact hj
      let x := cB ⟨i, 0⟩
      let L := (Finset.univ : Finset (Fin b[i])).image (fun j : Fin b[i] => cB ⟨i, j.succ⟩)
      have hL_card : h ≤ L.card := by
        have hinj : Function.Injective (fun j : Fin b[i] => cB ⟨i, j.succ⟩) := fun _ _ heq =>
          Fin.succ_injective _ (eq_of_heq (Sigma.mk.inj (cB.injective heq)).2)
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
        exact hbi_ge
      have hsame_mem : ∀ j : Fin b[i], cB ⟨i, j.succ⟩ ∈ w.K_star →
          cB ⟨i, j.succ⟩ ∈ (if x ∈ A then A else w.K_star \ A).filter (fun u => ctx.G.Adj x u) := by
        intro j hyK
        have hBadj : (ctx.G \ R).Adj x (cB ⟨i, j.succ⟩) :=
          cB.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
        refine Finset.mem_filter.mpr ⟨?_, hBadj.1⟩
        by_cases hxA : x ∈ A
        · simp only [hxA, ↓reduceIte]
          have hxS : x ∈ S := by by_contra hnot; exact hnotT 0 (Finset.mem_sdiff.mpr ⟨hxA, hnot⟩)
          by_contra hyA
          exact hBadj.2 ⟨hBadj.1, Or.inr (Or.inl ⟨hxS, Finset.mem_sdiff.mpr ⟨hyK, hyA⟩⟩)⟩
        · simp only [hxA, ↓reduceIte]
          have hxB : x ∈ w.K_star \ A := Finset.mem_sdiff.mpr ⟨h0K, hxA⟩
          refine Finset.mem_sdiff.mpr ⟨hyK, fun hyA => ?_⟩
          have hyS : cB ⟨i, j.succ⟩ ∈ S := by
            by_contra hnot; exact hnotT j.succ (Finset.mem_sdiff.mpr ⟨hyA, hnot⟩)
          exact hBadj.2 ⟨hBadj.1, Or.inr (Or.inr ⟨hyS, hxB⟩)⟩
      have hout_mem : ∀ j : Fin b[i], cB ⟨i, j.succ⟩ ∉ w.K_star →
          cB ⟨i, j.succ⟩ ∈ (delIntEdgesList ctx.G ctx.Ks).neighborFinset x := by
        intro j hnotK
        have hBadj : (ctx.G \ R).Adj x (cB ⟨i, j.succ⟩) :=
          cB.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
        refine (mem_neighborFinset ..).mpr ((delIntEdgesList_adj_iff ctx.G ctx.Ks _ _).mpr ⟨hBadj.1, fun K hKm hboth => ?_⟩)
        by_cases hKe : K = w.K_star
        · exact hnotK (hKe ▸ hboth.2)
        · exact Finset.disjoint_left.mp (ctx.hdisj.forall hKm w.hK hKe) hboth.1 h0K
      have hL_sub : L ⊆ ((if x ∈ A then A else w.K_star \ A).filter (fun u => ctx.G.Adj x u)) ∪
          (delIntEdgesList ctx.G ctx.Ks).neighborFinset x := by
        intro y hy; rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
        by_cases hyK : cB ⟨i, j.succ⟩ ∈ w.K_star
        · exact Finset.mem_union_left _ (hsame_mem j hyK)
        · exact Finset.mem_union_right _ (hout_mem j hyK)
      have hL_le := le_trans (Finset.card_le_card hL_sub) (Finset.card_union_le ..)
      rw [(delIntEdgesList ctx.G ctx.Ks).card_neighborFinset_eq_degree] at hL_le
      have hdin := hdeg_eq_K x h0K
      have hds := hdeg_same x h0K
      change degIn ctx.G w.K_star x + (delIntEdgesList ctx.G ctx.Ks).degree x = ctx.D at hdin
      have hdin_eq : (w.K_star.filter (fun u => ctx.G.Adj x u)).card = degIn ctx.G w.K_star x := rfl
      rw [hdin_eq] at hds
      by_cases hbad : 2 * h ≤ ctx.D + w.b_star
      · have hx_bd0 : (delIntEdgesList ctx.G ctx.Ks).degree x = 0 := by
          by_contra hne
          have hpos : 1 ≤ (delIntEdgesList ctx.G ctx.Ks).degree x := by omega
          have hm : x ∈ HitSet := by
            dsimp only [HitSet]; rw [if_pos hbad]
            exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h0K, hpos⟩)
          exact hnotHit 0 hm
        omega
      · have hdb_le : (delIntEdgesList ctx.G ctx.Ks).degree x ≤ w.b_star :=
          le_trans (Finset.single_le_sum (f := fun v => (delIntEdgesList ctx.G ctx.Ks).degree v)
            (fun _ _ => Nat.zero_le _) h0K) w.hbstar_deg
        omega
    have hJH_H : ∀ i ∈ J_H, ∀ j : Fin b[i], ctx.H.Adj (cB ⟨i, 0⟩) (cB ⟨i, j.succ⟩) := by
      intro i hi j
      have hig := (Finset.mem_sdiff.mp hi).1
      have hnoX : ¬ ∃ l : Fin (b[i] + 1), cB ⟨i, l⟩ ∈ ctx.X := fun hex =>
        (Finset.mem_sdiff.mp hig).2 (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex⟩))
      have hnoK2 : ¬ ∃ K ∈ Ks₂, ∃ l : Fin b[i], cB ⟨i, 0⟩ ∈ K ∧ cB ⟨i, l.succ⟩ ∈ K := fun hex =>
        (Finset.mem_sdiff.mp hig).2 (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex⟩))
      have hBadj : (ctx.G \ R).Adj (cB ⟨i, 0⟩) (cB ⟨i, j.succ⟩) :=
        cB.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
      refine ⟨(delIntEdgesList_adj_iff ctx.G ctx.Ks _ _).mpr ⟨hBadj.1, fun K hKm hboth => ?_⟩,
        fun h0 => hnoX ⟨0, h0⟩, fun hj => hnoX ⟨j.succ, hj⟩⟩
      by_cases hKe : K = w.K_star
      · exact hJH_out i hi (hKe ▸ hboth.1)
      · have hKer : K ∈ ctx.Ks.toFinset.erase w.K_star :=
          Finset.mem_erase.mpr ⟨hKe, List.mem_toFinset.mpr hKm⟩
        by_cases h1 : K ∈ w.Ks₁
        · exact hBadj.2 ⟨hBadj.1, Or.inl ⟨K, h1, hboth.1, hboth.2⟩⟩
        · exact hnoK2 ⟨K, Finset.mem_sdiff.mpr ⟨hKer, h1⟩, j, hboth.1, hboth.2⟩
    have hJH_tau : J_H.card ≤ tauAB ctx.H 0 (h - 1) :=
      disjoint_h_stars_in_H_le_tau_blue_rem hNpos hh2 cB J_H
        (fun i hi => (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi).1).1).2) hJH_H
    have hsp : J_H.card + J_T.card = J_good.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ J_good)
    omega
  have hbad_card : 2 * I_bad.card ≤ w.b_star + 1 := by
    have hsub : I_bad ⊆ Finset.Icc (ctx.D / 2 + 1) ((ctx.D + w.b_star) / 2) := fun h hh => by
      rcases Finset.mem_filter.mp hh with ⟨hh1, hh2⟩
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh1).1, by omega⟩
    have hc := Finset.card_le_card hsub; rw [Nat.card_Icc] at hc; omega
  refine ⟨I_bad.card * w.b_star, ?_, ?_⟩
  · calc 2 * (I_bad.card * w.b_star) = (2 * I_bad.card) * w.b_star := by ring
      _ ≤ (w.b_star + 1) * w.b_star := Nat.mul_le_mul_right _ hbad_card
  · have hsum := Finset.sum_le_sum hper
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hsum
    have hIM_card : I_M.card = M - ctx.D / 2 := by
      dsimp only [I_M]; rw [Nat.card_Icc]; omega
    have hite : ∑ h ∈ I_M, (if 2 * h ≤ ctx.D + w.b_star then w.b_star else 0) = I_bad.card * w.b_star := by
      rw [← Finset.sum_filter]; simp [I_bad]
    rw [hIM_card, hite] at hsum; exact hsum

/-- Helper: max-cut sum bound on `Icc (D/2 + 1) (D - 1)` for any `w` with `s ≤ w*`. -/
lemma fitBdry_maxcut_hi_sum {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hs_le : w.a'.length ≤ w.w_star)
    (z : ℕ → ℕ) (htau : ∀ h ∈ Finset.Icc 2 ctx.D, tauAB ctx.H 0 (h - 1) ≤ z h) :
    ∃ B_hi : ℕ, 2 * B_hi ≤ (w.b_star + 1) * w.b_star ∧
      ∑ h ∈ Finset.Icc (ctx.D / 2 + 1) (ctx.D - 1), countGe w.b' h ≤
        (ctx.D - 1 - ctx.D / 2) * (w.w_star + 1 - w.a'.length) + B_hi +
          ∑ h ∈ Finset.Icc (ctx.D / 2 + 1) (ctx.D - 1), z h := by
  have hD := ctx.hD5
  exact fitBdry_maxcut_b'_M_sum_ab w w.hmem (isValidSeq_length_pos w.ha') hs_le
    (by omega) le_rfl z htau

set_option maxHeartbeats 400000 in
/-- Unified `b' = b.drop (w.W₂ + ctx.X.card)` packing + max-cut bundle for any `(a, b) ∈ ctx.F`. -/
lemma fitBdry_pack_b'_combined_ab {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    {a b : List ℕ} (hmem : (a, b) ∈ ctx.F)
    (hs_pos : 1 ≤ (a.drop w.W₁).length)
    (hs_le : (a.drop w.W₁).length ≤ w.w_star)
    (Z : Finset (Fin ctx.N)) (z : ℕ → ℕ)
    (hH₀_deg : ∀ v : Fin ctx.N, (deleteVertsEdges ctx.H Z).degree v ≤ 1)
    (hz2 : z 2 = Z.card)
    (htau : ∀ h ∈ Finset.Icc 2 ctx.D, tauAB ctx.H 0 (h - 1) ≤ z h)
    (hhit_le_z : ∀ (l : List ℕ) (G' : SimpleGraph (Fin ctx.N)) (c : (starForestL l).Copy G')
      (J : Finset (Fin l.length)),
      (∀ i ∈ J, ∀ l0 : Fin l[i], ctx.H.Adj (c ⟨i, 0⟩) (c ⟨i, l0.succ⟩)) →
      (∀ i ∈ J, ∃ l0 : Fin (l[i] + 1), c ⟨i, l0⟩ ∈ Z) →
      ∀ h ∈ Finset.Icc 2 ctx.D, (J.filter (fun i => h ≤ l[i])).card ≤ z h) :
    ∃ (S_lo_in S_hi_in z2_eff Z_hi_eff S_H_extra B_hi : ℕ),
      (∑ h ∈ Finset.Icc 2 ctx.D, countGe (b.drop (w.W₂ + ctx.X.card)) h) =
        S_lo_in + S_hi_in + countGe (b.drop (w.W₂ + ctx.X.card)) ctx.D + S_H_extra ∧
      z2_eff + Z_hi_eff + S_H_extra ≤ ∑ h ∈ Finset.Icc 2 ctx.D, z h ∧
      (ctx.D / 2 + 1) * S_lo_in + (ctx.D / 2 - 1) * (S_hi_in + countGe (b.drop (w.W₂ + ctx.X.card)) ctx.D) ≤
        (ctx.D / 2 - 1) * (w.w_star + 1 + (w.w_star + 1 - (a.drop w.W₁).length) + w.b_star + z2_eff) ∧
      S_hi_in ≤ (ctx.D - 1 - ctx.D / 2) * (w.w_star + 1 - (a.drop w.W₁).length) + B_hi + Z_hi_eff ∧
      2 * B_hi ≤ (w.b_star + 1) * w.b_star := by
  have hD5 := ctx.hD5
  have hKcard := w.hK_card
  have hNpos : 0 < ctx.N := by
    have : w.K_star.card ≤ ctx.N := by simpa using Finset.card_le_univ w.K_star
    omega
  have hb_val : IsValidSeq b := (ctx.hF_val (a, b) hmem).2
  have hb_le_D : ∀ y ∈ b, y ≤ ctx.D := (caseII_seq_le_D ctx hmem).2
  set b' := b.drop (w.W₂ + ctx.X.card)
  set s := (a.drop w.W₁).length
  set m := ctx.D / 2
  set Ks₂ := (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁
  obtain ⟨B_hi, hBhi, hmax⟩ := fitBdry_maxcut_b'_M_sum_ab w hmem hs_pos hs_le (by omega : m + 1 ≤ ctx.D - 1) le_rfl z htau
  obtain ⟨Z_used, hZu_sub, hZu_card⟩ :=
    Finset.exists_subset_card_eq (Nat.min_le_left Z.card (s - 1))
  obtain ⟨U_K, hUK_sub, hUK_card⟩ :=
    Finset.exists_subset_card_eq (s := w.K_star) (n := s - 1 - Z_used.card) (by omega)
  let U_R := Z_used ∪ U_K
  have hUR_le : U_R.card ≤ s - 1 := le_trans (Finset.card_union_le ..) (by omega)
  let R := componentCoverEdges ctx.G w.Ks₁ U_R
  obtain ⟨cB⟩ := fitBdry_red_vc_gives_blue_ab w hmem hs_pos (R := R) (fun _ _ h => h.1) hUR_le
    (fun _ _ ⟨_, h⟩ => h)
  let J_K2 := Finset.univ.filter (fun i : Fin b.length =>
    ∃ K ∈ Ks₂, ∃ j : Fin b[i], cB ⟨i, 0⟩ ∈ K ∧ cB ⟨i, j.succ⟩ ∈ K)
  let J_X := Finset.univ.filter (fun i : Fin b.length => ∃ j : Fin (b[i] + 1), cB ⟨i, j⟩ ∈ ctx.X)
  have hJK2 : J_K2.card ≤ w.W₂ := card_stars_using_Ks_le_fb cB Ks₂
  have hJX : J_X.card ≤ ctx.X.card :=
    card_stars_hitting_set_le_fb hNpos cB J_X ctx.X (fun _ hi => (Finset.mem_filter.mp hi).2)
  let J_rem := Finset.univ \ (J_X ∪ J_K2)
  have hJrem_card : b.length - (w.W₂ + ctx.X.card) ≤ J_rem.card := by
    have hs' := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (J_X ∪ J_K2))
    rw [Finset.card_univ, Fintype.card_fin] at hs'
    have hu := Finset.card_union_le J_X J_K2
    dsimp only [J_rem]; omega
  let J_K := J_rem.filter (fun i => 2 ≤ b[i] ∧ ∃ j : Fin b[i], cB ⟨i, 0⟩ ∈ w.K_star ∧ cB ⟨i, j.succ⟩ ∈ w.K_star)
  let J_ZH := J_rem.filter (fun i => 2 ≤ b[i] ∧ ¬ (∃ j : Fin b[i], cB ⟨i, 0⟩ ∈ w.K_star ∧ cB ⟨i, j.succ⟩ ∈ w.K_star))
  have hBadj_notU : ∀ i : Fin b.length, ∀ j : Fin (b[i] + 1), cB ⟨i, j⟩ ∉ U_R := fun i j hj => by
    by_cases hj0 : j.val = 0
    · have h0 : j = 0 := Fin.ext hj0; rw [h0] at hj
      let l0 : Fin b[i] := ⟨0, isValidSeq_pos hb_val i⟩
      have hB : (ctx.G \ R).Adj (cB ⟨i, 0⟩) (cB ⟨i, l0.succ⟩) :=
        cB.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
      exact hB.2 ⟨hB.1, Or.inr (Or.inl hj)⟩
    · let l' : Fin b[i] := ⟨j.val - 1, by omega⟩
      have hl' : j = l'.succ := Fin.ext (by dsimp [l']; omega)
      rw [hl'] at hj
      have hB : (ctx.G \ R).Adj (cB ⟨i, 0⟩) (cB ⟨i, l'.succ⟩) :=
        cB.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
      exact hB.2 ⟨hB.1, Or.inr (Or.inr hj)⟩
  have hJZH_adj : ∀ i ∈ J_ZH, ∀ l : Fin b[i], ctx.H.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) := by
    intro i hi l
    rcases Finset.mem_filter.mp hi with ⟨hi_rem, _, hnoK⟩
    have hnoX : ¬ ∃ j : Fin (b[i] + 1), cB ⟨i, j⟩ ∈ ctx.X := fun hex =>
      (Finset.mem_sdiff.mp hi_rem).2 (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex⟩))
    have hnoK2 : ¬ ∃ K ∈ Ks₂, ∃ j : Fin b[i], cB ⟨i, 0⟩ ∈ K ∧ cB ⟨i, j.succ⟩ ∈ K := fun hex =>
      (Finset.mem_sdiff.mp hi_rem).2 (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex⟩))
    have hB : (ctx.G \ R).Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) :=
      cB.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
    refine ⟨(delIntEdgesList_adj_iff ctx.G ctx.Ks _ _).mpr ⟨hB.1, fun K hKm hboth => ?_⟩,
      fun h0 => hnoX ⟨0, h0⟩, fun hl => hnoX ⟨l.succ, hl⟩⟩
    by_cases hKe : K = w.K_star
    · exact hnoK ⟨l, hKe ▸ hboth.1, hKe ▸ hboth.2⟩
    · have hKer : K ∈ ctx.Ks.toFinset.erase w.K_star :=
        Finset.mem_erase.mpr ⟨hKe, List.mem_toFinset.mpr hKm⟩
      by_cases h1 : K ∈ w.Ks₁
      · exact hB.2 ⟨hB.1, Or.inl ⟨K, h1, hboth.1, hboth.2⟩⟩
      · exact hnoK2 ⟨K, Finset.mem_sdiff.mpr ⟨hKer, h1⟩, l, hboth.1, hboth.2⟩
  have hJZH_hit : ∀ i ∈ J_ZH, ∃ l : Fin (b[i] + 1), cB ⟨i, l⟩ ∈ Z \ Z_used := by
    intro i hi
    have hdeg2 : 2 ≤ b[i] := (Finset.mem_filter.mp hi).2.1
    by_contra hno; push Not at hno
    have hnoZ : ∀ l : Fin (b[i] + 1), cB ⟨i, l⟩ ∉ Z := fun l hl =>
      hno l (Finset.mem_sdiff.mpr ⟨hl, fun hzu => hBadj_notU i l (Finset.mem_union_left _ hzu)⟩)
    have hdegH0 : 2 ≤ (deleteVertsEdges ctx.H Z).degree (cB ⟨i, 0⟩) := by
      rw [← (deleteVertsEdges ctx.H Z).card_neighborFinset_eq_degree]
      have hinj : Function.Injective (fun l : Fin b[i] => cB ⟨i, l.succ⟩) :=
        fun _ _ heq => Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cB.injective heq)).2)
      calc 2 ≤ b[i] := hdeg2
        _ = ((Finset.univ : Finset (Fin b[i])).image (fun l => cB ⟨i, l.succ⟩)).card := by
            rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
        _ ≤ ((deleteVertsEdges ctx.H Z).neighborFinset (cB ⟨i, 0⟩)).card :=
            Finset.card_le_card (fun y hy => by
              rcases Finset.mem_image.mp hy with ⟨l, _, rfl⟩
              exact (mem_neighborFinset ..).mpr ⟨hJZH_adj i hi l, hnoZ 0, hnoZ l.succ⟩)
    have := hH₀_deg (cB ⟨i, 0⟩); omega
  have hJZH_hitZ : ∀ i ∈ J_ZH, ∃ l : Fin (b[i] + 1), cB ⟨i, l⟩ ∈ Z := fun i hi => by
    obtain ⟨l, hl⟩ := hJZH_hit i hi; exact ⟨l, (Finset.mem_sdiff.mp hl).1⟩
  have hJZH_card : J_ZH.card ≤ Z.card - Z_used.card := by
    have h1 := card_stars_hitting_set_le_fb hNpos cB J_ZH (Z \ Z_used) hJZH_hit
    rw [Finset.card_sdiff_of_subset hZu_sub] at h1; exact h1
  have hJZH_D : (J_ZH.filter (fun i => ctx.D ≤ b[i])).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro i hi
    rcases Finset.mem_filter.mp hi with ⟨hiZH, hDbi⟩
    have hdeg_ci : b[i] ≤ ctx.H.degree (cB ⟨i, 0⟩) := by
      rw [← ctx.H.card_neighborFinset_eq_degree]
      have hinj : Function.Injective (fun l : Fin b[i] => cB ⟨i, l.succ⟩) :=
        fun _ _ heq => Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cB.injective heq)).2)
      calc b[i] = ((Finset.univ : Finset (Fin b[i])).image (fun l => cB ⟨i, l.succ⟩)).card := by
              rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
        _ ≤ (ctx.H.neighborFinset (cB ⟨i, 0⟩)).card := Finset.card_le_card (fun y hy => by
              rcases Finset.mem_image.mp hy with ⟨l, _, rfl⟩
              exact (mem_neighborFinset ..).mpr (hJZH_adj i hiZH l))
    have hdeg_H : ctx.H.degree (cB ⟨i, 0⟩) ≤ ctx.D - 1 := ctx.hdegH (cB ⟨i, 0⟩)
    omega
  have hJK_pack : ∑ i ∈ J_K, (b[i] + 1) ≤ (w.K_star.card - U_K.card) + w.b_star := by
    let V_in : Fin b.length → Finset (Fin ctx.N) := fun i =>
      ((Finset.univ : Finset (Fin (b[i] + 1))).image (fun j => cB ⟨i, j⟩)).filter (· ∈ w.K_star \ U_K)
    let L_out : Fin b.length → Finset (Fin ctx.N) := fun i =>
      ((Finset.univ : Finset (Fin b[i])).image (fun l => cB ⟨i, l.succ⟩)).filter (· ∉ w.K_star)
    have hper : ∀ i ∈ J_K, b[i] + 1 ≤ (V_in i).card + (L_out i).card := fun i hi => by
      obtain ⟨_, hc0K, _⟩ := (Finset.mem_filter.mp hi).2.2
      have hinj : Function.Injective (fun j : Fin (b[i] + 1) => cB ⟨i, j⟩) :=
        fun _ _ heq => eq_of_heq (Sigma.ext_iff.mp (cB.injective heq)).2
      let S_all := (Finset.univ : Finset (Fin (b[i] + 1))).image (fun j => cB ⟨i, j⟩)
      have hcard_all : S_all.card = b[i] + 1 := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      have hsub : S_all ⊆ V_in i ∪ L_out i := by
        intro x hx; rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
        by_cases hxK : cB ⟨i, j⟩ ∈ w.K_star
        · refine Finset.mem_union_left _ (Finset.mem_filter.mpr
            ⟨Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩,
             Finset.mem_sdiff.mpr ⟨hxK, fun hu => hBadj_notU i j (Finset.mem_union_right _ hu)⟩⟩)
        · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨?_, hxK⟩)
          have hj0 : j.val ≠ 0 := fun h0 => by
            have hj_eq0 : j = 0 := Fin.ext h0; rw [hj_eq0] at hxK; exact hxK hc0K
          let l : Fin b[i] := ⟨j.val - 1, by omega⟩
          have hj_eq : j = l.succ := Fin.ext (by dsimp [l]; omega)
          exact Finset.mem_image.mpr ⟨l, Finset.mem_univ _, by rw [hj_eq]⟩
      have hle := le_trans (Finset.card_le_card hsub) (Finset.card_union_le ..)
      rw [hcard_all] at hle; exact hle
    have hV_disj : (J_K : Set (Fin b.length)).PairwiseDisjoint V_in := by
      intro i₁ _ i₂ _ hne; change Disjoint (V_in i₁) (V_in i₂); rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hx1).1 with ⟨j₁, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hx2).1 with ⟨j₂, _, heq⟩
      exact hne (Sigma.mk.inj (cB.injective heq)).1.symm
    have hsum_V : ∑ i ∈ J_K, (V_in i).card ≤ w.K_star.card - U_K.card := by
      rw [← Finset.card_biUnion hV_disj, ← Finset.card_sdiff_of_subset hUK_sub]
      exact Finset.card_le_card (fun x hx => by
        rcases Finset.mem_biUnion.mp hx with ⟨i, _, hxi⟩; exact (Finset.mem_filter.mp hxi).2)
    have hL_le_deg : ∀ i ∈ J_K, (L_out i).card ≤ (delIntEdgesList ctx.G ctx.Ks).degree (cB ⟨i, 0⟩) := fun i hi => by
      obtain ⟨_, hc0K, _⟩ := (Finset.mem_filter.mp hi).2.2
      rw [← (delIntEdgesList ctx.G ctx.Ks).card_neighborFinset_eq_degree]
      refine Finset.card_le_card (fun y hy => ?_)
      rcases Finset.mem_filter.mp hy with ⟨hyim, hnotK⟩
      rcases Finset.mem_image.mp hyim with ⟨l, _, rfl⟩
      have hBadj : (ctx.G \ R).Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) :=
        cB.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
      refine (mem_neighborFinset ..).mpr ((delIntEdgesList_adj_iff ctx.G ctx.Ks _ _).mpr ⟨hBadj.1, fun K hKm hboth => ?_⟩)
      by_cases hKe : K = w.K_star
      · exact hnotK (hKe ▸ hboth.2)
      · exact Finset.disjoint_left.mp (ctx.hdisj.forall hKm w.hK hKe) hboth.1 hc0K
    have hinj_c : Set.InjOn (fun i : Fin b.length => cB ⟨i, 0⟩) (J_K : Set (Fin b.length)) :=
      fun _ _ _ _ h => congrArg Sigma.fst (cB.injective h)
    have hsum_L : ∑ i ∈ J_K, (L_out i).card ≤ w.b_star := by
      calc ∑ i ∈ J_K, (L_out i).card
          ≤ ∑ i ∈ J_K, (delIntEdgesList ctx.G ctx.Ks).degree (cB ⟨i, 0⟩) := Finset.sum_le_sum hL_le_deg
        _ = ∑ x ∈ J_K.image (fun i => cB ⟨i, 0⟩), (delIntEdgesList ctx.G ctx.Ks).degree x :=
            (Finset.sum_image (f := fun x => (delIntEdgesList ctx.G ctx.Ks).degree x) hinj_c).symm
        _ ≤ ∑ x ∈ w.K_star, (delIntEdgesList ctx.G ctx.Ks).degree x := Finset.sum_le_sum_of_subset (fun x hx => by
            rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩; exact (Finset.mem_filter.mp hi).2.2.choose_spec.1)
        _ ≤ w.b_star := w.hbstar_deg
    have htot : ∑ i ∈ J_K, (b[i] + 1) ≤ (∑ i ∈ J_K, (V_in i).card) + ∑ i ∈ J_K, (L_out i).card := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum hper
    omega
  set f_in : ℕ → ℕ := fun h => (J_K.filter (fun i => h ≤ b[i])).card
  set f_H : ℕ → ℕ := fun h => (J_ZH.filter (fun i => h ≤ b[i])).card
  have hf_in_anti : ∀ h₁ h₂, h₁ ≤ h₂ → f_in h₂ ≤ f_in h₁ := fun _ _ hle =>
    Finset.card_le_card (fun i hi => by
      rcases Finset.mem_filter.mp hi with ⟨h1, h2⟩; exact Finset.mem_filter.mpr ⟨h1, le_trans hle h2⟩)
  have hcov_b' : ∀ h, 2 ≤ h → countGe b' h ≤ f_in h + f_H h := fun h hh2 => by
    have h1 : countGe b' h ≤ (J_rem.filter (fun i => h ≤ b[i])).card :=
      countGe_drop_le_filter_card (w.W₂ + ctx.X.card) h J_rem hJrem_card hb_val.2.2
    have hsub : J_rem.filter (fun i => h ≤ b[i]) ⊆
        J_K.filter (fun i => h ≤ b[i]) ∪ J_ZH.filter (fun i => h ≤ b[i]) := by
      intro i hi; rcases Finset.mem_filter.mp hi with ⟨hir, hbi⟩
      by_cases hK : ∃ j : Fin b[i], cB ⟨i, 0⟩ ∈ w.K_star ∧ cB ⟨i, j.succ⟩ ∈ w.K_star
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hir, le_trans hh2 hbi, hK⟩, hbi⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hir, le_trans hh2 hbi, hK⟩, hbi⟩)
    exact le_trans h1 (le_trans (Finset.card_le_card hsub) (Finset.card_union_le ..))
  have hf_in_pack : 3 * f_in 2 + ∑ h ∈ Finset.Icc 3 ctx.D, f_in h ≤
      w.w_star + 1 + (w.w_star + 1 - s) + w.b_star + Z_used.card := by
    have hf2 : f_in 2 = J_K.card := by
      dsimp only [f_in]; congr 1
      exact Finset.filter_eq_self.mpr (fun i hi => (Finset.mem_filter.mp hi).2.1)
    have hsum3 : ∑ h ∈ Finset.Icc 3 ctx.D, f_in h ≤ ∑ i ∈ J_K, (b[i] - 2) := by
      have hcomm : ∑ h ∈ Finset.Icc 3 ctx.D, (J_K.filter (fun i => h ≤ b[i])).card =
          ∑ i ∈ J_K, ((Finset.Icc 3 ctx.D).filter (fun h => h ≤ b[i])).card := by
        simp only [Finset.card_filter]; exact Finset.sum_comm
      rw [hcomm]
      refine Finset.sum_le_sum (fun i _ => ?_)
      have hsub : (Finset.Icc 3 ctx.D).filter (fun h => h ≤ b[i]) ⊆ Finset.Icc 3 b[i] := fun h hh =>
        Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hh).1).1, (Finset.mem_filter.mp hh).2⟩
      exact le_trans (Finset.card_le_card hsub) (by rw [Nat.card_Icc]; omega)
    have h3 : 3 * J_K.card + ∑ i ∈ J_K, (b[i] - 2) = ∑ i ∈ J_K, (b[i] + 1) := by
      have h1 : 3 * J_K.card = ∑ _ ∈ J_K, 3 := by simp [mul_comm]
      rw [h1, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i hi => by have := (Finset.mem_filter.mp hi).2.1; omega)
    rw [hf2]; omega
  set Y_in : ℕ → ℕ := fun h => min (countGe b' h) (f_in h)
  set Y_H : ℕ → ℕ := fun h => countGe b' h - Y_in h
  have hYin_anti : ∀ h₁ h₂, 2 ≤ h₁ → h₁ ≤ h₂ → Y_in h₂ ≤ Y_in h₁ := fun h₁ h₂ _ h12 =>
    min_le_min (countGe_antitone_val b' h12) (hf_in_anti h₁ h₂ h12)
  have hYHD0 : Y_H ctx.D = 0 := by
    have hc := hcov_b' ctx.D (by omega)
    dsimp only [Y_in, Y_H, f_H] at *; omega
  have hYH_le_z : ∀ h ∈ Finset.Icc 2 ctx.D, Y_H h ≤ z h := fun h hh => by
    have hc := hcov_b' h (Finset.mem_Icc.mp hh).1
    have hfz := hhit_le_z b (ctx.G \ R) cB J_ZH hJZH_adj hJZH_hitZ h hh
    dsimp only [Y_in, Y_H, f_H] at *; omega
  have hYH2_le : Y_H 2 ≤ Z.card - Z_used.card := by
    have h2 := hcov_b' 2 le_rfl
    have hfH2 : f_H 2 ≤ J_ZH.card := Finset.card_le_card (Finset.filter_subset ..)
    dsimp only [Y_in, Y_H]; omega
  have hpack3 : 3 * Y_in 2 + ∑ h ∈ Finset.Icc 3 ctx.D, Y_in h ≤
      w.w_star + 1 + (w.w_star + 1 - s) + w.b_star + Z_used.card := by
    have hYle : ∀ h, Y_in h ≤ f_in h := fun _ => min_le_right ..
    have hsum_le : ∑ h ∈ Finset.Icc 3 ctx.D, Y_in h ≤ ∑ h ∈ Finset.Icc 3 ctx.D, f_in h :=
      Finset.sum_le_sum (fun h _ => hYle h)
    have h2_le := hYle 2
    omega
  set S_lo_in := ∑ h ∈ Finset.Icc 2 m, Y_in h
  set S_hi_in := ∑ h ∈ Finset.Icc (m + 1) (ctx.D - 1), Y_in h
  set S_lo_H := ∑ h ∈ Finset.Icc 2 m, Y_H h
  set S_hi_H := ∑ h ∈ Finset.Icc (m + 1) (ctx.D - 1), Y_H h
  set Z_hi := ∑ h ∈ Finset.Icc (m + 1) (ctx.D - 1), z h
  have hsplit_2D : ∀ f : ℕ → ℕ, ∑ h ∈ Finset.Icc 2 ctx.D, f h =
      (∑ h ∈ Finset.Icc 2 m, f h) + (∑ h ∈ Finset.Icc (m + 1) (ctx.D - 1), f h) + f ctx.D := by
    intro f
    have hu1 : Finset.Icc 2 ctx.D = Finset.Icc 2 m ∪ Finset.Icc (m + 1) ctx.D := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hd1 : Disjoint (Finset.Icc 2 m) (Finset.Icc (m + 1) ctx.D) := by
      rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    have hu2 : Finset.Icc (m + 1) ctx.D = insert ctx.D (Finset.Icc (m + 1) (ctx.D - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hu1, Finset.sum_union hd1, hu2, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]; omega
  have hSlo_eq : ∑ h ∈ Finset.Icc 2 m, countGe b' h = S_lo_in + S_lo_H := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun h _ => by dsimp only [Y_in, Y_H]; omega)
  have hShi_eq : ∑ h ∈ Finset.Icc (m + 1) (ctx.D - 1), countGe b' h = S_hi_in + S_hi_H := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun h _ => by dsimp only [Y_in, Y_H]; omega)
  have hb'D_eq : countGe b' ctx.D = Y_in ctx.D := by
    dsimp only [Y_H, Y_in] at hYHD0 ⊢
    omega
  have hShi_H_le : S_hi_H ≤ Z_hi := Finset.sum_le_sum (fun h hh => hYH_le_z h (Finset.mem_Icc.mpr
    ⟨by have := (Finset.mem_Icc.mp hh).1; omega, by have := (Finset.mem_Icc.mp hh).2; omega⟩))
  have hanti : (m + 1) * S_lo_in + (m - 1) * (S_hi_in + countGe b' ctx.D) ≤
      (m - 1) * (3 * Y_in 2 + ∑ h ∈ Finset.Icc 3 ctx.D, Y_in h) := by
    have h1 := antitone_pack_weight_le hD5 Y_in hYin_anti
    have hm1D : ∑ h ∈ Finset.Icc (m + 1) ctx.D, Y_in h = S_hi_in + countGe b' ctx.D := by
      have hu : Finset.Icc (m + 1) ctx.D = insert ctx.D (Finset.Icc (m + 1) (ctx.D - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hu, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ← hb'D_eq]; omega
    rw [hm1D] at h1; exact h1
  have hz_lo_bound : Z_used.card + S_lo_H ≤ ∑ h ∈ Finset.Icc 2 m, z h := by
    have hu : Finset.Icc 2 m = insert 2 (Finset.Icc 3 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot2 : (2 : ℕ) ∉ Finset.Icc 3 m := by simp only [Finset.mem_Icc]; omega
    have h3m : ∑ h ∈ Finset.Icc 3 m, Y_H h ≤ ∑ h ∈ Finset.Icc 3 m, z h :=
      Finset.sum_le_sum (fun h hh => hYH_le_z h (Finset.mem_Icc.mpr
        ⟨by have := (Finset.mem_Icc.mp hh).1; omega, by have := (Finset.mem_Icc.mp hh).2; omega⟩))
    have hZu_le_Z : Z_used.card ≤ Z.card := Finset.card_le_card hZu_sub
    dsimp only [S_lo_H]
    rw [hu, Finset.sum_insert hnot2, Finset.sum_insert hnot2]; omega
  refine ⟨S_lo_in, S_hi_in, Z_used.card, Z_hi - S_hi_H, S_lo_H + S_hi_H, B_hi, ?_, ?_, ?_, ?_, hBhi⟩
  · rw [hsplit_2D, hSlo_eq, hShi_eq]; omega
  · rw [hsplit_2D z]; omega
  · exact le_trans hanti (Nat.mul_le_mul_left _ hpack3)
  · rw [hShi_eq] at hmax; dsimp only [m, b', s] at hmax ⊢; omega

/-- At degree at least five, each top star uses at least six vertices of a fitting list. -/
lemma six_mul_countGe_le_of_fit {l : List ℕ} {D B : ℕ} (hl : IsValidSeq l) (hD : 5 ≤ D)
    (fit : excessSum l + 2 * l.length ≤ B) : 6 * countGe l D ≤ B := by
  have four : 4 * countGe l D ≤ excessSum l :=
    (Nat.mul_le_mul_right _ (by omega : 4 ≤ D - 1)).trans (mul_countGe_le_excessSum hl (by omega))
  have len : countGe l D ≤ l.length := List.length_filter_le ..
  omega

/-- Helper: `hfitB` implies `6 * countGe w.b' ctx.D ≤ w.K_star.card` (since `D + 1 ≥ 6`). -/
lemma fitBdry_six_yD_le_K_card {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hfitB : excessSum w.b' + 2 * w.b'.length ≤ w.K_star.card) :
    6 * countGe w.b' ctx.D ≤ w.K_star.card :=
  six_mul_countGe_le_of_fit w.hb' ctx.hD5 hfitB

/-- Parameterized `1 ≤ countGe b' ctx.D` `Ma` closure for any `(a, b) ∈ ctx.F`. -/
theorem fitBdry_k0_bothFit_Ma_yD_pos_ab {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    {a b : List ℕ} (hmem : (a, b) ∈ ctx.F)
    (hs_pos : 1 ≤ (a.drop w.W₁).length)
    (ht_pos : 1 ≤ (b.drop (w.W₂ + ctx.X.card)).length)
    (_hfitA : excessSum (a.drop w.W₁) + 2 * (a.drop w.W₁).length ≤ w.K_star.card)
    (hfitB : excessSum (b.drop (w.W₂ + ctx.X.card)) + 2 * (b.drop (w.W₂ + ctx.X.card)).length ≤ w.K_star.card)
    (hMa : ∀ h ∈ Finset.Icc 2 ctx.D,
      layerW ctx.F h + (w.w_star + 1 - (a.drop w.W₁).length) ≤
        ctx.Δ + countGe (b.drop (w.W₂ + ctx.X.card)) h)
    (hyD1 : 1 ≤ countGe (b.drop (w.W₂ + ctx.X.card)) ctx.D) :
    ctx.Goal := by
  have hD5 := ctx.hD5
  have hKcard := w.hK_card
  have hKb := ctx.hK_bounds w.hK
  have hDb_par := (ctx.hcomp w.K_star w.hK).hb_par
  have ha_val : IsValidSeq a := (ctx.hF_val (a, b) hmem).1
  have hb_val : IsValidSeq b := (ctx.hF_val (a, b) hmem).2
  have hArr : Arrows ctx.G (starForestL a) (starForestL b) := ctx.hG (a, b) hmem
  set a' := a.drop w.W₁
  set b' := b.drop (w.W₂ + ctx.X.card)
  have hb'_val : IsValidSeq b' := isValidSeq_drop hb_val (w.W₂ + ctx.X.card) (by rw [List.length_drop] at ht_pos; omega)
  have hs_le : a'.length ≤ w.w_star := by omega
  have h6yD : 6 * countGe b' ctx.D ≤ 2 * w.w_star + 1 := by
    rw [← hKcard]
    exact six_mul_countGe_le_of_fit hb'_val hD5 hfitB
  obtain ⟨_, hdeg4, hdef, hsum_deg⟩ := fitBdry_K_deg_props ctx w.hK
  obtain ⟨U_dom, hUdom_sub, hUdom_dom, hUdom_card⟩ :=
    exists_dom_set_deg5 ctx.G w.K_star w.b_star hdeg4 hdef
  have hs_le_Udom : a'.length ≤ U_dom.card := by
    by_contra hlt; push Not at hlt
    have h0 := dominating_kills_top_star (by omega) ctx.hdegG ha_val hb_val hArr
      w.hK w.hKs₁ ctx.hdegH hUdom_sub hUdom_dom hlt
    change countGe b' ctx.D = 0 at h0; omega
  have hdom : 1000000 * a'.length ≤ 417649 * (2 * w.w_star + 1) + 50421 * w.b_star := by
    rw [← hKcard]; exact le_trans (Nat.mul_le_mul_left _ hs_le_Udom) hUdom_card
  obtain ⟨U_pdom, hUp_sub, hUp_unc, hUp_card⟩ :=
    exists_partial_dom_set_deg5 ctx.G w.K_star w.b_star hsum_deg hyD1 (by rw [hKcard]; exact h6yD)
  have hs_le_Up : a'.length ≤ U_pdom.card := by
    by_contra hlt; push Not at hlt
    exact partial_dom_kills_top_star_blue (by omega) ctx.hdegG ha_val hb_val hArr
      ctx.hdegH hUp_sub hlt hUp_unc
  have hpdom : 360 * a'.length + 360 * countGe b' ctx.D ≤
      149 * (2 * w.w_star + 1) + 48 * w.b_star + 360 := by
    rw [← hKcard]; have := Nat.mul_le_mul_left 360 hs_le_Up; omega
  obtain ⟨Z, z, hH₀_deg, _, hz2, _, hpeel_eq, htau_all, hhit_le_z⟩ :=
    peel_deg_gt_1_layers_z2 (by omega) ctx.H ctx.hdegH
  have htau : ∀ h ∈ Finset.Icc 2 ctx.D, tauAB ctx.H 0 (h - 1) ≤ z h := fun h hh =>
    htau_all h hh 0 (h - 1) (by omega) (Or.inl rfl)
  obtain ⟨S_lo_in, S_hi_in, z2_eff, Z_hi_eff, S_H_extra, B_hi,
      hsum_b', hz_sum, hpack, hmax, hBhi⟩ :=
    fitBdry_pack_b'_combined_ab w hmem hs_pos hs_le Z z hH₀_deg hz2 htau hhit_le_z
  change (∑ h ∈ Finset.Icc 2 ctx.D, countGe b' h) =
    S_lo_in + S_hi_in + countGe b' ctx.D + S_H_extra at hsum_b'
  change (ctx.D / 2 + 1) * S_lo_in + (ctx.D / 2 - 1) * (S_hi_in + countGe b' ctx.D) ≤
    (ctx.D / 2 - 1) * (w.w_star + 1 + (w.w_star + 1 - a'.length) + w.b_star + z2_eff) at hpack
  change S_hi_in ≤ (ctx.D - 1 - ctx.D / 2) * (w.w_star + 1 - a'.length) + B_hi + Z_hi_eff at hmax
  have harith := fitBdry_k0_bothFit_yD_pos_arith hD5 (by omega) hKb.1 hDb_par (by omega)
    hs_pos hs_le hyD1 h6yD hdom hpdom hpack hmax hBhi
  clear hUdom_card hdom hpdom hpack hmax
  have hsum_2D : ∑ h ∈ Finset.Icc 2 ctx.D, layerW ctx.F h ≤
      (ctx.D - 1) * ctx.Δ + ∑ h ∈ Finset.Icc 2 ctx.D, z h := by
    have h1 := Finset.sum_le_sum hMa
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc] at h1
    have hcard : ctx.D + 1 - 2 = ctx.D - 1 := by omega
    rw [hcard] at h1; omega
  have hW1 := fitBdry_W1_le_add_Z_eH0 ctx Z
  have hsplit1D : ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h =
      layerW ctx.F 1 + ∑ h ∈ Finset.Icc 2 ctx.D, layerW ctx.F h := by
    have hu : Finset.Icc 1 ctx.D = insert 1 (Finset.Icc 2 ctx.D) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hu, Finset.sum_insert (by simp)]
  have htot : ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h ≤ ctx.D * ctx.Δ + ctx.H.edgeSet.ncard := by
    have hDmul : ctx.Δ + (ctx.D - 1) * ctx.Δ = ctx.D * ctx.Δ := by
      calc ctx.Δ + (ctx.D - 1) * ctx.Δ = (1 + (ctx.D - 1)) * ctx.Δ := by ring
        _ = ctx.D * ctx.Δ := by rw [Nat.add_sub_of_le (by omega)]
    rw [hsplit1D]; omega
  have hneed := ctx.hneed
  have he_tot := ctx.he_tot
  change (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤ ctx.G.edgeSet.ncard
  change ctx.D * ctx.Δ + ctx.E_const + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard at he_tot
  omega

/-- **Piece 1 (`Ma = D - 1`, `1 ≤ y_D`)**: closes `ctx.Goal` for `k = 0, bothFit` whenever
`∀ h ∈ Icc 2 D, layerW ctx.F h + c ≤ ctx.Δ + countGe w.b' h` and `1 ≤ countGe w.b' ctx.D`. -/
theorem fitBdry_k0_bothFit_Ma_yD_pos {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hfitA : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card)
    (hfitB : excessSum w.b' + 2 * w.b'.length ≤ w.K_star.card)
    (hMa : ∀ h ∈ Finset.Icc 2 ctx.D, layerW ctx.F h + (w.w_star + 1 - w.a'.length) ≤ ctx.Δ + countGe w.b' h)
    (hyD1 : 1 ≤ countGe w.b' ctx.D) :
    ctx.Goal := by
  exact fitBdry_k0_bothFit_Ma_yD_pos_ab w w.hmem (isValidSeq_length_pos w.ha')
    (isValidSeq_length_pos w.hb') hfitA hfitB hMa hyD1

/-! ### 3. Top stars centered in low-boundary components -/

/-- Helper: number of vertex-disjoint stars of size `≥ D` centered in `K ∈ ctx.Ks` is
at most `(K.card + bdryDef G D K) / (D + 1)`. -/
lemma card_D_stars_centered_in_K_le {ctx : CaseIICtx} {b : List ℕ}
    {B : SimpleGraph (Fin ctx.N)} (hBle : B ≤ ctx.G) (cB : (starForestL b).Copy B)
    {K : Finset (Fin ctx.N)} (hK : K ∈ ctx.Ks)
    (J : Finset (Fin b.length))
    (hJ_D : ∀ i ∈ J, ctx.D ≤ b[i]) (hJ_ctr : ∀ i ∈ J, cB ⟨i, 0⟩ ∈ K) :
    (ctx.D + 1) * J.card ≤ K.card + bdryDef ctx.G ctx.D K := by
  let V_in : Fin b.length → Finset (Fin ctx.N) := fun i =>
    ((Finset.univ : Finset (Fin (b[i] + 1))).image (fun j => cB ⟨i, j⟩)).filter (· ∈ K)
  let L_out : Fin b.length → Finset (Fin ctx.N) := fun i =>
    ((Finset.univ : Finset (Fin b[i])).image (fun l => cB ⟨i, l.succ⟩)).filter (· ∉ K)
  have hper : ∀ i ∈ J, ctx.D + 1 ≤ (V_in i).card + (L_out i).card := fun i hi => by
    have hc0K : cB ⟨i, 0⟩ ∈ K := hJ_ctr i hi
    have hinj : Function.Injective (fun j : Fin (b[i] + 1) => cB ⟨i, j⟩) :=
      fun _ _ heq => eq_of_heq (Sigma.ext_iff.mp (cB.injective heq)).2
    let S_all := (Finset.univ : Finset (Fin (b[i] + 1))).image (fun j => cB ⟨i, j⟩)
    have hcard_all : S_all.card = b[i] + 1 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hsub : S_all ⊆ V_in i ∪ L_out i := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
      by_cases hxK : cB ⟨i, j⟩ ∈ K
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩, hxK⟩)
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨?_, hxK⟩)
        have hj0 : j.val ≠ 0 := fun h0 => by
          have hj_eq0 : j = 0 := Fin.ext h0; rw [hj_eq0] at hxK; exact hxK hc0K
        let l : Fin b[i] := ⟨j.val - 1, by omega⟩
        have hj_eq : j = l.succ := Fin.ext (by dsimp [l]; omega)
        exact Finset.mem_image.mpr ⟨l, Finset.mem_univ _, by rw [hj_eq]⟩
    have hle := le_trans (Finset.card_le_card hsub) (Finset.card_union_le ..)
    rw [hcard_all] at hle; have := hJ_D i hi; omega
  have hV_disj : (J : Set (Fin b.length)).PairwiseDisjoint V_in := by
    intro i₁ _ i₂ _ hne; change Disjoint (V_in i₁) (V_in i₂); rw [Finset.disjoint_left]; intro x hx1 hx2
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hx1).1 with ⟨j₁, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hx2).1 with ⟨j₂, _, heq⟩
    exact hne (Sigma.mk.inj (cB.injective heq)).1.symm
  have hsum_V : ∑ i ∈ J, (V_in i).card ≤ K.card := by
    rw [← Finset.card_biUnion hV_disj]
    exact Finset.card_le_card (fun x hx => by
      rcases Finset.mem_biUnion.mp hx with ⟨i, _, hxi⟩; exact (Finset.mem_filter.mp hxi).2)
  have hL_le_deg : ∀ i ∈ J, (L_out i).card ≤ (delIntEdgesList ctx.G ctx.Ks).degree (cB ⟨i, 0⟩) := fun i hi => by
    have hc0K : cB ⟨i, 0⟩ ∈ K := hJ_ctr i hi
    rw [← (delIntEdgesList ctx.G ctx.Ks).card_neighborFinset_eq_degree]
    refine Finset.card_le_card (fun y hy => ?_)
    rcases Finset.mem_filter.mp hy with ⟨hyim, hnotK⟩
    rcases Finset.mem_image.mp hyim with ⟨l, _, rfl⟩
    have hGadj : ctx.G.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) :=
      hBle (cB.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩))
    refine (mem_neighborFinset ..).mpr ((delIntEdgesList_adj_iff ctx.G ctx.Ks _ _).mpr ⟨hGadj, fun K' hK'm hboth => ?_⟩)
    by_cases hKe : K' = K
    · exact hnotK (hKe ▸ hboth.2)
    · exact Finset.disjoint_left.mp (ctx.hdisj.forall hK'm hK hKe) hboth.1 hc0K
  have hinj_c : Set.InjOn (fun i : Fin b.length => cB ⟨i, 0⟩) (J : Set (Fin b.length)) :=
    fun _ _ _ _ h => congrArg Sigma.fst (cB.injective h)
  have hsum_L : ∑ i ∈ J, (L_out i).card ≤ bdryDef ctx.G ctx.D K := by
    calc ∑ i ∈ J, (L_out i).card
        ≤ ∑ i ∈ J, (delIntEdgesList ctx.G ctx.Ks).degree (cB ⟨i, 0⟩) := Finset.sum_le_sum hL_le_deg
      _ = ∑ x ∈ J.image (fun i => cB ⟨i, 0⟩), (delIntEdgesList ctx.G ctx.Ks).degree x :=
          (Finset.sum_image (f := fun x => (delIntEdgesList ctx.G ctx.Ks).degree x) hinj_c).symm
      _ ≤ ∑ x ∈ K, (delIntEdgesList ctx.G ctx.Ks).degree x := Finset.sum_le_sum_of_subset (fun x hx => by
          rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩; exact hJ_ctr i hi)
      _ ≤ bdryDef ctx.G ctx.D K := sum_degree_delIntEdgesList_le_bdryDef hK (ctx.hcomp K hK)
  have htot := Finset.sum_le_sum hper
  rw [Finset.sum_const, smul_eq_mul, mul_comm J.card, Finset.sum_add_distrib] at htot
  omega

lemma red_D_star_center_mem_mb {ctx : CaseIICtx} {a : List ℕ}
    {Ks_B : Finset (Finset (Fin ctx.N))} {U_B : Finset (Fin ctx.N)}
    {R : SimpleGraph (Fin ctx.N)} (hR_le : R ≤ ctx.G)
    (hB_K : ∀ K ∈ Ks_B, ∀ u v, R.Adj u v → ¬ (u ∈ K ∧ v ∈ K))
    (hB_U : ∀ u v, R.Adj u v → u ∉ U_B ∧ v ∉ U_B)
    (cR : (starForestL a).Copy R)
    (i : Fin a.length) (hDi : ctx.D ≤ a[i])
    (hnoX : ¬ ∃ j : Fin (a[i] + 1), cR ⟨i, j⟩ ∈ ctx.X \ U_B) :
    ∃ K ∈ ctx.Ks.toFinset \ Ks_B,
      cR ⟨i, 0⟩ ∈ K ∧ ¬ (∀ x ∈ K, x ∈ U_B ∨ ∃ v ∈ U_B, ctx.G.Adj v x) := by
  have hD5 := ctx.hD5
  have hleaf_inj : Function.Injective (fun l : Fin a[i] => cR ⟨i, l.succ⟩) :=
    fun _ _ heq => Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cR.injective heq)).2)
  have hRadj : ∀ l : Fin a[i], R.Adj (cR ⟨i, 0⟩) (cR ⟨i, l.succ⟩) := fun l =>
    cR.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
  have hnotU : ∀ j : Fin (a[i] + 1), cR ⟨i, j⟩ ∉ U_B := fun j hj => by
    by_cases hj0 : j.val = 0
    · have h0 : j = 0 := Fin.ext hj0; rw [h0] at hj
      let l0 : Fin a[i] := ⟨0, by omega⟩
      exact (hB_U _ _ (hRadj l0)).1 hj
    · let l : Fin a[i] := ⟨j.val - 1, by omega⟩
      have hl : j = l.succ := Fin.ext (by dsimp [l]; omega)
      rw [hl] at hj; exact (hB_U _ _ (hRadj l)).2 hj
  have hnotX_all : ∀ j : Fin (a[i] + 1), cR ⟨i, j⟩ ∉ ctx.X := fun j hj =>
    hnoX ⟨j, Finset.mem_sdiff.mpr ⟨hj, hnotU j⟩⟩
  have hnot_dom : ¬ (∃ v ∈ U_B, ctx.G.Adj v (cR ⟨i, 0⟩)) := by
    rintro ⟨v, hvU, hvadj⟩
    let L := (Finset.univ : Finset (Fin a[i])).image (fun l => cR ⟨i, l.succ⟩)
    have hv_notL : v ∉ L := by
      intro hvL; rcases Finset.mem_image.mp hvL with ⟨l, _, rfl⟩; exact hnotU l.succ hvU
    have hsub : insert v L ⊆ ctx.G.neighborFinset (cR ⟨i, 0⟩) := by
      intro y hy; rcases Finset.mem_insert.mp hy with rfl | hyL
      · exact (mem_neighborFinset ..).mpr hvadj.symm
      · rcases Finset.mem_image.mp hyL with ⟨l, _, rfl⟩
        exact (mem_neighborFinset ..).mpr (hR_le (hRadj l))
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hv_notL, Finset.card_image_of_injective _ hleaf_inj,
        Finset.card_univ, Fintype.card_fin, ctx.G.card_neighborFinset_eq_degree] at hc
    have := ctx.hdegG (cR ⟨i, 0⟩); omega
  by_cases hexK : ∃ K ∈ ctx.Ks.toFinset \ Ks_B, cR ⟨i, 0⟩ ∈ K
  · rcases hexK with ⟨K, hKm, h0K⟩
    refine ⟨K, hKm, h0K, fun hdom => ?_⟩
    rcases hdom (cR ⟨i, 0⟩) h0K with h0U | hnbU
    · exact hnotU 0 h0U
    · exact hnot_dom hnbU
  · exfalso
    have hsub : (Finset.univ : Finset (Fin a[i])).image (fun l => cR ⟨i, l.succ⟩) ⊆
        ctx.H.neighborFinset (cR ⟨i, 0⟩) := by
      intro y hy; rcases Finset.mem_image.mp hy with ⟨l, _, rfl⟩
      refine (mem_neighborFinset ..).mpr ⟨(delIntEdgesList_adj_iff ctx.G ctx.Ks _ _).mpr
        ⟨hR_le (hRadj l), fun K hKm ⟨h0K, hlK⟩ => ?_⟩, hnotX_all 0, hnotX_all l.succ⟩
      by_cases hKB : K ∈ Ks_B
      · exact hB_K K hKB _ _ (hRadj l) ⟨h0K, hlK⟩
      · exact hexK ⟨K, Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hKm, hKB⟩, h0K⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hleaf_inj, Finset.card_univ, Fintype.card_fin,
        ctx.H.card_neighborFinset_eq_degree] at hc
    have hdeg_H : ctx.H.degree (cR ⟨i, 0⟩) ≤ ctx.D - 1 := ctx.hdegH (cR ⟨i, 0⟩)
    omega

/-- Helper: under Red = `E(Ks_R)` ∪ all edges incident to `U_R`, any Blue star of size `≥ D`
not hitting `X \ U_R` cannot be centered in a `U_R`-dominated component, in `Ks_R`, or outside `⋃ Ks`. -/
lemma blue_D_star_center_mem {ctx : CaseIICtx} {b : List ℕ}
    {Ks_R : Finset (Finset (Fin ctx.N))} {U_R : Finset (Fin ctx.N)}
    {R : SimpleGraph (Fin ctx.N)}
    (hR_K : ∀ K ∈ Ks_R, ∀ u v, ctx.G.Adj u v → u ∈ K → v ∈ K → R.Adj u v)
    (hR_U : ∀ u v, ctx.G.Adj u v → (u ∈ U_R ∨ v ∈ U_R) → R.Adj u v)
    (cB : (starForestL b).Copy (ctx.G \ R))
    (i : Fin b.length) (hDi : ctx.D ≤ b[i])
    (hnoX : ¬ ∃ j : Fin (b[i] + 1), cB ⟨i, j⟩ ∈ ctx.X \ U_R) :
    ∃ K ∈ ctx.Ks.toFinset \ Ks_R,
      cB ⟨i, 0⟩ ∈ K ∧ ¬ (∀ x ∈ K, x ∈ U_R ∨ ∃ v ∈ U_R, ctx.G.Adj v x) := by
  exact red_D_star_center_mem_mb (Ks_B := Ks_R) (U_B := U_R) sdiff_le
    (fun K hK u v h huv => h.2 (hR_K K hK u v h.1 huv.1 huv.2))
    (fun u v h => ⟨fun hu => h.2 (hR_U u v h.1 (Or.inl hu)),
      fun hv => h.2 (hR_U u v h.1 (Or.inr hv))⟩) cB i hDi hnoX

/-! ### 4. `fitBdry_k0_bothFit_Ma_WD_small`: `a_{x₁}.length ≤ w.W₁` Corner Case -/

/-- Greedy `S ⊆ Ks₁` + 3-option `K₀` bound: for any `(a₁, b₁) ∈ ctx.F` with `a₁.length ≤ w.W₁`,
`a₁.length + countGe b₁ ctx.D - 1 ≤ w.W₁ + cap* + capK2 + ctx.X.card`. -/
lemma fitBdry_k0_bothFit_WD_small_cap {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    {a₁ b₁ : List ℕ} (hmem₁ : (a₁, b₁) ∈ ctx.F) (ha₁ : IsValidSeq a₁) (hb₁ : IsValidSeq b₁)
    (ha₁_le : a₁.length ≤ w.W₁) :
    a₁.length + countGe b₁ ctx.D - 1 ≤
      w.W₁ + (w.K_star.card + w.b_star) / (ctx.D + 1) +
        (∑ K ∈ (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁, (K.card + bdryDef ctx.G ctx.D K) / (ctx.D + 1)) +
        ctx.X.card := by
  have hD5 := ctx.hD5
  have ha₁_pos : 1 ≤ a₁.length := isValidSeq_length_pos ha₁
  set Ks₂ := (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁
  set cap_s := (w.K_star.card + w.b_star) / (ctx.D + 1)
  set capK2 := ∑ K ∈ Ks₂, (K.card + bdryDef ctx.G ctx.D K) / (ctx.D + 1)
  -- Pick maximal `S ⊆ w.Ks₁` with `∑ K ∈ S, K.card / 2 < a₁.length`:
  let Cands := w.Ks₁.powerset.filter (fun S => ∑ K ∈ S, K.card / 2 < a₁.length)
  have hCands_ne : Cands.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, by simp; omega⟩⟩
  obtain ⟨S, hSm, hSmax⟩ := Finset.exists_max_image Cands Finset.card hCands_ne
  have hS_sub : S ⊆ w.Ks₁ := Finset.mem_powerset.mp (Finset.mem_filter.mp hSm).1
  have hWS_lt : ∑ K ∈ S, K.card / 2 < a₁.length := (Finset.mem_filter.mp hSm).2
  set W_S := ∑ K ∈ S, K.card / 2
  have hdiff_ne : (w.Ks₁ \ S).Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    have heq : S = w.Ks₁ := Finset.Subset.antisymm hS_sub hemp
    dsimp only [W_S] at hWS_lt; rw [heq] at hWS_lt; change w.W₁ < a₁.length at hWS_lt; omega
  obtain ⟨K₀, hK₀_diff⟩ := hdiff_ne
  have hK₀_Ks₁ : K₀ ∈ w.Ks₁ := (Finset.mem_sdiff.mp hK₀_diff).1
  have hK₀_notS : K₀ ∉ S := (Finset.mem_sdiff.mp hK₀_diff).2
  have hK₀_mem : K₀ ∈ ctx.Ks := List.mem_toFinset.mp (Finset.mem_erase.mp (w.hKs₁ hK₀_Ks₁)).2
  have hK₀_max : a₁.length ≤ W_S + K₀.card / 2 := by
    by_contra hlt; push Not at hlt
    have hins_mem : insert K₀ S ∈ Cands := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset hK₀_Ks₁ hS_sub),
       by rw [Finset.sum_insert hK₀_notS]; omega⟩
    have hle := hSmax (insert K₀ S) hins_mem
    rw [Finset.card_insert_of_notMem hK₀_notS] at hle; omega
  set w₀ := K₀.card / 2
  set b₀ := bdryDef ctx.G ctx.D K₀
  set cap₀ := (K₀.card + b₀) / (ctx.D + 1)
  set r₀ := a₁.length - 1 - W_S
  have hKb₀ := ctx.hK_bounds hK₀_mem
  rcases (ctx.hcomp K₀ hK₀_mem).hodd with ⟨_, hm₀⟩
  have hK₀_card : K₀.card = 2 * w₀ + 1 := by omega
  have hr₀_lt : r₀ < w₀ := by omega
  -- Helper: given any `U₀ ⊆ K₀` with `U₀.card ≤ r₀`, putting `E(S) ∪ E(U₀)` in Red gives a Blue `b₁`:
  have hblue_of_U₀ : ∀ U₀ : Finset (Fin ctx.N), U₀ ⊆ K₀ → U₀.card ≤ r₀ →
      countGe b₁ ctx.D ≤
        min cap₀ (K₀.filter (fun x => x ∉ U₀ ∧ ∀ v ∈ U₀, ¬ ctx.G.Adj v x)).card +
        (∑ K ∈ (w.Ks₁ \ S).erase K₀, (K.card + bdryDef ctx.G ctx.D K) / (ctx.D + 1)) +
        cap_s + capK2 + ctx.X.card := fun U₀ hU₀_sub hU₀_card => by
    let R := componentCoverEdges ctx.G S U₀
    rcases ctx.hG (a₁, b₁) hmem₁ R (fun _ _ h => h.1) with ⟨⟨cR⟩⟩ | ⟨⟨cB⟩⟩
    · exfalso
      let J_S := Finset.univ.filter (fun i : Fin a₁.length =>
        ∃ K ∈ S, ∃ j : Fin a₁[i], cR ⟨i, 0⟩ ∈ K ∧ cR ⟨i, j.succ⟩ ∈ K)
      let J_U := Finset.univ.filter (fun i : Fin a₁.length => ∃ j : Fin (a₁[i] + 1), cR ⟨i, j⟩ ∈ U₀)
      have hJS : J_S.card ≤ W_S := card_stars_using_Ks_le_fb cR S
      have hJU : J_U.card ≤ U₀.card :=
        card_stars_hitting_set_le_fb (Fin.pos (cR ⟨⟨0, ha₁_pos⟩, 0⟩)) cR J_U U₀
          (fun i hi => (Finset.mem_filter.mp hi).2)
      have hcov : (Finset.univ : Finset (Fin a₁.length)) ⊆ J_S ∪ J_U := fun i _ => by
        let l0 : Fin a₁[i] := ⟨0, isValidSeq_pos ha₁ i⟩
        have hRadj : R.Adj (cR ⟨i, 0⟩) (cR ⟨i, l0.succ⟩) :=
          cR.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
        rcases hRadj.2 with ⟨K, hK, h0, hl⟩ | h0 | hl
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, K, hK, l0, h0, hl⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, h0⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l0.succ, hl⟩)
      have hc := le_trans (Finset.card_le_card hcov) (Finset.card_union_le ..)
      rw [Finset.card_univ, Fintype.card_fin] at hc; omega
    · let BigB := Finset.univ.filter (fun i : Fin b₁.length => ctx.D ≤ b₁[i])
      let J_X := BigB.filter (fun i => ∃ j : Fin (b₁[i] + 1), cB ⟨i, j⟩ ∈ ctx.X)
      let J_K := fun K : Finset (Fin ctx.N) => BigB.filter (fun i => cB ⟨i, 0⟩ ∈ K)
      have hJX : J_X.card ≤ ctx.X.card :=
        card_stars_hitting_set_le_fb (Fin.pos (cB ⟨⟨0, isValidSeq_length_pos hb₁⟩, 0⟩)) cB J_X ctx.X
          (fun i hi => (Finset.mem_filter.mp hi).2)
      have hJK_cap : ∀ K ∈ ctx.Ks, (J_K K).card ≤ (K.card + bdryDef ctx.G ctx.D K) / (ctx.D + 1) := fun K hK =>
        (Nat.le_div_iff_mul_le (by omega)).mpr (by
          rw [mul_comm]
          exact card_D_stars_centered_in_K_le (B := ctx.G \ R) (fun _ _ h => h.1) cB hK (J_K K)
            (fun i hi => (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2)
            (fun i hi => (Finset.mem_filter.mp hi).2))
      have hJK0_unc : (J_K K₀).card ≤ (K₀.filter (fun x => x ∉ U₀ ∧ ∀ v ∈ U₀, ¬ ctx.G.Adj v x)).card := by
        have hinj : Set.InjOn (fun i : Fin b₁.length => cB ⟨i, 0⟩) (J_K K₀ : Set (Fin b₁.length)) :=
          fun _ _ _ _ h => congrArg Sigma.fst (cB.injective h)
        rw [← Finset.card_image_of_injOn hinj]
        refine Finset.card_le_card (fun x hx => ?_)
        rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
        have hDi : ctx.D ≤ b₁[i] := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
        have h0K₀ : cB ⟨i, 0⟩ ∈ K₀ := (Finset.mem_filter.mp hi).2
        have hBadj : ∀ l : Fin b₁[i], (ctx.G \ R).Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) := fun l =>
          cB.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
        have hnotU0 : cB ⟨i, 0⟩ ∉ U₀ := fun h0 => by
          let l0 : Fin b₁[i] := ⟨0, by omega⟩
          exact (hBadj l0).2 ⟨(hBadj l0).1, Or.inr (Or.inl h0)⟩
        refine Finset.mem_filter.mpr ⟨h0K₀, hnotU0, fun v hvU hadj => ?_⟩
        have hleaf_inj : Function.Injective (fun l : Fin b₁[i] => cB ⟨i, l.succ⟩) :=
          fun _ _ heq => Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cB.injective heq)).2)
        let L := (Finset.univ : Finset (Fin b₁[i])).image (fun l => cB ⟨i, l.succ⟩)
        have hv_notL : v ∉ L := fun hvL => by
          rcases Finset.mem_image.mp hvL with ⟨l, _, rfl⟩
          exact (hBadj l).2 ⟨(hBadj l).1, Or.inr (Or.inr hvU)⟩
        have hsub : insert v L ⊆ ctx.G.neighborFinset (cB ⟨i, 0⟩) := fun y hy => by
          rcases Finset.mem_insert.mp hy with rfl | hyL
          · exact (mem_neighborFinset ..).mpr hadj.symm
          · rcases Finset.mem_image.mp hyL with ⟨l, _, rfl⟩; exact (mem_neighborFinset ..).mpr (hBadj l).1
        have hc := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hv_notL, Finset.card_image_of_injective _ hleaf_inj,
            Finset.card_univ, Fintype.card_fin, ctx.G.card_neighborFinset_eq_degree] at hc
        have := ctx.hdegG (cB ⟨i, 0⟩); omega
      have hJK0 : (J_K K₀).card ≤ min cap₀ (K₀.filter (fun x => x ∉ U₀ ∧ ∀ v ∈ U₀, ¬ ctx.G.Adj v x)).card :=
        le_min (hJK_cap K₀ hK₀_mem) hJK0_unc
      set Rest := (w.Ks₁ \ S).erase K₀
      have hBig_sub : BigB ⊆ J_X ∪ (J_K K₀ ∪ (Rest.biUnion J_K ∪ (J_K w.K_star ∪ Ks₂.biUnion J_K))) := by
        intro i hi
        by_cases hhitX : ∃ j : Fin (b₁[i] + 1), cB ⟨i, j⟩ ∈ ctx.X
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, hhitX⟩)
        · refine Finset.mem_union_right _ ?_
          have hnoX : ¬ ∃ j : Fin (b₁[i] + 1), cB ⟨i, j⟩ ∈ ctx.X \ U₀ := fun ⟨j, hj⟩ =>
            hhitX ⟨j, (Finset.mem_sdiff.mp hj).1⟩
          obtain ⟨K, hKm, h0K, _⟩ := blue_D_star_center_mem (Ks_R := S) (U_R := U₀) (R := R)
            (fun K hK _ _ hG hu hv => ⟨hG, Or.inl ⟨K, hK, hu, hv⟩⟩)
            (fun _ _ hG hU => ⟨hG, Or.inr hU⟩) cB i (Finset.mem_filter.mp hi).2 hnoX
          rcases Finset.mem_sdiff.mp hKm with ⟨hK_all, hnotS⟩
          by_cases hKK0 : K = K₀
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, hKK0 ▸ h0K⟩)
          · refine Finset.mem_union_right _ ?_
            by_cases hK1 : K ∈ w.Ks₁
            · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
                ⟨K, Finset.mem_erase.mpr ⟨hKK0, Finset.mem_sdiff.mpr ⟨hK1, hnotS⟩⟩, Finset.mem_filter.mpr ⟨hi, h0K⟩⟩)
            · refine Finset.mem_union_right _ ?_
              by_cases hKs : K = w.K_star
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, hKs ▸ h0K⟩)
              · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
                  ⟨K, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hKs, hK_all⟩, hK1⟩, Finset.mem_filter.mpr ⟨hi, h0K⟩⟩)
      have hRest_le : (Rest.biUnion J_K).card ≤ ∑ K ∈ Rest, (K.card + bdryDef ctx.G ctx.D K) / (ctx.D + 1) :=
        le_trans Finset.card_biUnion_le (Finset.sum_le_sum (fun K hK =>
          hJK_cap K (List.mem_toFinset.mp (Finset.mem_erase.mp (w.hKs₁ (Finset.mem_sdiff.mp (Finset.mem_erase.mp hK).2).1)).2)))
      have hKs2_le : (Ks₂.biUnion J_K).card ≤ capK2 :=
        le_trans Finset.card_biUnion_le (Finset.sum_le_sum (fun K hK =>
          hJK_cap K (List.mem_toFinset.mp (Finset.mem_erase.mp (Finset.mem_sdiff.mp hK).1).2)))
      have hKs_le : (J_K w.K_star).card ≤ cap_s := hJK_cap w.K_star w.hK
      rw [countGe_eq_card_fin]
      change BigB.card ≤ _
      have h1 := Finset.card_le_card hBig_sub
      have h2 := Finset.card_union_le J_X (J_K K₀ ∪ (Rest.biUnion J_K ∪ (J_K w.K_star ∪ Ks₂.biUnion J_K)))
      have h3 := Finset.card_union_le (J_K K₀) (Rest.biUnion J_K ∪ (J_K w.K_star ∪ Ks₂.biUnion J_K))
      have h4 := Finset.card_union_le (Rest.biUnion J_K) (J_K w.K_star ∪ Ks₂.biUnion J_K)
      have h5 := Finset.card_union_le (J_K w.K_star) (Ks₂.biUnion J_K)
      omega
  -- For every `K ∈ (w.Ks₁ \ S).erase K₀`, `cap(K) ≤ K.card / 2`:
  have hRest_cap : ∑ K ∈ (w.Ks₁ \ S).erase K₀, (K.card + bdryDef ctx.G ctx.D K) / (ctx.D + 1) ≤
      ∑ K ∈ (w.Ks₁ \ S).erase K₀, K.card / 2 := Finset.sum_le_sum (fun K hK => by
    have hKm : K ∈ ctx.Ks :=
      List.mem_toFinset.mp (Finset.mem_erase.mp (w.hKs₁ (Finset.mem_sdiff.mp (Finset.mem_erase.mp hK).2).1)).2
    have hb := ctx.hK_bounds hKm
    exact Nat.div_le_of_le_mul (by
      have : 6 * (K.card / 2) ≤ (ctx.D + 1) * (K.card / 2) := Nat.mul_le_mul_right _ (by omega); omega))
  have hW1_split : W_S + w₀ + ∑ K ∈ (w.Ks₁ \ S).erase K₀, K.card / 2 = w.W₁ := by
    have h1 := Finset.sum_sdiff hS_sub (f := fun K : Finset (Fin ctx.N) => K.card / 2)
    have h2 : ∑ K ∈ w.Ks₁ \ S, K.card / 2 = w₀ + ∑ K ∈ (w.Ks₁ \ S).erase K₀, K.card / 2 := by
      rw [← Finset.add_sum_erase _ _ hK₀_diff]
    dsimp only [TrappedWitness.W₁, W_S] at *; omega
  -- Choose `U₀ ⊆ K₀` with `U₀.card ≤ r₀` and `r₀ + min cap₀ uncovered ≤ w₀` (3-option check):
  suffices hU₀_ex : ∃ U₀ ⊆ K₀, U₀.card ≤ r₀ ∧
      r₀ + min cap₀ (K₀.filter (fun x => x ∉ U₀ ∧ ∀ v ∈ U₀, ¬ ctx.G.Adj v x)).card ≤ w₀ by
    obtain ⟨U₀, hU₀_sub, hU₀_card, hU₀_ok⟩ := hU₀_ex
    have hb := hblue_of_U₀ U₀ hU₀_sub hU₀_card
    have ha1_eq : a₁.length - 1 = W_S + r₀ := by omega
    omega
  by_cases hopt1 : r₀ + cap₀ ≤ w₀
  · exact ⟨∅, Finset.empty_subset _, by simp, by have := Nat.min_le_left cap₀ (K₀.filter (fun x => x ∉ (∅ : Finset (Fin ctx.N)) ∧ ∀ v ∈ (∅ : Finset (Fin ctx.N)), ¬ ctx.G.Adj v x)).card; omega⟩
  · obtain ⟨_, hdeg4₀, hdef₀, hsum_deg₀⟩ := fitBdry_K_deg_props ctx hK₀_mem
    obtain ⟨U_full, hUf_sub, hUf_dom, hUf_card⟩ := exists_dom_set_deg5 ctx.G K₀ b₀ hdeg4₀ hdef₀
    by_cases hopt2 : U_full.card ≤ r₀
    · refine ⟨U_full, hUf_sub, hopt2, ?_⟩
      have hunc0 : (K₀.filter (fun x => x ∉ U_full ∧ ∀ v ∈ U_full, ¬ ctx.G.Adj v x)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro x hx; rcases Finset.mem_filter.mp hx with ⟨hxK, hxnot, hno⟩
        rcases hUf_dom x hxK with h1 | ⟨v, hv, hadj⟩
        · exact hxnot h1
        · exact hno v hv hadj
      rw [hunc0]; omega
    · -- Option 3: partial domination on `K₀` with `Y = w₀ + 1 - r₀` (or `w₀ - r₀` if `6 * Y = 2 * w₀ + 2`):
      have hcap0_mul : (ctx.D + 1) * cap₀ ≤ 2 * w₀ + 1 + b₀ := by
        rw [← hK₀_card]; exact Nat.mul_div_le ..
      have h6_cap0 : 6 * cap₀ ≤ 2 * w₀ + 1 + b₀ :=
        le_trans (Nat.mul_le_mul_right _ (by omega)) hcap0_mul
      by_cases h6Y : 6 * (w₀ + 1 - r₀) ≤ K₀.card
      · obtain ⟨U_p, hUp_sub, hUp_unc, hUp_card⟩ :=
          exists_partial_dom_set_deg5 ctx.G K₀ b₀ hsum_deg₀ (by omega : 1 ≤ w₀ + 1 - r₀) h6Y
        have hUp_le : U_p.card ≤ r₀ := by
          have hb_le : 3 * b₀ < ctx.D := hKb₀.1
          have h2w : ctx.D ≤ 2 * w₀ := by omega
          by_cases hw_sm : w₀ ≤ 6
          · interval_cases w₀ <;> omega
          · omega
        exact ⟨U_p, hUp_sub, hUp_le, by omega⟩
      · -- Only possible when `D = 5, b₀ = 1, 6 * (w₀ + 1 - r₀) = 2 * w₀ + 2`; use `Y' = w₀ - r₀`:
        have hD5eq : ctx.D = 5 := by
          have hb_lt : 3 * b₀ < ctx.D := hKb₀.1
          have hpar := (ctx.hcomp K₀ hK₀_mem).hb_par
          have hk_ge2 : 2 ≤ w₀ + 1 - r₀ := by omega
          have hk_cap : w₀ + 1 - r₀ ≤ cap₀ := by omega
          have hDk : (ctx.D + 1) * (w₀ + 1 - r₀) ≤ 2 * w₀ + 1 + b₀ :=
            le_trans (Nat.mul_le_mul_left _ hk_cap) hcap0_mul
          by_contra hne
          by_cases hD6 : ctx.D = 6
          · have hb0 : b₀ = 0 := by omega
            have h7k : 7 * (w₀ + 1 - r₀) ≤ 2 * w₀ + 1 := by rw [hD6, hb0] at hDk; omega
            omega
          · have hD7 : 7 ≤ ctx.D := by omega
            have hdiff : (ctx.D - 5) * (w₀ + 1 - r₀) + 6 * (w₀ + 1 - r₀) = (ctx.D + 1) * (w₀ + 1 - r₀) := by
              rw [← Nat.add_mul]; congr 1; omega
            have h2diff : 2 * (ctx.D - 5) ≤ (ctx.D - 5) * (w₀ + 1 - r₀) := by
              rw [mul_comm 2]; exact Nat.mul_le_mul_left _ hk_ge2
            omega
        have hb0_1 : b₀ = 1 := by
          have := hKb₀.1; have := (ctx.hcomp K₀ hK₀_mem).hb_par; omega
        have h6Y' : 6 * (w₀ - r₀) ≤ K₀.card := by omega
        obtain ⟨U_p, hUp_sub, hUp_unc, hUp_card⟩ :=
          exists_partial_dom_set_deg5 ctx.G K₀ b₀ hsum_deg₀ (by omega : 1 ≤ w₀ - r₀) h6Y'
        have hUp_le : U_p.card ≤ r₀ := by omega
        exact ⟨U_p, hUp_sub, hUp_le, by omega⟩

/-- Arithmetic core for `fitBdry_k0_bothFit_Ma_WD_small`: NO domination hypothesis on `s` needed! -/
lemma fitBdry_k0_bothFit_WD_small_arith {D w b s S_lo S_hi B_hi z2 Z_hi : ℕ}
    (hD5 : 5 ≤ D) (h3b : 3 * b < D) (hD2w : D ≤ 2 * w)
    (hs_le : s ≤ w)
    (hpack : (D / 2 + 1) * S_lo + (D / 2 - 1) * S_hi ≤
      (D / 2 - 1) * (w + 1 + (w + 1 - s) + b + z2))
    (hmaxcut : S_hi ≤ (D - 1 - D / 2) * (w + 1 - s) + B_hi + Z_hi)
    (hBhi : 2 * B_hi ≤ (b + 1) * b) :
    S_lo + S_hi ≤ (D - 2) * (w + 1 - s) + (w - (2 * w + 1 + b) / (D + 1)) + 1 + z2 + Z_hi := by
  set c := w + 1 - s
  set m := D / 2
  set cap := (2 * w + 1 + b) / (D + 1)
  have hm2 : 2 ≤ m := by omega
  have hc1 : 1 ≤ c := by omega
  have hcap_mul : (D + 1) * cap ≤ 2 * w + 1 + b := Nat.mul_div_le ..
  have hcap_le : cap ≤ w := Nat.div_le_of_le_mul (by
    have : 6 * w ≤ (D + 1) * w := Nat.mul_le_mul_right w (by omega); omega)
  have hcore : (m + 1) * (S_lo + S_hi) ≤
      (m - 1) * (w + 1 + c + b) + 2 * ((D - 1 - m) * c + B_hi) + (m - 1) * z2 + 2 * Z_hi := by
    have h1 : (m + 1) * (S_lo + S_hi) = ((m + 1) * S_lo + (m - 1) * S_hi) + 2 * S_hi := by
      have hm_eq : m + 1 = (m - 1) + 2 := by omega
      calc (m + 1) * (S_lo + S_hi) = (m + 1) * S_lo + ((m - 1) + 2) * S_hi := by rw [← hm_eq]; ring
        _ = ((m + 1) * S_lo + (m - 1) * S_hi) + 2 * S_hi := by ring
    have h2 : 2 * S_hi ≤ 2 * ((D - 1 - m) * c + B_hi + Z_hi) := Nat.mul_le_mul_left 2 hmaxcut
    have h3 : (m - 1) * (w + 1 + c + b + z2) = (m - 1) * (w + 1 + c + b) + (m - 1) * z2 := by ring
    have h4 : 2 * ((D - 1 - m) * c + B_hi + Z_hi) = 2 * ((D - 1 - m) * c + B_hi) + 2 * Z_hi := by ring
    omega
  have hcoeff : (m + 1) * (D - 2) = (m - 1) + 2 * (D - 1 - m) + (m - 1) * (D - 1) := by
    zify [show 2 ≤ D by omega, show 1 ≤ D by omega, show 1 ≤ m by omega, show m ≤ D - 1 by omega]; ring
  suffices hmain : (m - 1) * (w + 1 + b) + 2 * B_hi ≤
      (m - 1) * (D - 1) * c + (m + 1) * (w - cap) + (m + 1) + m by
    have hz_le : (m - 1) * z2 + 2 * Z_hi ≤ (m + 1) * (z2 + Z_hi) := by
      rw [Nat.mul_add]
      exact Nat.add_le_add (Nat.mul_le_mul_right z2 (by omega)) (Nat.mul_le_mul_right Z_hi (by omega))
    have hrhs : (m + 1) * ((D - 2) * c + (w - cap) + 1 + z2 + Z_hi) + m =
        ((m - 1) * c + 2 * ((D - 1 - m) * c) + (m - 1) * (D - 1) * c +
          (m + 1) * (w - cap) + (m + 1) + m) + (m + 1) * (z2 + Z_hi) := by
      have hc' : (m + 1) * (D - 2) * c = ((m - 1) + 2 * (D - 1 - m) + (m - 1) * (D - 1)) * c :=
        congrArg (· * c) hcoeff
      calc (m + 1) * ((D - 2) * c + (w - cap) + 1 + z2 + Z_hi) + m
          = (m + 1) * (D - 2) * c + (m + 1) * (w - cap) + (m + 1) + m + (m + 1) * (z2 + Z_hi) := by ring
        _ = ((m - 1) + 2 * (D - 1 - m) + (m - 1) * (D - 1)) * c + (m + 1) * (w - cap) +
            (m + 1) + m + (m + 1) * (z2 + Z_hi) := by rw [hc']
        _ = ((m - 1) * c + 2 * ((D - 1 - m) * c) + (m - 1) * (D - 1) * c +
            (m + 1) * (w - cap) + (m + 1) + m) + (m + 1) * (z2 + Z_hi) := by ring
    have hexp : (m - 1) * (w + 1 + c + b) + 2 * ((D - 1 - m) * c + B_hi) =
        (m - 1) * c + 2 * ((D - 1 - m) * c) + ((m - 1) * (w + 1 + b) + 2 * B_hi) := by ring
    have hfin : (m + 1) * (S_lo + S_hi) ≤
        (m + 1) * ((D - 2) * c + (w - cap) + 1 + z2 + Z_hi) + m := by omega
    have hdiv : S_lo + S_hi ≤ ((m + 1) * ((D - 2) * c + (w - cap) + 1 + z2 + Z_hi) + m) / (m + 1) :=
      (Nat.le_div_iff_mul_le (by omega : 0 < m + 1)).mpr (by rw [mul_comm]; exact hfin)
    rw [Nat.mul_add_div (by omega : 0 < m + 1), Nat.div_eq_of_lt (by omega : m < m + 1), add_zero] at hdiv
    exact hdiv
  clear hpack hmaxcut hcore hcoeff S_lo S_hi z2 Z_hi
  have h1c : (m - 1) * (D - 1) ≤ (m - 1) * (D - 1) * c := Nat.le_mul_of_pos_right _ hc1
  -- Bound `2 * B_hi ≤ (b + 1) * b` and `(D + 1) * (w - cap) ≥ (D - 1) * w - 1 - b`:
  have hDcap : (D - 1) * w ≤ (D + 1) * (w - cap) + 1 + b := by
    have hsub : (D + 1) * (w - cap) + (D + 1) * cap = (D + 1) * w := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hcap_le]
    have h2 : (D - 1) * w + 2 * w = (D + 1) * w := by
      rw [← Nat.add_mul]; congr 1; omega
    omega
  by_cases hD8 : D ≤ 8
  · have hBhi_D : 2 * B_hi ≤ ((D - 1) / 3 + 1) * ((D - 1) / 3) :=
      le_trans hBhi (Nat.mul_le_mul (by omega) (by omega))
    have hm_def : m = D / 2 := rfl
    rw [hm_def] at *
    clear hm_def hm2 m hBhi h1c
    interval_cases D <;> omega
  · have hD9 : 9 ≤ D := by omega
    have hm4 : 4 ≤ m := by omega
    have hBhi_le : 2 * B_hi ≤ (m - 1) * b :=
      le_trans hBhi (Nat.mul_le_mul_right b (by omega))
    -- Multiply goal by `D + 1` and compare:
    suffices hmul : (D + 1) * ((m - 1) * (w + 1 + b) + 2 * B_hi) ≤
        (D + 1) * ((m - 1) * (D - 1) + (m + 1) * (w - cap) + (m + 1) + m) by
      have := Nat.le_of_mul_le_mul_left hmul (by omega : 0 < D + 1); omega
    have hLHS : (D + 1) * ((m - 1) * (w + 1 + b) + 2 * B_hi) ≤
        (D + 1) * (m - 1) * w + (D + 1) * (m - 1) + 2 * (D + 1) * (m - 1) * b := by
      have h1 : (m - 1) * (w + 1 + b) + 2 * B_hi ≤ (m - 1) * w + (m - 1) + 2 * ((m - 1) * b) := by
        have : (m - 1) * (w + 1 + b) = (m - 1) * w + (m - 1) + (m - 1) * b := by ring
        linarith
      have h2 := Nat.mul_le_mul_left (D + 1) h1
      have h3 : (D + 1) * ((m - 1) * w + (m - 1) + 2 * ((m - 1) * b)) =
          (D + 1) * (m - 1) * w + (D + 1) * (m - 1) + 2 * (D + 1) * (m - 1) * b := by ring
      omega
    have hRHS : (m + 1) * ((D - 1) * w) + (D + 1) * (m - 1) * (D - 1) ≤
        (D + 1) * ((m - 1) * (D - 1) + (m + 1) * (w - cap) + (m + 1) + m) + (m + 1) * (1 + b) := by
      have h1 := Nat.mul_le_mul_left (m + 1) hDcap
      have h2 : (m + 1) * ((D + 1) * (w - cap) + 1 + b) =
          (D + 1) * ((m + 1) * (w - cap)) + (m + 1) * (1 + b) := by ring
      have h3 : (D + 1) * ((m - 1) * (D - 1) + (m + 1) * (w - cap) + (m + 1) + m) =
          (D + 1) * (m - 1) * (D - 1) + (D + 1) * ((m + 1) * (w - cap)) + (D + 1) * (2 * m + 1) := by ring
      omega
    -- Now compare `(D+1)*(m-1)*w + (D+1)*(m-1) + 2*(D+1)*(m-1)*b + (m+1)*(1+b)` vs
    -- `(m+1)*(D-1)*w + (D+1)*(m-1)*(D-1)`!
    -- Notice `(m+1)*(D-1) - (D+1)*(m-1) = 2*(D - m) ≥ D`, AND `3 * b < D ≤ 2 * w`!
    -- So `2 * (D + 1) * (m - 1) * b` vs `(D + 1) * (m - 1) * (D - 2)`:
    -- Since `3 * b < D`, `2 * b ≤ D - 3` (Wait: `3*b ≤ D - 1 ⇒ 2*b ≤ (2/3)*(D - 1) ≤ D - 3` for `D ≥ 9`!).
    have h2b_le : 2 * b + 3 ≤ D := by omega
    have hmain1 : (D + 1) * (m - 1) * (2 * b + 1) ≤ (D + 1) * (m - 1) * (D - 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have hmain2 : (D + 1) * (m - 1) * w + (m + 1) * (1 + b) ≤ (m + 1) * ((D - 1) * w) := by
      have hdiff : (m + 1) * (D - 1) = (D + 1) * (m - 1) + 2 * (D - m) := by
        zify [show 1 ≤ D by omega, show 1 ≤ m by omega, show m ≤ D by omega]; ring
      have hDm : 2 * (D - m) * w = ((m + 1) * (D - 1) - (D + 1) * (m - 1)) * w := by rw [hdiff]; simp
      have hge1 : (m + 1) * (1 + b) ≤ 2 * (D - m) * w := by
        have h1 : 1 + b ≤ w := by omega
        have h2 : m + 1 ≤ 2 * (D - m) := by omega
        exact Nat.mul_le_mul h2 h1
      have hexp : (m + 1) * ((D - 1) * w) = (D + 1) * (m - 1) * w + 2 * (D - m) * w := by
        calc (m + 1) * ((D - 1) * w) = ((m + 1) * (D - 1)) * w := by ring
          _ = ((D + 1) * (m - 1) + 2 * (D - m)) * w := by rw [hdiff]
          _ = (D + 1) * (m - 1) * w + 2 * (D - m) * w := by ring
      omega
    have h1' : (D + 1) * (m - 1) + 2 * (D + 1) * (m - 1) * b = (D + 1) * (m - 1) * (2 * b + 1) := by ring
    omega

/-- **Piece 1 (`Ma = D - 1`, `W_D` small-`a_{x₁}` cap)**: closes `ctx.Goal` for `k = 0, bothFit`
whenever `countGe w.b' ctx.D = 0`, `∀ h ∈ Icc 2 (D - 1), layerW ctx.F h + c ≤ ctx.Δ + countGe w.b' h`,
and `layerW ctx.F ctx.D ≤ w.W₁ + cap* + capK2 + ctx.X.card`. -/
theorem fitBdry_k0_bothFit_Ma_WD_small {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hfitA : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card)
    (hMa : ∀ h ∈ Finset.Icc 2 (ctx.D - 1),
      layerW ctx.F h + (w.w_star + 1 - w.a'.length) ≤ ctx.Δ + countGe w.b' h)
    (hyD0 : countGe w.b' ctx.D = 0)
    (hWD_le : layerW ctx.F ctx.D ≤
      w.W₁ + (w.K_star.card + w.b_star) / (ctx.D + 1) +
        (∑ K ∈ (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁, (K.card + bdryDef ctx.G ctx.D K) / (ctx.D + 1)) +
        ctx.X.card) :
    ctx.Goal := by
  have hD5 := ctx.hD5
  have hKcard := w.hK_card
  have hKb := ctx.hK_bounds w.hK
  have hs_le : w.a'.length ≤ w.w_star := by omega
  set Ks₂ := (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁
  have hcapK2_le : ∑ K ∈ Ks₂, (K.card + bdryDef ctx.G ctx.D K) / (ctx.D + 1) ≤ w.W₂ :=
    Finset.sum_le_sum (fun K hK => by
      have hKm : K ∈ ctx.Ks := List.mem_toFinset.mp (Finset.mem_erase.mp (Finset.mem_sdiff.mp hK).1).2
      have hb := ctx.hK_bounds hKm
      exact Nat.div_le_of_le_mul (by
        have : 6 * (K.card / 2) ≤ (ctx.D + 1) * (K.card / 2) := Nat.mul_le_mul_right _ (by omega); omega))
  have hWD_Δ : layerW ctx.F ctx.D + (w.w_star - (2 * w.w_star + 1 + w.b_star) / (ctx.D + 1)) ≤ ctx.Δ := by
    have hsumΔ := w.hsumΔ
    have hcap_le : (2 * w.w_star + 1 + w.b_star) / (ctx.D + 1) ≤ w.w_star :=
      Nat.div_le_of_le_mul (by
        have h1 : 6 * w.w_star ≤ (ctx.D + 1) * w.w_star := Nat.mul_le_mul_right _ (by omega)
        dsimp only [TrappedWitness.w_star, TrappedWitness.b_star] at *; omega)
    rw [hKcard] at hWD_le
    dsimp only [TrappedWitness.w_star, TrappedWitness.W₁, TrappedWitness.W₂, TrappedWitness.b_star] at *
    omega
  obtain ⟨Z, z, hH₀_deg, _, hz2, _, hpeel_eq, htau_all, hhit_le_z⟩ :=
    peel_deg_gt_1_layers_z2 (by omega) ctx.H ctx.hdegH
  have htau : ∀ h ∈ Finset.Icc 2 ctx.D, tauAB ctx.H 0 (h - 1) ≤ z h := fun h hh =>
    htau_all h hh 0 (h - 1) (by omega) (Or.inl rfl)
  obtain ⟨S_lo_in, S_hi_in, z2_eff, Z_hi_eff, S_H_extra, B_hi,
      hsum_b', hz_sum, hpack, hmax, hBhi⟩ :=
    fitBdry_pack_b'_combined_ab w w.hmem (isValidSeq_length_pos w.ha') hs_le Z z hH₀_deg hz2 htau hhit_le_z
  simp only [show w.b.drop (w.W₂ + ctx.X.card) = w.b' from rfl,
    show w.a.drop w.W₁ = w.a' from rfl] at hsum_b' hpack hmax
  rw [hyD0, add_zero] at hsum_b' hpack
  have harith := fitBdry_k0_bothFit_WD_small_arith hD5 hKb.1 (by omega) hs_le hpack hmax hBhi
  have hsum_2Dm1 : ∑ h ∈ Finset.Icc 2 (ctx.D - 1), countGe w.b' h =
      ∑ h ∈ Finset.Icc 2 ctx.D, countGe w.b' h := by
    have hu : Finset.Icc 2 ctx.D = insert ctx.D (Finset.Icc 2 (ctx.D - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hu, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), hyD0, zero_add]
  have hsum_mid : ∑ h ∈ Finset.Icc 2 (ctx.D - 1), layerW ctx.F h +
      (ctx.D - 2) * (w.w_star + 1 - w.a'.length) ≤
      (ctx.D - 2) * ctx.Δ + ∑ h ∈ Finset.Icc 2 (ctx.D - 1), countGe w.b' h := by
    have h1 := Finset.sum_le_sum hMa
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc] at h1
    have hcard : ctx.D - 1 + 1 - 2 = ctx.D - 2 := by omega
    rw [hcard] at h1; exact h1
  have hW1 := fitBdry_W1_le_add_Z_eH0 ctx Z
  have hsplit1D : ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h =
      layerW ctx.F 1 + (∑ h ∈ Finset.Icc 2 (ctx.D - 1), layerW ctx.F h) + layerW ctx.F ctx.D := by
    have hu1 : Finset.Icc 1 ctx.D = insert 1 (Finset.Icc 2 ctx.D) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hu2 : Finset.Icc 2 ctx.D = insert ctx.D (Finset.Icc 2 (ctx.D - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hu1, Finset.sum_insert (by simp), hu2, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]; omega
  have hDmul : ctx.Δ + (ctx.D - 2) * ctx.Δ + ctx.Δ = ctx.D * ctx.Δ := by
    calc ctx.Δ + (ctx.D - 2) * ctx.Δ + ctx.Δ = (2 + (ctx.D - 2)) * ctx.Δ := by ring
      _ = ctx.D * ctx.Δ := by rw [Nat.add_sub_of_le (by omega)]
  have hBonus1 : 1 ≤ ctx.Bonus := le_trans ctx.hKs_pos ctx.hBonus_ge
  have hneed := ctx.hneed
  have he_tot := ctx.he_tot
  change (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤ ctx.G.edgeSet.ncard
  change ctx.D * ctx.Δ + ctx.E_const + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard at he_tot
  dsimp only [CaseIICtx.Bonus] at hBonus1
  dsimp only [TrappedWitness.b_star] at harith hWD_Δ
  omega

end Erdos561
