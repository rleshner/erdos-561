module

public import Erdos561.Gap3.Leaf3.Gap3Leaf3ChitGraph

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

lemma star_pack_avoid_Y_bound_l3 {N D v : ℕ} (hv : 2 ≤ v) {G R : SimpleGraph (Fin N)}
    {Ks : List (Finset (Fin N))} (hdisj : Ks.Pairwise Disjoint) (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X U_v Y : Finset (Fin N)}
    (hdeg_v : ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) U_v).degree w ≤ v - 1)
    (hR_cov : ∀ x y, R.Adj x y → (∃ K ∈ Ks.toFinset, x ∈ K ∧ y ∈ K) ∨ x ∈ Y ∨ y ∈ Y ∨
        (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) U_v).Adj x y)
    {b : List ℕ} (c : (starForestL b).Copy R) :
    countGe b v ≤ Y.card + (∑ K ∈ Ks.toFinset, (K.card + bdryDef G D K)) / (v + 1) := by
  let I_v := Finset.univ.filter (fun i : Fin b.length => v ≤ b[i])
  let I_Y := I_v.filter (fun i : Fin b.length => ∃ j : Fin (b[i] + 1), c ⟨i, j⟩ ∈ Y)
  let I_in := I_v \ I_Y
  have hIY : I_Y.card ≤ Y.card := by
    choose fj hfj using (fun i : {i // i ∈ I_Y} => (Finset.mem_filter.mp i.2).2)
    have hginj : Function.Injective (fun i : {i // i ∈ I_Y} => c ⟨i.1, fj i⟩) :=
      fun _ _ h => Subtype.ext (congrArg Sigma.fst (c.injective h))
    calc I_Y.card = Fintype.card {i // i ∈ I_Y} := (Fintype.card_coe _).symm
      _ = (Finset.univ.image (fun i : {i // i ∈ I_Y} => c ⟨i.1, fj i⟩)).card := by
          rw [Finset.card_image_of_injective _ hginj, Finset.card_univ]
      _ ≤ Y.card := Finset.card_le_card fun _ hu => by rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩; exact hfj i
  have hIin_bound : (v + 1) * I_in.card ≤ ∑ K ∈ Ks.toFinset, (K.card + bdryDef G D K) := by
    let b_in := List.replicate I_in.card v
    let e_idx : Fin b_in.length ≃ I_in :=
      (Fin.castOrderIso (List.length_replicate ..)).toEquiv.trans I_in.equivFin.symm
    let H_B := deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) U_v
    let R_in := deleteVertsEdges R Y
    have hb_in_eq : ∀ j : Fin b_in.length, b_in[j] = v := fun j => List.getElem_replicate ..
    have hlt_b : ∀ (j : Fin b_in.length) (l : Fin (b_in[j] + 1)), l.1 < b[(e_idx j).1] + 1 := fun j l => by
      have hvj : v ≤ b[(e_idx j).1] := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (e_idx j).2).1).2
      have hl : l.1 < v + 1 := Nat.lt_of_lt_of_eq l.isLt (congrArg (· + 1) (hb_in_eq j))
      omega
    let f : (Σ j : Fin b_in.length, Fin (b_in[j] + 1)) → Fin N :=
      fun p => c ⟨(e_idx p.1).1, ⟨p.2.1, hlt_b p.1 p.2⟩⟩
    have hf_inj : Function.Injective f := fun p₁ p₂ h => by
      rcases p₁ with ⟨j₁, l₁⟩; rcases p₂ with ⟨j₂, l₂⟩
      have hsig := c.injective h
      have hj : j₁ = j₂ := e_idx.injective (Subtype.ext (congrArg Sigma.fst hsig))
      subst hj
      have h2 : (⟨l₁.1, hlt_b j₁ l₁⟩ : Fin (b[(e_idx j₁).1] + 1)) = ⟨l₂.1, hlt_b j₁ l₂⟩ :=
        eq_of_heq (Sigma.mk.inj hsig).2
      exact congrArg (Sigma.mk j₁) (Fin.ext (Fin.mk.inj h2))
    have hf_hom : ∀ u v', (starForestL b_in).Adj u v' → R_in.Adj (f u) (f v') := fun ⟨j₁, l₁⟩ ⟨j₂, l₂⟩ hadj => by
      simp only [starForestL, starForest_adj] at hadj; rcases hadj with ⟨hne, hj_eq, hl0⟩; subst j₂
      have hne_c : (⟨(e_idx j₁).1, ⟨l₁.1, hlt_b j₁ l₁⟩⟩ : Σ i : Fin b.length, Fin (b[i] + 1)) ≠
          ⟨(e_idx j₁).1, ⟨l₂.1, hlt_b j₁ l₂⟩⟩ := fun h =>
        hne (congrArg (Sigma.mk j₁) (Fin.ext (congrArg (fun p => p.2.1) h)))
      have hAdj_b : (starForestL b).Adj ⟨(e_idx j₁).1, ⟨l₁.1, hlt_b j₁ l₁⟩⟩
          ⟨(e_idx j₁).1, ⟨l₂.1, hlt_b j₁ l₂⟩⟩ := by simp only [starForestL, starForest_adj]; exact ⟨hne_c, trivial, hl0⟩
      have hRadj : R.Adj (f ⟨j₁, l₁⟩) (f ⟨j₁, l₂⟩) := by dsimp only [f]; exact c.toHom.map_rel hAdj_b
      have hnotY : ∀ l : Fin (b_in[j₁] + 1), f ⟨j₁, l⟩ ∉ Y := fun l hlY => by
        dsimp only [f] at hlY; exact (Finset.mem_sdiff.mp (e_idx j₁).2).2
          (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (e_idx j₁).2).1, ⟨⟨l.1, hlt_b j₁ l⟩, hlY⟩⟩)
      exact ⟨hRadj, hnotY l₁, hnotY l₂⟩
    have hRin_cov : ∀ x y, R_in.Adj x y → (∃ K ∈ Ks.toFinset, x ∈ K ∧ y ∈ K) ∨ H_B.Adj x y := fun x y ⟨hRxy, hxY, hyY⟩ => by
      rcases hR_cov x y hRxy with hK | hxY' | hyY' | hH
      · exact Or.inl hK
      · exact absurd hxY' hxY
      · exact absurd hyY' hyY
      · exact Or.inr hH
    have hdisj_Ks : (Ks.toFinset : Set (Finset (Fin N))).PairwiseDisjoint id :=
      fun _ h₁ _ h₂ hne => hdisj.forall (List.mem_toFinset.mp h₁) (List.mem_toFinset.mp h₂) hne
    have hpack := deg_v_star_pack_bound hv hcomp Finset.Subset.rfl hdisj_Ks
      (le_trans (deleteVertsEdges_le _ U_v) (deleteVertsEdges_le (delIntEdgesList G Ks) X))
      hdeg_v hRin_cov ⟨⟨f, hf_hom _ _⟩, hf_inj⟩
    have hcnt : countGe b_in v = I_in.card := by
      rw [countGe_eq_card_fin]
      have hall : Finset.univ.filter (fun j : Fin b_in.length => v ≤ b_in[j]) = Finset.univ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hb_in_eq j, le_refl]
      rw [hall, Finset.card_univ, Fintype.card_fin, List.length_replicate]
    rwa [hcnt] at hpack
  have hIin_div : I_in.card ≤ (∑ K ∈ Ks.toFinset, (K.card + bdryDef G D K)) / (v + 1) :=
    (Nat.le_div_iff_mul_le (by omega : 0 < v + 1)).mpr (by rw [mul_comm]; exact hIin_bound)
  have hIv : countGe b v = I_Y.card + I_in.card := by
    rw [countGe_eq_card_fin]
    have h1 := Finset.card_sdiff_add_card_inter I_v I_Y
    rw [Finset.inter_eq_right.mpr (Finset.filter_subset ..)] at h1; dsimp only [I_in, I_Y, I_v] at h1 ⊢; omega
  omega

lemma chit_layer_sharp_dichotomy {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    {a_top b_top : List ℕ} (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hK2 : 2 ≤ Ks.length) (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X : Finset (Fin N)} {Us : ℕ → Finset (Fin N)}
    (hUdeg : ∀ v ∈ Finset.Icc 2 D, ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) (Us v)).degree w ≤ v - 1)
    {K_max : Finset (Fin N)} (hKm : K_max ∈ Ks) (hKmax : ∀ K ∈ Ks, K.card / 2 ≤ K_max.card / 2)
    {h : ℕ} (hh : h ∈ Finset.Icc 3 D)
    (hChit : max (countGe a_top h + b_top.length - 1)
      (countGe a_top (h - 1) + countGe b_top 2 - 1) < layerW (shiftFam n m d S 0) h) :
    let F := shiftFam n m d S 0
    let Δ := (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card
    let Ks_er := Ks.erase K_max
    let Δ_er := (Ks_er.map (fun K => (K.card - 1) / 2)).sum + X.card
    let F_er := shiftFam n m (d + Δ_er) (finsetAdd S (achievableSet Ks_er X)) 0
    ∃ x ∈ S, ∃ u v : ℕ,
      1 ≤ u ∧ 3 ≤ v ∧ v ≤ h ∧ u + v = h + 1 ∧
      (n.drop x, m.drop (d - x)) ∈ F ∧
      1 ≤ countGe (n.drop x) u ∧ 1 ≤ countGe (m.drop (d - x)) v ∧
      layerW F h ≤ countGe (n.drop x) u + countGe (m.drop (d - x)) v - 1 ∧
      layerW F h ≤ countGe a_top u - 1 ∧
      ((4 * countGe (m.drop (d - x)) v ≤ 2 * (K_max.card / 2) + D - 1 ∧
        countGe (m.drop (d - x)) v ≤ K_max.card / 2 - 1 ∧
        (Δ < layerW F h → layerW F h ≤ Δ_er + layerW F_er h)) ∨
       (layerW F h + 1 ≤ Δ + (Us v).card ∨
        (∃ W_blue : ℕ, K_max.card / 2 ≤ W_blue ∧
          W_blue < (Ks.map (fun K => (K.card - 1) / 2)).sum ∧
          W_blue + (n.drop x).length ≤ Δ + (Us v).card ∧
          (2 ≤ u → W_blue + countGe (n.drop x) u + 1 ≤ Δ + (Us v).card) ∧
          (v + 1) * countGe (m.drop (d - x)) v ≤ 4 * W_blue + 2 * D - 2))) := by
  intro F Δ Ks_er Δ_er F_er
  obtain ⟨_, _, _, _, x, hxS, u, v, _, hpx, hu1, hv3, huv, hcu, hcv, hWh_le, _, _, _, hWh_au, _, _⟩ :=
    chit_achiever_props (by omega) hn hm hS hmem haD hb2 hh hChit
  have hhI := Finset.mem_Icc.mp hh
  have hv_le_h : v ≤ h := by omega
  have hv_Icc_D : v ∈ Finset.Icc 2 D := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hF_val := isValidFam_shiftFam hn hm d S 0
  set a_x := n.drop x; set b_x := m.drop (d - x); set cb := countGe b_x v
  have ha_x : IsValidSeq a_x := (hF_val _ hpx).1
  have hb_x : IsValidSeq b_x := (hF_val _ hpx).2
  have hArr_x : Arrows G (starForestL a_x) (starForestL b_x) := hG _ hpx
  have hw_eq : (Ks.map (fun K => K.card / 2)).sum = (Ks.map (fun K => (K.card - 1) / 2)).sum := by
    congr 1; exact List.map_congr_left fun K hK => by have := oddDegDComp_card_eq (hcomp K hK); omega
  refine ⟨x, hxS, u, v, hu1, hv3, hv_le_h, huv, hpx, hcu, hcv, hWh_le, hWh_au, ?_⟩
  by_cases hsmall : (v + 1) * cb ≤ K_max.card + bdryDef G D K_max
  · left
    obtain ⟨h4cb, hcb_km⟩ := chit_small_cb_ub hv3 (oddDegDComp_two_mul_w_ge_D (hcomp K_max hKm))
      (le_trans hsmall (oddDegDComp_budget_le (by omega) (hcomp K_max hKm)))
    refine ⟨h4cb, hcb_km, fun hWh_gt => ?_⟩
    have hsum_w := ((List.perm_cons_erase hKm).map (fun K => (K.card - 1) / 2)).sum_eq
    rw [List.map_cons, List.sum_cons] at hsum_w
    have hKm_odd := oddDegDComp_card_eq (hcomp K_max hKm)
    have hΔ_eq : Δ = Δ_er + K_max.card / 2 := by dsimp only [Δ, Δ_er, Ks_er]; omega
    have hΔer_lt : Δ_er < countGe a_x u := by dsimp only [F] at hWh_gt; omega
    exact achievable_zero_or_top_drop hn hm hS (hnd.erase K_max)
      (fun K hK => hcomp K (List.mem_of_mem_erase hK)) (by omega) hpx (by omega) hcu hcv hWh_le (Or.inl hΔer_lt)
  · right; push Not at hsmall
    let Cand := Ks.toFinset.powerset.filter (fun S' =>
      K_max ∈ S' ∧ ∑ K ∈ S', (K.card + bdryDef G D K) < (v + 1) * cb)
    have hCand_ne : Cand.Nonempty := ⟨{K_max}, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr (List.mem_toFinset.mpr hKm)),
        Finset.mem_singleton_self K_max, by simpa using hsmall⟩⟩
    obtain ⟨K_blue, hKb_mem, hKb_max⟩ :=
      Finset.exists_max_image Cand (fun S' => ∑ K ∈ S', (K.card + bdryDef G D K)) hCand_ne
    have hKb_f := Finset.mem_filter.mp hKb_mem
    have hKb_sub : K_blue ⊆ Ks.toFinset := Finset.mem_powerset.mp hKb_f.1
    have hKm_Kb : K_max ∈ K_blue := hKb_f.2.1
    have hbud_lt : ∑ K ∈ K_blue, (K.card + bdryDef G D K) < (v + 1) * cb := hKb_f.2.2
    have hca_le_la : countGe a_x u ≤ a_x.length := List.length_filter_le ..
    have hWh_la : layerW F h ≤ a_x.length + cb - 1 := by dsimp only [F]; omega
    by_cases hfull : K_blue = Ks.toFinset
    · left
      rw [hfull] at hbud_lt
      set B_tot := ∑ K ∈ Ks.toFinset, (K.card + bdryDef G D K); set b_K := B_tot / (v + 1)
      have hbK_lt_cb : b_K < cb := (Nat.div_lt_iff_lt_mul (by omega : 0 < v + 1)).mpr (by rwa [mul_comm])
      have hBtot_ub : B_tot + 2 ≤ 4 * (Ks.map (fun K => (K.card - 1) / 2)).sum := by
        have hsum1 : ∑ K ∈ Ks.toFinset, (K.card + bdryDef G D K + 1) ≤
            ∑ K ∈ Ks.toFinset, 4 * (K.card / 2) := Finset.sum_le_sum fun K hK => by
          have hK' := hcomp K (List.mem_toFinset.mp hK)
          have := oddDegDComp_budget_le (by omega) hK'; have := oddDegDComp_two_mul_w_ge_D hK'; omega
        have hsum_w : ∑ K ∈ Ks.toFinset, K.card / 2 = (Ks.map (fun K => (K.card - 1) / 2)).sum := by
          rw [List.sum_toFinset _ hnd, hw_eq]
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, ← Finset.mul_sum,
            hsum_w, List.toFinset_card_of_nodup hnd] at hsum1
        change B_tot + Ks.length ≤ _ at hsum1; omega
      have hbK_lt_w : b_K < (Ks.map (fun K => (K.card - 1) / 2)).sum := by
        have h1 : 4 * b_K ≤ (v + 1) * b_K := Nat.mul_le_mul_right b_K (by omega)
        have h2 : (v + 1) * b_K ≤ B_tot := Nat.mul_div_le B_tot (v + 1); omega
      set X_U := X ∪ Us v; set k_Y := min (cb - 1 - b_K) X_U.card
      obtain ⟨Y, hYXU, hYcard⟩ := Finset.exists_subset_card_eq (Nat.min_le_right (cb - 1 - b_K) X_U.card)
      set S_R := X_U \ Y
      let R : SimpleGraph (Fin N) :=
        { Adj := fun x y => G.Adj x y ∧ (x ∈ S_R ∨ y ∈ S_R)
          symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
          loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
      rcases hArr_x R (fun _ _ h => h.1) with ⟨⟨cA⟩⟩ | ⟨⟨cB⟩⟩
      · have hR_cov₁ : ∀ x y, R.Adj x y → (∃ K ∈ (∅ : Finset (Finset (Fin N))), x ∈ K ∧ y ∈ K) ∨
            x ∈ S_R ∨ y ∈ S_R ∨ x ∈ (∅ : Finset (Fin N)) ∨ y ∈ (∅ : Finset (Fin N)) ∨
            (⊥ : SimpleGraph (Fin N)).Adj x y := fun _ _ h => by
          rcases h.2 with hx | hy
          · exact Or.inr (Or.inl hx)
          · exact Or.inr (Or.inr (Or.inl hy))
        have hla := blue_starForest_le_starCover (Ks₂ := ∅) (X := S_R) (U₂ := ∅) (H₂ := ⊥) ha_x hR_cov₁ cA
        simp only [Finset.sum_empty, Finset.card_empty, SimpleGraph.edgeSet_bot, Set.ncard_empty,
          zero_add, add_zero] at hla
        have hSR_card : S_R.card = X_U.card - k_Y := by rw [Finset.card_sdiff_of_subset hYXU, hYcard]
        have hla_pos : 1 ≤ a_x.length := isValidSeq_length_pos ha_x
        have hXU_le : X_U.card ≤ X.card + (Us v).card := Finset.card_union_le X (Us v)
        dsimp only [k_Y] at hSR_card; dsimp only [Δ]; omega
      · exfalso
        have hBR_cov : ∀ x y, (G \ R).Adj x y → (∃ K ∈ Ks.toFinset, x ∈ K ∧ y ∈ K) ∨ x ∈ Y ∨ y ∈ Y ∨
            (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) (Us v)).Adj x y := fun x y ⟨hGxy, hnotR⟩ => by
          by_cases hexK : ∃ K ∈ Ks, x ∈ K ∧ y ∈ K
          · obtain ⟨K, hKm', hxK, hyK⟩ := hexK; exact Or.inl ⟨K, List.mem_toFinset.mpr hKm', hxK, hyK⟩
          · have hGrem : (delIntEdgesList G Ks).Adj x y :=
              (delIntEdgesList_adj_iff_l3 G Ks x y).mpr ⟨hGxy, fun K hKm' hxy => hexK ⟨K, hKm', hxy⟩⟩
            by_cases hxY : x ∈ Y; · exact Or.inr (Or.inl hxY)
            by_cases hyY : y ∈ Y; · exact Or.inr (Or.inr (Or.inl hyY))
            have hxXU : x ∉ X_U := fun hx => hnotR ⟨hGxy, Or.inl (Finset.mem_sdiff.mpr ⟨hx, hxY⟩)⟩
            have hyXU : y ∉ X_U := fun hy => hnotR ⟨hGxy, Or.inr (Finset.mem_sdiff.mpr ⟨hy, hyY⟩)⟩
            rw [Finset.mem_union, not_or] at hxXU hyXU
            exact Or.inr (Or.inr (Or.inr ⟨⟨hGrem, hxXU.1, hyXU.1⟩, hxXU.2, hyXU.2⟩))
        have hcb_ub := star_pack_avoid_Y_bound_l3 (by omega : 2 ≤ v) hdisj hcomp (hUdeg v hv_Icc_D) hBR_cov cB
        rw [hYcard] at hcb_ub; change cb ≤ k_Y + b_K at hcb_ub; dsimp only [k_Y] at hcb_ub; omega
    · right
      have hcov := red_star_and_deg2_cover_of_deg_v_pack (by omega : 2 ≤ v) hnd hdisj hcomp
        (hUdeg v hv_Icc_D) ha_x hb_x hArr_x hKb_sub hbud_lt
      have hsum_sdiff : (∑ K ∈ Ks.toFinset \ K_blue, K.card / 2) + (∑ K ∈ K_blue, K.card / 2) =
          ∑ K ∈ Ks.toFinset, K.card / 2 := Finset.sum_sdiff hKb_sub
      rw [List.sum_toFinset _ hnd, hw_eq] at hsum_sdiff
      set K_red := Ks.toFinset \ K_blue
      set W_blue := ∑ K ∈ K_blue, K.card / 2
      set W_red := ∑ K ∈ K_red, K.card / 2
      have hla : W_blue + a_x.length ≤ Δ + (Us v).card := by dsimp only [Δ]; omega
      obtain ⟨K₀, hK₀_sdiff⟩ := Finset.sdiff_nonempty.mpr fun hsub => hfull (Finset.Subset.antisymm hKb_sub hsub)
      have hK₀_Ks : K₀ ∈ Ks.toFinset := (Finset.mem_sdiff.mp hK₀_sdiff).1
      have hK₀_not : K₀ ∉ K_blue := (Finset.mem_sdiff.mp hK₀_sdiff).2
      have hK₀_comp : OddDegDComp G D K₀ := hcomp K₀ (List.mem_toFinset.mp hK₀_Ks)
      have hbud_ge : (v + 1) * cb ≤ ∑ K ∈ insert K₀ K_blue, (K.card + bdryDef G D K) := by
        by_contra hlt; push Not at hlt
        have hle := hKb_max (insert K₀ K_blue) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
          (Finset.insert_subset_iff.mpr ⟨hK₀_Ks, hKb_sub⟩), Finset.mem_insert_of_mem hKm_Kb, hlt⟩)
        rw [Finset.sum_insert hK₀_not] at hle; have := hK₀_comp.hge; omega
      set K_rest := K_blue.erase K_max; set W_rest := ∑ K ∈ K_rest, K.card / 2
      have hWb : W_blue = K_max.card / 2 + W_rest :=
        (Finset.add_sum_erase K_blue (fun K => K.card / 2) hKm_Kb).symm
      have hsplit_ins : ∑ K ∈ insert K₀ K_blue, (K.card + bdryDef G D K) =
          (K₀.card + bdryDef G D K₀) + (K_max.card + bdryDef G D K_max) +
            ∑ K ∈ K_rest, (K.card + bdryDef G D K) := by
        rw [Finset.sum_insert hK₀_not, ← Finset.add_sum_erase K_blue (fun K => K.card + bdryDef G D K) hKm_Kb]; ring
      have hK₀_bud := oddDegDComp_budget_le (by omega) hK₀_comp
      have hKm_bud := oddDegDComp_budget_le (by omega) (hcomp K_max hKm)
      have hrest_bud : ∑ K ∈ K_rest, (K.card + bdryDef G D K) ≤ 4 * W_rest := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun K hK => by
          have hKc := hcomp K (List.mem_toFinset.mp (hKb_sub (Finset.mem_of_mem_erase hK)))
          have := oddDegDComp_budget_le (by omega) hKc; have := oddDegDComp_two_mul_w_ge_D hKc; omega
      have hW_red_ge1 : 1 ≤ W_red := by
        have hK₀_w : 1 ≤ K₀.card / 2 := by have := oddDegDComp_two_mul_w_ge_D hK₀_comp; omega
        exact le_trans hK₀_w (Finset.single_le_sum (fun K _ => Nat.zero_le (K.card / 2)) hK₀_sdiff)
      have hW_blue_ge_km : K_max.card / 2 ≤ W_blue :=
        Finset.single_le_sum (fun K _ => Nat.zero_le (K.card / 2)) hKm_Kb
      have hbud_4W : (v + 1) * cb ≤ 4 * W_blue + 2 * D - 2 := by
        have := hKmax K₀ (List.mem_toFinset.mp hK₀_Ks)
        omega
      have hu2_bd : 2 ≤ u → W_blue + countGe a_x u + 1 ≤ Δ + (Us v).card := fun hu2 => by
        have hca2 : countGe a_x u ≤ countGe a_x 2 := by
          rw [countGe_eq_card_fin, countGe_eq_card_fin]
          exact Finset.card_le_card (fun i hi => Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, le_trans hu2 (Finset.mem_filter.mp hi).2⟩)
        have hKred_sum : ∑ K ∈ K_red, K.card ≤ 3 * W_red - 1 := by
          have hper : ∑ K ∈ K_red, K.card ≤ ∑ K ∈ K_red, (2 * (K.card / 2) + 1) :=
            Finset.sum_le_sum fun K hK => by
              have := oddDegDComp_card_eq (hcomp K (List.mem_toFinset.mp (Finset.sdiff_subset hK))); omega
          have hcard_le : 2 * K_red.card ≤ W_red := by
            have h1 : ∑ _K ∈ K_red, (2 : ℕ) ≤ ∑ K ∈ K_red, K.card / 2 :=
              Finset.sum_le_sum fun K hK => by
                have := oddDegDComp_two_mul_w_ge_D (hcomp K (List.mem_toFinset.mp (Finset.sdiff_subset hK)))
                omega
            rw [Finset.sum_const, smul_eq_mul, mul_comm] at h1
            exact h1
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, ← Finset.mul_sum] at hper
          change ∑ K ∈ K_red, K.card ≤ 2 * W_red + K_red.card at hper
          omega
        have h3ca : 3 * countGe a_x u ≤ 2 * a_x.length + countGe a_x 2 := by omega
        have h2a := hcov.2
        change 2 * a_x.length + countGe a_x 2 ≤ ∑ K ∈ K_red, K.card + 3 * (X.card + (Us v).card) at h2a
        dsimp only [Δ]; omega
      exact ⟨W_blue, hW_blue_ge_km, by omega, hla, hu2_bd, hbud_4W⟩

lemma chit_h3_h6_deg_pack_bound {N D : ℕ} (hD : 7 ≤ D) {G : SimpleGraph (Fin N)}
    (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hK2 : 2 ≤ Ks.length) (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X : Finset (Fin N)} {Us : ℕ → Finset (Fin N)}
    (hUdeg3 : ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) (Us 3)).degree w ≤ 2)
    {K_max : Finset (Fin N)} (hKm : K_max ∈ Ks) (hKmax : ∀ K ∈ Ks, K.card / 2 ≤ K_max.card / 2)
    {x₃ x₆ : ℕ} (hx₃ : x₃ ∈ S) (hx₆ : x₆ ∈ S)
    (hpx₃ : (n.drop x₃, m.drop (d - x₃)) ∈ shiftFam n m d S 0)
    (hpx₆ : (n.drop x₆, m.drop (d - x₆)) ∈ shiftFam n m d S 0)
    (hW3_le : layerW (shiftFam n m d S 0) 3 ≤ (n.drop x₃).length + countGe (m.drop (d - x₃)) 3 - 1)
    (hcv3 : 1 ≤ countGe (m.drop (d - x₃)) 3)
    (hbig3 : K_max.card + bdryDef G D K_max < 4 * countGe (m.drop (d - x₃)) 3)
    (hcv6 : K_max.card / 2 + 2 ≤ countGe (m.drop (d - x₆)) 6) :
    let Δ := (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card
    8 * (layerW (shiftFam n m d S 0) 3 - Δ - (Us 3).card) ≤ 3 * D - 28 := by
  intro Δ
  have hF_val := isValidFam_shiftFam hn hm d S 0
  have hw_eq : (Ks.map (fun K => K.card / 2)).sum = (Ks.map (fun K => (K.card - 1) / 2)).sum := by
    congr 1; exact List.map_congr_left fun K hK => by have := oddDegDComp_card_eq (hcomp K hK); omega
  suffices hmain : ∀ (a' b' : List ℕ), IsValidSeq a' → IsValidSeq b' →
      Arrows G (starForestL a') (starForestL b') →
      layerW (shiftFam n m d S 0) 3 ≤ a'.length + countGe b' 3 - 1 →
      1 ≤ countGe b' 3 →
      K_max.card + bdryDef G D K_max < 4 * countGe b' 3 →
      K_max.card / 2 + 2 ≤ countGe b' 6 →
      8 * (layerW (shiftFam n m d S 0) 3 - Δ - (Us 3).card) ≤ 3 * D - 28 by
    have hx3_le := hS x₃ hx₃; have hx6_le := hS x₆ hx₆
    by_cases hle : x₆ ≤ x₃
    · have hbx3_v := (hF_val _ hpx₃).2
      have h6_3 : countGe (m.drop (d - x₃)) 6 = countGe m 6 - (d - x₃) :=
        ns_countGe_drop_antitone hm.2.2 (d - x₃) 6
      have h6_6 : countGe (m.drop (d - x₆)) 6 = countGe m 6 - (d - x₆) :=
        ns_countGe_drop_antitone hm.2.2 (d - x₆) 6
      exact hmain (n.drop x₃) (m.drop (d - x₃)) (hF_val _ hpx₃).1 hbx3_v (hG _ hpx₃)
        hW3_le hcv3 hbig3 (by omega)
    · push Not at hle
      have hax6_v := (hF_val _ hpx₆).1; have hbx6_v := (hF_val _ hpx₆).2
      have ha6_pos : 1 ≤ (n.drop x₆).length := isValidSeq_length_pos hax6_v
      have hlen_a : (n.drop x₃).length = (n.drop x₆).length + (x₆ - x₃) := by
        rw [List.length_drop] at ha6_pos; rw [List.length_drop, List.length_drop]; omega
      have h3_3 : countGe (m.drop (d - x₃)) 3 = countGe m 3 - (d - x₃) :=
        ns_countGe_drop_antitone hm.2.2 (d - x₃) 3
      have h3_6 : countGe (m.drop (d - x₆)) 3 = countGe m 3 - (d - x₆) :=
        ns_countGe_drop_antitone hm.2.2 (d - x₆) 3
      exact hmain (n.drop x₆) (m.drop (d - x₆)) hax6_v hbx6_v (hG _ hpx₆)
        (by omega) (by omega) (by omega) hcv6
  intro a' b' ha' hb' hArr' hW3' hcv3' hbig3' hcv6'
  set cb3 := countGe b' 3; set cb6 := countGe b' 6
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  set H_3 := deleteVertsEdges H (Us 3)
  have hb_copy_leD : ∀ {R : SimpleGraph (Fin N)}, R ≤ G → (starForestL b').Copy R →
      ∀ i : Fin b'.length, b'[i] ≤ D := fun {R} hRG cB i => by
    have hsub : (Finset.univ : Finset (Fin b'[i])).image (fun l => cB ⟨i, l.succ⟩) ⊆
        G.neighborFinset (cB ⟨i, 0⟩) := fun w hw => by
      rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
      exact (G.mem_neighborFinset ..).mpr (hRG (cB.toHom.map_rel
        (starForest_adj_center_leaf (s := b'.length) (n := fun r => b'[r]) i l)))
    have hinj : Set.InjOn (fun l : Fin b'[i] => cB ⟨i, l.succ⟩)
        ((Finset.univ : Finset (Fin b'[i])) : Set (Fin b'[i])) := fun l₁ _ l₂ _ heq =>
      Fin.succ_injective _ (eq_of_heq (Sigma.mk.inj (cB.injective heq)).2)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, Finset.card_univ, Fintype.card_fin,
        G.card_neighborFinset_eq_degree] at hc
    exact le_trans hc (hdeg _)
  have hsum_36 : cb3 + 3 * cb6 ≤ ∑ h ∈ Finset.Icc 3 D, countGe b' h := by
    have hsub36 : ({3, 4, 5, 6} : Finset ℕ) ⊆ Finset.Icc 3 D := fun h hh => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh
      exact Finset.mem_Icc.mpr (by rcases hh with rfl | rfl | rfl | rfl <;> omega)
    have hle1 := Finset.sum_le_sum_of_subset hsub36 (f := fun h => countGe b' h)
    have h3456 : ∑ h ∈ ({3, 4, 5, 6} : Finset ℕ), countGe b' h =
        countGe b' 3 + countGe b' 4 + countGe b' 5 + countGe b' 6 := by
      rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_pair (by omega)]; ring
    have hc4 : cb6 ≤ countGe b' 4 := by
      dsimp only [cb6]; rw [countGe_eq_card_fin, countGe_eq_card_fin]
      exact Finset.card_le_card fun i hi => Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, le_trans (by omega) (Finset.mem_filter.mp hi).2⟩
    have hc5 : cb6 ≤ countGe b' 5 := by
      dsimp only [cb6]; rw [countGe_eq_card_fin, countGe_eq_card_fin]
      exact Finset.card_le_card fun i hi => Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, le_trans (by omega) (Finset.mem_filter.mp hi).2⟩
    rw [h3456] at hle1; dsimp only [cb3, cb6]; omega
  set B_tot := ∑ K ∈ Ks.toFinset, (K.card + bdryDef G D K)
  have hBtot_ub : B_tot + 2 ≤ 4 * (Ks.map (fun K => (K.card - 1) / 2)).sum := by
    have hsum1 : ∑ K ∈ Ks.toFinset, (K.card + bdryDef G D K + 1) ≤
        ∑ K ∈ Ks.toFinset, 4 * (K.card / 2) := Finset.sum_le_sum fun K hK => by
      have hK' := hcomp K (List.mem_toFinset.mp hK)
      have := oddDegDComp_budget_le (by omega) hK'; have := oddDegDComp_two_mul_w_ge_D hK'; omega
    have hsum_w : ∑ K ∈ Ks.toFinset, K.card / 2 = (Ks.map (fun K => (K.card - 1) / 2)).sum := by
      rw [List.sum_toFinset _ hnd, hw_eq]
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, ← Finset.mul_sum,
        hsum_w, List.toFinset_card_of_nodup hnd] at hsum1
    change B_tot + Ks.length ≤ _ at hsum1; omega
  have hdisj_Ks : (Ks.toFinset : Set (Finset (Fin N))).PairwiseDisjoint id :=
    fun _ h₁ _ h₂ hne => hdisj.forall (List.mem_toFinset.mp h₁) (List.mem_toFinset.mp h₂) hne
  by_cases hBtot_lt : B_tot < 4 * cb3
  · set b_K := B_tot / 4
    have hbK_lt_cb : b_K < cb3 := (Nat.div_lt_iff_lt_mul (by omega : 0 < 4)).mpr (by linarith)
    have hbK_lt_w : b_K < (Ks.map (fun K => (K.card - 1) / 2)).sum := by
      omega
    set X_U := X ∪ Us 3; set k_Y := min (cb3 - 1 - b_K) X_U.card
    obtain ⟨Y, hYXU, hYcard⟩ := Finset.exists_subset_card_eq (Nat.min_le_right (cb3 - 1 - b_K) X_U.card)
    set S_R := X_U \ Y
    let R : SimpleGraph (Fin N) :=
      { Adj := fun x y => G.Adj x y ∧ (x ∈ S_R ∨ y ∈ S_R)
        symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
        loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
    rcases hArr' R (fun _ _ h => h.1) with ⟨⟨cA⟩⟩ | ⟨⟨cB⟩⟩
    · have hR_cov₁ : ∀ x y, R.Adj x y → (∃ K ∈ (∅ : Finset (Finset (Fin N))), x ∈ K ∧ y ∈ K) ∨
          x ∈ S_R ∨ y ∈ S_R ∨ x ∈ (∅ : Finset (Fin N)) ∨ y ∈ (∅ : Finset (Fin N)) ∨
          (⊥ : SimpleGraph (Fin N)).Adj x y := fun _ _ h => by
        rcases h.2 with hx | hy
        · exact Or.inr (Or.inl hx)
        · exact Or.inr (Or.inr (Or.inl hy))
      have hla := blue_starForest_le_starCover (Ks₂ := ∅) (X := S_R) (U₂ := ∅) (H₂ := ⊥) ha' hR_cov₁ cA
      simp only [Finset.sum_empty, Finset.card_empty, SimpleGraph.edgeSet_bot, Set.ncard_empty,
        zero_add, add_zero] at hla
      have hSR_card : S_R.card = X_U.card - k_Y := by rw [Finset.card_sdiff_of_subset hYXU, hYcard]
      have hla_pos : 1 ≤ a'.length := isValidSeq_length_pos ha'
      have hXU_le : X_U.card ≤ X.card + (Us 3).card := Finset.card_union_le X (Us 3)
      dsimp only [k_Y] at hSR_card; dsimp only [Δ] at *; omega
    · exfalso
      have hBR_cov : ∀ x y, (G \ R).Adj x y → (∃ K ∈ Ks.toFinset, x ∈ K ∧ y ∈ K) ∨ x ∈ Y ∨ y ∈ Y ∨
          H_3.Adj x y := fun x y ⟨hGxy, hnotR⟩ => by
        by_cases hexK : ∃ K ∈ Ks, x ∈ K ∧ y ∈ K
        · obtain ⟨K, hKm', hxK, hyK⟩ := hexK; exact Or.inl ⟨K, List.mem_toFinset.mpr hKm', hxK, hyK⟩
        · have hGrem : (delIntEdgesList G Ks).Adj x y :=
            (delIntEdgesList_adj_iff_l3 G Ks x y).mpr ⟨hGxy, fun K hKm' hxy => hexK ⟨K, hKm', hxy⟩⟩
          by_cases hxY : x ∈ Y; · exact Or.inr (Or.inl hxY)
          by_cases hyY : y ∈ Y; · exact Or.inr (Or.inr (Or.inl hyY))
          have hxXU : x ∉ X_U := fun hx => hnotR ⟨hGxy, Or.inl (Finset.mem_sdiff.mpr ⟨hx, hxY⟩)⟩
          have hyXU : y ∉ X_U := fun hy => hnotR ⟨hGxy, Or.inr (Finset.mem_sdiff.mpr ⟨hy, hyY⟩)⟩
          rw [Finset.mem_union, not_or] at hxXU hyXU
          exact Or.inr (Or.inr (Or.inr ⟨⟨hGrem, hxXU.1, hyXU.1⟩, hxXU.2, hyXU.2⟩))
      have hcb_ub := star_pack_avoid_Y_bound_l3 (by omega : 2 ≤ 3) hdisj hcomp hUdeg3 hBR_cov cB
      rw [hYcard] at hcb_ub; change cb3 ≤ k_Y + b_K at hcb_ub; dsimp only [k_Y] at hcb_ub; omega
  · push Not at hBtot_lt
    by_cases hBtot_lt2 : B_tot < 4 * cb3 + 3 * cb6
    · set X_U := X ∪ Us 3
      let R : SimpleGraph (Fin N) :=
        { Adj := fun x y => G.Adj x y ∧ (x ∈ X_U ∨ y ∈ X_U)
          symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
          loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
      rcases hArr' R (fun _ _ h => h.1) with ⟨⟨cA⟩⟩ | ⟨⟨cB⟩⟩
      · have hR_cov₁ : ∀ x y, R.Adj x y → (∃ K ∈ (∅ : Finset (Finset (Fin N))), x ∈ K ∧ y ∈ K) ∨
            x ∈ X_U ∨ y ∈ X_U ∨ x ∈ (∅ : Finset (Fin N)) ∨ y ∈ (∅ : Finset (Fin N)) ∨
            (⊥ : SimpleGraph (Fin N)).Adj x y := fun _ _ h => by
          rcases h.2 with hx | hy
          · exact Or.inr (Or.inl hx)
          · exact Or.inr (Or.inr (Or.inl hy))
        have hla := blue_starForest_le_starCover (Ks₂ := ∅) (X := X_U) (U₂ := ∅) (H₂ := ⊥) ha' hR_cov₁ cA
        simp only [Finset.sum_empty, Finset.card_empty, SimpleGraph.edgeSet_bot, Set.ncard_empty,
          zero_add, add_zero] at hla
        have hXU_le : X_U.card ≤ X.card + (Us 3).card := Finset.card_union_le X (Us 3)
        dsimp only [Δ] at *; omega
      · exfalso
        have hBR_cov : ∀ x y, (G \ R).Adj x y → (∃ K ∈ Ks.toFinset, x ∈ K ∧ y ∈ K) ∨ H_3.Adj x y :=
          fun x y ⟨hGxy, hnotR⟩ => by
            by_cases hexK : ∃ K ∈ Ks, x ∈ K ∧ y ∈ K
            · obtain ⟨K, hKm', hxK, hyK⟩ := hexK; exact Or.inl ⟨K, List.mem_toFinset.mpr hKm', hxK, hyK⟩
            · have hGrem : (delIntEdgesList G Ks).Adj x y :=
                (delIntEdgesList_adj_iff_l3 G Ks x y).mpr ⟨hGxy, fun K hKm' hxy => hexK ⟨K, hKm', hxy⟩⟩
              have hxXU : x ∉ X_U := fun hx => hnotR ⟨hGxy, Or.inl hx⟩
              have hyXU : y ∉ X_U := fun hy => hnotR ⟨hGxy, Or.inr hy⟩
              rw [Finset.mem_union, not_or] at hxXU hyXU
              exact Or.inr ⟨⟨hGrem, hxXU.1, hyXU.1⟩, hxXU.2, hyXU.2⟩
        have hpack := deg_v_star_pack_sum_bound (by omega : 2 ≤ 3) hcomp Finset.Subset.rfl hdisj_Ks
          (le_trans (deleteVertsEdges_le H (Us 3)) (deleteVertsEdges_le (delIntEdgesList G Ks) X))
          hUdeg3 hBR_cov (hb_copy_leD (R := G \ R) (fun _ _ h => h.1) cB) cB
        change 3 * cb3 + ∑ h ∈ Finset.Icc 3 D, countGe b' h ≤ B_tot at hpack
        omega
    · push Not at hBtot_lt2
      let Cand := Ks.toFinset.powerset.filter (fun S' =>
        K_max ∈ S' ∧ ∑ K ∈ S', (K.card + bdryDef G D K) < 4 * cb3 + 3 * cb6)
      have hCand_ne : Cand.Nonempty := ⟨{K_max}, Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr (List.mem_toFinset.mpr hKm)),
          Finset.mem_singleton_self K_max, by simpa using by omega⟩⟩
      obtain ⟨K_blue, hKb_mem, hKb_max⟩ :=
        Finset.exists_max_image Cand (fun S' => ∑ K ∈ S', (K.card + bdryDef G D K)) hCand_ne
      have hKb_f := Finset.mem_filter.mp hKb_mem
      have hKb_sub : K_blue ⊆ Ks.toFinset := Finset.mem_powerset.mp hKb_f.1
      have hKm_Kb : K_max ∈ K_blue := hKb_f.2.1
      have hbud_lt : ∑ K ∈ K_blue, (K.card + bdryDef G D K) < 4 * cb3 + 3 * cb6 := hKb_f.2.2
      have hnot_full : K_blue ≠ Ks.toFinset := fun hEq => by rw [hEq] at hbud_lt; omega
      set K_red := Ks.toFinset \ K_blue
      let R : SimpleGraph (Fin N) :=
        { Adj := fun x y => G.Adj x y ∧
            ((∃ K ∈ K_red, x ∈ K ∧ y ∈ K) ∨ x ∈ X ∨ y ∈ X ∨ x ∈ Us 3 ∨ y ∈ Us 3)
          symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by
            rcases h2 with ⟨K, hK, hx, hy⟩ | hx | hy | hx | hy
            · exact Or.inl ⟨K, hK, hy, hx⟩
            · exact Or.inr (Or.inr (Or.inl hx))
            · exact Or.inr (Or.inl hy)
            · exact Or.inr (Or.inr (Or.inr (Or.inr hx)))
            · exact Or.inr (Or.inr (Or.inr (Or.inl hy)))⟩⟩
          loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
      have hla_cov : a'.length ≤ (∑ K ∈ K_red, K.card / 2) + X.card + (Us 3).card := by
        rcases hArr' R (fun _ _ h => h.1) with ⟨⟨cA⟩⟩ | ⟨⟨cB⟩⟩
        · have hR_cov₁ : ∀ x y, R.Adj x y → (∃ K ∈ K_red, x ∈ K ∧ y ∈ K) ∨ x ∈ X ∨ y ∈ X ∨
              x ∈ Us 3 ∨ y ∈ Us 3 ∨ (⊥ : SimpleGraph (Fin N)).Adj x y := fun _ _ h => by
            rcases h.2 with hK | hxX | hyX | hxU | hyU
            · exact Or.inl hK
            · exact Or.inr (Or.inl hxX)
            · exact Or.inr (Or.inr (Or.inl hyX))
            · exact Or.inr (Or.inr (Or.inr (Or.inl hxU)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hyU))))
          have h1 := blue_starForest_le_starCover (Ks₂ := K_red) (X := X) (U₂ := Us 3) (H₂ := ⊥) ha' hR_cov₁ cA
          simp only [SimpleGraph.edgeSet_bot, Set.ncard_empty, add_zero] at h1
          exact h1
        · exfalso
          have hBR_cov : ∀ x y, (G \ R).Adj x y → (∃ K ∈ K_blue, x ∈ K ∧ y ∈ K) ∨ H_3.Adj x y :=
            fun x y ⟨hGxy, hnotR⟩ => by
              by_cases hexK : ∃ K ∈ Ks, x ∈ K ∧ y ∈ K
              · obtain ⟨K, hKm', hxK, hyK⟩ := hexK
                by_cases hKb : K ∈ K_blue
                · exact Or.inl ⟨K, hKb, hxK, hyK⟩
                · exact absurd ⟨hGxy, Or.inl ⟨K, Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hKm', hKb⟩, hxK, hyK⟩⟩ hnotR
              · have hGrem : (delIntEdgesList G Ks).Adj x y :=
                  (delIntEdgesList_adj_iff_l3 G Ks x y).mpr ⟨hGxy, fun K hKm' hxy => hexK ⟨K, hKm', hxy⟩⟩
                by_cases hxX : x ∈ X; · exact absurd ⟨hGxy, Or.inr (Or.inl hxX)⟩ hnotR
                by_cases hyX : y ∈ X; · exact absurd ⟨hGxy, Or.inr (Or.inr (Or.inl hyX))⟩ hnotR
                by_cases hxU : x ∈ Us 3; · exact absurd ⟨hGxy, Or.inr (Or.inr (Or.inr (Or.inl hxU)))⟩ hnotR
                by_cases hyU : y ∈ Us 3; · exact absurd ⟨hGxy, Or.inr (Or.inr (Or.inr (Or.inr hyU)))⟩ hnotR
                exact Or.inr ⟨⟨hGrem, hxX, hyX⟩, hxU, hyU⟩
          have hpack := deg_v_star_pack_sum_bound (by omega : 2 ≤ 3) hcomp hKb_sub
            (hdisj_Ks.subset hKb_sub)
            (le_trans (deleteVertsEdges_le H (Us 3)) (deleteVertsEdges_le (delIntEdgesList G Ks) X))
            hUdeg3 hBR_cov (hb_copy_leD (R := G \ R) (fun _ _ h => h.1) cB) cB
          change 3 * cb3 + ∑ h ∈ Finset.Icc 3 D, countGe b' h ≤ _ at hpack
          omega
      have hsum_sdiff : (∑ K ∈ K_red, K.card / 2) + (∑ K ∈ K_blue, K.card / 2) =
          ∑ K ∈ Ks.toFinset, K.card / 2 := Finset.sum_sdiff hKb_sub
      rw [List.sum_toFinset _ hnd, hw_eq] at hsum_sdiff
      set W_blue := ∑ K ∈ K_blue, K.card / 2
      have hla : W_blue + a'.length ≤ Δ + (Us 3).card := by dsimp only [Δ]; omega
      obtain ⟨K₀, hK₀_sdiff⟩ := Finset.sdiff_nonempty.mpr fun hsub => hnot_full (Finset.Subset.antisymm hKb_sub hsub)
      have hK₀_Ks : K₀ ∈ Ks.toFinset := (Finset.mem_sdiff.mp hK₀_sdiff).1
      have hK₀_not : K₀ ∉ K_blue := (Finset.mem_sdiff.mp hK₀_sdiff).2
      have hK₀_comp : OddDegDComp G D K₀ := hcomp K₀ (List.mem_toFinset.mp hK₀_Ks)
      have hbud_ge : 4 * cb3 + 3 * cb6 ≤ ∑ K ∈ insert K₀ K_blue, (K.card + bdryDef G D K) := by
        by_contra hlt; push Not at hlt
        have hle := hKb_max (insert K₀ K_blue) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
          (Finset.insert_subset_iff.mpr ⟨hK₀_Ks, hKb_sub⟩), Finset.mem_insert_of_mem hKm_Kb, hlt⟩)
        rw [Finset.sum_insert hK₀_not] at hle; have := hK₀_comp.hge; omega
      set K_rest := K_blue.erase K_max; set W_rest := ∑ K ∈ K_rest, K.card / 2
      have hWb : W_blue = K_max.card / 2 + W_rest :=
        (Finset.add_sum_erase K_blue (fun K => K.card / 2) hKm_Kb).symm
      have hsplit_ins : ∑ K ∈ insert K₀ K_blue, (K.card + bdryDef G D K) =
          (K₀.card + bdryDef G D K₀) + (K_max.card + bdryDef G D K_max) +
            ∑ K ∈ K_rest, (K.card + bdryDef G D K) := by
        rw [Finset.sum_insert hK₀_not, ← Finset.add_sum_erase K_blue (fun K => K.card + bdryDef G D K) hKm_Kb]; ring
      have hK₀_bud := oddDegDComp_budget_le (by omega) hK₀_comp
      have hKm_bud := oddDegDComp_budget_le (by omega) (hcomp K_max hKm)
      have hrest_bud : ∑ K ∈ K_rest, (K.card + bdryDef G D K) ≤ 4 * W_rest := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun K hK => by
          have hKc := hcomp K (List.mem_toFinset.mp (hKb_sub (Finset.mem_of_mem_erase hK)))
          have := oddDegDComp_budget_le (by omega) hKc; have := oddDegDComp_two_mul_w_ge_D hKc; omega
      have hK₀_le := hKmax K₀ (List.mem_toFinset.mp hK₀_Ks)
      have hKm_D := oddDegDComp_two_mul_w_ge_D (hcomp K_max hKm)
      have h4cb_all : 4 * cb3 + 3 * cb6 ≤ 4 * W_blue + 2 * D - 2 := by
        have h1 : 1 ≤ 2 * (K_max.card / 2) + D := by omega
        have h2 : 1 ≤ 2 * (K₀.card / 2) + D := by omega
        have h3 : 2 ≤ 4 * W_blue + 2 * D := by omega
        omega
      have h8 : 8 * cb3 ≤ 8 * W_blue + D - 16 := by
        omega
      have hsub3 : layerW (shiftFam n m d S 0) 3 ≤ Δ + (Us 3).card + (cb3 - 1 - W_blue) := by
        have h1 : layerW (shiftFam n m d S 0) 3 + W_blue ≤ Δ + (Us 3).card + cb3 - 1 := by omega
        omega
      omega


end Erdos561
