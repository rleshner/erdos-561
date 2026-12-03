module

public import Erdos561.Gap3.Leaf3.Gap3Leaf3MinKInterior

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-- Symmetric Red-side `fitBdryL3_master_of_le_ZH0` (via `arrows_swap`), with optional `extra`
per-layer bonus slack absorbed by `e_min - W`. -/
theorem fitBdryL3_master_of_le_ZH0_red {N D : ℕ} (hD4 : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {Ks : List (Finset (Fin N))} (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X : Finset (Fin N)} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    (a b : List ℕ) (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    (F : Finset (List ℕ × List ℕ)) (Δ W e_min : ℕ)
    (he_tot : D * Δ + e_min + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤ G.edgeSet.ncard)
    (ht_pos : 1 ≤ (b.drop (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2)).length)
    (hfitB : excessSum (b.drop (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2)) +
      2 * (b.drop (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2)).length ≤ K_star.card)
    (hW1 : layerW F 1 + K_star.card / 2 ≤ Δ +
      (b.drop (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2)).length +
      (a.drop ((∑ K ∈ Ks₁, K.card / 2) + X.card)).length - 1)
    (T_fb : Finset ℕ) (hT_sub : T_fb ⊆ Finset.Icc 2 D)
    (hT_fb : ∀ h ∈ T_fb, layerW F h ≤ Δ +
      (countGe (a.drop ((∑ K ∈ Ks₁, K.card / 2) + X.card)) h -
        (K_star.card / 2 + 1 - (b.drop (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2)).length)))
    (extra : ℕ → ℕ)
    (hW_extra : W + ∑ h ∈ Finset.Icc 2 D \ T_fb, extra h ≤ e_min)
    (hU_fb : ∀ h ∈ Finset.Icc 2 D \ T_fb,
      ∃ α β : ℕ, α + β = h - 1 ∧ (α = 0 ∨ β = 0 ∨ (Even α ∧ Even β)) ∧
        layerW F h ≤ Δ + tauAB (deleteVertsEdges (delIntEdgesList G Ks) X) α β + extra h)
    (Z : Finset (Fin N)) (z : ℕ → ℕ)
    (hH₀_deg : ∀ v : Fin N, (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) Z).degree v ≤ 1)
    (he_peel : (∑ h ∈ Finset.Icc 2 D, z h) + Z.card +
      (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) Z).edgeSet.ncard ≤
      (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard)
    (htau_le_z : ∀ h ∈ Finset.Icc 2 D, ∀ α β : ℕ,
      α + β = h - 1 → (α = 0 ∨ β = 0 ∨ (Even α ∧ Even β)) →
      tauAB (deleteVertsEdges (delIntEdgesList G Ks) X) α β ≤ z h)
    (hhit_le_z : ∀ (l : List ℕ) (G' : SimpleGraph (Fin N)) (c : (starForestL l).Copy G')
      (J : Finset (Fin l.length)),
      (∀ i ∈ J, ∀ j : Fin l[i], (deleteVertsEdges (delIntEdgesList G Ks) X).Adj (c ⟨i, 0⟩) (c ⟨i, j.succ⟩)) →
      (∀ i ∈ J, ∃ j : Fin (l[i] + 1), c ⟨i, j⟩ ∈ Z) →
      ∀ h ∈ Finset.Icc 2 D, (J.filter (fun i => h ≤ l[i])).card ≤ z h)
    (ht_le_ZH₀ : (b.drop (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2)).length - 1 ≤
      Z.card + (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) Z).edgeSet.ncard) :
    (∑ h ∈ Finset.Icc 1 D, layerW F h) + W ≤ G.edgeSet.ncard := by
  set Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
  have hKs₂_sub : Ks₂ ⊆ Ks.toFinset.erase K_star := Finset.sdiff_subset
  have hKs₁_eq : (Ks.toFinset.erase K_star) \ Ks₂ = Ks₁ := Finset.sdiff_sdiff_eq_self hKs₁
  let w_sw : FitBdryL3 := {
    N := N, D := D, hD := hD4, G := G, Ks := Ks, hcomp := hcomp,
    X := X, K_star := K_star, hK := hK, Ks₁ := Ks₂, hKs₁ := hKs₂_sub,
    a := b, b := a, ha := hb, hb := ha, hArr := arrows_swap hArr
  }
  have hW₂_sw : w_sw.W₂ = ∑ K ∈ Ks₁, K.card / 2 := by
    dsimp only [w_sw, FitBdryL3.W₂, FitBdryL3.Ks₂]; rw [hKs₁_eq]
  have ha'_sw : w_sw.a' = b.drop (∑ K ∈ Ks₂, K.card / 2) := rfl
  have hb'_sw : w_sw.b' = a.drop ((∑ K ∈ Ks₁, K.card / 2) + X.card) := by
    dsimp only [w_sw, FitBdryL3.b']; rw [hW₂_sw]
  exact fitBdryL3_master_of_le_ZH0 w_sw F Δ W e_min hD4 he_tot
    (ha'_sw ▸ ht_pos) (ha'_sw ▸ hfitB) (ha'_sw ▸ hb'_sw ▸ hW1)
    T_fb hT_sub (fun h hh => ha'_sw ▸ hb'_sw ▸ hT_fb h hh) extra hW_extra hU_fb
    Z z hH₀_deg he_peel htau_le_z hhit_le_z (ha'_sw ▸ ht_le_ZH₀)

/-- Red-side `BothFit` vertex-budget bound keeping `X` on the Blue (`b`) side (via `nu_vertex_isolation`
and `matchingNum H ≤ Z.card + e(H₀)`):
`excessSum w.a' + 2 * w.a'.length + w.b'.length ≤ w.K_star.card + 1 + Z.card + e(H₀)`. -/
lemma fitBdryL3_bothFit_edge_bound_left (w : FitBdryL3)
    (hs_pos : 1 ≤ w.a'.length)
    (Z : Finset (Fin w.N))
    (hlt : Z.card + (deleteVertsEdges w.H Z).edgeSet.ncard < w.b'.length) :
    w.a'.sum + w.a'.length + w.b'.length ≤
      w.K_star.card + 1 + Z.card + (deleteVertsEdges w.H Z).edgeSet.ncard := by
  have hnu_le : matchingNum w.H ≤ Z.card + (deleteVertsEdges w.H Z).edgeSet.ncard := by
    obtain ⟨M, hMle, hMdeg, hMcard⟩ := hasMatchingOfSize_matchingNum w.H
    set H₀ := deleteVertsEdges w.H Z
    let E_Z := M.edgeFinset.filter (fun e => ∃ v ∈ Z, v ∈ e)
    let E_0 := M.edgeFinset \ E_Z
    have hEZ_le : E_Z.card ≤ Z.card := by
      let pickZ : Sym2 (Fin w.N) → Fin w.N := fun e =>
        if h : ∃ v ∈ Z, v ∈ e then h.choose else
          (Finset.card_pos.mp (show 0 < w.K_star.card by
            have := oddDegDComp_card_eq (w.hcomp w.K_star w.hK); omega)).choose
      have hinj : Set.InjOn pickZ (E_Z : Set (Sym2 (Fin w.N))) := by
        intro e₁ he₁ e₂ he₂ heq
        have h1 : ∃ v ∈ Z, v ∈ e₁ := (Finset.mem_filter.mp he₁).2
        have h2 : ∃ v ∈ Z, v ∈ e₂ := (Finset.mem_filter.mp he₂).2
        dsimp only [pickZ] at heq; rw [dif_pos h1, dif_pos h2] at heq
        set v := h1.choose
        have hv1 : v ∈ e₁ := h1.choose_spec.2
        have hv2 : v ∈ e₂ := heq ▸ h2.choose_spec.2
        have he1M : e₁ ∈ M.edgeFinset := (Finset.mem_filter.mp he₁).1
        have he2M : e₂ ∈ M.edgeFinset := (Finset.mem_filter.mp he₂).1
        obtain ⟨u₁, hu₁⟩ := Sym2.mem_iff_exists.mp hv1
        obtain ⟨u₂, hu₂⟩ := Sym2.mem_iff_exists.mp hv2
        rw [hu₁] at he1M; rw [hu₂] at he2M
        have hadj1 : M.Adj v u₁ := mem_edgeFinset.mp he1M
        have hadj2 : M.Adj v u₂ := mem_edgeFinset.mp he2M
        have hu_eq : u₁ = u₂ := by
          by_contra hne
          have hsub : ({u₁, u₂} : Finset (Fin w.N)) ⊆ M.neighborFinset v := by
            intro x hx; rw [mem_neighborFinset]
            rcases Finset.mem_insert.mp hx with rfl | hx2
            · exact hadj1
            · rw [Finset.mem_singleton.mp hx2]; exact hadj2
          have hc := Finset.card_le_card hsub
          rw [Finset.card_pair hne, M.card_neighborFinset_eq_degree] at hc
          have := hMdeg v; omega
        rw [hu₁, hu₂, hu_eq]
      calc E_Z.card = (E_Z.image pickZ).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ Z.card := Finset.card_le_card fun y hy => by
            rcases Finset.mem_image.mp hy with ⟨e, he, rfl⟩
            have h1 : ∃ v ∈ Z, v ∈ e := (Finset.mem_filter.mp he).2
            dsimp only [pickZ]; rw [dif_pos h1]; exact h1.choose_spec.1
    have hE0_le : E_0.card ≤ H₀.edgeFinset.card := by
      refine Finset.card_le_card fun e he => ?_
      have heM := (Finset.mem_sdiff.mp he).1
      have hnoZ : ¬ ∃ v ∈ Z, v ∈ e := fun h => (Finset.mem_sdiff.mp he).2 (Finset.mem_filter.mpr ⟨heM, h⟩)
      induction e using Sym2.ind with
      | _ x y =>
        rw [mem_edgeFinset] at heM ⊢
        exact ⟨hMle heM, fun hx => hnoZ ⟨x, hx, Sym2.mem_mk_left x y⟩,
          fun hy => hnoZ ⟨y, hy, Sym2.mem_mk_right x y⟩⟩
    have hpart := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset
      (fun e => ∃ v ∈ Z, v ∈ e) M.edgeFinset)
    have hm_card : M.edgeFinset.card = M.edgeSet.ncard := by
      rw [← Set.ncard_coe_finset, coe_edgeFinset]
    have h0_card : H₀.edgeFinset.card = H₀.edgeSet.ncard := by
      rw [← Set.ncard_coe_finset, coe_edgeFinset]
    dsimp only [E_0, E_Z] at hEZ_le hE0_le hpart
    omega
  have hnu := (nu_vertex_isolation w.ha w.hb w.hArr w.hK w.hKs₁ (X := w.X) hs_pos (by
    dsimp only [FitBdryL3.b', FitBdryL3.W₂, FitBdryL3.Ks₂, FitBdryL3.H] at hnu_le hlt; omega)).1
  have ha'_v : IsValidSeq w.a' := isValidSeq_drop w.ha w.W₁ (by
    have : w.a'.length = w.a.length - w.W₁ := List.length_drop ..; omega)
  have hsum := list_sum_eq_len_add_excessSum ha'_v
  dsimp only [FitBdryL3.a', FitBdryL3.b', FitBdryL3.W₁, FitBdryL3.W₂, FitBdryL3.Ks₂, FitBdryL3.H] at hsum hnu_le ⊢
  omega

/-- For any `h ∈ Icc 3 D` in `C_hit` (i.e.
`max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1) + countGe b_top 2 - 1) < layerW F h`),
any `(x, u, v)` achieving `layerW F h` on `shiftFam n m d S 0` with `b_top[0] = 2` MUST have `3 ≤ v`! -/
lemma chit_witness_v_ge3 {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
    {d : ℕ} {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d)
    {a_top b_top : List ℕ} (htop : (a_top, b_top) ∈ shiftFam n m d S 0)
    {h : ℕ} (hh3 : 3 ≤ h)
    (hChit_h : max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1) + countGe b_top 2 - 1) <
      layerW (shiftFam n m d S 0) h)
    {a b : List ℕ} (hmem : (a, b) ∈ shiftFam n m d S 0)
    {u v : ℕ} (hv1 : 1 ≤ v) (huv : u + v = h + 1)
    (ha_pos : 1 ≤ countGe a u) (hb_pos : 1 ≤ countGe b v)
    (hEq : layerW (shiftFam n m d S 0) h = countGe a u + countGe b v - 1) :
    3 ≤ v := by
  have hval_top := isValidFam_shiftFam hn hm d S 0 (a_top, b_top) htop
  by_contra hlt; push Not at hlt
  have hv_cases : v = 1 ∨ v = 2 := by omega
  rcases hv_cases with rfl | rfl
  · have hu_eq : u = h := by omega
    rw [hu_eq] at ha_pos hEq
    have h1 := shiftFam_uv_le_of_mem hn hm hS htop hmem ha_pos hb_pos
    have hcg1 : countGe b_top 1 = b_top.length := ns_countGe_one_eq_length hval_top.2
    omega
  · have hu_eq : u = h - 1 := by omega
    rw [hu_eq] at ha_pos hEq
    have h1 := shiftFam_uv_le_of_mem hn hm hS htop hmem ha_pos hb_pos
    omega

/-- Transfers `layerW F h` onto any fixed witness `(a, b) ∈ F` for `(Ks, X, K_star, Ks₁)`:
returns `(u, v)` with `u + v = h + 1`, `layerW F h + w_star + 1 ≤ Δ + countGe a' u + countGe b' v`,
and `3 ≤ v` whenever `h ∈ C_hit` (`3 ≤ h` and `max(...) < layerW F h`). -/
lemma layerW_shiftFam_uv_on_witness {N D : ℕ} {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    {a_top b_top : List ℕ} (htop : (a_top, b_top) ∈ shiftFam n m d S 0)
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X : Finset (Fin N)} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {a b : List ℕ} (hmem : (a, b) ∈ shiftFam n m d S 0)
    (hs_pos : 1 ≤ (a.drop (∑ K ∈ Ks₁, K.card / 2)).length)
    {h : ℕ} (hh1 : 1 ≤ h) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let Δ := (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card
    ∃ u v : ℕ, 1 ≤ u ∧ 1 ≤ v ∧ u + v = h + 1 ∧
      layerW (shiftFam n m d S 0) h + K_star.card / 2 + 1 ≤
        Δ + countGe (a.drop W₁) u + countGe (b.drop (W₂ + X.card)) v ∧
      (3 ≤ h → max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1) + countGe b_top 2 - 1) <
        layerW (shiftFam n m d S 0) h → 3 ≤ v) := by
  intro W₁ W₂ Δ
  change 1 ≤ (a.drop W₁).length at hs_pos
  set F := shiftFam n m d S 0
  have hval := isValidFam_shiftFam hn hm d S 0 (a, b) hmem
  have hw_eq : (Ks.map (fun K => K.card / 2)).sum = (Ks.map (fun K => (K.card - 1) / 2)).sum := by
    congr 1; exact List.map_congr_left fun K hKm => by have := oddDegDComp_card_eq (hcomp K hKm); omega
  have hΔ_eq : Δ = W₁ + W₂ + X.card + K_star.card / 2 := by
    have hsum_all : ∑ K ∈ Ks.toFinset, K.card / 2 = (Ks.map (fun K => (K.card - 1) / 2)).sum := by
      rw [List.sum_toFinset _ hnd, hw_eq]
    have herase : K_star.card / 2 + ∑ K ∈ Ks.toFinset.erase K_star, K.card / 2 =
        (Ks.map (fun K => (K.card - 1) / 2)).sum := by
      rw [← hsum_all]; exact Finset.add_sum_erase Ks.toFinset (fun K => K.card / 2) (List.mem_toFinset.mpr hK)
    have hpart : W₂ + W₁ = ∑ K ∈ Ks.toFinset.erase K_star, K.card / 2 := Finset.sum_sdiff hKs₁
    dsimp only [Δ]; omega
  by_cases hW0 : layerW F h = 0
  · refine ⟨1, h, le_rfl, hh1, by omega, ?_, fun _ hlt => by omega⟩
    have ha'_v : IsValidSeq (a.drop W₁) := isValidSeq_drop hval.1 W₁ (by
      change W₁ < a.length
      have : (a.drop W₁).length = a.length - W₁ := List.length_drop ..; omega)
    have hcg1 : countGe (a.drop W₁) 1 = (a.drop W₁).length := ns_countGe_one_eq_length ha'_v
    omega
  · have hpos : 1 ≤ layerW F h := Nat.pos_of_ne_zero hW0
    obtain ⟨x₁, hx₁S, u, v, hu1, hv1, huv, hAn, hBm, hEq⟩ :=
      layerW_shiftFam_achieved_UV hn hm hS hh1 hpos
    set a₁ := n.drop x₁
    set b₁ := m.drop (d - x₁)
    have hca₁ : countGe a₁ u = countGe n u - x₁ := ns_countGe_drop_antitone hn.2.2 x₁ u
    have hcb₁ : countGe b₁ v = countGe m v - (d - x₁) := ns_countGe_drop_antitone hm.2.2 (d - x₁) v
    have hmem₁ : (a₁, b₁) ∈ F := by
      rw [mem_shiftFam_iff]
      refine ⟨?_, x₁, hx₁S, 0, le_rfl, ?_, ?_⟩
      · constructor
        · exact List.ne_nil_of_length_pos (by
            have : countGe a₁ u ≤ a₁.length := List.length_filter_le ..; dsimp only; omega)
        · exact List.ne_nil_of_length_pos (by
            have : countGe b₁ v ≤ b₁.length := List.length_filter_le ..; dsimp only; omega)
      · exact (dropSeqIter_zero (fun z hz => hn.2.1 z (List.mem_of_mem_drop hz))).symm
      · rw [Nat.sub_zero]; exact (dropSeqIter_zero (fun z hz => hm.2.1 z (List.mem_of_mem_drop hz))).symm
    have hx₁_le : x₁ ≤ d := hS x₁ hx₁S
    have htr := shiftFam_uv_le_of_mem hn hm hS hmem hmem₁ (u := u) (v := v) (by omega) (by omega)
    have hca' : countGe (a.drop W₁) u = countGe a u - W₁ := ns_countGe_drop_antitone hval.1.2.2 W₁ u
    have hcb' : countGe (b.drop (W₂ + X.card)) v = countGe b v - (W₂ + X.card) :=
      ns_countGe_drop_antitone hval.2.2.2 (W₂ + X.card) v
    refine ⟨u, v, hu1, hv1, by omega, ?_, fun hh3 hChit_h =>
      chit_witness_v_ge3 hn hm hS htop hh3 hChit_h hmem₁ hv1 (by omega) (by omega) (by omega)
        (by omega)⟩
    change layerW F h = _ at hEq; omega

/-- Closes `BothFit` (`4 ≤ D`) on `(Ks, X)` whenever `Z.card + e(H₀) < min (s - 1) (t - 1)`,
`hChit` holds, AND either `2 ∈ T` Branch A holds OR `∃ h ∈ Icc 2 D` not needing `u h = 1`. -/
theorem leaf3_bothFit_close_of_not_pure_u1 {N D : ℕ} (hD4 : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S 0)) (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    {a_top b_top : List ℕ} (htop : (a_top, b_top) ∈ shiftFam n m d S 0)
    (hca_top2 : 1 ≤ countGe a_top 2)
    {h_C : ℕ} (hh_C_mem : h_C ∈ Finset.Icc 3 D)
    (hChit_hC : max (countGe a_top h_C + b_top.length - 1) (countGe a_top (h_C - 1) + countGe b_top 2 - 1) <
      layerW (shiftFam n m d S 0) h_C)
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X : Finset (Fin N)}
    (he_del : G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard)
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (hW_le : layerW (shiftFam n m d S 0) (D + 1) ≤ (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {a b : List ℕ} (hmem : (a, b) ∈ shiftFam n m d S 0)
    (hs_pos : 1 ≤ (a.drop (∑ K ∈ Ks₁, K.card / 2)).length)
    (ht_pos : 1 ≤ (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length)
    (hfitA : excessSum (a.drop (∑ K ∈ Ks₁, K.card / 2)) +
      2 * (a.drop (∑ K ∈ Ks₁, K.card / 2)).length ≤ K_star.card)
    (hfitB : excessSum (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) +
      2 * (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length ≤ K_star.card)
    (hst : K_star.card / 2 + 2 ≤ (a.drop (∑ K ∈ Ks₁, K.card / 2)).length +
      (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length)
    (Z : Finset (Fin N))
    (hZe_le : Z.card + (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) Z).edgeSet.ncard ≤
      (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard)
    (hnot_u1 : a_top.length + countGe b_top 2 - 1 ≤ countGe a_top 2 + b_top.length - 1 ∨
      ∃ h ∈ Finset.Icc 2 D, ∃ u₀ v₀ : ℕ, 2 ≤ u₀ ∧ 1 ≤ v₀ ∧ u₀ + v₀ = h + 1 ∧
        (h ≠ h_C ∨ 2 ≤ v₀) ∧
        layerW (shiftFam n m d S 0) h + K_star.card / 2 + 1 ≤
          ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
          countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) u₀ +
          countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) v₀) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  set F := shiftFam n m d S 0
  set w_tot := (Ks.map (fun K => (K.card - 1) / 2)).sum
  set Δ := w_tot + X.card
  set W₁ := ∑ K ∈ Ks₁, K.card / 2
  set W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  have hval := isValidFam_shiftFam hn hm d S 0 (a, b) hmem
  have hval_top := isValidFam_shiftFam hn hm d S 0 (a_top, b_top) htop
  let w : FitBdryL3 := {
    N := N, D := D, hD := hD4, G := G, Ks := Ks, hcomp := hcomp,
    X := X, K_star := K_star, hK := hK, Ks₁ := Ks₁, hKs₁ := hKs₁,
    a := a, b := b, ha := hval.1, hb := hval.2, hArr := hG (a, b) hmem
  }
  have hKcard : w.K_star.card = 2 * w.w_star + 1 := by
    have := oddDegDComp_card_eq (hcomp K_star hK); dsimp only [w, FitBdryL3.w_star]; omega
  have hs_le : w.a'.length ≤ w.w_star := by
    change (a.drop W₁).length ≤ K_star.card / 2; omega
  have ha'_v : IsValidSeq w.a' := isValidSeq_drop w.ha w.W₁ (by
    change W₁ < a.length
    have : (a.drop W₁).length = a.length - W₁ := List.length_drop ..
    omega)
  have hSa_e : w.a'.sum + w.a'.length + w.b'.length ≤
      w.K_star.card + 1 + Z.card + (deleteVertsEdges w.H Z).edgeSet.ncard := by
    by_cases hlt_t : Z.card + (deleteVertsEdges w.H Z).edgeSet.ncard < w.b'.length
    · exact fitBdryL3_bothFit_edge_bound_left w hs_pos Z hlt_t
    · have hsum := list_sum_eq_len_add_excessSum ha'_v
      change excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card at hfitA
      omega
  have hb'_len : 1 ≤ w.b'.length := ht_pos
  have hb'_v : IsValidSeq w.b' := isValidSeq_drop w.hb (w.W₂ + w.X.card) (by
    change W₂ + X.card < b.length
    have : (b.drop (W₂ + X.card)).length = b.length - (W₂ + X.card) := List.length_drop ..
    omega)
  have hSb_e : w.b'.sum + w.a'.length + w.b'.length ≤
      w.K_star.card + 1 + Z.card + (deleteVertsEdges w.H Z).edgeSet.ncard := by
    by_cases hlt_s : Z.card + (deleteVertsEdges w.H Z).edgeSet.ncard < w.a'.length - 1
    · have h1 := fitBdryL3_bothFit_edge_bound w hs_pos hs_le Z hlt_s
      have hsum := list_sum_eq_len_add_excessSum hb'_v
      omega
    · have hsum := list_sum_eq_len_add_excessSum hb'_v
      change excessSum w.b' + 2 * w.b'.length ≤ w.K_star.card at hfitB
      omega
  -- Build `(u, v)` on `Icc 1 D` using `layerW_shiftFam_uv_on_witness`, overriding one `h*` with `2 ≤ u h*`.
  have hgen : ∀ h ∈ Finset.Icc 1 D, ∃ u v : ℕ, 1 ≤ u ∧ 1 ≤ v ∧ u + v = h + 1 ∧
      layerW F h + w.w_star + 1 ≤ Δ + countGe w.a' u + countGe w.b' v ∧
      (3 ≤ h → max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1) + countGe b_top 2 - 1) <
        layerW F h → 3 ≤ v) := fun h hh =>
    layerW_shiftFam_uv_on_witness hn hm hS htop hnd hcomp hK hKs₁ hmem hs_pos (Finset.mem_Icc.mp hh).1
  have hex_u2 : ∃ h_u ∈ Finset.Icc 2 D, ∃ u₀ v₀ : ℕ, 2 ≤ u₀ ∧ 1 ≤ v₀ ∧ u₀ + v₀ = h_u + 1 ∧
      (h_u ≠ h_C ∨ 2 ≤ v₀) ∧
      layerW F h_u + w.w_star + 1 ≤ Δ + countGe w.a' u₀ + countGe w.b' v₀ := by
    rcases hnot_u1 with hbrA | hex
    · refine ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, 2, 1, le_rfl, le_rfl, rfl,
        Or.inl (by have := (Finset.mem_Icc.mp hh_C_mem).1; omega), ?_⟩
      by_cases hW2_0 : layerW F 2 = 0
      · have hΔ_ge : w.w_star ≤ Δ := by
          have hw_eq : (Ks.map (fun K => K.card / 2)).sum = w_tot := by
            congr 1; exact List.map_congr_left fun K hKm => by have := oddDegDComp_card_eq (hcomp K hKm); omega
          have hsum_all : ∑ K ∈ Ks.toFinset, K.card / 2 = w_tot := by rw [List.sum_toFinset _ hnd, hw_eq]
          have := Finset.single_le_sum (f := fun K => K.card / 2) (fun _ _ => Nat.zero_le _) (List.mem_toFinset.mpr hK)
          dsimp only [Δ, w, FitBdryL3.w_star]; omega
        have hcg1 : countGe w.b' 1 = w.b'.length := ns_countGe_one_eq_length hb'_v
        omega
      · have hpos2 : 1 ≤ layerW F 2 := Nat.pos_of_ne_zero hW2_0
        obtain ⟨x₁, hx₁S, u₁, v₁, hu₁, hv₁, huv₁, hAn, hBm, hEq⟩ :=
          layerW_shiftFam_achieved_UV hn hm hS (by omega : 1 ≤ 2) hpos2
        set a₁ := n.drop x₁
        set b₁ := m.drop (d - x₁)
        have hca₁ : countGe a₁ u₁ = countGe n u₁ - x₁ := ns_countGe_drop_antitone hn.2.2 x₁ u₁
        have hcb₁ : countGe b₁ v₁ = countGe m v₁ - (d - x₁) := ns_countGe_drop_antitone hm.2.2 (d - x₁) v₁
        have hmem₁ : (a₁, b₁) ∈ F := by
          rw [mem_shiftFam_iff]
          refine ⟨?_, x₁, hx₁S, 0, le_rfl, ?_, ?_⟩
          · constructor
            · exact List.ne_nil_of_length_pos (by
                have : countGe a₁ u₁ ≤ a₁.length := List.length_filter_le ..; dsimp only; omega)
            · exact List.ne_nil_of_length_pos (by
                have : countGe b₁ v₁ ≤ b₁.length := List.length_filter_le ..; dsimp only; omega)
          · exact (dropSeqIter_zero (fun z hz => hn.2.1 z (List.mem_of_mem_drop hz))).symm
          · rw [Nat.sub_zero]; exact (dropSeqIter_zero (fun z hz => hm.2.1 z (List.mem_of_mem_drop hz))).symm
        have hW2_le_top : layerW F 2 ≤ countGe a_top 2 + b_top.length - 1 := by
          have hx₁_le : x₁ ≤ d := hS x₁ hx₁S
          have hcases : (u₁ = 1 ∧ v₁ = 2) ∨ (u₁ = 2 ∧ v₁ = 1) := by omega
          rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have h1 := shiftFam_uv_le_of_mem hn hm hS htop hmem₁ (u := 1) (v := 2) (by omega) (by omega)
            have hcg1 : countGe a_top 1 = a_top.length := ns_countGe_one_eq_length hval_top.1
            change layerW F 2 = _ at hEq; omega
          · have h1 := shiftFam_uv_le_of_mem hn hm hS htop hmem₁ (u := 2) (v := 1) (by omega) (by omega)
            have hcg1 : countGe b_top 1 = b_top.length := ns_countGe_one_eq_length hval_top.2
            change layerW F 2 = _ at hEq; omega
        have htop_le_ab : countGe a_top 2 + b_top.length - 1 ≤ countGe a 2 + b.length - 1 := by
          have h1 := shiftFam_uv_le_of_mem hn hm hS hmem htop (u := 2) (v := 1) hca_top2
            (by rw [ns_countGe_one_eq_length hval_top.2]; exact isValidSeq_length_pos hval_top.2)
          have hcg1_b : countGe b_top 1 = b_top.length := ns_countGe_one_eq_length hval_top.2
          have hcg1_b' : countGe b 1 = b.length := ns_countGe_one_eq_length hval.2
          omega
        have hw_eq : (Ks.map (fun K => K.card / 2)).sum = w_tot := by
          congr 1; exact List.map_congr_left fun K hKm => by have := oddDegDComp_card_eq (hcomp K hKm); omega
        have hΔ_eq : Δ = W₁ + W₂ + X.card + w.w_star := by
          have hsum_all : ∑ K ∈ Ks.toFinset, K.card / 2 = w_tot := by rw [List.sum_toFinset _ hnd, hw_eq]
          have herase : w.w_star + ∑ K ∈ Ks.toFinset.erase K_star, K.card / 2 = w_tot := by
            rw [← hsum_all]; exact Finset.add_sum_erase Ks.toFinset (fun K => K.card / 2) (List.mem_toFinset.mpr hK)
          have hpart : W₂ + W₁ = ∑ K ∈ Ks.toFinset.erase K_star, K.card / 2 := Finset.sum_sdiff hKs₁
          dsimp only [Δ]; omega
        have hca2 : countGe w.a' 2 = countGe a 2 - W₁ := ns_countGe_drop_antitone hval.1.2.2 W₁ 2
        have hcb1 : countGe w.b' 1 = b.length - (W₂ + X.card) := by
          have hb'_v : IsValidSeq w.b' := isValidSeq_drop w.hb (w.W₂ + w.X.card) (by
            change W₂ + X.card < b.length
            have h1 : 1 ≤ b.length - (W₂ + X.card) := by
              rw [← List.length_drop]; exact ht_pos
            omega)
          rw [ns_countGe_one_eq_length hb'_v]; exact List.length_drop ..
        rw [hca2, hcb1]; dsimp only [Δ, w_tot, w, FitBdryL3.w_star] at hΔ_eq ⊢; omega
    · exact hex
  obtain ⟨h_u, hh_u_mem, u₀, v₀, hu₀2, hv₀1, huv₀, hne_or_v2, hWh_u⟩ := hex_u2
  let uf : ℕ → ℕ := fun h =>
    if heq : h = h_u then u₀
    else if hh : h ∈ Finset.Icc 1 D then (hgen h hh).choose else 1
  let vf : ℕ → ℕ := fun h =>
    if heq : h = h_u then v₀
    else if hh : h ∈ Finset.Icc 1 D then (hgen h hh).choose_spec.choose else 1
  have hsum_le : ∑ h ∈ Finset.Icc 1 D, layerW F h ≤ D * Δ + H.edgeSet.ncard := by
    refine le_trans (fitBdryL3_bothFit_thm33_close w F Δ (Z.card + (deleteVertsEdges w.H Z).edgeSet.ncard)
      hs_pos ht_pos hfitA hfitB hst (by omega) (by omega) uf vf ?_ ?_ ?_) (by
        change D * Δ + (Z.card + (deleteVertsEdges H Z).edgeSet.ncard) ≤ D * Δ + H.edgeSet.ncard; omega)
    · intro h hh
      by_cases heq : h = h_u
      · subst heq; dsimp only [uf, vf]; rw [dif_pos rfl, dif_pos rfl]; exact ⟨by omega, hv₀1, huv₀, hWh_u⟩
      · dsimp only [uf, vf]; rw [dif_neg heq, dif_neg heq, dif_pos hh, dif_pos hh]
        have hsp := (hgen h hh).choose_spec.choose_spec
        exact ⟨hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1⟩
    · refine ⟨h_u, Finset.Icc_subset_Icc_left (by omega) hh_u_mem, ?_⟩
      dsimp only [uf]; rw [dif_pos rfl]; exact hu₀2
    · refine ⟨h_C, Finset.Icc_subset_Icc_left (by omega) hh_C_mem, ?_⟩
      by_cases heq : h_C = h_u
      · dsimp only [vf]; rw [dif_pos heq]
        rcases hne_or_v2 with hne | hv2
        · exact absurd heq.symm hne
        · exact hv2
      · have hhC1 : h_C ∈ Finset.Icc 1 D := Finset.Icc_subset_Icc_left (by omega) hh_C_mem
        dsimp only [vf]; rw [dif_neg heq, dif_pos hhC1]
        have := (hgen h_C hhC1).choose_spec.choose_spec.2.2.2.2 (Finset.mem_Icc.mp hh_C_mem).1 hChit_hC
        omega
  have htL : targetLFam F = (∑ h ∈ Finset.Icc 1 D, layerW F h) + layerW F (D + 1) := by
    rw [targetLFam_eq_sum_layerW_D (isValidFam_shiftFam hn hm d S 0) hell,
      Finset.sum_Icc_succ_top (by omega)]
  have he_tot : D * Δ + (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + H.edgeSet.ncard ≤ G.edgeSet.ncard := by
    have hmul : D * Δ = D * w_tot + D * X.card := Nat.mul_add D w_tot X.card
    omega
  rw [htL]; omega

/-- In `2 ∈ T(Ks, X)` Branch A (`a_top.length + countGe b_top 2 - 1 ≤ countGe a_top 2 + b_top.length - 1`),
`countGe a_top 2 ≤ Δ` holds unconditionally (otherwise `y = Δ ∈ achievableSet Ks X` untraps layer 2). -/
lemma countGe_atop_two_le_of_2inT_brA {N D : ℕ} {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    {a_top b_top : List ℕ} (htop : (a_top, b_top) ∈ shiftFam n m d S 0)
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X : Finset (Fin N)}
    (htrap2 : ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
      layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
        (finsetAdd S (achievableSet Ks X)) 0) 2 < layerW (shiftFam n m d S 0) 2)
    (hbrA : a_top.length + countGe b_top 2 - 1 ≤ countGe a_top 2 + b_top.length - 1) :
    countGe a_top 2 ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card := by
  set F := shiftFam n m d S 0
  set Δ := (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card
  set F' := shiftFam n m (d + Δ) (finsetAdd S (achievableSet Ks X)) 0
  have hval_top := isValidFam_shiftFam hn hm d S 0 (a_top, b_top) htop
  by_contra hgt; push Not at hgt
  -- `Δ ∈ achievableSet Ks X` (all of `Ks` and `X` on the `A` side).
  have hΔ_ach : Δ ∈ achievableSet Ks X := by
    rw [mem_achievableSet_iff]
    refine ⟨Ks.toFinset, Subset.rfl, X.card, le_rfl, ?_⟩
    have hw_eq : (Ks.map (fun K => K.card / 2)).sum = (Ks.map (fun K => (K.card - 1) / 2)).sum := by
      congr 1; exact List.map_congr_left fun K hKm => by have := oddDegDComp_card_eq (hcomp K hKm); omega
    rw [List.sum_toFinset _ hnd, hw_eq]
  -- Extract `x_top ∈ S` with `a_top = n.drop x_top, b_top = m.drop (d - x_top)`.
  have htop_copy := htop
  rw [mem_shiftFam_iff] at htop_copy
  obtain ⟨_, x_top, hx_top_S, k_top, hk0, ha_eq, hb_eq⟩ := htop_copy
  have hk_top : k_top = 0 := Nat.le_zero.mp hk0
  subst hk_top
  dsimp only at ha_eq hb_eq
  have ha_top_eq : a_top = n.drop x_top := by
    rw [ha_eq]; exact dropSeqIter_zero (fun z hz => hn.2.1 z (List.mem_of_mem_drop hz))
  have hb_top_eq : b_top = m.drop (d - x_top) := by
    rw [hb_eq, Nat.sub_zero]; exact dropSeqIter_zero (fun z hz => hm.2.1 z (List.mem_of_mem_drop hz))
  have hx_top_le : x_top ≤ d := hS x_top hx_top_S
  have hca_top : countGe a_top 2 = countGe n 2 - x_top := by
    rw [ha_top_eq]; exact ns_countGe_drop_antitone hn.2.2 x_top 2
  have hcb_top : b_top.length = countGe m 1 - (d - x_top) := by
    rw [← ns_countGe_one_eq_length hval_top.2, hb_top_eq]; exact ns_countGe_drop_antitone hm.2.2 (d - x_top) 1
  have hxΔ_mem : x_top + Δ ∈ finsetAdd S (achievableSet Ks X) :=
    Finset.mem_biUnion.mpr ⟨x_top, hx_top_S, Finset.mem_image.mpr ⟨Δ, hΔ_ach, rfl⟩⟩
  have hS'_le : ∀ z ∈ finsetAdd S (achievableSet Ks X), z ≤ d + Δ := fun z hz => by
    rw [finsetAdd, Finset.mem_biUnion] at hz
    obtain ⟨x', hx', hz'⟩ := hz
    rw [Finset.mem_image] at hz'
    obtain ⟨y', hy', rfl⟩ := hz'
    have hx'le := hS x' hx'
    have hy'le := achievableSet_le_delta hnd hy'
    have hw_eq : (Ks.map (fun K => K.card / 2)).sum = (Ks.map (fun K => (K.card - 1) / 2)).sum := by
      congr 1; exact List.map_congr_left fun K hKm => by have := oddDegDComp_card_eq (hcomp K hKm); omega
    dsimp only [Δ]; omega
  have hW'_ge : countGe a_top 2 - Δ + b_top.length - 1 ≤ layerW F' 2 := by
    have hb_pos : 1 ≤ b_top.length := isValidSeq_length_pos hval_top.2
    have h1 := layerW_shiftFam_ge_of_UV (k := 0) (h := 2) (U := 2) (V := 1)
      hn hm hS'_le hxΔ_mem (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    change countGe n 2 + countGe m 1 - (d + Δ) - 1 ≤ layerW F' 2 at h1
    omega
  -- Meanwhile `layerW F 2 ≤ countGe a_top 2 + b_top.length - 1` by `hbrA`.
  have hW2_pos : 1 ≤ layerW F 2 := by omega
  obtain ⟨x₁, hx₁S, u₁, v₁, hu₁, hv₁, huv₁, hAn, hBm, hEq⟩ :=
    layerW_shiftFam_achieved_UV hn hm hS (by omega : 1 ≤ 2) hW2_pos
  have hx₁_le : x₁ ≤ d := hS x₁ hx₁S
  set a₁ := n.drop x₁
  set b₁ := m.drop (d - x₁)
  have hca₁ : countGe a₁ u₁ = countGe n u₁ - x₁ := ns_countGe_drop_antitone hn.2.2 x₁ u₁
  have hcb₁ : countGe b₁ v₁ = countGe m v₁ - (d - x₁) := ns_countGe_drop_antitone hm.2.2 (d - x₁) v₁
  have hmem₁ : (a₁, b₁) ∈ F := by
    rw [mem_shiftFam_iff]
    refine ⟨⟨List.ne_nil_of_length_pos (by
        have : countGe a₁ u₁ ≤ a₁.length := List.length_filter_le ..; dsimp only; omega),
      List.ne_nil_of_length_pos (by
        have : countGe b₁ v₁ ≤ b₁.length := List.length_filter_le ..; dsimp only; omega)⟩,
      x₁, hx₁S, 0, le_rfl,
      (dropSeqIter_zero (fun z hz => hn.2.1 z (List.mem_of_mem_drop hz))).symm,
      by rw [Nat.sub_zero]; exact (dropSeqIter_zero (fun z hz => hm.2.1 z (List.mem_of_mem_drop hz))).symm⟩
  have hcases : (u₁ = 1 ∧ v₁ = 2) ∨ (u₁ = 2 ∧ v₁ = 1) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h1 := shiftFam_uv_le_of_mem hn hm hS htop hmem₁ (u := 1) (v := 2) (by omega) (by omega)
    have hcg1 : countGe a_top 1 = a_top.length := ns_countGe_one_eq_length hval_top.1
    change layerW F 2 = _ at hEq; omega
  · have h1 := shiftFam_uv_le_of_mem hn hm hS htop hmem₁ (u := 2) (v := 1) (by omega) (by omega)
    have hcg1 : countGe b_top 1 = b_top.length := ns_countGe_one_eq_length hval_top.2
    change layerW F 2 = _ at hEq; omega

/-- `leaf3_minK_dpZ_close` generalized with per-layer bonus slack `extra : ℕ → ℕ` absorbed by
`e_const - layerW F (D + 1)`. -/
theorem leaf3_dpZ_extra_close {N D h_min : ℕ} (hD : 4 ≤ D) (hh2 : 2 ≤ h_min) (hhD : h_min ≤ D)
    {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S 0)) (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    {Ks : List (Finset (Fin N))} {X : Finset (Fin N)}
    (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (hΔ_pos : 1 ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card)
    (he_del : G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard)
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (hlo : ∀ h ∈ Finset.Icc 1 (h_min - 1),
      layerW (shiftFam n m d S 0) h ≤
        ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
        layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
          (finsetAdd S (achievableSet Ks X)) 0) h)
    (extra : ℕ → ℕ)
    (hW_extra : layerW (shiftFam n m d S 0) (D + 1) + ∑ h ∈ Finset.Icc h_min D, extra h ≤
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    (hzo : ∀ h ∈ Finset.Icc h_min D,
      ∃ α β : ℕ, α + β = h - 1 ∧ (α = 0 ∨ β = 0 ∨ (Even α ∧ Even β)) ∧
        layerW (shiftFam n m d S 0) h ≤
          ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
          tauAB (deleteVertsEdges (delIntEdgesList G Ks) X) α β + extra h) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  set F := shiftFam n m d S 0
  set Δ := (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card
  set F' := shiftFam n m (d + Δ) (finsetAdd S (achievableSet Ks X)) 0
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  set M := h_min - 1
  have hM1 : 1 ≤ M := by omega
  have hMD : M ≤ D := by omega
  have hMp1 : M + 1 = h_min := by omega
  let αf : ℕ → ℕ := fun h => if hh : h ∈ Finset.Icc (M + 1) D then (hzo h (hMp1 ▸ hh)).choose else 0
  let βf : ℕ → ℕ := fun h => if hh : h ∈ Finset.Icc (M + 1) D then (hzo h (hMp1 ▸ hh)).choose_spec.choose else 0
  have hspec : ∀ h ∈ Finset.Icc (M + 1) D,
      αf h + βf h = h - 1 ∧ (αf h = 0 ∨ βf h = 0 ∨ (Even (αf h) ∧ Even (βf h))) := by
    intro h hh; simp only [αf, βf, dif_pos hh]
    have hs := (hzo h (hMp1 ▸ hh)).choose_spec.choose_spec; exact ⟨hs.1, hs.2.1⟩
  have hhi : ∀ h ∈ Finset.Icc (M + 1) D, layerW F h ≤ Δ + tauAB H (αf h) (βf h) + extra h := by
    intro h hh; simp only [αf, βf, dif_pos hh]
    exact (hzo h (hMp1 ▸ hh)).choose_spec.choose_spec.2.2
  have hsplit : Finset.Icc 1 D = Finset.Icc 1 M ∪ Finset.Icc (M + 1) D := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj_I : Disjoint (Finset.Icc 1 M) (Finset.Icc (M + 1) D) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    have := Finset.mem_Icc.mp h1; have := Finset.mem_Icc.mp h2; omega
  have hsum_lo : ∑ h ∈ Finset.Icc 1 M, layerW F h ≤ M * Δ + ∑ h ∈ Finset.Icc 1 M, layerW F' h := by
    calc ∑ h ∈ Finset.Icc 1 M, layerW F h
        ≤ ∑ h ∈ Finset.Icc 1 M, (Δ + layerW F' h) := Finset.sum_le_sum hlo
      _ = (∑ _h ∈ Finset.Icc 1 M, Δ) + ∑ h ∈ Finset.Icc 1 M, layerW F' h := Finset.sum_add_distrib
      _ = M * Δ + ∑ h ∈ Finset.Icc 1 M, layerW F' h := by rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]; simp
  have hsum_hi : ∑ h ∈ Finset.Icc (M + 1) D, layerW F h ≤
      (D - M) * Δ + (∑ h ∈ Finset.Icc (M + 1) D, tauAB H (αf h) (βf h)) +
      ∑ h ∈ Finset.Icc (M + 1) D, extra h := by
    calc ∑ h ∈ Finset.Icc (M + 1) D, layerW F h
        ≤ ∑ h ∈ Finset.Icc (M + 1) D, (Δ + tauAB H (αf h) (βf h) + extra h) := Finset.sum_le_sum hhi
      _ = (∑ h ∈ Finset.Icc (M + 1) D, (Δ + tauAB H (αf h) (βf h))) +
            ∑ h ∈ Finset.Icc (M + 1) D, extra h := Finset.sum_add_distrib
      _ = ((∑ _h ∈ Finset.Icc (M + 1) D, Δ) + ∑ h ∈ Finset.Icc (M + 1) D, tauAB H (αf h) (βf h)) +
            ∑ h ∈ Finset.Icc (M + 1) D, extra h := by rw [Finset.sum_add_distrib]
      _ = (D - M) * Δ + (∑ h ∈ Finset.Icc (M + 1) D, tauAB H (αf h) (βf h)) +
            ∑ h ∈ Finset.Icc (M + 1) D, extra h := by
          rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]; congr 3; omega
  have hDΔ : M * Δ + (D - M) * Δ = D * Δ := by rw [← Nat.add_mul, Nat.add_sub_of_le hMD]
  have hgoal : (∑ h ∈ Finset.Icc 1 D, layerW F h) + layerW F (D + 1) ≤
      D * Δ + (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum +
      (∑ h ∈ Finset.Icc 1 M, layerW F' h) +
      ∑ h ∈ Finset.Icc (M + 1) D, tauAB H (αf h) (βf h) := by
    rw [hsplit, Finset.sum_union hdisj_I]
    have heq_ex : ∑ h ∈ Finset.Icc (M + 1) D, extra h = ∑ h ∈ Finset.Icc h_min D, extra h := by rw [hMp1]
    omega
  exact leaf3_close_by_dpZ (by omega) hM1 hMD hn hm hS hG hell hIH hnd hdisj hcomp hΔ_pos he_del he_X
    αf βf hspec hgoal

/-- `h1_hit` (`∃ y ∈ achievableSet Ks X, y < a_top.length ∧ Δ - y < b_top.length`) implies
layer 1 is untrapped: `layerW F 1 ≤ Δ + layerW F' 1`. -/
lemma layerW_one_untrapped_of_h1_hit {N D : ℕ} {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    {a_top b_top : List ℕ} (htop : (a_top, b_top) ∈ shiftFam n m d S 0)
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X : Finset (Fin N)}
    (h1_hit : ∃ y ∈ achievableSet Ks X, y < a_top.length ∧
      ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) - y < b_top.length) :
    layerW (shiftFam n m d S 0) 1 ≤
      ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
      layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
        (finsetAdd S (achievableSet Ks X)) 0) 1 := by
  set F := shiftFam n m d S 0
  set Δ := (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card
  set F' := shiftFam n m (d + Δ) (finsetAdd S (achievableSet Ks X)) 0
  have hval_top := isValidFam_shiftFam hn hm d S 0 (a_top, b_top) htop
  obtain ⟨y, hy_ach, hya, hyb⟩ := h1_hit
  have hw_eq : (Ks.map (fun K => K.card / 2)).sum = (Ks.map (fun K => (K.card - 1) / 2)).sum := by
    congr 1; exact List.map_congr_left fun K hKm => by have := oddDegDComp_card_eq (hcomp K hKm); omega
  have hy_le : y ≤ Δ := by have := achievableSet_le_delta hnd hy_ach; dsimp only [Δ]; omega
  have hS'_le : ∀ z ∈ finsetAdd S (achievableSet Ks X), z ≤ d + Δ := fun z hz => by
    rw [finsetAdd, Finset.mem_biUnion] at hz; obtain ⟨x', hx', hz'⟩ := hz
    rw [Finset.mem_image] at hz'; obtain ⟨y', hy', rfl⟩ := hz'
    have := hS x' hx'; have := achievableSet_le_delta hnd hy'; dsimp only [Δ]; omega
  have htop_copy := htop
  rw [mem_shiftFam_iff] at htop_copy
  obtain ⟨_, x_top, hx_top_S, k_top, hk0, ha_eq, hb_eq⟩ := htop_copy
  have hk_top : k_top = 0 := Nat.le_zero.mp hk0; subst hk_top
  dsimp only at ha_eq hb_eq
  have ha_top_eq : a_top = n.drop x_top := by
    rw [ha_eq]; exact dropSeqIter_zero (fun z hz => hn.2.1 z (List.mem_of_mem_drop hz))
  have hb_top_eq : b_top = m.drop (d - x_top) := by
    rw [hb_eq, Nat.sub_zero]; exact dropSeqIter_zero (fun z hz => hm.2.1 z (List.mem_of_mem_drop hz))
  have hx_top_le : x_top ≤ d := hS x_top hx_top_S
  have hca_top : a_top.length = countGe n 1 - x_top := by
    rw [← ns_countGe_one_eq_length hval_top.1, ha_top_eq]; exact ns_countGe_drop_antitone hn.2.2 x_top 1
  have hcb_top : b_top.length = countGe m 1 - (d - x_top) := by
    rw [← ns_countGe_one_eq_length hval_top.2, hb_top_eq]; exact ns_countGe_drop_antitone hm.2.2 (d - x_top) 1
  have hxy_mem : x_top + y ∈ finsetAdd S (achievableSet Ks X) :=
    Finset.mem_biUnion.mpr ⟨x_top, hx_top_S, Finset.mem_image.mpr ⟨y, hy_ach, rfl⟩⟩
  have hW'_ge : countGe n 1 + countGe m 1 - (d + Δ) - 1 ≤ layerW F' 1 :=
    layerW_shiftFam_ge_of_UV (k := 0) (h := 1) (U := 1) (V := 1)
      hn hm hS'_le hxy_mem le_rfl le_rfl (by omega) (by omega) (by omega) (by omega)
  by_cases hW1_0 : layerW F 1 = 0
  · omega
  · obtain ⟨x₁, hx₁S, u₁, v₁, hu₁, hv₁, huv₁, hAn, hBm, hEq⟩ :=
      layerW_shiftFam_achieved_UV hn hm hS le_rfl (Nat.pos_of_ne_zero hW1_0)
    have : u₁ = 1 := by omega
    have : v₁ = 1 := by omega
    subst_vars
    change layerW F 1 = _ at hEq; omega

/-- If layer 2 is untrapped (`layerW F 2 ≤ Δ + layerW F' 2`), then `IsZOCoveredL3 H Δ F 2`. -/
lemma not_trapped_two_isZO {N D : ℕ} {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K) {X : Finset (Fin N)}
    (h2_untrap : layerW (shiftFam n m d S 0) 2 ≤
      ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
      layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
        (finsetAdd S (achievableSet Ks X)) 0) 2) :
    IsZOCoveredL3 (deleteVertsEdges (delIntEdgesList G Ks) X)
      ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) (shiftFam n m d S 0) 2 := by
  set F := shiftFam n m d S 0
  set Δ := (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card
  set F' := shiftFam n m (d + Δ) (finsetAdd S (achievableSet Ks X)) 0
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  by_cases h0 : layerW F' 2 = 0
  · exact ⟨0, 1, rfl, Or.inl rfl, by omega⟩
  · have hArr' : ArrowsFam H F' := by
      have h1 := arrowsFam_shiftFam_of_oddDegD_extract hn hm hS hG Ks hnd hdisj X
      have hw_eq : (Ks.map (fun K => K.card / 2)).sum = (Ks.map (fun K => (K.card - 1) / 2)).sum := by
        congr 1; exact List.map_congr_left fun K hKm => by have := oddDegDComp_card_eq (hcomp K hKm); omega
      simpa only [hw_eq, Δ, F', H] using h1
    obtain ⟨α, β, hαβ, hle⟩ :=
      layerW_le_tauAB_of_arrowsFam (isValidFam_shiftFam hn hm _ _ 0) hArr' le_rfl (Nat.pos_of_ne_zero h0)
    change layerW F' 2 ≤ tauAB H α β at hle
    exact ⟨α, β, hαβ, by omega, by omega⟩

/-- Red-side mirror of `leaf3_bothFit_close_of_not_pure_u1` (with `X` on the `a` side:
`a_R = a.drop (W₁ + X.card)`, `b_R = b.drop W₂`), closing `BothFit` (`4 ≤ D`) unconditionally. -/
theorem leaf3_bothFit_red_close_of_not_pure_u1 {N D : ℕ} (hD4 : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S 0)) (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    {a_top b_top : List ℕ} (htop : (a_top, b_top) ∈ shiftFam n m d S 0)
    (hca_top2 : 1 ≤ countGe a_top 2)
    {h_C : ℕ} (hh_C_mem : h_C ∈ Finset.Icc 3 D)
    (hChit_hC : max (countGe a_top h_C + b_top.length - 1) (countGe a_top (h_C - 1) + countGe b_top 2 - 1) <
      layerW (shiftFam n m d S 0) h_C)
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X : Finset (Fin N)}
    (he_del : G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard)
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (hW_le : layerW (shiftFam n m d S 0) (D + 1) ≤ (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {a b : List ℕ} (hmem : (a, b) ∈ shiftFam n m d S 0)
    (hs_pos : 1 ≤ (a.drop ((∑ K ∈ Ks₁, K.card / 2) + X.card)).length)
    (ht_pos : 1 ≤ (b.drop (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2)).length)
    (hfitA : excessSum (a.drop ((∑ K ∈ Ks₁, K.card / 2) + X.card)) +
      2 * (a.drop ((∑ K ∈ Ks₁, K.card / 2) + X.card)).length ≤ K_star.card)
    (hfitB : excessSum (b.drop (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2)) +
      2 * (b.drop (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2)).length ≤ K_star.card)
    (hst : K_star.card / 2 + 2 ≤ (a.drop ((∑ K ∈ Ks₁, K.card / 2) + X.card)).length +
      (b.drop (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2)).length)
    (Z : Finset (Fin N))
    (hZe_le : Z.card + (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) Z).edgeSet.ncard ≤
      (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard)
    (hnot_u1 : a_top.length + countGe b_top 2 - 1 ≤ countGe a_top 2 + b_top.length - 1 ∨
      ∃ h ∈ Finset.Icc 2 D, ∃ u₀ v₀ : ℕ, 2 ≤ u₀ ∧ 1 ≤ v₀ ∧ u₀ + v₀ = h + 1 ∧
        (h ≠ h_C ∨ 2 ≤ v₀) ∧
        layerW (shiftFam n m d S 0) h + K_star.card / 2 + 1 ≤
          ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
          countGe (a.drop ((∑ K ∈ Ks₁, K.card / 2) + X.card)) u₀ +
          countGe (b.drop (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2)) v₀) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  set F := shiftFam n m d S 0
  set w_tot := (Ks.map (fun K => (K.card - 1) / 2)).sum
  set Δ := w_tot + X.card
  set W₁ := ∑ K ∈ Ks₁, K.card / 2
  set W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  have hval := isValidFam_shiftFam hn hm d S 0 (a, b) hmem
  have hval_top := isValidFam_shiftFam hn hm d S 0 (a_top, b_top) htop
  set Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
  have hKs₂_sub : Ks₂ ⊆ Ks.toFinset.erase K_star := Finset.sdiff_subset
  have hsdiff_eq : (Ks.toFinset.erase K_star) \ Ks₂ = Ks₁ := Finset.sdiff_sdiff_eq_self hKs₁
  let w : FitBdryL3 := {
    N := N, D := D, hD := hD4, G := G, Ks := Ks, hcomp := hcomp,
    X := X, K_star := K_star, hK := hK, Ks₁ := Ks₂, hKs₁ := hKs₂_sub,
    a := b, b := a, ha := hval.2, hb := hval.1, hArr := arrows_swap (hG (a, b) hmem)
  }
  have hw_a'_eq : w.a' = b.drop W₂ := rfl
  have hw_b'_eq : w.b' = a.drop (W₁ + X.card) := by
    change a.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₂, K.card / 2) + X.card) = a.drop (W₁ + X.card)
    rw [hsdiff_eq]
  have hKcard : w.K_star.card = 2 * w.w_star + 1 := by
    have := oddDegDComp_card_eq (hcomp K_star hK); dsimp only [w, FitBdryL3.w_star]; omega
  have ht_pos_w : 1 ≤ w.a'.length := by rw [hw_a'_eq]; exact ht_pos
  have hs_pos_w : 1 ≤ w.b'.length := by rw [hw_b'_eq]; exact hs_pos
  have hfitA_w : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card := by rw [hw_a'_eq]; exact hfitB
  have hfitB_w : excessSum w.b' + 2 * w.b'.length ≤ w.K_star.card := by rw [hw_b'_eq]; exact hfitA
  have hst_w : w.w_star + 2 ≤ w.a'.length + w.b'.length := by rw [hw_a'_eq, hw_b'_eq]; change K_star.card / 2 + 2 ≤ _; omega
  have hs_le : w.a'.length ≤ w.w_star := by omega
  have ha'_v : IsValidSeq w.a' := isValidSeq_drop w.ha w.W₁ (by
    change W₂ < b.length; have : (b.drop W₂).length = b.length - W₂ := List.length_drop ..; omega)
  have hb'_v : IsValidSeq w.b' := isValidSeq_drop w.hb (w.W₂ + w.X.card) (by
    change (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₂, K.card / 2) + X.card < a.length
    rw [hsdiff_eq]; have : (a.drop (W₁ + X.card)).length = a.length - (W₁ + X.card) := List.length_drop ..; omega)
  have hSa_e : w.a'.sum + w.a'.length + w.b'.length ≤
      w.K_star.card + 1 + Z.card + (deleteVertsEdges w.H Z).edgeSet.ncard := by
    by_cases hlt_t : Z.card + (deleteVertsEdges w.H Z).edgeSet.ncard < w.b'.length
    · exact fitBdryL3_bothFit_edge_bound_left w ht_pos_w Z hlt_t
    · have hsum := list_sum_eq_len_add_excessSum ha'_v; omega
  have hSb_e : w.b'.sum + w.a'.length + w.b'.length ≤
      w.K_star.card + 1 + Z.card + (deleteVertsEdges w.H Z).edgeSet.ncard := by
    by_cases hlt_s : Z.card + (deleteVertsEdges w.H Z).edgeSet.ncard < w.a'.length - 1
    · have h1 := fitBdryL3_bothFit_edge_bound w ht_pos_w hs_le Z hlt_s
      have hsum := list_sum_eq_len_add_excessSum hb'_v; omega
    · have hsum := list_sum_eq_len_add_excessSum hb'_v; omega
  have hw_eq : (Ks.map (fun K => K.card / 2)).sum = w_tot := by
    congr 1; exact List.map_congr_left fun K hKm => by have := oddDegDComp_card_eq (hcomp K hKm); omega
  have hΔ_eq : Δ = W₁ + W₂ + X.card + w.w_star := by
    have hsum_all : ∑ K ∈ Ks.toFinset, K.card / 2 = w_tot := by rw [List.sum_toFinset _ hnd, hw_eq]
    have herase : w.w_star + ∑ K ∈ Ks.toFinset.erase K_star, K.card / 2 = w_tot := by
      rw [← hsum_all]; exact Finset.add_sum_erase Ks.toFinset (fun K => K.card / 2) (List.mem_toFinset.mpr hK)
    have hpart : W₂ + W₁ = ∑ K ∈ Ks.toFinset.erase K_star, K.card / 2 := Finset.sum_sdiff hKs₁
    dsimp only [Δ]; omega
  -- For any `h ∈ Icc 1 D`, transfer `layerW F h` onto `(w.a', w.b')` = `(b.drop W₂, a.drop (W₁ + X.card))`.
  have hgen : ∀ h ∈ Finset.Icc 1 D, ∃ u v : ℕ, 1 ≤ u ∧ 1 ≤ v ∧ u + v = h + 1 ∧
      layerW F h + w.w_star + 1 ≤ Δ + countGe w.b' u + countGe w.a' v ∧
      (3 ≤ h → max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1) + countGe b_top 2 - 1) <
        layerW F h → 3 ≤ v) := by
    intro h hh
    have hh1 := (Finset.mem_Icc.mp hh).1
    by_cases hW0 : layerW F h = 0
    · refine ⟨1, h, le_rfl, hh1, by omega, ?_, fun _ hlt => by omega⟩
      have hcg1 : countGe w.b' 1 = w.b'.length := ns_countGe_one_eq_length hb'_v
      have : w.w_star ≤ Δ := by omega
      omega
    · obtain ⟨x₁, hx₁S, u₁, v₁, hu₁, hv₁, huv₁, hAn, hBm, hEq⟩ :=
        layerW_shiftFam_achieved_UV hn hm hS hh1 (Nat.pos_of_ne_zero hW0)
      have hx₁_le : x₁ ≤ d := hS x₁ hx₁S
      set a₁ := n.drop x₁; set b₁ := m.drop (d - x₁)
      have hca₁ : countGe a₁ u₁ = countGe n u₁ - x₁ := ns_countGe_drop_antitone hn.2.2 x₁ u₁
      have hcb₁ : countGe b₁ v₁ = countGe m v₁ - (d - x₁) := ns_countGe_drop_antitone hm.2.2 (d - x₁) v₁
      have hmem₁ : (a₁, b₁) ∈ F := by
        rw [mem_shiftFam_iff]
        refine ⟨⟨List.ne_nil_of_length_pos (by have : countGe a₁ u₁ ≤ a₁.length := List.length_filter_le ..; dsimp only; omega),
          List.ne_nil_of_length_pos (by have : countGe b₁ v₁ ≤ b₁.length := List.length_filter_le ..; dsimp only; omega)⟩,
          x₁, hx₁S, 0, le_rfl,
          (dropSeqIter_zero (fun z hz => hn.2.1 z (List.mem_of_mem_drop hz))).symm,
          by rw [Nat.sub_zero]; exact (dropSeqIter_zero (fun z hz => hm.2.1 z (List.mem_of_mem_drop hz))).symm⟩
      have hca₁_pos : 1 ≤ countGe a₁ u₁ := by omega
      have hcb₁_pos : 1 ≤ countGe b₁ v₁ := by omega
      have hEq_ab : layerW (shiftFam n m d S 0) h = countGe a₁ u₁ + countGe b₁ v₁ - 1 := by omega
      have htr := shiftFam_uv_le_of_mem hn hm hS hmem hmem₁ (u := u₁) (v := v₁) hca₁_pos hcb₁_pos
      have hca' : countGe w.b' u₁ = countGe a u₁ - (W₁ + X.card) := by
        rw [hw_b'_eq]; exact ns_countGe_drop_antitone hval.1.2.2 (W₁ + X.card) u₁
      have hcb' : countGe w.a' v₁ = countGe b v₁ - W₂ := by
        rw [hw_a'_eq]; exact ns_countGe_drop_antitone hval.2.2.2 W₂ v₁
      refine ⟨u₁, v₁, hu₁, hv₁, huv₁, ?_, fun hh3 hChit_h =>
        chit_witness_v_ge3 hn hm hS htop hh3 hChit_h hmem₁ hv₁ huv₁ hca₁_pos hcb₁_pos hEq_ab⟩
      change layerW F h = _ at hEq_ab; omega
  have hex_u2 : ∃ h_u ∈ Finset.Icc 2 D, ∃ u₀ v₀ : ℕ, 2 ≤ u₀ ∧ 1 ≤ v₀ ∧ u₀ + v₀ = h_u + 1 ∧
      (h_u ≠ h_C ∨ 2 ≤ v₀) ∧
      layerW F h_u + w.w_star + 1 ≤ Δ + countGe w.b' u₀ + countGe w.a' v₀ := by
    rcases hnot_u1 with hbrA | hex
    · refine ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, 2, 1, le_rfl, le_rfl, rfl,
        Or.inl (by have := (Finset.mem_Icc.mp hh_C_mem).1; omega), ?_⟩
      by_cases hW2_0 : layerW F 2 = 0
      · have hcg1 : countGe w.a' 1 = w.a'.length := ns_countGe_one_eq_length ha'_v
        omega
      · obtain ⟨x₁, hx₁S, u₁, v₁, hu₁, hv₁, huv₁, hAn, hBm, hEq⟩ :=
          layerW_shiftFam_achieved_UV hn hm hS (by omega : 1 ≤ 2) (Nat.pos_of_ne_zero hW2_0)
        have hx₁_le : x₁ ≤ d := hS x₁ hx₁S
        set a₁ := n.drop x₁; set b₁ := m.drop (d - x₁)
        have hca₁ : countGe a₁ u₁ = countGe n u₁ - x₁ := ns_countGe_drop_antitone hn.2.2 x₁ u₁
        have hcb₁ : countGe b₁ v₁ = countGe m v₁ - (d - x₁) := ns_countGe_drop_antitone hm.2.2 (d - x₁) v₁
        have hmem₁ : (a₁, b₁) ∈ F := by
          rw [mem_shiftFam_iff]
          refine ⟨⟨List.ne_nil_of_length_pos (by have : countGe a₁ u₁ ≤ a₁.length := List.length_filter_le ..; dsimp only; omega),
            List.ne_nil_of_length_pos (by have : countGe b₁ v₁ ≤ b₁.length := List.length_filter_le ..; dsimp only; omega)⟩,
            x₁, hx₁S, 0, le_rfl,
            (dropSeqIter_zero (fun z hz => hn.2.1 z (List.mem_of_mem_drop hz))).symm,
            by rw [Nat.sub_zero]; exact (dropSeqIter_zero (fun z hz => hm.2.1 z (List.mem_of_mem_drop hz))).symm⟩
        have hW2_le_top : layerW F 2 ≤ countGe a_top 2 + b_top.length - 1 := by
          have hcases : (u₁ = 1 ∧ v₁ = 2) ∨ (u₁ = 2 ∧ v₁ = 1) := by omega
          rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have h1 := shiftFam_uv_le_of_mem hn hm hS htop hmem₁ (u := 1) (v := 2) (by omega) (by omega)
            have hcg1 : countGe a_top 1 = a_top.length := ns_countGe_one_eq_length hval_top.1
            change layerW F 2 = _ at hEq; omega
          · have h1 := shiftFam_uv_le_of_mem hn hm hS htop hmem₁ (u := 2) (v := 1) (by omega) (by omega)
            have hcg1 : countGe b_top 1 = b_top.length := ns_countGe_one_eq_length hval_top.2
            change layerW F 2 = _ at hEq; omega
        have htop_le_ab : countGe a_top 2 + b_top.length - 1 ≤ countGe a 2 + b.length - 1 := by
          have h1 := shiftFam_uv_le_of_mem hn hm hS hmem htop (u := 2) (v := 1) hca_top2
            (by rw [ns_countGe_one_eq_length hval_top.2]; exact isValidSeq_length_pos hval_top.2)
          have hcg1_b : countGe b_top 1 = b_top.length := ns_countGe_one_eq_length hval_top.2
          have hcg1_b' : countGe b 1 = b.length := ns_countGe_one_eq_length hval.2
          omega
        have hca2 : countGe w.b' 2 = countGe a 2 - (W₁ + X.card) := by
          rw [hw_b'_eq]; exact ns_countGe_drop_antitone hval.1.2.2 (W₁ + X.card) 2
        have hcb1 : countGe w.a' 1 = b.length - W₂ := by
          rw [ns_countGe_one_eq_length ha'_v, hw_a'_eq]; exact List.length_drop ..
        omega
    · rcases hex with ⟨h_u, hh_u, u₀, v₀, hu₀, hv₀, huv₀, hne, hle⟩
      exact ⟨h_u, hh_u, u₀, v₀, hu₀, hv₀, huv₀, hne, by rw [hw_b'_eq, hw_a'_eq]; exact hle⟩
  obtain ⟨h_u, hh_u_mem, u₀, v₀, hu₀2, hv₀1, huv₀, hne_or_v2, hWh_u⟩ := hex_u2
  -- Notice in `w`, `w.a'` corresponds to `b` (`vf`!) and `w.b'` corresponds to `a` (`uf`!)!
  let uf_w : ℕ → ℕ := fun h =>
    if heq : h = h_u then v₀
    else if hh : h ∈ Finset.Icc 1 D then (hgen h hh).choose_spec.choose else 1
  let vf_w : ℕ → ℕ := fun h =>
    if heq : h = h_u then u₀
    else if hh : h ∈ Finset.Icc 1 D then (hgen h hh).choose else 1
  have hsum_le : ∑ h ∈ Finset.Icc 1 D, layerW F h ≤ D * Δ + H.edgeSet.ncard := by
    refine le_trans (fitBdryL3_bothFit_thm33_close w F Δ (Z.card + (deleteVertsEdges w.H Z).edgeSet.ncard)
      ht_pos_w hs_pos_w hfitA_w hfitB_w hst_w (by omega) (by omega) uf_w vf_w ?_ ?_ ?_) (by
        change D * Δ + (Z.card + (deleteVertsEdges H Z).edgeSet.ncard) ≤ D * Δ + H.edgeSet.ncard; omega)
    · intro h hh
      by_cases heq : h = h_u
      · subst heq; dsimp only [uf_w, vf_w]; rw [dif_pos rfl, dif_pos rfl]; exact ⟨hv₀1, by omega, by omega, by omega⟩
      · dsimp only [uf_w, vf_w]; rw [dif_neg heq, dif_neg heq, dif_pos hh, dif_pos hh]
        have hsp := (hgen h hh).choose_spec.choose_spec
        exact ⟨hsp.2.1, hsp.1, by omega, by omega⟩
    · refine ⟨h_C, Finset.Icc_subset_Icc_left (by omega) hh_C_mem, ?_⟩
      by_cases heq : h_C = h_u
      · dsimp only [uf_w]; rw [dif_pos heq]
        rcases hne_or_v2 with hne | hv2
        · exact absurd heq.symm hne
        · exact hv2
      · have hhC1 : h_C ∈ Finset.Icc 1 D := Finset.Icc_subset_Icc_left (by omega) hh_C_mem
        dsimp only [uf_w]; rw [dif_neg heq, dif_pos hhC1]
        have := (hgen h_C hhC1).choose_spec.choose_spec.2.2.2.2 (Finset.mem_Icc.mp hh_C_mem).1 hChit_hC
        omega
    · refine ⟨h_u, Finset.Icc_subset_Icc_left (by omega) hh_u_mem, ?_⟩
      dsimp only [vf_w]; rw [dif_pos rfl]; exact hu₀2
  have htL : targetLFam F = (∑ h ∈ Finset.Icc 1 D, layerW F h) + layerW F (D + 1) := by
    rw [targetLFam_eq_sum_layerW_D (isValidFam_shiftFam hn hm d S 0) hell,
      Finset.sum_Icc_succ_top (by omega)]
  have he_tot : D * Δ + (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + H.edgeSet.ncard ≤ G.edgeSet.ncard := by
    have hmul : D * Δ = D * w_tot + D * X.card := Nat.mul_add D w_tot X.card
    omega
  rw [htL]; omega

end Erdos561
